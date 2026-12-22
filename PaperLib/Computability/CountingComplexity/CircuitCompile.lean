module

public import PaperLib.Computability.Complexity.CookLevin.MicroMachine
public import PaperLib.Computability.CountingComplexity.CountingProblems

/-!
# Straight-Line Boolean Circuit Synthesis and Micro-Machine Circuit Compilation

Formalizes universal Shannon-expansion De Morgan Boolean circuit synthesis (`synthCircuit`),
multi-output buffered circuit templates (`CircuitTemplate`), and a straight-line Boolean circuit
compiler (`microSimCircuit`) from uniform finite-stack micro-machines
(`Computability.MicroCompiled`) to `#CircuitSAT`, proving exact simulation soundness
(`microSimCircuit_eval`).

## Main declarations

- **Binary codecs & universal Boolean circuit synthesis**: `natToFinBits`, `finBitsToNat`,
  `bitsToNat_natToBits`, `binaryBitWidth`, `binaryBitWidth_pos`, `lt_two_pow_binaryBitWidth`,
  `synthSize`, `synthSize_zero`, `synthSize_succ`, `synthOut`, `synthGates`, `synthCircuit`,
  `synthCircuit_size`, `synthCircuit_eval`.
- **Multi-output buffered circuit templates**: `CircuitTemplate`, `CircuitTemplate.ofFun`,
  `CircuitTemplate.ofFun_coreSize`, `CircuitTemplate.wireSubst`, `CircuitTemplate.gateSubst`,
  `CircuitTemplate.wireSubst_evalVal`, `CircuitTemplate.gateSubst_evalVal`,
  `CircuitTemplate.gateVal_ofFun`, `wireTokPair`, `wireTokPair_castLE`,
  `CircuitTemplate.substWireTok`, `CircuitTemplate.substGateBits`, `CircuitTemplate.encodeBits`,
  `CircuitTemplate.wireTokens_subst_castLE`, `CircuitTemplate.gateTokens_subst_castLE`.
- **Micro-machine straight-line circuit compiler**: `optFinToNat`, `natToOptFin`,
  `natToOptFin_optFinToNat`, `MicroCompiled.bCtrl`, `MicroCompiled.bSym`,
  `MicroCompiled.encodeSym`, `MicroCompiled.decodeSym`, `MicroCompiled.encodeCtrl`,
  `MicroCompiled.decodeCtrl`, `MicroCompiled.ctrlTemplate`, `MicroCompiled.cellTemplate`,
  `MicroCompiled.acceptTemplate`, `microSimCircuit`, `microSimCircuit_numInputs`,
  `microSimCircuit_eval`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Computability

open Turing

/-! ### Section 1: Binary Codecs and Universal Shannon-Expansion Circuit Synthesis -/

/-- Little-endian `b`-bit binary encoding of a natural number `m` into `Fin b → Bool`. -/
def natToFinBits : ∀ (b : ℕ), ℕ → Fin b → Bool
  | 0, _, i => Fin.elim0 i
  | b + 1, m, i => Fin.cases (decide (m % 2 = 1)) (natToFinBits b (m / 2)) i

/-- Little-endian binary decoding of a bit-vector `v : Fin b → Bool` into `ℕ`. -/
def finBitsToNat : ∀ {b : ℕ}, (Fin b → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * finBitsToNat (v ∘ Fin.succ)

/-- Exact round-trip decoding for `natToFinBits` on inputs strictly below `2 ^ b`. -/
theorem bitsToNat_natToBits (b m : ℕ) (hm : m < 2 ^ b) : finBitsToNat (natToFinBits b m) = m := by
  induction b generalizing m with
  | zero =>
    have hm0 : m = 0 := by rw [pow_zero] at hm; omega
    subst hm0; rfl
  | succ b ih =>
    have hdiv : m / 2 < 2 ^ b := by rw [pow_succ'] at hm; omega
    have hsucc : (natToFinBits (b + 1) m) ∘ Fin.succ = natToFinBits b (m / 2) := rfl
    simp only [finBitsToNat, hsucc, ih (m / 2) hdiv]
    change (if decide (m % 2 = 1) then 1 else 0) + 2 * (m / 2) = m
    by_cases h : m % 2 = 1 <;> simp [h] <;> omega

/-- Computable binary bit-width `binaryBitWidth n` satisfying `n < 2 ^ binaryBitWidth n` for every
`n : ℕ`. -/
def binaryBitWidth : ℕ → ℕ
  | 0 => 1
  | n + 1 => binaryBitWidth ((n + 1) / 2) + 1
decreasing_by omega

/-- `binaryBitWidth n` is strictly positive for all `n : ℕ`. -/
lemma binaryBitWidth_pos (n : ℕ) : 0 < binaryBitWidth n := by
  unfold binaryBitWidth; split <;> omega

/-- Every natural number `n` is strictly bounded by `2 ^ binaryBitWidth n`. -/
lemma lt_two_pow_binaryBitWidth (n : ℕ) : n < 2 ^ binaryBitWidth n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => unfold binaryBitWidth; omega
    | succ m =>
      unfold binaryBitWidth
      have hsub := ih ((m + 1) / 2) (by omega)
      rw [pow_succ']
      omega

/-- Uniform gate count of the Shannon-expansion De Morgan circuit synthesizer for arity `c`. -/
def synthSize : ℕ → ℕ
  | 0 => 0
  | c + 1 => 2 * synthSize c + 4

/-- At arity `0`, `synthSize 0 = 0`. -/
@[simp, grind =] lemma synthSize_zero : synthSize 0 = 0 := rfl

/-- Recurrence for `synthSize (c + 1)`. -/
@[simp, grind =] lemma synthSize_succ (c : ℕ) : synthSize (c + 1) = 2 * synthSize c + 4 := rfl

/-- Output wire of the universal Shannon-expansion synthesizer for arity `c`. -/
def synthOut : ∀ (c : ℕ), ((Fin c → Bool) → Bool) → BooleanCircuit.Wire (Fin c) (synthSize c)
  | 0, f => .const (f Fin.elim0)
  | c + 1, _ => .gate ⟨2 * synthSize c + 3, by simp⟩

/-- Dependent gate family of the universal Shannon-expansion synthesizer for arity `c`. -/
def synthGates : ∀ (c : ℕ), ((Fin c → Bool) → Bool) →
    (k : Fin (synthSize c)) → BooleanCircuit.Gate (Fin c) k.val
  | 0, _, k => Fin.elim0 k
  | c + 1, f, k =>
    let g0 := synthGates c (fun v ↦ f (Fin.cons false v))
    let o0 := synthOut c (fun v ↦ f (Fin.cons false v))
    let g1 := synthGates c (fun v ↦ f (Fin.cons true v))
    let o1 := synthOut c (fun v ↦ f (Fin.cons true v))
    if h0 : k.val < synthSize c then (g0 ⟨k.val, h0⟩).mapInput Fin.succ
    else if h1 : k.val < 2 * synthSize c then
      let idx : Fin (synthSize c) := ⟨k.val - synthSize c, by omega⟩
      (((g1 idx).mapInput Fin.succ).shiftGates (synthSize c)).castLE (by dsimp only [idx]; omega)
    else if _ : k.val = 2 * synthSize c then .compl (.input ⟨0, by omega⟩)
    else if _ : k.val = 2 * synthSize c + 1 then
      .inf (.input ⟨0, by omega⟩)
        (((o1.mapInput Fin.succ).shiftGates (synthSize c)).castLE (by omega))
    else if _ : k.val = 2 * synthSize c + 2 then
      .inf (.gate ⟨2 * synthSize c, by omega⟩) ((o0.mapInput Fin.succ).castLE (by omega))
    else .sup (.gate ⟨2 * synthSize c + 1, by omega⟩) (.gate ⟨2 * synthSize c + 2, by omega⟩)

/-- Universal Shannon-expansion De Morgan Boolean circuit computing any fixed-arity Boolean
function `f : (Fin c → Bool) → Bool` in uniform size `synthSize c`. -/
def synthCircuit {c : ℕ} (f : (Fin c → Bool) → Bool) : BooleanCircuit.Circuit (Fin c) :=
  ⟨synthSize c, synthGates c f, synthOut c f⟩

/-- The gate count of `synthCircuit f` equals `synthSize c`. -/
@[simp, grind =] lemma synthCircuit_size {c : ℕ} (f : (Fin c → Bool) → Bool) :
    (synthCircuit f).size = synthSize c := rfl

/-- Soundness of universal Boolean circuit synthesis: `(synthCircuit f).eval v = f v`. -/
theorem synthCircuit_eval {c : ℕ} (f : (Fin c → Bool) → Bool) (v : Fin c → Bool) :
    (synthCircuit f).eval v = f v := by
  induction c with
  | zero =>
    have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hv
    simp [synthCircuit, synthOut, BooleanCircuit.Circuit.eval_def,
      BooleanCircuit.Circuit.wireVal_def]
  | succ c ih =>
    let f0 : (Fin c → Bool) → Bool := fun u ↦ f (Fin.cons false u)
    let f1 : (Fin c → Bool) → Bool := fun u ↦ f (Fin.cons true u)
    have hpre0 : ∀ (j : ℕ) (hj : j < synthSize c),
        (synthCircuit f).gateVal v ⟨j, by simp; omega⟩ =
          (synthCircuit f0).gateVal (v ∘ Fin.succ) ⟨j, hj⟩ := by
      intro j; induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro hj
        rw [BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Circuit.gateVal_eq]
        have hgk : (synthCircuit f).gates ⟨j, by simp; omega⟩ =
            ((synthCircuit f0).gates ⟨j, hj⟩).mapInput Fin.succ := by
          simp [synthCircuit, synthGates, f0, hj]
        rw [hgk, BooleanCircuit.Gate.evalVal_mapInput]
        congr 1; funext r; exact ihj r.val r.isLt (lt_trans r.isLt hj)
    have hpre1 : ∀ (j : ℕ) (hj : j < synthSize c),
        (synthCircuit f).gateVal v ⟨synthSize c + j, by simp; omega⟩ =
          (synthCircuit f1).gateVal (v ∘ Fin.succ) ⟨j, hj⟩ := by
      intro j; induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro hj
        rw [BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Circuit.gateVal_eq]
        have hgk : (synthCircuit f).gates ⟨synthSize c + j, by simp; omega⟩ =
            ((((synthCircuit f1).gates ⟨j, hj⟩).mapInput Fin.succ).shiftGates
              (synthSize c)).castLE le_rfl := by
          have h1 : ¬ (synthSize c + j < synthSize c) := by omega
          have h2 : synthSize c + j < 2 * synthSize c := by omega
          simp only [synthCircuit, synthGates, h1, h2, ↓reduceDIte]
          have hfin : (⟨synthSize c + j - synthSize c, by omega⟩ : Fin (synthSize c)) = ⟨j, hj⟩ :=
            Fin.ext (by dsimp only; omega)
          have hgen : ∀ (r' : Fin (synthSize c)) (hr : r' = ⟨j, hj⟩)
              (hle : synthSize c + r'.val ≤ synthSize c + j),
              (((synthGates c f1 r').mapInput Fin.succ).shiftGates (synthSize c)).castLE hle =
              ((((synthCircuit f1).gates ⟨j, hj⟩).mapInput Fin.succ).shiftGates
                (synthSize c)).castLE le_rfl := by
            rintro _ rfl _; rfl
          exact hgen _ hfin _
        rw [hgk, BooleanCircuit.Gate.evalVal_castLE, BooleanCircuit.Gate.evalVal_shiftGates,
          BooleanCircuit.Gate.evalVal_mapInput]
        congr 1; funext r; exact ihj r.val r.isLt (lt_trans r.isLt hj)
    have hle0 : synthSize c ≤ (synthCircuit f).size := by
      change synthSize c ≤ 2 * synthSize c + 4; omega
    have ho0 : (synthCircuit f).wireVal v hle0
        (BooleanCircuit.Wire.mapInput Fin.succ (synthOut c f0)) = f0 (v ∘ Fin.succ) := by
      rw [← ih f0 (v ∘ Fin.succ), BooleanCircuit.Circuit.eval_def,
        BooleanCircuit.Circuit.wireVal_def, BooleanCircuit.Circuit.wireVal_def]
      change (BooleanCircuit.Wire.mapInput Fin.succ (synthOut c f0)).evalVal v _ =
        (synthOut c f0).evalVal (v ∘ Fin.succ) _
      rw [BooleanCircuit.Wire.evalVal_mapInput]
      congr 1; funext r; exact hpre0 r.val r.isLt
    have hle1 : synthSize c + synthSize c ≤ (synthCircuit f).size := by
      change synthSize c + synthSize c ≤ 2 * synthSize c + 4; omega
    have ho1 : (synthCircuit f).wireVal v hle1
        (BooleanCircuit.Wire.shiftGates (synthSize c)
          (BooleanCircuit.Wire.mapInput Fin.succ (synthOut c f1))) = f1 (v ∘ Fin.succ) := by
      rw [← ih f1 (v ∘ Fin.succ), BooleanCircuit.Circuit.eval_def,
        BooleanCircuit.Circuit.wireVal_def, BooleanCircuit.Circuit.wireVal_def]
      change (BooleanCircuit.Wire.shiftGates (synthSize c)
        (BooleanCircuit.Wire.mapInput Fin.succ (synthOut c f1))).evalVal v _ =
        (synthOut c f1).evalVal (v ∘ Fin.succ) _
      rw [BooleanCircuit.Wire.evalVal_shiftGates, BooleanCircuit.Wire.evalVal_mapInput]
      congr 1; funext r; exact hpre1 r.val r.isLt
    have hg0 : (synthCircuit f).gateVal v ⟨2 * synthSize c, by simp⟩ = !(v 0) := by
      rw [BooleanCircuit.Circuit.gateVal_eq]
      have hgk : synthGates (c + 1) f ⟨2 * synthSize c, by simp⟩ =
          .compl (.input ⟨0, by omega⟩) := by
        simp only [synthGates, show ¬ (2 * synthSize c < synthSize c) by omega, ↓reduceDIte,
          lt_self_iff_false]
      change (synthGates (c + 1) f ⟨2 * synthSize c, _⟩).evalVal v _ = _
      rw [hgk]; rfl
    have hg1 : (synthCircuit f).gateVal v ⟨2 * synthSize c + 1, by simp⟩ =
        (v 0 && f1 (v ∘ Fin.succ)) := by
      rw [BooleanCircuit.Circuit.gateVal_eq]
      have hgk : synthGates (c + 1) f ⟨2 * synthSize c + 1, by simp⟩ =
          .inf (.input ⟨0, by omega⟩) ((((synthOut c f1).mapInput Fin.succ).shiftGates
            (synthSize c)).castLE (by dsimp only; omega)) := by
        simp only [synthGates, show ¬ (2 * synthSize c + 1 < synthSize c) by omega,
          show ¬ (2 * synthSize c + 1 < 2 * synthSize c) by omega,
          show ¬ (2 * synthSize c + 1 = 2 * synthSize c) by omega, ↓reduceDIte]
        rfl
      change (synthGates (c + 1) f ⟨2 * synthSize c + 1, _⟩).evalVal v _ = _
      rw [hgk, BooleanCircuit.Gate.evalVal_inf, BooleanCircuit.Wire.evalVal_input,
        BooleanCircuit.Wire.evalVal_castLE]
      change (v 0 && (synthCircuit f).wireVal v hle1 _) = _
      rw [ho1]
    have hg2 : (synthCircuit f).gateVal v ⟨2 * synthSize c + 2, by simp⟩ =
        (!(v 0) && f0 (v ∘ Fin.succ)) := by
      rw [BooleanCircuit.Circuit.gateVal_eq]
      have hgk : synthGates (c + 1) f ⟨2 * synthSize c + 2, by simp⟩ =
          .inf (.gate ⟨2 * synthSize c, by dsimp only; omega⟩)
            (((synthOut c f0).mapInput Fin.succ).castLE (by dsimp only; omega)) := by
        simp only [synthGates, show ¬ (2 * synthSize c + 2 < synthSize c) by omega,
          show ¬ (2 * synthSize c + 2 < 2 * synthSize c) by omega,
          show ¬ (2 * synthSize c + 2 = 2 * synthSize c) by omega,
          show ¬ (2 * synthSize c + 2 = 2 * synthSize c + 1) by omega, ↓reduceDIte]
        rfl
      change (synthGates (c + 1) f ⟨2 * synthSize c + 2, _⟩).evalVal v _ = _
      rw [hgk, BooleanCircuit.Gate.evalVal_inf, BooleanCircuit.Wire.evalVal_gate,
        BooleanCircuit.Wire.evalVal_castLE]
      change ((synthCircuit f).gateVal v ⟨2 * synthSize c, _⟩ &&
        (synthCircuit f).wireVal v hle0 _) = _
      rw [hg0, ho0]
    have hcons : Fin.cons (v 0) (v ∘ Fin.succ) = v := funext (Fin.cases rfl fun _ ↦ rfl)
    rw [BooleanCircuit.Circuit.eval_def]
    change (synthCircuit f).gateVal v ⟨2 * synthSize c + 3, by simp⟩ = f v
    rw [BooleanCircuit.Circuit.gateVal_eq]
    have hgk : synthGates (c + 1) f ⟨2 * synthSize c + 3, by simp⟩ =
        .sup (.gate ⟨2 * synthSize c + 1, by dsimp only; omega⟩)
          (.gate ⟨2 * synthSize c + 2, by dsimp only; omega⟩) := by
      simp only [synthGates, show ¬ (2 * synthSize c + 3 < synthSize c) by omega,
        show ¬ (2 * synthSize c + 3 < 2 * synthSize c) by omega,
        show ¬ (2 * synthSize c + 3 = 2 * synthSize c) by omega,
        show ¬ (2 * synthSize c + 3 = 2 * synthSize c + 1) by omega,
        show ¬ (2 * synthSize c + 3 = 2 * synthSize c + 2) by omega, ↓reduceDIte]
    change (synthGates (c + 1) f ⟨2 * synthSize c + 3, _⟩).evalVal v _ = _
    rw [hgk, BooleanCircuit.Gate.evalVal_sup, BooleanCircuit.Wire.evalVal_gate,
      BooleanCircuit.Wire.evalVal_gate]
    change ((synthCircuit f).gateVal v ⟨2 * synthSize c + 1, _⟩ ||
      (synthCircuit f).gateVal v ⟨2 * synthSize c + 2, _⟩) = f v
    rw [hg1, hg2]
    cases hv0 : v 0 <;> [ (simpa [f0, hv0] using congrArg f hcons);
      (simpa [f1, hv0] using congrArg f hcons) ]

/-! ### Section 2: Multi-Output Buffered Circuit Templates and Substitution -/

/-- A multi-output straight-line De Morgan circuit template with `inArity` inputs, `coreSize`
internal computation gates, and `outArity` contiguous terminal buffer gates at indices
`coreSize, ..., coreSize + outArity - 1`. -/
structure CircuitTemplate (inArity outArity : ℕ) where
  /-- Number of internal computation gates preceding the `outArity` output buffer gates. -/
  coreSize : ℕ
  /-- Dependent gate sequence of total length `coreSize + outArity`. -/
  gates : (k : Fin (coreSize + outArity)) → BooleanCircuit.Gate (Fin inArity) k.val

/-- Compiles any fixed-arity vector Boolean function
`F : (Fin inArity → Bool) → Fin outArity → Bool` into a `CircuitTemplate inArity outArity`
with `coreSize = outArity * synthSize inArity`. -/
def CircuitTemplate.ofFun {inArity outArity : ℕ}
    (F : (Fin inArity → Bool) → (Fin outArity → Bool)) : CircuitTemplate inArity outArity where
  coreSize := outArity * synthSize inArity
  gates k :=
    if hk : k.val < outArity * synthSize inArity then
      have hs : 0 < synthSize inArity := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
      let b : Fin outArity := ⟨k.val / synthSize inArity, (Nat.div_lt_iff_lt_mul hs).mpr hk⟩
      let r : Fin (synthSize inArity) := ⟨k.val % synthSize inArity, Nat.mod_lt _ hs⟩
      let g := synthGates inArity (fun v ↦ F v b) r
      have heq : b.val * synthSize inArity + r.val = k.val := by
        dsimp only [b, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod k.val (synthSize inArity)
      (g.shiftGates (b.val * synthSize inArity)).castLE (le_of_eq heq)
    else
      have hb_lt : k.val - outArity * synthSize inArity < outArity := by have := k.isLt; omega
      let b : Fin outArity := ⟨k.val - outArity * synthSize inArity, hb_lt⟩
      let o := synthOut inArity (fun v ↦ F v b)
      have hle : b.val * synthSize inArity + synthSize inArity ≤ k.val := by
        have hm := Nat.mul_le_mul_right (synthSize inArity)
          (show (k.val - outArity * synthSize inArity) + 1 ≤ outArity by omega)
        rw [Nat.add_one_mul] at hm; dsimp only [b]; omega
      let w := (o.shiftGates (b.val * synthSize inArity)).castLE hle
      .inf w w

/-- The `coreSize` of `CircuitTemplate.ofFun F` is `outArity * synthSize inArity`. -/
@[simp, grind =] lemma CircuitTemplate.ofFun_coreSize {inArity outArity : ℕ}
    (F : (Fin inArity → Bool) → (Fin outArity → Bool)) :
    (CircuitTemplate.ofFun F).coreSize = outArity * synthSize inArity := rfl

/-- Substitutes a stage-`base` input wire vector `inWires` into a template wire at stage `g`,
producing a wire at stage `base + g`. -/
def CircuitTemplate.wireSubst {inArity q base g : ℕ}
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base) :
    BooleanCircuit.Wire (Fin inArity) g → BooleanCircuit.Wire (Fin q) (base + g)
  | .const b => .const b
  | .input i => (inWires i).castLE (Nat.le_add_right base g)
  | .gate j => .gate ⟨base + j.val, by omega⟩

/-- Substitutes `inWires` into a template gate at stage `g`, yielding a gate at stage `base + g`. -/
def CircuitTemplate.gateSubst {inArity q base g : ℕ}
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base) :
    BooleanCircuit.Gate (Fin inArity) g → BooleanCircuit.Gate (Fin q) (base + g)
  | .compl w => .compl (CircuitTemplate.wireSubst inWires w)
  | .inf w₁ w₂ => .inf (CircuitTemplate.wireSubst inWires w₁) (CircuitTemplate.wireSubst inWires w₂)
  | .sup w₁ w₂ => .sup (CircuitTemplate.wireSubst inWires w₁) (CircuitTemplate.wireSubst inWires w₂)

/-- Evaluation identity for `CircuitTemplate.wireSubst`. -/
lemma CircuitTemplate.wireSubst_evalVal {inArity q base g : ℕ}
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base) (x : Fin q → Bool)
    (prev : Fin (base + g) → Bool) (w : BooleanCircuit.Wire (Fin inArity) g) :
    (CircuitTemplate.wireSubst inWires w).evalVal x prev =
      w.evalVal (fun i ↦ (inWires i).evalVal x (fun j ↦ prev ⟨j.val, by omega⟩))
        (fun j ↦ prev ⟨base + j.val, by omega⟩) := by
  cases w with
  | const b => cases b <;> rfl
  | input i => simp [CircuitTemplate.wireSubst]; rfl
  | gate j => rfl

/-- Evaluation identity for `CircuitTemplate.gateSubst`. -/
lemma CircuitTemplate.gateSubst_evalVal {inArity q base g : ℕ}
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base) (x : Fin q → Bool)
    (prev : Fin (base + g) → Bool) (gt : BooleanCircuit.Gate (Fin inArity) g) :
    (CircuitTemplate.gateSubst inWires gt).evalVal x prev =
      gt.evalVal (fun i ↦ (inWires i).evalVal x (fun j ↦ prev ⟨j.val, by omega⟩))
        (fun j ↦ prev ⟨base + j.val, by omega⟩) := by
  cases gt <;> simp [CircuitTemplate.gateSubst, CircuitTemplate.wireSubst_evalVal]

/-- Soundness of `CircuitTemplate.ofFun` embedded at offset `base` inside an ambient circuit `C`. -/
lemma CircuitTemplate.gateVal_ofFun {inArity outArity q base : ℕ}
    (F : (Fin inArity → Bool) → (Fin outArity → Bool)) (C : BooleanCircuit.Circuit (Fin q))
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base)
    (hsize : base + (outArity * synthSize inArity + outArity) ≤ C.size)
    (hgates : ∀ r : Fin (outArity * synthSize inArity + outArity),
      C.gates ⟨base + r.val, by omega⟩ =
        (CircuitTemplate.gateSubst inWires ((CircuitTemplate.ofFun F).gates r)).castLE le_rfl)
    (x : Fin q → Bool) (b : Fin outArity) :
    C.gateVal x ⟨base + outArity * synthSize inArity + b.val, by omega⟩ =
      F (fun i ↦ C.wireVal x (by omega) (inWires i)) b := by
  let v : Fin inArity → Bool := fun i ↦ C.wireVal x (by omega) (inWires i)
  have hlt_core (r : ℕ) (hr : r < synthSize inArity) :
      b.val * synthSize inArity + r < outArity * synthSize inArity :=
    calc b.val * synthSize inArity + r < b.val * synthSize inArity + synthSize inArity :=
          Nat.add_lt_add_left hr _
      _ = (b.val + 1) * synthSize inArity := by rw [Nat.add_one_mul]
      _ ≤ outArity * synthSize inArity := Nat.mul_le_mul_right _ b.isLt
  have hcore : ∀ (r : ℕ) (hr : r < synthSize inArity),
      C.gateVal x ⟨base + (b.val * synthSize inArity + r), by
        have := hlt_core r hr; omega⟩ =
        (synthCircuit (fun u ↦ F u b)).gateVal v ⟨r, hr⟩ := by
    intro r; induction r using Nat.strongRecOn with
    | ind r ihr =>
      intro hr
      have hklt : b.val * synthSize inArity + r < outArity * synthSize inArity := hlt_core r hr
      let k : Fin (outArity * synthSize inArity + outArity) :=
        ⟨b.val * synthSize inArity + r, by omega⟩
      have hdiv : k.val / synthSize inArity = b.val := by
        dsimp only [k]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr,
          Nat.add_zero]
      have hmod : k.val % synthSize inArity = r := by
        dsimp only [k]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have htk : (CircuitTemplate.ofFun F).gates k =
          ((synthGates inArity (fun u ↦ F u b) ⟨r, hr⟩).shiftGates
            (b.val * synthSize inArity)).castLE (by dsimp [k]; omega) := by
        change (if hk : k.val < outArity * synthSize inArity then _ else _) = _
        rw [dite_eq_left hklt]
        have hbfin : (⟨k.val / synthSize inArity,
            (Nat.div_lt_iff_lt_mul (by omega)).mpr hklt⟩ : Fin outArity) = b := Fin.ext hdiv
        have hrfin : (⟨k.val % synthSize inArity, Nat.mod_lt _ (by omega)⟩ :
            Fin (synthSize inArity)) = ⟨r, hr⟩ := Fin.ext hmod
        have hcast : ∀ (b' : Fin outArity) (r' : Fin (synthSize inArity))
            (h1 : b' = b) (h2 : r' = ⟨r, hr⟩)
            (hle₁ : b'.val * synthSize inArity + r'.val ≤ k.val)
            (hle₂ : b.val * synthSize inArity + r ≤ k.val),
            ((synthGates inArity (fun u ↦ F u b') r').shiftGates
              (b'.val * synthSize inArity)).castLE hle₁ =
              ((synthGates inArity (fun u ↦ F u b) ⟨r, hr⟩).shiftGates
                (b.val * synthSize inArity)).castLE hle₂ := by
          rintro _ _ rfl rfl _ _; rfl
        exact hcast _ _ hbfin hrfin _ _
      rw [BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Circuit.gateVal_eq]
      have hgk := hgates k
      rw [htk] at hgk
      rw [hgk, BooleanCircuit.Gate.evalVal_castLE, CircuitTemplate.gateSubst_evalVal,
        BooleanCircuit.Gate.evalVal_castLE, BooleanCircuit.Gate.evalVal_shiftGates]
      congr 1
      funext j; exact ihr j.val j.isLt (lt_trans j.isLt hr)
  let kb : Fin (outArity * synthSize inArity + outArity) :=
    ⟨outArity * synthSize inArity + b.val, by omega⟩
  have hle_kb : b.val * synthSize inArity + synthSize inArity ≤ kb.val := by
    have hm := Nat.mul_le_mul_right (synthSize inArity) b.isLt
    rw [Nat.add_one_mul] at hm; dsimp only [kb]; omega
  have htkb : (CircuitTemplate.ofFun F).gates kb =
      .inf (((synthOut inArity (fun u ↦ F u b)).shiftGates
          (b.val * synthSize inArity)).castLE hle_kb)
        (((synthOut inArity (fun u ↦ F u b)).shiftGates
          (b.val * synthSize inArity)).castLE hle_kb) := by
    have hnot : ¬ (kb.val < outArity * synthSize inArity) := by dsimp [kb]; omega
    change (if hk : kb.val < outArity * synthSize inArity then _ else _) = _
    rw [dite_eq_right hnot]
    have hbfin : (⟨kb.val - outArity * synthSize inArity, by dsimp [kb]; omega⟩ :
        Fin outArity) = b := Fin.ext (by dsimp [kb]; omega)
    have hcast : ∀ (b' : Fin outArity) (_ : b' = b)
        (hle₁ : b'.val * synthSize inArity + synthSize inArity ≤ kb.val)
        (hle₂ : b.val * synthSize inArity + synthSize inArity ≤ kb.val),
        let w₁ := ((synthOut inArity fun u ↦ F u b').shiftGates
          (b'.val * synthSize inArity)).castLE hle₁
        let w₂ := ((synthOut inArity fun u ↦ F u b).shiftGates
          (b.val * synthSize inArity)).castLE hle₂
        BooleanCircuit.Gate.inf w₁ w₁ = BooleanCircuit.Gate.inf w₂ w₂ := by
      rintro _ rfl _ _; rfl
    exact hcast _ hbfin _ _
  have hgate_idx : (⟨base + outArity * synthSize inArity + b.val, by omega⟩ : Fin C.size) =
      ⟨base + kb.val, by omega⟩ := Fin.ext (by dsimp [kb]; omega)
  rw [hgate_idx, BooleanCircuit.Circuit.gateVal_eq]
  have hgk := hgates kb
  rw [htkb] at hgk
  rw [hgk, BooleanCircuit.Gate.evalVal_castLE, CircuitTemplate.gateSubst_evalVal,
    BooleanCircuit.Gate.evalVal_inf, BooleanCircuit.Wire.evalVal_castLE,
    BooleanCircuit.Wire.evalVal_shiftGates]
  have heval : (synthOut inArity (fun u ↦ F u b)).evalVal v
      (fun j ↦ C.gateVal x ⟨base + (b.val * synthSize inArity + j.val), by
        have := hlt_core j.val j.isLt; omega⟩) = F v b := by
    have hcongr : (fun j : Fin (synthSize inArity) ↦
        C.gateVal x ⟨base + (b.val * synthSize inArity + j.val), by
          have := hlt_core j.val j.isLt; omega⟩) =
        (fun j : Fin (synthSize inArity) ↦
          (synthCircuit (fun u ↦ F u b)).gateVal v j) := funext fun j ↦ hcore j.val j.isLt
    rw [hcongr]
    exact synthCircuit_eval (fun u ↦ F u b) v
  dsimp only [Fin.castLE]
  exact (congrArg₂ and heval heval).trans (Bool.and_self _)

/-- Pair `(tag, idx)` of natural-number tokens encoding a stage-`k` wire. -/
def wireTokPair {q k : ℕ} : BooleanCircuit.Wire (Fin q) k → ℕ × ℕ
  | .const b => (0, cond b 1 0)
  | .input i => (1, i.val)
  | .gate j => (2, j.val)

@[simp, grind =] lemma wireTokPair_const {q k : ℕ} (b : Bool) :
    wireTokPair (.const b : BooleanCircuit.Wire (Fin q) k) = (0, cond b 1 0) := rfl

@[simp, grind =] lemma wireTokPair_input {q k : ℕ} (i : Fin q) :
    wireTokPair (.input i : BooleanCircuit.Wire (Fin q) k) = (1, i.val) := rfl

@[simp, grind =] lemma wireTokPair_gate {q k : ℕ} (j : Fin k) :
    wireTokPair (.gate j : BooleanCircuit.Wire (Fin q) k) = (2, j.val) := rfl

/-- `wireTokPair` is invariant under `Wire.castLE`. -/
@[simp, grind =] lemma wireTokPair_castLE {q k m : ℕ} (h : k ≤ m)
    (w : BooleanCircuit.Wire (Fin q) k) :
    wireTokPair (w.castLE h) = wireTokPair w := by cases w <;> rfl

/-- Token pair of a substituted template wire at base offset `base`. -/
def CircuitTemplate.substWireTok {inArity g : ℕ} (base : ℕ) (inTok : Fin inArity → ℕ × ℕ) :
    BooleanCircuit.Wire (Fin inArity) g → ℕ × ℕ
  | .const b => (0, cond b 1 0)
  | .input i => inTok i
  | .gate j => (2, base + j.val)

/-- Bit-stream encoding of a single substituted template gate at base offset `base`. -/
def CircuitTemplate.substGateBits {inArity g : ℕ} (base : ℕ) (inTok : Fin inArity → ℕ × ℕ) :
    BooleanCircuit.Gate (Fin inArity) g → List Bool
  | .compl w =>
    let p := CircuitTemplate.substWireTok base inTok w
    encodeUnaryToken 0 ++ encodeUnaryToken p.1 ++ encodeUnaryToken p.2 ++
      encodeUnaryToken 0 ++ encodeUnaryToken 0
  | .inf w₁ w₂ =>
    let p₁ := CircuitTemplate.substWireTok base inTok w₁
    let p₂ := CircuitTemplate.substWireTok base inTok w₂
    encodeUnaryToken 1 ++ encodeUnaryToken p₁.1 ++ encodeUnaryToken p₁.2 ++
      encodeUnaryToken p₂.1 ++ encodeUnaryToken p₂.2
  | .sup w₁ w₂ =>
    let p₁ := CircuitTemplate.substWireTok base inTok w₁
    let p₂ := CircuitTemplate.substWireTok base inTok w₂
    encodeUnaryToken 2 ++ encodeUnaryToken p₁.1 ++ encodeUnaryToken p₁.2 ++
      encodeUnaryToken p₂.1 ++ encodeUnaryToken p₂.2

/-- Bit-stream encoding of all `coreSize + outArity` gates of a `CircuitTemplate` at `base`. -/
def CircuitTemplate.encodeBits {inArity outArity : ℕ} (T : CircuitTemplate inArity outArity)
    (base : ℕ) (inTok : Fin inArity → ℕ × ℕ) : List Bool :=
  (List.finRange (T.coreSize + outArity)).flatMap fun g ↦
    CircuitTemplate.substGateBits base inTok (T.gates g)

lemma CircuitTemplate.encodeBits_def {inArity outArity : ℕ} (T : CircuitTemplate inArity outArity)
    (base : ℕ) (inTok : Fin inArity → ℕ × ℕ) :
    T.encodeBits base inTok = (List.finRange (T.coreSize + outArity)).flatMap fun g ↦
      CircuitTemplate.substGateBits base inTok (T.gates g) := rfl

/-- `wireTokens` of a `castLE`-embedded substituted wire equals `substWireTok`. -/
lemma CircuitTemplate.wireTokens_subst_castLE {inArity q base g m : ℕ}
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base) (h : base + g ≤ m)
    (w : BooleanCircuit.Wire (Fin inArity) g) :
    wireTokens ((CircuitTemplate.wireSubst inWires w).castLE h) =
      [(CircuitTemplate.substWireTok base (fun i ↦ wireTokPair (inWires i)) w).1,
       (CircuitTemplate.substWireTok base (fun i ↦ wireTokPair (inWires i)) w).2] := by
  cases w with
  | const b => rfl
  | input i =>
    simp only [CircuitTemplate.wireSubst, BooleanCircuit.Wire.castLE_castLE,
      CircuitTemplate.substWireTok]
    cases inWires i <;> rfl
  | gate j => rfl

/-- Unary-token bit-stream of a `castLE`-embedded substituted gate equals `substGateBits`. -/
lemma CircuitTemplate.gateTokens_subst_castLE {inArity q base g m : ℕ}
    (inWires : Fin inArity → BooleanCircuit.Wire (Fin q) base) (h : base + g ≤ m)
    (gt : BooleanCircuit.Gate (Fin inArity) g) :
    (gateTokens ((CircuitTemplate.gateSubst inWires gt).castLE h)).flatMap encodeUnaryToken =
      CircuitTemplate.substGateBits base (fun i ↦ wireTokPair (inWires i)) gt := by
  cases gt <;>
    simp [CircuitTemplate.gateSubst, CircuitTemplate.wireTokens_subst_castLE,
      CircuitTemplate.substGateBits, List.append_assoc]

/-! ### Section 3: Micro-Machine Bit-Encoding, Transition Templates, and Circuit Compiler -/

/-- Encodes `Option (Fin N)` into `{0, ..., N}` with `none ↦ 0` and `some i ↦ i + 1`. -/
def optFinToNat {N : ℕ} : Option (Fin N) → ℕ
  | none => 0 | some i => i.val + 1

/-- Decodes `{1, ..., N}` back to `some ⟨m - 1, _⟩`, mapping all other naturals to `none`. -/
def natToOptFin (N m : ℕ) : Option (Fin N) :=
  if h : 1 ≤ m ∧ m ≤ N then some ⟨m - 1, by omega⟩ else none

/-- Round-trip identity for `optFinToNat` and `natToOptFin`. -/
@[simp, grind =] lemma natToOptFin_optFinToNat {N : ℕ} (o : Option (Fin N)) :
    natToOptFin N (optFinToNat o) = o := by
  cases o with
  | none => simp [optFinToNat, natToOptFin]
  | some i =>
    have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ N := ⟨by omega, i.isLt⟩
    simp [optFinToNat, natToOptFin, h1]

namespace MicroCompiled

variable {tm : FinTM2}

/-- Fixed bit-width encoding the control state `(Option (Fin M.nPC), Fin M.nσ)`. -/
def bCtrl (M : MicroCompiled tm) : ℕ := binaryBitWidth ((M.nPC + 1) * M.nσ)

/-- Fixed bit-width encoding an optional stack symbol `Option (Fin M.C)`. -/
def bSym (M : MicroCompiled tm) : ℕ := binaryBitWidth (M.C + 1)

/-- `M.bCtrl` is strictly positive. -/
lemma bCtrl_pos (M : MicroCompiled tm) : 0 < M.bCtrl := binaryBitWidth_pos _

/-- `M.bSym` is strictly positive. -/
lemma bSym_pos (M : MicroCompiled tm) : 0 < M.bSym := binaryBitWidth_pos _

/-- Binary bit-vector encoding of an optional stack symbol `Option (Fin M.C)`. -/
def encodeSym (M : MicroCompiled tm) (o : Option (Fin M.C)) : Fin M.bSym → Bool :=
  natToFinBits M.bSym (optFinToNat o)

/-- Binary bit-vector decoding of an optional stack symbol `Option (Fin M.C)`. -/
def decodeSym (M : MicroCompiled tm) (v : Fin M.bSym → Bool) : Option (Fin M.C) :=
  natToOptFin M.C (finBitsToNat v)

/-- Round-trip decoding for `MicroCompiled.encodeSym`. -/
@[simp, grind =] lemma decodeSym_encodeSym (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    M.decodeSym (M.encodeSym o) = o := by
  have hopt : optFinToNat o < M.C + 1 := by
    cases o with
    | none => exact Nat.succ_pos _
    | some i => exact Nat.succ_lt_succ i.isLt
  have hlt : optFinToNat o < 2 ^ M.bSym := lt_trans hopt (lt_two_pow_binaryBitWidth (M.C + 1))
  rw [decodeSym, encodeSym, bitsToNat_natToBits _ _ hlt, natToOptFin_optFinToNat]

/-- Binary bit-vector encoding of a micro-machine control state. -/
def encodeCtrl (M : MicroCompiled tm) (c : Option (Fin M.nPC) × Fin M.nσ) :
    Fin M.bCtrl → Bool :=
  natToFinBits M.bCtrl (optFinToNat c.1 * M.nσ + c.2.val)

/-- Binary bit-vector decoding of a micro-machine control state. -/
def decodeCtrl (M : MicroCompiled tm) (v : Fin M.bCtrl → Bool) :
    Option (Fin M.nPC) × Fin M.nσ :=
  let m := finBitsToNat v
  have hσ : 0 < M.nσ := Nat.pos_of_ne_zero fun h0 ↦ by have := M.vInit.isLt; omega
  (natToOptFin M.nPC (m / M.nσ), ⟨m % M.nσ, Nat.mod_lt _ hσ⟩)

/-- Round-trip decoding for `MicroCompiled.encodeCtrl`. -/
@[simp, grind =] lemma decodeCtrl_encodeCtrl (M : MicroCompiled tm)
    (c : Option (Fin M.nPC) × Fin M.nσ) :
    M.decodeCtrl (M.encodeCtrl c) = c := by
  have hσ : 0 < M.nσ := Nat.pos_of_ne_zero fun h0 ↦ by have := M.vInit.isLt; omega
  have hopt : optFinToNat c.1 < M.nPC + 1 := by
    cases c.1 with
    | none => exact Nat.succ_pos _
    | some i => exact Nat.succ_lt_succ i.isLt
  have hlt1 : optFinToNat c.1 * M.nσ + c.2.val < (M.nPC + 1) * M.nσ :=
    calc optFinToNat c.1 * M.nσ + c.2.val < optFinToNat c.1 * M.nσ + M.nσ :=
          Nat.add_lt_add_left c.2.isLt _
      _ = (optFinToNat c.1 + 1) * M.nσ := by rw [Nat.add_one_mul]
      _ ≤ (M.nPC + 1) * M.nσ := Nat.mul_le_mul_right M.nσ hopt
  have hlt : optFinToNat c.1 * M.nσ + c.2.val < 2 ^ M.bCtrl :=
    lt_trans hlt1 (lt_two_pow_binaryBitWidth _)
  have hbits : finBitsToNat (M.encodeCtrl c) = optFinToNat c.1 * M.nσ + c.2.val :=
    bitsToNat_natToBits _ _ hlt
  have hd : finBitsToNat (M.encodeCtrl c) / M.nσ = optFinToNat c.1 := by
    rw [hbits, Nat.mul_comm, Nat.mul_add_div hσ, Nat.div_eq_of_lt c.2.isLt, Nat.add_zero]
  have hm : finBitsToNat (M.encodeCtrl c) % M.nσ = c.2.val := by
    rw [hbits, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.2.isLt]
  exact Prod.ext (by dsimp [decodeCtrl]; rw [hd, natToOptFin_optFinToNat])
    (Fin.ext (by dsimp [decodeCtrl]; exact hm))

/-- Input bit-arity of the per-step control transition template. -/
def ctrlInArity (M : MicroCompiled tm) : ℕ := M.bCtrl + M.nK * M.bSym

/-- Input bit-arity of the per-cell stack transition template. -/
def cellInArity (M : MicroCompiled tm) : ℕ := 1 + M.bCtrl + 3 * M.bSym

lemma cellInArity_def (M : MicroCompiled tm) : M.cellInArity = 1 + M.bCtrl + 3 * M.bSym := rfl

/-- Input bit-arity of the terminal acceptance check template. -/
def acceptInArity (M : MicroCompiled tm) : ℕ := M.bCtrl + M.bSym

/-- Boolean transition function updating the control state from `(ctrl, heads)`. -/
def ctrlStepFn (M : MicroCompiled tm) (v : Fin M.ctrlInArity → Bool) :
    Fin M.bCtrl → Bool :=
  let c := M.decodeCtrl (fun b ↦ v ⟨b.val, by have := b.isLt; simp [ctrlInArity]; omega⟩)
  let heads : Fin M.nK → Option (Fin M.C) := fun k ↦
    M.decodeSym fun b ↦ v ⟨M.bCtrl + k.val * M.bSym + b.val, by
      have hk : k.val * M.bSym + b.val < M.nK * M.bSym :=
        calc k.val * M.bSym + b.val < k.val * M.bSym + M.bSym := Nat.add_lt_add_left b.isLt _
          _ = (k.val + 1) * M.bSym := by rw [Nat.add_one_mul]
          _ ≤ M.nK * M.bSym := Nat.mul_le_mul_right _ k.isLt
      simp [ctrlInArity]; omega⟩
  let hSym := match c.1 with
    | none => none
    | some pc =>
      match M.prog pc with
      | .peek k _ _ | .pop k _ _ => heads k
      | _ => none
  M.encodeCtrl (microStepCtrl M.prog c.1 c.2 hSym)

/-- Boolean transition function updating cell `j` of stack `k` from `(isZero, ctrl, L, cur, R)`. -/
def cellStepFn (M : MicroCompiled tm) (k : Fin M.nK)
    (v : Fin M.cellInArity → Bool) : Fin M.bSym → Bool :=
  let isZero := v ⟨0, by simp [cellInArity]⟩
  let c := M.decodeCtrl (fun b ↦ v ⟨1 + b.val, by have := b.isLt; simp [cellInArity]; omega⟩)
  let leftS := M.decodeSym (fun b ↦ v ⟨1 + M.bCtrl + b.val, by
    have := b.isLt; simp [cellInArity]; omega⟩)
  let curS := M.decodeSym (fun b ↦ v ⟨1 + M.bCtrl + M.bSym + b.val, by
    have := b.isLt; simp [cellInArity]; omega⟩)
  let rightS :=
    M.decodeSym (fun b ↦ v ⟨1 + M.bCtrl + 2 * M.bSym + b.val, by
      have := b.isLt; simp [cellInArity]; omega⟩)
  let nextS := match c.1 with
    | none => curS
    | some pc =>
      match M.prog pc with
      | .push k' f _ => if k' = k then (if isZero then some (f c.2) else leftS) else curS
      | .pop k' _ _ => if k' = k then rightS else curS
      | _ => curS
  M.encodeSym nextS

/-- Boolean acceptance function checking halted control (`none`) and `isAcceptSym` on stack `k₁`. -/
def acceptStepFn (M : MicroCompiled tm) (isAcceptSym : Option (Fin M.C) → Bool)
    (v : Fin M.acceptInArity → Bool) : Fin 1 → Bool :=
  let c := M.decodeCtrl (fun b ↦ v ⟨b.val, by
    have := b.isLt; simp only [acceptInArity]; omega⟩)
  let topS := M.decodeSym (fun b ↦ v ⟨M.bCtrl + b.val, by
    have := b.isLt; simp only [acceptInArity]; omega⟩)
  fun _ ↦ c.1.isNone && isAcceptSym topS

/-- Circuit template for the per-step control transition. -/
def ctrlTemplate (M : MicroCompiled tm) : CircuitTemplate M.ctrlInArity M.bCtrl :=
  CircuitTemplate.ofFun M.ctrlStepFn

/-- Circuit template for the per-cell transition on stack `k`. -/
def cellTemplate (M : MicroCompiled tm) (k : Fin M.nK) :
    CircuitTemplate M.cellInArity M.bSym :=
  CircuitTemplate.ofFun (M.cellStepFn k)

/-- Circuit template for the terminal acceptance check. -/
def acceptTemplate (M : MicroCompiled tm) (isAcceptSym : Option (Fin M.C) → Bool) :
    CircuitTemplate M.acceptInArity 1 :=
  CircuitTemplate.ofFun (M.acceptStepFn isAcceptSym)

/-- Internal core gate count of `M.ctrlTemplate`. -/
def ctrlCoreSz (M : MicroCompiled tm) : ℕ := M.bCtrl * synthSize M.ctrlInArity

/-- Total gate count of `M.ctrlTemplate`. -/
def ctrlSz (M : MicroCompiled tm) : ℕ := M.ctrlCoreSz + M.bCtrl

/-- Internal core gate count of `M.cellTemplate k`. -/
def cellCoreSz (M : MicroCompiled tm) : ℕ := M.bSym * synthSize M.cellInArity

/-- Total gate count of `M.cellTemplate k`. -/
def cellSz (M : MicroCompiled tm) : ℕ := M.cellCoreSz + M.bSym

/-- Internal core gate count of `M.acceptTemplate`. -/
def acceptCoreSz (M : MicroCompiled tm) : ℕ := 1 * synthSize M.acceptInArity

/-- Total gate count of `M.acceptTemplate`. -/
def acceptSz (M : MicroCompiled tm) : ℕ := M.acceptCoreSz + 1

/-- Gate count of one full micro-step layer across stack height bound `S`. -/
def stepSz (M : MicroCompiled tm) (S : ℕ) : ℕ := M.ctrlSz + M.nK * (S * M.cellSz)

lemma stepSz_def (M : MicroCompiled tm) (S : ℕ) :
    M.stepSz S = M.ctrlSz + M.nK * (S * M.cellSz) := rfl

/-- Base gate offset of micro-step `t`. -/
def stepBase (M : MicroCompiled tm) (q S t : ℕ) : ℕ := q + t * M.stepSz S

lemma stepBase_def (M : MicroCompiled tm) (q S t : ℕ) :
    M.stepBase q S t = q + t * M.stepSz S := rfl

/-- Base gate offset of stack `k`, cell `j` within micro-step `t`. -/
def cellBase (M : MicroCompiled tm) (q S t k j : ℕ) : ℕ :=
  M.stepBase q S t + M.ctrlSz + (k * S + j) * M.cellSz

lemma cellBase_def (M : MicroCompiled tm) (q S t k j : ℕ) :
    M.cellBase q S t k j = M.stepBase q S t + M.ctrlSz + (k * S + j) * M.cellSz := rfl

/-- Total gate count of `microSimCircuit`. -/
def totalSz (M : MicroCompiled tm) (q T S : ℕ) : ℕ := q + T * M.stepSz S + M.acceptSz

lemma totalSz_def (M : MicroCompiled tm) (q T S : ℕ) :
    M.totalSz q T S = q + T * M.stepSz S + M.acceptSz := rfl

/-- `M.ctrlTemplate.coreSize + M.bCtrl = M.ctrlSz`. -/
@[simp, grind =] lemma ctrlTemplate_size (M : MicroCompiled tm) :
    M.ctrlTemplate.coreSize + M.bCtrl = M.ctrlSz := rfl

/-- `(M.cellTemplate k).coreSize + M.bSym = M.cellSz`. -/
@[simp, grind =] lemma cellTemplate_size (M : MicroCompiled tm) (k : Fin M.nK) :
    (M.cellTemplate k).coreSize + M.bSym = M.cellSz := rfl

/-- `(M.acceptTemplate isAcceptSym).coreSize + 1 = M.acceptSz`. -/
@[simp, grind =] lemma acceptTemplate_size (M : MicroCompiled tm)
    (isAcceptSym : Option (Fin M.C) → Bool) :
    (M.acceptTemplate isAcceptSym).coreSize + 1 = M.acceptSz := rfl

/-- `M.cellSz` is strictly positive. -/
lemma cellSz_pos (M : MicroCompiled tm) : 0 < M.cellSz := by
  have := M.bSym_pos; simp only [cellSz]; omega

/-- `M.stepSz S` is strictly positive. -/
lemma stepSz_pos (M : MicroCompiled tm) (S : ℕ) : 0 < M.stepSz S := by
  have := M.bCtrl_pos; simp only [stepSz, ctrlSz]; omega

/-- Every cell block `(k, j)` within step `t` fits below `M.stepBase q S (t + 1)`. -/
lemma cellBase_add_le_stepBase (M : MicroCompiled tm) (q S t k j : ℕ)
    (hk : k < M.nK) (hj : j < S) :
    M.cellBase q S t k j + M.cellSz ≤ M.stepBase q S (t + 1) := by
  have hkj : k * S + j + 1 ≤ M.nK * S :=
    calc k * S + j + 1 ≤ k * S + S := by omega
      _ = (k + 1) * S := by rw [Nat.add_one_mul]
      _ ≤ M.nK * S := Nat.mul_le_mul_right S hk
  have hm := Nat.mul_le_mul_right M.cellSz hkj; rw [Nat.add_one_mul] at hm
  simp only [cellBase, stepBase, stepSz, Nat.add_one_mul, ← Nat.mul_assoc]; omega

/-- Stage-`q` wire selecting between Boolean constants `bF` (when witness bit `i` is `false`)
and `bT` (when witness bit `i` is `true`), using gate `i` for `!x_i`. -/
def witBitWire (q : ℕ) (i : Fin q) (bF bT : Bool) : BooleanCircuit.Wire (Fin q) q :=
  match bF, bT with
  | false, false => .const false | true, true => .const true
  | false, true => .input i | true, false => .gate i

lemma witBitWire_def (q : ℕ) (i : Fin q) (bF bT : Bool) :
    witBitWire q i bF bT = match bF, bT with
      | false, false => .const false | true, true => .const true
      | false, true => .input i | true, false => .gate i := rfl

/-- Wire carrying bit `b` of the control register before step `t`. -/
def ctrlWire (M : MicroCompiled tm) (q S t : ℕ) (b : Fin M.bCtrl) :
    BooleanCircuit.Wire (Fin q) (M.stepBase q S t) :=
  match t with
  | 0 => .const (M.encodeCtrl (some M.pcMain, M.vInit) b)
  | t' + 1 =>
    .gate ⟨M.stepBase q S t' + M.ctrlCoreSz + b.val, by
      have := b.isLt; simp only [stepBase, stepSz, ctrlSz, Nat.add_one_mul]; omega⟩

@[simp, grind =] lemma ctrlWire_zero (M : MicroCompiled tm) (q S : ℕ) (b : Fin M.bCtrl) :
    M.ctrlWire q S 0 b = .const (M.encodeCtrl (some M.pcMain, M.vInit) b) := rfl

@[simp, grind =] lemma ctrlWire_succ (M : MicroCompiled tm) (q S t' : ℕ) (b : Fin M.bCtrl) :
    M.ctrlWire q S (t' + 1) b = .gate ⟨M.stepBase q S t' + M.ctrlCoreSz + b.val, by
      have := b.isLt; simp only [stepBase, stepSz, ctrlSz, Nat.add_one_mul]; omega⟩ := rfl

/-- Wire carrying bit `b` of stack `k`, cell `j` before step `t`. -/
def cellWire (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S t : ℕ) (k : Fin M.nK) (j : ℕ) (b : Fin M.bSym) :
    BooleanCircuit.Wire (Fin q) (M.stepBase q S t) :=
  match t with
  | 0 =>
    if k = M.eK tm.k₀ then
      if hj1 : j < pref.length then .const (M.encodeSym (some (pref[j]'hj1)) b)
      else if hj2 : j < pref.length + q then
        (witBitWire q ⟨j - pref.length, by omega⟩
          (M.encodeSym (some inZero) b) (M.encodeSym (some inOne) b)).castLE (by simp [stepBase])
      else .const (M.encodeSym none b)
    else .const (M.encodeSym none b)
  | t' + 1 =>
    if hj : j < S then
      .gate ⟨M.cellBase q S t' k.val j + M.cellCoreSz + b.val, by
        have := b.isLt
        have hle := M.cellBase_add_le_stepBase q S t' k.val j k.isLt hj
        simp only [cellSz] at hle; omega⟩
    else .const (M.encodeSym none b)

lemma cellWire_zero (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S : ℕ) (k : Fin M.nK) (j : ℕ) (b : Fin M.bSym) :
    M.cellWire inZero inOne pref q S 0 k j b =
      if k = M.eK tm.k₀ then
        if hj1 : j < pref.length then .const (M.encodeSym (some (pref[j]'hj1)) b)
        else if hj2 : j < pref.length + q then
          (witBitWire q ⟨j - pref.length, by omega⟩
            (M.encodeSym (some inZero) b) (M.encodeSym (some inOne) b)).castLE (by simp [stepBase])
        else .const (M.encodeSym none b)
      else .const (M.encodeSym none b) := rfl

lemma cellWire_succ (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S t' : ℕ) (k : Fin M.nK) (j : ℕ) (b : Fin M.bSym) :
    M.cellWire inZero inOne pref q S (t' + 1) k j b =
      if hj : j < S then
        .gate ⟨M.cellBase q S t' k.val j + M.cellCoreSz + b.val, by
          have := b.isLt
          have hle := M.cellBase_add_le_stepBase q S t' k.val j k.isLt hj
          simp only [cellSz] at hle; omega⟩
      else .const (M.encodeSym none b) := rfl

/-- Input wire bundle feeding `M.ctrlTemplate` at step `t`. -/
def ctrlInWires (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S t : ℕ) (i : Fin M.ctrlInArity) : BooleanCircuit.Wire (Fin q) (M.stepBase q S t) :=
  if h : i.val < M.bCtrl then M.ctrlWire q S t ⟨i.val, h⟩
  else
    let off := i.val - M.bCtrl
    have hb : 0 < M.bSym := M.bSym_pos
    have hk : off / M.bSym < M.nK := (Nat.div_lt_iff_lt_mul hb).mpr (by
      have := i.isLt; simp only [ctrlInArity] at this; dsimp only [off]; omega)
    M.cellWire inZero inOne pref q S t ⟨off / M.bSym, hk⟩ 0 ⟨off % M.bSym, Nat.mod_lt _ hb⟩

lemma ctrlInWires_def (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S t : ℕ) (i : Fin M.ctrlInArity) :
    M.ctrlInWires inZero inOne pref q S t i =
      if h : i.val < M.bCtrl then M.ctrlWire q S t ⟨i.val, h⟩
      else
        let off := i.val - M.bCtrl
        have hb : 0 < M.bSym := M.bSym_pos
        have hk : off / M.bSym < M.nK := (Nat.div_lt_iff_lt_mul hb).mpr (by
          have := i.isLt; simp only [ctrlInArity] at this; dsimp only [off]; omega)
        M.cellWire inZero inOne pref q S t ⟨off / M.bSym, hk⟩ 0 ⟨off % M.bSym, Nat.mod_lt _ hb⟩ :=
  rfl

/-- Input wire bundle feeding `M.cellTemplate k` at step `t`, cell `j`. -/
def cellInWires (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S t : ℕ) (k : Fin M.nK) (j : ℕ) (i : Fin M.cellInArity) :
    BooleanCircuit.Wire (Fin q) (M.cellBase q S t k.val j) :=
  have hle : M.stepBase q S t ≤ M.cellBase q S t k.val j := by simp only [cellBase]; omega
  if h0 : i.val = 0 then .const (decide (j = 0))
  else if h1 : i.val < 1 + M.bCtrl then
    (M.ctrlWire q S t ⟨i.val - 1, by omega⟩).castLE hle
  else if h2 : i.val < 1 + M.bCtrl + M.bSym then
    let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl), by omega⟩
    if j = 0 then .const (M.encodeSym none b)
    else (M.cellWire inZero inOne pref q S t k (j - 1) b).castLE hle
  else if h3 : i.val < 1 + M.bCtrl + 2 * M.bSym then
    let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + M.bSym), by omega⟩
    (M.cellWire inZero inOne pref q S t k j b).castLE hle
  else
    let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + 2 * M.bSym), by
      have := i.isLt; simp only [cellInArity] at this; omega⟩
    if j + 1 < S then (M.cellWire inZero inOne pref q S t k (j + 1) b).castLE hle
    else .const (M.encodeSym none b)

lemma cellInWires_def (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S t : ℕ) (k : Fin M.nK) (j : ℕ) (i : Fin M.cellInArity) :
    M.cellInWires inZero inOne pref q S t k j i =
      have hle : M.stepBase q S t ≤ M.cellBase q S t k.val j := by simp only [cellBase]; omega
      if h0 : i.val = 0 then .const (decide (j = 0))
      else if h1 : i.val < 1 + M.bCtrl then
        (M.ctrlWire q S t ⟨i.val - 1, by omega⟩).castLE hle
      else if h2 : i.val < 1 + M.bCtrl + M.bSym then
        let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl), by omega⟩
        if j = 0 then .const (M.encodeSym none b)
        else (M.cellWire inZero inOne pref q S t k (j - 1) b).castLE hle
      else if h3 : i.val < 1 + M.bCtrl + 2 * M.bSym then
        let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + M.bSym), by omega⟩
        (M.cellWire inZero inOne pref q S t k j b).castLE hle
      else
        let b : Fin M.bSym := ⟨i.val - (1 + M.bCtrl + 2 * M.bSym), by
          have := i.isLt; simp only [cellInArity] at this; omega⟩
        if j + 1 < S then (M.cellWire inZero inOne pref q S t k (j + 1) b).castLE hle
        else .const (M.encodeSym none b) := rfl

/-- Input wire bundle feeding `M.acceptTemplate` after step `T`. -/
def acceptInWires (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S T : ℕ) (i : Fin M.acceptInArity) : BooleanCircuit.Wire (Fin q) (M.stepBase q S T) :=
  if h : i.val < M.bCtrl then M.ctrlWire q S T ⟨i.val, h⟩
  else
    M.cellWire inZero inOne pref q S T (M.eK tm.k₁) 0
      ⟨i.val - M.bCtrl, by have := i.isLt; simp only [acceptInArity] at this; omega⟩

lemma acceptInWires_def (M : MicroCompiled tm) (inZero inOne : Fin M.C) (pref : List (Fin M.C))
    (q S T : ℕ) (i : Fin M.acceptInArity) :
    M.acceptInWires inZero inOne pref q S T i =
      if h : i.val < M.bCtrl then M.ctrlWire q S T ⟨i.val, h⟩
      else
        M.cellWire inZero inOne pref q S T (M.eK tm.k₁) 0
          ⟨i.val - M.bCtrl, by have := i.isLt; simp only [acceptInArity] at this; omega⟩ := rfl

end MicroCompiled

/-- Straight-line De Morgan circuit simulating `T` micro-steps of `M : MicroCompiled tm` with
fixed input prefix `pref`, `q` Boolean witness wires (`false ↦ inZero`, `true ↦ inOne`), and
terminal acceptance predicate `isAcceptSym` on the head of stack `M.eK tm.k₁`. -/
def microSimCircuit {tm : FinTM2} (M : MicroCompiled tm) (inZero inOne : Fin M.C)
    (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C)) (q T : ℕ) :
    CircuitSATInstance :=
  let S := pref.length + q + T + 1
  let sz := M.totalSz q T S
  ⟨q, ⟨sz, fun g ↦
    if hq : g.val < q then .compl (.input ⟨g.val, hq⟩)
    else if hT : g.val < q + T * M.stepSz S then
      let off := g.val - q
      have hss : 0 < M.stepSz S := M.stepSz_pos S
      let t := off / M.stepSz S
      let rem := off % M.stepSz S
      have hrem_eq : q + t * M.stepSz S + rem = g.val := by
        have hdm := Nat.div_add_mod off (M.stepSz S)
        rw [Nat.mul_comm] at hdm; dsimp only [t, rem, off] at hdm ⊢; omega
      if hctrl : rem < M.ctrlSz then
        (CircuitTemplate.gateSubst (M.ctrlInWires inZero inOne pref q S t)
          (M.ctrlTemplate.gates ⟨rem, hctrl⟩)).castLE (by simp [MicroCompiled.stepBase]; omega)
      else
        let rem2 := rem - M.ctrlSz
        have hcs : 0 < M.cellSz := M.cellSz_pos
        have hScs : 0 < S * M.cellSz := Nat.mul_pos (by dsimp [S]; omega) hcs
        have hrem_lt : rem < M.stepSz S := Nat.mod_lt _ hss
        have hklt : rem2 / (S * M.cellSz) < M.nK :=
          (Nat.div_lt_iff_lt_mul hScs).mpr (by
            simp only [MicroCompiled.stepSz] at hrem_lt; dsimp only [rem2]; omega)
        let k : Fin M.nK := ⟨rem2 / (S * M.cellSz), hklt⟩
        let rem3 := rem2 % (S * M.cellSz); let j := rem3 / M.cellSz; let r := rem3 % M.cellSz
        have hcell_eq : M.cellBase q S t k.val j + r = g.val := by
          have hdm1 := Nat.div_add_mod rem2 (S * M.cellSz)
          have hdm2 := Nat.div_add_mod rem3 M.cellSz
          rw [Nat.mul_comm] at hdm1; rw [Nat.mul_comm] at hdm2
          have hmul : (k.val * S + j) * M.cellSz + r = rem2 := by
            rw [Nat.add_mul, Nat.mul_assoc]; dsimp only [k, j, r, rem3] at hdm1 hdm2 ⊢; omega
          simp only [MicroCompiled.cellBase, MicroCompiled.stepBase]; dsimp only [rem2] at hmul
          omega
        (CircuitTemplate.gateSubst (M.cellInWires inZero inOne pref q S t k j)
          ((M.cellTemplate k).gates ⟨r, Nat.mod_lt rem3 hcs⟩)).castLE (le_of_eq hcell_eq)
    else
      let r := g.val - (q + T * M.stepSz S)
      have hr : r < M.acceptSz := by
        have := g.isLt; simp only [sz, MicroCompiled.totalSz] at this; dsimp only [r]; omega
      (CircuitTemplate.gateSubst (M.acceptInWires inZero inOne pref q S T)
        ((M.acceptTemplate isAcceptSym).gates ⟨r, hr⟩)).castLE
        (by simp only [MicroCompiled.stepBase]; dsimp only [r]; omega),
    .gate ⟨M.stepBase q S T + M.acceptCoreSz, by
      simp [sz, MicroCompiled.totalSz, MicroCompiled.stepBase, MicroCompiled.acceptSz]⟩⟩⟩

/-- The primary input arity of `microSimCircuit` is `q`. -/
@[simp, grind =] lemma microSimCircuit_numInputs {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T : ℕ) :
    (microSimCircuit M inZero inOne isAcceptSym pref q T).numInputs = q := rfl

@[simp, grind =] lemma microSimCircuit_size {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T : ℕ) :
    (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit.size =
      M.totalSz q T (pref.length + q + T + 1) := rfl

lemma microSimCircuit_output {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T : ℕ) :
    wireTokens (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit.output =
      [2, M.stepBase q (pref.length + q + T + 1) T + M.acceptCoreSz] := rfl

lemma microSimCircuit_gates_init {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T : ℕ) (i : Fin q) :
    (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit.gates
      ⟨i.val, by simp [MicroCompiled.totalSz_def]; omega⟩ = .compl (.input i) := by
  simp [microSimCircuit, i.isLt]

lemma microSimCircuit_gates_ctrl {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T t : ℕ) (ht : t < T) (r : Fin (M.bCtrl * synthSize M.ctrlInArity + M.bCtrl)) :
    let S := pref.length + q + T + 1
    (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit.gates
      ⟨M.stepBase q S t + r.val, by
        dsimp only [S]
        have hm := Nat.mul_le_mul_right (M.stepSz (pref.length + q + T + 1))
          (show t + 1 ≤ T by omega)
        rw [Nat.add_one_mul] at hm; have hr_lt : r.val < M.ctrlSz := r.isLt
        simp only [microSimCircuit_size, MicroCompiled.stepBase, MicroCompiled.totalSz,
          MicroCompiled.stepSz] at hm ⊢; omega⟩ =
      (CircuitTemplate.gateSubst (M.ctrlInWires inZero inOne pref q S t)
        (M.ctrlTemplate.gates r)).castLE le_rfl := by
  dsimp only [microSimCircuit]
  set S := pref.length + q + T + 1
  have hss := M.stepSz_pos S; have hr_lt : r.val < M.ctrlSz := r.isLt
  have h1 : ¬ (M.stepBase q S t + r.val < q) := by simp only [MicroCompiled.stepBase]; omega
  have h2 : M.stepBase q S t + r.val < q + T * M.stepSz S := by
    have hm := Nat.mul_le_mul_right (M.stepSz S) (show t + 1 ≤ T by omega)
    rw [Nat.add_one_mul] at hm; simp only [MicroCompiled.stepBase, MicroCompiled.stepSz] at hm ⊢
    omega
  have hoff : M.stepBase q S t + r.val - q = t * M.stepSz S + r.val := by
    simp only [MicroCompiled.stepBase]; omega
  have hrlt : r.val < M.stepSz S := by simp only [MicroCompiled.stepSz]; omega
  have hdiv : (t * M.stepSz S + r.val) / M.stepSz S = t := by
    rw [Nat.mul_comm, Nat.mul_add_div hss, Nat.div_eq_of_lt hrlt, Nat.add_zero]
  have hmod : (t * M.stepSz S + r.val) % M.stepSz S = r.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
  have hrc : (M.stepBase q S t + r.val - q) % M.stepSz S < M.ctrlSz := by
    rw [hoff, hmod]; exact hr_lt
  rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left hrc]
  have hgen : ∀ (t' : ℕ) (r' : Fin (M.bCtrl * synthSize M.ctrlInArity + M.bCtrl))
      (_ : t' = t) (_ : r' = r) (hle : M.stepBase q S t' + r'.val ≤ M.stepBase q S t + r.val),
      (CircuitTemplate.gateSubst (M.ctrlInWires inZero inOne pref q S t')
        (M.ctrlTemplate.gates r')).castLE hle =
      (CircuitTemplate.gateSubst (M.ctrlInWires inZero inOne pref q S t)
        (M.ctrlTemplate.gates r)).castLE le_rfl := by rintro _ _ rfl rfl _; rfl
  exact hgen _ _ (by rw [hoff, hdiv]) (Fin.ext (by dsimp only; rw [hoff, hmod])) _

lemma microSimCircuit_gates_cell {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T t : ℕ) (ht : t < T) (k : Fin M.nK) (j : ℕ) (hj : j < pref.length + q + T + 1)
    (r : Fin (M.bSym * synthSize M.cellInArity + M.bSym)) :
    let S := pref.length + q + T + 1
    (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit.gates
      ⟨M.cellBase q S t k.val j + r.val, by
        dsimp only [S]
        have hle := M.cellBase_add_le_stepBase q (pref.length + q + T + 1) t k.val j k.isLt hj
        have hm := Nat.mul_le_mul_right (M.stepSz (pref.length + q + T + 1))
          (show t + 1 ≤ T by omega)
        have hr_lt : r.val < M.cellSz := r.isLt
        simp only [microSimCircuit_size, MicroCompiled.stepBase, MicroCompiled.totalSz] at hle ⊢
        omega⟩ =
      (CircuitTemplate.gateSubst (M.cellInWires inZero inOne pref q S t k j)
        ((M.cellTemplate k).gates r)).castLE le_rfl := by
  dsimp only [microSimCircuit]
  set S := pref.length + q + T + 1
  have hss := M.stepSz_pos S; have hcs := M.cellSz_pos; have hr_lt : r.val < M.cellSz := r.isLt
  have hScs : 0 < S * M.cellSz := Nat.mul_pos (by dsimp [S]; omega) hcs
  have hkj : k.val * S + j < M.nK * S :=
    calc k.val * S + j < k.val * S + S := Nat.add_lt_add_left hj _
      _ = (k.val + 1) * S := by rw [Nat.add_one_mul]
      _ ≤ M.nK * S := Nat.mul_le_mul_right S k.isLt
  have hrem2_lt : (k.val * S + j) * M.cellSz + r.val < M.nK * (S * M.cellSz) := by
    have hm := Nat.mul_le_mul_right M.cellSz (show k.val * S + j + 1 ≤ M.nK * S by omega)
    rw [Nat.add_one_mul, Nat.mul_assoc] at hm; omega
  have hrem_lt : M.ctrlSz + ((k.val * S + j) * M.cellSz + r.val) < M.stepSz S := by
    simp only [MicroCompiled.stepSz]; omega
  have h1 : ¬ (M.cellBase q S t k.val j + r.val < q) := by
    simp only [MicroCompiled.cellBase, MicroCompiled.stepBase]; omega
  have h2 : M.cellBase q S t k.val j + r.val < q + T * M.stepSz S := by
    have hm := Nat.mul_le_mul_right (M.stepSz S) (show t + 1 ≤ T by omega)
    rw [Nat.add_one_mul] at hm; simp only [MicroCompiled.cellBase, MicroCompiled.stepBase] at hm ⊢
    omega
  have hoff : M.cellBase q S t k.val j + r.val - q =
      t * M.stepSz S + (M.ctrlSz + ((k.val * S + j) * M.cellSz + r.val)) := by
    simp only [MicroCompiled.cellBase, MicroCompiled.stepBase]; omega
  have hdiv_t : (M.cellBase q S t k.val j + r.val - q) / M.stepSz S = t := by
    rw [hoff, Nat.mul_comm t, Nat.mul_add_div hss, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hmod_rem : (M.cellBase q S t k.val j + r.val - q) % M.stepSz S =
      M.ctrlSz + ((k.val * S + j) * M.cellSz + r.val) := by
    rw [hoff, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hrem2 : (M.cellBase q S t k.val j + r.val - q) % M.stepSz S - M.ctrlSz =
      k.val * (S * M.cellSz) + (j * M.cellSz + r.val) := by
    rw [hmod_rem, Nat.add_mul, Nat.mul_assoc]; omega
  have hrem3_lt : j * M.cellSz + r.val < S * M.cellSz := by
    have hm := Nat.mul_le_mul_right M.cellSz (show j + 1 ≤ S by omega)
    rw [Nat.add_one_mul] at hm; omega
  have hdiv_k : ((M.cellBase q S t k.val j + r.val - q) % M.stepSz S - M.ctrlSz) /
      (S * M.cellSz) = k.val := by
    rw [hrem2, Nat.mul_comm k.val, Nat.mul_add_div hScs, Nat.div_eq_of_lt hrem3_lt, Nat.add_zero]
  have hmod_rem3 : ((M.cellBase q S t k.val j + r.val - q) % M.stepSz S - M.ctrlSz) %
      (S * M.cellSz) = j * M.cellSz + r.val := by
    rw [hrem2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem3_lt]
  have hdiv_j : (((M.cellBase q S t k.val j + r.val - q) % M.stepSz S - M.ctrlSz) %
      (S * M.cellSz)) / M.cellSz = j := by
    rw [hmod_rem3, Nat.mul_comm j, Nat.mul_add_div hcs, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  have hmod_r : (((M.cellBase q S t k.val j + r.val - q) % M.stepSz S - M.ctrlSz) %
      (S * M.cellSz)) % M.cellSz = r.val := by
    rw [hmod_rem3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  have hnc : ¬ ((M.cellBase q S t k.val j + r.val - q) % M.stepSz S < M.ctrlSz) := by
    rw [hmod_rem]; omega
  rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right hnc]
  have hgen : ∀ (t' k' j' r' : ℕ) (hklt : k' < M.nK)
      (hrlt : r' < M.bSym * synthSize M.cellInArity + M.bSym)
      (_ : t' = t) (_ : k' = k.val) (_ : j' = j) (_ : r' = r.val)
      (hle : M.cellBase q S t' k' j' + r' ≤ M.cellBase q S t k.val j + r.val),
      (CircuitTemplate.gateSubst (M.cellInWires inZero inOne pref q S t' ⟨k', hklt⟩ j')
        ((M.cellTemplate ⟨k', hklt⟩).gates ⟨r', hrlt⟩)).castLE hle =
      (CircuitTemplate.gateSubst (M.cellInWires inZero inOne pref q S t k j)
        ((M.cellTemplate k).gates r)).castLE le_rfl := by
    rintro _ _ _ _ hklt hrlt rfl hk' rfl hr' _; cases hk'; cases hr'; rfl
  exact hgen _ _ _ _ _ _ hdiv_t hdiv_k hdiv_j hmod_r _

lemma microSimCircuit_gates_accept {tm : FinTM2} (M : MicroCompiled tm)
    (inZero inOne : Fin M.C) (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C))
    (q T : ℕ) (r : Fin (1 * synthSize M.acceptInArity + 1)) :
    let S := pref.length + q + T + 1
    (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit.gates
      ⟨M.stepBase q S T + r.val, by
        dsimp only [S]
        have hr_lt : r.val < M.acceptSz := r.isLt
        simp only [microSimCircuit_size, MicroCompiled.stepBase, MicroCompiled.totalSz]; omega⟩ =
      (CircuitTemplate.gateSubst (M.acceptInWires inZero inOne pref q S T)
        ((M.acceptTemplate isAcceptSym).gates r)).castLE le_rfl := by
  dsimp only [microSimCircuit]
  set S := pref.length + q + T + 1
  have h1 : ¬ (M.stepBase q S T + r.val < q) := by simp only [MicroCompiled.stepBase]; omega
  have h2 : ¬ (M.stepBase q S T + r.val < q + T * M.stepSz S) := by
    simp only [MicroCompiled.stepBase]; omega
  rw [dite_eq_right h1, dite_eq_right h2]
  have hr_eq : (⟨M.stepBase q S T + r.val - (q + T * M.stepSz S),
      by have hr_lt : r.val < M.acceptSz := r.isLt; simp only [MicroCompiled.stepBase]; omega⟩ :
      Fin (1 * synthSize M.acceptInArity + 1)) = r := Fin.ext (by simp [MicroCompiled.stepBase])
  have hgen : ∀ (r' : Fin (1 * synthSize M.acceptInArity + 1)) (_ : r' = r)
      (hle : M.stepBase q S T + r'.val ≤ M.stepBase q S T + r.val),
      (CircuitTemplate.gateSubst (M.acceptInWires inZero inOne pref q S T)
        ((M.acceptTemplate isAcceptSym).gates r')).castLE hle =
      (CircuitTemplate.gateSubst (M.acceptInWires inZero inOne pref q S T)
        ((M.acceptTemplate isAcceptSym).gates r)).castLE le_rfl := by rintro _ rfl _; rfl
  exact hgen _ hr_eq _

private lemma microStepStk_getElem? {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (opc : Option (Fin M.nPC)) (st : Fin M.nσ) (L : List (Fin M.C)) {S j : ℕ}
    (hL : L.length ≤ S) (hj : j < S) :
    (microStepStk M.prog k opc st L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match M.prog pc with
        | .push k' f _ =>
          if k' = k then (if decide (j = 0) then some (f st) else if j = 0 then none else L[j - 1]?)
          else L[j]?
        | .pop k' _ _ => if k' = k then (if j + 1 < S then L[j + 1]? else none) else L[j]?
        | _ => L[j]? := by
  cases opc with
  | none => rfl
  | some pc =>
    rw [microStepStk_def]; dsimp only
    cases M.prog pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · simp only [hk, ↓reduceIte]; cases j <;> simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · simp only [hk, ↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hj1 : j + 1 < S
        · simp [hj1]
        · simp only [hj1, ↓reduceIte]; exact List.getElem?_eq_none (by omega)
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

/-- Exact simulation soundness of `microSimCircuit`: evaluating the compiled circuit on witness
vector `w : Fin q → Bool` yields `true` if and only if running `M` for `T` micro-steps on
`pref ++ w` halts (`none`) with an accepting symbol at the head of stack `M.eK tm.k₁`. -/
theorem microSimCircuit_eval {tm : FinTM2} (M : MicroCompiled tm) (inZero inOne : Fin M.C)
    (isAcceptSym : Option (Fin M.C) → Bool) (pref : List (Fin M.C)) (q T : ℕ)
    (w : Fin q → Bool) :
    (microSimCircuit M inZero inOne isAcceptSym pref q T).eval w =
      let initStk : Fin M.nK → List (Fin M.C) := fun k ↦
        if k = M.eK tm.k₀ then pref ++ (List.ofFn w).map (fun b ↦ if b then inOne else inZero)
        else []
      let res := (microStep M.prog)^[T] (some M.pcMain, M.vInit, initStk)
      res.1.isNone && isAcceptSym (res.2.2 (M.eK tm.k₁)).head? := by
  let S := pref.length + q + T + 1
  let C : BooleanCircuit.Circuit (Fin q) :=
    (microSimCircuit M inZero inOne isAcceptSym pref q T).circuit
  let initStk : Fin M.nK → List (Fin M.C) := fun k ↦
    if k = M.eK tm.k₀ then pref ++ (List.ofFn w).map (fun b ↦ if b then inOne else inZero) else []
  let cfg (t : ℕ) := (microStep M.prog)^[t] (some M.pcMain, M.vInit, initStk)
  have hC_sz : C.size = M.totalSz q T S := rfl
  have hinit_gate (i : Fin q) :
      C.gateVal w ⟨i.val, by simp [C, microSimCircuit, MicroCompiled.totalSz]; omega⟩ = !(w i) := by
    rw [BooleanCircuit.Circuit.gateVal_eq]
    rw [microSimCircuit_gates_init M inZero inOne isAcceptSym pref q T i]; rfl
  have hctrl_gates (t : ℕ) (ht : t < T)
      (r : Fin (M.bCtrl * synthSize M.ctrlInArity + M.bCtrl)) :=
    microSimCircuit_gates_ctrl M inZero inOne isAcceptSym pref q T t ht r
  have hcell_gates (t : ℕ) (ht : t < T) (k : Fin M.nK) (j : Fin S)
      (r : Fin (M.bSym * synthSize M.cellInArity + M.bSym)) :=
    microSimCircuit_gates_cell M inZero inOne isAcceptSym pref q T t ht k j.val j.isLt r
  have hstep_le (t : ℕ) (ht : t ≤ T) : M.stepBase q S t ≤ C.size := by
    have hm := Nat.mul_le_mul_right (M.stepSz S) ht
    simp only [MicroCompiled.stepBase, hC_sz, MicroCompiled.totalSz]; omega
  have hsim : ∀ (t : ℕ) (ht : t ≤ T),
      (∀ b : Fin M.bCtrl, C.wireVal w (hstep_le t ht) (M.ctrlWire q S t b) =
        M.encodeCtrl ((cfg t).1, (cfg t).2.1) b) ∧
      (∀ (k : Fin M.nK) (j : Fin S) (b : Fin M.bSym),
        C.wireVal w (hstep_le t ht) (M.cellWire inZero inOne pref q S t k j.val b) =
          M.encodeSym ((cfg t).2.2 k)[j.val]? b) := by
    intro t; induction t with
    | zero =>
      intro _; refine ⟨fun b ↦ by simp [MicroCompiled.ctrlWire, cfg], fun k j b ↦ ?_⟩
      dsimp only [MicroCompiled.cellWire, cfg, Function.iterate_zero, id_eq, initStk]
      by_cases hk : k = M.eK tm.k₀
      · simp only [hk, ↓reduceIte]
        by_cases hj1 : j.val < pref.length
        · simp [hj1, List.getElem?_append_left hj1]
        · by_cases hj2 : j.val < pref.length + q
          · simp only [hj1, hj2, ↓reduceDIte, BooleanCircuit.Circuit.wireVal_castLE]
            have hget : (pref ++ (List.ofFn w).map (fun x ↦ if x then inOne else inZero))[j.val]? =
                some (if w ⟨j.val - pref.length, by omega⟩ then inOne else inZero) := by
              rw [List.getElem?_append_right (by omega), List.getElem?_map,
                List.getElem?_eq_getElem (by simp; omega)]
              simp
            rw [hget]
            let idx : Fin q := ⟨j.val - pref.length, by omega⟩
            have hgw := hinit_gate idx
            cases hF : M.encodeSym (some inZero) b <;> cases hT : M.encodeSym (some inOne) b <;>
              cases hw : w idx <;>
              simp [MicroCompiled.witBitWire, idx, hgw, hF, hT, hw]
          · simp only [hj1, hj2, ↓reduceDIte]
            have hnone : (pref ++ (List.ofFn w).map (fun x ↦ if x then inOne else inZero))[j.val]? =
                none := List.getElem?_eq_none (by simp; omega)
            rw [hnone]; simp
      · simp [hk]
    | succ t ih =>
      intro ht1
      have ht : t < T := by omega
      obtain ⟨ihCtrl, ihCell⟩ := ih (by omega)
      refine ⟨fun b ↦ ?_, fun k j b ↦ ?_⟩
      · simp only [MicroCompiled.ctrlWire, BooleanCircuit.Circuit.wireVal_def,
          BooleanCircuit.Wire.evalVal_gate]
        have hgv := CircuitTemplate.gateVal_ofFun M.ctrlStepFn C
          (M.ctrlInWires inZero inOne pref q S t)
          (by have hm := Nat.mul_le_mul_right (M.stepSz S) ht1
              rw [Nat.add_one_mul] at hm
              simp only [MicroCompiled.stepBase, hC_sz, MicroCompiled.totalSz,
                MicroCompiled.stepSz, MicroCompiled.ctrlSz, MicroCompiled.ctrlCoreSz] at hm ⊢
              omega)
          (hctrl_gates t ht) w b
        refine hgv.trans ?_
        have hcfg : cfg (t + 1) = microStep M.prog (cfg t) := Function.iterate_succ_apply' ..
        rw [hcfg, microStep_def, MicroCompiled.ctrlStepFn]
        have hdecCtrl : M.decodeCtrl (fun i ↦ C.wireVal w (hstep_le t ht.le)
            (M.ctrlInWires inZero inOne pref q S t
              ⟨i.val, by have := i.isLt; simp [MicroCompiled.ctrlInArity]; omega⟩)) =
            ((cfg t).1, (cfg t).2.1) := by
          have heq : (fun i : Fin M.bCtrl ↦ C.wireVal w (hstep_le t ht.le)
              (M.ctrlInWires inZero inOne pref q S t
                ⟨i.val, by have := i.isLt; simp [MicroCompiled.ctrlInArity]; omega⟩)) =
              M.encodeCtrl ((cfg t).1, (cfg t).2.1) := funext fun i ↦ by
            simp only [MicroCompiled.ctrlInWires, i.isLt, ↓reduceDIte]; exact ihCtrl i
          rw [heq, MicroCompiled.decodeCtrl_encodeCtrl]
        have hbi_lt (k' : Fin M.nK) (bi : Fin M.bSym) :
            M.bCtrl + k'.val * M.bSym + bi.val < M.ctrlInArity := by
          have hk' : k'.val * M.bSym + bi.val < M.nK * M.bSym :=
            calc k'.val * M.bSym + bi.val < k'.val * M.bSym + M.bSym :=
                  Nat.add_lt_add_left bi.isLt _
              _ = (k'.val + 1) * M.bSym := by rw [Nat.add_one_mul]
              _ ≤ M.nK * M.bSym := Nat.mul_le_mul_right _ k'.isLt
          simp only [MicroCompiled.ctrlInArity]; omega
        have hdecHead (k' : Fin M.nK) :
            M.decodeSym (fun bi ↦ C.wireVal w (hstep_le t ht.le)
              (M.ctrlInWires inZero inOne pref q S t
                ⟨M.bCtrl + k'.val * M.bSym + bi.val, hbi_lt k' bi⟩)) =
              ((cfg t).2.2 k').head? := by
          have hb : 0 < M.bSym := M.bSym_pos
          have heq : (fun bi : Fin M.bSym ↦ C.wireVal w (hstep_le t ht.le)
              (M.ctrlInWires inZero inOne pref q S t
                ⟨M.bCtrl + k'.val * M.bSym + bi.val, hbi_lt k' bi⟩)) =
              M.encodeSym ((cfg t).2.2 k')[0]? := funext fun bi ↦ by
            have hnot : ¬ (M.bCtrl + k'.val * M.bSym + bi.val < M.bCtrl) := by omega
            change C.wireVal w (hstep_le t ht.le)
              (if h : M.bCtrl + k'.val * M.bSym + bi.val < M.bCtrl then _ else _) = _
            rw [dite_eq_right hnot]
            have hoff : M.bCtrl + k'.val * M.bSym + bi.val - M.bCtrl =
                k'.val * M.bSym + bi.val := by omega
            have hd : (M.bCtrl + k'.val * M.bSym + bi.val - M.bCtrl) / M.bSym = k'.val := by
              rw [hoff, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt bi.isLt, Nat.add_zero]
            have hm : (M.bCtrl + k'.val * M.bSym + bi.val - M.bCtrl) % M.bSym = bi.val := by
              rw [hoff, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt bi.isLt]
            have hrew : ∀ (kv bv : ℕ) (hkv : kv < M.nK) (hbv : bv < M.bSym),
                kv = k'.val → bv = bi.val →
                C.wireVal w (hstep_le t ht.le)
                  (M.cellWire inZero inOne pref q S t ⟨kv, hkv⟩ 0 ⟨bv, hbv⟩) =
                C.wireVal w (hstep_le t ht.le)
                  (M.cellWire inZero inOne pref q S t k' 0 bi) := by
              rintro _ _ _ _ h1 h2; cases h1; cases h2; rfl
            have h0S : 0 < S := by dsimp [S]; omega
            exact (hrew _ _ _ _ hd hm).trans (ihCell k' ⟨0, h0S⟩ bi)
          rw [heq, MicroCompiled.decodeSym_encodeSym, List.head?_eq_getElem?]
        dsimp only
        rw [hdecCtrl]
        have hhead_eq : (match (cfg t).1 with
            | none => none
            | some pc =>
              match M.prog pc with
              | .peek k' _ _ | .pop k' _ _ =>
                M.decodeSym (fun bi ↦ C.wireVal w (hstep_le t ht.le)
                  (M.ctrlInWires inZero inOne pref q S t
                    ⟨M.bCtrl + k'.val * M.bSym + bi.val, hbi_lt k' bi⟩))
              | _ => none) = microReadHead M.prog (cfg t).1 (cfg t).2.2 := by
          cases (cfg t).1 with
          | none => rfl
          | some pc =>
            rw [microReadHead_def]; dsimp only
            cases M.prog pc <;> try rfl
            · exact hdecHead _
            · exact hdecHead _
        exact congrArg (fun h ↦ M.encodeCtrl (microStepCtrl M.prog (cfg t).1 (cfg t).2.1 h) b)
          hhead_eq
      · simp only [MicroCompiled.cellWire, j.isLt, ↓reduceDIte, BooleanCircuit.Circuit.wireVal_def,
          BooleanCircuit.Wire.evalVal_gate]
        have hcb_le : M.cellBase q S t k.val j.val + M.cellSz ≤ C.size := by
          have h1 := M.cellBase_add_le_stepBase q S t k.val j.val k.isLt j.isLt
          exact h1.trans (hstep_le (t + 1) ht1)
        have hgv := CircuitTemplate.gateVal_ofFun (M.cellStepFn k) C
          (M.cellInWires inZero inOne pref q S t k j.val)
          (by simpa [MicroCompiled.cellSz, MicroCompiled.cellCoreSz] using hcb_le)
          (hcell_gates t ht k j) w b
        refine hgv.trans ?_
        have hcfg : cfg (t + 1) = microStep M.prog (cfg t) := Function.iterate_succ_apply' ..
        rw [hcfg, microStep_def, MicroCompiled.cellStepFn]
        have hlen : ((cfg t).2.2 k).length ≤ S := by
          have h1 := length_iterate_microStep_le M.prog (some M.pcMain, M.vInit, initStk) t k
          have h0 : (initStk k).length ≤ pref.length + q := by
            dsimp only [initStk]; split_ifs <;> simp
          dsimp only [cfg, S] at h1 ⊢; omega
        have hdecCtrl : M.decodeCtrl (fun bi ↦ C.wireVal w (by omega)
            (M.cellInWires inZero inOne pref q S t k j.val
              ⟨1 + bi.val, by have := bi.isLt; simp [MicroCompiled.cellInArity]; omega⟩)) =
            ((cfg t).1, (cfg t).2.1) := by
          refine (congrArg M.decodeCtrl (funext fun bi ↦ ?_)).trans (M.decodeCtrl_encodeCtrl _)
          simp only [MicroCompiled.cellInWires, show ¬ (1 + bi.val = 0) by omega,
            show 1 + bi.val < 1 + M.bCtrl by omega, ↓reduceDIte,
            BooleanCircuit.Circuit.wireVal_castLE]
          simpa [show 1 + bi.val - 1 = bi.val by omega] using ihCtrl bi
        have hdecLeft : M.decodeSym (fun bi ↦ C.wireVal w (by omega)
            (M.cellInWires inZero inOne pref q S t k j.val
              ⟨1 + M.bCtrl + bi.val,
                by have := bi.isLt; simp [MicroCompiled.cellInArity]; omega⟩)) =
            (if j.val = 0 then none else ((cfg t).2.2 k)[j.val - 1]?) := by
          refine (congrArg M.decodeSym (funext fun bi ↦ ?_)).trans (M.decodeSym_encodeSym _)
          simp only [MicroCompiled.cellInWires, show ¬ (1 + M.bCtrl + bi.val = 0) by omega,
            show ¬ (1 + M.bCtrl + bi.val < 1 + M.bCtrl) by omega,
            show 1 + M.bCtrl + bi.val < 1 + M.bCtrl + M.bSym by omega, ↓reduceDIte]
          by_cases hj0 : j.val = 0
          · simp [hj0, show 1 + M.bCtrl + bi.val - (1 + M.bCtrl) = bi.val by omega]
          · simp only [hj0, ↓reduceIte, BooleanCircuit.Circuit.wireVal_castLE]
            simpa [show 1 + M.bCtrl + bi.val - (1 + M.bCtrl) = bi.val by omega] using
              ihCell k ⟨j.val - 1, by have := j.isLt; omega⟩ bi
        have hdecCur : M.decodeSym (fun bi ↦ C.wireVal w (by omega)
            (M.cellInWires inZero inOne pref q S t k j.val
              ⟨1 + M.bCtrl + M.bSym + bi.val, by
                have := bi.isLt; simp [MicroCompiled.cellInArity]; omega⟩)) =
            ((cfg t).2.2 k)[j.val]? := by
          refine (congrArg M.decodeSym (funext fun bi ↦ ?_)).trans (M.decodeSym_encodeSym _)
          simp only [MicroCompiled.cellInWires,
            show ¬ (1 + M.bCtrl + M.bSym + bi.val = 0) by omega,
            show ¬ (1 + M.bCtrl + M.bSym + bi.val < 1 + M.bCtrl) by omega,
            show ¬ (1 + M.bCtrl + M.bSym + bi.val < 1 + M.bCtrl + M.bSym) by omega,
            show 1 + M.bCtrl + M.bSym + bi.val < 1 + M.bCtrl + 2 * M.bSym by omega, ↓reduceDIte,
            BooleanCircuit.Circuit.wireVal_castLE]
          simpa [show 1 + M.bCtrl + M.bSym + bi.val - (1 + M.bCtrl + M.bSym) = bi.val by omega]
            using ihCell k j bi
        have hdecRight : M.decodeSym (fun bi ↦ C.wireVal w (by omega)
            (M.cellInWires inZero inOne pref q S t k j.val
              ⟨1 + M.bCtrl + 2 * M.bSym + bi.val, by
                have := bi.isLt; simp [MicroCompiled.cellInArity]; omega⟩)) =
            (if j.val + 1 < S then ((cfg t).2.2 k)[j.val + 1]? else none) := by
          refine (congrArg M.decodeSym (funext fun bi ↦ ?_)).trans (M.decodeSym_encodeSym _)
          simp only [MicroCompiled.cellInWires,
            show ¬ (1 + M.bCtrl + 2 * M.bSym + bi.val = 0) by omega,
            show ¬ (1 + M.bCtrl + 2 * M.bSym + bi.val < 1 + M.bCtrl) by omega,
            show ¬ (1 + M.bCtrl + 2 * M.bSym + bi.val < 1 + M.bCtrl + M.bSym) by omega,
            show ¬ (1 + M.bCtrl + 2 * M.bSym + bi.val < 1 + M.bCtrl + 2 * M.bSym) by omega,
            ↓reduceDIte]
          by_cases hj1 : j.val + 1 < S
          · simp only [hj1, ↓reduceIte, BooleanCircuit.Circuit.wireVal_castLE]
            simpa [show 1 + M.bCtrl + 2 * M.bSym + bi.val - (1 + M.bCtrl + 2 * M.bSym) = bi.val
              by omega] using ihCell k ⟨j.val + 1, hj1⟩ bi
          · simp [hj1, show 1 + M.bCtrl + 2 * M.bSym + bi.val - (1 + M.bCtrl + 2 * M.bSym) =
              bi.val by omega]
        have hisZero : C.wireVal w (by omega)
            (M.cellInWires inZero inOne pref q S t k j.val
              ⟨0, by simp [MicroCompiled.cellInArity]⟩) =
            decide (j.val = 0) := by simp [MicroCompiled.cellInWires]
        dsimp only
        rw [hisZero, hdecCtrl, hdecLeft, hdecCur, hdecRight,
          microStepStk_getElem? M k (cfg t).1 (cfg t).2.1 ((cfg t).2.2 k) hlen j.isLt]
        rfl
  obtain ⟨hCtrlT, hCellT⟩ := hsim T le_rfl
  have hacc_gates (r : Fin (1 * synthSize M.acceptInArity + 1)) :=
    microSimCircuit_gates_accept M inZero inOne isAcceptSym pref q T r
  change C.gateVal w ⟨M.stepBase q S T + 1 * synthSize M.acceptInArity + 0, _⟩ = _
  refine (CircuitTemplate.gateVal_ofFun (M.acceptStepFn isAcceptSym) C
    (M.acceptInWires inZero inOne pref q S T)
    (by simp [MicroCompiled.stepBase, hC_sz, MicroCompiled.totalSz, MicroCompiled.acceptSz,
        MicroCompiled.acceptCoreSz])
    hacc_gates w ⟨0, by omega⟩).trans ?_
  rw [MicroCompiled.acceptStepFn]
  have hdecCtrlT : M.decodeCtrl (fun bi ↦ C.wireVal w (hstep_le T le_rfl)
      (M.acceptInWires inZero inOne pref q S T
        ⟨bi.val, by have := bi.isLt; simp only [MicroCompiled.acceptInArity]; omega⟩)) =
      ((cfg T).1, (cfg T).2.1) := by
    refine (congrArg M.decodeCtrl (funext fun bi ↦ ?_)).trans (M.decodeCtrl_encodeCtrl _)
    simp only [MicroCompiled.acceptInWires, bi.isLt, ↓reduceDIte]; exact hCtrlT bi
  have hdecTopT : M.decodeSym (fun bi ↦ C.wireVal w (hstep_le T le_rfl)
      (M.acceptInWires inZero inOne pref q S T
        ⟨M.bCtrl + bi.val, by have := bi.isLt; simp only [MicroCompiled.acceptInArity]; omega⟩)) =
      ((cfg T).2.2 (M.eK tm.k₁)).head? := by
    rw [List.head?_eq_getElem?]
    refine (congrArg M.decodeSym (funext fun bi ↦ ?_)).trans (M.decodeSym_encodeSym _)
    simp only [MicroCompiled.acceptInWires, show ¬ (M.bCtrl + bi.val < M.bCtrl) by omega,
      ↓reduceDIte]
    simpa [show M.bCtrl + bi.val - M.bCtrl = bi.val by omega] using
      hCellT (M.eK tm.k₁) ⟨0, by dsimp [S]; omega⟩ bi
  dsimp only; rw [hdecCtrlT, hdecTopT]

end Computability
