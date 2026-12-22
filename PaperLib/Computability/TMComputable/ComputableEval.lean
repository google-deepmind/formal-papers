module

public import PaperLib.Computability.TMComputable.BusyBeaver
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.Partrec

import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive Recursive Coding, Bitmask Evaluation, and Busy Beaver Approximations

Uniform primitive recursive natural-number indexing of all $n$-work-state classical finitary
1-tape Turing machines (`FinitaryTM n`), primitive recursive bitmask-tape simulation on blank
input `unaryTape 0`, and the monotone primitive recursive step-bounded Busy Beaver approximation
`finitaryBusyBeaverApprox`.

## Main declarations

- `HeadDir.encodeNat`, `HeadDir.decodeNat`, `HeadDir.moveNat`: base-$3$ head-direction coding
  and primitive recursive head update.
- `FinitaryTMState.encodeNat`, `FinitaryTMState.decodeNat`: base-$(n + 1)$ control-state coding.
- `numEncodedFinitaryTM`, `FinitaryTM.encodeTransEntry`, `FinitaryTM.decodeTransEntry`,
  `FinitaryTM.transEntryNat`, `FinitaryTM.encodeTableNat`, `encodeFinitaryTM`, `decodeFinitaryTM`,
  `equivFinEncodedFinitaryTM`: explicit bijection `FinitaryTM n ≃ Fin (numEncodedFinitaryTM n)`
  with `numEncodedFinitaryTM n = (n + 1) * (6 * (n + 1)) ^ (2 * n) = Fintype.card (FinitaryTM n)`
  and `primrec_numEncodedFinitaryTM`.
- `FinitaryTM.setBitNat`, `FinitaryTM.initConfigNat`, `FinitaryTM.evalStepNat`,
  `FinitaryTM.evalStepsNat`, `FinitaryTM.evalStepsNat_eq`: primitive recursive Cantor-pair
  bitmask-tape simulator matching `(decodeFinitaryTM n code).evalSteps t (unaryTape 0)`.
- `FinitaryTM.haltsInStepsNat`, `FinitaryTM.countBitsBelow`, `FinitaryTM.scoreAtStepNat`:
  primitive recursive halting test and bounded ones-count evaluator matching
  `FinitaryTM.HaltsInStepsOnBlank` and `FinitaryTM.score`.
- `FinitaryTM.maxHaltingScoreBelow`, `finitaryBusyBeaverApprox`,
  `primrec_finitaryBusyBeaverApprox`, `finitaryBusyBeaverApprox_mono_right`,
  `finitaryBusyBeaverApprox_mono_left`, `finitaryBusyBeaverApprox_le_sigma`,
  `finitaryBusyBeaverApprox_eq_sigma_of_shift_le`, `exists_t_finitaryBusyBeaverApprox_eq_sigma`:
  monotone primitive recursive approximation stabilizing at `finitaryBusyBeaverSigma n` once
  `t ≥ finitaryBusyBeaverShift n`, with explicit witness `finitaryBusyBeaverApprox 1 1 = 1`.
-/

@[expose] public section

private lemma sum_range_base_lt {B m : ℕ} {f : ℕ → ℕ} (hf : ∀ j < m, f j < B) :
    ∑ j ∈ Finset.range m, f j * B ^ j < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlt := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    calc ∑ j ∈ Finset.range m, f j * B ^ j + f m * B ^ m
        < B ^ m + f m * B ^ m := Nat.add_lt_add_right hlt _
      _ = (f m + 1) * B ^ m := by rw [Nat.add_mul, one_mul, add_comm]
      _ ≤ B * B ^ m := Nat.mul_le_mul_right (B ^ m) (hf m (Nat.lt_succ_self m))
      _ = B ^ m * B := mul_comm _ _

private lemma sum_range_base_div_mod {B m : ℕ} (hB : 0 < B) {f : ℕ → ℕ}
    (hf : ∀ j < m, f j < B) {k : ℕ} (hk : k < m) :
    (∑ j ∈ Finset.range m, f j * B ^ j) / B ^ k % B = f k := by
  induction m generalizing f k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hf0 : f 0 < B := hf 0 (Nat.zero_lt_succ m)
    have hsum : ∑ j ∈ Finset.range m, f (j + 1) * B ^ (j + 1) =
        B * ∑ j ∈ Finset.range m, f (j + 1) * B ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_succ', ← mul_assoc, mul_comm (f (j + 1)) B, mul_assoc]
    rw [hsum, pow_zero, mul_one]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hf0]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB, Nat.div_eq_of_lt hf0, add_zero]
      exact ih (fun j hj ↦ hf (j + 1) (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hk)

private lemma sum_range_base_reconstruct {B m x : ℕ} (hB : 0 < B) (hx : x < B ^ m) :
    ∑ j ∈ Finset.range m, (x / B ^ j % B) * B ^ j = x := by
  induction m generalizing x with
  | zero => simp [Nat.lt_one_iff.mp (by simpa using hx)]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hdiv : x / B < B ^ m := by rwa [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
    have htail : ∑ j ∈ Finset.range m, (x / B ^ (j + 1) % B) * B ^ (j + 1) =
        B * ∑ j ∈ Finset.range m, ((x / B) / B ^ j % B) * B ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← mul_assoc, mul_comm (_ % B) B, mul_assoc]
    rw [htail, ih hdiv, pow_zero, Nat.div_one, mul_one, add_comm]
    exact Nat.mod_add_div x B

private lemma primrec_unpair3_apply {σ : Type*} [Primcodable σ] {f : ℕ → ℕ → ℕ → σ}
    (hf : Primrec fun q : ℕ × ℕ × ℕ ↦ f q.1 q.2.1 q.2.2) :
    Primrec fun p : ℕ ↦ f p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2 :=
  have hu : Primrec fun p : ℕ ↦ (p.unpair.1, p.unpair.2.unpair.1, p.unpair.2.unpair.2) :=
    (Primrec.fst.comp Primrec.unpair).pair <|
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).pair
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  (hf.comp hu).of_eq fun _ ↦ rfl

namespace HeadDir

/-- Base-$3$ encoding of a head direction: `left ↦ 0`, `stay ↦ 1`, `right ↦ 2`. -/
def encodeNat : HeadDir → ℕ | .left => 0 | .stay => 1 | .right => 2

/-- Definitional equality for `HeadDir.encodeNat`. -/
lemma encodeNat_def (d : HeadDir) :
    d.encodeNat = match d with | .left => 0 | .stay => 1 | .right => 2 := rfl

@[simp, grind =] lemma encodeNat_left : HeadDir.left.encodeNat = 0 := rfl

@[simp, grind =] lemma encodeNat_stay : HeadDir.stay.encodeNat = 1 := rfl

@[simp, grind =] lemma encodeNat_right : HeadDir.right.encodeNat = 2 := rfl

/-- Every encoded head direction is strictly less than $3$. -/
theorem encodeNat_lt (d : HeadDir) : d.encodeNat < 3 := by cases d <;> decide

/-- Decodes `k : ℕ` modulo $3$ into `HeadDir` (`0 ↦ left`, `1 ↦ stay`, `2 ↦ right`). -/
def decodeNat (k : ℕ) : HeadDir := match k % 3 with | 0 => .left | 1 => .stay | _ => .right

/-- Definitional equality for `HeadDir.decodeNat`. -/
lemma decodeNat_def (k : ℕ) :
    decodeNat k = match k % 3 with | 0 => .left | 1 => .stay | _ => .right := rfl

/-- Decoding modulo $3$ recovers any head direction from `HeadDir.encodeNat`. -/
@[simp, grind =] theorem decodeNat_encodeNat (d : HeadDir) : decodeNat d.encodeNat = d := by
  cases d <;> rfl

/-- Re-encoding `HeadDir.decodeNat k` recovers `k % 3`. -/
@[simp, grind =] theorem encodeNat_decodeNat (k : ℕ) : (decodeNat k).encodeNat = k % 3 := by
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  rw [decodeNat_def]; rcases h : k % 3 with _ | _ | _ | _ <;> first | rfl | omega

/-- Natural-number head update for direction code `d % 3`: `0 ↦ h - 1`, `1 ↦ h`, `2 ↦ h + 1`. -/
def moveNat (d h : ℕ) : ℕ := match d % 3 with | 0 => h - 1 | 1 => h | _ => h + 1

/-- Definitional equality for `HeadDir.moveNat`. -/
lemma moveNat_def (d h : ℕ) :
    moveNat d h = match d % 3 with | 0 => h - 1 | 1 => h | _ => h + 1 := rfl

/-- `HeadDir.moveNat` agrees with `HeadDir.move` on `HeadDir.decodeNat d`. -/
@[simp, grind =] theorem moveNat_eq_move_decodeNat (d h : ℕ) :
    moveNat d h = (decodeNat d).move h := by
  rw [moveNat_def, decodeNat_def]; cases d % 3 with | zero => rfl | succ r => cases r <;> rfl

/-- `HeadDir.moveNat` is primitive recursive. -/
theorem primrec_moveNat : Primrec₂ moveNat := by
  have hmod : Primrec fun p : ℕ × ℕ ↦ p.1 % 3 := Primrec.nat_mod.comp Primrec.fst (Primrec.const 3)
  refine (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 0)) (Primrec.pred.comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp hmod (Primrec.const 1)) Primrec.snd
      (Primrec.succ.comp Primrec.snd))).of_eq fun ⟨d, _⟩ ↦ ?_
  rw [moveNat_def]; rcases hd : d % 3 with _ | r; · simp
  · cases r <;> simp

end HeadDir

namespace FinitaryTMState

/-- Natural-number encoding of `FinitaryTMState n`: `halt ↦ 0` and `work i ↦ i.1 + 1`. -/
def encodeNat {n : ℕ} : FinitaryTMState n → ℕ | .halt => 0 | .work i => i.val + 1

/-- Definitional equality for `FinitaryTMState.encodeNat`. -/
lemma encodeNat_def {n : ℕ} (q : FinitaryTMState n) :
    q.encodeNat = match q with | .halt => 0 | .work i => i.val + 1 := rfl

@[simp, grind =] lemma encodeNat_halt (n : ℕ) :
    (FinitaryTMState.halt : FinitaryTMState n).encodeNat = 0 := rfl

@[simp, grind =] lemma encodeNat_work {n : ℕ} (i : Fin n) :
    (FinitaryTMState.work i).encodeNat = i.val + 1 := rfl

/-- Every encoded control state in `FinitaryTMState n` is strictly less than `n + 1`. -/
theorem encodeNat_lt {n : ℕ} (q : FinitaryTMState n) : q.encodeNat < n + 1 := by
  cases q with | halt => exact Nat.succ_pos n | work i => exact Nat.succ_lt_succ i.isLt

/-- A control state encodes to `0` if and only if it is `FinitaryTMState.halt`. -/
@[simp, grind =] theorem encodeNat_eq_zero_iff {n : ℕ} (q : FinitaryTMState n) :
    q.encodeNat = 0 ↔ q = .halt := by cases q <;> simp

/-- Decodes `k` mod `n + 1` into `FinitaryTMState n` (`0 ↦ halt`, `r + 1 ↦ work ⟨r, _⟩`). -/
def decodeNat (n k : ℕ) : FinitaryTMState n :=
  if h : 0 < k % (n + 1) then
    .work ⟨k % (n + 1) - 1,
      by have hlt : k % (n + 1) < n + 1 := Nat.mod_lt k (Nat.succ_pos n); omega⟩
  else .halt

/-- Definitional equality for `FinitaryTMState.decodeNat`. -/
lemma decodeNat_def (n k : ℕ) :
    decodeNat n k = if h : 0 < k % (n + 1) then
      .work ⟨k % (n + 1) - 1,
        by have hlt : k % (n + 1) < n + 1 := Nat.mod_lt k (Nat.succ_pos n); omega⟩
    else .halt := rfl

/-- Decoding modulo `n + 1` recovers any control state from `FinitaryTMState.encodeNat`. -/
@[simp, grind =] theorem decodeNat_encodeNat {n : ℕ} (q : FinitaryTMState n) :
    decodeNat n q.encodeNat = q := by
  cases q with
  | halt => simp [decodeNat_def]
  | work i =>
    have hmod : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [encodeNat_work, decodeNat_def, dite_eq_left (by omega)]
    exact congrArg FinitaryTMState.work (Fin.ext (by dsimp only; omega))

/-- For every `k : ℕ`, `(decodeNat n k).encodeNat = k % (n + 1)`. -/
@[simp, grind =] theorem encodeNat_decodeNat (n k : ℕ) :
    (decodeNat n k).encodeNat = k % (n + 1) := by
  rw [decodeNat_def]; split_ifs with h <;> simp only [encodeNat_work, encodeNat_halt] <;> omega

/-- `decodeNat n k` depends only on `k % (n + 1)`. -/
@[simp, grind =] theorem decodeNat_mod (n k : ℕ) : decodeNat n (k % (n + 1)) = decodeNat n k := by
  simp only [decodeNat_def, Nat.mod_mod]

/-- `decodeNat n k` equals `halt` if and only if `k % (n + 1) = 0`. -/
theorem decodeNat_eq_halt_iff (n k : ℕ) : decodeNat n k = .halt ↔ k % (n + 1) = 0 := by
  rw [← encodeNat_eq_zero_iff, encodeNat_decodeNat]

end FinitaryTMState

section MachineCoding

/-- Number of encoded $n$-work-state finitary Turing machines:
`(n + 1) * (6 * (n + 1)) ^ (2 * n)`, equal to `Fintype.card (FinitaryTM n)`. -/
def numEncodedFinitaryTM (n : ℕ) : ℕ := (n + 1) * (6 * (n + 1)) ^ (2 * n)

/-- Definitional equality for `numEncodedFinitaryTM`. -/
lemma numEncodedFinitaryTM_def (n : ℕ) :
    numEncodedFinitaryTM n = (n + 1) * (6 * (n + 1)) ^ (2 * n) := rfl

@[simp, grind =] lemma numEncodedFinitaryTM_zero : numEncodedFinitaryTM 0 = 1 := rfl

/-- `numEncodedFinitaryTM n` coincides with `Fintype.card (FinitaryTM n)`. -/
theorem numEncodedFinitaryTM_eq_card (n : ℕ) :
    numEncodedFinitaryTM n = Fintype.card (FinitaryTM n) := by
  rw [FinitaryTM.card, numEncodedFinitaryTM_def]

/-- For every `n : ℕ`, `numEncodedFinitaryTM n` is strictly positive. -/
theorem numEncodedFinitaryTM_pos (n : ℕ) : 0 < numEncodedFinitaryTM n :=
  Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos (by omega))

/-- The machine-count function `numEncodedFinitaryTM` is primitive recursive. -/
theorem primrec_numEncodedFinitaryTM : Primrec numEncodedFinitaryTM :=
  Primrec.nat_mul.comp Primrec.succ
    (Primrec.nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.succ)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

/-- The machine-count function `numEncodedFinitaryTM` is computable. -/
theorem computable_numEncodedFinitaryTM : Computable numEncodedFinitaryTM :=
  primrec_numEncodedFinitaryTM.to_comp

namespace FinitaryTM

/-- Mixed-radix encoding of a transition output `(q, b, d)` into `{0, ..., 6 * (n + 1) - 1}`. -/
def encodeTransEntry {n : ℕ} (res : FinitaryTMState n × Bool × HeadDir) : ℕ :=
  res.2.1.toNat + 2 * res.2.2.encodeNat + 6 * res.1.encodeNat

/-- Definitional equality for `FinitaryTM.encodeTransEntry`. -/
lemma encodeTransEntry_def {n : ℕ} (res : FinitaryTMState n × Bool × HeadDir) :
    encodeTransEntry res = res.2.1.toNat + 2 * res.2.2.encodeNat + 6 * res.1.encodeNat := rfl

/-- Every encoded transition entry is strictly less than `6 * (n + 1)`. -/
theorem encodeTransEntry_lt {n : ℕ} (res : FinitaryTMState n × Bool × HeadDir) :
    encodeTransEntry res < 6 * (n + 1) := by
  rw [encodeTransEntry_def]
  have hb : res.2.1.toNat < 2 := by cases res.2.1 <;> decide
  have hd : res.2.2.encodeNat < 3 := res.2.2.encodeNat_lt
  have hq : res.1.encodeNat < n + 1 := res.1.encodeNat_lt
  omega

/-- Decodes `e : ℕ` into `(q, b, d) : FinitaryTMState n × Bool × HeadDir`. -/
def decodeTransEntry (n e : ℕ) : FinitaryTMState n × Bool × HeadDir :=
  (FinitaryTMState.decodeNat n (e / 6), decide (e % 2 = 1), HeadDir.decodeNat (e / 2))

/-- Definitional equality for `FinitaryTM.decodeTransEntry`. -/
lemma decodeTransEntry_def (n e : ℕ) :
    decodeTransEntry n e =
      (FinitaryTMState.decodeNat n (e / 6), decide (e % 2 = 1), HeadDir.decodeNat (e / 2)) := rfl

/-- Decoding recovers any transition output from `FinitaryTM.encodeTransEntry`. -/
@[simp, grind =] theorem decodeTransEntry_encodeTransEntry {n : ℕ}
    (res : FinitaryTMState n × Bool × HeadDir) :
    decodeTransEntry n (encodeTransEntry res) = res := by
  rcases res with ⟨q, b, d⟩
  rw [decodeTransEntry_def, encodeTransEntry_def]
  have hb : b.toNat < 2 := by cases b <;> decide
  have hd : d.encodeNat < 3 := d.encodeNat_lt
  have h6 : (b.toNat + 2 * d.encodeNat + 6 * q.encodeNat) / 6 = q.encodeNat := by omega
  have h2 : (b.toNat + 2 * d.encodeNat + 6 * q.encodeNat) % 2 = b.toNat := by omega
  have h3 : (b.toNat + 2 * d.encodeNat + 6 * q.encodeNat) / 2 % 3 = d.encodeNat := by omega
  refine Prod.ext (by rw [h6, FinitaryTMState.decodeNat_encodeNat]) (Prod.ext ?_ ?_)
  · rw [h2]; cases b <;> rfl
  · rw [HeadDir.decodeNat_def, h3]; cases d <;> rfl

/-- Re-encoding `decodeTransEntry n e` recovers `e % (6 * (n + 1))`. -/
@[simp, grind =] theorem encodeTransEntry_decodeTransEntry (n e : ℕ) :
    encodeTransEntry (decodeTransEntry n e) = e % (6 * (n + 1)) := by
  rw [encodeTransEntry_def, decodeTransEntry_def]
  simp only [HeadDir.encodeNat_decodeNat, FinitaryTMState.encodeNat_decodeNat]
  have hbool : (decide (e % 2 = 1)).toNat = e % 2 := by
    rcases h : e % 2 with _ | r
    · rfl
    · have : r = 0 := by omega
      subst this; rfl
  rw [hbool]
  set q := e / 6 / (n + 1); set r := e / 6 % (n + 1)
  have hqr : (n + 1) * q + r = e / 6 := Nat.div_add_mod (e / 6) (n + 1)
  have hr : r < n + 1 := Nat.mod_lt (e / 6) (Nat.succ_pos n)
  have hmul : e = 6 * (n + 1) * q + (6 * r + e % 6) :=
    calc e = 6 * (e / 6) + e % 6 := by omega
      _ = 6 * ((n + 1) * q + r) + e % 6 := by rw [← hqr]
      _ = 6 * (n + 1) * q + (6 * r + e % 6) := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  have hmod : e % (6 * (n + 1)) = 6 * r + e % 6 := by
    conv_lhs => rw [hmul]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Extracts the base-`6 * (n + 1)` digit encoding transition `(i, b)` from machine code `code`. -/
def transEntryNat (n code i : ℕ) (b : Bool) : ℕ :=
  (code / (n + 1) / (6 * (n + 1)) ^ (2 * i + b.toNat)) % (6 * (n + 1))

/-- Definitional equality for `FinitaryTM.transEntryNat`. -/
lemma transEntryNat_def (n code i : ℕ) (b : Bool) :
    transEntryNat n code i b =
      (code / (n + 1) / (6 * (n + 1)) ^ (2 * i + b.toNat)) % (6 * (n + 1)) := rfl

/-- Every extracted transition digit is strictly less than `6 * (n + 1)`. -/
theorem transEntryNat_lt (n code i : ℕ) (b : Bool) : transEntryNat n code i b < 6 * (n + 1) :=
  Nat.mod_lt _ (by omega)

/-- `FinitaryTM.transEntryNat` is primitive recursive in `((n, code), (i, b))`. -/
theorem primrec_transEntryNat :
    Primrec fun p : (ℕ × ℕ) × (ℕ × Bool) ↦ transEntryNat p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hn : Primrec fun p : (ℕ × ℕ) × (ℕ × Bool) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hc := Primrec.snd.comp (α := (ℕ × ℕ) × (ℕ × Bool)) Primrec.fst
  have hi := Primrec.fst.comp (α := (ℕ × ℕ) × (ℕ × Bool)) Primrec.snd
  have hb := Primrec.snd.comp (α := (ℕ × ℕ) × (ℕ × Bool)) Primrec.snd
  have hsucc := Primrec.succ.comp hn
  have hbase := Primrec.nat_mul.comp (Primrec.const 6) hsucc
  have hidx := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
    ((Primrec.dom_bool Bool.toNat).comp hb)
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.nat_div.comp hc hsucc) (Primrec.nat_pow.comp hbase hidx)) hbase

/-- Base-`6 * (n + 1)` natural-number encoding of the transition table of `M : FinitaryTM n`. -/
def encodeTableNat {n : ℕ} (M : FinitaryTM n) : ℕ :=
  ∑ j ∈ Finset.range (2 * n),
    (if hj : j < 2 * n then
      encodeTransEntry (M.trans ⟨j / 2, by omega⟩ (decide (j % 2 = 1)))
    else 0) * (6 * (n + 1)) ^ j

/-- Definitional equality for `FinitaryTM.encodeTableNat`. -/
lemma encodeTableNat_def {n : ℕ} (M : FinitaryTM n) :
    encodeTableNat M = ∑ j ∈ Finset.range (2 * n),
      (if hj : j < 2 * n then
        encodeTransEntry (M.trans ⟨j / 2, by omega⟩ (decide (j % 2 = 1)))
      else 0) * (6 * (n + 1)) ^ j := rfl

/-- The encoded transition table of `M` is strictly below `(6 * (n + 1)) ^ (2 * n)`. -/
theorem encodeTableNat_lt {n : ℕ} (M : FinitaryTM n) :
    encodeTableNat M < (6 * (n + 1)) ^ (2 * n) := by
  rw [encodeTableNat_def]
  exact sum_range_base_lt fun j hj ↦ by rw [dite_eq_left hj]; exact encodeTransEntry_lt _

end FinitaryTM

/-- Decodes an arbitrary `code : ℕ` into an $n$-work-state machine `FinitaryTM n`. -/
def decodeFinitaryTM (n code : ℕ) : FinitaryTM n where
  initState := FinitaryTMState.decodeNat n code
  trans i b := FinitaryTM.decodeTransEntry n (FinitaryTM.transEntryNat n code i.val b)

/-- Definitional equality for `decodeFinitaryTM`. -/
lemma decodeFinitaryTM_def (n code : ℕ) :
    decodeFinitaryTM n code =
      { initState := FinitaryTMState.decodeNat n code
        trans := fun i b ↦
          FinitaryTM.decodeTransEntry n (FinitaryTM.transEntryNat n code i.val b) } := rfl

@[simp, grind =] lemma decodeFinitaryTM_initState (n code : ℕ) :
    (decodeFinitaryTM n code).initState = FinitaryTMState.decodeNat n code := rfl

@[simp, grind =] lemma decodeFinitaryTM_trans (n code : ℕ) (i : Fin n) (b : Bool) :
    (decodeFinitaryTM n code).trans i b =
      FinitaryTM.decodeTransEntry n (FinitaryTM.transEntryNat n code i.val b) := rfl

/-- Encodes `M : FinitaryTM n` as a natural number strictly below `numEncodedFinitaryTM n`. -/
def encodeFinitaryTM {n : ℕ} (M : FinitaryTM n) : ℕ :=
  M.initState.encodeNat + (n + 1) * FinitaryTM.encodeTableNat M

/-- Definitional equality for `encodeFinitaryTM`. -/
lemma encodeFinitaryTM_def {n : ℕ} (M : FinitaryTM n) :
    encodeFinitaryTM M = M.initState.encodeNat + (n + 1) * FinitaryTM.encodeTableNat M := rfl

/-- Every encoded $n$-work-state machine lies strictly below `numEncodedFinitaryTM n`. -/
theorem encodeFinitaryTM_lt {n : ℕ} (M : FinitaryTM n) :
    encodeFinitaryTM M < numEncodedFinitaryTM n := by
  rw [encodeFinitaryTM_def, numEncodedFinitaryTM_def]
  calc M.initState.encodeNat + (n + 1) * FinitaryTM.encodeTableNat M
      < (n + 1) + (n + 1) * FinitaryTM.encodeTableNat M :=
        Nat.add_lt_add_right M.initState.encodeNat_lt _
    _ = (n + 1) * (FinitaryTM.encodeTableNat M + 1) := by rw [Nat.mul_add, mul_one, add_comm]
    _ ≤ (n + 1) * (6 * (n + 1)) ^ (2 * n) :=
        Nat.mul_le_mul_left (n + 1) (FinitaryTM.encodeTableNat_lt M)

/-- Decoding the encoding of any `M : FinitaryTM n` recovers `M` identically. -/
@[simp, grind =] theorem decodeFinitaryTM_encodeFinitaryTM {n : ℕ} (M : FinitaryTM n) :
    decodeFinitaryTM n (encodeFinitaryTM M) = M := by
  have hinit : M.initState.encodeNat < n + 1 := M.initState.encodeNat_lt
  ext : 1
  · rw [decodeFinitaryTM_initState, encodeFinitaryTM_def, ← FinitaryTMState.decodeNat_mod,
      add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hinit, FinitaryTMState.decodeNat_encodeNat]
  · funext i b
    rw [decodeFinitaryTM_trans, FinitaryTM.transEntryNat_def, encodeFinitaryTM_def, add_comm,
      Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hinit, add_zero,
      FinitaryTM.encodeTableNat_def]
    have hidx : 2 * i.val + b.toNat < 2 * n := by cases b <;> dsimp [Bool.toNat] <;> omega
    have hdigit := sum_range_base_div_mod (B := 6 * (n + 1)) (m := 2 * n) (by omega)
      (f := fun j ↦ if hj : j < 2 * n then
        FinitaryTM.encodeTransEntry (M.trans ⟨j / 2, by omega⟩ (decide (j % 2 = 1))) else 0)
      (fun j hj ↦ by rw [dite_eq_left hj]; exact FinitaryTM.encodeTransEntry_lt _) hidx
    rw [hdigit, dite_eq_left hidx]
    have hfin : (⟨(2 * i.val + b.toNat) / 2, by omega⟩ : Fin n) = i :=
      Fin.ext (by cases b <;> dsimp [Bool.toNat] <;> omega)
    have hbool : decide ((2 * i.val + b.toNat) % 2 = 1) = b := by cases b <;> simp [Bool.toNat]
    rw [hfin, hbool, FinitaryTM.decodeTransEntry_encodeTransEntry]

/-- Re-encoding `decodeFinitaryTM n code` recovers `code` when `code < numEncodedFinitaryTM n`. -/
theorem encodeFinitaryTM_decodeFinitaryTM {n code : ℕ} (hcode : code < numEncodedFinitaryTM n) :
    encodeFinitaryTM (decodeFinitaryTM n code) = code := by
  rw [encodeFinitaryTM_def, FinitaryTM.encodeTableNat_def]
  simp only [decodeFinitaryTM_initState, decodeFinitaryTM_trans,
    FinitaryTMState.encodeNat_decodeNat, FinitaryTM.encodeTransEntry_decodeTransEntry]
  have hdiv : code / (n + 1) < (6 * (n + 1)) ^ (2 * n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos n), mul_comm]; exact hcode
  have hcongr : ∑ j ∈ Finset.range (2 * n),
      (if hj : j < 2 * n then
        FinitaryTM.transEntryNat n code (j / 2) (decide (j % 2 = 1)) % (6 * (n + 1))
      else 0) * (6 * (n + 1)) ^ j =
      ∑ j ∈ Finset.range (2 * n),
        ((code / (n + 1)) / (6 * (n + 1)) ^ j % (6 * (n + 1))) * (6 * (n + 1)) ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hj), FinitaryTM.transEntryNat_def, Nat.mod_mod]
    have hjeq : 2 * (j / 2) + (decide (j % 2 = 1)).toNat = j := by
      rcases hmod : j % 2 with _ | r
      · simp [Bool.toNat]; omega
      · have : r = 0 := by omega
        subst this; simp [Bool.toNat]; omega
    rw [hjeq]
  rw [hcongr, sum_range_base_reconstruct (by omega) hdiv]
  exact Nat.mod_add_div code (n + 1)

/-- `encodeFinitaryTM` is injective on `FinitaryTM n`. -/
theorem encodeFinitaryTM_injective (n : ℕ) : Function.Injective (@encodeFinitaryTM n) :=
  Function.LeftInverse.injective decodeFinitaryTM_encodeFinitaryTM

/-- Every $n$-work-state machine is decoded from some code `< numEncodedFinitaryTM n`. -/
theorem exists_code_lt_decodeFinitaryTM_eq {n : ℕ} (M : FinitaryTM n) :
    ∃ code < numEncodedFinitaryTM n, decodeFinitaryTM n code = M :=
  ⟨encodeFinitaryTM M, encodeFinitaryTM_lt M, decodeFinitaryTM_encodeFinitaryTM M⟩

/-- Explicit bijection between `FinitaryTM n` and `Fin (numEncodedFinitaryTM n)`. -/
def equivFinEncodedFinitaryTM (n : ℕ) : FinitaryTM n ≃ Fin (numEncodedFinitaryTM n) where
  toFun M := ⟨encodeFinitaryTM M, encodeFinitaryTM_lt M⟩
  invFun c := decodeFinitaryTM n c.val
  left_inv M := decodeFinitaryTM_encodeFinitaryTM M
  right_inv c := Fin.ext (encodeFinitaryTM_decodeFinitaryTM c.isLt)

/-- Definitional equality for `equivFinEncodedFinitaryTM`. -/
lemma equivFinEncodedFinitaryTM_def (n : ℕ) :
    equivFinEncodedFinitaryTM n =
      ⟨fun M ↦ ⟨encodeFinitaryTM M, encodeFinitaryTM_lt M⟩, fun c ↦ decodeFinitaryTM n c.val,
        decodeFinitaryTM_encodeFinitaryTM,
        fun c ↦ Fin.ext (encodeFinitaryTM_decodeFinitaryTM c.isLt)⟩ := rfl

@[simp, grind =] lemma equivFinEncodedFinitaryTM_apply {n : ℕ} (M : FinitaryTM n) :
    (equivFinEncodedFinitaryTM n M).val = encodeFinitaryTM M := rfl

@[simp, grind =] lemma equivFinEncodedFinitaryTM_symm_apply {n : ℕ}
    (c : Fin (numEncodedFinitaryTM n)) :
    (equivFinEncodedFinitaryTM n).symm c = decodeFinitaryTM n c.val := rfl

end MachineCoding

namespace FinitaryTM

/-- Sets or clears bit `h` of the binary tape bitmask `mask : ℕ` according to `b : Bool`. -/
def setBitNat (mask h : ℕ) (b : Bool) : ℕ :=
  if b then Nat.lor mask (2 ^ h) else Nat.ldiff mask (2 ^ h)

/-- Definitional equality for `FinitaryTM.setBitNat`. -/
lemma setBitNat_def (mask h : ℕ) (b : Bool) :
    setBitNat mask h b = if b then Nat.lor mask (2 ^ h) else Nat.ldiff mask (2 ^ h) := rfl

/-- Updating bit `h` of `mask` agrees pointwise with `Function.update` on `mask.testBit`. -/
@[simp, grind =] theorem testBit_setBitNat (mask h : ℕ) (b : Bool) (i : ℕ) :
    (setBitNat mask h b).testBit i = Function.update (fun j ↦ mask.testBit j) h b i := by
  by_cases hi : i = h
  · subst hi; cases b <;> simp [setBitNat_def, Nat.testBit_ldiff]
  · have hpow : (2 ^ h).testBit i = false := by
      rw [Nat.testBit_two_pow, decide_eq_false_iff_not]; exact Ne.symm hi
    cases b <;> simp [setBitNat_def, hi, Nat.testBit_ldiff, hpow]

/-- `FinitaryTM.setBitNat` is primitive recursive. -/
theorem primrec_setBitNat : Primrec fun p : (ℕ × ℕ) × Bool ↦ setBitNat p.1.1 p.1.2 p.2 := by
  have hpow := Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.snd.comp (α := (ℕ × ℕ) × Bool) Primrec.fst)
  have hmask := Primrec.fst.comp (α := (ℕ × ℕ) × Bool) Primrec.fst
  exact (Primrec.cond Primrec.snd (Primrec.nat_lor.comp hmask hpow)
    (Primrec.nat_ldiff.comp hmask hpow)).of_eq fun ⟨⟨_, _⟩, b⟩ ↦ by cases b <;> rfl

/-- Packed Cantor-pair initial configuration of `decodeFinitaryTM n code` on `unaryTape 0`. -/
def initConfigNat (n code : ℕ) : ℕ := Nat.pair (code % (n + 1)) (Nat.pair 0 0)

/-- Definitional equality for `FinitaryTM.initConfigNat`. -/
lemma initConfigNat_def (n code : ℕ) :
    initConfigNat n code = Nat.pair (code % (n + 1)) (Nat.pair 0 0) := rfl

@[simp, grind =] lemma initConfigNat_state (n code : ℕ) :
    (initConfigNat n code).unpair.1 = code % (n + 1) := by rw [initConfigNat_def, Nat.unpair_pair]

@[simp, grind =] lemma initConfigNat_head (n code : ℕ) :
    (initConfigNat n code).unpair.2.unpair.1 = 0 := by
  rw [initConfigNat_def, Nat.unpair_pair, Nat.unpair_pair]

@[simp, grind =] lemma initConfigNat_tape (n code : ℕ) :
    (initConfigNat n code).unpair.2.unpair.2 = 0 := by
  rw [initConfigNat_def, Nat.unpair_pair, Nat.unpair_pair]

/-- `FinitaryTM.initConfigNat` is primitive recursive. -/
theorem primrec_initConfigNat : Primrec₂ initConfigNat :=
  Primrec₂.natPair.comp
    (Primrec.nat_mod.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.const (Nat.pair 0 0))

/-- Single-step transition on packed configurations `cfg = Nat.pair s (Nat.pair h m)` for
`decodeFinitaryTM n code`. Halting configurations (`s = 0`) remain fixed. -/
def evalStepNat (n code cfg : ℕ) : ℕ :=
  let s := cfg.unpair.1
  if s = 0 then cfg
  else
    let h := cfg.unpair.2.unpair.1
    let mask := cfg.unpair.2.unpair.2
    let entry := transEntryNat n code (s - 1) (mask.testBit h)
    Nat.pair ((entry / 6) % (n + 1))
      (Nat.pair (HeadDir.moveNat (entry / 2) h) (setBitNat mask h (decide (entry % 2 = 1))))

/-- Definitional equality for `FinitaryTM.evalStepNat`. -/
lemma evalStepNat_def (n code cfg : ℕ) :
    evalStepNat n code cfg =
      if cfg.unpair.1 = 0 then cfg
      else
        let h := cfg.unpair.2.unpair.1
        let mask := cfg.unpair.2.unpair.2
        let entry := transEntryNat n code (cfg.unpair.1 - 1) (mask.testBit h)
        Nat.pair ((entry / 6) % (n + 1))
          (Nat.pair (HeadDir.moveNat (entry / 2) h)
            (setBitNat mask h (decide (entry % 2 = 1)))) := rfl

@[simp, grind =] lemma evalStepNat_halt (n code h mask : ℕ) :
    evalStepNat n code (Nat.pair 0 (Nat.pair h mask)) = Nat.pair 0 (Nat.pair h mask) := by
  rw [evalStepNat_def]; simp [Nat.unpair_pair]

/-- `FinitaryTM.evalStepNat` is primitive recursive in `((n, code), cfg)`. -/
theorem primrec_evalStepNat : Primrec fun p : (ℕ × ℕ) × ℕ ↦ evalStepNat p.1.1 p.1.2 p.2 := by
  have hn := Primrec.fst.comp (α := (ℕ × ℕ) × ℕ) Primrec.fst
  have hc := Primrec.snd.comp (α := (ℕ × ℕ) × ℕ) Primrec.fst
  have hs := Primrec.fst.comp (Primrec.unpair.comp (α := (ℕ × ℕ) × ℕ) Primrec.snd)
  have h2 := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (α := (ℕ × ℕ) × ℕ) Primrec.snd))
  have hh := Primrec.fst.comp h2; have hm := Primrec.snd.comp h2
  have he := primrec_transEntryNat.comp
    ((hn.pair hc).pair ((Primrec.pred.comp hs).pair (Primrec.nat_testBit.comp hm hh)))
  have hq := Primrec.nat_mod.comp (Primrec.nat_div.comp he (Primrec.const 6)) (Primrec.succ.comp hn)
  have hbit :=
    (Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 1)).decide
  have hhd := HeadDir.primrec_moveNat.comp (Primrec.nat_div.comp he (Primrec.const 2)) hh
  have hmk := primrec_setBitNat.comp ((hm.pair hh).pair hbit)
  exact (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) Primrec.snd
    (Primrec₂.natPair.comp hq (Primrec₂.natPair.comp hhd hmk))).of_eq fun _ ↦ rfl

/-- Packed configuration after `t` steps of `decodeFinitaryTM n code` on `unaryTape 0`. -/
def evalStepsNat (n code : ℕ) : ℕ → ℕ
  | 0 => initConfigNat n code
  | t + 1 => evalStepNat n code (evalStepsNat n code t)

@[simp, grind =] lemma evalStepsNat_zero (n code : ℕ) :
    evalStepsNat n code 0 = initConfigNat n code := rfl

@[simp, grind =] lemma evalStepsNat_succ (n code t : ℕ) :
    evalStepsNat n code (t + 1) = evalStepNat n code (evalStepsNat n code t) := rfl

/-- `evalStepsNat n code t` equals the `t`-fold iterate of `evalStepNat n code`. -/
theorem evalStepsNat_eq_iterate (n code t : ℕ) :
    evalStepsNat n code t = (evalStepNat n code)^[t] (initConfigNat n code) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evalStepsNat_succ, ih, Function.iterate_succ_apply']

/-- `FinitaryTM.evalStepsNat` is primitive recursive in `(n, code, t)`. -/
theorem primrec_evalStepsNat : Primrec fun p : ℕ × ℕ × ℕ ↦ evalStepsNat p.1 p.2.1 p.2.2 := by
  have hh : Primrec₂ fun (p : ℕ × ℕ × ℕ) (cfg : ℕ) ↦ evalStepNat p.1 p.2.1 cfg :=
    (primrec_evalStepNat.comp (((Primrec.fst.comp Primrec.fst).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)).to₂
  exact (Primrec.nat_iterate (Primrec.snd.comp Primrec.snd)
    (primrec_initConfigNat.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) hh).of_eq
      fun ⟨n, code, t⟩ ↦ (evalStepsNat_eq_iterate n code t).symm

private lemma evalStepNat_correspondence (n code cfg : ℕ)
    (c : OneTapeTMConfig (FinitaryTMState n))
    (hstate : cfg.unpair.1 = c.state.encodeNat) (hhead : cfg.unpair.2.unpair.1 = c.head)
    (htape : ∀ i : ℕ, cfg.unpair.2.unpair.2.testBit i = c.tape i) :
    (evalStepNat n code cfg).unpair.1 = ((decodeFinitaryTM n code).step c).state.encodeNat ∧
    (evalStepNat n code cfg).unpair.2.unpair.1 = ((decodeFinitaryTM n code).step c).head ∧
    ∀ i : ℕ, (evalStepNat n code cfg).unpair.2.unpair.2.testBit i =
      ((decodeFinitaryTM n code).step c).tape i := by
  rcases c with ⟨q, head, tape⟩; dsimp only at hstate hhead htape; rw [evalStepNat_def]
  cases q with
  | halt =>
    rw [FinitaryTMState.encodeNat_halt] at hstate
    rw [ite_eq_left hstate, step_halt]; exact ⟨hstate, hhead, htape⟩
  | work i =>
    rw [FinitaryTMState.encodeNat_work] at hstate
    have hne : cfg.unpair.1 ≠ 0 := by omega
    have hsub : cfg.unpair.1 - 1 = i.val := by omega
    have hbit : cfg.unpair.2.unpair.2.testBit cfg.unpair.2.unpair.1 = tape head := by
      rw [hhead, htape head]
    rw [ite_eq_right hne, step_work, decodeFinitaryTM_trans, decodeTransEntry_def]
    simp only [hsub, hbit, Nat.unpair_pair]
    refine ⟨by simp only [FinitaryTMState.encodeNat_decodeNat],
      by rw [hhead, HeadDir.moveNat_eq_move_decodeNat], fun j ↦ ?_⟩
    rw [testBit_setBitNat, hhead]
    by_cases hj : j = head
    · subst hj; simp
    · simp [hj, htape j]

private theorem evalStepsNat_correspondence (n code t : ℕ) :
    (evalStepsNat n code t).unpair.1 =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).state.encodeNat ∧
    (evalStepsNat n code t).unpair.2.unpair.1 =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).head ∧
    ∀ i : ℕ, (evalStepsNat n code t).unpair.2.unpair.2.testBit i =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).tape i := by
  induction t with
  | zero =>
    exact ⟨by simp [evalStepsNat_zero, initConfigNat_state, decodeFinitaryTM_initState],
      by simp [evalStepsNat_zero, initConfigNat_head],
      fun i ↦ by simp [evalStepsNat_zero, initConfigNat_tape]⟩
  | succ t ih =>
    rw [evalStepsNat_succ, evalSteps_succ]
    exact evalStepNat_correspondence n code _ _ ih.1 ih.2.1 ih.2.2

/-- The encoded state field of `evalStepsNat n code t` equals `state.encodeNat`. -/
theorem evalStepsNat_state_encodeNat (n code t : ℕ) :
    (evalStepsNat n code t).unpair.1 =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).state.encodeNat :=
  (evalStepsNat_correspondence n code t).1

/-- Decoding the state field of `evalStepsNat n code t` yields the control state. -/
theorem evalStepsNat_state (n code t : ℕ) :
    FinitaryTMState.decodeNat n (evalStepsNat n code t).unpair.1 =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).state := by
  rw [evalStepsNat_state_encodeNat, FinitaryTMState.decodeNat_encodeNat]

/-- The head field of `evalStepsNat n code t` equals the head position. -/
theorem evalStepsNat_head (n code t : ℕ) :
    (evalStepsNat n code t).unpair.2.unpair.1 =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).head :=
  (evalStepsNat_correspondence n code t).2.1

/-- Every bit `i` of the tape bitmask of `evalStepsNat n code t` equals the tape bit `i`. -/
theorem evalStepsNat_tape (n code t i : ℕ) :
    (evalStepsNat n code t).unpair.2.unpair.2.testBit i =
      ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).tape i :=
  (evalStepsNat_correspondence n code t).2.2 i

/-- Full correspondence between `evalStepsNat n code t` and `FinitaryTM.evalSteps`. -/
theorem evalStepsNat_eq (n code t : ℕ) :
    FinitaryTMState.decodeNat n (evalStepsNat n code t).unpair.1 =
        ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).state ∧
      (evalStepsNat n code t).unpair.2.unpair.1 =
        ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).head ∧
      ∀ i : ℕ, (evalStepsNat n code t).unpair.2.unpair.2.testBit i =
        ((decodeFinitaryTM n code).evalSteps t (unaryTape 0)).tape i :=
  ⟨evalStepsNat_state n code t, evalStepsNat_head n code t, evalStepsNat_tape n code t⟩

/-- Boolean halting test at step `t` on blank input for `decodeFinitaryTM n code`. -/
def haltsInStepsNat (n code t : ℕ) : Bool := decide ((evalStepsNat n code t).unpair.1 = 0)

/-- Definitional equality for `FinitaryTM.haltsInStepsNat`. -/
lemma haltsInStepsNat_def (n code t : ℕ) :
    haltsInStepsNat n code t = decide ((evalStepsNat n code t).unpair.1 = 0) := rfl

/-- `haltsInStepsNat n code t = true` iff `decodeFinitaryTM n code` halts in `t` steps. -/
@[simp, grind =] theorem haltsInStepsNat_eq_true_iff (n code t : ℕ) :
    haltsInStepsNat n code t = true ↔ (decodeFinitaryTM n code).HaltsInStepsOnBlank t := by
  rw [haltsInStepsNat_def, decide_eq_true_iff, evalStepsNat_state_encodeNat,
    FinitaryTMState.encodeNat_eq_zero_iff, haltsInStepsOnBlank_iff]

/-- `haltsInStepsNat n code t = false` iff `decodeFinitaryTM n code` has not halted by step `t`. -/
theorem haltsInStepsNat_eq_false_iff (n code t : ℕ) :
    haltsInStepsNat n code t = false ↔ ¬ (decodeFinitaryTM n code).HaltsInStepsOnBlank t := by
  rw [← haltsInStepsNat_eq_true_iff, Bool.eq_false_iff]

/-- Monotonicity of `haltsInStepsNat` in the step budget `t`. -/
theorem haltsInStepsNat_mono {n code t₁ t₂ : ℕ}
    (ht : haltsInStepsNat n code t₁ = true) (hle : t₁ ≤ t₂) : haltsInStepsNat n code t₂ = true :=
  (haltsInStepsNat_eq_true_iff n code t₂).mpr
    (((haltsInStepsNat_eq_true_iff n code t₁).mp ht).mono hle)

/-- `FinitaryTM.haltsInStepsNat` is primitive recursive in `(n, code, t)`. -/
theorem primrec_haltsInStepsNat : Primrec fun p : ℕ × ℕ × ℕ ↦ haltsInStepsNat p.1 p.2.1 p.2.2 :=
  (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp primrec_evalStepsNat))
    (Primrec.const 0)).decide

/-- `FinitaryTM.haltsInStepsNat` is computable in `(n, code, t)`. -/
theorem computable_haltsInStepsNat :
    Computable fun p : ℕ × ℕ × ℕ ↦ haltsInStepsNat p.1 p.2.1 p.2.2 :=
  primrec_haltsInStepsNat.to_comp

/-- Cantor-unpaired `ℕ → Bool` version of `primrec_haltsInStepsNat`. -/
theorem primrec_haltsInStepsNat_natPair :
    Primrec fun p : ℕ ↦ haltsInStepsNat p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2 :=
  primrec_unpair3_apply primrec_haltsInStepsNat

/-- Cantor-unpaired `ℕ → Bool` version of `computable_haltsInStepsNat`. -/
theorem computable_haltsInStepsNat_natPair :
    Computable fun p : ℕ ↦ haltsInStepsNat p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2 :=
  primrec_haltsInStepsNat_natPair.to_comp

/-- Number of set bits (`true`) of `mask : ℕ` strictly below cutoff `k : ℕ`. -/
def countBitsBelow (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBitsBelow mask k + if mask.testBit k then 1 else 0

@[simp, grind =] lemma countBitsBelow_zero (mask : ℕ) : countBitsBelow mask 0 = 0 := rfl

@[simp, grind =] lemma countBitsBelow_succ (mask k : ℕ) :
    countBitsBelow mask (k + 1) = countBitsBelow mask k + if mask.testBit k then 1 else 0 := rfl

/-- `countBitsBelow mask k` equals `((Finset.range k).filter (mask.testBit · = true)).card`. -/
theorem countBitsBelow_eq_card_filter (mask k : ℕ) :
    countBitsBelow mask k = ((Finset.range k).filter (fun i ↦ mask.testBit i = true)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [countBitsBelow_succ, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hb
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

/-- `countBitsBelow mask k` equals `∑ i ∈ Finset.range k, if mask.testBit i then 1 else 0`. -/
theorem countBitsBelow_eq_sum (mask k : ℕ) :
    countBitsBelow mask k = ∑ i ∈ Finset.range k, if mask.testBit i then 1 else 0 := by
  induction k with | zero => simp | succ k ih => rw [countBitsBelow_succ, Finset.sum_range_succ, ih]

/-- `countBitsBelow mask k` is bounded above by `k`. -/
theorem countBitsBelow_le (mask k : ℕ) : countBitsBelow mask k ≤ k := by
  rw [countBitsBelow_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)

/-- `FinitaryTM.countBitsBelow` is primitive recursive. -/
theorem primrec_countBitsBelow : Primrec₂ countBitsBelow := by
  have hstep : Primrec₂ fun (mask : ℕ) (p : ℕ × ℕ) ↦ p.2 + if mask.testBit p.1 then 1 else 0 :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.cond (Primrec.nat_testBit.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const 1) (Primrec.const 0))).to₂.of_eq fun m ⟨k, _⟩ ↦ by
      cases m.testBit k <;> rfl
  refine (Primrec.nat_rec (Primrec.const 0) hstep).of_eq fun m k ↦ ?_
  induction k with | zero => rfl | succ k ih => simp only [countBitsBelow_succ, ih]

/-- Number of `true` tape bits below `t` after `t` steps of `decodeFinitaryTM n code`. -/
def scoreAtStepNat (n code t : ℕ) : ℕ :=
  countBitsBelow (evalStepsNat n code t).unpair.2.unpair.2 t

/-- Definitional equality for `FinitaryTM.scoreAtStepNat`. -/
lemma scoreAtStepNat_def (n code t : ℕ) :
    scoreAtStepNat n code t = countBitsBelow (evalStepsNat n code t).unpair.2.unpair.2 t := rfl

@[simp, grind =] lemma scoreAtStepNat_zero (n code : ℕ) : scoreAtStepNat n code 0 = 0 := rfl

/-- `scoreAtStepNat n code t` is bounded above by `t`. -/
theorem scoreAtStepNat_le (n code t : ℕ) : scoreAtStepNat n code t ≤ t := countBitsBelow_le _ t

/-- Whenever `decodeFinitaryTM n code` halts by step `t` on blank input,
`scoreAtStepNat n code t = (decodeFinitaryTM n code).score`. -/
theorem scoreAtStepNat_eq_score {n code t : ℕ}
    (ht : (decodeFinitaryTM n code).HaltsInStepsOnBlank t) :
    scoreAtStepNat n code t = (decodeFinitaryTM n code).score := by
  have heval := (decodeFinitaryTM n code).evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank ht
  rw [scoreAtStepNat_def, countBitsBelow_eq_card_filter,
    (decodeFinitaryTM n code).score_eq_card_filter_of_le ⟨t, ht⟩
      ((decodeFinitaryTM n code).time_le_of_haltsInStepsOnBlank ht)]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, evalStepsNat_tape, heval]

/-- `FinitaryTM.scoreAtStepNat` is primitive recursive in `(n, code, t)`. -/
theorem primrec_scoreAtStepNat : Primrec fun p : ℕ × ℕ × ℕ ↦ scoreAtStepNat p.1 p.2.1 p.2.2 :=
  primrec_countBitsBelow.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp primrec_evalStepsNat)))) (Primrec.snd.comp Primrec.snd)

/-- `FinitaryTM.scoreAtStepNat` is computable in `(n, code, t)`. -/
theorem computable_scoreAtStepNat :
    Computable fun p : ℕ × ℕ × ℕ ↦ scoreAtStepNat p.1 p.2.1 p.2.2 := primrec_scoreAtStepNat.to_comp

/-- Cantor-unpaired `ℕ → ℕ` version of `primrec_scoreAtStepNat`. -/
theorem primrec_scoreAtStepNat_natPair :
    Primrec fun p : ℕ ↦ scoreAtStepNat p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2 :=
  primrec_unpair3_apply primrec_scoreAtStepNat

/-- Cantor-unpaired `ℕ → ℕ` version of `computable_scoreAtStepNat`. -/
theorem computable_scoreAtStepNat_natPair :
    Computable fun p : ℕ ↦ scoreAtStepNat p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2 :=
  primrec_scoreAtStepNat_natPair.to_comp

/-- Maximum blank-input halting score at step `t` among encoded machines with code `< m`. -/
def maxHaltingScoreBelow (n t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (maxHaltingScoreBelow n t m)
      (if haltsInStepsNat n m t then scoreAtStepNat n m t else 0)

@[simp, grind =] lemma maxHaltingScoreBelow_zero (n t : ℕ) : maxHaltingScoreBelow n t 0 = 0 := rfl

@[simp, grind =] lemma maxHaltingScoreBelow_succ (n t m : ℕ) :
    maxHaltingScoreBelow n t (m + 1) = max (maxHaltingScoreBelow n t m)
      (if haltsInStepsNat n m t then scoreAtStepNat n m t else 0) := rfl

/-- `maxHaltingScoreBelow n t m` equals `Finset.sup` over `Finset.range m`. -/
theorem maxHaltingScoreBelow_eq_sup (n t m : ℕ) :
    maxHaltingScoreBelow n t m = (Finset.range m).sup
      (fun c ↦ if haltsInStepsNat n c t then scoreAtStepNat n c t else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [maxHaltingScoreBelow_succ, ih, Finset.range_add_one, Finset.sup_insert, sup_comm]

/-- `FinitaryTM.maxHaltingScoreBelow` is primitive recursive in `(n, t, m)`. -/
theorem primrec_maxHaltingScoreBelow :
    Primrec fun p : ℕ × ℕ × ℕ ↦ maxHaltingScoreBelow p.1 p.2.1 p.2.2 := by
  have htriple : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ (q.1.1, q.2.1, q.1.2) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst))
  have hguarded : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      if haltsInStepsNat q.1.1 q.2.1 q.1.2 then scoreAtStepNat q.1.1 q.2.1 q.1.2 else 0 :=
    (Primrec.cond (primrec_haltsInStepsNat.comp htriple)
      (primrec_scoreAtStepNat.comp htriple) (Primrec.const 0)).of_eq
        fun ⟨⟨n, t⟩, ⟨c, _⟩⟩ ↦ by cases haltsInStepsNat n c t <;> rfl
  have hrec := (Primrec.nat_rec (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd) hguarded).to₂).comp
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine hrec.of_eq fun ⟨n, t, m⟩ ↦ ?_
  induction m with | zero => rfl | succ m ih => simp only [maxHaltingScoreBelow_succ, ih]

end FinitaryTM

section BusyBeaverApprox

/-- Step-bounded approximation to Radó's Busy Beaver ones-count function $\Sigma(n)$: maximum of
`FinitaryTM.scoreAtStepNat n c t` over all `c < numEncodedFinitaryTM n` halting within `t` steps
on blank input `unaryTape 0`. -/
def finitaryBusyBeaverApprox (n t : ℕ) : ℕ :=
  FinitaryTM.maxHaltingScoreBelow n t (numEncodedFinitaryTM n)

/-- Definitional equality for `finitaryBusyBeaverApprox`. -/
lemma finitaryBusyBeaverApprox_def (n t : ℕ) :
    finitaryBusyBeaverApprox n t =
      FinitaryTM.maxHaltingScoreBelow n t (numEncodedFinitaryTM n) := rfl

/-- `Finset.sup` characterization of `finitaryBusyBeaverApprox n t`. -/
theorem finitaryBusyBeaverApprox_eq_sup (n t : ℕ) :
    finitaryBusyBeaverApprox n t = (Finset.range (numEncodedFinitaryTM n)).sup
      (fun c ↦ if FinitaryTM.haltsInStepsNat n c t then
        FinitaryTM.scoreAtStepNat n c t else 0) :=
  FinitaryTM.maxHaltingScoreBelow_eq_sup n t (numEncodedFinitaryTM n)

/-- At `n = 0`, `finitaryBusyBeaverApprox 0 t = 0` for every step bound `t`. -/
@[simp, grind =] theorem finitaryBusyBeaverApprox_zero_left (t : ℕ) :
    finitaryBusyBeaverApprox 0 t = 0 := by
  rw [finitaryBusyBeaverApprox_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun c _ ↦ ?_)
  split_ifs with hc
  · rw [FinitaryTM.scoreAtStepNat_eq_score ((FinitaryTM.haltsInStepsNat_eq_true_iff 0 c t).mp hc)]
    exact (score_le_finitaryBusyBeaverSigma _).trans_eq finitaryBusyBeaverSigma_zero
  · exact le_rfl

/-- At `t = 0`, `finitaryBusyBeaverApprox n 0 = 0` for every state count `n`. -/
@[simp, grind =] theorem finitaryBusyBeaverApprox_zero_right (n : ℕ) :
    finitaryBusyBeaverApprox n 0 = 0 := by
  rw [finitaryBusyBeaverApprox_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ by split_ifs <;> simp)

/-- `finitaryBusyBeaverApprox n t` is bounded above by the step bound `t`. -/
theorem finitaryBusyBeaverApprox_le_step (n t : ℕ) : finitaryBusyBeaverApprox n t ≤ t := by
  rw [finitaryBusyBeaverApprox_eq_sup]
  exact Finset.sup_le fun c _ ↦ by
    split_ifs; · exact FinitaryTM.scoreAtStepNat_le n c t
    · exact Nat.zero_le t

/-- If an $n$-work-state machine `M` halts within `t` steps on blank input, then
`M.score ≤ finitaryBusyBeaverApprox n t`. -/
theorem score_le_finitaryBusyBeaverApprox_of_haltsInStepsOnBlank {n t : ℕ} {M : FinitaryTM n}
    (ht : M.HaltsInStepsOnBlank t) :
    M.score ≤ finitaryBusyBeaverApprox n t := by
  rw [finitaryBusyBeaverApprox_eq_sup]
  have ht' : (decodeFinitaryTM n (encodeFinitaryTM M)).HaltsInStepsOnBlank t := by
    rwa [decodeFinitaryTM_encodeFinitaryTM]
  have hbool := (FinitaryTM.haltsInStepsNat_eq_true_iff n (encodeFinitaryTM M) t).mpr ht'
  have hscore : FinitaryTM.scoreAtStepNat n (encodeFinitaryTM M) t = M.score := by
    rw [FinitaryTM.scoreAtStepNat_eq_score ht', decodeFinitaryTM_encodeFinitaryTM]
  calc M.score = if FinitaryTM.haltsInStepsNat n (encodeFinitaryTM M) t then
        FinitaryTM.scoreAtStepNat n (encodeFinitaryTM M) t else 0 := by simp [hbool, hscore]
    _ ≤ _ := Finset.le_sup (f := fun c ↦ if FinitaryTM.haltsInStepsNat n c t then
        FinitaryTM.scoreAtStepNat n c t else 0) (Finset.mem_range.mpr (encodeFinitaryTM_lt M))

/-- Whenever `n ≤ t`, `n ≤ finitaryBusyBeaverApprox n t`, witnessed by `finitaryWriteUnaryTM`. -/
theorem le_finitaryBusyBeaverApprox_of_le {n t : ℕ} (hnt : n ≤ t) :
    n ≤ finitaryBusyBeaverApprox n t := by
  simpa using score_le_finitaryBusyBeaverApprox_of_haltsInStepsOnBlank
    ((finitaryWriteUnaryTM_haltsInStepsOnBlank n).mono hnt)

/-- Explicit nontrivial evaluation witness: `finitaryBusyBeaverApprox 1 1 = 1`. -/
@[simp, grind =] theorem finitaryBusyBeaverApprox_one_one : finitaryBusyBeaverApprox 1 1 = 1 :=
  le_antisymm (finitaryBusyBeaverApprox_le_step 1 1) (le_finitaryBusyBeaverApprox_of_le le_rfl)

/-- `finitaryBusyBeaverApprox n t` is monotone in the step count `t`. -/
theorem finitaryBusyBeaverApprox_mono_right {n t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    finitaryBusyBeaverApprox n t₁ ≤ finitaryBusyBeaverApprox n t₂ := by
  rw [finitaryBusyBeaverApprox_eq_sup, finitaryBusyBeaverApprox_eq_sup]
  refine Finset.sup_mono_fun fun c _ ↦ ?_
  by_cases hc : FinitaryTM.haltsInStepsNat n c t₁ = true
  · have hc2 := FinitaryTM.haltsInStepsNat_mono hc hle
    simp only [hc, hc2, ↓reduceIte]
    rw [FinitaryTM.scoreAtStepNat_eq_score ((FinitaryTM.haltsInStepsNat_eq_true_iff n c t₁).mp hc),
      FinitaryTM.scoreAtStepNat_eq_score ((FinitaryTM.haltsInStepsNat_eq_true_iff n c t₂).mp hc2)]
  · simp [Bool.eq_false_iff.mpr hc]

/-- `finitaryBusyBeaverApprox n t` is monotone in the number of working states `n`. -/
theorem finitaryBusyBeaverApprox_mono_left {n₁ n₂ t : ℕ} (hle : n₁ ≤ n₂) :
    finitaryBusyBeaverApprox n₁ t ≤ finitaryBusyBeaverApprox n₂ t := by
  rw [finitaryBusyBeaverApprox_eq_sup]
  refine Finset.sup_le fun c _ ↦ ?_
  by_cases hc : FinitaryTM.haltsInStepsNat n₁ c t = true
  · have h1 := (FinitaryTM.haltsInStepsNat_eq_true_iff n₁ c t).mp hc
    simp only [hc, ↓reduceIte]
    rw [FinitaryTM.scoreAtStepNat_eq_score h1, ← FinitaryTM.score_castLE hle]
    exact score_le_finitaryBusyBeaverApprox_of_haltsInStepsOnBlank
      ((FinitaryTM.haltsInStepsOnBlank_castLE_iff hle _ t).mpr h1)
  · simp [Bool.eq_false_iff.mpr hc]

/-- Every approximation `finitaryBusyBeaverApprox n t` is bounded by `finitaryBusyBeaverSigma n`. -/
theorem finitaryBusyBeaverApprox_le_sigma (n t : ℕ) :
    finitaryBusyBeaverApprox n t ≤ finitaryBusyBeaverSigma n := by
  rw [finitaryBusyBeaverApprox_eq_sup]
  refine Finset.sup_le fun c _ ↦ ?_
  split_ifs with hc
  · rw [FinitaryTM.scoreAtStepNat_eq_score ((FinitaryTM.haltsInStepsNat_eq_true_iff n c t).mp hc)]
    exact score_le_finitaryBusyBeaverSigma (decodeFinitaryTM n c)
  · exact Nat.zero_le _

/-- Once `t ≥ finitaryBusyBeaverShift n`, `finitaryBusyBeaverApprox n t` equals `Σ(n)`. -/
theorem finitaryBusyBeaverApprox_eq_sigma_of_shift_le {n t : ℕ}
    (ht : finitaryBusyBeaverShift n ≤ t) :
    finitaryBusyBeaverApprox n t = finitaryBusyBeaverSigma n := by
  refine le_antisymm (finitaryBusyBeaverApprox_le_sigma n t) ?_
  obtain ⟨M, hM⟩ := exists_score_eq_finitaryBusyBeaverSigma n
  rw [← hM]
  by_cases hhalt : M.HaltsOnBlank
  · exact score_le_finitaryBusyBeaverApprox_of_haltsInStepsOnBlank
      ((M.haltsInStepsOnBlank_time hhalt).mono ((time_le_finitaryBusyBeaverShift M).trans ht))
  · rw [M.score_of_not_haltsOnBlank hhalt]; exact Nat.zero_le _

/-- `finitaryBusyBeaverApprox n t` eventually stabilizes at `finitaryBusyBeaverSigma n`. -/
theorem exists_t_finitaryBusyBeaverApprox_eq_sigma (n : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, finitaryBusyBeaverApprox n t = finitaryBusyBeaverSigma n :=
  ⟨finitaryBusyBeaverShift n, fun _ ht ↦ finitaryBusyBeaverApprox_eq_sigma_of_shift_le ht⟩

/-- `finitaryBusyBeaverApprox` is primitive recursive in `(n, t)`. -/
theorem primrec_finitaryBusyBeaverApprox : Primrec₂ finitaryBusyBeaverApprox :=
  (FinitaryTM.primrec_maxHaltingScoreBelow.comp
    (Primrec.fst.pair (Primrec.snd.pair (primrec_numEncodedFinitaryTM.comp Primrec.fst)))).to₂

/-- Cantor-unpaired unary version of `primrec_finitaryBusyBeaverApprox`. -/
theorem primrec_finitaryBusyBeaverApprox_unpaired :
    Primrec fun p : ℕ ↦ finitaryBusyBeaverApprox p.unpair.1 p.unpair.2 :=
  Primrec₂.unpaired.mpr primrec_finitaryBusyBeaverApprox

/-- `Nat.Primrec` version of the Cantor-unpaired Busy Beaver approximation. -/
theorem nat_primrec_finitaryBusyBeaverApprox_unpaired :
    Nat.Primrec fun p : ℕ ↦ finitaryBusyBeaverApprox p.unpair.1 p.unpair.2 :=
  Primrec.nat_iff.mp primrec_finitaryBusyBeaverApprox_unpaired

/-- `finitaryBusyBeaverApprox` is computable in `(n, t)`. -/
theorem computable_finitaryBusyBeaverApprox :
    Computable₂ finitaryBusyBeaverApprox := primrec_finitaryBusyBeaverApprox.to_comp

/-- Cantor-unpaired unary version of `computable_finitaryBusyBeaverApprox`. -/
theorem computable_finitaryBusyBeaverApprox_unpaired :
    Computable fun p : ℕ ↦ finitaryBusyBeaverApprox p.unpair.1 p.unpair.2 :=
  primrec_finitaryBusyBeaverApprox_unpaired.to_comp

end BusyBeaverApprox
