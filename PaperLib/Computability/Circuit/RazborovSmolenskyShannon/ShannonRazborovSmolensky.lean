module

public import PaperLib.Computability.Circuit.ShannonCount
public import PaperLib.Computability.Circuit.UnboundedFanIn
public import PaperLib.Computability.ProbabilisticPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Computability.Circuit.ParityLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Shannon Counting, $\mathsf{AC}^0[p]$ Circuits, and Razborov--Smolensky Lower Bounds

This module formalizes Shannon's circuit-size counting lower bound and the
Razborov (1987)--Smolensky (1987) polynomial-method lower bound for $\mathsf{AC}^0[p]$ circuits
over any odd prime field $\mathbb{F}_p$.

## Main declarations

- `shannon_fraction_hard_booleanCircuit`, `shannon_booleanCircuit_sizeLowerBound`: Shannon's
  $(1 - 1/k)$ fraction bound and $\Omega(2^n / n)$ circuit-size lower bound.
- `ModPGate`, `ModPCircuit`, `InAC0ModP`, `toModPCircuit`, `parityMod2Circuit`: unbounded-fan-in
  $\mathsf{AC}^0[p]$ circuits, embedding of `UnboundedCircuit`, and size-$1$ parity witness.
- `fermatOrPoly`, `fermatAndPoly`, `fermatOrProbPoly_lowDegreeApprox_overFp`: Razborov's Fermat
  filter probabilistic polynomial approximation over $\mathbb{F}_p$.
- `boolSignModP`, `card_agree_parity_le_binom`, `smolensky_parity_lowDegreeInapprox_oddPrime`:
  Smolensky's $\{-1, +1\}$ substitution and odd-prime low-degree inapproximability of parity.
- `two_pow_lt_four_mul_size_of_computes_parity`, `razborovSmolensky_ac0ModP_expSizeLowerBound`,
  `parity_not_in_ac0ModP`: exponential $\exp(c \cdot n^{1/(2d)})$ size lower bound and
  $\mathrm{PARITY} \notin \mathsf{AC}^0[p]$.
-/

public section

namespace Computability.RazborovYaoKleene

open BooleanCircuit

private lemma fin_strong_rec {n : ℕ} (P : Fin n → Prop)
    (h : ∀ k : Fin n, (∀ j : Fin k.val, P ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → P k) :
    ∀ k : Fin n, P k := fun k ↦
  (Nat.strongRecOn (motive := fun m ↦ ∀ hm : m < n, P ⟨m, hm⟩) k.val fun m ih hm ↦
    h ⟨m, hm⟩ fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hm)) k.isLt

/-! ### 1. Shannon Counting Lower Bound -/

/-- **Parametric Shannon Fraction Lower Bound**: if the size-`s` circuit count upper bound is at
most `1 / k` of all `2 ^ (2 ^ Fintype.card α)` Boolean functions on `α`, then at least a
`(k - 1) / k` fraction satisfy `s < BooleanCircuit.minCircuitSize f`. -/
theorem shannon_fraction_hard_booleanCircuit {α : Type*} [Fintype α] {s k : ℕ}
    (hk : k * (3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1)) ≤ 2 ^ (2 ^ Fintype.card α)) :
    (k - 1) * 2 ^ (2 ^ Fintype.card α) ≤
      k * Nat.card {f : (α → Bool) → Bool // s < BooleanCircuit.minCircuitSize f} := by
  have hmul : k * 2 ^ (2 ^ Fintype.card α) ≤
      k * Nat.card {f : (α → Bool) → Bool // s < BooleanCircuit.minCircuitSize f} +
        k * (3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1)) := by
    rw [← BooleanCircuit.card_lt_minCircuitSize_add_card_hasCircuitSize (α := α) s, mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left k (BooleanCircuit.card_hasCircuitSize_le s)) _
  rcases k with _ | m
  · simp
  · have : (m + 1) * 2 ^ (2 ^ Fintype.card α) =
        m * 2 ^ (2 ^ Fintype.card α) + 2 ^ (2 ^ Fintype.card α) := by ring
    simp only [Nat.add_sub_cancel]; omega

/-- **Shannon's Circuit-Size Counting Lower Bound**: for every `n ≥ 2`, at least half of all
`2 ^ (2 ^ n)` Boolean functions on `Fin n` satisfy `2 ^ n / (4 * n) < minCircuitSize f`, and there
exists `f` with `2 ^ n / (4 * n) < minCircuitSize f` and `2 ^ n < 4 * n * minCircuitSize f`. -/
theorem shannon_booleanCircuit_sizeLowerBound {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ n) ≤ 2 * Nat.card {f : (Fin n → Bool) → Bool //
        2 ^ n / (4 * n) < BooleanCircuit.minCircuitSize f} ∧
      ∃ f : (Fin n → Bool) → Bool,
        2 ^ n / (4 * n) < BooleanCircuit.minCircuitSize f ∧
        2 ^ n < 4 * n * BooleanCircuit.minCircuitSize f := by
  refine ⟨?_, BooleanCircuit.exists_hard_bool_function hn⟩
  simpa [Fintype.card_fin] using shannon_fraction_hard_booleanCircuit (α := Fin n)
    (s := 2 ^ n / (4 * n)) (k := 2)
    (by simpa [Fintype.card_fin] using BooleanCircuit.shannon_count_bound_quarter_div hn)

/-! ### 2. Bounded-Depth Unbounded-Fan-In $\mathsf{AC}^0[p]$ Circuits -/

/-- Unbounded-fan-in gate with negation, conjunction, disjunction, and `MOD_p` counting at stage
`k` over input index type `α`. -/
inductive ModPGate (p : ℕ) (α : Type*) (k : ℕ) : Type _ where
  /-- Boolean negation. -/ | compl (w : BooleanCircuit.Wire α k)
  /-- Unbounded conjunction. -/ | inf (s : Finset (BooleanCircuit.Wire α k))
  /-- Unbounded disjunction. -/ | sup (s : Finset (BooleanCircuit.Wire α k))
  /-- `MOD_p` gate (`true` iff `true` count is not divisible by `p`). -/
  | modP (s : Finset (BooleanCircuit.Wire α k))

namespace ModPGate
variable {p : ℕ} {α : Type*} {k : ℕ}

/-- `ModPGate p α k` is nontrivial (`compl (.const false) ≠ compl (.const true)`). -/
instance instNontrivial : Nontrivial (ModPGate p α k) :=
  ⟨⟨.compl (.const false), .compl (.const true), fun h ↦ by cases h⟩⟩

/-- Boolean evaluation of a `ModPGate` given inputs `v` and prior gate values `prev`. -/
noncomputable def evalBool (v : α → Bool) (prev : Fin k → Bool) : ModPGate p α k → Bool
  | .compl w => !(w.evalVal v prev) | .inf s => s.inf (·.evalVal v prev)
  | .sup s => s.sup (·.evalVal v prev)
  | .modP s => decide ((s.filter (fun w ↦ w.evalVal v prev = true)).card % p ≠ 0)

@[simp, grind =] lemma evalBool_compl (v : α → Bool) (prev : Fin k → Bool) (w : Wire α k) :
    (compl (p := p) w).evalBool v prev = !(w.evalVal v prev) := by unfold evalBool; rfl

@[simp, grind =] lemma evalBool_inf (v : α → Bool) (prev : Fin k → Bool) (s : Finset (Wire α k)) :
    (inf (p := p) s).evalBool v prev = s.inf (·.evalVal v prev) := by unfold evalBool; rfl

@[simp, grind =] lemma evalBool_sup (v : α → Bool) (prev : Fin k → Bool) (s : Finset (Wire α k)) :
    (sup (p := p) s).evalBool v prev = s.sup (·.evalVal v prev) := by unfold evalBool; rfl

@[simp, grind =] lemma evalBool_modP (v : α → Bool) (prev : Fin k → Bool) (s : Finset (Wire α k)) :
    (modP (p := p) s).evalBool v prev =
      decide ((s.filter (fun w ↦ w.evalVal v prev = true)).card % p ≠ 0) := by
  unfold evalBool; rfl

/-- Combinational depth contribution of a `ModPGate` (every gate adds `1`). -/
def depthVal (prev : Fin k → ℕ) : ModPGate p α k → ℕ
  | .compl w => w.depthVal prev + 1
  | .inf s | .sup s | .modP s => (s.sup fun w ↦ w.depthVal prev) + 1

@[simp, grind =] lemma depthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (compl (p := p) w).depthVal prev = w.depthVal prev + 1 := by unfold depthVal; rfl

@[simp, grind =] lemma depthVal_inf (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (inf (p := p) s).depthVal prev = s.sup (·.depthVal prev) + 1 := by unfold depthVal; rfl

@[simp, grind =] lemma depthVal_sup (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (sup (p := p) s).depthVal prev = s.sup (·.depthVal prev) + 1 := by unfold depthVal; rfl

@[simp, grind =] lemma depthVal_modP (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (modP (p := p) s).depthVal prev = s.sup (·.depthVal prev) + 1 := by unfold depthVal; rfl

/-- Alternating depth contribution of a `ModPGate` (`compl` adds `0`; others add `1`). -/
def altDepthVal (prev : Fin k → ℕ) : ModPGate p α k → ℕ
  | .compl w => w.depthVal prev
  | .inf s | .sup s | .modP s => (s.sup fun w ↦ w.depthVal prev) + 1

@[simp, grind =] lemma altDepthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (compl (p := p) w).altDepthVal prev = w.depthVal prev := by unfold altDepthVal; rfl

@[simp, grind =] lemma altDepthVal_inf (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (inf (p := p) s).altDepthVal prev = s.sup (·.depthVal prev) + 1 := by unfold altDepthVal; rfl

@[simp, grind =] lemma altDepthVal_sup (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (sup (p := p) s).altDepthVal prev = s.sup (·.depthVal prev) + 1 := by unfold altDepthVal; rfl

@[simp, grind =] lemma altDepthVal_modP (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (modP (p := p) s).altDepthVal prev = s.sup (·.depthVal prev) + 1 := by unfold altDepthVal; rfl

private lemma wire_depthVal_mono {prev₁ prev₂ : Fin k → ℕ} (h : ∀ j, prev₁ j ≤ prev₂ j)
    (w : Wire α k) : w.depthVal prev₁ ≤ w.depthVal prev₂ := by
  cases w with | const _ | input _ => simp | gate j => simpa using h j

/-- Alternating depth is monotonically bounded above by combinational depth. -/
lemma altDepthVal_le_depthVal {prev₁ prev₂ : Fin k → ℕ} (h : ∀ j, prev₁ j ≤ prev₂ j)
    (g : ModPGate p α k) : g.altDepthVal prev₁ ≤ g.depthVal prev₂ := by
  cases g with
  | compl w => exact le_trans (wire_depthVal_mono h w) (Nat.le_succ _)
  | inf s | sup s | modP s =>
    exact Nat.add_le_add_right
      (Finset.sup_le fun w hw ↦ le_trans (wire_depthVal_mono h w) (Finset.le_sup hw)) 1
end ModPGate

/-- Straight-line unbounded-fan-in circuit with `NOT`, `AND`, `OR`, and `MOD_p` gates. -/
@[ext]
structure ModPCircuit (p : ℕ) (α : Type*) where
  /-- Number of internal gates. -/
  size : ℕ
  /-- Topologically ordered gate sequence. -/
  gates : (k : Fin size) → ModPGate p α k.val
  /-- Output wire drawn from constants, inputs, or internal gates. -/
  output : BooleanCircuit.Wire α size

namespace ModPCircuit
variable {p : ℕ} {α : Type*}

/-- `ModPCircuit p α` is nontrivial (distinct constant `false` and `true` circuits). -/
instance instNontrivial : Nontrivial (ModPCircuit p α) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, ⟨0, fun k ↦ Fin.elim0 k, .const true⟩,
    fun h ↦ by injection h with _ _ hout; cases hout⟩⟩

/-- Boolean value computed at internal gate `k`. -/
noncomputable def gateVal (C : ModPCircuit p α) (v : α → Bool) (k : Fin C.size) : Bool :=
  (C.gates k).evalBool v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

lemma gateVal_eq (C : ModPCircuit p α) (v : α → Bool) (k : Fin C.size) :
    C.gateVal v k = (C.gates k).evalBool v
      (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateVal]

/-- Boolean function evaluated by `C`. -/
noncomputable def eval (C : ModPCircuit p α) (v : α → Bool) : Bool :=
  C.output.evalVal v (fun j : Fin C.size ↦ C.gateVal v j)

lemma eval_def (C : ModPCircuit p α) (v : α → Bool) :
    C.eval v = C.output.evalVal v (fun j : Fin C.size ↦ C.gateVal v j) := by unfold eval; rfl

/-- `C` computes the Boolean function `f`. -/
def Computes (C : ModPCircuit p α) (f : (α → Bool) → Bool) : Prop := ∀ v, C.eval v = f v

lemma computes_iff {C : ModPCircuit p α} {f : (α → Bool) → Bool} :
    C.Computes f ↔ ∀ v, C.eval v = f v := by unfold Computes; rfl

/-- Combinational depth of internal gate `k`. -/
def gateDepth (C : ModPCircuit p α) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

lemma gateDepth_eq (C : ModPCircuit p α) (k : Fin C.size) : C.gateDepth k = (C.gates k).depthVal
    (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [gateDepth]

/-- Combinational depth of `C`. -/
def depth (C : ModPCircuit p α) : ℕ := C.output.depthVal (fun j : Fin C.size ↦ C.gateDepth j)

lemma depth_def (C : ModPCircuit p α) :
    C.depth = C.output.depthVal (fun j : Fin C.size ↦ C.gateDepth j) := by unfold depth; rfl

/-- Alternating depth of internal gate `k` (`compl` free; `inf`/`sup`/`modP` add `1`). -/
def gateAltDepth (C : ModPCircuit p α) (k : Fin C.size) : ℕ :=
  (C.gates k).altDepthVal (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

lemma gateAltDepth_eq (C : ModPCircuit p α) (k : Fin C.size) : C.gateAltDepth k =
    (C.gates k).altDepthVal (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val,
      Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateAltDepth]

/-- Alternating depth of `C`. -/
def altDepth (C : ModPCircuit p α) : ℕ := C.output.depthVal (fun j : Fin C.size ↦ C.gateAltDepth j)

lemma altDepth_def (C : ModPCircuit p α) : C.altDepth =
    C.output.depthVal (fun j : Fin C.size ↦ C.gateAltDepth j) := by unfold altDepth; rfl

/-- Alternating depth at gate `k` never exceeds combinational depth at gate `k`. -/
theorem gateAltDepth_le_gateDepth (C : ModPCircuit p α) (k : Fin C.size) :
    C.gateAltDepth k ≤ C.gateDepth k :=
  fin_strong_rec (fun k ↦ C.gateAltDepth k ≤ C.gateDepth k) (fun k ih ↦ by
    rw [gateAltDepth_eq, gateDepth_eq]; exact ModPGate.altDepthVal_le_depthVal ih (C.gates k)) k

/-- Alternating depth of `C` never exceeds combinational depth of `C`. -/
theorem altDepth_le_depth (C : ModPCircuit p α) : C.altDepth ≤ C.depth := by
  rw [altDepth_def, depth_def]
  cases C.output with
  | const _ | input _ => simp
  | gate j => simpa using C.gateAltDepth_le_gateDepth j
end ModPCircuit

/-- Non-uniform complexity class $\mathsf{AC}^0[p]$: Boolean function families computable by
constant-depth, polynomial-size `ModPCircuit p` families. -/
def InAC0ModP (p : ℕ) (F : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d C k : ℕ, ∀ n : ℕ, ∃ c : ModPCircuit p (Fin n),
    c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n)

lemma inAC0ModP_iff {p : ℕ} {F : (n : ℕ) → (Fin n → Bool) → Bool} :
    InAC0ModP p F ↔ ∃ d C k : ℕ, ∀ n : ℕ, ∃ c : ModPCircuit p (Fin n),
      c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by unfold InAC0ModP; rfl

/-- Canonical embedding of an `UnboundedGate` into `ModPGate p`. -/
def toModPGate (p : ℕ) {α : Type*} {k : ℕ} :
    BooleanCircuit.UnboundedGate α k → ModPGate p α k
  | .compl w => .compl w | .inf s => .inf s | .sup s => .sup s

@[simp] lemma evalBool_toModPGate (p : ℕ) {α : Type*} {k : ℕ} (v : α → Bool) (prev : Fin k → Bool)
    (g : BooleanCircuit.UnboundedGate α k) :
    (toModPGate p g).evalBool v prev = g.evalVal v prev := by cases g <;> simp [toModPGate]

@[simp] lemma depthVal_toModPGate (p : ℕ) {α : Type*} {k : ℕ} (prev : Fin k → ℕ)
    (g : BooleanCircuit.UnboundedGate α k) :
    (toModPGate p g).depthVal prev = g.depthVal prev := by cases g <;> simp [toModPGate]

@[simp] lemma altDepthVal_toModPGate (p : ℕ) {α : Type*} {k : ℕ} (prev : Fin k → ℕ)
    (g : BooleanCircuit.UnboundedGate α k) :
    (toModPGate p g).altDepthVal prev = g.altDepthVal prev := by cases g <;> simp [toModPGate]

/-- Canonical embedding of an `UnboundedCircuit` into `ModPCircuit p`. -/
def toModPCircuit (p : ℕ) {α : Type*} (C : BooleanCircuit.UnboundedCircuit α) : ModPCircuit p α :=
  ⟨C.size, fun k ↦ toModPGate p (C.gates k), C.output⟩

@[simp] lemma size_toModPCircuit (p : ℕ) {α : Type*} (C : BooleanCircuit.UnboundedCircuit α) :
    (toModPCircuit p C).size = C.size := by unfold toModPCircuit; rfl

/-- `toModPCircuit` preserves Boolean evaluation. -/
@[simp] theorem eval_toModPCircuit (p : ℕ) {α : Type*} (C : BooleanCircuit.UnboundedCircuit α)
    (v : α → Bool) : (toModPCircuit p C).eval v = C.eval v := by
  let M : ModPCircuit p α := ⟨C.size, fun k ↦ toModPGate p (C.gates k), C.output⟩
  have hg : ∀ k : Fin C.size, M.gateVal v k = C.gateVal v k := fin_strong_rec _ fun k ih ↦ by
    rw [ModPCircuit.gateVal_eq M v k, UnboundedCircuit.gateVal_eq]
    dsimp only [M]; rw [evalBool_toModPGate]; congr 1; exact funext ih
  change M.eval v = C.eval v
  rw [ModPCircuit.eval_def, UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def]
  change C.output.evalVal v (fun j : Fin C.size ↦ M.gateVal v j) = _; simp_rw [hg]

/-- `toModPCircuit` preserves combinational depth. -/
@[simp] theorem depth_toModPCircuit (p : ℕ) {α : Type*} (C : BooleanCircuit.UnboundedCircuit α) :
    (toModPCircuit p C).depth = C.depth := by
  let M : ModPCircuit p α := ⟨C.size, fun k ↦ toModPGate p (C.gates k), C.output⟩
  have hg : ∀ k : Fin C.size, M.gateDepth k = C.gateDepth k := fin_strong_rec _ fun k ih ↦ by
    rw [ModPCircuit.gateDepth_eq M k, UnboundedCircuit.gateDepth_eq]
    dsimp only [M]; rw [depthVal_toModPGate]; congr 1; exact funext ih
  change M.depth = C.depth
  rw [ModPCircuit.depth_def, UnboundedCircuit.depth_def, UnboundedCircuit.wireDepth_def]
  change C.output.depthVal (fun j : Fin C.size ↦ M.gateDepth j) = _; simp_rw [hg]

/-- `toModPCircuit` preserves alternating depth. -/
@[simp] theorem altDepth_toModPCircuit (p : ℕ) {α : Type*} (C : BooleanCircuit.UnboundedCircuit α) :
    (toModPCircuit p C).altDepth = C.altDepth := by
  let M : ModPCircuit p α := ⟨C.size, fun k ↦ toModPGate p (C.gates k), C.output⟩
  have hg : ∀ k : Fin C.size, M.gateAltDepth k = C.gateAltDepth k := fin_strong_rec _ fun k ih ↦ by
    rw [ModPCircuit.gateAltDepth_eq M k, UnboundedCircuit.gateAltDepth_eq]
    dsimp only [M]; rw [altDepthVal_toModPGate]; congr 1; exact funext ih
  change M.altDepth = C.altDepth
  rw [ModPCircuit.altDepth_def, UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def]
  change C.output.depthVal (fun j : Fin C.size ↦ M.gateAltDepth j) = _; simp_rw [hg]

/-- Every function family in $\mathsf{AC}^0$ belongs to $\mathsf{AC}^0[p]$ for every `p`. -/
theorem inAC0ModP_of_inAC0 (p : ℕ) {F : (n : ℕ) → (Fin n → Bool) → Bool}
    (hF : BooleanCircuit.InAC0 F) : InAC0ModP p F := by
  rw [BooleanCircuit.inAC0_iff] at hF; rcases hF with ⟨d, C, k, h⟩; refine ⟨d, C, k, fun n ↦ ?_⟩
  rcases h n with ⟨c, hdepth, hsize, hcomp⟩
  refine ⟨toModPCircuit p c, by simpa using hdepth, by simpa using hsize, fun v ↦ ?_⟩
  rw [UnboundedCircuit.computes_iff] at hcomp; rw [eval_toModPCircuit, hcomp v]

/-- Explicit size-$1$, depth-$1$ `ModPCircuit 2` computing `BooleanFunction.parity`. -/
def parityMod2Circuit (n : ℕ) : ModPCircuit 2 (Fin n) :=
  ⟨1, fun k ↦ .modP (Finset.univ.image (fun i : Fin n ↦ Wire.input (k := k.val) i)),
    .gate ⟨0, Nat.zero_lt_one⟩⟩

/-- `parityMod2Circuit n` computes `BooleanFunction.parity` on `Fin n → Bool`. -/
theorem computes_parityMod2Circuit (n : ℕ) :
    (parityMod2Circuit n).Computes (BooleanFunction.parity (ι := Fin n)) := by
  rw [ModPCircuit.computes_iff]; intro v; rw [ModPCircuit.eval_def]; unfold parityMod2Circuit
  simp only [Wire.evalVal_gate]; rw [ModPCircuit.gateVal_eq]
  simp only [ModPGate.evalBool_modP, BooleanFunction.parity_def]
  rw [show (fun j : Fin 0 ↦ ModPCircuit.gateVal _ v ⟨j.val, _⟩) = Fin.elim0 from
      funext fun j ↦ j.elim0,
    show (Finset.univ.image (fun i : Fin n ↦ Wire.input (k := 0) i)).filter
      (fun w ↦ w.evalVal v Fin.elim0 = true) =
      (BooleanFunction.boolSupport v).image (fun i : Fin n ↦ Wire.input (k := 0) i) from by
    ext w; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      BooleanFunction.mem_boolSupport_iff]
    exact ⟨fun ⟨⟨i, hi⟩, hv⟩ ↦ ⟨i, by cases hi; exact hv, hi⟩,
      fun ⟨i, hv, hi⟩ ↦ ⟨⟨i, hi⟩, by cases hi; exact hv⟩⟩,
    Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
  rcases Nat.mod_two_eq_zero_or_one (BooleanFunction.boolSupport v).card with h | h <;> simp [h]

/-- Global Boolean parity lies in $\mathsf{AC}^0[2]$ (depth $1$, size $1$). -/
theorem parity_in_ac0Mod2 : InAC0ModP 2 (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
  refine ⟨1, 1, 0, fun n ↦ ⟨parityMod2Circuit n, ?_, by simp [parityMod2Circuit],
    computes_parityMod2Circuit n⟩⟩
  rw [ModPCircuit.depth_def]; unfold parityMod2Circuit
  simp only [Wire.depthVal_gate]; rw [ModPCircuit.gateDepth_eq]; simp

/-- For every `p` and `α`, there exist `ModPCircuit p α` circuits computing and failing to
compute the constant-`true` function. -/
theorem exists_modPCircuit_computes_and_not_computes (p : ℕ) (α : Type*) :
    ∃ C₁ C₂ : ModPCircuit p α,
      C₁.Computes (fun _ : α → Bool ↦ true) ∧ ¬ C₂.Computes (fun _ : α → Bool ↦ true) :=
  ⟨⟨0, fun k ↦ Fin.elim0 k, .const true⟩, ⟨0, fun k ↦ Fin.elim0 k, .const false⟩,
    fun _ ↦ by rw [ModPCircuit.eval_def]; simp,
    fun h ↦ by have h0 := h (fun _ ↦ false); simp [ModPCircuit.eval_def] at h0⟩

/-! ### 3. Razborov's Fermat Filter Probabilistic Polynomial Approximation over $\mathbb{F}_p$ -/

/-- Razborov's Fermat-filter random polynomial for an unbounded-fan-in disjunction over `s`. -/
noncomputable def fermatOrPoly {ι α : Type*} (p ℓ : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (R : Fin ℓ → α → Bool) : MvPolynomial ι (ZMod p) :=
  1 - ∏ t : Fin ℓ, (1 - (∑ a ∈ s, if R t a then P a else 0) ^ (p - 1))

/-- Definitional unfolding of `fermatOrPoly`. -/
lemma fermatOrPoly_def {ι α : Type*} (p ℓ : ℕ) (s : Finset α) (P : α → MvPolynomial ι (ZMod p))
    (R : Fin ℓ → α → Bool) : fermatOrPoly p ℓ s P R =
      1 - ∏ t : Fin ℓ, (1 - (∑ a ∈ s, if R t a then P a else 0) ^ (p - 1)) := by
  unfold fermatOrPoly; rfl

/-- Razborov's Fermat-filter random polynomial for an unbounded-fan-in conjunction over `s`. -/
noncomputable def fermatAndPoly {ι α : Type*} (p ℓ : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (R : Fin ℓ → α → Bool) : MvPolynomial ι (ZMod p) :=
  1 - fermatOrPoly p ℓ s (fun a ↦ 1 - P a) R

/-- Definitional unfolding of `fermatAndPoly`. -/
lemma fermatAndPoly_def {ι α : Type*} (p ℓ : ℕ) (s : Finset α) (P : α → MvPolynomial ι (ZMod p))
    (R : Fin ℓ → α → Bool) : fermatAndPoly p ℓ s P R =
      1 - fermatOrPoly p ℓ s (fun a ↦ 1 - P a) R := by unfold fermatAndPoly; rfl

private lemma totalDegree_one_sub_le {ι R : Type*} [CommRing R] (q : MvPolynomial ι R) :
    (1 - q).totalDegree ≤ q.totalDegree := by
  rw [sub_eq_add_neg]; exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) (by rw [MvPolynomial.totalDegree_neg]))

private lemma totalDegree_finset_sum_le {ι α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → MvPolynomial ι R) (d : ℕ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- Degree bound for `fermatOrPoly`: total degree is at most `ℓ * (p - 1) * d`. -/
theorem totalDegree_fermatOrPoly_le {ι α : Type*} (p ℓ d : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (R : Fin ℓ → α → Bool)
    (hP : ∀ a ∈ s, (P a).totalDegree ≤ d) :
    (fermatOrPoly p ℓ s P R).totalDegree ≤ ℓ * (p - 1) * d := by
  rw [fermatOrPoly_def]
  refine (totalDegree_one_sub_le _).trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ t : Fin ℓ, (1 - (∑ a ∈ s, if R t a then P a else 0) ^ (p - 1)).totalDegree
        ≤ ∑ _t : Fin ℓ, (p - 1) * d := Finset.sum_le_sum fun t _ ↦
          (totalDegree_one_sub_le _).trans ((MvPolynomial.totalDegree_pow _ _).trans
            (Nat.mul_le_mul_left (p - 1) (totalDegree_finset_sum_le s _ d fun a ha ↦ by
              split_ifs <;> [exact hP a ha; simp])))
    _ = ℓ * (p - 1) * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Degree bound for `fermatAndPoly`: total degree is at most `ℓ * (p - 1) * d`. -/
theorem totalDegree_fermatAndPoly_le {ι α : Type*} (p ℓ d : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (R : Fin ℓ → α → Bool)
    (hP : ∀ a ∈ s, (P a).totalDegree ≤ d) :
    (fermatAndPoly p ℓ s P R).totalDegree ≤ ℓ * (p - 1) * d :=
  (totalDegree_one_sub_le _).trans (totalDegree_fermatOrPoly_le p ℓ d s _ R fun a ha ↦
    (totalDegree_one_sub_le (P a)).trans (hP a ha))

private lemma finset_inf_eq_not_sup_not {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = !(s.sup fun a ↦ !(f a)) := by
  by_cases hall : ∀ a ∈ s, f a = true
  · rw [le_antisymm (Bool.le_true _) (Finset.le_inf fun a ha ↦ by simp [hall a ha]),
      le_antisymm (Finset.sup_le fun a ha ↦ by simp [hall a ha]) (Bool.false_le _)]; rfl
  · push Not at hall; rcases hall with ⟨a₀, ha₀, hne⟩
    have hv : f a₀ = false := Bool.eq_false_iff.mpr hne
    rw [le_antisymm (le_trans (Finset.inf_le (f := f) ha₀) (by simp [hv])) (Bool.false_le _),
      le_antisymm (Bool.le_true _)
        (le_trans (by simp [hv]) (Finset.le_sup (f := fun a ↦ !(f a)) ha₀))]; rfl

private lemma card_subset_sum_zero_le_half {p : ℕ} [Fact p.Prime] {β : Type*} [Fintype β]
    [DecidableEq β] (val : β → Bool) {a₀ : β} (ha₀ : val a₀ = true) :
    (Finset.univ.filter (fun r : β → Bool ↦
      ∑ a : β, (if r a then Computability.boolBit (ZMod p) (val a) else 0) = 0)).card * 2 ≤
      Fintype.card (β → Bool) := by
  let bad := Finset.univ.filter (fun r : β → Bool ↦
    ∑ a : β, (if r a then Computability.boolBit (ZMod p) (val a) else 0) = 0)
  let flip : (β → Bool) → (β → Bool) := fun r ↦ Function.update r a₀ (!r a₀)
  have hinv : Function.Involutive flip :=
    fun r ↦ funext fun a ↦ by by_cases ha : a = a₀ <;> simp [flip, ha]
  have hdisj : Disjoint bad (bad.image flip) := Finset.disjoint_left.mpr fun r hr hrf ↦ by
    rcases Finset.mem_image.mp hrf with ⟨r', hr', rfl⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
    have hs (f : β → Bool) : (∑ a : β, if f a then Computability.boolBit (ZMod p) (val a) else 0) =
        (if f a₀ then (1 : ZMod p) else 0) + ∑ a ∈ Finset.univ.erase a₀,
          if f a then Computability.boolBit (ZMod p) (val a) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]; simp [ha₀]
    have hrest : (∑ a ∈ Finset.univ.erase a₀,
        if flip r' a then Computability.boolBit (ZMod p) (val a) else 0) =
        ∑ a ∈ Finset.univ.erase a₀, if r' a then Computability.boolBit (ZMod p) (val a) else 0 :=
      Finset.sum_congr rfl fun a ha ↦ by simp [flip, (Finset.mem_erase.mp ha).1]
    rw [hs (flip r'), hrest] at hr; rw [hs r'] at hr'
    have hdiff := congrArg (fun z ↦ z - ∑ a ∈ Finset.univ.erase a₀,
      if r' a then Computability.boolBit (ZMod p) (val a) else 0) (hr.trans hr'.symm)
    cases hval : r' a₀ <;> simp [flip, hval] at hdiff
  have hu := (Finset.card_le_univ (bad ∪ bad.image flip)).trans_eq Finset.card_univ
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective bad hinv.injective] at hu
  change bad.card * 2 ≤ _; omega

private noncomputable def fermatOrSub {ι α : Type*} (p ℓ : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (r : Fin ℓ → s → Bool) : MvPolynomial ι (ZMod p) :=
  1 - ∏ t : Fin ℓ, (1 - (∑ a : s, if r t a then P a.val else 0) ^ (p - 1))

private lemma fermatOrPoly_eq_fermatOrSub {ι α : Type*} [DecidableEq α] (p ℓ : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (r : Fin ℓ → s → Bool) :
    fermatOrPoly p ℓ s P (fun t a ↦ if ha : a ∈ s then r t ⟨a, ha⟩ else false) =
      fermatOrSub p ℓ s P r := by
  rw [fermatOrPoly_def, fermatOrSub]; congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
  congr 2; rw [← Finset.sum_attach s]; exact Finset.sum_congr rfl fun a _ ↦ by simp [a.property]

private lemma totalDegree_fermatOrSub_le {ι α : Type*} (p ℓ d : ℕ) (s : Finset α)
    (P : α → MvPolynomial ι (ZMod p)) (r : Fin ℓ → s → Bool)
    (hP : ∀ a ∈ s, (P a).totalDegree ≤ d) :
    (fermatOrSub p ℓ s P r).totalDegree ≤ ℓ * (p - 1) * d := by
  classical
  rw [← fermatOrPoly_eq_fermatOrSub]
  exact totalDegree_fermatOrPoly_le p ℓ d s P _ hP

private lemma card_fermatOrSub_bad_le {p ℓ : ℕ} [Fact p.Prime] {ι α : Type*} [DecidableEq α]
    (s : Finset α) (val : α → Bool) (P : α → MvPolynomial ι (ZMod p)) (v : ι → Bool)
    (hP : ∀ a ∈ s, Computability.evalCube (P a) v = Computability.boolBit (ZMod p) (val a)) :
    (Finset.univ.filter (fun r : Fin ℓ → s → Bool ↦
      Computability.evalCube (fermatOrSub p ℓ s P r) v ≠
        Computability.boolBit (ZMod p) (s.sup val))).card * 2 ^ ℓ ≤
      Fintype.card (Fin ℓ → s → Bool) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsum (r : Fin ℓ → s → Bool) (t : Fin ℓ) :
      Computability.evalCube (∑ a : s, if r t a then P a.val else 0) v =
        ∑ a : s, if r t a then Computability.boolBit (ZMod p) (val a.val) else 0 := by
    rw [Computability.evalCube_finset_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [hP a.val a.property]
  let badAll := Finset.univ.filter (fun r : Fin ℓ → s → Bool ↦
    Computability.evalCube (fermatOrSub p ℓ s P r) v ≠ Computability.boolBit (ZMod p) (s.sup val))
  by_cases htrue : ∃ a₀ ∈ s, val a₀ = true
  · rcases htrue with ⟨a₀, ha₀, hval₀⟩
    have hsup : s.sup val = true :=
      le_antisymm (Bool.le_true _) (by simpa [hval₀] using Finset.le_sup (f := val) ha₀)
    let badOne : Finset (s → Bool) := Finset.univ.filter (fun r : s → Bool ↦
      ∑ a : s, (if r a then Computability.boolBit (ZMod p) (val a.val) else 0) = 0)
    let badPi := Finset.univ.filter (fun r : Fin ℓ → s → Bool ↦ ∀ t : Fin ℓ, r t ∈ badOne)
    have hsub : badAll ⊆ badPi := fun r hr ↦ by
      simp only [badAll, badPi, Finset.mem_filter, Finset.mem_univ, true_and, hsup,
        Computability.boolBit_true, fermatOrSub, Computability.evalCube_sub,
        Computability.evalCube_one, Computability.evalCube_finset_prod,
        Computability.evalCube_pow] at hr ⊢
      intro t; simp only [badOne, Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hnz
      have hz : 1 - (Computability.evalCube
          (∑ a : s, if r t a then P a.val else 0) v) ^ (p - 1) = 0 := by
        rw [hsum r t, ZMod.pow_card_sub_one_eq_one hnz, sub_self]
      exact hr (by rw [Finset.prod_eq_zero (Finset.mem_univ t) hz, sub_zero])
    have hpi : badPi.card = badOne.card ^ ℓ := by
      have heq : badPi.card = Fintype.card (Fin ℓ → badOne) := Finset.card_bij
        (fun r _ t ↦ ⟨r t, by simp_all [badPi]⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ funext fun t ↦ congrArg Subtype.val (congrFun h t))
        (fun f _ ↦ ⟨fun t ↦ (f t).val, by simp [badPi], rfl⟩)
      rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    calc badAll.card * 2 ^ ℓ ≤ (badOne.card * 2) ^ ℓ := by
          rw [mul_pow, ← hpi]; exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ Fintype.card (Fin ℓ → s → Bool) := by
          rw [@Fintype.card_fun (Fin ℓ), Fintype.card_fin]
          exact Nat.pow_le_pow_left (card_subset_sum_zero_le_half (p := p)
            (fun a : s ↦ val a.val) (a₀ := ⟨a₀, ha₀⟩) hval₀) ℓ
  · push Not at htrue
    have hfalse : ∀ a ∈ s, val a = false := fun a ha ↦ Bool.eq_false_iff.mpr (htrue a ha)
    have hsup : s.sup val = false :=
      le_antisymm (Finset.sup_le fun a ha ↦ by simp [hfalse a ha]) (Bool.false_le _)
    have hempty : badAll = ∅ := Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_not.mpr <| by
      simp only [hsup, Computability.boolBit_false, fermatOrSub, Computability.evalCube_sub,
        Computability.evalCube_one, Computability.evalCube_finset_prod, Computability.evalCube_pow]
      rw [Finset.prod_eq_one fun t _ ↦ by
        rw [hsum r t, Finset.sum_eq_zero fun a _ ↦ by simp [hfalse a.val a.property],
          zero_pow (by omega : p - 1 ≠ 0), sub_zero], sub_self]
    change badAll.card * 2 ^ ℓ ≤ _; rw [hempty, Finset.card_empty, zero_mul]; exact Nat.zero_le _

/-- Single-gate probabilistic polynomial approximation for `OR` over $\mathbb{F}_p$:
degree `≤ ℓ * (p - 1) * d` and pointwise error `≤ (2 : ℝ)⁻¹ ^ ℓ`. -/
theorem isProbabilisticPoly_fermatOrPoly {p ℓ d : ℕ} [Fact p.Prime] {ι α : Type*}
    [DecidableEq α] (s : Finset α) (val : α → (ι → Bool) → Bool)
    (P : α → MvPolynomial ι (ZMod p)) (hdeg : ∀ a ∈ s, (P a).totalDegree ≤ d)
    (hval : ∀ a ∈ s, ∀ v : ι → Bool,
      Computability.evalCube (P a) v = Computability.boolBit (ZMod p) (val a v)) :
    Computability.IsProbabilisticPoly
      (Computability.uniformSamplePMF (fun r : Fin ℓ → s → Bool ↦
        fermatOrPoly p ℓ s P (fun t a ↦ if ha : a ∈ s then r t ⟨a, ha⟩ else false)))
      (fun v ↦ s.sup (fun a ↦ val a v)) (ℓ * (p - 1) * d) ((2 : ℝ)⁻¹ ^ ℓ) := by
  rw [Computability.isProbabilisticPoly_uniformSamplePMF_iff]
  refine ⟨fun r ↦ totalDegree_fermatOrPoly_le p ℓ d s P _ hdeg, fun v ↦ ?_⟩
  simp_rw [fermatOrPoly_eq_fermatOrSub, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)]
  exact_mod_cast card_fermatOrSub_bad_le s (fun a ↦ val a v) P v fun a ha ↦ hval a ha v

/-- Single-gate probabilistic polynomial approximation for `AND` over $\mathbb{F}_p$ via De Morgan
duality: degree `≤ ℓ * (p - 1) * d` and pointwise error `≤ (2 : ℝ)⁻¹ ^ ℓ`. -/
theorem isProbabilisticPoly_fermatAndPoly {p ℓ d : ℕ} [Fact p.Prime] {ι α : Type*}
    [DecidableEq α] (s : Finset α) (val : α → (ι → Bool) → Bool)
    (P : α → MvPolynomial ι (ZMod p)) (hdeg : ∀ a ∈ s, (P a).totalDegree ≤ d)
    (hval : ∀ a ∈ s, ∀ v : ι → Bool,
      Computability.evalCube (P a) v = Computability.boolBit (ZMod p) (val a v)) :
    Computability.IsProbabilisticPoly
      (Computability.uniformSamplePMF (fun r : Fin ℓ → s → Bool ↦
        fermatAndPoly p ℓ s P (fun t a ↦ if ha : a ∈ s then r t ⟨a, ha⟩ else false)))
      (fun v ↦ s.inf (fun a ↦ val a v)) (ℓ * (p - 1) * d) ((2 : ℝ)⁻¹ ^ ℓ) := by
  have hcompl := (isProbabilisticPoly_fermatOrPoly (p := p) (ℓ := ℓ) (d := d) s
    (fun a v ↦ !(val a v)) (fun a ↦ 1 - P a)
    (fun a ha ↦ (totalDegree_one_sub_le (P a)).trans (hdeg a ha)) (fun a ha v ↦ by
      rw [Computability.evalCube_sub, Computability.evalCube_one, hval a ha v,
        Computability.boolBit_not])).compl
  have hmap : (Computability.uniformSamplePMF (fun r : Fin ℓ → s → Bool ↦
      fermatOrPoly p ℓ s (fun a ↦ 1 - P a)
        (fun t a ↦ if ha : a ∈ s then r t ⟨a, ha⟩ else false))).map (fun q ↦ 1 - q) =
      Computability.uniformSamplePMF (fun r : Fin ℓ → s → Bool ↦
        fermatAndPoly p ℓ s P (fun t a ↦ if ha : a ∈ s then r t ⟨a, ha⟩ else false)) := by
    rw [Computability.uniformSamplePMF_def, Computability.uniformSamplePMF_def, PMF.map_comp]
    congr 1
  rwa [hmap, show (fun v : ι → Bool ↦ !(s.sup fun a ↦ !(val a v))) =
    (fun v : ι → Bool ↦ s.inf fun a ↦ val a v) from
    funext fun v ↦ (finset_inf_eq_not_sup_not s (fun a ↦ val a v)).symm] at hcompl

/-! #### Circuit-Level Recursive Probabilistic Polynomial Construction over $\mathbb{F}_p$ -/

private abbrev modPGateInputs {p n k : ℕ} : ModPGate p (Fin n) k → Type
  | .compl _ | .modP _ => Empty | .inf s | .sup s => s

private instance instDecidableEqModPGateInputs {p n k : ℕ} :
    (g : ModPGate p (Fin n) k) → DecidableEq (modPGateInputs g)
  | .compl _ | .modP _ => inferInstanceAs (DecidableEq Empty)
  | .inf _ | .sup _ => Subtype.instDecidableEq

private noncomputable instance instFintypeModPGateInputs {p n k : ℕ} :
    (g : ModPGate p (Fin n) k) → Fintype (modPGateInputs g)
  | .compl _ | .modP _ => inferInstanceAs (Fintype Empty)
  | .inf s | .sup s => Finset.Subtype.fintype s

private abbrev ModPGateChoice {p n : ℕ} (C : ModPCircuit p (Fin n)) (ℓ : ℕ) (k : Fin C.size) :
    Type := Fin ℓ → modPGateInputs (C.gates k) → Bool

private noncomputable def modPGatePolyStep {p n ℓ k : ℕ} (g : ModPGate p (Fin n) k)
    (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod p))
    (rk : Fin ℓ → modPGateInputs g → Bool) : MvPolynomial (Fin n) (ZMod p) :=
  match g with
  | .compl w => 1 - wireP w | .sup s => fermatOrSub p ℓ s wireP rk
  | .inf s => 1 - fermatOrSub p ℓ s (fun w ↦ 1 - wireP w) rk
  | .modP s => (∑ w ∈ s, wireP w) ^ (p - 1)

private noncomputable def modPGatePoly {p n : ℕ} (C : ModPCircuit p (Fin n)) (ℓ : ℕ)
    (r : (k : Fin C.size) → ModPGateChoice C ℓ k) (k : Fin C.size) :
    MvPolynomial (Fin n) (ZMod p) :=
  modPGatePolyStep (C.gates k) (fun w ↦ match w with
    | .const b => MvPolynomial.C (Computability.boolBit (ZMod p) b) | .input i => MvPolynomial.X i
    | .gate j => modPGatePoly C ℓ r ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) (r k)
termination_by k.val

private noncomputable def modPWirePoly {p n : ℕ} (C : ModPCircuit p (Fin n)) (ℓ : ℕ)
    (r : (k : Fin C.size) → ModPGateChoice C ℓ k) {k : ℕ} (hk : k ≤ C.size) :
    Wire (Fin n) k → MvPolynomial (Fin n) (ZMod p)
  | .const b => MvPolynomial.C (Computability.boolBit (ZMod p) b) | .input i => MvPolynomial.X i
  | .gate j => modPGatePoly C ℓ r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

private lemma modPGatePoly_eq {p n : ℕ} (C : ModPCircuit p (Fin n)) (ℓ : ℕ)
    (r : (k : Fin C.size) → ModPGateChoice C ℓ k) (k : Fin C.size) : modPGatePoly C ℓ r k =
    modPGatePolyStep (C.gates k) (modPWirePoly C ℓ r (Nat.le_of_lt k.isLt)) (r k) := by
  rw [modPGatePoly]; congr 1; funext w; cases w <;> rfl

private lemma modPGatePoly_congr {p n : ℕ} (C : ModPCircuit p (Fin n)) (ℓ : ℕ)
    {r₁ r₂ : (k : Fin C.size) → ModPGateChoice C ℓ k} {m : ℕ}
    (h : ∀ j : Fin C.size, j.val < m → r₁ j = r₂ j) (k : Fin C.size) (hk : k.val < m) :
    modPGatePoly C ℓ r₁ k = modPGatePoly C ℓ r₂ k := by
  refine fin_strong_rec (fun k ↦ k.val < m → modPGatePoly C ℓ r₁ k = modPGatePoly C ℓ r₂ k)
    (fun k ih hk ↦ ?_) k hk
  rw [modPGatePoly_eq, modPGatePoly_eq, h k hk]; congr 1; funext w
  cases w with | const _ | input _ => rfl | gate j => exact ih j (Nat.lt_trans j.isLt hk)

private lemma modPWirePoly_congr {p n : ℕ} (C : ModPCircuit p (Fin n)) (ℓ : ℕ)
    {r₁ r₂ : (k : Fin C.size) → ModPGateChoice C ℓ k} {k : ℕ} (hk : k ≤ C.size)
    (h : ∀ j : Fin C.size, j.val < k → r₁ j = r₂ j) (w : Wire (Fin n) k) :
    modPWirePoly C ℓ r₁ hk w = modPWirePoly C ℓ r₂ hk w := by
  cases w with
  | const _ | input _ => rfl
  | gate j => exact modPGatePoly_congr C ℓ h ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ j.isLt

private lemma totalDegree_modPGatePolyStep_le {p n ℓ k : ℕ} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (g : ModPGate p (Fin n) k) (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod p))
    (rk : Fin ℓ → modPGateInputs g → Bool) (prev : Fin k → ℕ)
    (hwire : ∀ w : Wire (Fin n) k, (wireP w).totalDegree ≤ (ℓ * (p - 1)) ^ w.depthVal prev) :
    (modPGatePolyStep g wireP rk).totalDegree ≤ (ℓ * (p - 1)) ^ g.altDepthVal prev := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ ℓ * (p - 1) := Nat.mul_pos hℓ (by omega)
  cases g with
  | compl w => rw [ModPGate.altDepthVal_compl]; exact (totalDegree_one_sub_le _).trans (hwire w)
  | sup s =>
    rw [ModPGate.altDepthVal_sup, pow_succ']
    exact totalDegree_fermatOrSub_le p ℓ _ s _ _ fun w hw ↦
      (hwire w).trans (Nat.pow_le_pow_right hbase (Finset.le_sup hw))
  | inf s =>
    rw [ModPGate.altDepthVal_inf, pow_succ']
    exact (totalDegree_one_sub_le _).trans (totalDegree_fermatOrSub_le p ℓ _ s _ _ fun w hw ↦
      (totalDegree_one_sub_le _).trans
        ((hwire w).trans (Nat.pow_le_pow_right hbase (Finset.le_sup hw))))
  | modP s =>
    rw [ModPGate.altDepthVal_modP, pow_succ']
    let d := (ℓ * (p - 1)) ^ (s.sup fun w ↦ w.depthVal prev)
    exact (MvPolynomial.totalDegree_pow _ _).trans <|
      (Nat.mul_le_mul_left (p - 1) (totalDegree_finset_sum_le s wireP d fun w hw ↦
        (hwire w).trans (Nat.pow_le_pow_right hbase (Finset.le_sup hw)))).trans
        (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left (p - 1) hℓ))

private lemma totalDegree_modPGatePoly_le {p n ℓ : ℕ} [Fact p.Prime] (C : ModPCircuit p (Fin n))
    (hℓ : 1 ≤ ℓ) (r : (k : Fin C.size) → ModPGateChoice C ℓ k) (k : Fin C.size) :
    (modPGatePoly C ℓ r k).totalDegree ≤ (ℓ * (p - 1)) ^ C.gateAltDepth k := by
  refine fin_strong_rec
    (fun k ↦ (modPGatePoly C ℓ r k).totalDegree ≤ (ℓ * (p - 1)) ^ C.gateAltDepth k)
    (fun k ih ↦ ?_) k
  rw [modPGatePoly_eq, ModPCircuit.gateAltDepth_eq]
  refine totalDegree_modPGatePolyStep_le hℓ (C.gates k)
    (modPWirePoly C ℓ r (Nat.le_of_lt k.isLt)) (r k)
    (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) fun w ↦ ?_
  cases w with
  | const b => cases b <;> simp [modPWirePoly]
  | input i =>
    simp only [modPWirePoly, Wire.depthVal_input, pow_zero]; exact (MvPolynomial.totalDegree_X i).le
  | gate j => simpa [modPWirePoly] using ih j

private lemma evalCube_modP_exact {p n k : ℕ} [Fact p.Prime] (s : Finset (Wire (Fin n) k))
    (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod p)) (v : Fin n → Bool)
    (prev : Fin k → Bool)
    (hw : ∀ w, Computability.evalCube (wireP w) v =
      Computability.boolBit (ZMod p) (w.evalVal v prev)) :
    Computability.evalCube ((∑ w ∈ s, wireP w) ^ (p - 1)) v =
      Computability.boolBit (ZMod p) ((ModPGate.modP (p := p) s).evalBool v prev) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [Computability.evalCube_pow, Computability.evalCube_finset_sum,
    show (∑ w ∈ s, Computability.evalCube (wireP w) v) =
        ((s.filter (fun w ↦ w.evalVal v prev = true)).card : ZMod p) from by
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hw w]; cases h : w.evalVal v prev <;> simp,
    ModPGate.evalBool_modP]
  by_cases hmod : (s.filter (fun w ↦ w.evalVal v prev = true)).card % p = 0
  · simp [hmod, (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hmod),
      zero_pow (by omega : p - 1 ≠ 0)]
  · simp [hmod, ZMod.pow_card_sub_one_eq_one fun h0 ↦
      hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))]

private lemma card_bad_modPGatePolyStep_le {p n ℓ k : ℕ} [Fact p.Prime]
    (g : ModPGate p (Fin n) k) (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod p))
    (v : Fin n → Bool) (prev : Fin k → Bool)
    (hw : ∀ w, Computability.evalCube (wireP w) v =
      Computability.boolBit (ZMod p) (w.evalVal v prev)) :
    (Finset.univ.filter (fun rk : Fin ℓ → modPGateInputs g → Bool ↦
      Computability.evalCube (modPGatePolyStep g wireP rk) v ≠
        Computability.boolBit (ZMod p) (g.evalBool v prev))).card * 2 ^ ℓ ≤
      Fintype.card (Fin ℓ → modPGateInputs g → Bool) := by
  cases g with
  | compl w =>
    rw [Finset.filter_eq_empty_iff.mpr fun rk _ ↦ not_not.mpr <| by
      simp [modPGatePolyStep, hw w, Computability.boolBit_not], Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | modP s =>
    rw [Finset.filter_eq_empty_iff.mpr fun rk _ ↦ not_not.mpr <| by
      simpa [modPGatePolyStep] using evalCube_modP_exact s wireP v prev hw,
      Finset.card_empty, zero_mul]; exact Nat.zero_le _
  | sup s =>
    rw [show (Finset.univ.filter (fun rk : Fin ℓ → modPGateInputs (ModPGate.sup (p := p) s) →
        Bool ↦ Computability.evalCube (modPGatePolyStep (.sup s) wireP rk) v ≠
          Computability.boolBit (ZMod p) ((ModPGate.sup (p := p) s).evalBool v prev))).card =
        (Finset.univ.filter (fun rk : Fin ℓ → s → Bool ↦
          Computability.evalCube (fermatOrSub p ℓ s wireP rk) v ≠
            Computability.boolBit (ZMod p) (s.sup fun w ↦ w.evalVal v prev))).card from
      Finset.card_bij (fun rk _ ↦ rk) (fun _ h ↦ by simpa [modPGatePolyStep] using h)
        (fun _ _ _ _ h ↦ h) (fun rk h ↦ ⟨rk, by simpa [modPGatePolyStep] using h, rfl⟩),
      Fintype.card_congr (Equiv.refl (Fin ℓ → s → Bool))]
    exact card_fermatOrSub_bad_le s (fun w ↦ w.evalVal v prev) wireP v fun w _ ↦ hw w
  | inf s =>
    have hdm := finset_inf_eq_not_sup_not s (fun w ↦ w.evalVal v prev)
    have hiff (rk : Fin ℓ → s → Bool) :
        (Computability.evalCube (modPGatePolyStep (.inf s) wireP rk) v ≠
          Computability.boolBit (ZMod p) ((ModPGate.inf (p := p) s).evalBool v prev)) ↔
        (Computability.evalCube (fermatOrSub p ℓ s (fun w ↦ 1 - wireP w) rk) v ≠
          Computability.boolBit (ZMod p) (s.sup fun w ↦ !(w.evalVal v prev))) := by
      simp only [modPGatePolyStep, Computability.evalCube_sub, Computability.evalCube_one,
        ModPGate.evalBool_inf, hdm, Computability.boolBit_not]
      exact not_congr sub_right_inj
    rw [show (Finset.univ.filter (fun rk : Fin ℓ → modPGateInputs (ModPGate.inf (p := p) s) →
        Bool ↦ Computability.evalCube (modPGatePolyStep (.inf s) wireP rk) v ≠
          Computability.boolBit (ZMod p) ((ModPGate.inf (p := p) s).evalBool v prev))).card =
        (Finset.univ.filter (fun rk : Fin ℓ → s → Bool ↦
          Computability.evalCube (fermatOrSub p ℓ s (fun w ↦ 1 - wireP w) rk) v ≠
            Computability.boolBit (ZMod p) (s.sup fun w ↦ !(w.evalVal v prev)))).card from
      Finset.card_bij (fun rk _ ↦ rk) (fun rk h ↦ by simpa using (hiff rk).mp (by simpa using h))
        (fun _ _ _ _ h ↦ h) (fun rk h ↦ ⟨rk, by simpa using (hiff rk).mpr (by simpa using h), rfl⟩),
      Fintype.card_congr (Equiv.refl (Fin ℓ → s → Bool))]
    exact card_fermatOrSub_bad_le s (fun w ↦ !(w.evalVal v prev)) (fun w ↦ 1 - wireP w) v
      fun w _ ↦ by simp [hw w, Computability.boolBit_not]

private lemma exists_le_of_sum_le_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℕ} {c : ℕ} (hsum : ∑ x ∈ s, f x ≤ s.card * c) : ∃ x ∈ s, f x ≤ c := by
  by_contra h; push Not at h
  have := (by rw [Finset.sum_const, smul_eq_mul] : s.card * c = ∑ _x ∈ s, c).symm ▸
    Finset.sum_lt_sum_of_nonempty hs fun x hx ↦ h x hx
  omega

private lemma modPCircuit_badR_pointwise {p n ℓ : ℕ} [Fact p.Prime] (C : ModPCircuit p (Fin n))
    (v : Fin n → Bool) :
    (Finset.univ.filter (fun r : (k : Fin C.size) → ModPGateChoice C ℓ k ↦
      Computability.evalCube (modPWirePoly C ℓ r le_rfl C.output) v ≠
        Computability.boolBit (ZMod p) (C.eval v))).card * 2 ^ ℓ ≤
      C.size * Fintype.card ((k : Fin C.size) → ModPGateChoice C ℓ k) := by
  classical
  let R := (k : Fin C.size) → ModPGateChoice C ℓ k
  let badR := Finset.univ.filter (fun r : R ↦
    Computability.evalCube (modPWirePoly C ℓ r le_rfl C.output) v ≠
      Computability.boolBit (ZMod p) (C.eval v))
  let localBad (k : Fin C.size) := Finset.univ.filter (fun r : R ↦
    (∀ j : Fin k.val, Computability.evalCube (modPGatePoly C ℓ r ⟨j.val,
      Nat.lt_trans j.isLt k.isLt⟩) v =
        Computability.boolBit (ZMod p) (C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) ∧
    Computability.evalCube (modPGatePoly C ℓ r k) v ≠
      Computability.boolBit (ZMod p) (C.gateVal v k))
  have hcov : badR ⊆ Finset.univ.biUnion localBad := fun r hr ↦ by
    simp only [badR, Finset.mem_filter, Finset.mem_univ, true_and, ModPCircuit.eval_def] at hr
    cases hout : C.output with
    | const b => rw [hout] at hr; cases b <;> simp [modPWirePoly] at hr
    | input _ => rw [hout] at hr; simp [modPWirePoly] at hr
    | gate j₀ =>
      rw [hout] at hr; simp only [modPWirePoly, Wire.evalVal_gate] at hr
      have hex : ∃ m, ∃ hm : m < C.size,
          Computability.evalCube (modPGatePoly C ℓ r ⟨m, hm⟩) v ≠
            Computability.boolBit (ZMod p) (C.gateVal v ⟨m, hm⟩) := ⟨j₀.val, j₀.isLt, hr⟩
      rcases Nat.find_spec hex with ⟨hk₀_lt, hk₀_ne⟩
      refine Finset.mem_biUnion.mpr ⟨⟨Nat.find hex, hk₀_lt⟩, Finset.mem_univ _, ?_⟩
      simp only [localBad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun j ↦ by by_contra hne; exact Nat.find_min hex j.isLt ⟨Nat.lt_trans j.isLt hk₀_lt,
        hne⟩, hk₀_ne⟩
  have hloc (k : Fin C.size) : (localBad k).card * 2 ^ ℓ ≤ Fintype.card R := by
    let Other := (j : {j : Fin C.size // j ≠ k}) → ModPGateChoice C ℓ j
    let eR : R ≃ Other × ModPGateChoice C ℓ k :=
      { toFun := fun r ↦ (fun j ↦ r j.val, r k)
        invFun := fun q j ↦ if h : j = k then h ▸ q.2 else q.1 ⟨j, h⟩
        left_inv := fun r ↦ funext fun j ↦ by
          by_cases h : j = k
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨r', rk⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.property]) (by simp) }
    let badFib (r' : Other) := Finset.univ.filter (fun rk ↦ eR.symm (r', rk) ∈ localBad k)
    have hcard_eq : (localBad k).card = ∑ r' : Other, (badFib r').card := by
      rw [show (localBad k).card = (Finset.univ.filter (fun q : Other × ModPGateChoice C ℓ k ↦
          eR.symm q ∈ localBad k)).card from
        Finset.card_bij (fun r _ ↦ eR r) (fun r hr ↦ by simpa [eR.symm_apply_apply] using hr)
          (fun _ _ _ _ h ↦ eR.injective h)
          (fun q hq ↦ ⟨eR.symm q, (Finset.mem_filter.mp hq).2, eR.apply_symm_apply q⟩),
        Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun r' _ ↦ (Finset.card_filter _ _).symm
    have hfib (r' : Other) : (badFib r').card * 2 ^ ℓ ≤ Fintype.card (ModPGateChoice C ℓ k) := by
      let r0 : R := eR.symm (r', fun _ _ ↦ false)
      have heq_lt (rk) (j : Fin C.size) (hj : j.val < k.val) : eR.symm (r', rk) j = r0 j := by
        have hne : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
        simp only [eR, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte, r0]
      by_cases hprev : ∀ j : Fin k.val,
          Computability.evalCube (modPGatePoly C ℓ r0 ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) v =
            Computability.boolBit (ZMod p) (C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
      · have hw (w : Wire (Fin n) k.val) :
            Computability.evalCube (modPWirePoly C ℓ r0 (Nat.le_of_lt k.isLt) w) v =
              Computability.boolBit (ZMod p) (w.evalVal v
                (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) := by
          cases w with
          | const b => cases b <;> simp [modPWirePoly]
          | input _ => simp [modPWirePoly]
          | gate j => simpa [modPWirePoly] using hprev j
        rw [show badFib r' = Finset.univ.filter (fun rk : ModPGateChoice C ℓ k ↦
            Computability.evalCube (modPGatePolyStep (C.gates k)
              (modPWirePoly C ℓ r0 (Nat.le_of_lt k.isLt)) rk) v ≠
              Computability.boolBit (ZMod p) ((C.gates k).evalBool v
                (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))) from by
          ext rk; simp only [badFib, Finset.mem_filter, Finset.mem_univ, true_and, localBad]
          have h1 : modPWirePoly C ℓ (eR.symm (r', rk)) (Nat.le_of_lt k.isLt) =
              modPWirePoly C ℓ r0 (Nat.le_of_lt k.isLt) :=
            funext fun w ↦ modPWirePoly_congr C ℓ (Nat.le_of_lt k.isLt) (heq_lt rk) w
          have hg : modPGatePoly C ℓ (eR.symm (r', rk)) k =
              modPGatePolyStep (C.gates k) (modPWirePoly C ℓ r0 (Nat.le_of_lt k.isLt)) rk := by
            rw [modPGatePoly_eq, h1, show eR.symm (r', rk) k = rk by simp [eR]]
          have hp (j : Fin k.val) :
              Computability.evalCube
                (modPGatePoly C ℓ (eR.symm (r', rk)) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) v =
                Computability.boolBit (ZMod p)
                  (C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
            rw [modPGatePoly_congr C ℓ (heq_lt rk) _ j.isLt]; exact hprev j
          rw [hg, ModPCircuit.gateVal_eq]; simp [hp]]
        exact card_bad_modPGatePolyStep_le (C.gates k) (modPWirePoly C ℓ r0 (Nat.le_of_lt k.isLt))
          v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) hw
      · rw [show badFib r' = ∅ from Finset.filter_eq_empty_iff.mpr fun rk _ ↦ by
          simp only [localBad, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h1, _⟩
          exact hprev fun j ↦ by
            have h1j := h1 j
            rwa [modPGatePoly_congr C ℓ (heq_lt rk) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt]
              at h1j, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
    calc (localBad k).card * 2 ^ ℓ = ∑ r' : Other, (badFib r').card * 2 ^ ℓ := by
          rw [hcard_eq, Finset.sum_mul]
      _ ≤ ∑ _r' : Other, Fintype.card (ModPGateChoice C ℓ k) := Finset.sum_le_sum fun r' _ ↦ hfib r'
      _ = Fintype.card R := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_congr eR,
            Fintype.card_prod]
  calc badR.card * 2 ^ ℓ ≤ (∑ k : Fin C.size, (localBad k).card) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
    _ = ∑ k : Fin C.size, (localBad k).card * 2 ^ ℓ := Finset.sum_mul _ _ _
    _ ≤ C.size * Fintype.card R := (Finset.sum_le_sum fun k _ ↦ hloc k).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

/-- **Razborov's Probabilistic Polynomial Approximation over $\mathbb{F}_p$**: for every prime `p`,
every `C : ModPCircuit p (Fin n)`, and every `ℓ ≥ 1`, there exist both a `PMF` witnessing
`Computability.IsProbabilisticPoly D C.eval ((ℓ * (p - 1)) ^ C.altDepth)
((C.size : ℝ) * (2 : ℝ)⁻¹ ^ ℓ)` and a deterministic polynomial `P` of total degree at most
`(ℓ * (p - 1)) ^ C.altDepth` erring on at most `C.size * 2 ^ n / 2 ^ ℓ` inputs. -/
theorem fermatOrProbPoly_lowDegreeApprox_overFp {p n ℓ : ℕ} [Fact p.Prime]
    (C : ModPCircuit p (Fin n)) (hℓ : 1 ≤ ℓ) :
    (∃ D : PMF (MvPolynomial (Fin n) (ZMod p)),
      Computability.IsProbabilisticPoly D C.eval
        ((ℓ * (p - 1)) ^ C.altDepth) ((C.size : ℝ) * (2 : ℝ)⁻¹ ^ ℓ)) ∧
    (∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ (ℓ * (p - 1)) ^ C.altDepth ∧
      (Finset.univ.filter (fun v : Fin n → Bool ↦
        Computability.evalCube P v ≠ Computability.boolBit (ZMod p) (C.eval v))).card * 2 ^ ℓ ≤
        C.size * 2 ^ n) := by
  classical
  let R := (k : Fin C.size) → ModPGateChoice C ℓ k
  let wireOut (r : R) := modPWirePoly C ℓ r le_rfl C.output
  let badR (v : Fin n → Bool) := Finset.univ.filter (fun r : R ↦
    Computability.evalCube (wireOut r) v ≠ Computability.boolBit (ZMod p) (C.eval v))
  let badV (r : R) := Finset.univ.filter (fun v : Fin n → Bool ↦
    Computability.evalCube (wireOut r) v ≠ Computability.boolBit (ZMod p) (C.eval v))
  have hdeg_all (r : R) : (wireOut r).totalDegree ≤ (ℓ * (p - 1)) ^ C.altDepth := by
    dsimp only [wireOut]; rw [ModPCircuit.altDepth_def]
    cases hout : C.output with
    | const b => cases b <;> simp [modPWirePoly]
    | input i =>
      simp only [modPWirePoly, Wire.depthVal_input,
        pow_zero]; exact (MvPolynomial.totalDegree_X i).le
    | gate j => simpa [modPWirePoly] using totalDegree_modPGatePoly_le C hℓ r j
  refine ⟨⟨Computability.uniformSamplePMF wireOut, ?_⟩, ?_⟩
  · rw [Computability.isProbabilisticPoly_uniformSamplePMF_iff]; refine ⟨hdeg_all, fun v ↦ ?_⟩
    rw [inv_pow, mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)]
    exact_mod_cast modPCircuit_badR_pointwise (p := p) (ℓ := ℓ) C v
  · have hsum_r : ∑ r : R, (badV r).card * 2 ^ ℓ ≤
        (Finset.univ : Finset R).card * (C.size * 2 ^ n) := calc
      ∑ r : R, (badV r).card * 2 ^ ℓ = ∑ v : Fin n → Bool, (badR v).card * 2 ^ ℓ := by
        rw [← Finset.sum_mul, show ∑ r : R, (badV r).card = ∑ v : Fin n → Bool, (badR v).card from
          by simp_rw [badV, badR, Finset.card_filter]; exact Finset.sum_comm, Finset.sum_mul]
      _ ≤ ∑ _v : Fin n → Bool, C.size * Fintype.card R :=
          Finset.sum_le_sum fun v _ ↦ modPCircuit_badR_pointwise C v
      _ = (Finset.univ : Finset R).card * (C.size * 2 ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Finset.card_univ,
            BooleanFunction.card_boolCube, smul_eq_mul]; ring
    rcases exists_le_of_sum_le_const (⟨fun _ _ _ ↦ false, Finset.mem_univ _⟩) hsum_r with
      ⟨r₀, _, hr₀⟩
    exact ⟨wireOut r₀, hdeg_all r₀, hr₀⟩

/-! ### 4. Smolensky's $\{-1, +1\}$ Substitution and Odd-Prime Inapproximability -/

/-- Fourier-root sign encoding `false ↦ 1`, `true ↦ -1` in `ZMod p`. -/
def boolSignModP (p : ℕ) : Bool → ZMod p | false => 1 | true => -1

lemma boolSignModP_def (p : ℕ) (b : Bool) : boolSignModP p b = if b then -1 else 1 := by
  cases b <;> unfold boolSignModP <;> rfl

@[simp, grind =] lemma boolSignModP_false (p : ℕ) : boolSignModP p false = 1 := by
  unfold boolSignModP; rfl

@[simp, grind =] lemma boolSignModP_true (p : ℕ) : boolSignModP p true = -1 := by
  unfold boolSignModP; rfl

@[simp, grind =] lemma boolSignModP_sq (p : ℕ) (b : Bool) : (boolSignModP p b) ^ 2 = 1 := by
  cases b <;> simp

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := fun h ↦ by
  rcases Nat.prime_two.eq_one_or_self_of_dvd p
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)) with rfl | rfl
  · exact (Fact.out : Nat.Prime 1).ne_one rfl
  · exact hp2 rfl

/-- Affine recovery of `{0, 1}` bits from `{-1, +1}` signs in `ZMod p` for odd prime `p`. -/
lemma boolBit_eq_of_boolSignModP {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (b : Bool) :
    Computability.boolBit (ZMod p) b = (1 - boolSignModP p b) * (2 : ZMod p)⁻¹ := by
  cases b
  · simp only [Computability.boolBit_false, boolSignModP_false, sub_self, zero_mul]
  · simp only [Computability.boolBit_true, boolSignModP_true, sub_neg_eq_add]
    rw [show (1 : ZMod p) + 1 = 2 by ring, mul_inv_cancel₀ (two_ne_zero_zmod hp2)]

/-- Affine recovery of `{-1, +1}` signs from `{0, 1}` bits in `ZMod p`. -/
lemma boolSignModP_eq_of_boolBit (p : ℕ) (b : Bool) :
    boolSignModP p b = 1 - 2 * Computability.boolBit (ZMod p) b := by cases b <;> simp; ring

/-- Multiplicative character identity: `boolSignModP p (parity v) = ∏ i, boolSignModP p (v i)`. -/
theorem boolSignModP_parity {p n : ℕ} (v : Fin n → Bool) :
    boolSignModP p (BooleanFunction.parity v) = ∏ i : Fin n, boolSignModP p (v i) := by
  let S := BooleanFunction.boolSupport v
  have hprod : ∏ i : Fin n, boolSignModP p (v i) = (-1 : ZMod p) ^ S.card := by
    rw [show (fun i : Fin n ↦ boolSignModP p (v i)) = fun i ↦ if i ∈ S then (-1 : ZMod p) else 1
        from funext fun i ↦ by cases hi : v i <;> simp [S, BooleanFunction.mem_boolSupport_iff, hi],
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hpow : (-1 : ZMod p) ^ S.card = (-1 : ZMod p) ^ (S.card % 2) := by
    conv_lhs => rw [← Nat.div_add_mod S.card 2, pow_add, pow_mul]; simp
  rw [hprod, hpow, BooleanFunction.parity_def]
  change boolSignModP p (decide (S.card % 2 = 1)) = (-1 : ZMod p) ^ (S.card % 2)
  rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;> simp [h]

private def oddSupp {n : ℕ} (m : Fin n →₀ ℕ) : Finset (Fin n) := Finset.univ.filter (m · % 2 = 1)

private lemma card_oddSupp_le_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    (oddSupp m).card ≤ m.sum (fun _ e ↦ e) := calc
  (oddSupp m).card = ∑ _i ∈ oddSupp m, 1 := Finset.card_eq_sum_ones _
  _ ≤ ∑ i ∈ oddSupp m, m i := Finset.sum_le_sum fun i hi ↦ by
      simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
  _ ≤ m.sum (fun _ e ↦ e) := Finset.sum_le_sum_of_subset fun i hi ↦ by
      simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finsupp.mem_support_iff.mpr (by omega)

private lemma eval_sign_monomial {p n : ℕ} (v : Fin n → Bool) (m : Fin n →₀ ℕ) (c : ZMod p) :
    MvPolynomial.eval (fun i ↦ boolSignModP p (v i)) (MvPolynomial.monomial m c) =
      c * ∏ i ∈ oddSupp m, boolSignModP p (v i) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod]; congr 1
  rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero],
    show (fun i : Fin n ↦ boolSignModP p (v i) ^ m i) =
      fun i ↦ if i ∈ oddSupp m then boolSignModP p (v i) else 1 from funext fun i ↦ by
        conv_lhs => rw [← Nat.div_add_mod (m i) 2, pow_add, pow_mul, boolSignModP_sq,
          one_pow, one_mul]
        rcases Nat.mod_two_eq_zero_or_one (m i) with h | h <;> simp [oddSupp, h],
    Finset.prod_ite_mem, Finset.univ_inter]

private noncomputable def mlCoeffsModP {p n : ℕ} (q : MvPolynomial (Fin n) (ZMod p))
    (I : Finset (Fin n)) : ZMod p :=
  ∑ m ∈ q.support, if oddSupp m = I then q.coeff m else 0

private lemma mlCoeffsModP_eq_zero_of_totalDegree_lt {p n : ℕ}
    (q : MvPolynomial (Fin n) (ZMod p)) {I : Finset (Fin n)} (hI : q.totalDegree < I.card) :
    mlCoeffsModP q I = 0 := Finset.sum_eq_zero fun m hm ↦ by
  split_ifs with h
  · exfalso; have := le_trans (card_oddSupp_le_sum m) (MvPolynomial.le_totalDegree hm)
    rw [h] at this; omega
  · rfl

private lemma eval_sign_eq_sum_mlCoeffsModP {p n : ℕ} (q : MvPolynomial (Fin n) (ZMod p))
    (v : Fin n → Bool) :
    MvPolynomial.eval (fun i ↦ boolSignModP p (v i)) q =
      ∑ I : Finset (Fin n), mlCoeffsModP q I * ∏ i ∈ I, boolSignModP p (v i) := by
  conv_lhs => rw [q.as_sum, MvPolynomial.eval_sum]
  simp_rw [eval_sign_monomial, mlCoeffsModP, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by simp

private lemma eval_lagrange_indicator_modP {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (w v : Fin n → Bool) :
    MvPolynomial.eval (fun i ↦ boolSignModP p (v i))
      (∏ i : Fin n, (MvPolynomial.C (2 : ZMod p)⁻¹ *
        (1 + MvPolynomial.C (boolSignModP p (w i)) * MvPolynomial.X i))) =
      if v = w then 1 else 0 := by
  rw [MvPolynomial.eval_prod]
  by_cases h : v = w
  · subst h; simp only [↓reduceIte, map_mul, MvPolynomial.eval_C, map_add, map_one,
      MvPolynomial.eval_X]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [← sq, boolSignModP_sq, show (1 : ZMod p) + 1 = 2 by ring,
        inv_mul_cancel₀ (two_ne_zero_zmod hp2)]
  · simp only [h, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, v i ≠ w i := by
      by_contra h'; push Not at h'; exact h (funext h')
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [map_mul, MvPolynomial.eval_C, map_add, map_one, MvPolynomial.eval_X]
    cases hv : v i₀ <;> cases hw : w i₀ <;> simp_all

private lemma card_agree_parity_le_subsets {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n Δ : ℕ) (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ Δ) :
    (Finset.univ.filter (fun v : Fin n → Bool ↦
      Computability.evalCube P v =
        Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card ≤
      (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)).card := by
  let G := Finset.univ.filter (fun v : Fin n → Bool ↦
    Computability.evalCube P v = Computability.boolBit (ZMod p) (BooleanFunction.parity v))
  let S := Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)
  let Q : MvPolynomial (Fin n) (ZMod p) := 1 - MvPolynomial.C (2 : ZMod p) *
    MvPolynomial.aeval (fun i ↦ (1 - MvPolynomial.X i) * MvPolynomial.C (2 : ZMod p)⁻¹) P
  have hQ_deg : Q.totalDegree ≤ Δ := (totalDegree_one_sub_le _).trans <|
    (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_aeval_le (D := 1) P (fun i _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have : (1 - (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p))).totalDegree ≤ 1 :=
            (totalDegree_one_sub_le _).trans (MvPolynomial.totalDegree_X i).le
          simp [this]))).trans (by simpa using hP)
  have hQ_eval {v : Fin n → Bool} (hv : v ∈ G) :
      MvPolynomial.eval (fun i ↦ boolSignModP p (v i)) Q = ∏ i : Fin n, boolSignModP p (v i) := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Q, map_sub, map_one, map_mul, MvPolynomial.eval_C]
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [MvPolynomial.aeval_eq_eval, map_sub, map_one, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    rw [show (fun i ↦ (1 - boolSignModP p (v i)) * (2 : ZMod p)⁻¹) =
        Computability.boolPoint (ZMod p) v from funext fun i ↦ by
      rw [Computability.boolPoint_apply, ← boolBit_eq_of_boolSignModP hp2],
      ← Computability.evalCube_def, hv, ← boolSignModP_eq_of_boolBit, boolSignModP_parity]
  let evalSubset : (S → ZMod p) → (G → ZMod p) :=
    fun c v ↦ ∑ I : S, c I * ∏ i ∈ I.val, boolSignModP p (v.val i)
  have hsurj : Function.Surjective evalSubset := fun f ↦ by
    let R : MvPolynomial (Fin n) (ZMod p) := ∑ w : Fin n → Bool,
      MvPolynomial.C (if hw : w ∈ G then f ⟨w, hw⟩ else 0) * ∏ i : Fin n,
        (MvPolynomial.C (2 : ZMod p)⁻¹ *
          (1 + MvPolynomial.C (boolSignModP p (w i)) * MvPolynomial.X i))
    have hR_eval (v : Fin n → Bool) (hv : v ∈ G) :
        MvPolynomial.eval (fun i ↦ boolSignModP p (v i)) R = f ⟨v, hv⟩ := by
      simp only [R, map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_eq_single v (fun w _ hne ↦ by
          rw [eval_lagrange_indicator_modP hp2 w v, ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm,
            mul_zero]) (by simp),
        eval_lagrange_indicator_modP hp2 v v, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one]; simp [hv]
    let polyCompl (I : Finset (Fin n)) := Q * ∏ i ∈ Iᶜ, MvPolynomial.X i
    have hpc_deg (I : Finset (Fin n)) (hI : n / 2 < I.card) :
        (polyCompl I).totalDegree ≤ n / 2 + Δ := by
      have hpd : (∏ i ∈ Iᶜ, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p))).totalDegree ≤
          n - I.card := (MvPolynomial.totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_X i).le).trans
          (by simp [Finset.card_compl]))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hpc_eval (I : Finset (Fin n)) (v : Fin n → Bool) (hv : v ∈ G) :
        ∏ i ∈ I, boolSignModP p (v i) =
          MvPolynomial.eval (fun i ↦ boolSignModP p (v i)) (polyCompl I) := by
      simp only [polyCompl, map_mul, map_prod, MvPolynomial.eval_X, hQ_eval hv]
      have h1 : (∏ i ∈ Iᶜ, boolSignModP p (v i) * boolSignModP p (v i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [← sq, boolSignModP_sq]
      rw [← Finset.prod_compl_mul_prod I (fun i ↦ boolSignModP p (v i)), mul_comm (∏ i ∈ Iᶜ, _),
        mul_assoc, ← Finset.prod_mul_distrib, h1, mul_one]
    let c : S → ZMod p := fun J ↦
      (if J.val.card ≤ n / 2 then mlCoeffsModP R J.val else 0) + ∑ I : Finset (Fin n),
        if n / 2 < I.card then mlCoeffsModP R I * mlCoeffsModP (polyCompl I) J.val else 0
    refine ⟨c, funext fun ⟨v, hv⟩ ↦ ?_⟩
    let sgn (I : Finset (Fin n)) : ZMod p := ∏ i ∈ I, boolSignModP p (v i)
    have hlow : (∑ J : S, (if J.val.card ≤ n / 2 then mlCoeffsModP R J.val else 0) * sgn J.val) =
        ∑ I : Finset (Fin n), if I.card ≤ n / 2 then mlCoeffsModP R I * sgn I else 0 := by
      rw [Finset.sum_coe_sort S (fun I ↦ (if I.card ≤ n / 2 then mlCoeffsModP R I else 0) * sgn I),
        Finset.sum_subset (Finset.subset_univ S) fun I _ hIS ↦ by
          simp [show ¬ I.card ≤ n / 2 from
            fun h ↦ hIS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]]
      exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
    have hhigh : (∑ J : S, (∑ I : Finset (Fin n), if n / 2 < I.card then
            mlCoeffsModP R I * mlCoeffsModP (polyCompl I) J.val else 0) * sgn J.val) =
        ∑ I : Finset (Fin n), if n / 2 < I.card then mlCoeffsModP R I * sgn I else 0 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hI : n / 2 < I.card
      · simp only [hI, ↓reduceIte]
        rw [Finset.sum_coe_sort S (fun J ↦ mlCoeffsModP R I * mlCoeffsModP (polyCompl I) J * sgn J),
          Finset.sum_subset (Finset.subset_univ S) fun J _ hJS ↦ by
            have hnot : ¬ J.card ≤ n / 2 + Δ :=
              fun h ↦ hJS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [mlCoeffsModP_eq_zero_of_totalDegree_lt _
              (lt_of_le_of_lt (hpc_deg I hI) (by omega)), mul_zero, zero_mul]]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← eval_sign_eq_sum_mlCoeffsModP, ← hpc_eval I v hv]
      · simp [hI]
    rw [show evalSubset c ⟨v, hv⟩ =
        (∑ J : S, (if J.val.card ≤ n / 2 then mlCoeffsModP R J.val else 0) * sgn J.val) +
        (∑ J : S, (∑ I : Finset (Fin n), if n / 2 < I.card then
          mlCoeffsModP R I * mlCoeffsModP (polyCompl I) J.val else 0) * sgn J.val) from by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun J _ ↦ by dsimp only [evalSubset, c]; ring,
      hlow, hhigh, ← Finset.sum_add_distrib,
      show (∑ I : Finset (Fin n), ((if I.card ≤ n / 2 then mlCoeffsModP R I * sgn I else 0) +
          if n / 2 < I.card then mlCoeffsModP R I * sgn I else 0)) =
        ∑ I : Finset (Fin n), mlCoeffsModP R I * sgn I from Finset.sum_congr rfl fun I _ ↦ by
          by_cases hI : I.card ≤ n / 2 <;> simp [hI, show n / 2 < I.card ↔ ¬ I.card ≤ n / 2 by
            omega],
      ← eval_sign_eq_sum_mlCoeffsModP R v, hR_eval v hv]
  have hcard_le := Fintype.card_le_of_surjective evalSubset hsurj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, ZMod.card] at hcard_le
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard_le

private lemma card_subsets_le_binom (n Δ : ℕ) :
    (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)).card ≤
      2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2) := by
  cases n with
  | zero => exact (Finset.card_le_univ _).trans (by simp)
  | succ m =>
    let n := m + 1
    let S₁ := Finset.univ.filter (fun I : Finset (Fin n) ↦ 2 * I.card < n)
    let S₂ := Finset.univ.filter (fun I : Finset (Fin n) ↦ n ≤ 2 * I.card ∧ I.card ≤ n / 2 + Δ)
    have hS₁ : S₁.card ≤ 2 ^ (n - 1) := by
      have hdisj : Disjoint S₁ (S₁.image compl) := Finset.disjoint_left.mpr fun I hI hIc ↦ by
        rcases Finset.mem_image.mp hIc with ⟨J, hJ, rfl⟩
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ
        rw [Finset.card_compl, Fintype.card_fin] at hI; omega
      have hu := (Finset.card_le_univ (S₁ ∪ S₁.image compl)).trans_eq
        (by rw [Fintype.card_finset, Fintype.card_fin])
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S₁ compl_injective]
        at hu
      have : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        change 2 ^ (m + 1) = 2 ^ m + 2 ^ m; rw [pow_succ']; omega
      omega
    have hS₂ : S₂.card ≤ (Δ + 1) * Nat.choose n (n / 2) := by
      have hsub : S₂ ⊆ (Finset.Icc (n / 2) (n / 2 + Δ)).biUnion
          (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin n))) := fun I hI ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hI
        exact Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨by omega, hI.2⟩,
          by simp [Finset.mem_powersetCard]⟩
      refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
      have hs := Finset.sum_le_sum (s := Finset.Icc (n / 2) (n / 2 + Δ))
        (f := fun k ↦ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card)
        (g := fun _ ↦ Nat.choose n (n / 2)) fun k _ ↦ by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact Nat.choose_le_middle k n
      simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hs
      exact hs.trans_eq (by congr 1; omega)
    exact (Finset.card_le_card fun I hI ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂] at hI ⊢
      omega).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hS₁ hS₂))

/-- **Smolensky Binomial Agreement Bound over Odd Prime $\mathbb{F}_p$**: any polynomial
`P : MvPolynomial (Fin n) (ZMod p)` (`p` odd prime) of total degree at most `Δ` agrees with
`BooleanFunction.parity` on at most `2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2)` inputs. -/
theorem card_agree_parity_le_binom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n Δ : ℕ) (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ Δ) :
    (Finset.univ.filter (fun v : Fin n → Bool ↦
      Computability.evalCube P v =
        Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card ≤
      2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2) :=
  le_trans (card_agree_parity_le_subsets hp2 n Δ P hP) (card_subsets_le_binom n Δ)

/-- **Smolensky Odd-Prime Low-Degree Inapproximability of Parity**: for any odd prime `p` and any
`Δ, n` with `64 * (Δ + 1) ^ 2 < n`, every degree-`≤ Δ` polynomial over `ZMod p` agrees with
`BooleanFunction.parity` on strictly fewer than `(3 / 4) * 2 ^ n` inputs. -/
theorem smolensky_parity_lowDegreeInapprox_oddPrime {p n Δ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : 64 * (Δ + 1) ^ 2 < n)
    (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ Δ) :
    4 * (Finset.univ.filter (fun v : Fin n → Bool ↦
      Computability.evalCube P v =
        Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card < 3 * 2 ^ n ∧
    ((Finset.univ.filter (fun v : Fin n → Bool ↦
      Computability.evalCube P v =
        Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card : ℝ) <
      (3 / 4 : ℝ) * (2 : ℝ) ^ n := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hΔ
  have hmid_lt : 4 * ((Δ + 1) * Nat.choose n (n / 2)) < 2 ^ n :=
    (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp <| Nat.lt_of_mul_lt_mul_right <| calc
      (4 * ((Δ + 1) * Nat.choose n (n / 2))) ^ 2 * n
          = 16 * (Δ + 1) ^ 2 * (n * (Nat.choose n (n / 2)) ^ 2) := by ring
      _ ≤ 16 * (Δ + 1) ^ 2 * (4 * 2 ^ (2 * n)) :=
          Nat.mul_le_mul_left _ (BooleanCircuit.mul_choose_middle_sq_le n)
      _ = (64 * (Δ + 1) ^ 2) * (2 ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]; ring
      _ < n * (2 ^ n) ^ 2 := Nat.mul_lt_mul_of_pos_right hΔ (Nat.pow_pos (Nat.pow_pos (by omega)))
      _ = (2 ^ n) ^ 2 * n := by ring
  have hpow1 : 4 * 2 ^ (n - 1) = 2 * 2 ^ n := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [this]; ring
  have hnat : 4 * (Finset.univ.filter (fun v : Fin n → Bool ↦ Computability.evalCube P v =
      Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card < 3 * 2 ^ n := by
    have := Nat.mul_le_mul_left 4 (card_agree_parity_le_binom hp2 n Δ P hP)
    rw [mul_add, hpow1] at this; omega
  refine ⟨hnat, ?_⟩
  have hR : (4 : ℝ) * ((Finset.univ.filter (fun v : Fin n → Bool ↦ Computability.evalCube P v =
      Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card : ℝ) < (3 : ℝ) * 2 ^ n := by
    exact_mod_cast hnat
  linarith

/-- Square-root formulation of `smolensky_parity_lowDegreeInapprox_oddPrime`: if
`(Δ + 1 : ℝ) < (1 / 8 : ℝ) * Real.sqrt n`, any degree-`≤ Δ` polynomial over `ZMod p` agrees with
parity on strictly fewer than `(3 / 4) * 2 ^ n` inputs. -/
theorem smolensky_parity_lowDegreeInapprox_of_lt_sqrt {p n Δ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : (Δ + 1 : ℝ) < (1 / 8 : ℝ) * Real.sqrt (n : ℝ))
    (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ Δ) :
    ((Finset.univ.filter (fun v : Fin n → Bool ↦
      Computability.evalCube P v =
        Computability.boolBit (ZMod p) (BooleanFunction.parity v))).card : ℝ) <
      (3 / 4 : ℝ) * (2 : ℝ) ^ n := by
  have hsq : (8 * ((Δ + 1 : ℕ) : ℝ)) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
    have : (8 * ((Δ + 1 : ℕ) : ℝ)) < Real.sqrt (n : ℝ) := by push_cast; linarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  exact (smolensky_parity_lowDegreeInapprox_oddPrime hp2 (by
    exact_mod_cast (by push_cast at hsq ⊢; nlinarith : ((64 * (Δ + 1) ^ 2 : ℕ) : ℝ) < n)) P hP).2

/-! ### 5. Exponential Size Lower Bound for $\mathsf{AC}^0[p]$ Computing Parity -/

/-- **Finite Quantitative Razborov--Smolensky Lower Bound**: for any odd prime `p`, `ℓ ≥ 1`, and
any `C : ModPCircuit p (Fin n)` computing `BooleanFunction.parity` with
`64 * ((ℓ * (p - 1)) ^ C.altDepth + 1) ^ 2 < n`, we have `2 ^ ℓ < 4 * C.size`. -/
theorem two_pow_lt_four_mul_size_of_computes_parity {p n ℓ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : 1 ≤ ℓ) (C : ModPCircuit p (Fin n))
    (hcomp : C.Computes (BooleanFunction.parity (ι := Fin n)))
    (hn : 64 * ((ℓ * (p - 1)) ^ C.altDepth + 1) ^ 2 < n) : 2 ^ ℓ < 4 * C.size := by
  rw [ModPCircuit.computes_iff] at hcomp
  rcases (fermatOrProbPoly_lowDegreeApprox_overFp C hℓ).2 with ⟨P, hdeg, herr⟩
  let G := Finset.univ.filter (fun v : Fin n → Bool ↦
    Computability.evalCube P v = Computability.boolBit (ZMod p) (BooleanFunction.parity v))
  let B := Finset.univ.filter (fun v : Fin n → Bool ↦
    Computability.evalCube P v ≠ Computability.boolBit (ZMod p) (C.eval v))
  have hGB : G.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hG hB ↦ by
        simp only [G, B, Finset.mem_filter, Finset.mem_univ, true_and] at hG hB
        exact hB (hG.trans (by rw [hcomp v]))),
      show G ∪ B = Finset.univ from by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          G, B, hcomp v]; exact eq_or_ne _ _,
      Finset.card_univ, BooleanFunction.card_boolCube]
  have hG_lt : 4 * G.card < 3 * 2 ^ n :=
    (smolensky_parity_lowDegreeInapprox_oddPrime hp2 hn P hdeg).1
  have hB_gt : 2 ^ n < 4 * B.card := by omega
  exact Nat.lt_of_mul_lt_mul_left <|
    (Nat.mul_lt_mul_of_pos_right hB_gt (Nat.pow_pos (by omega))).trans_le <| by
      rw [show 4 * B.card * 2 ^ ℓ = 4 * (B.card * 2 ^ ℓ) by ring]
      exact (Nat.mul_le_mul_left 4 herr).trans_eq (by ring)

/-- **Razborov--Smolensky Exponential Size Lower Bound for $\mathsf{AC}^0[p]$**: for every odd
prime `p` and `d ≥ 1`, there exist `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀` and every
`C : ModPCircuit p (Fin n)` with `C.altDepth ≤ d` computing `BooleanFunction.parity`,
`Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / (2 * d : ℝ))) ≤ (C.size : ℝ)`. -/
theorem razborovSmolensky_ac0ModP_expSizeLowerBound {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : 1 ≤ d) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {n : ℕ}, N₀ ≤ n → ∀ C : ModPCircuit p (Fin n),
        C.altDepth ≤ d → C.Computes (BooleanFunction.parity (ι := Fin n)) →
        Real.exp (c * (n : ℝ) ^ ((1 : ℝ) / (2 * d : ℝ))) ≤ (C.size : ℝ) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  let M : ℕ := 32 * (p - 1); have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by dsimp [M]; omega)
  let c : ℝ := Real.log 2 / (4 * M)
  refine ⟨c, (4 * M) ^ (2 * d), div_pos (Real.log_pos (by norm_num)) (by positivity), ?_⟩
  intro n hn C halt hcomp
  let A : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * d : ℝ))
  have hA_pow : A ^ (2 * d) = n := by
    dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
      show (1 : ℝ) / (2 * d : ℝ) * ((2 * d : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]
  have h4M_le_A : (4 * (M : ℝ)) ≤ A := by
    have hr := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hn : ((4 * (M : ℝ)) ^ (2 * d)) ≤ n)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 * d : ℝ))
    rwa [← Real.rpow_natCast (4 * (M : ℝ)) (2 * d), ← Real.rpow_mul (by positivity),
      show ((2 * d : ℕ) : ℝ) * ((1 : ℝ) / (2 * d : ℝ)) = 1 by push_cast; field_simp,
      Real.rpow_one] at hr
  let ℓ : ℕ := Nat.floor (A / M)
  have hℓ4 : 4 ≤ ℓ := Nat.le_floor (by rw [Nat.cast_ofNat, le_div_iff₀ hM_pos]; exact h4M_le_A)
  have hℓ1 : 1 ≤ ℓ := by omega
  have hpow_lt : (16 * (p - 1) * ℓ) ^ (2 * d) < n := by
    have hle := Nat.floor_le (div_nonneg (by positivity) (by positivity) : 0 ≤ A / M)
    rw [le_div_iff₀ hM_pos, mul_comm] at hle
    have h16 : ((16 * (p - 1) * ℓ : ℕ) : ℝ) * 2 = M * ℓ := by dsimp [M]; push_cast; ring
    have hpos : (0 : ℝ) < ((16 * (p - 1) * ℓ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hℓ1)
    exact_mod_cast (by rw [Nat.cast_pow, ← hA_pow]
                       exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega) :
      (((16 * (p - 1) * ℓ) ^ (2 * d) : ℕ) : ℝ) < n)
  have h64_le : 64 * ((ℓ * (p - 1)) ^ C.altDepth + 1) ^ 2 ≤ (16 * (p - 1) * ℓ) ^ (2 * d) := by
    have hdb : 1 ≤ ℓ * (p - 1) := Nat.mul_pos hℓ1 (by omega)
    have h1 : (ℓ * (p - 1)) ^ C.altDepth + 1 ≤ 2 * (ℓ * (p - 1)) ^ d := by
      have := Nat.pow_le_pow_right hdb halt; have := Nat.one_le_pow d _ hdb; omega
    calc 64 * ((ℓ * (p - 1)) ^ C.altDepth + 1) ^ 2 ≤ 64 * (2 * (ℓ * (p - 1)) ^ d) ^ 2 :=
          Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h1 2)
      _ = 256 * ((p - 1) * ℓ) ^ (2 * d) := by
          rw [mul_pow, ← pow_mul, mul_comm d 2, mul_comm ℓ (p - 1)]; ring
      _ ≤ 16 ^ (2 * d) * ((p - 1) * ℓ) ^ (2 * d) := Nat.mul_le_mul_right _
          ((by norm_num : 256 = 16 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (16 * (p - 1) * ℓ) ^ (2 * d) := by rw [← mul_pow, mul_assoc]
  have hsize_gt :=
    two_pow_lt_four_mul_size_of_computes_parity hp2 hℓ1 C hcomp (lt_of_le_of_lt h64_le hpow_lt)
  have h2sub_le : 2 ^ (ℓ - 2) ≤ C.size := by
    have : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
      rw [show 2 ^ ℓ = 2 ^ (ℓ - 2) * 2 ^ 2 by
        conv_lhs => rw [show ℓ = (ℓ - 2) + 2 by omega, pow_add]]; ring
    omega
  have hsub2_ge : A / (4 * M) ≤ ((ℓ - 2 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (A / M); have : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ4
    rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; push_cast
    have : A / (4 * M) = (1 / 4 : ℝ) * (A / M) := by ring
    linarith
  have hpow2 : (2 : ℝ) ^ (ℓ - 2) ≤ C.size := by exact_mod_cast h2sub_le
  refine (Real.exp_le_exp.mpr ?_).trans ((by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)] :
      Real.exp (((ℓ - 2 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (ℓ - 2)).le.trans hpow2)
  rw [show c * A = (A / (4 * M)) * Real.log 2 by dsimp [c]; ring]
  exact mul_le_mul_of_nonneg_right hsub2_ge (Real.log_pos (by norm_num)).le

private lemma sq_lt_two_pow_of_five_le {t : ℕ} (ht : 5 ≤ t) : t ^ 2 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide | succ k hk ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
    nlinarith

private lemma exists_pow_two_gt_mul_pow (M E : ℕ) : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ M * ℓ ^ E < 2 ^ ℓ := by
  let t := M + E + 5; refine ⟨2 ^ t, Nat.one_le_two_pow, ?_⟩
  have hsq : t ^ 2 < 2 ^ t := sq_lt_two_pow_of_five_le (by omega)
  have hexp : M + E * t < 2 ^ t := by
    have := Nat.add_le_add (by omega : M ≤ t) (Nat.mul_le_mul_right t (by omega : E ≤ t - 1))
    have : t + (t - 1) * t = t ^ 2 := by cases t with | zero => omega | succ k => simp [sq]; ring
    omega
  exact ((Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by omega))).trans_eq
    (by rw [← pow_mul, mul_comm t E, ← pow_add])).trans (Nat.pow_lt_pow_right (by omega) hexp)

/-- **Razborov--Smolensky $\mathsf{AC}^0[p]$ Separation**: for every odd prime `p`, global Boolean
parity does not belong to non-uniform $\mathsf{AC}^0[p]$. -/
theorem parity_not_in_ac0ModP {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ InAC0ModP p (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  rw [inAC0ModP_iff]; rintro ⟨d, C₀, k, hc⟩
  let B₀ := 258 * (p - 1) ^ (2 * d); let M := 4 * C₀ * B₀ ^ k
  rcases exists_pow_two_gt_mul_pow M (2 * d * k) with ⟨ℓ, hℓ, hlt⟩
  let n := 64 * ((ℓ * (p - 1)) ^ d + 1) ^ 2 + 1
  rcases hc n with ⟨c, hdepth, hsize, hcomp⟩
  have hbase : 1 ≤ ℓ * (p - 1) := Nat.mul_pos hℓ (by omega)
  have hn_alt : 64 * ((ℓ * (p - 1)) ^ c.altDepth + 1) ^ 2 < n := by
    have := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.pow_le_pow_right hbase (le_trans c.altDepth_le_depth hdepth)) 1) 2)
    omega
  have hn_bound : n + 1 ≤ B₀ * ℓ ^ (2 * d) := by
    have h1 : (ℓ * (p - 1)) ^ d + 1 ≤ 2 * (ℓ * (p - 1)) ^ d := by
      have := Nat.one_le_pow d _ hbase; omega
    have hsq := (Nat.pow_le_pow_left h1 2).trans_eq (by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]; ring :
        (2 * (ℓ * (p - 1)) ^ d) ^ 2 = 4 * (p - 1) ^ (2 * d) * ℓ ^ (2 * d))
    have : 1 ≤ (p - 1) ^ (2 * d) * ℓ ^ (2 * d) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hℓ)
    have hstep := Nat.add_le_add_right (Nat.mul_le_mul_left 64 hsq) 2
    dsimp [n, B₀] at hstep ⊢; nlinarith
  have hsize_lt : 4 * c.size < 2 ^ ℓ :=
    ((Nat.mul_le_mul_left 4 hsize).trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C₀
      (Nat.pow_le_pow_left hn_bound k)))).trans_lt <| by
        rw [show 4 * (C₀ * (B₀ * ℓ ^ (2 * d)) ^ k) = M * ℓ ^ (2 * d * k) by
          rw [mul_pow, ← pow_mul]; dsimp [M]; ring]; exact hlt
  have := two_pow_lt_four_mul_size_of_computes_parity hp2 hℓ c hcomp hn_alt; omega

end Computability.RazborovYaoKleene

end
