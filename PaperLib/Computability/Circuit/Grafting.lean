module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Defs.Combinators
public import Mathlib.Algebra.BigOperators.Fin

/-!
# DAG Gate-Array Grafting, Zero-Cost Input Restriction, and Multi-Wire Composition

This module develops shared-wire DAG subcircuit grafting without tree-unfolding blowup, zero-cost
constant/variable input restriction, and multi-wire circuit binding for `BooleanCircuit.Circuit`:

- **Input wire substitution**: `BooleanCircuit.Wire.substInputs`, `BooleanCircuit.Gate.substInputs`,
  and `BooleanCircuit.Wire.fixInputs`, `BooleanCircuit.Gate.fixInputs`.
- **DAG gate arrays and subcircuit grafting**: `BooleanCircuit.GateArray`,
  `BooleanCircuit.GateArray.empty`, `BooleanCircuit.GateArray.toCircuit`,
  `BooleanCircuit.GateArray.gateVal`, `BooleanCircuit.GateArray.wireVal`,
  `BooleanCircuit.GateArray.IsPrefixOf`, `BooleanCircuit.GateArray.appendGates`,
  `BooleanCircuit.GateArray.appendOut`, and `BooleanCircuit.GateArray.appendCircuit`, proving
  prefix wire invariance and exact grafting evaluation and size laws.
- **Zero-cost restriction and multi-wire binding**: `BooleanCircuit.Circuit.fixInputs` (`0` extra
  gates) and `BooleanCircuit.Circuit.bindInputs` (exact additive gate count
  `(∑ i, (F i).size) + C.size`).

## Main declarations

- `BooleanCircuit.Wire.substInputs`, `BooleanCircuit.Gate.substInputs`,
  `BooleanCircuit.Wire.fixInputs`, `BooleanCircuit.Gate.fixInputs`: stage wire and gate input
  substitution and constant/variable restriction.
- `BooleanCircuit.GateArray`, `BooleanCircuit.GateArray.empty`,
  `BooleanCircuit.GateArray.toCircuit`, `BooleanCircuit.GateArray.gateVal`,
  `BooleanCircuit.GateArray.wireVal`, `BooleanCircuit.GateArray.IsPrefixOf`,
  `BooleanCircuit.GateArray.appendGates`, `BooleanCircuit.GateArray.appendOut`,
  `BooleanCircuit.GateArray.appendCircuit`: DAG gate arrays and shared-wire subcircuit grafting.
- `BooleanCircuit.Circuit.fixInputs`, `BooleanCircuit.Circuit.bindInputs`: zero-cost input
  restriction and additive-size multi-wire circuit composition.

## References

* Jan Krajíček, *A limitation on the KPT interpolation*, arXiv:2004.02448 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanCircuit

namespace Wire

section SubstAndFix

variable {α β B : Type*} {k m : ℕ}

/-- Substitutes stage-`m` wires `wMap : α → Wire β m` for primary inputs in a stage-`k` wire and
shifts internal gate indices upward by `m`. -/
def substInputs (wMap : α → Wire β m) : Wire α k → Wire β (m + k)
  | .const b => .const b
  | .input x => (wMap x).castLE (Nat.le_add_right m k)
  | .gate j => .gate ⟨m + j.val, by omega⟩

lemma substInputs_def (wMap : α → Wire β m) (w : Wire α k) :
    w.substInputs wMap =
      match w with
      | .const b => .const b
      | .input x => (wMap x).castLE (Nat.le_add_right m k)
      | .gate j => .gate ⟨m + j.val, by omega⟩ := rfl

@[simp, grind =] lemma substInputs_const (wMap : α → Wire β m) (b : Bool) :
    (Wire.const b : Wire α k).substInputs wMap = .const b := rfl

@[simp, grind =] lemma substInputs_input (wMap : α → Wire β m) (x : α) :
    (Wire.input x : Wire α k).substInputs wMap = (wMap x).castLE (Nat.le_add_right m k) := rfl

@[simp, grind =] lemma substInputs_gate (wMap : α → Wire β m) (j : Fin k) :
    (Wire.gate j : Wire α k).substInputs wMap = .gate ⟨m + j.val, by omega⟩ := rfl

/-- Evaluation law for `Wire.substInputs`. -/
@[simp, grind =] theorem evalVal_substInputs [Bot B] [Top B] (wMap : α → Wire β m) (v : β → B)
    (prev : Fin (m + k) → B) (w : Wire α k) :
    (w.substInputs wMap).evalVal v prev =
      w.evalVal
        (fun x ↦ (wMap x).evalVal v (fun j ↦ prev (j.castLE (Nat.le_add_right m k))))
        (fun j ↦ prev ⟨m + j.val, by omega⟩) := by
  cases w with
  | const b => cases b <;> rfl
  | input x => simp [substInputs]
  | gate j => rfl

/-- Replaces each input variable `x : α` by either a Boolean constant `.const b` (`Sum.inl b`) or a
remaining input variable `.input y` (`Sum.inr y`) without altering gate indices. -/
def fixInputs (f : α → Bool ⊕ β) : Wire α k → Wire β k
  | .const b => .const b
  | .input x => match f x with | .inl b => .const b | .inr y => .input y
  | .gate j => .gate j

lemma fixInputs_def (f : α → Bool ⊕ β) (w : Wire α k) :
    w.fixInputs f =
      match w with
      | .const b => .const b
      | .input x => match f x with | .inl b => .const b | .inr y => .input y
      | .gate j => .gate j := rfl

@[simp, grind =] lemma evalVal_fixInputs_bool (f : α → Bool ⊕ β) (v : β → Bool)
    (prev : Fin k → Bool) (w : Wire α k) :
    (w.fixInputs f).evalVal v prev =
      w.evalVal (fun x ↦ match f x with | .inl b => b | .inr y => v y) prev := by
  cases w with
  | const b => cases b <;> rfl
  | input x =>
    dsimp only [fixInputs, evalVal_input]
    rcases hfx : f x with b | y
    · cases b <;> rfl
    · rfl
  | gate j => rfl

end SubstAndFix

end Wire

namespace Gate

section SubstAndFix

variable {α β B : Type*} {k m : ℕ}

/-- Substitutes stage-`m` wires `wMap : α → Wire β m` for primary inputs in a stage-`k` gate and
shifts internal gate indices upward by `m`. -/
def substInputs (wMap : α → Wire β m) : Gate α k → Gate β (m + k)
  | .compl w => .compl (w.substInputs wMap)
  | .inf w₁ w₂ => .inf (w₁.substInputs wMap) (w₂.substInputs wMap)
  | .sup w₁ w₂ => .sup (w₁.substInputs wMap) (w₂.substInputs wMap)

lemma substInputs_def (wMap : α → Wire β m) (g : Gate α k) :
    g.substInputs wMap =
      match g with
      | .compl w => .compl (w.substInputs wMap)
      | .inf w₁ w₂ => .inf (w₁.substInputs wMap) (w₂.substInputs wMap)
      | .sup w₁ w₂ => .sup (w₁.substInputs wMap) (w₂.substInputs wMap) := rfl

/-- Evaluation law for `Gate.substInputs`. -/
@[simp, grind =] theorem evalVal_substInputs [BooleanAlgebra B] (wMap : α → Wire β m) (v : β → B)
    (prev : Fin (m + k) → B) (g : Gate α k) :
    (g.substInputs wMap).evalVal v prev =
      g.evalVal
        (fun x ↦ (wMap x).evalVal v (fun j ↦ prev (j.castLE (Nat.le_add_right m k))))
        (fun j ↦ prev ⟨m + j.val, by omega⟩) := by
  cases g <;> simp [substInputs]

/-- Applies `Wire.fixInputs f` to the operand wires of a stage-`k` De Morgan gate. -/
def fixInputs (f : α → Bool ⊕ β) : Gate α k → Gate β k
  | .compl w => .compl (w.fixInputs f)
  | .inf w₁ w₂ => .inf (w₁.fixInputs f) (w₂.fixInputs f)
  | .sup w₁ w₂ => .sup (w₁.fixInputs f) (w₂.fixInputs f)

lemma fixInputs_def (f : α → Bool ⊕ β) (g : Gate α k) :
    g.fixInputs f =
      match g with
      | .compl w => .compl (w.fixInputs f)
      | .inf w₁ w₂ => .inf (w₁.fixInputs f) (w₂.fixInputs f)
      | .sup w₁ w₂ => .sup (w₁.fixInputs f) (w₂.fixInputs f) := rfl

@[simp, grind =] lemma evalVal_fixInputs_bool (f : α → Bool ⊕ β) (v : β → Bool)
    (prev : Fin k → Bool) (g : Gate α k) :
    (g.fixInputs f).evalVal v prev =
      g.evalVal (fun x ↦ match f x with | .inl b => b | .inr y => v y) prev := by
  cases g <;> simp [fixInputs]

end SubstAndFix

end Gate

/-- A topologically ordered sequence of De Morgan gates over input variables `α` without a fixed
terminal output wire, used to build shared-wire DAG circuits incrementally. -/
@[ext]
structure GateArray (α : Type*) where
  /-- Number of internal De Morgan gates accumulated so far. -/
  size : ℕ
  /-- Dependent sequence of internal gates, where gate `k` draws from stage-`k` wires. -/
  gates : (k : Fin size) → Gate α k.val

namespace GateArray

section Grafting

variable {α β B : Type*}

/-- The empty gate array of size `0`. -/
def empty (α : Type*) : GateArray α := ⟨0, fun k ↦ Fin.elim0 k⟩

lemma empty_def (α : Type*) : empty α = ⟨0, fun k ↦ Fin.elim0 k⟩ := rfl

@[simp, grind =] lemma size_empty (α : Type*) : (empty α).size = 0 := rfl

/-- Attaches a stage-`G.size` output wire `out` to `G : GateArray α` to form a `Circuit α`. -/
def toCircuit (G : GateArray α) (out : Wire α G.size) : Circuit α := ⟨G.size, G.gates, out⟩

lemma toCircuit_def (G : GateArray α) (out : Wire α G.size) :
    G.toCircuit out = ⟨G.size, G.gates, out⟩ := rfl

@[simp, grind =] lemma size_toCircuit (G : GateArray α) (out : Wire α G.size) :
    (G.toCircuit out).size = G.size := rfl

/-- Value computed at internal gate `k : Fin G.size` of `G` under valuation `v : α → B`. -/
def gateVal [BooleanAlgebra B] (G : GateArray α) (v : α → B) (k : Fin G.size) : B :=
  (G.toCircuit (.const false)).gateVal v k

lemma gateVal_def [BooleanAlgebra B] (G : GateArray α) (v : α → B) (k : Fin G.size) :
    G.gateVal v k = (G.toCircuit (.const false)).gateVal v k := rfl

private lemma gateVal_eq [BooleanAlgebra B] (G : GateArray α) (v : α → B) (k : Fin G.size) :
    G.gateVal v k =
      (G.gates k).evalVal v (fun j : Fin k.val ↦ G.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  (G.toCircuit (.const false)).gateVal_eq v (k := k)

/-- Value carried by stage-`k` wire `w` (`k ≤ G.size`) inside `G` under valuation `v : α → B`. -/
def wireVal [BooleanAlgebra B] (G : GateArray α) (v : α → B) {k : ℕ} (hk : k ≤ G.size)
    (w : Wire α k) : B :=
  w.evalVal v (fun j : Fin k ↦ G.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

lemma wireVal_def [BooleanAlgebra B] (G : GateArray α) (v : α → B) {k : ℕ} (hk : k ≤ G.size)
    (w : Wire α k) :
    G.wireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ G.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := rfl

@[simp, grind =] lemma wireVal_const_bool (G : GateArray α) (v : α → Bool) {k : ℕ}
    (hk : k ≤ G.size) (b : Bool) : G.wireVal v hk (.const b) = b := by cases b <;> rfl

@[simp, grind =] lemma wireVal_input [BooleanAlgebra B] (G : GateArray α) (v : α → B) {k : ℕ}
    (hk : k ≤ G.size) (x : α) : G.wireVal v hk (.input x) = v x := rfl

@[simp, grind =] lemma wireVal_gate [BooleanAlgebra B] (G : GateArray α) (v : α → B) {k : ℕ}
    (hk : k ≤ G.size) (j : Fin k) :
    G.wireVal v hk (.gate j) = G.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

@[simp, grind =] lemma wireVal_castLE [BooleanAlgebra B] (G : GateArray α) (v : α → B) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ G.size) (w : Wire α k) :
    G.wireVal v hm (w.castLE hkm) = G.wireVal v (le_trans hkm hm) w := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

@[simp, grind =] lemma eval_toCircuit [BooleanAlgebra B] (G : GateArray α) (out : Wire α G.size)
    (v : α → B) : (G.toCircuit out).eval v = G.wireVal v le_rfl out := by
  have hpref : ∀ j : Fin G.size,
      (G.toCircuit out).gateVal v ⟨j.val, (G.size_toCircuit out).symm ▸ j.isLt⟩ =
        G.gateVal v j := fun j ↦
    Circuit.gateVal_congr_prefix (C₁ := G.toCircuit out) (C₂ := G.toCircuit (.const false))
      (G.size_toCircuit out).ge (G.size_toCircuit (.const false)).ge
      (fun _ _ ↦ rfl) v j.val j.isLt
  rw [Circuit.eval_def, Circuit.wireVal_def, wireVal_def]
  dsimp only [toCircuit]
  congr 1; ext j
  exact hpref j

/-- Prefix relation on gate arrays: `G₁` is a prefix of `G₂` if `G₁.size ≤ G₂.size` and their
first `G₁.size` gates agree pointwise. -/
def IsPrefixOf (G₁ G₂ : GateArray α) : Prop :=
  ∃ h : G₁.size ≤ G₂.size, ∀ (i : ℕ) (hi : i < G₁.size),
    G₁.gates ⟨i, hi⟩ = G₂.gates ⟨i, Nat.lt_of_lt_of_le hi h⟩

lemma isPrefixOf_def (G₁ G₂ : GateArray α) :
    G₁.IsPrefixOf G₂ = ∃ h : G₁.size ≤ G₂.size, ∀ (i : ℕ) (hi : i < G₁.size),
      G₁.gates ⟨i, hi⟩ = G₂.gates ⟨i, Nat.lt_of_lt_of_le hi h⟩ := rfl

/-- Size monotonicity from `GateArray.IsPrefixOf`. -/
lemma IsPrefixOf.size_le {G₁ G₂ : GateArray α} (h : G₁.IsPrefixOf G₂) : G₁.size ≤ G₂.size := h.1

/-- Reflexivity of `GateArray.IsPrefixOf`. -/
@[refl] lemma IsPrefixOf.refl (G : GateArray α) : G.IsPrefixOf G := ⟨le_rfl, fun _ _ ↦ rfl⟩

/-- Transitivity of `GateArray.IsPrefixOf`. -/
lemma IsPrefixOf.trans {G₁ G₂ G₃ : GateArray α} (h₁₂ : G₁.IsPrefixOf G₂)
    (h₂₃ : G₂.IsPrefixOf G₃) : G₁.IsPrefixOf G₃ := by
  rcases h₁₂ with ⟨hle₁, hg₁⟩; rcases h₂₃ with ⟨hle₂, hg₂⟩
  exact ⟨le_trans hle₁ hle₂, fun i hi ↦
    (hg₁ i hi).trans (hg₂ i (Nat.lt_of_lt_of_le hi hle₁))⟩

private lemma gateVal_of_isPrefixOf [BooleanAlgebra B] {G₁ G₂ : GateArray α}
    (hp : G₁.IsPrefixOf G₂) (v : α → B) (i : ℕ) (hi : i < G₁.size) :
    G₂.gateVal v ⟨i, Nat.lt_of_lt_of_le hi hp.size_le⟩ = G₁.gateVal v ⟨i, hi⟩ := by
  rcases hp with ⟨hle, hg⟩
  exact (Circuit.gateVal_congr_prefix le_rfl hle hg v i hi).symm

/-- Prefix invariance of `GateArray.wireVal`: extending a gate array leaves the values of all
earlier stage wires unchanged. -/
theorem wireVal_of_isPrefixOf [BooleanAlgebra B] {G₁ G₂ : GateArray α} (hp : G₁.IsPrefixOf G₂)
    (v : α → B) {k : ℕ} (hk : k ≤ G₁.size) (w : Wire α k) :
    G₂.wireVal v (le_trans hk hp.size_le) w = G₁.wireVal v hk w := by
  rw [wireVal_def, wireVal_def]
  congr 1; ext j
  exact gateVal_of_isPrefixOf hp v j.val (Nat.lt_of_lt_of_le j.isLt hk)

/-- Extended gate array obtained by grafting `C : Circuit α` onto `G : GateArray β` along input
wire map `wMap : α → Wire β G.size`. -/
def appendGates (G : GateArray β) (C : Circuit α) (wMap : α → Wire β G.size) : GateArray β :=
  ⟨G.size + C.size, fun k ↦
    if h : k.val < G.size then G.gates ⟨k.val, h⟩
    else ((C.gates ⟨k.val - G.size, by omega⟩).substInputs wMap).castLE
      (Nat.add_sub_of_le (Nat.not_lt.mp h)).le⟩

lemma appendGates_def (G : GateArray β) (C : Circuit α) (wMap : α → Wire β G.size) :
    G.appendGates C wMap =
      ⟨G.size + C.size, fun k ↦
        if h : k.val < G.size then G.gates ⟨k.val, h⟩
        else ((C.gates ⟨k.val - G.size, by omega⟩).substInputs wMap).castLE
          (Nat.add_sub_of_le (Nat.not_lt.mp h)).le⟩ := rfl

@[simp, grind =] lemma size_appendGates (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) : (G.appendGates C wMap).size = G.size + C.size := rfl

/-- Grafted output wire of `C : Circuit α` inside `G.appendGates C wMap`. -/
def appendOut (G : GateArray β) (C : Circuit α) (wMap : α → Wire β G.size) :
    Wire β (G.appendGates C wMap).size :=
  (C.output.substInputs wMap).castLE (by simp only [size_appendGates]; exact le_rfl)

lemma appendOut_def (G : GateArray β) (C : Circuit α) (wMap : α → Wire β G.size) :
    G.appendOut C wMap =
      (C.output.substInputs wMap).castLE (by simp only [size_appendGates]; exact le_rfl) := rfl

/-- Grafts a subcircuit `C : Circuit α` onto an existing gate array `G : GateArray β` along
`wMap : α → Wire β G.size`, returning `(G.appendGates C wMap, G.appendOut C wMap)`. -/
def appendCircuit (G : GateArray β) (C : Circuit α) (wMap : α → Wire β G.size) :
    GateArray β × Wire β (G.appendGates C wMap).size :=
  (G.appendGates C wMap, G.appendOut C wMap)

lemma appendCircuit_def (G : GateArray β) (C : Circuit α) (wMap : α → Wire β G.size) :
    G.appendCircuit C wMap = (G.appendGates C wMap, G.appendOut C wMap) := rfl

@[simp, grind =] lemma fst_appendCircuit (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) : (G.appendCircuit C wMap).1 = G.appendGates C wMap := rfl

@[simp, grind =] lemma snd_appendCircuit (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) : (G.appendCircuit C wMap).2 = G.appendOut C wMap := rfl

/-- `G` is a gate-array prefix of `G.appendGates C wMap`. -/
theorem isPrefixOf_appendGates (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) : G.IsPrefixOf (G.appendGates C wMap) := by
  refine ⟨by simp only [size_appendGates]; omega, fun i hi ↦ ?_⟩
  simp only [appendGates, hi, ↓reduceDIte]

/-- `G` is a gate-array prefix of `(G.appendCircuit C wMap).1`. -/
theorem isPrefixOf_appendCircuit (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) : G.IsPrefixOf (G.appendCircuit C wMap).1 :=
  G.isPrefixOf_appendGates C wMap

private lemma gates_appendGates_add (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) (r : ℕ) (hr : r < C.size)
    {h : G.size + r < (G.appendGates C wMap).size} :
    (G.appendGates C wMap).gates ⟨G.size + r, h⟩ =
      (C.gates ⟨r, hr⟩).substInputs wMap := by
  have h₁ : ¬ G.size + r < G.size := by omega
  simp only [appendGates, h₁, ↓reduceDIte]
  generalize_proofs hp₁ hp₂
  revert hp₁ hp₂
  rw [Nat.add_sub_cancel_left]
  intro _ _
  exact Gate.castLE_rfl _

private lemma gateVal_appendGates_right [BooleanAlgebra B] (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) (v : β → B) (r : ℕ) (hr : r < C.size)
    {h : G.size + r < (G.appendGates C wMap).size} :
    (G.appendGates C wMap).gateVal v ⟨G.size + r, h⟩ =
      C.gateVal (fun x ↦ G.wireVal v le_rfl (wMap x)) ⟨r, hr⟩ := by
  have hp : G.IsPrefixOf (G.appendGates C wMap) := G.isPrefixOf_appendGates C wMap
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rw [gateVal_eq, gates_appendGates_add G C wMap r hr,
      Gate.evalVal_substInputs, C.gateVal_eq (k := ⟨r, hr⟩)]
    congr 1
    · ext x
      have hx := wireVal_of_isPrefixOf hp v le_rfl (wMap x)
      rw [wireVal_def] at hx
      exact hx
    · ext q
      exact ih q.val q.isLt (Nat.lt_trans q.isLt hr)

/-- Exact evaluation law for `GateArray.appendOut`: the grafted output wire evaluates to `C`
applied to the stage-`G.size` evaluations of `wMap`. -/
theorem wireVal_appendOut [BooleanAlgebra B] (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) (v : β → B) :
    (G.appendGates C wMap).wireVal v le_rfl (G.appendOut C wMap) =
      C.eval (fun x ↦ G.wireVal v le_rfl (wMap x)) := by
  have hp : G.IsPrefixOf (G.appendGates C wMap) := G.isPrefixOf_appendGates C wMap
  rw [appendOut_def, wireVal_castLE, wireVal_def, Wire.evalVal_substInputs, C.eval_def,
    Circuit.wireVal_def]
  congr 1
  · ext x
    have hx := wireVal_of_isPrefixOf hp v le_rfl (wMap x)
    rw [wireVal_def] at hx
    exact hx
  · ext q
    exact gateVal_appendGates_right G C wMap v q.val q.isLt

/-- Exact evaluation law for `GateArray.appendCircuit`. -/
theorem wireVal_appendCircuit [BooleanAlgebra B] (G : GateArray β) (C : Circuit α)
    (wMap : α → Wire β G.size) (v : β → B) :
    (G.appendCircuit C wMap).1.wireVal v le_rfl (G.appendCircuit C wMap).2 =
      C.eval (fun x ↦ G.wireVal v le_rfl (wMap x)) :=
  G.wireVal_appendOut C wMap v

end Grafting

end GateArray

namespace Circuit

section FixAndBind

variable {α β B : Type*}

/-- Replaces each input variable `x : α` of `C : Circuit α` by either a Boolean constant
(`Sum.inl b`) or a target input variable (`Sum.inr y`) without adding any gates. -/
def fixInputs (C : Circuit α) (f : α → Bool ⊕ β) : Circuit β :=
  ⟨C.size, fun k ↦ (C.gates k).fixInputs f, C.output.fixInputs f⟩

lemma fixInputs_def (C : Circuit α) (f : α → Bool ⊕ β) :
    C.fixInputs f = ⟨C.size, fun k ↦ (C.gates k).fixInputs f, C.output.fixInputs f⟩ := rfl

/-- `Circuit.fixInputs` preserves exact gate count (`0` gate overhead). -/
@[simp, grind =] theorem size_fixInputs (C : Circuit α) (f : α → Bool ⊕ β) :
    (C.fixInputs f).size = C.size := rfl

@[simp, grind =] lemma gates_fixInputs (C : Circuit α) (f : α → Bool ⊕ β)
    (k : Fin (C.fixInputs f).size) :
    (C.fixInputs f).gates k = (C.gates (k.cast (size_fixInputs C f))).fixInputs f := rfl

private lemma gateVal_fixInputs (C : Circuit α) (f : α → Bool ⊕ β) (v : β → Bool)
    (k : Fin (C.fixInputs f).size) :
    (C.fixInputs f).gateVal v k =
      C.gateVal (fun x ↦ match f x with | .inl b => b | .inr y => v y)
        (k.cast (size_fixInputs C f)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateVal_eq, gateVal_eq, gates_fixInputs]
    dsimp only [Fin.val_cast]
    rw [Gate.evalVal_fixInputs_bool]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Exact Boolean evaluation law for `Circuit.fixInputs`. -/
@[simp, grind =] theorem eval_fixInputs (C : Circuit α) (f : α → Bool ⊕ β) (v : β → Bool) :
    (C.fixInputs f).eval v =
      C.eval (fun x ↦ match f x with | .inl b => b | .inr y => v y) := by
  rw [eval_def, eval_def, wireVal_def, wireVal_def]
  dsimp only [fixInputs]
  rw [Wire.evalVal_fixInputs_bool]
  congr 1; ext j
  exact gateVal_fixInputs C f v ⟨j.val, by simp only [size_fixInputs]; exact j.isLt⟩

/-- Gate array built by sequentially grafting `m` circuits `F : Fin m → Circuit β` onto
`GateArray.empty β`. -/
def bindFamilyGates : ∀ (m : ℕ), (Fin m → Circuit β) → GateArray β
  | 0, _ => GateArray.empty β
  | m + 1, F =>
    (bindFamilyGates m (fun j ↦ F j.castSucc)).appendGates (F (Fin.last m)) (fun y ↦ .input y)

/-- Output wires in `bindFamilyGates m F` corresponding to the `m` circuits
`F : Fin m → Circuit β`. -/
def bindFamilyOut :
    ∀ (m : ℕ) (F : Fin m → Circuit β), Fin m → Wire β (bindFamilyGates m F).size
  | 0, _, i => Fin.elim0 i
  | m + 1, F, i =>
    if h : i.val < m then
      (bindFamilyOut m (fun q ↦ F q.castSucc) ⟨i.val, h⟩).castLE
        (by simp only [bindFamilyGates, GateArray.size_appendGates]; omega)
    else
      ((bindFamilyGates m (fun j ↦ F j.castSucc)).appendOut
        (F (Fin.last m)) (fun y ↦ .input y)).castLE
        (by simp only [bindFamilyGates]; exact le_rfl)

@[simp, grind =] lemma size_bindFamilyGates (m : ℕ) (F : Fin m → Circuit β) :
    (bindFamilyGates m F).size = ∑ i : Fin m, (F i).size := by
  induction m with
  | zero => simp [bindFamilyGates]
  | succ m ih =>
    simp only [bindFamilyGates, GateArray.size_appendGates, ih, Fin.sum_univ_castSucc]

private lemma wireVal_bindFamilyOut [BooleanAlgebra B] (m : ℕ) (F : Fin m → Circuit β)
    (v : β → B) (i : Fin m) :
    (bindFamilyGates m F).wireVal v le_rfl (bindFamilyOut m F i) = (F i).eval v := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_cases h : i.val < m
    · have hi : i = (⟨i.val, h⟩ : Fin m).castSucc := by ext; rfl
      simp only [bindFamilyOut, h, ↓reduceDIte, GateArray.wireVal_castLE]
      have hp : (bindFamilyGates m (fun q ↦ F q.castSucc)).IsPrefixOf (bindFamilyGates (m + 1) F) :=
        (bindFamilyGates m (fun q ↦ F q.castSucc)).isPrefixOf_appendGates
          (F (Fin.last m)) (fun y ↦ .input y)
      rw [GateArray.wireVal_of_isPrefixOf hp v le_rfl, ih (fun q ↦ F q.castSucc) ⟨i.val, h⟩, ← hi]
    · have hi : i = Fin.last m := by ext; simp only [Fin.val_last]; omega
      simp only [bindFamilyOut, h, ↓reduceDIte, GateArray.wireVal_castLE]
      change ((bindFamilyGates m (fun j ↦ F j.castSucc)).appendGates
          (F (Fin.last m)) (fun y ↦ .input y)).wireVal v le_rfl
          ((bindFamilyGates m (fun j ↦ F j.castSucc)).appendOut
            (F (Fin.last m)) (fun y ↦ .input y)) = (F i).eval v
      rw [hi, GateArray.wireVal_appendOut]
      exact (F (Fin.last m)).eval_congr fun _ ↦ rfl

/-- Substitutes a family of circuits `F : Fin m → Circuit β` for the `m` input wires of
`C : Circuit (Fin m)` via shared DAG grafting. -/
def bindInputs {m : ℕ} (C : Circuit (Fin m)) (F : Fin m → Circuit β) : Circuit β :=
  ((bindFamilyGates m F).appendGates C (bindFamilyOut m F)).toCircuit
    ((bindFamilyGates m F).appendOut C (bindFamilyOut m F))

lemma bindInputs_def {m : ℕ} (C : Circuit (Fin m)) (F : Fin m → Circuit β) :
    C.bindInputs F =
      ((bindFamilyGates m F).appendGates C (bindFamilyOut m F)).toCircuit
        ((bindFamilyGates m F).appendOut C (bindFamilyOut m F)) := rfl

/-- Additive gate-size law for `Circuit.bindInputs`. -/
@[simp, grind =] theorem size_bindInputs {m : ℕ} (C : Circuit (Fin m)) (F : Fin m → Circuit β) :
    (C.bindInputs F).size = (∑ i : Fin m, (F i).size) + C.size := by
  simp [bindInputs]

/-- Exact Boolean-algebra evaluation law for `Circuit.bindInputs`. -/
@[simp, grind =] theorem eval_bindInputs [BooleanAlgebra B] {m : ℕ} (C : Circuit (Fin m))
    (F : Fin m → Circuit β) (v : β → B) :
    (C.bindInputs F).eval v = C.eval (fun i ↦ (F i).eval v) := by
  dsimp only [bindInputs]
  rw [GateArray.eval_toCircuit, GateArray.wireVal_appendOut]
  exact C.eval_congr (wireVal_bindFamilyOut m F v)

end FixAndBind

end Circuit

end BooleanCircuit
