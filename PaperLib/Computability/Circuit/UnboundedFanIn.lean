module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Computability.Circuit.Defs.Combinators
public import Mathlib.Data.Nat.Log

/-!
# Unbounded-Fan-In Circuits, Classes $\mathsf{AC}^0$ and $\mathsf{NC}^1$, and Parity

This module formalizes straight-line Boolean circuits with unbounded-fan-in conjunction and
disjunction gates, combinational and alternating depth measures, non-uniform circuit-family
predicates for $\mathsf{AC}^0$ and $\mathsf{NC}^1$, the canonical inclusion of fan-in-$2$ De Morgan
circuits into unbounded-fan-in circuits, and an explicit balanced binary exclusive-or tree placing
global Boolean parity in $\mathsf{NC}^1$, under standard Lean axioms.

## Main declarations

- `BooleanCircuit.UnboundedGate`, `BooleanCircuit.UnboundedCircuit`: unbounded-fan-in De Morgan
  gates (`compl`, finite `inf`, finite `sup`) and straight-line circuits over arbitrary input
  index types.
- `BooleanCircuit.UnboundedCircuit.eval`, `BooleanCircuit.UnboundedCircuit.Computes`,
  `BooleanCircuit.UnboundedCircuit.depth`, `BooleanCircuit.UnboundedCircuit.altDepth`: Boolean
  evaluation, function computation, full combinational depth, and negation-free alternating depth
  (`altDepth ≤ depth`).
- `BooleanCircuit.Circuit.toUnbounded`: size-, evaluation-, and depth-preserving inclusion of
  fan-in-$2$ `BooleanCircuit.Circuit` into `BooleanCircuit.UnboundedCircuit`.
- `BooleanCircuit.InAC0`, `BooleanCircuit.InNC1`: non-uniform bounded-depth unbounded-fan-in and
  logarithmic-depth bounded-fan-in polynomial-size Boolean function families on `Fin n → Bool`.
- `BooleanCircuit.parityCircuit`, `BooleanCircuit.parity_in_nc1`: explicit logarithmic-depth,
  quadratic-size fan-in-$2$ De Morgan circuit family computing `BooleanFunction.parity`.

## References

* Karen Sargsyan, *Functorial Neural Architectures from Higher Inductive Types*,
  arXiv:2603.16123 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanCircuit

/-! ### Unbounded-Fan-In Gates -/

/-- An unbounded-fan-in De Morgan gate at stage $k$ over input variable type $\alpha$: unary
negation `compl`, finite conjunction `inf` over a `Finset` of stage-$k$ wires, or finite
disjunction `sup` over a `Finset` of stage-$k$ wires. -/
inductive UnboundedGate (α : Type*) (k : ℕ) : Type _
  /-- Unary complement gate negating a stage-$k$ wire. -/
  | compl (w : Wire α k) : UnboundedGate α k
  /-- Unbounded-fan-in conjunction gate over a finite set of stage-$k$ wires. -/
  | inf (inputs : Finset (Wire α k)) : UnboundedGate α k
  /-- Unbounded-fan-in disjunction gate over a finite set of stage-$k$ wires. -/
  | sup (inputs : Finset (Wire α k)) : UnboundedGate α k
  deriving DecidableEq

namespace UnboundedGate

section Operations

variable {α B : Type*} {k : ℕ}

/-- Unbounded-fan-in gate types are non-trivial (empty conjunction vs. empty disjunction). -/
instance instNontrivial : Nontrivial (UnboundedGate α k) :=
  ⟨⟨.inf ∅, .sup ∅, fun h ↦ by cases h⟩⟩

/-- Evaluates an unbounded-fan-in stage-$k$ gate in a Boolean algebra $B$ given variable valuation
$v : \alpha \to B$ and preceding gate values $\mathrm{prev} : \mathrm{Fin}\, k \to B$. -/
def evalVal [BooleanAlgebra B] (v : α → B) (prev : Fin k → B) : UnboundedGate α k → B
  | .compl w => (w.evalVal v prev)ᶜ
  | .inf s => s.inf (fun w ↦ w.evalVal v prev)
  | .sup s => s.sup (fun w ↦ w.evalVal v prev)

lemma evalVal_def [BooleanAlgebra B] (v : α → B) (prev : Fin k → B) (g : UnboundedGate α k) :
    g.evalVal v prev = match g with
      | .compl w => (w.evalVal v prev)ᶜ
      | .inf s => s.inf (fun w ↦ w.evalVal v prev)
      | .sup s => s.sup (fun w ↦ w.evalVal v prev) := by
  unfold evalVal; rfl

@[simp, grind =] lemma evalVal_compl [BooleanAlgebra B] (v : α → B) (prev : Fin k → B)
    (w : Wire α k) : (UnboundedGate.compl w).evalVal v prev = (w.evalVal v prev)ᶜ := by
  unfold evalVal; rfl

@[simp, grind =] lemma evalVal_inf [BooleanAlgebra B] (v : α → B) (prev : Fin k → B)
    (s : Finset (Wire α k)) :
    (UnboundedGate.inf s).evalVal v prev = s.inf (fun w ↦ w.evalVal v prev) := by
  unfold evalVal; rfl

@[simp, grind =] lemma evalVal_sup [BooleanAlgebra B] (v : α → B) (prev : Fin k → B)
    (s : Finset (Wire α k)) :
    (UnboundedGate.sup s).evalVal v prev = s.sup (fun w ↦ w.evalVal v prev) := by
  unfold evalVal; rfl

/-- Combinational gate depth: one plus the maximum wire depth of its inputs. -/
def depthVal (prev : Fin k → ℕ) : UnboundedGate α k → ℕ
  | .compl w => w.depthVal prev + 1
  | .inf s => (s.sup fun w ↦ w.depthVal prev) + 1
  | .sup s => (s.sup fun w ↦ w.depthVal prev) + 1

lemma depthVal_def (prev : Fin k → ℕ) (g : UnboundedGate α k) :
    g.depthVal prev = match g with
      | .compl w => w.depthVal prev + 1
      | .inf s => (s.sup fun w ↦ w.depthVal prev) + 1
      | .sup s => (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold depthVal; rfl

@[simp, grind =] lemma depthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (UnboundedGate.compl w).depthVal prev = w.depthVal prev + 1 := by
  unfold depthVal; rfl

@[simp, grind =] lemma depthVal_inf (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (UnboundedGate.inf s).depthVal prev = (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold depthVal; rfl

@[simp, grind =] lemma depthVal_sup (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (UnboundedGate.sup s).depthVal prev = (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold depthVal; rfl

/-- Negation-free alternating depth: `compl` does not increment alternating depth, while `inf` and
`sup` add one above the maximum alternating depth of their input wires. -/
def altDepthVal (prev : Fin k → ℕ) : UnboundedGate α k → ℕ
  | .compl w => w.depthVal prev
  | .inf s => (s.sup fun w ↦ w.depthVal prev) + 1
  | .sup s => (s.sup fun w ↦ w.depthVal prev) + 1

lemma altDepthVal_def (prev : Fin k → ℕ) (g : UnboundedGate α k) :
    g.altDepthVal prev = match g with
      | .compl w => w.depthVal prev
      | .inf s => (s.sup fun w ↦ w.depthVal prev) + 1
      | .sup s => (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold altDepthVal; rfl

@[simp, grind =] lemma altDepthVal_compl (prev : Fin k → ℕ) (w : Wire α k) :
    (UnboundedGate.compl w).altDepthVal prev = w.depthVal prev := by
  unfold altDepthVal; rfl

@[simp, grind =] lemma altDepthVal_inf (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (UnboundedGate.inf s).altDepthVal prev = (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold altDepthVal; rfl

@[simp, grind =] lemma altDepthVal_sup (prev : Fin k → ℕ) (s : Finset (Wire α k)) :
    (UnboundedGate.sup s).altDepthVal prev = (s.sup fun w ↦ w.depthVal prev) + 1 := by
  unfold altDepthVal; rfl

/-- Monotonicity and upper bound comparing `altDepthVal` to `depthVal`. -/
lemma altDepthVal_le_depthVal {prev₁ prev₂ : Fin k → ℕ} (h : ∀ j, prev₁ j ≤ prev₂ j)
    (g : UnboundedGate α k) : g.altDepthVal prev₁ ≤ g.depthVal prev₂ := by
  cases g with
  | compl w =>
    simp only [altDepthVal_compl, depthVal_compl]
    cases w with
    | const _ => simp
    | input _ => simp
    | gate j => simp only [Wire.depthVal_gate]; exact le_trans (h j) (Nat.le_succ _)
  | inf s =>
    simp only [altDepthVal_inf, depthVal_inf]
    apply Nat.add_le_add_right
    apply Finset.sup_mono_fun
    intro w _
    cases w with
    | const _ => simp
    | input _ => simp
    | gate j => simp only [Wire.depthVal_gate]; exact h j
  | sup s =>
    simp only [altDepthVal_sup, depthVal_sup]
    apply Nat.add_le_add_right
    apply Finset.sup_mono_fun
    intro w _
    cases w with
    | const _ => simp
    | input _ => simp
    | gate j => simp only [Wire.depthVal_gate]; exact h j

end Operations

end UnboundedGate

/-! ### Unbounded-Fan-In Straight-Line Circuits -/

/-- A straight-line unbounded-fan-in Boolean circuit over input variable type $\alpha$. -/
@[ext]
structure UnboundedCircuit (α : Type*) where
  /-- Total number of internal gates. -/
  size : ℕ
  /-- Topologically ordered sequence of unbounded-fan-in gates. -/
  gates : (k : Fin size) → UnboundedGate α k.val
  /-- Terminal output wire drawn from constants, inputs, or any of the `size` gates. -/
  output : Wire α size

namespace UnboundedCircuit

section EvaluationAndDepth

variable {α B : Type*}

/-- `UnboundedCircuit α` has at least two distinct constant circuits (`false` vs. `true`). -/
instance instNontrivial : Nontrivial (UnboundedCircuit α) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, ⟨0, fun k ↦ Fin.elim0 k, .const true⟩,
    fun h ↦ by injection h with _ _ hout; cases hout⟩⟩

/-- Value computed at internal gate $k$ of an unbounded-fan-in circuit $C$. -/
def gateVal [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B) (k : Fin C.size) : B :=
  (C.gates k).evalVal v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `UnboundedCircuit.gateVal`. -/
lemma gateVal_eq [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B) (k : Fin C.size) :
    C.gateVal v k =
      (C.gates k).evalVal v
        (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateVal]

/-- Value carried by a stage-$k$ wire ($k \le C.\mathrm{size}$) in $C$. -/
def wireVal [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B) {k : ℕ} (hk : k ≤ C.size)
    (w : Wire α k) : B :=
  w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

lemma wireVal_def [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B) {k : ℕ}
    (hk : k ≤ C.size) (w : Wire α k) :
    C.wireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  unfold wireVal; rfl

@[simp, grind =] lemma wireVal_const_bool (C : UnboundedCircuit α) (v : α → Bool) {k : ℕ}
    (hk : k ≤ C.size) (b : Bool) : C.wireVal v hk (.const b) = b := by
  unfold wireVal; simp

@[simp, grind =] lemma wireVal_input [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B)
    {k : ℕ} (hk : k ≤ C.size) (x : α) : C.wireVal v hk (.input x) = v x := by
  unfold wireVal; simp

@[simp, grind =] lemma wireVal_gate [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B)
    {k : ℕ} (hk : k ≤ C.size) (j : Fin k) :
    C.wireVal v hk (.gate j) = C.gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := by
  unfold wireVal; simp

/-- Output value computed by an unbounded-fan-in circuit $C$ at valuation $v$. -/
def eval [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B) : B :=
  C.wireVal v le_rfl C.output

lemma eval_def [BooleanAlgebra B] (C : UnboundedCircuit α) (v : α → B) :
    C.eval v = C.wireVal v le_rfl C.output := by
  unfold eval; rfl

/-- An unbounded-fan-in circuit $C$ computes $f$ if $C.\mathrm{eval}(v) = f(v)$ for all $v$. -/
def Computes [BooleanAlgebra B] (C : UnboundedCircuit α) (f : (α → B) → B) : Prop :=
  ∀ v, C.eval v = f v

lemma computes_def [BooleanAlgebra B] (C : UnboundedCircuit α) (f : (α → B) → B) :
    C.Computes f = ∀ v, C.eval v = f v := by
  unfold Computes; rfl

@[simp, grind =] lemma computes_iff [BooleanAlgebra B] {C : UnboundedCircuit α}
    {f : (α → B) → B} : C.Computes f ↔ ∀ v, C.eval v = f v := by
  unfold Computes; rfl

/-- Combinational depth of internal gate $k$ in $C$. -/
def gateDepth (C : UnboundedCircuit α) (k : Fin C.size) : ℕ :=
  (C.gates k).depthVal (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `UnboundedCircuit.gateDepth`. -/
lemma gateDepth_eq (C : UnboundedCircuit α) (k : Fin C.size) :
    C.gateDepth k =
      (C.gates k).depthVal
        (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateDepth]

/-- Combinational depth of a stage-$k$ wire in $C$. -/
def wireDepth (C : UnboundedCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

lemma wireDepth_def (C : UnboundedCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireDepth hk w =
      w.depthVal (fun j : Fin k ↦ C.gateDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  unfold wireDepth; rfl

/-- Combinational depth of an unbounded-fan-in circuit $C$. -/
def depth (C : UnboundedCircuit α) : ℕ :=
  C.wireDepth le_rfl C.output

lemma depth_def (C : UnboundedCircuit α) : C.depth = C.wireDepth le_rfl C.output := by
  unfold depth; rfl

/-- Negation-free alternating depth of internal gate $k$ in $C$. -/
def gateAltDepth (C : UnboundedCircuit α) (k : Fin C.size) : ℕ :=
  (C.gates k).altDepthVal (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Unfolding equation for `UnboundedCircuit.gateAltDepth`. -/
lemma gateAltDepth_eq (C : UnboundedCircuit α) (k : Fin C.size) :
    C.gateAltDepth k =
      (C.gates k).altDepthVal
        (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [gateAltDepth]

/-- Negation-free alternating depth of a stage-$k$ wire in $C$. -/
def wireAltDepth (C : UnboundedCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : ℕ :=
  w.depthVal (fun j : Fin k ↦ C.gateAltDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

lemma wireAltDepth_def (C : UnboundedCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.wireAltDepth hk w =
      w.depthVal (fun j : Fin k ↦ C.gateAltDepth ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  unfold wireAltDepth; rfl

/-- Negation-free alternating depth of an unbounded-fan-in circuit $C$. -/
def altDepth (C : UnboundedCircuit α) : ℕ :=
  C.wireAltDepth le_rfl C.output

lemma altDepth_def (C : UnboundedCircuit α) : C.altDepth = C.wireAltDepth le_rfl C.output := by
  unfold altDepth; rfl

/-- Gate alternating depth never exceeds full combinational gate depth. -/
theorem gateAltDepth_le_gateDepth (C : UnboundedCircuit α) (k : Fin C.size) :
    C.gateAltDepth k ≤ C.gateDepth k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    rw [gateAltDepth_eq, gateDepth_eq]
    exact UnboundedGate.altDepthVal_le_depthVal
      (fun j ↦ ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl) (C.gates k)

/-- Circuit alternating depth is bounded above by full combinational depth (`altDepth ≤ depth`). -/
theorem altDepth_le_depth (C : UnboundedCircuit α) : C.altDepth ≤ C.depth := by
  rw [altDepth_def, depth_def, wireAltDepth_def, wireDepth_def]
  cases C.output with
  | const _ => simp
  | input _ => simp
  | gate j => simp only [Wire.depthVal_gate]; exact C.gateAltDepth_le_gateDepth j

end EvaluationAndDepth

end UnboundedCircuit

/-! ### Inclusion of Fan-In-2 Circuits into Unbounded-Fan-In Circuits -/

/-- Converts a fan-in-$2$ `Gate α k` into an `UnboundedGate α k`. -/
def Gate.toUnbounded {α : Type*} [DecidableEq α] {k : ℕ} : Gate α k → UnboundedGate α k
  | .compl w => .compl w
  | .inf w₁ w₂ => .inf {w₁, w₂}
  | .sup w₁ w₂ => .sup {w₁, w₂}

@[simp, grind =] lemma Gate.evalVal_toUnbounded {α B : Type*} [DecidableEq α] [BooleanAlgebra B]
    {k : ℕ} (v : α → B) (prev : Fin k → B) (g : Gate α k) :
    g.toUnbounded.evalVal v prev = g.evalVal v prev := by
  unfold Gate.toUnbounded
  cases g <;> simp

@[simp, grind =] lemma Gate.depthVal_toUnbounded {α : Type*} [DecidableEq α] {k : ℕ}
    (prev : Fin k → ℕ) (g : Gate α k) :
    g.toUnbounded.depthVal prev = g.depthVal prev := by
  unfold Gate.toUnbounded
  cases g <;> simp

/-- Embeds a fan-in-$2$ De Morgan circuit `C : Circuit α` into `UnboundedCircuit α` with identical
gate count, evaluation semantics, and combinational depth. -/
def Circuit.toUnbounded {α : Type*} [DecidableEq α] (C : Circuit α) :
    UnboundedCircuit α where
  size := C.size
  gates k := (C.gates k).toUnbounded
  output := C.output

@[simp, grind =] lemma Circuit.size_toUnbounded {α : Type*} [DecidableEq α] (C : Circuit α) :
    C.toUnbounded.size = C.size := by
  unfold Circuit.toUnbounded; rfl

@[simp] lemma Circuit.gates_toUnbounded {α : Type*} [DecidableEq α] (C : Circuit α)
    (k : Fin C.toUnbounded.size) :
    C.toUnbounded.gates k =
      (C.gates ⟨k.val, C.size_toUnbounded ▸ k.isLt⟩).toUnbounded := by
  unfold Circuit.toUnbounded; rfl

@[simp] lemma Circuit.output_toUnbounded {α : Type*} [DecidableEq α] (C : Circuit α) :
    C.toUnbounded.output = C.size_toUnbounded ▸ C.output := by
  unfold Circuit.toUnbounded; rfl

/-- Gate values of `C.toUnbounded` agree with gate values of `C`. -/
lemma Circuit.gateVal_toUnbounded {α B : Type*} [DecidableEq α] [BooleanAlgebra B]
    (C : Circuit α) (v : α → B) (k : Fin C.toUnbounded.size) :
    C.toUnbounded.gateVal v k = C.gateVal v ⟨k.val, C.size_toUnbounded ▸ k.isLt⟩ := by
  rw [UnboundedCircuit.gateVal_eq, Circuit.gateVal_eq, Circuit.gates_toUnbounded]
  have hprev :
      (fun j : Fin k.val ↦ C.toUnbounded.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
        (fun j : Fin k.val ↦ C.gateVal v
          ⟨j.val, Nat.lt_trans j.isLt (C.size_toUnbounded ▸ k.isLt)⟩) := by
    ext j
    exact C.gateVal_toUnbounded v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  rw [hprev]
  exact Gate.evalVal_toUnbounded v _ _
termination_by k.val

/-- Embedding a fan-in-$2$ circuit into `UnboundedCircuit` preserves `eval` on every valuation. -/
@[simp, grind =] theorem Circuit.eval_toUnbounded {α B : Type*} [DecidableEq α] [BooleanAlgebra B]
    (C : Circuit α) (v : α → B) :
    C.toUnbounded.eval v = C.eval v := by
  rw [UnboundedCircuit.eval_def, Circuit.eval_def, UnboundedCircuit.wireVal_def,
    Circuit.wireVal_def]
  have hprev :
      (fun j : Fin C.toUnbounded.size ↦ C.toUnbounded.gateVal v j) =
        fun j : Fin C.toUnbounded.size ↦ C.gateVal v ⟨j.val, C.size_toUnbounded ▸ j.isLt⟩ := by
    ext j; exact C.gateVal_toUnbounded v j
  rw [hprev]
  unfold Circuit.toUnbounded
  rfl

/-- Gate depths of `C.toUnbounded` agree with gate depths of `C`. -/
lemma Circuit.gateDepth_toUnbounded {α : Type*} [DecidableEq α] (C : Circuit α)
    (k : Fin C.toUnbounded.size) :
    C.toUnbounded.gateDepth k = C.gateDepth ⟨k.val, C.size_toUnbounded ▸ k.isLt⟩ := by
  rw [UnboundedCircuit.gateDepth_eq, Circuit.gateDepth_eq, Circuit.gates_toUnbounded]
  have hprev :
      (fun j : Fin k.val ↦ C.toUnbounded.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
        (fun j : Fin k.val ↦ C.gateDepth
          ⟨j.val, Nat.lt_trans j.isLt (C.size_toUnbounded ▸ k.isLt)⟩) := by
    ext j
    exact C.gateDepth_toUnbounded ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  rw [hprev]
  exact Gate.depthVal_toUnbounded _ _
termination_by k.val

/-- Embedding a fan-in-$2$ circuit into `UnboundedCircuit` preserves combinational `depth`. -/
@[simp, grind =] theorem Circuit.depth_toUnbounded {α : Type*} [DecidableEq α] (C : Circuit α) :
    C.toUnbounded.depth = C.depth := by
  rw [UnboundedCircuit.depth_def, Circuit.depth_def, UnboundedCircuit.wireDepth_def,
    Circuit.wireDepth_def]
  have hprev :
      (fun j : Fin C.toUnbounded.size ↦ C.toUnbounded.gateDepth j) =
        fun j : Fin C.toUnbounded.size ↦ C.gateDepth ⟨j.val, C.size_toUnbounded ▸ j.isLt⟩ := by
    ext j; exact C.gateDepth_toUnbounded j
  rw [hprev]
  unfold Circuit.toUnbounded
  rfl

/-! ### Non-Uniform Complexity Classes $\mathsf{AC}^0$ and $\mathsf{NC}^1$ -/

/-- A Boolean function family $F : (n : \mathbb{N}) \to (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$ lies in non-uniform $\mathsf{AC}^0$ if there exist constants $d, C, k \in \mathbb{N}$
such that for every $n \in \mathbb{N}$, $F_n$ is computed by an `UnboundedCircuit (Fin n)` of
combinational depth at most $d$ and gate size at most $C \cdot (n + 1)^k$. -/
def InAC0 (F : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d C k : ℕ, ∀ n : ℕ, ∃ c : UnboundedCircuit (Fin n),
    c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n)

lemma inAC0_def (F : (n : ℕ) → (Fin n → Bool) → Bool) :
    InAC0 F = ∃ d C k : ℕ, ∀ n : ℕ, ∃ c : UnboundedCircuit (Fin n),
      c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by
  unfold InAC0; rfl

@[simp, grind =] lemma inAC0_iff {F : (n : ℕ) → (Fin n → Bool) → Bool} :
    InAC0 F ↔ ∃ d C k : ℕ, ∀ n : ℕ, ∃ c : UnboundedCircuit (Fin n),
      c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by
  unfold InAC0; rfl

/-- A Boolean function family $F : (n : \mathbb{N}) \to (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$ lies in non-uniform $\mathsf{NC}^1$ if there exist constants $c_d, C, k \in
\mathbb{N}$ such that for every $n \in \mathbb{N}$, $F_n$ is computed by a fan-in-$2$ De Morgan
`Circuit (Fin n)` of depth at most $c_d \cdot (\lceil \log_2(\max(n, 1)) \rceil + 1)$ and gate size
at most $C \cdot (n + 1)^k$. -/
def InNC1 (F : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ cd C k : ℕ, ∀ n : ℕ, ∃ c : Circuit (Fin n),
    c.depth ≤ cd * (Nat.clog 2 (max n 1) + 1) ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n)

lemma inNC1_def (F : (n : ℕ) → (Fin n → Bool) → Bool) :
    InNC1 F = ∃ cd C k : ℕ, ∀ n : ℕ, ∃ c : Circuit (Fin n),
      c.depth ≤ cd * (Nat.clog 2 (max n 1) + 1) ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by
  unfold InNC1; rfl

@[simp, grind =] lemma inNC1_iff {F : (n : ℕ) → (Fin n → Bool) → Bool} :
    InNC1 F ↔ ∃ cd C k : ℕ, ∀ n : ℕ, ∃ c : Circuit (Fin n),
      c.depth ≤ cd * (Nat.clog 2 (max n 1) + 1) ∧ c.size ≤ C * (n + 1) ^ k ∧ c.Computes (F n) := by
  unfold InNC1; rfl

/-- Every constant Boolean function family lies in non-uniform $\mathsf{AC}^0$. -/
theorem inAC0_const (b : Bool) : InAC0 (fun _ _ ↦ b) :=
  ⟨0, 1, 0, fun _ ↦ ⟨⟨0, fun k ↦ Fin.elim0 k, .const b⟩,
    by simp [UnboundedCircuit.depth_def, UnboundedCircuit.wireDepth_def],
    by simp, fun _ ↦ by simp [UnboundedCircuit.eval_def]⟩⟩

/-! ### Balanced Binary XOR Tree Placing Parity in $\mathsf{NC}^1$ -/

/-- Binary exclusive-or combinator `(C₁ ⊔ C₂) ⊓ (C₁ ⊓ C₂)ᶜ` on fan-in-$2$ circuits. -/
def Circuit.xor {α : Type*} (C₁ C₂ : Circuit α) : Circuit α :=
  (C₁.sup C₂).inf ((C₁.inf C₂).compl)

@[simp] lemma Circuit.eval_xor {α : Type*} (C₁ C₂ : Circuit α) (v : α → Bool) :
    (C₁.xor C₂).eval v = bne (C₁.eval v) (C₂.eval v) := by
  unfold Circuit.xor
  simp only [Circuit.eval_inf, Circuit.eval_sup, Circuit.eval_compl,
    Bool.sup_eq_bor, Bool.inf_eq_band, Bool.compl_eq_bnot]
  cases C₁.eval v <;> cases C₂.eval v <;> rfl

/-- Combinational depth of `Circuit.xor C₁ C₂` adds at most $3$ above `max C₁.depth C₂.depth`. -/
lemma Circuit.depth_xor_le {α : Type*} (C₁ C₂ : Circuit α) :
    (C₁.xor C₂).depth ≤ max C₁.depth C₂.depth + 3 := by
  unfold Circuit.xor
  simp only [Circuit.depth_inf, Circuit.depth_sup, Circuit.depth_compl]
  omega

/-- Gate count of `Circuit.xor C₁ C₂` equals `2 * (C₁.size + C₂.size) + 4`. -/
lemma Circuit.size_xor {α : Type*} (C₁ C₂ : Circuit α) :
    (C₁.xor C₂).size = 2 * (C₁.size + C₂.size) + 4 := by
  unfold Circuit.xor
  simp only [Circuit.size_inf, Circuit.size_sup, Circuit.size_compl]
  omega

private def parityRangeCircuit (n : ℕ) : (start len : ℕ) → start + len ≤ n → Circuit (Fin n)
  | _, 0, _ => Circuit.const false
  | s, 1, h => Circuit.var ⟨s, by omega⟩
  | s, m + 2, h =>
    let half := (m + 2) / 2
    have h₁ : s + half ≤ n := by omega
    have h₂ : (s + half) + ((m + 2) - half) ≤ n := by omega
    (parityRangeCircuit n s half h₁).xor (parityRangeCircuit n (s + half) ((m + 2) - half) h₂)
termination_by _ len _ => len

private lemma foldl_bne_init {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x ↦ bne acc (f x)) init =
      bne init (l.foldl (fun acc x ↦ bne acc (f x)) false) := by
  induction l generalizing init with
  | nil => cases init <;> rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [ih (bne init (f a)), ih (bne false (f a))]
    cases init <;> cases f a <;> cases tl.foldl (fun acc x ↦ bne acc (f x)) false <;> rfl

private lemma eval_parityRangeCircuit (n : ℕ) :
    ∀ (s len : ℕ) (h : s + len ≤ n) (v : Fin n → Bool),
      (parityRangeCircuit n s len h).eval v =
        (List.finRange len).foldl (fun acc (i : Fin len) ↦ bne acc (v ⟨s + i.val, by omega⟩)) false
  | s, 0, h, v => by simp [parityRangeCircuit]
  | s, 1, h, v => by
    simp only [parityRangeCircuit, Circuit.eval_var, List.finRange_succ, List.finRange_zero,
      List.map_nil, List.foldl_cons, List.foldl_nil, Fin.val_zero, Nat.add_zero]
    cases v ⟨s, by omega⟩ <;> rfl
  | s, m + 2, h, v => by
    have hhalf_lt : (m + 2) / 2 < m + 2 := by omega
    have hrem_lt : (m + 2) - (m + 2) / 2 < m + 2 := by omega
    rw [parityRangeCircuit, Circuit.eval_xor,
      eval_parityRangeCircuit n s ((m + 2) / 2) (by omega) v,
      eval_parityRangeCircuit n (s + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (by omega) v]
    let g : ℕ → Bool := fun k ↦ if hk : s + k < n then v ⟨s + k, hk⟩ else false
    have hL :
        (List.finRange ((m + 2) / 2)).foldl
          (fun acc (i : Fin ((m + 2) / 2)) ↦ bne acc (v ⟨s + i.val, by omega⟩)) false =
        (List.range ((m + 2) / 2)).foldl (fun acc k ↦ bne acc (g k)) false := by
      rw [← List.map_coe_finRange_eq_range, List.foldl_map]
      apply List.foldl_ext
      intro acc i _
      have hi : s + i.val < n := by omega
      simp [g, hi]
    have hR :
        (List.finRange ((m + 2) - (m + 2) / 2)).foldl
          (fun acc (i : Fin ((m + 2) - (m + 2) / 2)) ↦
            bne acc (v ⟨s + (m + 2) / 2 + i.val, by omega⟩)) false =
        (List.range ((m + 2) - (m + 2) / 2)).foldl
          (fun acc k ↦ bne acc (g ((m + 2) / 2 + k))) false := by
      rw [← List.map_coe_finRange_eq_range, List.foldl_map]
      apply List.foldl_ext
      intro acc i _
      have hi : s + ((m + 2) / 2 + i.val) < n := by omega
      have hval : v ⟨s + (m + 2) / 2 + i.val, by omega⟩ = g ((m + 2) / 2 + i.val) := by
        simp only [g, hi, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      rw [hval]
    have hM :
        (List.finRange (m + 2)).foldl
          (fun acc (i : Fin (m + 2)) ↦ bne acc (v ⟨s + i.val, by omega⟩)) false =
        (List.range (m + 2)).foldl (fun acc k ↦ bne acc (g k)) false := by
      rw [← List.map_coe_finRange_eq_range, List.foldl_map]
      apply List.foldl_ext
      intro acc i _
      have hi : s + i.val < n := by omega
      simp [g, hi]
    rw [hL, hR, hM]
    have hsplit : m + 2 = (m + 2) / 2 + ((m + 2) - (m + 2) / 2) := by omega
    conv_rhs => rw [hsplit, List.range_add, List.foldl_append, List.foldl_map]
    exact (foldl_bne_init (fun k ↦ g ((m + 2) / 2 + k)) _ _).symm
termination_by _ len _ _ => len

private lemma depth_parityRangeCircuit_le (n : ℕ) :
    ∀ (s len : ℕ) (h : s + len ≤ n),
      (parityRangeCircuit n s len h).depth ≤ 3 * Nat.clog 2 (max len 1)
  | s, 0, h => by simp [parityRangeCircuit]
  | s, 1, h => by simp [parityRangeCircuit]
  | s, m + 2, h => by
    have hhalf_lt : (m + 2) / 2 < m + 2 := by omega
    have hrem_lt : (m + 2) - (m + 2) / 2 < m + 2 := by omega
    rw [parityRangeCircuit]
    refine le_trans (Circuit.depth_xor_le _ _) ?_
    have ih₁ := depth_parityRangeCircuit_le n s ((m + 2) / 2) (by omega)
    have ih₂ := depth_parityRangeCircuit_le n (s + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (by omega)
    have hhalf_le_rem : max ((m + 2) / 2) 1 ≤ max ((m + 2) - (m + 2) / 2) 1 := by omega
    have hclog_mono :
        Nat.clog 2 (max ((m + 2) / 2) 1) ≤ Nat.clog 2 (max ((m + 2) - (m + 2) / 2) 1) :=
      Nat.clog_mono_right 2 hhalf_le_rem
    have hmax_rem : max ((m + 2) - (m + 2) / 2) 1 = (m + 2 + 2 - 1) / 2 := by omega
    have hclog_step : Nat.clog 2 (m + 2) = Nat.clog 2 ((m + 2 + 2 - 1) / 2) + 1 :=
      Nat.clog_of_two_le (by omega) (by omega)
    have hmax_top : max (m + 2) 1 = m + 2 := by omega
    rw [hmax_top, hclog_step, ← hmax_rem]
    have hmax_le : max (parityRangeCircuit n s ((m + 2) / 2) (by omega)).depth
        (parityRangeCircuit n (s + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (by omega)).depth ≤
        3 * Nat.clog 2 (max ((m + 2) - (m + 2) / 2) 1) :=
      Nat.max_le.mpr ⟨le_trans ih₁ (by omega), ih₂⟩
    omega
termination_by _ len _ => len

private lemma size_parityRangeCircuit_le (n : ℕ) :
    ∀ (s len : ℕ) (h : s + len ≤ n),
      (parityRangeCircuit n s len h).size + 4 ≤ 4 * (max len 1) ^ 2
  | s, 0, h => by simp [parityRangeCircuit]
  | s, 1, h => by simp [parityRangeCircuit]
  | s, m + 2, h => by
    have hhalf_lt : (m + 2) / 2 < m + 2 := by omega
    have hrem_lt : (m + 2) - (m + 2) / 2 < m + 2 := by omega
    rw [parityRangeCircuit, Circuit.size_xor]
    have ih₁ := size_parityRangeCircuit_le n s ((m + 2) / 2) (by omega)
    have ih₂ := size_parityRangeCircuit_le n (s + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (by omega)
    have hmax₁ : max ((m + 2) / 2) 1 = (m + 2) / 2 := by omega
    have hmax₂ : max ((m + 2) - (m + 2) / 2) 1 = (m + 2) - (m + 2) / 2 := by omega
    have hmax_top : max (m + 2) 1 = m + 2 := by omega
    rw [hmax₁] at ih₁
    rw [hmax₂] at ih₂
    rw [hmax_top]
    have hquad : 2 * (((m + 2) / 2) ^ 2 + ((m + 2) - (m + 2) / 2) ^ 2) ≤ (m + 2) ^ 2 + 1 := by
      have hsum : (m + 2) / 2 + ((m + 2) - (m + 2) / 2) = m + 2 := by omega
      have hdiff : (m + 2) - (m + 2) / 2 ≤ (m + 2) / 2 + 1 := by omega
      have hle : (m + 2) / 2 ≤ (m + 2) - (m + 2) / 2 := by omega
      nlinarith
    have hlin :
        2 * ((parityRangeCircuit n s ((m + 2) / 2) (by omega)).size +
          (parityRangeCircuit n (s + (m + 2) / 2) ((m + 2) - (m + 2) / 2) (by omega)).size) +
          4 + 4 + 8 ≤
        8 * (((m + 2) / 2) ^ 2 + ((m + 2) - (m + 2) / 2) ^ 2) := by
      linarith
    linarith
termination_by _ len _ => len

/-- Balanced binary exclusive-or fan-in-$2$ De Morgan circuit on $n$ Boolean inputs computing
`BooleanFunction.parity`. -/
def parityCircuit (n : ℕ) : Circuit (Fin n) :=
  parityRangeCircuit n 0 n (by omega)

private lemma foldl_finRange_eq_parity :
    ∀ (n : ℕ) (v : Fin n → Bool),
      (List.finRange n).foldl (fun acc (i : Fin n) ↦ bne acc (v i)) false =
        BooleanFunction.parity v
  | 0, v => by
    rw [BooleanFunction.parity_def, BooleanFunction.boolSupport_def]
    simp
  | m + 1, v => by
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    rw [foldl_finRange_eq_parity m (fun i ↦ v i.castSucc)]
    have hcard :
        (BooleanFunction.boolSupport v).card =
          (BooleanFunction.boolSupport (fun i : Fin m ↦ v i.castSucc)).card +
            (if v (Fin.last m) = true then 1 else 0) := by
      rw [BooleanFunction.boolSupport_def, BooleanFunction.boolSupport_def]
      rw [Fin.univ_castSuccEmb, Finset.filter_cons]
      split_ifs with hlast
      · rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
        rfl
      · rw [Finset.filter_map, Finset.card_map]
        rfl
    rw [BooleanFunction.parity_def, BooleanFunction.parity_def, hcard]
    rcases Nat.mod_two_eq_zero_or_one
      (BooleanFunction.boolSupport (fun i : Fin m ↦ v i.castSucc)).card with hpar | hpar <;>
    cases v (Fin.last m) <;> simp [hpar] <;> omega

/-- `parityCircuit n` computes `BooleanFunction.parity` on `Fin n → Bool`. -/
theorem computes_parityCircuit (n : ℕ) :
    (parityCircuit n).Computes (BooleanFunction.parity (ι := Fin n)) := by
  rw [Circuit.computes_iff]
  intro v
  unfold parityCircuit
  rw [eval_parityRangeCircuit]
  have hcongr :
      (List.finRange n).foldl (fun acc (i : Fin n) ↦ bne acc (v ⟨0 + i.val, by omega⟩)) false =
        (List.finRange n).foldl (fun acc (i : Fin n) ↦ bne acc (v i)) false := by
    apply List.foldl_ext
    intro acc i _
    have hi : (⟨0 + i.val, by omega⟩ : Fin n) = i := by ext; simp
    rw [hi]
  rw [hcongr, foldl_finRange_eq_parity]

/-- `parityCircuit n` has logarithmic combinational depth
$\le 3 \lceil \log_2(\max(n, 1)) \rceil$. -/
theorem depth_parityCircuit_le (n : ℕ) :
    (parityCircuit n).depth ≤ 3 * Nat.clog 2 (max n 1) := by
  unfold parityCircuit
  exact depth_parityRangeCircuit_le n 0 n (by omega)

/-- `parityCircuit n` has quadratic gate size $\le 4 (n + 1)^2$. -/
theorem size_parityCircuit_le (n : ℕ) :
    (parityCircuit n).size ≤ 4 * (n + 1) ^ 2 := by
  unfold parityCircuit
  have h := size_parityRangeCircuit_le n 0 n (by omega)
  have hmax : max n 1 ≤ n + 1 := by omega
  have hpow : (max n 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hmax 2
  nlinarith

/-- Global Boolean parity `fun n ↦ BooleanFunction.parity` lies in non-uniform $\mathsf{NC}^1$. -/
theorem parity_in_nc1 : InNC1 (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
  rw [inNC1_iff]
  refine ⟨3, 4, 2, fun n ↦ ⟨parityCircuit n, ?_, size_parityCircuit_le n,
    computes_parityCircuit n⟩⟩
  exact le_trans (depth_parityCircuit_le n) (by omega)

end BooleanCircuit
