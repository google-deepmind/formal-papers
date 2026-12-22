module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Defs.Combinators
public import PaperLib.Computability.Circuit.Monotone

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Multi-Output Straight-Line De Morgan Boolean Circuits and Shared-Gate Composition

This module develops multi-output straight-line De Morgan circuits over arbitrary input and output
index types and arbitrary Boolean algebras (under standard Lean axioms):

- Stage-indexed wire and gate substitution (`Wire.subst`, `Gate.subst`) replacing input variables of
  a downstream stage-$k$ wire or gate by stage-$s_1$ wires of an upstream circuit while shifting
  internal gate references by $s_1$, together with Boolean-algebra evaluation compatibility
  (`Wire.evalVal_subst`, `Gate.evalVal_subst`).
- Multi-output straight-line De Morgan circuits (`MultiCircuit α β`), sharing a single acyclic gate
  array `base : Circuit α` across a family of output wires `outputs : β → Wire α base.size`, with
  coordinate projection to single-output circuits (`MultiCircuit.toCircuit`), semantic computation
  (`MultiCircuit.Computes`), zero-gate wire maps and relabelings (`MultiCircuit.ofWireMap`,
  `MultiCircuit.id`, `MultiCircuit.relabel`, `MultiCircuit.constBool`, `MultiCircuit.mapInput`,
  `MultiCircuit.mapOutput`), single-output and indexed-family bundling (`MultiCircuit.ofCircuit`,
  `MultiCircuit.finTuple`, `MultiCircuit.ofCircuitFamily`), sequential shared-gate composition
  (`MultiCircuit.comp`), and parallel disjoint-sum pairing (`MultiCircuit.pair`).
- Multi-output gate-complexity bounds (`HasMultiCircuitSize`) with additive sequential composition
  (`HasMultiCircuitSize.comp`), parallel pairing (`HasMultiCircuitSize.pair`,
  `HasMultiCircuitSize.prod_equiv`), indexed product synthesis without decidable equality
  (`HasMultiCircuitSize.pi_fun`, `HasMultiCircuitSize.pi_single`), bounded state-transition folding
  (`HasMultiCircuitSize.foldl`), shared-condition vector multiplexing
  (`HasMultiCircuitSize.mux_bool`), finite disjunction over `Finset` without decidable equality
  (`hasCircuitSize_finset_sup`, `hasCircuitSize_finset_any`), and size-$0$ separation witnesses
  (`not_hasMultiCircuitSize_not_zero`, `exists_hasMultiCircuitSize_and_not_hasMultiCircuitSize`).
- Explicit finite conjunction and disjunction trees (`listAndCircuit`, `listOrCircuit`,
  `bigAndCircuit`, `bigOrCircuit`) and $O(m^2)$-gate dynamic-programming Hamming-weight threshold
  circuits (`atLeastStepCircuit`, `atLeastTable`, `atLeastCircuit`).

## Main declarations

- `BooleanCircuit.Wire.subst`, `BooleanCircuit.Wire.evalVal_subst`, `BooleanCircuit.Gate.subst`,
  `BooleanCircuit.Gate.evalVal_subst`: stage-indexed wire and gate substitution and evaluation.
- `BooleanCircuit.MultiCircuit`, `BooleanCircuit.MultiCircuit.size`,
  `BooleanCircuit.MultiCircuit.eval`, `BooleanCircuit.MultiCircuit.Computes`,
  `BooleanCircuit.MultiCircuit.toCircuit`: multi-output De Morgan circuits, shared gate count,
  Boolean-algebra evaluation, and coordinate extraction.
- `BooleanCircuit.MultiCircuit.ofWireMap`, `BooleanCircuit.MultiCircuit.id`,
  `BooleanCircuit.MultiCircuit.relabel`, `BooleanCircuit.MultiCircuit.constBool`,
  `BooleanCircuit.MultiCircuit.mapInput`, `BooleanCircuit.MultiCircuit.mapOutput`,
  `BooleanCircuit.MultiCircuit.ofCircuit`, `BooleanCircuit.MultiCircuit.comp`,
  `BooleanCircuit.MultiCircuit.pair`, `BooleanCircuit.MultiCircuit.finTuple`,
  `BooleanCircuit.MultiCircuit.ofCircuitFamily`: primitive constructors, relabelings, sequential
  composition, parallel pairing, and `Fin`-indexed bundling of multi-output circuits.
- `BooleanCircuit.HasMultiCircuitSize`,
  `BooleanCircuit.hasMultiCircuitSize_unit_iff_hasCircuitSize`,
  `BooleanCircuit.HasMultiCircuitSize.comp`, `BooleanCircuit.HasMultiCircuitSize.pair`,
  `BooleanCircuit.HasMultiCircuitSize.prod_equiv`, `BooleanCircuit.HasMultiCircuitSize.pi_fun`,
  `BooleanCircuit.HasMultiCircuitSize.pi_single`, `BooleanCircuit.HasMultiCircuitSize.foldl`,
  `BooleanCircuit.HasMultiCircuitSize.mux_bool`: size-bounded multi-output realizability and
  modular circuit synthesis combinators.
- `BooleanCircuit.hasCircuitSize_finset_sup`, `BooleanCircuit.hasCircuitSize_finset_any`,
  `BooleanCircuit.not_hasMultiCircuitSize_not_zero`,
  `BooleanCircuit.exists_hasMultiCircuitSize_and_not_hasMultiCircuitSize`: finite `Finset`
  disjunction bounds and size-$0$ negation separation.
- `BooleanCircuit.listAndCircuit`, `BooleanCircuit.listOrCircuit`,
  `BooleanCircuit.bigAndCircuit`, `BooleanCircuit.bigOrCircuit`,
  `BooleanCircuit.atLeastStepCircuit`, `BooleanCircuit.atLeastTable`,
  `BooleanCircuit.atLeastCircuit`: finite conjunction/disjunction trees and $O(m^2)$-gate
  dynamic-programming threshold circuits.

## References

- J. E. Savage, *Models of Computation: Exploring the Power of Computing*, Addison-Wesley, 1998,
  Chapter 2, ISBN 0-201-89539-0.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley-Teubner, 1987, Chapter 1,
  ISBN 0-471-91555-6.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  doi:10.1007/978-3-642-24508-4, ISBN 978-3-642-24507-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
* Keller Blackwell, Mary Wootters, *A Note on the Permuted Puzzles Toy Conjecture*,
  arXiv:2108.07885 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanCircuit

/-! ### Stage-Indexed Wire and Gate Substitution -/

/-- Substitutes each input variable $x \in \beta$ of a stage-$k$ wire by a stage-$s_1$ wire
$\sigma(x) \in \mathrm{Wire}\,\alpha\,s_1$ and shifts internal gate references upward by $s_1$,
producing a wire at stage $s_1 + k$. -/
def Wire.subst {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) : Wire β k → Wire α (s₁ + k)
  | .const b => .const b
  | .input x => (σ x).castLE (Nat.le_add_right s₁ k)
  | .gate j => .gate ⟨s₁ + j.val, Nat.add_lt_add_left j.isLt s₁⟩

/-- Definitional unfolding of `Wire.subst`. -/
lemma Wire.subst_def {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) (w : Wire β k) :
    w.subst σ =
      match w with
      | .const b => .const b
      | .input x => (σ x).castLE (Nat.le_add_right s₁ k)
      | .gate j => .gate ⟨s₁ + j.val, Nat.add_lt_add_left j.isLt s₁⟩ := by rfl

/-- `Wire.subst` fixes Boolean constant wires. -/
@[simp, grind =] lemma Wire.subst_const {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) (b : Bool) :
    (Wire.const b : Wire β k).subst σ = .const b := by rfl

/-- `Wire.subst` replaces an input wire `.input x` by `(σ x).castLE (Nat.le_add_right s₁ k)`. -/
@[simp, grind =] lemma Wire.subst_input {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) (x : β) :
    (Wire.input x : Wire β k).subst σ = (σ x).castLE (Nat.le_add_right s₁ k) := by rfl

/-- `Wire.subst` shifts an internal gate wire `.gate j` to index $s_1 + j$. -/
@[simp, grind =] lemma Wire.subst_gate {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) (j : Fin k) :
    (Wire.gate j : Wire β k).subst σ = .gate ⟨s₁ + j.val, Nat.add_lt_add_left j.isLt s₁⟩ := by rfl

/-- Evaluating a substituted wire `w.subst σ` against combined stage-$(s_1 + k)$ gate values
`g₁₂` agreeing with `g₁` below $s_1$ and with `g₂` at shifted indices $s_1 + j$ equals evaluating
`w` at the induced input valuation `fun x ↦ (σ x).evalVal v g₁` and gate values `g₂`. -/
lemma Wire.evalVal_subst {α β B : Type*} [BooleanAlgebra B] {s₁ k : ℕ}
    (σ : β → Wire α s₁) (v : α → B) (g₁ : Fin s₁ → B) (g₂ : Fin k → B) (g₁₂ : Fin (s₁ + k) → B)
    (hg₁ : ∀ i : Fin s₁, g₁₂ (i.castLE (Nat.le_add_right s₁ k)) = g₁ i)
    (hg₂ : ∀ j : Fin k, g₁₂ ⟨s₁ + j.val, Nat.add_lt_add_left j.isLt s₁⟩ = g₂ j)
    (w : Wire β k) :
    (w.subst σ).evalVal v g₁₂ = w.evalVal (fun x ↦ (σ x).evalVal v g₁) g₂ := by
  cases w with
  | const b => cases b <;> rfl
  | input x =>
    simp only [subst_input, evalVal_castLE, evalVal_input]
    congr 1; ext i; exact hg₁ i
  | gate j =>
    simp only [subst_gate, evalVal_gate]
    exact hg₂ j

/-- Substitutes each operand wire of a stage-$k$ De Morgan gate along $\sigma : \beta \to
\mathrm{Wire}\,\alpha\,s_1$, producing a gate at stage $s_1 + k$. -/
def Gate.subst {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) : Gate β k → Gate α (s₁ + k)
  | .compl w => .compl (w.subst σ)
  | .inf w₁ w₂ => .inf (w₁.subst σ) (w₂.subst σ)
  | .sup w₁ w₂ => .sup (w₁.subst σ) (w₂.subst σ)

/-- Definitional unfolding of `Gate.subst`. -/
lemma Gate.subst_def {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁) (g : Gate β k) :
    g.subst σ =
      match g with
      | .compl w => .compl (w.subst σ)
      | .inf w₁ w₂ => .inf (w₁.subst σ) (w₂.subst σ)
      | .sup w₁ w₂ => .sup (w₁.subst σ) (w₂.subst σ) := by rfl

/-- `Gate.subst` distributes over `Gate.compl`. -/
@[simp, grind =] lemma Gate.subst_compl {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁)
    (w : Wire β k) : (Gate.compl w).subst σ = .compl (w.subst σ) := by rfl

/-- `Gate.subst` distributes over `Gate.inf`. -/
@[simp, grind =] lemma Gate.subst_inf {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁)
    (w₁ w₂ : Wire β k) : (Gate.inf w₁ w₂).subst σ = .inf (w₁.subst σ) (w₂.subst σ) := by rfl

/-- `Gate.subst` distributes over `Gate.sup`. -/
@[simp, grind =] lemma Gate.subst_sup {α β : Type*} {s₁ k : ℕ} (σ : β → Wire α s₁)
    (w₁ w₂ : Wire β k) : (Gate.sup w₁ w₂).subst σ = .sup (w₁.subst σ) (w₂.subst σ) := by rfl

/-- Evaluating a substituted gate `g.subst σ` against combined stage-$(s_1 + k)$ gate values
`g₁₂` agreeing with `g₁` below $s_1$ and with `g₂` at shifted indices $s_1 + j$ equals evaluating
`g` at the induced input valuation `fun x ↦ (σ x).evalVal v g₁` and gate values `g₂`. -/
lemma Gate.evalVal_subst {α β B : Type*} [BooleanAlgebra B] {s₁ k : ℕ}
    (σ : β → Wire α s₁) (v : α → B) (g₁ : Fin s₁ → B) (g₂ : Fin k → B) (g₁₂ : Fin (s₁ + k) → B)
    (hg₁ : ∀ i : Fin s₁, g₁₂ (i.castLE (Nat.le_add_right s₁ k)) = g₁ i)
    (hg₂ : ∀ j : Fin k, g₁₂ ⟨s₁ + j.val, Nat.add_lt_add_left j.isLt s₁⟩ = g₂ j)
    (g : Gate β k) :
    (g.subst σ).evalVal v g₁₂ = g.evalVal (fun x ↦ (σ x).evalVal v g₁) g₂ := by
  cases g with
  | compl w =>
    simp only [subst_compl, evalVal_compl, Wire.evalVal_subst σ v g₁ g₂ g₁₂ hg₁ hg₂]
  | inf w₁ w₂ =>
    simp only [subst_inf, evalVal_inf, Wire.evalVal_subst σ v g₁ g₂ g₁₂ hg₁ hg₂]
  | sup w₁ w₂ =>
    simp only [subst_sup, evalVal_sup, Wire.evalVal_subst σ v g₁ g₂ g₁₂ hg₁ hg₂]

/-! ### Multi-Output Straight-Line De Morgan Circuits -/

/-- A multi-output straight-line De Morgan Boolean circuit with input variable type $\alpha$ and
output index type $\beta$, sharing a single acyclic gate sequence `base : Circuit α` across an
indexed family of terminal output wires `outputs : β → Wire α base.size`. -/
structure MultiCircuit (α β : Type*) where
  /-- Underlying shared straight-line circuit supplying internal gates. -/
  base : Circuit α
  /-- Family of terminal output wires at stage `base.size` indexed by $\beta$. -/
  outputs : β → Wire α base.size

namespace MultiCircuit

/-- Every `MultiCircuit α β` type is inhabited by the zero-gate all-false circuit. -/
instance instInhabited {α β : Type*} : Inhabited (MultiCircuit α β) :=
  ⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, fun _ ↦ .const false⟩⟩

/-- Over any input type $\alpha$ and output type $\beta$, `MultiCircuit α β` is nontrivial. -/
instance instNontrivial {α β : Type*} : Nontrivial (MultiCircuit α β) :=
  ⟨⟨⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, fun _ ↦ .const false⟩,
    ⟨⟨1, fun _ ↦ .compl (.const false), .const false⟩, fun _ ↦ .const false⟩,
    fun h ↦ Nat.zero_ne_one (congrArg (fun C : MultiCircuit α β ↦ C.base.size) h)⟩⟩

/-- Total number of shared internal De Morgan gates in a multi-output circuit `C`. -/
def size {α β : Type*} (C : MultiCircuit α β) : ℕ := C.base.size

/-- Definitional unfolding of `MultiCircuit.size`. -/
lemma size_def {α β : Type*} (C : MultiCircuit α β) : C.size = C.base.size := by rfl

/-- Identification of `C.base.size` with `C.size`. -/
lemma base_size {α β : Type*} (C : MultiCircuit α β) : C.base.size = C.size := by rfl

/-- Gate count of an explicit `MultiCircuit.mk base outputs` bundle. -/
@[simp, grind =] lemma size_mk {α β : Type*} (base : Circuit α) (outputs : β → Wire α base.size) :
    (MultiCircuit.mk base outputs).size = base.size := by rfl

/-- Evaluates a multi-output circuit `C : MultiCircuit α β` in Boolean algebra $B$ at input
valuation $v : \alpha \to B$, returning the output vector `β → B`. -/
def eval {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β) (v : α → B) (y : β) : B :=
  C.base.wireVal v le_rfl (C.outputs y)

/-- Definitional unfolding of `MultiCircuit.eval`. -/
lemma eval_def {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β) (v : α → B) (y : β) :
    C.eval v y = C.base.wireVal v le_rfl (C.outputs y) := by rfl

/-- Evaluation of an explicit `MultiCircuit.mk base outputs` bundle at coordinate `y`. -/
@[simp, grind =] lemma eval_mk {α β B : Type*} [BooleanAlgebra B] (base : Circuit α)
    (outputs : β → Wire α base.size) (v : α → B) (y : β) :
    (MultiCircuit.mk base outputs).eval v y = base.wireVal v le_rfl (outputs y) := by rfl

/-- Pointwise congruence of `MultiCircuit.eval` with respect to input valuations. -/
lemma eval_congr {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β) {v₁ v₂ : α → B}
    (hv : ∀ a, v₁ a = v₂ a) : C.eval v₁ = C.eval v₂ := by
  rw [funext hv]

/-- A multi-output circuit $C$ computes $f : (\alpha \to B) \to (\beta \to B)$ if
`C.eval v = f v` for every $v$. -/
@[expose] def Computes {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β)
    (f : (α → B) → (β → B)) : Prop :=
  ∀ v, C.eval v = f v

/-- Definitional unfolding of `MultiCircuit.Computes`. -/
lemma computes_def {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β)
    (f : (α → B) → (β → B)) :
    C.Computes f = (∀ v, C.eval v = f v) := by rfl

/-- Equivalence unfolding `MultiCircuit.Computes`. -/
lemma computes_iff {α β B : Type*} [BooleanAlgebra B] {C : MultiCircuit α β}
    {f : (α → B) → (β → B)} : C.Computes f ↔ ∀ v, C.eval v = f v := Iff.rfl

/-- Extracts the single-output `Circuit α` computing output coordinate $y \in \beta$ of `C`. -/
def toCircuit {α β : Type*} (C : MultiCircuit α β) (y : β) : Circuit α :=
  ⟨C.base.size, C.base.gates, C.outputs y⟩

/-- Definitional unfolding of `MultiCircuit.toCircuit`. -/
lemma toCircuit_def {α β : Type*} (C : MultiCircuit α β) (y : β) :
    C.toCircuit y = ⟨C.base.size, C.base.gates, C.outputs y⟩ := by rfl

/-- Extracting coordinate $y$ via `MultiCircuit.toCircuit` preserves gate count `C.size`. -/
@[simp, grind =] lemma size_toCircuit {α β : Type*} (C : MultiCircuit α β) (y : β) :
    (C.toCircuit y).size = C.size := by rfl

/-- Evaluating `C.toCircuit y` at $v$ agrees with coordinate $y$ of `C.eval v`. -/
@[simp, grind =] lemma eval_toCircuit {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β)
    (y : β) (v : α → B) : (C.toCircuit y).eval v = C.eval v y := by
  rw [toCircuit_def, eval_def, Circuit.eval_def, Circuit.wireVal_def, Circuit.wireVal_def]
  congr 1; ext j
  exact Circuit.gateVal_congr_prefix
    (C₁ := ⟨C.base.size, C.base.gates, C.outputs y⟩) (C₂ := C.base)
    le_rfl le_rfl (fun _ _ ↦ rfl) v j.val j.isLt

/-- Zero-gate multi-output circuit routing each output $y \in \beta$ directly to stage-$0$ wire
`f y : Wire α 0`. -/
def ofWireMap {α β : Type*} (f : β → Wire α 0) : MultiCircuit α β where
  base := ⟨0, fun k ↦ Fin.elim0 k, .const false⟩
  outputs := f

/-- Definitional unfolding of `MultiCircuit.ofWireMap`. -/
lemma ofWireMap_def {α β : Type*} (f : β → Wire α 0) :
    MultiCircuit.ofWireMap f = ⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, f⟩ := by rfl

/-- `MultiCircuit.ofWireMap f` has gate size $0$. -/
@[simp, grind =] lemma size_ofWireMap {α β : Type*} (f : β → Wire α 0) :
    (MultiCircuit.ofWireMap f).size = 0 := by rfl

/-- Evaluating `MultiCircuit.ofWireMap f` at coordinate $y$ evaluates the stage-$0$ wire `f y`. -/
@[simp, grind =] lemma eval_ofWireMap {α β B : Type*} [BooleanAlgebra B] (f : β → Wire α 0)
    (v : α → B) (y : β) : (MultiCircuit.ofWireMap f).eval v y = (f y).evalVal v Fin.elim0 := by
  rw [ofWireMap_def, eval_mk, Circuit.wireVal_def]
  congr 1; ext j; exact Fin.elim0 j

/-- Zero-gate identity multi-output circuit on variable type $\alpha$. -/
def id (α : Type*) : MultiCircuit α α := ofWireMap Wire.input

/-- Definitional unfolding of `MultiCircuit.id`. -/
lemma id_def (α : Type*) : MultiCircuit.id α = ofWireMap Wire.input := by rfl

/-- `MultiCircuit.id α` has gate size $0$. -/
@[simp, grind =] lemma size_id (α : Type*) : (MultiCircuit.id α).size = 0 := by rfl

/-- `MultiCircuit.id α` evaluates to the identity map on valuations `α → B`. -/
@[simp, grind =] lemma eval_id {α B : Type*} [BooleanAlgebra B] (v : α → B) :
    (MultiCircuit.id α).eval v = v := by ext x; simp [id_def]

/-- Zero-gate input-relabeling multi-output circuit pulling back coordinates along $g : \beta \to
\alpha$. -/
def relabel {α β : Type*} (g : β → α) : MultiCircuit α β := ofWireMap (fun y ↦ .input (g y))

/-- Definitional unfolding of `MultiCircuit.relabel`. -/
lemma relabel_def {α β : Type*} (g : β → α) :
    relabel g = ofWireMap (fun y ↦ .input (g y)) := by rfl

/-- `MultiCircuit.relabel g` has gate size $0$. -/
@[simp, grind =] lemma size_relabel {α β : Type*} (g : β → α) : (relabel g).size = 0 := by rfl

/-- `MultiCircuit.relabel g` evaluates at $v$ to `v ∘ g`. -/
@[simp, grind =] lemma eval_relabel {α β B : Type*} [BooleanAlgebra B] (g : β → α) (v : α → B) :
    (relabel g).eval v = v ∘ g := by ext y; simp [relabel_def]

/-- Zero-gate constant Boolean vector multi-output circuit outputting $c : \beta \to \mathrm{Bool}$
independently of inputs. -/
def constBool {α β : Type*} (c : β → Bool) : MultiCircuit α β := ofWireMap (fun y ↦ .const (c y))

/-- Definitional unfolding of `MultiCircuit.constBool`. -/
lemma constBool_def {α β : Type*} (c : β → Bool) :
    constBool (α := α) c = ofWireMap (fun y ↦ .const (c y)) := by rfl

/-- `MultiCircuit.constBool c` has gate size $0$. -/
@[simp, grind =] lemma size_constBool {α β : Type*} (c : β → Bool) :
    (constBool (α := α) c).size = 0 := by rfl

/-- Over `Bool`, `MultiCircuit.constBool c` evaluates to the constant vector `c`. -/
@[simp, grind =] lemma eval_constBool {α β : Type*} (c : β → Bool) (v : α → Bool) :
    (constBool c).eval v = c := by ext y; simp [constBool_def]

/-- Relabels input variables along $f : \alpha \to \alpha'$ with zero change in gate size. -/
def mapInput {α α' β : Type*} (f : α → α') (C : MultiCircuit α β) : MultiCircuit α' β where
  base := C.base.mapInput f
  outputs y := (C.outputs y).mapInput f

/-- Definitional unfolding of `MultiCircuit.mapInput`. -/
lemma mapInput_def {α α' β : Type*} (f : α → α') (C : MultiCircuit α β) :
    C.mapInput f = ⟨C.base.mapInput f, fun y ↦ (C.outputs y).mapInput f⟩ := by rfl

/-- `MultiCircuit.mapInput` preserves gate size. -/
@[simp, grind =] lemma size_mapInput {α α' β : Type*} (f : α → α') (C : MultiCircuit α β) :
    (C.mapInput f).size = C.size := by rfl

/-- `(C.mapInput f).eval v b` equals `C.eval (v ∘ f) b`. -/
@[simp, grind =] lemma eval_mapInput {α α' β B : Type*} [BooleanAlgebra B]
    (f : α → α') (C : MultiCircuit α β) (v : α' → B) (b : β) :
    (C.mapInput f).eval v b = C.eval (v ∘ f) b := by
  rw [← eval_toCircuit]
  change ((C.toCircuit b).mapInput f).eval v = C.eval (v ∘ f) b
  rw [Circuit.eval_mapInput, eval_toCircuit]

/-- Reindexes output wires along $g : \gamma \to \beta$ with zero extra gates. -/
def mapOutput {α β γ : Type*} (g : γ → β) (C : MultiCircuit α β) : MultiCircuit α γ where
  base := C.base
  outputs c := C.outputs (g c)

/-- Definitional unfolding of `MultiCircuit.mapOutput`. -/
lemma mapOutput_def {α β γ : Type*} (g : γ → β) (C : MultiCircuit α β) :
    C.mapOutput g = ⟨C.base, fun c ↦ C.outputs (g c)⟩ := by rfl

/-- `MultiCircuit.mapOutput` preserves gate size. -/
@[simp, grind =] lemma size_mapOutput {α β γ : Type*} (g : γ → β) (C : MultiCircuit α β) :
    (C.mapOutput g).size = C.size := by rfl

/-- `(C.mapOutput g).eval v c` equals `C.eval v (g c)`. -/
@[simp, grind =] lemma eval_mapOutput {α β γ B : Type*} [BooleanAlgebra B]
    (g : γ → β) (C : MultiCircuit α β) (v : α → B) (c : γ) :
    (C.mapOutput g).eval v c = C.eval v (g c) := by rfl

/-- Lifts a single-output `Circuit α` to a `Unit`-indexed multi-output circuit of the same size. -/
def ofCircuit {α : Type*} (C : Circuit α) : MultiCircuit α Unit := ⟨C, fun _ ↦ C.output⟩

/-- Definitional unfolding of `MultiCircuit.ofCircuit`. -/
lemma ofCircuit_def {α : Type*} (C : Circuit α) : ofCircuit C = ⟨C, fun _ ↦ C.output⟩ := by rfl

/-- `MultiCircuit.ofCircuit C` has gate size `C.size`. -/
@[simp, grind =] lemma size_ofCircuit {α : Type*} (C : Circuit α) : (ofCircuit C).size = C.size :=
  by rfl

/-- Evaluating `MultiCircuit.ofCircuit C` at `()` agrees with `C.eval v`. -/
@[simp, grind =] lemma eval_ofCircuit {α B : Type*} [BooleanAlgebra B] (C : Circuit α)
    (v : α → B) : (ofCircuit C).eval v () = C.eval v := by rfl

/-- Sequential composition of `C₁ : MultiCircuit α β` followed by `C₂ : MultiCircuit β γ`, sharing
`C₁`'s gate array across all input wire occurrences in `C₂` via `Gate.subst` and `Wire.subst`. -/
def comp {α β γ : Type*} (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) : MultiCircuit α γ where
  base :=
    { size := C₁.base.size + C₂.base.size
      gates := fun k ↦
        if h : k.val < C₁.base.size then C₁.base.gates ⟨k.val, h⟩
        else ((C₂.base.gates ⟨k.val - C₁.base.size, by omega⟩).subst C₁.outputs).castLE
          (Nat.add_sub_of_le (Nat.not_lt.mp h)).le
      output := .const false }
  outputs y := (C₂.outputs y).subst C₁.outputs

/-- Definitional unfolding of `MultiCircuit.comp`. -/
lemma comp_def {α β γ : Type*} (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) :
    C₁.comp C₂ =
      { base :=
          { size := C₁.base.size + C₂.base.size
            gates := fun k ↦
              if h : k.val < C₁.base.size then C₁.base.gates ⟨k.val, h⟩
              else ((C₂.base.gates ⟨k.val - C₁.base.size, by omega⟩).subst C₁.outputs).castLE
                (Nat.add_sub_of_le (Nat.not_lt.mp h)).le
            output := .const false }
        outputs := fun y ↦ (C₂.outputs y).subst C₁.outputs } := by rfl

/-- Sequential composition `C₁.comp C₂` has exact gate size `C₁.size + C₂.size`. -/
@[simp, grind =] lemma size_comp {α β γ : Type*} (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) :
    (C₁.comp C₂).size = C₁.size + C₂.size := by rfl

private lemma gates_comp_lt_left {α β γ : Type*} (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ)
    (m : ℕ) (hm : m < C₁.base.size) :
    (C₁.comp C₂).base.gates ⟨m, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩ =
      C₁.base.gates ⟨m, hm⟩ := by simp only [comp, hm, ↓reduceDIte]

private lemma gateVal_comp_left {α β γ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) (v : α → B) (i : Fin C₁.base.size) :
    (C₁.comp C₂).base.gateVal v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      C₁.base.gateVal v i :=
  Circuit.gateVal_congr_prefix (Nat.le_add_right C₁.base.size C₂.base.size) le_rfl
    (fun m hm ↦ gates_comp_lt_left C₁ C₂ m hm) v i.val i.isLt

private lemma gates_comp_add {α β γ : Type*} (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ)
    (m : ℕ) (hm : m < C₂.base.size) :
    (C₁.comp C₂).base.gates ⟨C₁.base.size + m, Nat.add_lt_add_left hm C₁.base.size⟩ =
      (C₂.base.gates ⟨m, hm⟩).subst C₁.outputs := by
  have hnot : ¬ C₁.base.size + m < C₁.base.size := by omega
  simp only [comp, hnot, ↓reduceDIte]
  generalize_proofs hp₁ hp₂; revert hp₁ hp₂; rw [Nat.add_sub_cancel_left]
  exact fun _ _ ↦ Gate.castLE_rfl _

private lemma gateVal_comp_right {α β γ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) (v : α → B) (i : Fin C₂.base.size) :
    (C₁.comp C₂).base.gateVal v ⟨C₁.base.size + i.val, Nat.add_lt_add_left i.isLt C₁.base.size⟩ =
      C₂.base.gateVal (C₁.eval v) i := by
  obtain ⟨n, hn⟩ := i; dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [Circuit.gateVal_eq, Circuit.gateVal_eq, gates_comp_add C₁ C₂ m hn]
    exact Gate.evalVal_subst C₁.outputs v (C₁.base.gateVal v)
      (fun j : Fin m ↦ C₂.base.gateVal (C₁.eval v) ⟨j.val, Nat.lt_trans j.isLt hn⟩)
      (fun j : Fin (C₁.base.size + m) ↦
        (C₁.comp C₂).base.gateVal v ⟨j.val, by dsimp [comp]; omega⟩)
      (fun j ↦ gateVal_comp_left C₁ C₂ v j)
      (fun j ↦ ih j.val j.isLt (Nat.lt_trans j.isLt hn)) (C₂.base.gates ⟨m, hn⟩)

/-- Sequential composition `C₁.comp C₂` evaluates to `C₂.eval (C₁.eval v)`. -/
@[simp, grind =] theorem eval_comp {α β γ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) (v : α → B) :
    (C₁.comp C₂).eval v = C₂.eval (C₁.eval v) := by
  ext y; rw [eval_def, eval_def, Circuit.wireVal_def, Circuit.wireVal_def]
  exact Wire.evalVal_subst C₁.outputs v (C₁.base.gateVal v) (C₂.base.gateVal (C₁.eval v))
    (fun j : Fin (C₁.base.size + C₂.base.size) ↦ (C₁.comp C₂).base.gateVal v j)
    (fun i ↦ gateVal_comp_left C₁ C₂ v i) (fun j ↦ gateVal_comp_right C₁ C₂ v j) (C₂.outputs y)

/-- Parallel disjoint-sum pairing of `C₁ : MultiCircuit α β₁` and `C₂ : MultiCircuit α β₂`,
concatenating their gate arrays over the shared input $\alpha$. -/
def pair {α β₁ β₂ : Type*} (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) :
    MultiCircuit α (β₁ ⊕ β₂) where
  base :=
    { size := C₁.base.size + C₂.base.size
      gates := fun k ↦
        if h : k.val < C₁.base.size then C₁.base.gates ⟨k.val, h⟩
        else ((C₂.base.gates ⟨k.val - C₁.base.size, by omega⟩).shiftGates C₁.base.size).castLE
          (Nat.add_sub_of_le (Nat.not_lt.mp h)).le
      output := .const false }
  outputs := Sum.elim
    (fun y₁ ↦ (C₁.outputs y₁).castLE (Nat.le_add_right C₁.base.size C₂.base.size))
    (fun y₂ ↦ (C₂.outputs y₂).shiftGates C₁.base.size)

/-- Definitional unfolding of `MultiCircuit.pair`. -/
lemma pair_def {α β₁ β₂ : Type*} (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) :
    C₁.pair C₂ =
      { base :=
          { size := C₁.base.size + C₂.base.size
            gates := fun k ↦
              if h : k.val < C₁.base.size then C₁.base.gates ⟨k.val, h⟩
              else ((C₂.base.gates ⟨k.val - C₁.base.size, by omega⟩).shiftGates C₁.base.size).castLE
                (Nat.add_sub_of_le (Nat.not_lt.mp h)).le
            output := .const false }
        outputs := Sum.elim
          (fun y₁ ↦ (C₁.outputs y₁).castLE (Nat.le_add_right C₁.base.size C₂.base.size))
          (fun y₂ ↦ (C₂.outputs y₂).shiftGates C₁.base.size) } := by rfl

/-- Parallel pairing `C₁.pair C₂` has exact gate size `C₁.size + C₂.size`. -/
@[simp, grind =] lemma size_pair {α β₁ β₂ : Type*} (C₁ : MultiCircuit α β₁)
    (C₂ : MultiCircuit α β₂) : (C₁.pair C₂).size = C₁.size + C₂.size := by rfl

private lemma gates_pair_lt_left {α β₁ β₂ : Type*}
    (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) (m : ℕ) (hm : m < C₁.base.size) :
    (C₁.pair C₂).base.gates ⟨m, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩ =
      C₁.base.gates ⟨m, hm⟩ := by simp only [pair, hm, ↓reduceDIte]

private lemma gateVal_pair_left {α β₁ β₂ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) (v : α → B) (i : Fin C₁.base.size) :
    (C₁.pair C₂).base.gateVal v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
      C₁.base.gateVal v i :=
  Circuit.gateVal_congr_prefix (Nat.le_add_right C₁.base.size C₂.base.size) le_rfl
    (fun m hm ↦ gates_pair_lt_left C₁ C₂ m hm) v i.val i.isLt

private lemma gates_pair_add {α β₁ β₂ : Type*}
    (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) (m : ℕ) (hm : m < C₂.base.size) :
    (C₁.pair C₂).base.gates ⟨C₁.base.size + m, Nat.add_lt_add_left hm C₁.base.size⟩ =
      (C₂.base.gates ⟨m, hm⟩).shiftGates C₁.base.size := by
  have hnot : ¬ C₁.base.size + m < C₁.base.size := by omega
  simp only [pair, hnot, ↓reduceDIte]
  generalize_proofs hp₁ hp₂; revert hp₁ hp₂; rw [Nat.add_sub_cancel_left]
  exact fun _ _ ↦ Gate.castLE_rfl _

private lemma gateVal_pair_right {α β₁ β₂ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) (v : α → B) (i : Fin C₂.base.size) :
    (C₁.pair C₂).base.gateVal v ⟨C₁.base.size + i.val, Nat.add_lt_add_left i.isLt C₁.base.size⟩ =
      C₂.base.gateVal v i := by
  obtain ⟨n, hn⟩ := i; dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [Circuit.gateVal_eq, Circuit.gateVal_eq, gates_pair_add C₁ C₂ m hn, Gate.evalVal_shiftGates]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)

/-- Parallel pairing `C₁.pair C₂` evaluates to `Sum.elim (C₁.eval v) (C₂.eval v)`. -/
@[simp, grind =] lemma eval_pair {α β₁ β₂ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β₁) (C₂ : MultiCircuit α β₂) (v : α → B) :
    (C₁.pair C₂).eval v = Sum.elim (C₁.eval v) (C₂.eval v) := by
  ext y; rcases y with y₁ | y₂
  · rw [eval_def, Sum.elim_inl, eval_def, Circuit.wireVal_def, Circuit.wireVal_def]
    dsimp only [pair]; rw [Sum.elim_inl, Wire.evalVal_castLE]
    congr 1; ext j; exact gateVal_pair_left C₁ C₂ v j
  · rw [eval_def, Sum.elim_inr, eval_def, Circuit.wireVal_def, Circuit.wireVal_def]
    dsimp only [pair]; rw [Sum.elim_inr, Wire.evalVal_shiftGates]
    congr 1; ext j; exact gateVal_pair_right C₁ C₂ v j

/-- Bundles a `Fin m`-indexed family of multi-output circuits on shared inputs $\alpha$ into a
single `MultiCircuit α (Fin m × β)` of exact gate size `∑ i, (F i).size`. -/
def finTuple {α β : Type*} : {m : ℕ} → (F : Fin m → MultiCircuit α β) →
    MultiCircuit α (Fin m × β)
  | 0, _ => ofWireMap (fun p ↦ Fin.elim0 p.1)
  | m + 1, F =>
    ((finTuple (fun i : Fin m ↦ F i.castSucc)).pair (F (Fin.last m))).mapOutput
      (fun p : Fin (m + 1) × β ↦
        if h : p.1.val < m then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2)

/-- `MultiCircuit.finTuple F` has exact gate size `∑ i : Fin m, (F i).size`. -/
@[simp, grind =] lemma size_finTuple {α β : Type*} :
    {m : ℕ} → (F : Fin m → MultiCircuit α β) → (finTuple F).size = ∑ i : Fin m, (F i).size
  | 0, _ => by simp [finTuple]
  | m + 1, F => by
    simp only [finTuple, size_mapOutput, size_pair, size_finTuple, Fin.sum_univ_castSucc]

/-- Evaluating `MultiCircuit.finTuple F` at `(i, b)` equals `(F i).eval v b`. -/
@[simp, grind =] lemma eval_finTuple {α β B : Type*} [BooleanAlgebra B] :
    {m : ℕ} → (F : Fin m → MultiCircuit α β) → (v : α → B) → (p : Fin m × β) →
      (finTuple F).eval v p = (F p.1).eval v p.2
  | 0, _, _, p => Fin.elim0 p.1
  | m + 1, F, v, ⟨i, b⟩ => by
    simp only [finTuple, eval_mapOutput, eval_pair]
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte, Sum.elim_inl, eval_finTuple]
      have heq : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
      rw [heq]
    · have hlast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      simp only [hi, ↓reduceDIte, Sum.elim_inr]
      rw [hlast]

/-- Bundles a `Fin m`-indexed family of single-output circuits into a `MultiCircuit α (Fin m)` of
exact gate size `∑ i, (F i).size`. -/
def ofCircuitFamily {α : Type*} {m : ℕ} (F : Fin m → Circuit α) : MultiCircuit α (Fin m) :=
  (finTuple (fun i ↦ ofCircuit (F i))).mapOutput (fun i ↦ (i, ()))

/-- Definitional unfolding of `MultiCircuit.ofCircuitFamily`. -/
lemma ofCircuitFamily_def {α : Type*} {m : ℕ} (F : Fin m → Circuit α) :
    ofCircuitFamily F =
      (finTuple (fun i ↦ ofCircuit (F i))).mapOutput (fun i ↦ (i, ())) := by rfl

/-- `MultiCircuit.ofCircuitFamily F` has exact gate size `∑ i, (F i).size`. -/
@[simp, grind =] lemma size_ofCircuitFamily {α : Type*} {m : ℕ} (F : Fin m → Circuit α) :
    (ofCircuitFamily F).size = ∑ i : Fin m, (F i).size := by
  simp [ofCircuitFamily]

/-- Evaluating `MultiCircuit.ofCircuitFamily F` at `i` yields `(F i).eval v`. -/
@[simp, grind =] lemma eval_ofCircuitFamily {α B : Type*} [BooleanAlgebra B]
    {m : ℕ} (F : Fin m → Circuit α) (v : α → B) (i : Fin m) :
    (ofCircuitFamily F).eval v i = (F i).eval v := by
  simp [ofCircuitFamily]

end MultiCircuit

/-! ### Multi-Output Circuit Complexity and Synthesis Combinators -/

/-- A vector-valued operator $f : (\alpha \to B) \to (\beta \to B)$ over a Boolean algebra $B$ has
multi-output De Morgan circuit size at most $s \in \mathbb{N}$ if some `C : MultiCircuit α β` with
`C.size ≤ s` evaluates to `f v` for all $v$. -/
@[expose] def HasMultiCircuitSize {α β B : Type*} [BooleanAlgebra B]
    (f : (α → B) → (β → B)) (s : ℕ) : Prop :=
  ∃ C : MultiCircuit α β, C.size ≤ s ∧ ∀ v, C.eval v = f v

/-- Definitional unfolding of `HasMultiCircuitSize`. -/
lemma hasMultiCircuitSize_def {α β B : Type*} [BooleanAlgebra B]
    (f : (α → B) → (β → B)) (s : ℕ) :
    HasMultiCircuitSize f s =
      (∃ C : MultiCircuit α β, C.size ≤ s ∧ ∀ v, C.eval v = f v) := by rfl

/-- Equivalence unfolding `HasMultiCircuitSize` to existence of a multi-output circuit of size at
most $s$. -/
lemma hasMultiCircuitSize_iff {α β B : Type*} [BooleanAlgebra B]
    {f : (α → B) → (β → B)} {s : ℕ} :
    HasMultiCircuitSize f s ↔ ∃ C : MultiCircuit α β, C.size ≤ s ∧ ∀ v, C.eval v = f v := by
  exact Iff.rfl

/-- Upward monotonicity of `HasMultiCircuitSize` in the gate bound $s \le t$. -/
theorem HasMultiCircuitSize.mono {α β B : Type*} [BooleanAlgebra B]
    {f : (α → B) → (β → B)} {s t : ℕ} (h : HasMultiCircuitSize f s) (hst : s ≤ t) :
    HasMultiCircuitSize f t := by
  rcases h with ⟨C, hs, hev⟩
  exact ⟨C, hs.trans hst, hev⟩

/-- Pointwise extensional congruence for `HasMultiCircuitSize`. -/
theorem HasMultiCircuitSize.congr {α β B : Type*} [BooleanAlgebra B]
    {f₁ f₂ : (α → B) → (β → B)} {s : ℕ} (h : HasMultiCircuitSize f₁ s)
    (heq : ∀ v, f₁ v = f₂ v) : HasMultiCircuitSize f₂ s := by
  rcases h with ⟨C, hs, hev⟩
  exact ⟨C, hs, fun v ↦ (hev v).trans (heq v)⟩

/-- Every output coordinate $y \in \beta$ of an operator with `HasMultiCircuitSize f s` has
single-output circuit size at most $s$. -/
theorem HasMultiCircuitSize.hasCircuitSize_apply {α β B : Type*} [BooleanAlgebra B]
    {f : (α → B) → (β → B)} {s : ℕ} (h : HasMultiCircuitSize f s) (y : β) :
    HasCircuitSize (fun v ↦ f v y) s := by
  rcases h with ⟨C, hs, hev⟩
  exact ⟨C.toCircuit y, (C.size_toCircuit y).trans_le hs, fun v ↦ by simp [hev v]⟩

/-- Lifts single-output `HasCircuitSize f s` to `Unit`-indexed `HasMultiCircuitSize`. -/
theorem HasMultiCircuitSize.of_hasCircuitSize {α B : Type*} [BooleanAlgebra B]
    {f : (α → B) → B} {s : ℕ} (h : HasCircuitSize f s) :
    HasMultiCircuitSize (fun v (_ : Unit) ↦ f v) s := by
  rcases h with ⟨C, hs, hcomp⟩
  refine ⟨MultiCircuit.ofCircuit C, (MultiCircuit.size_ofCircuit C).trans_le hs, fun v ↦ ?_⟩
  ext ⟨⟩
  exact hcomp v

/-- On `Unit` output, `HasMultiCircuitSize` coincides with `BooleanCircuit.HasCircuitSize`. -/
theorem hasMultiCircuitSize_unit_iff_hasCircuitSize {α B : Type*} [BooleanAlgebra B]
    (f : (α → B) → B) (s : ℕ) :
    HasMultiCircuitSize (fun v (_ : Unit) ↦ f v) s ↔ HasCircuitSize f s := by
  constructor
  · rintro ⟨C, hs, hc⟩
    exact ⟨C.toCircuit (), hs, fun v ↦ (C.eval_toCircuit () v).trans (congrFun (hc v) ())⟩
  · rintro ⟨C, hs, hc⟩
    exact ⟨MultiCircuit.ofCircuit C, hs, fun v ↦ funext fun _ ↦ hc v⟩

/-- The identity operator `fun v : α → B ↦ v` has multi-output circuit size $0$. -/
theorem HasMultiCircuitSize.id {α B : Type*} [BooleanAlgebra B] :
    HasMultiCircuitSize (fun v : α → B ↦ v) 0 :=
  ⟨MultiCircuit.id α, le_rfl, MultiCircuit.eval_id⟩

/-- Pulling back input coordinates along any map $g : \beta \to \alpha$ has multi-output circuit
size $0$. -/
theorem HasMultiCircuitSize.relabel {α β B : Type*} [BooleanAlgebra B] (g : β → α) :
    HasMultiCircuitSize (fun (v : α → B) y ↦ v (g y)) 0 :=
  ⟨MultiCircuit.relabel g, le_rfl, MultiCircuit.eval_relabel g⟩

/-- Any constant Boolean vector $c : \beta \to \mathrm{Bool}$ has multi-output circuit size $0$. -/
theorem HasMultiCircuitSize.const_bool {α β : Type*} (c : β → Bool) :
    HasMultiCircuitSize (fun (_ : α → Bool) ↦ c) 0 :=
  ⟨MultiCircuit.constBool c, le_rfl, MultiCircuit.eval_constBool c⟩

/-- Routing each output coordinate $y \in \beta$ either to a Boolean constant or to an input wire in
$\alpha$ via $g : \beta \to \mathrm{Bool} \oplus \alpha$ requires $0$ gates. -/
theorem HasMultiCircuitSize.of_wire_bool {α β : Type*} (g : β → Bool ⊕ α) :
    HasMultiCircuitSize
      (fun (v : α → Bool) y ↦ match g y with | .inl b => b | .inr x => v x) 0 := by
  refine ⟨MultiCircuit.ofWireMap (fun y ↦ match g y with | .inl b => .const b | .inr x => .input x),
    le_rfl, fun v ↦ ?_⟩
  ext y
  rw [MultiCircuit.eval_ofWireMap]
  dsimp only
  cases hgy : g y with
  | inl b => simp
  | inr x => simp

/-- Sequential composition of operators with multi-output circuit sizes $s_1$ and $s_2$ has
multi-output circuit size at most $s_1 + s_2$. -/
theorem HasMultiCircuitSize.comp {α β γ B : Type*} [BooleanAlgebra B]
    {f₁ : (α → B) → (β → B)} {f₂ : (β → B) → (γ → B)} {s₁ s₂ : ℕ}
    (h₁ : HasMultiCircuitSize f₁ s₁) (h₂ : HasMultiCircuitSize f₂ s₂) :
    HasMultiCircuitSize (fun v ↦ f₂ (f₁ v)) (s₁ + s₂) := by
  rcases h₁ with ⟨C₁, hs₁, hev₁⟩
  rcases h₂ with ⟨C₂, hs₂, hev₂⟩
  refine ⟨C₁.comp C₂, (C₁.size_comp C₂).trans_le (Nat.add_le_add hs₁ hs₂), fun v ↦ ?_⟩
  rw [C₁.eval_comp C₂ v, hev₁ v, hev₂ (f₁ v)]

/-- Parallel disjoint-sum pairing of operators with multi-output circuit sizes $s_1$ and $s_2$ has
multi-output circuit size at most $s_1 + s_2$. -/
theorem HasMultiCircuitSize.pair {α β₁ β₂ B : Type*} [BooleanAlgebra B]
    {f₁ : (α → B) → (β₁ → B)} {f₂ : (α → B) → (β₂ → B)} {s₁ s₂ : ℕ}
    (h₁ : HasMultiCircuitSize f₁ s₁) (h₂ : HasMultiCircuitSize f₂ s₂) :
    HasMultiCircuitSize (fun v ↦ Sum.elim (f₁ v) (f₂ v)) (s₁ + s₂) := by
  rcases h₁ with ⟨C₁, hs₁, hev₁⟩
  rcases h₂ with ⟨C₂, hs₂, hev₂⟩
  refine ⟨C₁.pair C₂, (C₁.size_pair C₂).trans_le (Nat.add_le_add hs₁ hs₂), fun v ↦ ?_⟩
  rw [C₁.eval_pair C₂ v, hev₁ v, hev₂ v]

/-- Parallel pairing transported along an output equivalence $e : \gamma \simeq \beta_1 \oplus
\beta_2$ has multi-output circuit size at most $s_1 + s_2$. -/
theorem HasMultiCircuitSize.prod_equiv {α β₁ β₂ γ B : Type*} [BooleanAlgebra B]
    (e : γ ≃ β₁ ⊕ β₂) {f₁ : (α → B) → (β₁ → B)} {f₂ : (α → B) → (β₂ → B)} {s₁ s₂ : ℕ}
    (h₁ : HasMultiCircuitSize f₁ s₁) (h₂ : HasMultiCircuitSize f₂ s₂) :
    HasMultiCircuitSize (fun v y ↦ Sum.elim (f₁ v) (f₂ v) (e y)) (s₁ + s₂) := by
  simpa only [Nat.add_zero] using (h₁.pair h₂).comp (HasMultiCircuitSize.relabel e)

private lemma hasMultiCircuitSize_pi_fun_fin {α β B : Type*} [BooleanAlgebra B] :
    ∀ (n : ℕ) {f : Fin n → (α → B) → (β → B)} {s : ℕ},
      (∀ i, HasMultiCircuitSize (f i) s) →
        HasMultiCircuitSize (fun v (p : Fin n × β) ↦ f p.1 v p.2) (n * s)
  | 0, _, s, _ => by
    rw [Nat.zero_mul]
    exact ⟨MultiCircuit.ofWireMap (fun p ↦ Fin.elim0 p.1), le_rfl,
      fun _ ↦ funext fun p ↦ Fin.elim0 p.1⟩
  | n + 1, f, s, h => by
    have ih := hasMultiCircuitSize_pi_fun_fin n (f := fun i ↦ f i.castSucc) (s := s)
      (fun i ↦ h i.castSucc)
    have hpair := ih.pair (h (Fin.last n))
    let splitIdx : Fin (n + 1) × β → (Fin n × β) ⊕ β := fun p ↦
      if hlt : p.1.val < n then .inl (⟨p.1.val, hlt⟩, p.2) else .inr p.2
    refine ((hpair.comp (HasMultiCircuitSize.relabel splitIdx)).congr ?_).mono
      (by rw [Nat.succ_mul]; omega)
    intro v; ext p
    dsimp only [splitIdx]
    split_ifs with hlt
    · have hcast : (⟨p.1.val, hlt⟩ : Fin n).castSucc = p.1 := Fin.ext rfl
      simp only [Sum.elim_inl, hcast]
    · have hlast : Fin.last n = p.1 := Fin.ext (by simp only [Fin.val_last]; omega)
      simp only [Sum.elim_inr, hlast]

/-- Evaluating a `Fintype`-indexed family of multi-output operators $f_i : (\alpha \to B) \to
(\beta \to B)$ of size $s$ in parallel across all $(i, y) \in \iota \times \beta$ requires at most
$|\iota| \cdot s$ gates, without any decidable-equality assumption on $\iota$. -/
theorem HasMultiCircuitSize.pi_fun {α ι β B : Type*} [BooleanAlgebra B] [Fintype ι]
    {f : ι → (α → B) → (β → B)} {s : ℕ} (h : ∀ i, HasMultiCircuitSize (f i) s) :
    HasMultiCircuitSize (fun v (p : ι × β) ↦ f p.1 v p.2) (Fintype.card ι * s) := by
  let e := Fintype.equivFin ι
  have hfin := hasMultiCircuitSize_pi_fun_fin (Fintype.card ι)
    (f := fun k ↦ f (e.symm k)) (s := s) (fun k ↦ h (e.symm k))
  have hcomp := hfin.comp (HasMultiCircuitSize.relabel (fun p : ι × β ↦ (e p.1, p.2)))
  rw [Nat.add_zero] at hcomp
  exact hcomp.congr fun v ↦ funext fun p ↦ by simp [e]

/-- Evaluating a `Fintype`-indexed family of single-output functions $f_i : (\alpha \to B) \to B$
of circuit size $s$ in parallel across $\iota$ requires at most $|\iota| \cdot s$ gates. -/
theorem HasMultiCircuitSize.pi_single {α ι B : Type*} [BooleanAlgebra B] [Fintype ι]
    {f : ι → (α → B) → B} {s : ℕ} (h : ∀ i, HasCircuitSize (f i) s) :
    HasMultiCircuitSize (fun v i ↦ f i v) (Fintype.card ι * s) := by
  have hpi := HasMultiCircuitSize.pi_fun (fun i ↦ HasMultiCircuitSize.of_hasCircuitSize (h i))
  simpa only [Nat.add_zero] using hpi.comp (HasMultiCircuitSize.relabel (fun i : ι ↦ (i, ())))

/-- Iterating $n$ state-transition operators $\mathrm{step}_i : (\alpha \to B) \to (\alpha \to B)$
of multi-output circuit size $s$ via `Fin.foldl n` requires at most $n \cdot s$ gates. -/
theorem HasMultiCircuitSize.foldl {α B : Type*} [BooleanAlgebra B] {n : ℕ}
    {step : Fin n → (α → B) → (α → B)} {s : ℕ}
    (h : ∀ i, HasMultiCircuitSize (step i) s) :
    HasMultiCircuitSize (fun v ↦ Fin.foldl n (fun acc i ↦ step i acc) v) (n * s) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_mul, Fin.foldl_zero] using HasMultiCircuitSize.id
  | succ n ih =>
    have hprev := ih (step := fun i ↦ step i.castSucc) (fun i ↦ h i.castSucc)
    exact ((hprev.comp (h (Fin.last n))).congr fun v ↦ by rw [Fin.foldl_succ_last]).mono
      (by rw [Nat.succ_mul])

private def muxBitCircuit : Circuit (Fin 3) :=
  ((Circuit.var 0).inf (Circuit.var 1)).sup (((Circuit.var 0).compl).inf (Circuit.var 2))

private lemma size_muxBitCircuit : muxBitCircuit.size = 4 := by
  simp [muxBitCircuit]

private lemma eval_muxBitCircuit (u : Fin 3 → Bool) :
    muxBitCircuit.eval u = (bif u 0 then u 1 else u 2) := by
  simp only [muxBitCircuit, Circuit.eval_sup, Circuit.eval_inf, Circuit.eval_compl,
    Circuit.eval_var, Bool.sup_eq_bor, Bool.inf_eq_band, Bool.compl_eq_bnot]
  cases u 0 <;> cases u 1 <;> cases u 2 <;> rfl

/-- Vector Boolean multiplexer sharing a single selector circuit $c$ (size $s_c$) and branch
circuits $t$ (size $s_t$) and $e$ (size $s_e$) across all coordinates $y \in \beta$ with $4$ extra
De Morgan gates per coordinate, totaling $s_c + s_t + s_e + 4|\beta|$ gates. -/
theorem HasMultiCircuitSize.mux_bool {α β : Type*} [Fintype β]
    {c : (α → Bool) → Bool} {t e : (α → Bool) → (β → Bool)} {sc st se : ℕ}
    (hc : HasCircuitSize c sc) (ht : HasMultiCircuitSize t st)
    (he : HasMultiCircuitSize e se) :
    HasMultiCircuitSize (fun v y ↦ bif c v then t v y else e v y)
      (sc + st + se + 4 * Fintype.card β) := by
  have hshared :
      HasMultiCircuitSize
        (fun v ↦ Sum.elim (fun _ : Unit ↦ c v) (Sum.elim (t v) (e v)))
        (sc + st + se) := by
    simpa only [Nat.add_assoc] using (HasMultiCircuitSize.of_hasCircuitSize hc).pair (ht.pair he)
  have hcoord : ∀ y : β,
      HasCircuitSize
        (fun w : Unit ⊕ (β ⊕ β) → Bool ↦
          bif w (.inl ()) then w (.inr (.inl y)) else w (.inr (.inr y))) 4 := by
    intro y
    let sel : Fin 3 → Unit ⊕ (β ⊕ β)
      | ⟨0, _⟩ => .inl ()
      | ⟨1, _⟩ => .inr (.inl y)
      | ⟨_ + 2, _⟩ => .inr (.inr y)
    refine ⟨muxBitCircuit.mapInput sel, ?_, fun w ↦ ?_⟩
    · rw [Circuit.size_mapInput, size_muxBitCircuit]
    · rw [Circuit.eval_mapInput, eval_muxBitCircuit]
      rfl
  have hpi := HasMultiCircuitSize.pi_single hcoord
  rw [Nat.mul_comm] at hpi
  exact (hshared.comp hpi).congr fun v ↦ funext fun y ↦ rfl

/-- Finite Boolean-algebra supremum `s.sup (fun i ↦ g i v)` over `s : Finset ι` of functions each
having De Morgan circuit size at most $b$ has circuit size at most $|s| \cdot (b + 1)$, without any
decidable-equality assumption on $\iota$. -/
theorem hasCircuitSize_finset_sup {α ι B : Type*} [BooleanAlgebra B] (s : Finset ι)
    {g : ι → (α → B) → B} {b : ℕ} (hg : ∀ i ∈ s, HasCircuitSize (g i) b) :
    HasCircuitSize (fun v ↦ s.sup fun i ↦ g i v) (s.card * (b + 1)) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨Circuit.const false, by simp, fun v ↦ ?_⟩
    simp
  | cons a s ha ih =>
    rcases hg a (Finset.mem_cons_self a s) with ⟨C₁, hs₁, hc₁⟩
    rcases ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)) with ⟨C₂, hs₂, hc₂⟩
    refine ⟨C₁.sup C₂, ?_, fun v ↦ ?_⟩
    · rw [Finset.card_cons, Circuit.size_sup, Nat.succ_mul]
      omega
    · dsimp only
      rw [Circuit.eval_sup, Finset.sup_cons, hc₁ v, hc₂ v]

private lemma finset_sup_bool_eq_decide {ι : Type*} (s : Finset ι) (p : ι → Bool) :
    s.sup p = decide (∃ i ∈ s, p i = true) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sup_cons, ih]
    cases hpa : p a <;> simp [hpa]

/-- Finite existential Boolean disjunction `decide (∃ i ∈ s, g i v = true)` over `s : Finset ι` of
predicates each having circuit size at most $b$ has circuit size at most $|s| \cdot (b + 1)$,
without any decidable-equality assumption on $\iota$. -/
theorem hasCircuitSize_finset_any {α ι : Type*} (s : Finset ι)
    {g : ι → (α → Bool) → Bool} {b : ℕ} (hg : ∀ i ∈ s, HasCircuitSize (g i) b) :
    HasCircuitSize (fun v ↦ decide (∃ i ∈ s, g i v = true)) (s.card * (b + 1)) := by
  rcases hasCircuitSize_finset_sup s hg with ⟨C, hs, hc⟩
  exact ⟨C, hs, fun v ↦ (hc v).trans (finset_sup_bool_eq_decide s fun i ↦ g i v)⟩

/-- Negation on `Unit → Bool` cannot be computed by any multi-output circuit of gate size $0$,
since stage-$0$ wires are restricted to constants and unnegated input variables. -/
theorem not_hasMultiCircuitSize_not_zero :
    ¬ HasMultiCircuitSize (fun (v : Unit → Bool) (u : Unit) ↦ !v u) 0 := by
  rintro ⟨⟨⟨sz, gates, out⟩, outputs⟩, hs, hev⟩
  have hsz : sz = 0 := Nat.eq_zero_of_le_zero hs
  subst hsz
  have hf := congrFun (hev (fun _ ↦ false)) ()
  have ht := congrFun (hev (fun _ ↦ true)) ()
  cases h : outputs () with
  | const b =>
    simp only [MultiCircuit.eval_mk, h, Circuit.wireVal_const_bool] at hf ht
    exact Bool.false_ne_true (ht.symm.trans hf)
  | input u =>
    simp only [MultiCircuit.eval_mk, h, Circuit.wireVal_input] at hf
    exact Bool.false_ne_true hf
  | gate j => exact Fin.elim0 j

/-- Positive and negative non-vacuity witness on `(Unit → Bool) → (Unit → Bool)`: coordinatewise
negation has multi-output circuit size $1$ and does not have multi-output circuit size $0$. -/
theorem exists_hasMultiCircuitSize_and_not_hasMultiCircuitSize :
    ∃ f : (Unit → Bool) → (Unit → Bool), HasMultiCircuitSize f 1 ∧ ¬ HasMultiCircuitSize f 0 := by
  refine ⟨fun v u ↦ !v u, ?_, not_hasMultiCircuitSize_not_zero⟩
  have hnot : HasCircuitSize (fun v : Unit → Bool ↦ !v ()) 1 :=
    ⟨(Circuit.var ()).compl, by simp, fun v ↦ by simp⟩
  exact (HasMultiCircuitSize.of_hasCircuitSize hnot).congr fun v ↦ funext fun ⟨⟩ ↦ rfl

/-! ### Finite Conjunction, Disjunction, and Dynamic-Programming Threshold Circuits -/

/-- Conjunction circuit over a list of input variables `L : List α`, of exact gate size
`L.length`. -/
def listAndCircuit {α : Type*} : List α → Circuit α
  | [] => Circuit.const true
  | a :: rest => (Circuit.var a).inf (listAndCircuit rest)

/-- `listAndCircuit L` has gate size `L.length`. -/
@[simp, grind =] lemma size_listAndCircuit {α : Type*} : (L : List α) →
    (listAndCircuit L).size = L.length
  | [] => by rfl
  | a :: rest => by
    simp only [listAndCircuit, Circuit.size_inf, Circuit.size_var, zero_add,
      size_listAndCircuit rest, List.length_cons]

/-- Over `Bool`, `listAndCircuit L` evaluates to `true` iff `v a = true` for all `a ∈ L`. -/
lemma eval_listAndCircuit_eq_true_iff {α : Type*} : (L : List α) → (v : α → Bool) →
    (listAndCircuit L).eval v = true ↔ ∀ a ∈ L, v a = true
  | [], _ => by simp [listAndCircuit]
  | a :: rest, v => by
    simp only [listAndCircuit, Circuit.eval_inf, Circuit.eval_var, Bool.inf_eq_band,
      Bool.and_eq_true, eval_listAndCircuit_eq_true_iff rest v, List.mem_cons, forall_eq_or_imp]

/-- Disjunction circuit over a list of input variables `L : List α`, of exact gate size
`L.length`. -/
def listOrCircuit {α : Type*} : List α → Circuit α
  | [] => Circuit.const false
  | a :: rest => (Circuit.var a).sup (listOrCircuit rest)

/-- `listOrCircuit L` has gate size `L.length`. -/
@[simp, grind =] lemma size_listOrCircuit {α : Type*} : (L : List α) →
    (listOrCircuit L).size = L.length
  | [] => by rfl
  | a :: rest => by
    simp only [listOrCircuit, Circuit.size_sup, Circuit.size_var, zero_add,
      size_listOrCircuit rest, List.length_cons]

/-- Over `Bool`, `listOrCircuit L` evaluates to `true` iff `v a = true` for some `a ∈ L`. -/
lemma eval_listOrCircuit_eq_true_iff {α : Type*} : (L : List α) → (v : α → Bool) →
    (listOrCircuit L).eval v = true ↔ ∃ a ∈ L, v a = true
  | [], _ => by simp [listOrCircuit]
  | a :: rest, v => by
    simp only [listOrCircuit, Circuit.eval_sup, Circuit.eval_var, Bool.sup_eq_bor,
      Bool.or_eq_true, eval_listOrCircuit_eq_true_iff rest v, List.mem_cons, exists_eq_or_imp]

/-- Conjunction circuit over a finite set `S : Finset α`, of gate size `S.card`. -/
noncomputable def bigAndCircuit {α : Type*} (S : Finset α) : Circuit α :=
  listAndCircuit S.toList

/-- `bigAndCircuit S` has gate size `S.card`. -/
@[simp, grind =] lemma size_bigAndCircuit {α : Type*} (S : Finset α) :
    (bigAndCircuit S).size = S.card := by
  simp [bigAndCircuit]

/-- Over `Bool`, `bigAndCircuit S` evaluates to `true` iff `v a = true` for all `a ∈ S`. -/
lemma eval_bigAndCircuit_eq_true_iff {α : Type*} (S : Finset α) (v : α → Bool) :
    (bigAndCircuit S).eval v = true ↔ ∀ a ∈ S, v a = true := by
  simp [bigAndCircuit, eval_listAndCircuit_eq_true_iff]

/-- Disjunction circuit over a finite set `S : Finset α`, of gate size `S.card`. -/
noncomputable def bigOrCircuit {α : Type*} (S : Finset α) : Circuit α :=
  listOrCircuit S.toList

/-- `bigOrCircuit S` has gate size `S.card`. -/
@[simp, grind =] lemma size_bigOrCircuit {α : Type*} (S : Finset α) :
    (bigOrCircuit S).size = S.card := by
  simp [bigOrCircuit]

/-- Over `Bool`, `bigOrCircuit S` evaluates to `true` iff `v a = true` for some `a ∈ S`. -/
lemma eval_bigOrCircuit_eq_true_iff {α : Type*} (S : Finset α) (v : α → Bool) :
    (bigOrCircuit S).eval v = true ↔ ∃ a ∈ S, v a = true := by
  simp [bigOrCircuit, eval_listOrCircuit_eq_true_iff]

/-- Single dynamic-programming step circuit updating Hamming-weight threshold indicators upon
reading one additional Boolean bit. -/
def atLeastStepCircuit (m : ℕ) :
    MultiCircuit (Fin (m + 1) ⊕ Unit) (Fin (m + 2)) :=
  MultiCircuit.ofCircuitFamily fun k : Fin (m + 2) ↦
    if _hk0 : k.val = 0 then Circuit.const true
    else if hklast : k.val = m + 1 then
      (Circuit.var (Sum.inl ⟨m, Nat.lt_succ_self m⟩)).inf (Circuit.var (Sum.inr ()))
    else
      (Circuit.var (Sum.inl ⟨k.val, by omega⟩)).sup
        ((Circuit.var (Sum.inl ⟨k.val - 1, by omega⟩)).inf (Circuit.var (Sum.inr ())))

/-- `atLeastStepCircuit m` has gate size at most $2 (m + 2)$. -/
lemma size_atLeastStepCircuit_le (m : ℕ) :
    (atLeastStepCircuit m).size ≤ 2 * (m + 2) := by
  rw [atLeastStepCircuit, MultiCircuit.size_ofCircuitFamily]
  calc ∑ k : Fin (m + 2), _ ≤ ∑ _k : Fin (m + 2), 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · by_cases hklast : k.val = m + 1
          · simp [hklast]
          · simp [hk0, hklast]
    _ = 2 * (m + 2) := by simp [mul_comm]

/-- Dynamic-programming multi-output circuit computing all Hamming-weight thresholds
`k ↦ decide (k.val ≤ hammingWeight v)` simultaneously on `Fin m → Bool` in $O(m^2)$ gates. -/
def atLeastTable : (m : ℕ) → MultiCircuit (Fin m) (Fin (m + 1))
  | 0 => MultiCircuit.constBool (fun _ ↦ true)
  | m + 1 =>
    (((atLeastTable m).mapInput (fun i : Fin m ↦ i.castSucc)).pair
      (MultiCircuit.relabel (fun _ : Unit ↦ Fin.last m))).comp (atLeastStepCircuit m)

/-- `atLeastTable m` has gate size at most $2 (m + 1)^2$. -/
lemma size_atLeastTable_le : (m : ℕ) → (atLeastTable m).size ≤ 2 * (m + 1) ^ 2
  | 0 => by simp [atLeastTable]
  | m + 1 => by
    simp only [atLeastTable, MultiCircuit.size_comp, MultiCircuit.size_pair,
      MultiCircuit.size_mapInput, MultiCircuit.size_relabel, add_zero]
    have hprev := size_atLeastTable_le m
    have hstep := size_atLeastStepCircuit_le m
    nlinarith

/-- Output `k` of `atLeastTable m` evaluates to `true` iff `k.val ≤ hammingWeight v`. -/
lemma eval_atLeastTable_eq_true_iff : (m : ℕ) → (v : Fin m → Bool) → (k : Fin (m + 1)) →
    (atLeastTable m).eval v k = true ↔ k.val ≤ hammingWeight v
  | 0, _, ⟨0, _⟩ => by simp [atLeastTable]
  | m + 1, v, k => by
    have hhw : hammingWeight v =
        hammingWeight (v ∘ Fin.castSucc) + (if v (Fin.last m) then 1 else 0) := by
      simp only [hammingWeight_def, Finset.card_filter]
      rw [Fin.sum_univ_castSucc]
      rfl
    simp only [atLeastTable, MultiCircuit.eval_comp, atLeastStepCircuit,
      MultiCircuit.eval_ofCircuitFamily]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceDIte]
      by_cases hklast : k.val = m + 1
      · simp only [hklast, ↓reduceDIte, Circuit.eval_inf, Circuit.eval_var,
          MultiCircuit.eval_pair, Sum.elim_inl, MultiCircuit.eval_mapInput, Sum.elim_inr,
          MultiCircuit.eval_relabel, Function.comp_apply, Bool.inf_eq_band, Bool.and_eq_true]
        rw [eval_atLeastTable_eq_true_iff m (v ∘ Fin.castSucc) ⟨m, Nat.lt_succ_self m⟩, hhw]
        have hle_m : hammingWeight (v ∘ Fin.castSucc) ≤ m := by
          simpa using hammingWeight_le_card (v ∘ Fin.castSucc)
        cases v (Fin.last m)
        · simp; omega
        · simp
      · simp only [hklast, ↓reduceDIte, Circuit.eval_sup, Circuit.eval_inf,
          Circuit.eval_var, MultiCircuit.eval_pair, Sum.elim_inl, MultiCircuit.eval_mapInput,
          Sum.elim_inr, MultiCircuit.eval_relabel, Function.comp_apply, Bool.sup_eq_bor,
          Bool.inf_eq_band, Bool.or_eq_true, Bool.and_eq_true]
        rw [eval_atLeastTable_eq_true_iff m (v ∘ Fin.castSucc) ⟨k.val, by omega⟩,
          eval_atLeastTable_eq_true_iff m (v ∘ Fin.castSucc) ⟨k.val - 1, by omega⟩, hhw]
        cases v (Fin.last m)
        · simp
        · simp; omega

/-- Single-output threshold circuit on `Fin m` computing `decide (k ≤ hammingWeight v)` in at most
$2 (m + 1)^2$ De Morgan gates. -/
def atLeastCircuit (m k : ℕ) : Circuit (Fin m) :=
  if hk : k ≤ m then (atLeastTable m).toCircuit ⟨k, Nat.lt_succ_of_le hk⟩
  else Circuit.const false

/-- `atLeastCircuit m k` has gate size at most $2 (m + 1)^2$. -/
lemma size_atLeastCircuit_le (m k : ℕ) : (atLeastCircuit m k).size ≤ 2 * (m + 1) ^ 2 := by
  by_cases hk : k ≤ m
  · simp only [atLeastCircuit, hk, ↓reduceDIte, MultiCircuit.size_toCircuit]
    exact size_atLeastTable_le m
  · simp [atLeastCircuit, hk]

/-- `atLeastCircuit m k` evaluates to `true` iff `k ≤ hammingWeight v`. -/
lemma eval_atLeastCircuit_eq_true_iff (m k : ℕ) (v : Fin m → Bool) :
    (atLeastCircuit m k).eval v = true ↔ k ≤ hammingWeight v := by
  by_cases hk : k ≤ m
  · simp only [atLeastCircuit, hk, ↓reduceDIte, MultiCircuit.eval_toCircuit]
    exact eval_atLeastTable_eq_true_iff m v ⟨k, Nat.lt_succ_of_le hk⟩
  · simp only [atLeastCircuit, hk, ↓reduceDIte, Circuit.eval_const_bool, Bool.false_eq_true,
      false_iff]
    have hle : hammingWeight v ≤ m := by simpa using hammingWeight_le_card v
    omega

end BooleanCircuit
