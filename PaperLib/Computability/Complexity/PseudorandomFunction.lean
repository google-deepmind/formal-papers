/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.MultiOutput
public import PaperLib.Computability.Complexity.Negligible

import PaperLib.Computability.Circuit.Defs.Combinators
import PaperLib.Computability.Circuit.ShannonCount
import Mathlib.Tactic.Ring

/-!
# Multi-Output Circuit Extensions, Oracle Distinguishers, and Pseudorandom Functions

This module develops multi-output straight-line De Morgan Boolean circuit combinators (extending
`BooleanCircuit.MultiCircuit` from `PaperLib/Computability/Circuit/MultiOutput.lean`), binary
wire codecs, randomized adaptive oracle circuits, and polynomial-size pseudorandom function (PRF)
security under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Multi-output circuit extensions (`BooleanCircuit.MultiCircuit`)**: coordinatewise size
   extraction (`hasCircuitSize_eval`), disjoint-input parallel product (`par`), finite-output
   multiplexer (`mux`), and truth-table DNF synthesis (`ofFiniteFun`).
2. **Binary wire codecs (`BitCodec`)**: fixed-width binary encodings and decodings with
   subset/global faithfulness (`IsFaithfulOn`, `IsFaithful`) and standard codecs for `Unit`,
   `Bool`, bitstrings, one-hot `Fin V`, equivalences, products, and bounded lists.
3. **Randomized adaptive Boolean oracle circuits (`OracleCircuit`)**: sequential stages of pure
   multi-output circuits, uniform coin-flip blocks, and adaptive oracle queries, with decoupled
   query/response wire universes `(WDom : Type u₁, WOut : Type u₂)`, resource counts, `PMF`
   semantics (`evalPMF`, `toDistinguisher`), context-wire threading (`liftLeft`), and zero-query
   compilation (`defaultCoinsCircuit`).
4. **PRF security and Shannon separation**: `IsPolyCircuitDistinguisherFamily`,
   `IsPRFIndistinguishableWith`, `IsPolyCircuitEval`, `IsSecurePRF`,
   `PseudorandomFunctionHypothesis`, unconditional security of ideal random functions and
   singleton-domain families, insecurity of constant families, and an unconditional
   Shannon-counting separation against polynomial-size oracle circuits.

## Main definitions

- `BooleanCircuit.MultiCircuit.par`, `BooleanCircuit.MultiCircuit.mux`,
  `BooleanCircuit.MultiCircuit.ofFiniteFun`: disjoint-input parallel product, finite multiplexer,
  and truth-table DNF synthesis for multi-output circuits.
- `Computability.BitCodec`, `Computability.BitCodec.defaultVal`,
  `Computability.BitCodec.IsFaithfulOn`, `Computability.BitCodec.IsFaithful`,
  `Computability.BitCodec.unit`, `Computability.BitCodec.bool`, `Computability.BitCodec.bits`,
  `Computability.BitCodec.fin`, `Computability.BitCodec.ofEquiv`, `Computability.BitCodec.prod`,
  `Computability.BitCodec.boundedList`: fixed-width binary wire codecs and faithfulness predicates.
- `Computability.OracleCircuit`, `Computability.OracleCircuit.gateCount`,
  `Computability.OracleCircuit.queryCount`, `Computability.OracleCircuit.coinCount`,
  `Computability.OracleCircuit.evalPMF`, `Computability.OracleCircuit.toDistinguisher`,
  `Computability.OracleCircuit.liftLeft`, `Computability.OracleCircuit.defaultCoinsCircuit`:
  randomized adaptive Boolean oracle circuits, resource counts, and `PMF` semantics.
- `Computability.IsPolyCircuitDistinguisherFamily`, `Computability.IsPRFIndistinguishableWith`,
  `Computability.IsPolyCircuitEval`, `Computability.IsSecurePRF`,
  `Computability.PseudorandomFunctionHypothesis`: polynomial-size oracle-circuit distinguishers,
  pseudorandom function security, and the PRF existence hypothesis.

## Main results

- `BooleanCircuit.MultiCircuit.hasCircuitSize_eval`, `BooleanCircuit.MultiCircuit.size_par`,
  `BooleanCircuit.MultiCircuit.eval_par`, `BooleanCircuit.MultiCircuit.size_mux`,
  `BooleanCircuit.MultiCircuit.eval_mux`, `BooleanCircuit.MultiCircuit.eval_ofFiniteFun`,
  `BooleanCircuit.MultiCircuit.size_ofFiniteFun_le`: coordinatewise size extraction and gate/eval
  laws for multi-output combinators.
- `Computability.BitCodec.isFaithful_unit`, `Computability.BitCodec.isFaithful_bool`,
  `Computability.BitCodec.isFaithful_bits`, `Computability.BitCodec.isFaithful_fin`,
  `Computability.BitCodec.isFaithful_ofEquiv`, `Computability.BitCodec.isFaithful_prod`,
  `Computability.BitCodec.isFaithfulOn_boundedList`: faithfulness of standard binary wire codecs.
- `Computability.OracleCircuit.evalPMF_liftLeft`,
  `Computability.OracleCircuit.hasCircuitSize_of_queryCount_eq_zero`: context-wire threading and
  zero-query circuit-size compilation bridge.
- `Computability.isPRFIndistinguishableWith_id`, `Computability.isSecurePRF_singleton_domain`,
  `Computability.not_isSecurePRF_const`,
  `Computability.exists_not_isPolyCircuitDistinguisherFamily`: unconditional PRF examples,
  insecurity of constant families, and Shannon-counting oracle-circuit separation.

## References

- O. Goldreich, S. Goldwasser, and S. Micali, "How to construct random functions", *J. ACM*
  **33** (1986), no. 4, 792–807, doi:10.1145/6490.6503.
- O. Goldreich, *Foundations of Cryptography*, Vol. 1: *Basic Tools*, Cambridge University Press,
  2001, Sections 1.3 and 3.6, ISBN 978-0-521-79172-4.
- J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, Chapman & Hall/CRC, 2008,
  ISBN 978-1-58488-551-1.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
- J. Håstad, R. Impagliazzo, L. A. Levin, and M. Luby, "A pseudorandom generator from any one-way
  function", *SIAM J. Comput.* **28** (1999), no. 4, 1364–1396.
* Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut, et al., *Feedback
  Coding Enables Inference-Time Covert Agentic Communication*, arXiv:2609.24994 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

universe u v u₁ u₂

/-! ### 1. Extensions to `BooleanCircuit.MultiCircuit` -/

namespace BooleanCircuit.MultiCircuit

section CoreExtensions

/-- Each output coordinate of `C : BooleanCircuit.MultiCircuit α β` has single-output De Morgan
circuit size at most `C.size`. -/
theorem hasCircuitSize_eval {α β B : Type*} [BooleanAlgebra B] (C : MultiCircuit α β) (b : β) :
    HasCircuitSize (fun v : α → B ↦ C.eval v b) C.size :=
  ⟨C.toCircuit b, (C.size_toCircuit b).le, fun v ↦ C.eval_toCircuit b v⟩

end CoreExtensions

section ParallelProduct

/-- Disjoint-input parallel product of `C₁ : MultiCircuit α₁ β₁` and `C₂ : MultiCircuit α₂ β₂`,
mapping inputs in `α₁ ⊕ α₂` to outputs in `β₁ ⊕ β₂`. -/
def par {α₁ α₂ β₁ β₂ : Type*} (C₁ : MultiCircuit α₁ β₁) (C₂ : MultiCircuit α₂ β₂) :
    MultiCircuit (α₁ ⊕ α₂) (β₁ ⊕ β₂) :=
  ((relabel Sum.inl).comp C₁).pair ((relabel Sum.inr).comp C₂)

/-- Definitional unfolding of `BooleanCircuit.MultiCircuit.par`. -/
lemma par_def {α₁ α₂ β₁ β₂ : Type*} (C₁ : MultiCircuit α₁ β₁) (C₂ : MultiCircuit α₂ β₂) :
    C₁.par C₂ = ((relabel Sum.inl).comp C₁).pair ((relabel Sum.inr).comp C₂) := by rfl

/-- Disjoint-input parallel product adds gate counts. -/
@[simp, grind =] theorem size_par {α₁ α₂ β₁ β₂ : Type*}
    (C₁ : MultiCircuit α₁ β₁) (C₂ : MultiCircuit α₂ β₂) :
    (C₁.par C₂).size = C₁.size + C₂.size := by
  simp [par]

/-- Evaluating `C₁.par C₂` on `Sum.elim v₁ v₂` evaluates `C₁` on `v₁` and `C₂` on `v₂`. -/
@[simp, grind =] theorem eval_par {α₁ α₂ β₁ β₂ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α₁ β₁) (C₂ : MultiCircuit α₂ β₂) (v₁ : α₁ → B) (v₂ : α₂ → B) :
    (C₁.par C₂).eval (Sum.elim v₁ v₂) = Sum.elim (C₁.eval v₁) (C₂.eval v₂) := by
  rw [par_def, eval_pair, eval_comp, eval_relabel, eval_comp, eval_relabel]
  rfl

end ParallelProduct

section MuxAndSynthesis

private def ofFinFamily {α : Type*} :
    (n : ℕ) → ((i : Fin n) → Circuit α) → MultiCircuit α (Fin n)
  | 0, _ => constBool Fin.elim0
  | n + 1, cs =>
      ((ofCircuit (cs 0)).pair (ofFinFamily n (fun i ↦ cs i.succ))).comp
        (relabel (Fin.cases (Sum.inl ()) Sum.inr))

private lemma size_ofFinFamily {α : Type*} :
    ∀ (n : ℕ) (cs : (i : Fin n) → Circuit α),
      (ofFinFamily n cs).size = ∑ i : Fin n, (cs i).size
  | 0, _ => by simp [ofFinFamily]
  | n + 1, cs => by simp [ofFinFamily, size_ofFinFamily n, Fin.sum_univ_succ]

private lemma eval_ofFinFamily {α : Type*} :
    ∀ (n : ℕ) (cs : (i : Fin n) → Circuit α) (v : α → Bool),
      (ofFinFamily n cs).eval v = fun i ↦ (cs i).eval v
  | 0, _, _ => by funext i; exact Fin.elim0 i
  | n + 1, cs, v => by
      simp only [ofFinFamily, eval_comp, eval_relabel, eval_pair, eval_ofFinFamily n _ v]
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [eval_ofCircuit]
      · simp

private def muxCoordCircuit {β : Type*} (b : β) : Circuit (Unit ⊕ (β ⊕ β)) :=
  let c := Circuit.var (Sum.inl ())
  (c.inf (Circuit.var (Sum.inr (Sum.inl b)))).sup
    (c.compl.inf (Circuit.var (Sum.inr (Sum.inr b))))

private lemma size_muxCoordCircuit {β : Type*} (b : β) : (muxCoordCircuit b).size = 4 := by
  simp [muxCoordCircuit, Circuit.size_sup, Circuit.size_inf, Circuit.size_compl, Circuit.size_var]

private lemma eval_muxCoordCircuit {β : Type*} (b : β) (w : Unit ⊕ (β ⊕ β) → Bool) :
    (muxCoordCircuit b).eval w =
      if w (Sum.inl ()) then w (Sum.inr (Sum.inl b)) else w (Sum.inr (Sum.inr b)) := by
  simp only [muxCoordCircuit, Circuit.eval_sup, Circuit.eval_inf, Circuit.eval_compl,
    Circuit.eval_var]
  cases w (Sum.inl ()) <;> simp

/-- Conditional multiplexer over a finite output index type `β`, selecting `tCirc` when `cond`
evaluates to `true` and `fCirc` when `cond` evaluates to `false`. -/
noncomputable def mux {α β : Type*} [Fintype β]
    (cond : Circuit α) (tCirc fCirc : MultiCircuit α β) : MultiCircuit α β :=
  let e := Fintype.equivFin β
  ((ofCircuit cond).pair (tCirc.pair fCirc)).comp
    ((ofFinFamily (Fintype.card β) (fun i ↦ muxCoordCircuit (e.symm i))).comp (relabel e))

/-- Exact gate count of `BooleanCircuit.MultiCircuit.mux`. -/
@[simp, grind =] theorem size_mux {α β : Type*} [Fintype β]
    (cond : Circuit α) (tCirc fCirc : MultiCircuit α β) :
    (mux cond tCirc fCirc).size = cond.size + tCirc.size + fCirc.size + 4 * Fintype.card β := by
  simp only [mux, size_comp, size_pair, size_ofCircuit, size_ofFinFamily, size_muxCoordCircuit,
    size_relabel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Upper bound on the gate count of `BooleanCircuit.MultiCircuit.mux`. -/
theorem size_mux_le {α β : Type*} [Fintype β]
    (cond : Circuit α) (tCirc fCirc : MultiCircuit α β) :
    (mux cond tCirc fCirc).size ≤ cond.size + tCirc.size + fCirc.size + 4 * Fintype.card β := by
  rw [size_mux]

/-- `BooleanCircuit.MultiCircuit.mux cond tCirc fCirc` selects between `tCirc.eval v` and
`fCirc.eval v` according to `cond.eval v`. -/
@[simp, grind =] theorem eval_mux {α β : Type*} [Fintype β]
    (cond : Circuit α) (tCirc fCirc : MultiCircuit α β) (v : α → Bool) :
    (mux cond tCirc fCirc).eval v = if cond.eval v then tCirc.eval v else fCirc.eval v := by
  dsimp only [mux]
  simp only [eval_comp, eval_relabel, eval_ofFinFamily, eval_pair]
  funext b
  simp only [Function.comp_apply, eval_muxCoordCircuit, Sum.elim_inl, Sum.elim_inr,
    Equiv.symm_apply_apply, eval_ofCircuit]
  cases cond.eval v <;> rfl

/-- Synthesizes a multi-output circuit for any function `f : (α → Bool) → (β → Bool)` over finite
wire alphabets via coordinatewise truth-table DNF synthesis. -/
noncomputable def ofFiniteFun {α β : Type*} [Fintype α] [Fintype β]
    (f : (α → Bool) → (β → Bool)) : MultiCircuit α β :=
  let e := Fintype.equivFin β
  (ofFinFamily (Fintype.card β) (fun i ↦ dnfCircuit (fun v ↦ f v (e.symm i)))).comp (relabel e)

/-- `BooleanCircuit.MultiCircuit.ofFiniteFun f` evaluates to `f v` at every assignment `v`. -/
@[simp, grind =] theorem eval_ofFiniteFun {α β : Type*} [Fintype α] [Fintype β]
    (f : (α → Bool) → (β → Bool)) (v : α → Bool) : (ofFiniteFun f).eval v = f v := by
  dsimp only [ofFiniteFun]
  simp only [eval_comp, eval_relabel, eval_ofFinFamily]
  funext b
  simp

/-- Gate-count bound for truth-table multi-output synthesis `ofFiniteFun`. -/
theorem size_ofFiniteFun_le {α β : Type*} [Fintype α] [Fintype β]
    (f : (α → Bool) → (β → Bool)) :
    (ofFiniteFun f).size ≤ Fintype.card β * (2 ^ Fintype.card α * (2 * Fintype.card α + 1)) := by
  classical
  simp only [ofFiniteFun, size_comp, size_relabel, add_zero, size_ofFinFamily]
  calc ∑ i : Fin (Fintype.card β),
        (dnfCircuit (fun v ↦ f v ((Fintype.equivFin β).symm i))).size
      ≤ ∑ _i : Fin (Fintype.card β), (2 ^ Fintype.card α * (2 * Fintype.card α + 1)) :=
        Finset.sum_le_sum fun i _ ↦ (size_dnfCircuit_le _).trans
          (Nat.mul_le_mul_right _ <| by
            rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype_le _).trans_eq (by simp))
    _ = Fintype.card β * (2 ^ Fintype.card α * (2 * Fintype.card α + 1)) := by simp

end MuxAndSynthesis

end BooleanCircuit.MultiCircuit

namespace Computability

/-! ### 2. Binary Wire Codecs (`BitCodec`) -/

/-- A fixed-width binary wire codec for values in `X`, consisting of bit width `width`, encoder
`encode`, and total decoder `decode`. -/
structure BitCodec (X : Type u) where
  /-- Number of binary wires used by the representation. -/
  width : ℕ
  /-- Binary wire encoder `X → (Fin width → Bool)`. -/
  encode : X → (Fin width → Bool)
  /-- Total binary wire decoder `(Fin width → Bool) → X`. -/
  decode : (Fin width → Bool) → X

namespace BitCodec

section Faithfulness
variable {X : Type u} {Y : Type v}

/-- Default value decoded from the all-`false` wire vector. -/
def defaultVal (c : BitCodec X) : X := c.decode (fun _ ↦ false)

/-- Definitional unfolding of `BitCodec.defaultVal`. -/
theorem defaultVal_def (c : BitCodec X) : c.defaultVal = c.decode (fun _ ↦ false) := by rfl

/-- A codec `c` is faithful on `S : Set X` if `c.decode (c.encode x) = x` for every `x ∈ S`. -/
def IsFaithfulOn (c : BitCodec X) (S : Set X) : Prop := ∀ x ∈ S, c.decode (c.encode x) = x

/-- Propositional equality unfolding `BitCodec.IsFaithfulOn`. -/
theorem isFaithfulOn_def (c : BitCodec X) (S : Set X) :
    c.IsFaithfulOn S = ∀ x ∈ S, c.decode (c.encode x) = x := by rfl

/-- Logical equivalence unfolding `BitCodec.IsFaithfulOn`. -/
@[simp] theorem isFaithfulOn_iff {c : BitCodec X} {S : Set X} :
    c.IsFaithfulOn S ↔ ∀ x ∈ S, c.decode (c.encode x) = x := by rfl

/-- A codec `c` is globally faithful if `c.decode` is a left inverse to `c.encode`. -/
def IsFaithful (c : BitCodec X) : Prop := Function.LeftInverse c.decode c.encode

/-- Propositional equality unfolding `BitCodec.IsFaithful`. -/
theorem isFaithful_def (c : BitCodec X) :
    c.IsFaithful = Function.LeftInverse c.decode c.encode := by rfl

/-- Logical equivalence unfolding `BitCodec.IsFaithful`. -/
@[simp] theorem isFaithful_iff {c : BitCodec X} :
    c.IsFaithful ↔ ∀ x : X, c.decode (c.encode x) = x := by rfl

/-- Global faithfulness implies faithfulness on every subset `S : Set X`. -/
theorem IsFaithful.isFaithfulOn {c : BitCodec X} (hc : c.IsFaithful) (S : Set X) :
    c.IsFaithfulOn S := fun x _ ↦ hc x

end Faithfulness

section StandardCodecs

/-- Zero-width codec for `Unit`. -/
@[expose] def unit : BitCodec Unit where width := 0; encode _ := Fin.elim0; decode _ := ()

/-- Width of `BitCodec.unit` is `0`. -/
@[simp] theorem width_unit : BitCodec.unit.width = 0 := by rfl

/-- Encoding under `BitCodec.unit` eliminates over `Fin 0`. -/
@[simp] theorem encode_unit_apply (x : Unit) (i : Fin 0) :
    BitCodec.unit.encode x i = Fin.elim0 i := by rfl

/-- Decoding under `BitCodec.unit` returns `()`. -/
@[simp] theorem decode_unit_apply (w : Fin 0 → Bool) :
    BitCodec.unit.decode w = () := by rfl

/-- `BitCodec.unit` is globally faithful. -/
theorem isFaithful_unit : BitCodec.unit.IsFaithful := by intro ⟨⟩; rfl

/-- Width-`1` codec for `Bool`. -/
@[expose] def bool : BitCodec Bool where width := 1; encode b _ := b; decode w := w 0

/-- Width of `BitCodec.bool` is `1`. -/
@[simp] theorem width_bool : BitCodec.bool.width = 1 := by rfl

/-- Encoding under `BitCodec.bool` broadcasts the Boolean bit. -/
@[simp] theorem encode_bool_apply (b : Bool) (i : Fin 1) :
    BitCodec.bool.encode b i = b := by rfl

/-- Decoding under `BitCodec.bool` reads wire `0`. -/
@[simp] theorem decode_bool_apply (w : Fin 1 → Bool) :
    BitCodec.bool.decode w = w 0 := by rfl

/-- `BitCodec.bool` is globally faithful. -/
theorem isFaithful_bool : BitCodec.bool.IsFaithful := by intro _; rfl

/-- Tautological width-`m` codec for `m`-bit strings `Fin m → Bool`. -/
@[expose] def bits (m : ℕ) : BitCodec (Fin m → Bool) where
  width := m; encode := _root_.id; decode := _root_.id

/-- Width of `BitCodec.bits m` is `m`. -/
@[simp] theorem width_bits (m : ℕ) : (BitCodec.bits m).width = m := by rfl

/-- Encoding under `BitCodec.bits m` is the identity. -/
@[simp] theorem encode_bits_apply (m : ℕ) (x : Fin m → Bool) :
    (BitCodec.bits m).encode x = x := by rfl

/-- Decoding under `BitCodec.bits m` is the identity. -/
@[simp] theorem decode_bits_apply (m : ℕ) (x : Fin m → Bool) :
    (BitCodec.bits m).decode x = x := by rfl

/-- `BitCodec.bits m` is globally faithful. -/
theorem isFaithful_bits (m : ℕ) : (BitCodec.bits m).IsFaithful := by intro _; rfl

/-- One-hot width-`V` codec for `Fin V` (`V > 0`). -/
@[expose] def fin (V : ℕ) [NeZero V] : BitCodec (Fin V) where
  width := V; encode i j := decide (j = i)
  decode w := let s := ∑ j : Fin V, if w j then j.val else 0
    if h : s < V then ⟨s, h⟩ else ⟨0, NeZero.pos V⟩

/-- Width of `BitCodec.fin V` is `V`. -/
@[simp] theorem width_fin (V : ℕ) [NeZero V] : (BitCodec.fin V).width = V := by rfl

/-- Pointwise encoding under one-hot `BitCodec.fin V`. -/
@[simp] theorem encode_fin_apply (V : ℕ) [NeZero V] (i j : Fin V) :
    (BitCodec.fin V).encode i j = decide (j = i) := by rfl

/-- One-hot codec `BitCodec.fin V` is globally faithful. -/
theorem isFaithful_fin (V : ℕ) [NeZero V] : (BitCodec.fin V).IsFaithful := by
  intro i; dsimp [fin]
  have hsum : (∑ j : Fin V, if decide (j = i) = true then j.val else 0) = i.val := by simp
  simp only [hsum, i.isLt, ↓reduceDIte]

/-- Transports a `BitCodec Y` across an equivalence `e : X ≃ Y`. -/
@[expose] def ofEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (c : BitCodec Y) : BitCodec X where
  width := c.width; encode x := c.encode (e x); decode w := e.symm (c.decode w)

/-- Transporting along an equivalence preserves bit width. -/
@[simp] theorem width_ofEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (c : BitCodec Y) :
    (BitCodec.ofEquiv e c).width = c.width := by rfl

/-- Encoding under `BitCodec.ofEquiv e c` pushes forward along `e`. -/
@[simp] theorem encode_ofEquiv_apply {X : Type u} {Y : Type v} (e : X ≃ Y) (c : BitCodec Y)
    (x : X) : (BitCodec.ofEquiv e c).encode x = c.encode (e x) := by rfl

/-- Decoding under `BitCodec.ofEquiv e c` pulls back along `e.symm`. -/
@[simp] theorem decode_ofEquiv_apply {X : Type u} {Y : Type v} (e : X ≃ Y) (c : BitCodec Y)
    (w : Fin c.width → Bool) : (BitCodec.ofEquiv e c).decode w = e.symm (c.decode w) := by rfl

/-- `BitCodec.ofEquiv e c` is faithful whenever `c` is faithful. -/
theorem isFaithful_ofEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) {c : BitCodec Y}
    (hc : c.IsFaithful) : (BitCodec.ofEquiv e c).IsFaithful := by intro x; simp [ofEquiv, hc (e x)]

/-- Product codec concatenating the wire blocks of `c₁ : BitCodec X` and `c₂ : BitCodec Y`. -/
@[expose] def prod {X : Type u} {Y : Type v} (c₁ : BitCodec X) (c₂ : BitCodec Y) :
    BitCodec (X × Y) where
  width := c₁.width + c₂.width
  encode p i := if h : i.val < c₁.width then c₁.encode p.1 ⟨i.val, h⟩
    else c₂.encode p.2 ⟨i.val - c₁.width, by omega⟩
  decode w := (c₁.decode (fun i ↦ w ⟨i.val, by omega⟩),
    c₂.decode (fun j ↦ w ⟨c₁.width + j.val, by omega⟩))

/-- Width of `BitCodec.prod c₁ c₂` is `c₁.width + c₂.width`. -/
@[simp] theorem width_prod {X : Type u} {Y : Type v} (c₁ : BitCodec X) (c₂ : BitCodec Y) :
    (BitCodec.prod c₁ c₂).width = c₁.width + c₂.width := by rfl

/-- Pointwise encoding under `BitCodec.prod c₁ c₂`. -/
@[simp] theorem encode_prod_apply {X : Type u} {Y : Type v} (c₁ : BitCodec X) (c₂ : BitCodec Y)
    (p : X × Y) (i : Fin (c₁.width + c₂.width)) :
    (BitCodec.prod c₁ c₂).encode p i =
      if h : i.val < c₁.width then c₁.encode p.1 ⟨i.val, h⟩
      else c₂.encode p.2 ⟨i.val - c₁.width, by omega⟩ := by rfl

/-- Decoding under `BitCodec.prod c₁ c₂`. -/
@[simp] theorem decode_prod_apply {X : Type u} {Y : Type v} (c₁ : BitCodec X) (c₂ : BitCodec Y)
    (w : Fin (c₁.width + c₂.width) → Bool) :
    (BitCodec.prod c₁ c₂).decode w =
      (c₁.decode (fun i ↦ w ⟨i.val, by omega⟩),
        c₂.decode (fun j ↦ w ⟨c₁.width + j.val, by omega⟩)) := by rfl

/-- `BitCodec.prod c₁ c₂` is faithful whenever both `c₁` and `c₂` are faithful. -/
theorem isFaithful_prod {X : Type u} {Y : Type v} {c₁ : BitCodec X} {c₂ : BitCodec Y}
    (hc₁ : c₁.IsFaithful) (hc₂ : c₂.IsFaithful) : (BitCodec.prod c₁ c₂).IsFaithful := by
  rintro ⟨x, y⟩; dsimp [prod]
  have h₁ : (fun i : Fin c₁.width ↦ if h : i.val < c₁.width then c₁.encode x ⟨i.val, h⟩
      else c₂.encode y ⟨i.val - c₁.width, by omega⟩) = c₁.encode x := by ext i; simp [i.isLt]
  have h₂ : (fun j : Fin c₂.width ↦ if h : c₁.width + j.val < c₁.width then
      c₁.encode x ⟨c₁.width + j.val, h⟩ else c₂.encode y ⟨c₁.width + j.val - c₁.width, by omega⟩) =
      c₂.encode y := by
    ext j; have hnot : ¬ c₁.width + j.val < c₁.width := by omega
    simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp only; omega
  rw [h₁, h₂, hc₁ x, hc₂ y]

private lemma slot_offset_lt {B m : ℕ} (q : Fin B) (r : ℕ) (hr : r < 1 + m) :
    q.val * (1 + m) + r < B * (1 + m) := by
  calc q.val * (1 + m) + r < q.val * (1 + m) + (1 + m) := by omega
    _ = (q.val + 1) * (1 + m) := by ring
    _ ≤ B * (1 + m) := Nat.mul_le_mul_right (1 + m) q.isLt

private lemma slot_offset_div {m : ℕ} (q r : ℕ) (hr : r < 1 + m) :
    (q * (1 + m) + r) / (1 + m) = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 1 + m), Nat.div_eq_of_lt hr, zero_add]

private lemma slot_offset_mod {m : ℕ} (q r : ℕ) (hr : r < 1 + m) :
    (q * (1 + m) + r) % (1 + m) = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private def encodeSlot {X : Type u} (c : BitCodec X) : Option X → ℕ → Bool
  | none, _ => false | some _, 0 => true
  | some x, r + 1 => if h : r < c.width then c.encode x ⟨r, h⟩ else false

private lemma encodeSlot_slot {X : Type u} (c : BitCodec X) (xs : List X) (q r : ℕ)
    (hr : r < 1 + c.width) :
    encodeSlot c xs[(q * (1 + c.width) + r) / (1 + c.width)]?
      ((q * (1 + c.width) + r) % (1 + c.width)) = encodeSlot c xs[q]? r := by
  rw [slot_offset_div q r hr, slot_offset_mod q r hr]

private def decodeSlot {X : Type u} (B : ℕ) (c : BitCodec X) (w : Fin (B * (1 + c.width)) → Bool)
    (q : Fin B) : Option X :=
  if w ⟨q.val * (1 + c.width), slot_offset_lt q 0 (by omega)⟩ then
    some (c.decode fun j : Fin c.width ↦
      w ⟨q.val * (1 + c.width) + (j.val + 1), slot_offset_lt q (j.val + 1) (by omega)⟩)
  else none

/-- Fixed-width codec for lists of length at most `B`, encoding each of the `B` slots as a
`true`/`false` presence bit followed by `c.width` payload bits. -/
@[expose] def boundedList {X : Type u} (B : ℕ) (c : BitCodec X) :
    BitCodec (List X) where
  width := B * (1 + c.width)
  encode xs idx :=
    match xs[idx.val / (1 + c.width)]? with
    | none => false
    | some x =>
        if hmod : idx.val % (1 + c.width) = 0 then true
        else c.encode x ⟨idx.val % (1 + c.width) - 1, by
          have hlt := Nat.mod_lt idx.val (by omega : 0 < 1 + c.width)
          omega⟩
  decode w := (List.finRange B).filterMap fun q ↦
    if w ⟨q.val * (1 + c.width), by
        calc q.val * (1 + c.width) < (q.val + 1) * (1 + c.width) := by
              rw [Nat.add_mul, one_mul]; omega
          _ ≤ B * (1 + c.width) := Nat.mul_le_mul_right _ q.isLt⟩ then
      some (c.decode fun j : Fin c.width ↦
        w ⟨q.val * (1 + c.width) + (j.val + 1), by
          calc q.val * (1 + c.width) + (j.val + 1)
              < q.val * (1 + c.width) + (1 + c.width) := by have := j.isLt; omega
            _ = (q.val + 1) * (1 + c.width) := by rw [Nat.add_mul, one_mul]
            _ ≤ B * (1 + c.width) := Nat.mul_le_mul_right _ q.isLt⟩)
    else none

/-- Width of `BitCodec.boundedList B c` is `B * (1 + c.width)`. -/
@[simp] theorem width_boundedList {X : Type u} (B : ℕ) (c : BitCodec X) :
    (BitCodec.boundedList B c).width = B * (1 + c.width) := by rfl

/-- Pointwise encoding under `BitCodec.boundedList B c`. -/
@[simp] theorem encode_boundedList_apply {X : Type u} (B : ℕ) (c : BitCodec X)
    (xs : List X) (idx : Fin (B * (1 + c.width))) :
    (BitCodec.boundedList B c).encode xs idx =
      match xs[idx.val / (1 + c.width)]? with
      | none => false
      | some x =>
          if hmod : idx.val % (1 + c.width) = 0 then true
          else c.encode x ⟨idx.val % (1 + c.width) - 1, by
            have hlt := Nat.mod_lt idx.val (by omega : 0 < 1 + c.width)
            omega⟩ := by rfl

private lemma filterMap_finRange_getElem? {X : Type u} :
    ∀ (B : ℕ) (xs : List X), xs.length ≤ B →
      (List.finRange B).filterMap (fun q : Fin B ↦ xs[q.val]?) = xs
  | 0, xs, hlen => by cases xs with | nil => rfl | cons _ _ => simp at hlen
  | B + 1, [], _ => by simp
  | B + 1, x :: xs, hlen => by
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Function.comp_def, Fin.val_succ,
        List.getElem?_cons_succ]
      congr 1; exact filterMap_finRange_getElem? B xs (by simpa using hlen)

/-- Whenever `c` is globally faithful, `BitCodec.boundedList B c` is faithful on all lists of
length at most `B`. -/
theorem isFaithfulOn_boundedList {X : Type u} (B : ℕ) {c : BitCodec X} (hc : c.IsFaithful) :
    (BitCodec.boundedList B c).IsFaithfulOn { xs : List X | xs.length ≤ B } := by
  intro xs hxs
  have henc_eq : (BitCodec.boundedList B c).encode xs =
      fun idx : Fin (B * (1 + c.width)) ↦
        encodeSlot c xs[idx.val / (1 + c.width)]? (idx.val % (1 + c.width)) := by
    ext idx
    dsimp [BitCodec.boundedList]
    cases xs[idx.val / (1 + c.width)]? with
    | none => rfl
    | some x =>
      have hlt := Nat.mod_lt idx.val (by omega : 0 < 1 + c.width)
      by_cases h0 : idx.val % (1 + c.width) = 0
      · simp [h0, encodeSlot]
      · have hsucc : idx.val % (1 + c.width) = (idx.val % (1 + c.width) - 1) + 1 := by omega
        have hr : idx.val % (1 + c.width) - 1 < c.width := by omega
        dsimp only
        simp only [h0, ↓reduceDIte]
        conv_rhs => rw [hsucc]
        simp [encodeSlot, hr]
  change (List.finRange B).filterMap
    (decodeSlot B c ((BitCodec.boundedList B c).encode xs)) = xs
  rw [henc_eq]
  have hslot : ∀ q : Fin B, decodeSlot B c (fun idx ↦
      encodeSlot c xs[idx.val / (1 + c.width)]? (idx.val % (1 + c.width))) q = xs[q.val]? := by
    intro q; dsimp [decodeSlot]
    have h0 : encodeSlot c xs[(q.val * (1 + c.width)) / (1 + c.width)]?
        ((q.val * (1 + c.width)) % (1 + c.width)) = encodeSlot c xs[q.val]? 0 := by
      simpa only [Nat.add_zero] using encodeSlot_slot c xs q.val 0 (by omega)
    simp only [h0]
    cases hget : xs[q.val]? with
    | none => simp [encodeSlot]
    | some x =>
      simp only [encodeSlot, ↓reduceIte, Option.some.injEq]
      have hbits : (fun j : Fin c.width ↦
          encodeSlot c xs[(q.val * (1 + c.width) + (j.val + 1)) / (1 + c.width)]?
            ((q.val * (1 + c.width) + (j.val + 1)) % (1 + c.width))) = c.encode x := by
        ext j; rw [encodeSlot_slot c xs q.val (j.val + 1) (by omega), hget]
        simp [encodeSlot, j.isLt]
      exact (congrArg c.decode hbits).trans (hc x)
  rw [List.filterMap_congr rfl (fun q _ ↦ hslot q)]; exact filterMap_finRange_getElem? B xs hxs

end StandardCodecs

end BitCodec

/-! ### 3. Randomized Adaptive Boolean Oracle Circuits (`OracleCircuit`) -/

/-- Randomized adaptive Boolean oracle circuit with query input wire alphabet `WDom` and oracle
response wire alphabet `WOut`, transforming initial wires `α` into final wires `β`. -/
inductive OracleCircuit (WDom : Type u₁) (WOut : Type u₂) :
    Type u₂ → Type u₂ → Type (max u₁ u₂ + 1) where
  /-- Pure deterministic multi-output circuit stage. -/
  | pure {α β : Type u₂} (C : BooleanCircuit.MultiCircuit α β) : OracleCircuit WDom WOut α β
  /-- Appends `n` fresh independent uniform random bits to the current wire state. -/
  | coin {α : Type u₂} (n : ℕ) : OracleCircuit WDom WOut α (α ⊕ ULift.{u₂} (Fin n))
  /-- Evaluates `qCirc` on the current wire state, queries the oracle, and appends the response. -/
  | query {α : Type u₂} (qCirc : BooleanCircuit.MultiCircuit α WDom) :
      OracleCircuit WDom WOut α (α ⊕ WOut)
  /-- Sequential composition of two oracle-circuit stages. -/
  | seq {α β γ : Type u₂} (P₁ : OracleCircuit WDom WOut α β)
      (P₂ : OracleCircuit WDom WOut β γ) : OracleCircuit WDom WOut α γ

namespace OracleCircuit

section Resources
variable {WDom : Type u₁} {WOut : Type u₂}

/-- Total number of De Morgan Boolean gates across all stages of `P`. -/
def gateCount : ∀ {α β : Type u₂}, OracleCircuit WDom WOut α β → ℕ
  | _, _, .pure C => C.size | _, _, .coin _ => 0
  | _, _, .query qCirc => qCirc.size | _, _, .seq P₁ P₂ => P₁.gateCount + P₂.gateCount

/-- Gate count of `OracleCircuit.pure C` is `C.size`. -/
@[simp] theorem gateCount_pure {α β : Type u₂} (C : BooleanCircuit.MultiCircuit α β) :
    (OracleCircuit.pure (WDom := WDom) (WOut := WOut) C).gateCount = C.size := by rfl

/-- Gate count of `OracleCircuit.coin n` is `0`. -/
@[simp] theorem gateCount_coin {α : Type u₂} (n : ℕ) :
    (OracleCircuit.coin (WDom := WDom) (WOut := WOut) (α := α) n).gateCount = 0 := by rfl

/-- Gate count of `OracleCircuit.query qCirc` is `qCirc.size`. -/
@[simp] theorem gateCount_query {α : Type u₂} (qCirc : BooleanCircuit.MultiCircuit α WDom) :
    (OracleCircuit.query (WOut := WOut) qCirc).gateCount = qCirc.size := by rfl

/-- Gate count of `OracleCircuit.seq P₁ P₂` adds stage gate counts. -/
@[simp] theorem gateCount_seq {α β γ : Type u₂} (P₁ : OracleCircuit WDom WOut α β)
    (P₂ : OracleCircuit WDom WOut β γ) :
    (P₁.seq P₂).gateCount = P₁.gateCount + P₂.gateCount := by rfl

/-- Total number of oracle queries issued across all stages of `P`. -/
def queryCount : ∀ {α β : Type u₂}, OracleCircuit WDom WOut α β → ℕ
  | _, _, .pure _ => 0 | _, _, .coin _ => 0
  | _, _, .query _ => 1 | _, _, .seq P₁ P₂ => P₁.queryCount + P₂.queryCount

/-- Query count of `OracleCircuit.pure C` is `0`. -/
@[simp] theorem queryCount_pure {α β : Type u₂} (C : BooleanCircuit.MultiCircuit α β) :
    (OracleCircuit.pure (WDom := WDom) (WOut := WOut) C).queryCount = 0 := by rfl

/-- Query count of `OracleCircuit.coin n` is `0`. -/
@[simp] theorem queryCount_coin {α : Type u₂} (n : ℕ) :
    (OracleCircuit.coin (WDom := WDom) (WOut := WOut) (α := α) n).queryCount = 0 := by rfl

/-- Query count of `OracleCircuit.query qCirc` is `1`. -/
@[simp] theorem queryCount_query {α : Type u₂} (qCirc : BooleanCircuit.MultiCircuit α WDom) :
    (OracleCircuit.query (WOut := WOut) qCirc).queryCount = 1 := by rfl

/-- Query count of `OracleCircuit.seq P₁ P₂` adds stage query counts. -/
@[simp] theorem queryCount_seq {α β γ : Type u₂} (P₁ : OracleCircuit WDom WOut α β)
    (P₂ : OracleCircuit WDom WOut β γ) :
    (P₁.seq P₂).queryCount = P₁.queryCount + P₂.queryCount := by rfl

/-- Total number of random coin bits sampled across all stages of `P`. -/
def coinCount : ∀ {α β : Type u₂}, OracleCircuit WDom WOut α β → ℕ
  | _, _, .pure _ => 0 | _, _, .coin n => n
  | _, _, .query _ => 0 | _, _, .seq P₁ P₂ => P₁.coinCount + P₂.coinCount

/-- Coin count of `OracleCircuit.pure C` is `0`. -/
@[simp] theorem coinCount_pure {α β : Type u₂} (C : BooleanCircuit.MultiCircuit α β) :
    (OracleCircuit.pure (WDom := WDom) (WOut := WOut) C).coinCount = 0 := by rfl

/-- Coin count of `OracleCircuit.coin n` is `n`. -/
@[simp] theorem coinCount_coin {α : Type u₂} (n : ℕ) :
    (OracleCircuit.coin (WDom := WDom) (WOut := WOut) (α := α) n).coinCount = n := by rfl

/-- Coin count of `OracleCircuit.query qCirc` is `0`. -/
@[simp] theorem coinCount_query {α : Type u₂} (qCirc : BooleanCircuit.MultiCircuit α WDom) :
    (OracleCircuit.query (WOut := WOut) qCirc).coinCount = 0 := by rfl

/-- Coin count of `OracleCircuit.seq P₁ P₂` adds stage coin counts. -/
@[simp] theorem coinCount_seq {α β γ : Type u₂} (P₁ : OracleCircuit WDom WOut α β)
    (P₂ : OracleCircuit WDom WOut β γ) :
    (P₁.seq P₂).coinCount = P₁.coinCount + P₂.coinCount := by rfl

end Resources

section Semantics
variable {WDom : Type u₁} {WOut : Type u₂}

/-- Probability mass function on output wire assignments `β → Bool` induced by running `P` on
initial wire assignment `v : α → Bool` against oracle `O : Dom → Out` via wire codecs `decDom` and
`encOut`. -/
noncomputable def evalPMF {Dom Out : Type*} (decDom : (WDom → Bool) → Dom)
    (encOut : Out → (WOut → Bool)) (O : Dom → Out) :
    ∀ {α β : Type u₂}, OracleCircuit WDom WOut α β → (α → Bool) → PMF (β → Bool)
  | _, _, .pure C => fun v ↦ PMF.pure (C.eval v)
  | _, _, .coin n => fun v ↦ (PMF.uniformFintype (ULift.{u₂} (Fin n) → Bool)).map (Sum.elim v)
  | _, _, .query qCirc => fun v ↦ PMF.pure (Sum.elim v (encOut (O (decDom (qCirc.eval v)))))
  | _, _, .seq P₁ P₂ => fun v ↦ (P₁.evalPMF decDom encOut O v).bind (P₂.evalPMF decDom encOut O)

section
variable {Dom Out : Type*} (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
  (O : Dom → Out)

/-- Semantics of `OracleCircuit.pure C` at valuation `v`. -/
@[simp] theorem evalPMF_pure {α β : Type u₂} (C : BooleanCircuit.MultiCircuit α β)
    (v : α → Bool) :
    (OracleCircuit.pure (WDom := WDom) (WOut := WOut) C).evalPMF decDom encOut O v =
      PMF.pure (C.eval v) := by rfl

/-- Semantics of `OracleCircuit.coin n` at valuation `v`. -/
@[simp] theorem evalPMF_coin {α : Type u₂} (n : ℕ) (v : α → Bool) :
    (OracleCircuit.coin (WDom := WDom) (WOut := WOut) n).evalPMF decDom encOut O v =
      (PMF.uniformFintype (ULift.{u₂} (Fin n) → Bool)).map (Sum.elim v) := by rfl

/-- Semantics of `OracleCircuit.query qCirc` at valuation `v`. -/
@[simp] theorem evalPMF_query {α : Type u₂} (qCirc : BooleanCircuit.MultiCircuit α WDom)
    (v : α → Bool) :
    (OracleCircuit.query (WOut := WOut) qCirc).evalPMF decDom encOut O v =
      PMF.pure (Sum.elim v (encOut (O (decDom (qCirc.eval v))))) := by rfl

/-- Semantics of `OracleCircuit.seq P₁ P₂` at valuation `v`. -/
@[simp] theorem evalPMF_seq {α β γ : Type u₂} (P₁ : OracleCircuit WDom WOut α β)
    (P₂ : OracleCircuit WDom WOut β γ) (v : α → Bool) :
    (P₁.seq P₂).evalPMF decDom encOut O v =
      (P₁.evalPMF decDom encOut O v).bind (P₂.evalPMF decDom encOut O) := by rfl

/-- Converts a closed single-bit-output oracle circuit
`OracleCircuit WDom WOut PEmpty.{u₂ + 1} PUnit.{u₂ + 1}` into a Boolean oracle distinguisher
`(Dom → Out) → PMF Bool`. -/
noncomputable def toDistinguisher (P : OracleCircuit WDom WOut PEmpty.{u₂ + 1} PUnit.{u₂ + 1}) :
    PMF Bool := (P.evalPMF decDom encOut O PEmpty.elim).map (fun w ↦ w PUnit.unit)

/-- Definitional unfolding of `OracleCircuit.toDistinguisher`. -/
theorem toDistinguisher_def (P : OracleCircuit WDom WOut PEmpty.{u₂ + 1} PUnit.{u₂ + 1}) :
    P.toDistinguisher decDom encOut O =
      (P.evalPMF decDom encOut O PEmpty.elim).map (fun w ↦ w PUnit.unit) := by rfl

end

private lemma sum_elim_comp_sumAssocInv {γ α δ : Type*}
    (g : γ → Bool) (a : α → Bool) (d : δ → Bool) :
    Sum.elim (Sum.elim g a) d ∘ (fun t : γ ⊕ (α ⊕ δ) ↦
      t.elim (fun y ↦ Sum.inl (Sum.inl y))
        (fun xz ↦ xz.elim (fun x ↦ Sum.inl (Sum.inr x)) Sum.inr)) =
      Sum.elim g (Sum.elim a d) := by
  ext t; rcases t with y | (x | z) <;> rfl

/-- Threads passive context wires `γ` untouched alongside an `OracleCircuit WDom WOut α β`. -/
@[expose] def liftLeft (γ : Type u₂) :
    ∀ {α β : Type u₂}, OracleCircuit WDom WOut α β → OracleCircuit WDom WOut (γ ⊕ α) (γ ⊕ β)
  | _, _, .pure C => .pure ((BooleanCircuit.MultiCircuit.id γ).par C)
  | _, _, .coin n => (OracleCircuit.coin n).seq
      (.pure (BooleanCircuit.MultiCircuit.relabel (fun t ↦
        t.elim (fun y ↦ Sum.inl (Sum.inl y))
          (fun xz ↦ xz.elim (fun x ↦ Sum.inl (Sum.inr x)) Sum.inr))))
  | _, _, .query qCirc =>
      (OracleCircuit.query ((BooleanCircuit.MultiCircuit.relabel Sum.inr).comp qCirc)).seq
        (.pure (BooleanCircuit.MultiCircuit.relabel (fun t ↦
          t.elim (fun y ↦ Sum.inl (Sum.inl y))
            (fun xz ↦ xz.elim (fun x ↦ Sum.inl (Sum.inr x)) Sum.inr))))
  | _, _, .seq P₁ P₂ => (P₁.liftLeft γ).seq (P₂.liftLeft γ)

/-- `OracleCircuit.liftLeft` preserves `gateCount` with zero gate overhead. -/
@[simp] theorem gateCount_liftLeft (γ : Type u₂) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) :
    (P.liftLeft γ).gateCount = P.gateCount := by induction P <;> simp [liftLeft, *]

/-- `OracleCircuit.liftLeft` preserves `queryCount`. -/
@[simp] theorem queryCount_liftLeft (γ : Type u₂) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) :
    (P.liftLeft γ).queryCount = P.queryCount := by induction P <;> simp [liftLeft, *]

/-- `OracleCircuit.liftLeft` preserves `coinCount`. -/
@[simp] theorem coinCount_liftLeft (γ : Type u₂) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) :
    (P.liftLeft γ).coinCount = P.coinCount := by induction P <;> simp [liftLeft, *]

/-- Semantics of `OracleCircuit.liftLeft`: passive context wires `g : γ → Bool` pass through
untouched while the right wire block evolves according to `P.evalPMF`. -/
@[simp] theorem evalPMF_liftLeft {Dom Out : Type*} (decDom : (WDom → Bool) → Dom)
    (encOut : Out → (WOut → Bool)) (O : Dom → Out) (γ : Type u₂) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) (g : γ → Bool) (a : α → Bool) :
    (P.liftLeft γ).evalPMF decDom encOut O (Sum.elim g a) =
      (P.evalPMF decDom encOut O a).map (Sum.elim g) := by
  induction P with
  | pure C => simp [liftLeft, PMF.pure_map]
  | coin n =>
    simp only [liftLeft, evalPMF_seq, evalPMF_coin]; rw [PMF.bind_map, PMF.map_comp]
    congr 1; funext c; simp [sum_elim_comp_sumAssocInv]
  | query qCirc =>
    simp only [liftLeft, evalPMF_seq, evalPMF_query, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_relabel, PMF.pure_bind, evalPMF_pure, PMF.pure_map]
    have hcomp : Sum.elim g a ∘ Sum.inr = a := by ext x; rfl
    rw [hcomp, sum_elim_comp_sumAssocInv]
  | seq P₁ P₂ ih₁ ih₂ =>
    simp only [liftLeft, evalPMF_seq, ih₁, PMF.bind_map]
    rw [PMF.map_bind]; congr 1; funext b; exact ih₂ b

/-- Compiles a zero-query `OracleCircuit` into a pure `BooleanCircuit.MultiCircuit` of identical
gate count by instantiating all coin-flip wires to `false`. -/
def defaultCoinsCircuit :
    ∀ {α β : Type u₂} (P : OracleCircuit WDom WOut α β),
      P.queryCount = 0 → BooleanCircuit.MultiCircuit α β
  | _, _, .pure C, _ => C
  | _, _, .coin n, _ =>
      (BooleanCircuit.MultiCircuit.id _).pair
        (BooleanCircuit.MultiCircuit.constBool (fun _ : ULift.{u₂} (Fin n) ↦ false))
  | _, _, .query _, hq => absurd hq Nat.one_ne_zero
  | _, _, .seq P₁ P₂, hq =>
      (P₁.defaultCoinsCircuit (Nat.add_eq_zero_iff.mp hq).1).comp
        (P₂.defaultCoinsCircuit (Nat.add_eq_zero_iff.mp hq).2)

/-- `OracleCircuit.defaultCoinsCircuit` preserves the exact gate count of `P`. -/
@[simp] theorem size_defaultCoinsCircuit {α β : Type u₂} (P : OracleCircuit WDom WOut α β)
    (hq : P.queryCount = 0) : (P.defaultCoinsCircuit hq).size = P.gateCount := by
  induction P with
  | pure _ => rfl | coin _ => simp [defaultCoinsCircuit]
  | query _ => exact absurd hq Nat.one_ne_zero
  | seq _ _ ih₁ ih₂ => simp [defaultCoinsCircuit, ih₁, ih₂]

/-- At every input valuation `v`, the output of `P.defaultCoinsCircuit hq` lies in the support of
`P.evalPMF decDom encOut O v`. -/
theorem eval_defaultCoinsCircuit_mem_support {Dom Out : Type*} (decDom : (WDom → Bool) → Dom)
    (encOut : Out → (WOut → Bool)) (O : Dom → Out) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) (hq : P.queryCount = 0) (v : α → Bool) :
    (P.defaultCoinsCircuit hq).eval v ∈ (P.evalPMF decDom encOut O v).support := by
  induction P with
  | pure _ => simp [defaultCoinsCircuit]
  | coin n =>
    simp only [defaultCoinsCircuit, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_constBool,
      evalPMF_coin, PMF.mem_support_map_iff]
    refine ⟨fun _ ↦ false, ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  | query _ => exact absurd hq Nat.one_ne_zero
  | seq _ _ ih₁ ih₂ =>
    simp only [defaultCoinsCircuit, BooleanCircuit.MultiCircuit.eval_comp, evalPMF_seq,
      PMF.mem_support_bind_iff]
    exact ⟨_, ih₁ (Nat.add_eq_zero_iff.mp hq).1 v, ih₂ (Nat.add_eq_zero_iff.mp hq).2 _⟩

/-- If a zero-query `OracleCircuit` evaluates deterministically to `PMF.pure w` at `v`, then
`P.defaultCoinsCircuit hq` evaluates to `w` at `v`. -/
theorem eval_defaultCoinsCircuit_eq_of_eq_pure {Dom Out : Type*} (decDom : (WDom → Bool) → Dom)
    (encOut : Out → (WOut → Bool)) (O : Dom → Out) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) (hq : P.queryCount = 0) {v : α → Bool} {w : β → Bool}
    (hdet : P.evalPMF decDom encOut O v = PMF.pure w) : (P.defaultCoinsCircuit hq).eval v = w := by
  have hmem := eval_defaultCoinsCircuit_mem_support decDom encOut O P hq v
  rwa [hdet, PMF.mem_support_pure_iff] at hmem

/-- Soundness bridge to circuit lower bounds: if a zero-query `OracleCircuit` computes `f v` with
certainty at every input `v`, then every output coordinate of `f` has De Morgan circuit size at
most `P.gateCount`. -/
theorem hasCircuitSize_of_queryCount_eq_zero {Dom Out : Type*} (decDom : (WDom → Bool) → Dom)
    (encOut : Out → (WOut → Bool)) (O : Dom → Out) {α β : Type u₂}
    (P : OracleCircuit WDom WOut α β) (hq : P.queryCount = 0) {f : (α → Bool) → (β → Bool)}
    (hf : ∀ v, P.evalPMF decDom encOut O v = PMF.pure (f v)) (b : β) :
    BooleanCircuit.HasCircuitSize (fun v ↦ f v b) P.gateCount := by
  have hEq : (fun v ↦ f v b) = fun v ↦ (P.defaultCoinsCircuit hq).eval v b := by
    ext v; rw [eval_defaultCoinsCircuit_eq_of_eq_pure decDom encOut O P hq (hf v)]
  rw [hEq, ← size_defaultCoinsCircuit P hq]
  exact BooleanCircuit.MultiCircuit.hasCircuitSize_eval (P.defaultCoinsCircuit hq) b

end Semantics

end OracleCircuit

/-! ### 4. Polynomial-Size PRF Distinguishers & `IsSecurePRF` -/

section PolyDistinguisher
variable {Dom : ℕ → Type*} {Out : ℕ → Type*} {WDom : ℕ → Type u₁} {WOut : ℕ → Type u₂}
  [∀ lam, Fintype (WDom lam)] [∀ lam, Fintype (WOut lam)]
  (decDom : ∀ lam, (WDom lam → Bool) → Dom lam) (encOut : ∀ lam, Out lam → (WOut lam → Bool))
  (B : ∀ lam, (Dom lam → Out lam) → PMF Bool)

/-- A family of randomized Boolean oracle distinguishers `B` is realizable by polynomial-size
oracle circuits with respect to wire codecs `(decDom, encOut)` if the query/output wire widths and
the gate, query, and coin counts of a realizing `OracleCircuit` family are all polynomially
bounded in the security parameter. -/
def IsPolyCircuitDistinguisherFamily : Prop :=
  IsPolyBounded (fun lam ↦ Fintype.card (WDom lam)) ∧
  IsPolyBounded (fun lam ↦ Fintype.card (WOut lam)) ∧
  ∃ P : ∀ lam, OracleCircuit (WDom lam) (WOut lam) PEmpty.{u₂ + 1} PUnit.{u₂ + 1},
    IsPolyBounded (fun lam ↦ (P lam).gateCount) ∧ IsPolyBounded (fun lam ↦ (P lam).queryCount) ∧
    IsPolyBounded (fun lam ↦ (P lam).coinCount) ∧
    ∀ lam O, B lam O = (P lam).toDistinguisher (decDom lam) (encOut lam) O

/-- Propositional equality unfolding `IsPolyCircuitDistinguisherFamily`. -/
theorem isPolyCircuitDistinguisherFamily_def :
    IsPolyCircuitDistinguisherFamily decDom encOut B =
      (IsPolyBounded (fun lam ↦ Fintype.card (WDom lam)) ∧
       IsPolyBounded (fun lam ↦ Fintype.card (WOut lam)) ∧
       ∃ P : ∀ lam, OracleCircuit (WDom lam) (WOut lam) PEmpty.{u₂ + 1} PUnit.{u₂ + 1},
         IsPolyBounded (fun lam ↦ (P lam).gateCount) ∧
         IsPolyBounded (fun lam ↦ (P lam).queryCount) ∧
         IsPolyBounded (fun lam ↦ (P lam).coinCount) ∧
         ∀ lam O, B lam O = (P lam).toDistinguisher (decDom lam) (encOut lam) O) := by rfl

/-- Logical equivalence unfolding `IsPolyCircuitDistinguisherFamily`. -/
@[simp] theorem isPolyCircuitDistinguisherFamily_iff {decDom : ∀ lam, (WDom lam → Bool) → Dom lam}
    {encOut : ∀ lam, Out lam → (WOut lam → Bool)} {B : ∀ lam, (Dom lam → Out lam) → PMF Bool} :
    IsPolyCircuitDistinguisherFamily decDom encOut B ↔
      IsPolyBounded (fun lam ↦ Fintype.card (WDom lam)) ∧
      IsPolyBounded (fun lam ↦ Fintype.card (WOut lam)) ∧
      ∃ P : ∀ lam, OracleCircuit (WDom lam) (WOut lam) PEmpty.{u₂ + 1} PUnit.{u₂ + 1},
        IsPolyBounded (fun lam ↦ (P lam).gateCount) ∧
        IsPolyBounded (fun lam ↦ (P lam).queryCount) ∧
        IsPolyBounded (fun lam ↦ (P lam).coinCount) ∧
        ∀ lam O, B lam O = (P lam).toDistinguisher (decDom lam) (encOut lam) O := by rfl

end PolyDistinguisher

section PRFIndistinguishableWith
variable {Seed : ℕ → Type*} {Dom : ℕ → Type*} {Out : ℕ → Type*}
  {WDom : ℕ → Type u₁} {WOut : ℕ → Type u₂}
  [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
  [∀ lam, Fintype (Dom lam)] [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)]
  [∀ lam, Fintype (WDom lam)] [∀ lam, Fintype (WOut lam)]
  (decDom : ∀ lam, (WDom lam → Bool) → Dom lam) (encOut : ∀ lam, Out lam → (WOut lam → Bool))
  (F : ∀ lam, Seed lam → Dom lam → Out lam)

/-- A keyed function family `F : ∀ lam, Seed lam → Dom lam → Out lam` is pseudorandom-function
indistinguishable relative to wire codecs `(decDom, encOut)` if every polynomial-size
oracle-circuit distinguisher family achieves only negligible `prfAdvantage` against `F`. (This
captures the oracle-indistinguishability requirement alone, without imposing an efficient evaluation
circuit bound on `F`.) -/
def IsPRFIndistinguishableWith : Prop :=
  ∀ B : ∀ lam, (Dom lam → Out lam) → PMF Bool, IsPolyCircuitDistinguisherFamily decDom encOut B →
    IsNegligible (fun lam ↦ prfAdvantage (F lam) (B lam))

/-- Propositional equality unfolding `IsPRFIndistinguishableWith`. -/
theorem isPRFIndistinguishableWith_def :
    IsPRFIndistinguishableWith decDom encOut F =
      ∀ B : ∀ lam, (Dom lam → Out lam) → PMF Bool,
        IsPolyCircuitDistinguisherFamily decDom encOut B →
          IsNegligible (fun lam ↦ prfAdvantage (F lam) (B lam)) := by rfl

/-- Logical equivalence unfolding `IsPRFIndistinguishableWith`. -/
@[simp] theorem isPRFIndistinguishableWith_iff {decDom : ∀ lam, (WDom lam → Bool) → Dom lam}
    {encOut : ∀ lam, Out lam → (WOut lam → Bool)} {F : ∀ lam, Seed lam → Dom lam → Out lam} :
    IsPRFIndistinguishableWith decDom encOut F ↔
      ∀ B : ∀ lam, (Dom lam → Out lam) → PMF Bool,
        IsPolyCircuitDistinguisherFamily decDom encOut B →
          IsNegligible (fun lam ↦ prfAdvantage (F lam) (B lam)) := by rfl

end PRFIndistinguishableWith

section PRFSecurity

/-- A bitstring keyed function family `F` is efficiently computable by polynomial-size multi-output
Boolean circuits if its key, input, and output widths `k, d, m` and the circuit sizes of
`fun (κ, x) ↦ F lam κ x` are all polynomially bounded in `lam`. -/
def IsPolyCircuitEval {k d m : ℕ → ℕ}
    (F : ∀ lam, (Fin (k lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)) : Prop :=
  IsPolyBounded k ∧ IsPolyBounded d ∧ IsPolyBounded m ∧
  ∃ s : ℕ → ℕ, IsPolyBounded s ∧
    ∀ lam, BooleanCircuit.HasMultiCircuitSize
      (fun w : Fin (k lam) ⊕ Fin (d lam) → Bool ↦ F lam (w ∘ Sum.inl) (w ∘ Sum.inr)) (s lam)

/-- Propositional equality unfolding `IsPolyCircuitEval`. -/
theorem isPolyCircuitEval_def {k d m : ℕ → ℕ}
    (F : ∀ lam, (Fin (k lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)) :
    IsPolyCircuitEval F =
      (IsPolyBounded k ∧ IsPolyBounded d ∧ IsPolyBounded m ∧
       ∃ s : ℕ → ℕ, IsPolyBounded s ∧
         ∀ lam, BooleanCircuit.HasMultiCircuitSize
           (fun w : Fin (k lam) ⊕ Fin (d lam) → Bool ↦ F lam (w ∘ Sum.inl) (w ∘ Sum.inr))
           (s lam)) := by rfl

/-- Logical equivalence unfolding `IsPolyCircuitEval`. -/
@[simp] theorem isPolyCircuitEval_iff {k d m : ℕ → ℕ}
    {F : ∀ lam, (Fin (k lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)} :
    IsPolyCircuitEval F ↔
      IsPolyBounded k ∧ IsPolyBounded d ∧ IsPolyBounded m ∧
      ∃ s : ℕ → ℕ, IsPolyBounded s ∧
        ∀ lam, BooleanCircuit.HasMultiCircuitSize
          (fun w : Fin (k lam) ⊕ Fin (d lam) → Bool ↦ F lam (w ∘ Sum.inl) (w ∘ Sum.inr))
          (s lam) := by rfl

/-- Standard bitstring pseudorandom function security: efficient polynomial-size circuit
evaluation (`IsPolyCircuitEval F`) together with indistinguishability from a uniform random
function against all polynomial-size oracle-circuit distinguishers. -/
def IsSecurePRF {k d m : ℕ → ℕ}
    (F : ∀ lam, (Fin (k lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)) : Prop :=
  IsPolyCircuitEval F ∧
  IsPRFIndistinguishableWith (WDom := fun lam ↦ Fin (d lam)) (WOut := fun lam ↦ Fin (m lam))
    (fun _ ↦ id) (fun _ ↦ id) F

/-- Propositional equality unfolding `IsSecurePRF`. -/
theorem isSecurePRF_def {k d m : ℕ → ℕ}
    (F : ∀ lam, (Fin (k lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)) :
    IsSecurePRF F =
      (IsPolyCircuitEval F ∧
       IsPRFIndistinguishableWith (WDom := fun lam ↦ Fin (d lam)) (WOut := fun lam ↦ Fin (m lam))
         (fun _ ↦ id) (fun _ ↦ id) F) := by rfl

/-- Logical equivalence unfolding `IsSecurePRF`. -/
@[simp] theorem isSecurePRF_iff {k d m : ℕ → ℕ}
    {F : ∀ lam, (Fin (k lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)} :
    IsSecurePRF F ↔
      IsPolyCircuitEval F ∧
      IsPRFIndistinguishableWith (WDom := fun lam ↦ Fin (d lam)) (WOut := fun lam ↦ Fin (m lam))
        (fun _ ↦ id) (fun _ ↦ id) F := by rfl

/-- **Pseudorandom function conjecture**: open complexity-theoretic hypothesis asserting the
existence of a length-preserving bitstring pseudorandom function family computable by
polynomial-size Boolean circuits and secure against all polynomial-size oracle-circuit
distinguishers. -/
def PseudorandomFunctionHypothesis : Prop :=
  ∃ F : ∀ lam : ℕ, (Fin lam → Bool) → (Fin lam → Bool) → (Fin lam → Bool), IsSecurePRF F

/-- Propositional equality unfolding `PseudorandomFunctionHypothesis`. -/
theorem pseudorandomFunctionHypothesis_def :
    PseudorandomFunctionHypothesis =
      (∃ F : ∀ lam : ℕ, (Fin lam → Bool) → (Fin lam → Bool) → (Fin lam → Bool),
        IsSecurePRF F) := by rfl

/-- Logical equivalence unfolding `PseudorandomFunctionHypothesis`. -/
@[simp] theorem pseudorandomFunctionHypothesis_iff :
    PseudorandomFunctionHypothesis ↔
      ∃ F : ∀ lam : ℕ, (Fin lam → Bool) → (Fin lam → Bool) → (Fin lam → Bool),
        IsSecurePRF F := by rfl

/-- Unconditional PRF indistinguishability of the ideal random-function family
`id : (Dom → Out) → Dom → Out`. -/
theorem isPRFIndistinguishableWith_id {Dom : ℕ → Type*} {Out : ℕ → Type*}
    {WDom : ℕ → Type u₁} {WOut : ℕ → Type u₂}
    [∀ lam, Fintype (Dom lam)] [∀ lam, DecidableEq (Dom lam)]
    [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)]
    [∀ lam, Fintype (WDom lam)] [∀ lam, Fintype (WOut lam)]
    (decDom : ∀ lam, (WDom lam → Bool) → Dom lam) (encOut : ∀ lam, Out lam → (WOut lam → Bool)) :
    IsPRFIndistinguishableWith decDom encOut
      (fun lam ↦ (id : (Dom lam → Out lam) → Dom lam → Out lam)) := by
  intro B _; simpa using IsNegligible.zero

private lemma map_first_bit_uniform (lam : ℕ) :
    (PMF.uniformFintype (Fin (lam + 1) → Bool)).map
      (fun κ : Fin (lam + 1) → Bool ↦ fun (_ : Fin 0 → Bool) (_ : Fin 1) ↦ κ 0) =
      PMF.uniformFintype ((Fin 0 → Bool) → (Fin 1 → Bool)) := by
  classical
  let Tail := {j : Fin (lam + 1) // j ≠ 0} → Bool
  ext O
  have hcard_dom : Fintype.card ((Fin 0 → Bool) → (Fin 1 → Bool)) = 2 := by simp
  have hcard_seed : Fintype.card (Fin (lam + 1) → Bool) = 2 * Fintype.card Tail := by
    rw [Fintype.card_congr (Equiv.piSplitAt (0 : Fin (lam + 1)) (fun _ ↦ Bool)),
      Fintype.card_prod, Fintype.card_bool]
  have hiff : ∀ κ : Fin (lam + 1) → Bool,
      (O = fun (_ : Fin 0 → Bool) (_ : Fin 1) ↦ κ 0) ↔ κ 0 = O Fin.elim0 0 := by
    intro κ; refine ⟨fun h ↦ (congr_fun (congr_fun h Fin.elim0) 0).symm, fun h ↦ ?_⟩
    funext d i; rw [Subsingleton.elim d Fin.elim0, Subsingleton.elim i 0, h]
  have hmap : ((PMF.uniformFintype (Fin (lam + 1) → Bool)).map
      (fun κ : Fin (lam + 1) → Bool ↦ fun (_ : Fin 0 → Bool) (_ : Fin 1) ↦ κ 0)) O =
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin (lam + 1) → Bool ↦ κ 0 = O Fin.elim0 0),
        PMF.uniformFintype (Fin (lam + 1) → Bool) κ := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact absurd ((hiff κ).mp h₁) h₂
    · exact absurd ((hiff κ).mpr h₃) h₁
    · rfl
  have hfilt_card :
      (Finset.univ.filter (fun κ : Fin (lam + 1) → Bool ↦ κ 0 = O Fin.elim0 0)).card =
        Fintype.card Tail := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun κ j ↦ κ.val j.val
        invFun := fun g ↦ ⟨fun j ↦ if hj : j = 0 then O Fin.elim0 0 else g ⟨j, hj⟩, by simp⟩
        left_inv := fun ⟨κ, hκ⟩ ↦ by
          ext j; dsimp only; split_ifs with hj
          · subst hj; exact hκ.symm
          · rfl
        right_inv := fun g ↦ by funext ⟨j, hj⟩; simp [hj] }
  rw [hmap, PMF.uniformFintype_apply, hcard_dom]
  simp only [PMF.uniformFintype_apply, Finset.sum_const, nsmul_eq_mul, hfilt_card, hcard_seed,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    mul_comm (Fintype.card Tail : ℝ≥0∞) (2 : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

/-- Unconditional security of the singleton-domain bitstring family `F lam κ _ _ := κ 0`. -/
theorem isSecurePRF_singleton_domain :
    IsSecurePRF (k := fun lam ↦ lam + 1) (d := fun _ ↦ 0) (m := fun _ ↦ 1) (fun _ κ _ _ ↦ κ 0) := by
  rw [isSecurePRF_iff]
  refine ⟨⟨isPolyBounded_id.add (isPolyBounded_const 1), isPolyBounded_const 0,
      isPolyBounded_const 1, fun _ ↦ 0, isPolyBounded_const 0, fun lam ↦ ?_⟩, ?_⟩
  · exact BooleanCircuit.HasMultiCircuitSize.relabel
      (fun _ : Fin 1 ↦ Sum.inl (0 : Fin (lam + 1)))
  · rw [isPRFIndistinguishableWith_iff]; intro B _
    refine IsNegligible.zero.mono_nonneg (fun lam ↦ prfAdvantage_nonneg _ (B lam)) (fun lam ↦ ?_)
    refine (prfAdvantage_le_statisticalDistance _ (B lam)).trans ?_
    rw [map_first_bit_uniform lam, statisticalDistance_self]

private lemma uniformFintype_eval_bit_eq {D : Type*} [Fintype D] [DecidableEq D] (z : D) :
    (PMF.uniformFintype (D → (Fin 1 → Bool))).map (fun R ↦ R z) =
      PMF.uniformFintype (Fin 1 → Bool) := by
  classical
  have hfst := congr_arg (PMF.map Prod.snd) (uniformFintype_fun_eval_notMem
    (Out := Fin 1 → Bool) (∅ : Finset D) (by simp : z ∉ (∅ : Finset _)))
  rw [PMF.map_comp] at hfst
  ext y
  refine (congr_fun (congr_arg DFunLike.coe hfst) y).trans ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_eq_zero, pow_zero, Nat.cast_one, inv_one, one_mul, Fintype.card_fin, pow_one,
    Nat.cast_ofNat, Fintype.sum_unique]
  refine (Finset.sum_eq_single y (fun x _ hxy ↦ ?_) ?_).trans ?_
  · split_ifs with h
    · exact absurd h.symm hxy
    · rfl
  · intro hy; exact absurd (Finset.mem_univ y) hy
  · split_ifs with h
    · rfl
    · exact absurd rfl h

private lemma uniformFintype_bit_zero_true :
    ((PMF.uniformFintype (Fin 1 → Bool)).map (fun y ↦ y 0)) true = (2 : ℝ≥0∞)⁻¹ := by
  classical
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hy : y 0 <;> [left; right] <;> (ext i; rw [Subsingleton.elim i 0, hy])
  rw [PMF.map_apply, tsum_fintype, huniv,
    Finset.sum_pair (fun h ↦ Bool.false_ne_true (congr_fun h 0))]
  simp [PMF.uniformFintype_apply]

/-- The constant bitstring family `F lam _ _ _ := false` is not a secure pseudorandom function:
a `1`-query, `0`-gate oracle circuit achieves constant distinguishing advantage `1 / 2`. -/
theorem not_isSecurePRF_const :
    ¬ IsSecurePRF (k := fun lam ↦ lam + 1) (d := fun lam ↦ lam + 1) (m := fun _ ↦ 1)
        (fun _ _ _ _ ↦ false) := by
  intro hsec
  let z₀ : ∀ lam, Fin (lam + 1) → Bool := fun _ _ ↦ false
  let selOut : PUnit.{1} → PEmpty.{1} ⊕ Fin 1 := fun _ ↦ Sum.inr 0
  let P : ∀ lam, OracleCircuit (Fin (lam + 1)) (Fin 1) PEmpty.{1} PUnit.{1} := fun lam ↦
    (OracleCircuit.query (WOut := Fin 1)
      (BooleanCircuit.MultiCircuit.constBool (α := PEmpty.{1}) (z₀ lam))).seq
      (OracleCircuit.pure (BooleanCircuit.MultiCircuit.relabel selOut))
  let B : ∀ lam, ((Fin (lam + 1) → Bool) → (Fin 1 → Bool)) → PMF Bool :=
    fun lam O ↦ (P lam).toDistinguisher id id O
  have hpoly : IsPolyCircuitDistinguisherFamily (fun _ ↦ id) (fun _ ↦ id) B :=
    ⟨by simpa [Fintype.card_fin] using isPolyBounded_id.add (isPolyBounded_const 1),
     by simpa [Fintype.card_fin] using isPolyBounded_const 1, P,
     (by
       simp only [P, OracleCircuit.gateCount_seq, OracleCircuit.gateCount_query,
         BooleanCircuit.MultiCircuit.size_constBool, OracleCircuit.gateCount_pure,
         BooleanCircuit.MultiCircuit.size_relabel, add_zero]
       exact isPolyBounded_const 0),
     (by
       simp only [P, OracleCircuit.queryCount_seq, OracleCircuit.queryCount_query,
         OracleCircuit.queryCount_pure, add_zero]
       exact isPolyBounded_const 1),
     (by
       simp only [P, OracleCircuit.coinCount_seq, OracleCircuit.coinCount_query,
         OracleCircuit.coinCount_pure, add_zero]
       exact isPolyBounded_const 0),
     fun _ _ ↦ rfl⟩
  have hB : ∀ lam O, B lam O = PMF.pure (O (z₀ lam) 0) := fun lam O ↦ by
    simp [B, P, selOut, OracleCircuit.toDistinguisher_def, PMF.pure_map]
  have hadv : ∀ lam : ℕ,
      prfAdvantage (fun (_ : Fin (lam + 1) → Bool) (_ : Fin (lam + 1) → Bool) (_ : Fin 1) ↦ false)
        (B lam) = 1 / 2 := by
    intro lam
    classical
    rw [prfAdvantage_def]
    have hreal : (((PMF.uniformFintype (Fin (lam + 1) → Bool)).bind
        (fun _ ↦ B lam (fun _ _ ↦ false))) true) = 0 := by simp [hB]
    have hbind : (PMF.uniformFintype ((Fin (lam + 1) → Bool) → (Fin 1 → Bool))).bind (B lam) =
        (PMF.uniformFintype (Fin 1 → Bool)).map (fun y ↦ y 0) := by
      have hstep : (PMF.uniformFintype ((Fin (lam + 1) → Bool) → (Fin 1 → Bool))).bind (B lam) =
          ((PMF.uniformFintype ((Fin (lam + 1) → Bool) → (Fin 1 → Bool))).map
            (fun R ↦ R (z₀ lam))).bind (fun y ↦ PMF.pure (y 0)) := by
        rw [PMF.bind_map]; congr 1; funext R; exact hB lam R
      rw [hstep, uniformFintype_eval_bit_eq (z₀ lam)]
      ext b
      rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [PMF.pure_apply]; by_cases hy : b = y 0 <;> simp [hy]
    have hideal : (((PMF.uniformFintype ((Fin (lam + 1) → Bool) → (Fin 1 → Bool))).bind
        (B lam)) true) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hbind, uniformFintype_bit_zero_true]
    rw [hreal, hideal, ENNReal.toReal_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have hneg : IsNegligible (fun _ ↦ (1 / 2 : ℝ)) := by simpa [hadv] using hsec.2 B hpoly
  exact not_isNegligible_const_of_ne_zero one_ne_zero (by simpa using hneg.const_mul 2)

private def dotOracle {lam : ℕ} (v x : Fin lam → Bool) : Fin 1 → Bool :=
  fun _ ↦ (List.finRange lam).foldr (fun i acc ↦ bne (v i && x i) acc) false

private lemma foldr_dot_indicator {lam : ℕ} (v : Fin lam → Bool) (i : Fin lam) :
    ∀ (l : List (Fin lam)), l.Nodup →
      l.foldr (fun j acc ↦ bne (v j && decide (j = i)) acc) false = if i ∈ l then v i else false
  | [], _ => by simp
  | a :: as, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨ha, has⟩
    simp only [List.foldr_cons, foldr_dot_indicator v i as has, List.mem_cons]
    by_cases hai : a = i
    · subst hai; simp [ha]
    · have hne : i ≠ a := Ne.symm hai; simp [hai, hne]

private lemma dotOracle_unitVec {lam : ℕ} (v : Fin lam → Bool) (i : Fin lam) :
    dotOracle v (fun j ↦ decide (j = i)) 0 = v i := by
  dsimp [dotOracle]; rw [foldr_dot_indicator v i (List.finRange lam) (List.nodup_finRange lam)]
  simp [List.mem_finRange i]

private def xorCombine {α : Type*} (c₁ c₂ : BooleanCircuit.Circuit α) :
    BooleanCircuit.Circuit α :=
  let inputs := (BooleanCircuit.MultiCircuit.ofCircuit c₁).pair
    (BooleanCircuit.MultiCircuit.ofCircuit c₂)
  let sel : BooleanCircuit.MultiCircuit (Unit ⊕ Unit) (Fin 2) :=
    BooleanCircuit.MultiCircuit.relabel (fun i : Fin 2 ↦ if i = 0 then Sum.inl () else Sum.inr ())
  (inputs.comp (sel.comp
    (BooleanCircuit.MultiCircuit.ofCircuit BooleanCircuit.xorCircuit))).toCircuit ()

private lemma size_xorCombine {α : Type*} (c₁ c₂ : BooleanCircuit.Circuit α) :
    (xorCombine c₁ c₂).size = c₁.size + c₂.size + 4 := by
  simp [xorCombine, BooleanCircuit.size_xorCircuit]

private lemma eval_xorCombine {α : Type*} (c₁ c₂ : BooleanCircuit.Circuit α) (w : α → Bool) :
    (xorCombine c₁ c₂).eval w = bne (c₁.eval w) (c₂.eval w) := by
  rw [xorCombine, BooleanCircuit.MultiCircuit.eval_toCircuit]
  simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_relabel,
    BooleanCircuit.MultiCircuit.eval_pair]
  rw [BooleanCircuit.MultiCircuit.eval_ofCircuit,
    BooleanCircuit.Circuit.computes_iff.mp BooleanCircuit.computes_xorCircuit]
  simp [BooleanCircuit.MultiCircuit.eval_ofCircuit]

private def dotListCircuit (lam : ℕ) : List (Fin lam) → BooleanCircuit.Circuit (Fin lam ⊕ Fin lam)
  | [] => BooleanCircuit.Circuit.const false
  | i :: is => xorCombine ((BooleanCircuit.Circuit.var (Sum.inl i)).inf
      (BooleanCircuit.Circuit.var (Sum.inr i))) (dotListCircuit lam is)

private lemma size_dotListCircuit (lam : ℕ) :
    ∀ l : List (Fin lam), (dotListCircuit lam l).size = 5 * l.length
  | [] => by simp [dotListCircuit, BooleanCircuit.Circuit.size_const]
  | _ :: is => by
    simp only [dotListCircuit, size_xorCombine, BooleanCircuit.Circuit.size_inf,
      BooleanCircuit.Circuit.size_var, size_dotListCircuit lam is, List.length_cons]
    omega

private lemma eval_dotListCircuit (lam : ℕ) (v x : Fin lam → Bool) :
    ∀ l : List (Fin lam), (dotListCircuit lam l).eval (Sum.elim v x) =
      l.foldr (fun i acc ↦ bne (v i && x i) acc) false
  | [] => by simp [dotListCircuit]
  | _ :: is => by simp [dotListCircuit, eval_xorCombine, BooleanCircuit.Circuit.eval_inf,
      BooleanCircuit.Circuit.eval_var, eval_dotListCircuit lam v x is]

private def dotMultiCircuit (lam : ℕ) :
    BooleanCircuit.MultiCircuit (Fin lam ⊕ Fin lam) (Fin 1) :=
  (BooleanCircuit.MultiCircuit.ofCircuit (dotListCircuit lam (List.finRange lam))).comp
    (BooleanCircuit.MultiCircuit.relabel (fun _ : Fin 1 ↦ ()))

private lemma size_dotMultiCircuit (lam : ℕ) : (dotMultiCircuit lam).size = 5 * lam := by
  simp [dotMultiCircuit, size_dotListCircuit]

private lemma eval_dotMultiCircuit (lam : ℕ) (v x : Fin lam → Bool) :
    (dotMultiCircuit lam).eval (Sum.elim v x) = dotOracle v x := by
  dsimp only [dotMultiCircuit, dotOracle]
  simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_relabel]
  funext _
  simp only [Function.comp_apply, BooleanCircuit.MultiCircuit.eval_ofCircuit]
  exact eval_dotListCircuit lam v x (List.finRange lam)

private def compileDot {lam : ℕ} :
    ∀ {α β : Type}, OracleCircuit (Fin lam) (Fin 1) α β →
      BooleanCircuit.MultiCircuit (Fin lam) α → BooleanCircuit.MultiCircuit (Fin lam) β
  | _, _, .pure C, M => M.comp C
  | _, _, .coin n, M => M.pair
      (BooleanCircuit.MultiCircuit.constBool (fun _ : ULift.{0} (Fin n) ↦ false))
  | _, _, .query qCirc, M => ((BooleanCircuit.MultiCircuit.id (Fin lam)).pair M).comp
      ((BooleanCircuit.MultiCircuit.relabel Sum.inr).pair
        (((BooleanCircuit.MultiCircuit.id (Fin lam)).par qCirc).comp (dotMultiCircuit lam)))
  | _, _, .seq P₁ P₂, M => compileDot P₂ (compileDot P₁ M)

private lemma size_compileDot {lam : ℕ} {α β : Type} (P : OracleCircuit (Fin lam) (Fin 1) α β) :
    ∀ M : BooleanCircuit.MultiCircuit (Fin lam) α,
      (compileDot P M).size = M.size + P.gateCount + P.queryCount * (5 * lam) := by
  induction P with
  | pure _ => intro M; simp [compileDot]
  | coin _ => intro M; simp [compileDot]
  | query qCirc =>
    intro M
    simp only [compileDot, size_dotMultiCircuit, OracleCircuit.gateCount_query,
      OracleCircuit.queryCount_query, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_id,
      BooleanCircuit.MultiCircuit.size_relabel, BooleanCircuit.MultiCircuit.size_par]
    omega
  | seq _ _ ih₁ ih₂ => intro M; simp only [compileDot, ih₂, ih₁, OracleCircuit.gateCount_seq,
      OracleCircuit.queryCount_seq]; ring

private lemma eval_compileDot_mem_support {lam : ℕ} (v : Fin lam → Bool) {α β : Type}
    (P : OracleCircuit (Fin lam) (Fin 1) α β) :
    ∀ M : BooleanCircuit.MultiCircuit (Fin lam) α,
      (compileDot P M).eval v ∈ (P.evalPMF id id (dotOracle v) (M.eval v)).support := by
  induction P with
  | pure _ => intro M; simp [compileDot]
  | coin n =>
    intro M; simp only [compileDot, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_constBool, OracleCircuit.evalPMF_coin,
      PMF.mem_support_map_iff]
    refine ⟨fun _ ↦ false, ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  | query _ => intro M; simp [compileDot, eval_dotMultiCircuit]
  | seq _ _ ih₁ ih₂ =>
    intro M; simp only [compileDot, OracleCircuit.evalPMF_seq, PMF.mem_support_bind_iff]
    exact ⟨(compileDot _ M).eval v, ih₁ M, ih₂ (compileDot _ M)⟩

/-- Unconditional Shannon-counting separation: there exists a Boolean oracle distinguisher family
`B` on `(Fin lam → Bool) → (Fin 1 → Bool)` that cannot be realized by any polynomial-size
`OracleCircuit` family. -/
theorem exists_not_isPolyCircuitDistinguisherFamily :
    ∃ B : ∀ lam : ℕ, ((Fin lam → Bool) → (Fin 1 → Bool)) → PMF Bool,
      ¬ IsPolyCircuitDistinguisherFamily (fun _ ↦ id) (fun _ ↦ id) B := by
  classical
  let hardFun : ∀ lam : ℕ, (Fin lam → Bool) → Bool := fun lam ↦
    if h : 2 ≤ lam then Classical.choose (BooleanCircuit.exists_hard_bool_function h)
    else fun _ ↦ false
  have hhard : ∀ lam : ℕ, 2 ≤ lam →
      2 ^ lam < 4 * lam * BooleanCircuit.minCircuitSize (hardFun lam) := fun lam hlam ↦ by
    have heq : hardFun lam = Classical.choose (BooleanCircuit.exists_hard_bool_function hlam) := by
      dsimp [hardFun]; split_ifs; rfl
    rw [heq]; exact (Classical.choose_spec (BooleanCircuit.exists_hard_bool_function hlam)).2
  let B : ∀ lam : ℕ, ((Fin lam → Bool) → (Fin 1 → Bool)) → PMF Bool := fun lam O ↦
    PMF.pure (hardFun lam (fun i ↦ O (fun j ↦ decide (j = i)) 0))
  refine ⟨B, ?_⟩; rintro ⟨_, _, P, hgate, hquery, _, hB⟩
  have hmin_le : ∀ lam : ℕ, BooleanCircuit.minCircuitSize (hardFun lam) ≤
      (P lam).gateCount + (P lam).queryCount * (5 * lam) := fun lam ↦ by
    let D := compileDot (P lam)
      (BooleanCircuit.MultiCircuit.constBool (α := Fin lam) PEmpty.elim)
    have hcomp : ∀ v : Fin lam → Bool, D.eval v PUnit.unit = hardFun lam v := fun v ↦ by
      have hmap : D.eval v PUnit.unit ∈ ((P lam).toDistinguisher id id (dotOracle v)).support := by
        rw [OracleCircuit.toDistinguisher_def, PMF.mem_support_map_iff]
        refine ⟨D.eval v, ?_, rfl⟩
        have hempty :
            (BooleanCircuit.MultiCircuit.constBool (α := Fin lam)
              (PEmpty.elim : PEmpty.{1} → Bool)).eval v = PEmpty.elim := by
          ext x; exact PEmpty.elim x
        simpa [D, hempty] using eval_compileDot_mem_support v (P lam)
          (BooleanCircuit.MultiCircuit.constBool (α := Fin lam)
            (PEmpty.elim : PEmpty.{1} → Bool))
      rw [← hB lam (dotOracle v)] at hmap; simpa [B, dotOracle_unitVec] using hmap
    have hcs : BooleanCircuit.HasCircuitSize (hardFun lam) D.size := by
      have hEq : hardFun lam = fun v ↦ D.eval v PUnit.unit := funext fun v ↦ (hcomp v).symm
      rw [hEq]; exact BooleanCircuit.MultiCircuit.hasCircuitSize_eval D PUnit.unit
    simpa [D, size_compileDot] using BooleanCircuit.minCircuitSize_le_of_hasCircuitSize hcs
  let S : ℕ → ℕ := fun lam ↦ 4 * lam * ((P lam).gateCount + (P lam).queryCount * (5 * lam)) + 4
  have hS_poly : IsPolyBounded S := (((isPolyBounded_const 4).mul isPolyBounded_id).mul
    (hgate.add (hquery.mul ((isPolyBounded_const 5).mul isPolyBounded_id)))).add
    (isPolyBounded_const 4)
  exact not_isPolyBounded_two_pow <| hS_poly.mono fun lam ↦ by
    rcases lt_or_ge lam 2 with hlt | hge
    · interval_cases lam <;> dsimp [S] <;> omega
    · have h1 := hhard lam hge; have h2 := Nat.mul_le_mul_left (4 * lam) (hmin_le lam)
      dsimp [S]; omega

end PRFSecurity

end Computability
