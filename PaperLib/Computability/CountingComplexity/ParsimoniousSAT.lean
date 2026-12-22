module

public import PaperLib.Computability.CountingComplexity.CountingProblems

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Direct Parsimonious Reduction `#CircuitSAT → #1-in-3SAT`

Formalizes a direct parsimonious polynomial-time reduction `circuitSATToOneInThreeSAT` from
`#CircuitSAT` to `#1-in-3SAT` using three auxiliary variables and three exact-1-in-3 clauses per
De Morgan gate (`gateOneInThreeClauses`), together with the concrete counterexample
(`schaeferGadget_not_parsimonious`) showing that Schaefer's 3-clause gadget is not parsimonious.

## Main declarations

- **Direct reduction `#CircuitSAT → #1-in-3SAT`**: `negLit`, `wireToLit`,
  `gateOneInThreeClauses`, `circuitSATToOneInThreeSAT`,
  `countOneInThreeSAT_circuitSATToOneInThreeSAT`, `computableInPolyTime_circuitSATToOneInThreeSAT`.
- **Non-parsimoniousness of Schaefer's gadget**: `schaeferGadgetClauses`,
  `schaeferGadget_not_parsimonious`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma petok {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryToken (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryToken

private def encClause6 (v1 p1 v2 p2 v3 p3 : ℕ) : List Bool :=
  encodeUnaryToken v1 ++ encodeUnaryToken p1 ++ encodeUnaryToken v2 ++ encodeUnaryToken p2 ++
    encodeUnaryToken v3 ++ encodeUnaryToken p3

private lemma pencClause6 {v1 p1 v2 p2 v3 p3 : α → ℕ}
    (hv1 : ComputableInPolyTime ea unaryUnit v1) (hp1 : ComputableInPolyTime ea unaryUnit p1)
    (hv2 : ComputableInPolyTime ea unaryUnit v2) (hp2 : ComputableInPolyTime ea unaryUnit p2)
    (hv3 : ComputableInPolyTime ea unaryUnit v3) (hp3 : ComputableInPolyTime ea unaryUnit p3) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encClause6 (v1 x) (p1 x) (v2 x) (p2 x) (v3 x) (p3 x)) :=
  papp (papp (papp (papp (papp (petok hv1) (petok hp1)) (petok hv2)) (petok hp2))
    (petok hv3)) (petok hp3)

private lemma flatMap_finRange_eq_range {γ : Type*} (n : ℕ) (f : Fin n → List γ) (g : ℕ → List γ)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma computableInPolyTime_circuitTok (off : ℕ) :
    ComputableInPolyTime encodeCircuitSAT unaryUnit
      (fun C ↦ nthUnaryTok (encodeCircuitSAT C) off) :=
  (circuitSAT_encode_id.prodMk (pconst off)).comp computableInPolyTime_nthUnaryTok

private lemma computableInPolyTime_gateTok (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeCircuitSAT unaryUnit) unaryUnit
      (fun p ↦ nthUnaryTok (encodeCircuitSAT p.1) (4 + 5 * p.2 + off)) :=
  ((pfst.comp circuitSAT_encode_id).prodMk
    (padd (padd (pconst 4) (pmul (pconst 5) psnd)) (pconst off))).comp
      computableInPolyTime_nthUnaryTok

private lemma pof_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
end LocalCombinators

/-! ### Section 1: Direct Parsimonious Reduction `#CircuitSAT → #1-in-3SAT` -/

/-- Polarity negation of a `OneInThreeLiteral`. -/
def negLit {n : ℕ} (l : OneInThreeLiteral n) : OneInThreeLiteral n := (l.1, !l.2)

lemma negLit_def {n : ℕ} (l : OneInThreeLiteral n) : negLit l = (l.1, !l.2) := rfl

@[simp, grind =] lemma negLit_mk {n : ℕ} (v : Fin n) (p : Bool) : negLit (v, p) = (v, !p) := rfl

/-- Compiles a stage-`k` wire (`k ≤ s`) over `Fin n` into a signed literal over
`n + s + 1 + 3 * s` variables, using variable `n + s` as the global constant `true`. -/
def wireToLit (n s : ℕ) {k : ℕ} (hk : k ≤ s) :
    BooleanCircuit.Wire (Fin n) k → OneInThreeLiteral (n + s + 1 + 3 * s)
  | .const b => (⟨n + s, by omega⟩, b)
  | .input i => (⟨i.val, by omega⟩, true)
  | .gate j => (⟨n + j.val, by omega⟩, true)

lemma wireToLit_def (n s : ℕ) {k : ℕ} (hk : k ≤ s) (w : BooleanCircuit.Wire (Fin n) k) :
    wireToLit n s hk w =
      match w with
      | .const b => (⟨n + s, by omega⟩, b)
      | .input i => (⟨i.val, by omega⟩, true)
      | .gate j => (⟨n + j.val, by omega⟩, true) := rfl

/-- Three exact-1-in-3 clauses encoding gate `g` of a De Morgan circuit using three dedicated
auxiliary variables `n + s + 1 + 3 * g + {0, 1, 2}` and the global constant `true` wire `n + s`. -/
def gateOneInThreeClauses (n s : ℕ) (g : Fin s) (gate : BooleanCircuit.Gate (Fin n) g.val) :
    List (OneInThreeClause (n + s + 1 + 3 * s)) :=
  let N := n + s + 1 + 3 * s
  let out : OneInThreeLiteral N := (⟨n + g.val, by omega⟩, true)
  let cT : OneInThreeLiteral N := (⟨n + s, by omega⟩, true)
  let cF : OneInThreeLiteral N := (⟨n + s, by omega⟩, false)
  let u : OneInThreeLiteral N := (⟨n + s + 1 + 3 * g.val, by omega⟩, true)
  let v : OneInThreeLiteral N := (⟨n + s + 1 + 3 * g.val + 1, by omega⟩, true)
  let w : OneInThreeLiteral N := (⟨n + s + 1 + 3 * g.val + 2, by omega⟩, true)
  let hk : g.val ≤ s := Nat.le_of_lt g.isLt
  match gate with
  | .compl wa =>
    let a := wireToLit n s hk wa
    [(out, a, cF), (u, v, cT), (w, cF, cT)]
  | .inf wa wb =>
    let a := wireToLit n s hk wa; let b := wireToLit n s hk wb
    [(out, negLit a, u), (out, negLit b, v), (u, v, w)]
  | .sup wa wb =>
    let a := wireToLit n s hk wa; let b := wireToLit n s hk wb
    [(negLit out, a, u), (negLit out, b, v), (u, v, w)]

/-- Direct parsimonious reduction from `#CircuitSAT` to `#1-in-3SAT`. -/
def circuitSATToOneInThreeSAT (C : CircuitSATInstance) : OneInThreeSATInstance :=
  let n := C.numInputs; let s := C.circuit.size; let N := n + s + 1 + 3 * s
  let cT : OneInThreeLiteral N := (⟨n + s, by omega⟩, true)
  let cF : OneInThreeLiteral N := (⟨n + s, by omega⟩, false)
  let oLit := wireToLit n s le_rfl C.circuit.output
  ⟨N, (cT, cF, cF) :: (oLit, cF, cF) ::
    (List.finRange s).flatMap fun g ↦ gateOneInThreeClauses n s g (C.circuit.gates g)⟩

lemma circuitSATToOneInThreeSAT_def (C : CircuitSATInstance) :
    circuitSATToOneInThreeSAT C =
      let n := C.numInputs; let s := C.circuit.size; let N := n + s + 1 + 3 * s
      let cT : OneInThreeLiteral N := (⟨n + s, by omega⟩, true)
      let cF : OneInThreeLiteral N := (⟨n + s, by omega⟩, false)
      let oLit := wireToLit n s le_rfl C.circuit.output
      ⟨N, (cT, cF, cF) :: (oLit, cF, cF) ::
        (List.finRange s).flatMap fun g ↦ gateOneInThreeClauses n s g (C.circuit.gates g)⟩ := rfl

private lemma gateOneInThreeClauses_length (n s : ℕ) (g : Fin s)
    (gate : BooleanCircuit.Gate (Fin n) g.val) :
    (gateOneInThreeClauses n s g gate).length = 3 := by
  cases gate <;> rfl

/-- Exact clause count of `circuitSATToOneInThreeSAT C` is `2 + 3 * C.circuit.size`. -/
theorem circuitSATToOneInThreeSAT_clauses_length (C : CircuitSATInstance) :
    (circuitSATToOneInThreeSAT C).clauses.length = 2 + 3 * C.circuit.size := by
  rw [circuitSATToOneInThreeSAT_def]; dsimp only
  simp only [List.length_cons, List.length_flatMap, List.map_congr_left
    fun g _ ↦ gateOneInThreeClauses_length C.numInputs C.circuit.size g (C.circuit.gates g),
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  omega

private def oneInThreeBool (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

private lemma oneInThreeClause_satisfies_iff_bool {n : ℕ} (c : OneInThreeClause n)
    (τ : Fin n → Bool) : c.Satisfies τ ↔
      oneInThreeBool (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2) (τ c.2.2.1 == c.2.2.2) = true := by
  rw [OneInThreeClause.satisfies_iff]
  cases τ c.1.1 <;> cases c.1.2 <;> cases τ c.2.1.1 <;> cases c.2.1.2 <;>
    cases τ c.2.2.1 <;> cases c.2.2.2 <;> decide

private lemma evalLit_wireToLit (C : CircuitSATInstance) (x : Fin C.numInputs → Bool)
    (τ : Fin (C.numInputs + C.circuit.size + 1 + 3 * C.circuit.size) → Bool)
    (hin : ∀ i : Fin C.numInputs, τ ⟨i.val, by omega⟩ = x i)
    (hconst : τ ⟨C.numInputs + C.circuit.size, by omega⟩ = true)
    {k : ℕ} (hk : k ≤ C.circuit.size)
    (hgates : ∀ j : Fin k,
      τ ⟨C.numInputs + j.val, by omega⟩ = C.circuit.gateVal x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
    (w : BooleanCircuit.Wire (Fin C.numInputs) k) :
    (τ (wireToLit C.numInputs C.circuit.size hk w).1 ==
      (wireToLit C.numInputs C.circuit.size hk w).2) = C.circuit.wireVal x hk w := by
  cases w with
  | const b => simp [wireToLit, hconst]
  | input i => simp [wireToLit, hin i]
  | gate j => simp [wireToLit, hgates j]

private lemma gate1in3_compl_bool (o a u v w : Bool) :
    (oneInThreeBool o a false = true ∧ oneInThreeBool u v true = true ∧
      oneInThreeBool w false true = true) ↔
      (o = aᶜ ∧ u = false ∧ v = false ∧ w = false) := by
  cases o <;> cases a <;> cases u <;> cases v <;> cases w <;> decide

private lemma gate1in3_inf_bool (o a b u v w : Bool) :
    (oneInThreeBool o (!a) u = true ∧ oneInThreeBool o (!b) v = true ∧
      oneInThreeBool u v w = true) ↔
      (o = (a ⊓ b) ∧ u = (a && !(a && b)) ∧ v = (b && !(a && b)) ∧
        w = !((a && !(a && b)) || (b && !(a && b)))) := by
  cases o <;> cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> decide

private lemma gate1in3_sup_bool (o a b u v w : Bool) :
    (oneInThreeBool (!o) a u = true ∧ oneInThreeBool (!o) b v = true ∧
      oneInThreeBool u v w = true) ↔
      (o = (a ⊔ b) ∧ u = (!a && (a || b)) ∧ v = (!b && (a || b)) ∧
        w = !((!a && (a || b)) || (!b && (a || b)))) := by
  cases o <;> cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> decide

private def gateAuxBits {n k : ℕ} (gate : BooleanCircuit.Gate (Fin n) k)
    (x : Fin n → Bool) (prev : Fin k → Bool) : ℕ → Bool :=
  match gate with
  | .compl _ => fun _ ↦ false
  | .inf wa wb =>
    let a := wa.evalVal x prev; let b := wb.evalVal x prev; let o := a && b
    let u := a && !o; let v := b && !o
    fun r ↦ if r = 0 then u else if r = 1 then v else !(u || v)
  | .sup wa wb =>
    let a := wa.evalVal x prev; let b := wb.evalVal x prev; let o := a || b
    let u := !a && o; let v := !b && o
    fun r ↦ if r = 0 then u else if r = 1 then v else !(u || v)

private lemma gateOneInThreeClauses_iff (n s : ℕ) (g : Fin s)
    (gate : BooleanCircuit.Gate (Fin n) g.val)
    (τ : Fin (n + s + 1 + 3 * s) → Bool) (x : Fin n → Bool) (prev : Fin g.val → Bool)
    (hconst : τ ⟨n + s, by omega⟩ = true)
    (hw : ∀ w : BooleanCircuit.Wire (Fin n) g.val,
      (τ (wireToLit n s (Nat.le_of_lt g.isLt) w).1 ==
        (wireToLit n s (Nat.le_of_lt g.isLt) w).2) = w.evalVal x prev) :
    (∀ c ∈ gateOneInThreeClauses n s g gate, c.Satisfies τ) ↔
      (τ ⟨n + g.val, by omega⟩ = gate.evalVal x prev ∧
       τ ⟨n + s + 1 + 3 * g.val, by omega⟩ = gateAuxBits gate x prev 0 ∧
       τ ⟨n + s + 1 + 3 * g.val + 1, by omega⟩ = gateAuxBits gate x prev 1 ∧
       τ ⟨n + s + 1 + 3 * g.val + 2, by omega⟩ = gateAuxBits gate x prev 2) := by
  have hbt (b : Bool) : (b == true) = b := by cases b <;> rfl
  have hneg (w : BooleanCircuit.Wire (Fin n) g.val) :
      (τ (negLit (wireToLit n s (Nat.le_of_lt g.isLt) w)).1 ==
        (negLit (wireToLit n s (Nat.le_of_lt g.isLt) w)).2) = !(w.evalVal x prev) := by
    rw [← hw w]; generalize wireToLit n s (Nat.le_of_lt g.isLt) w = l
    rcases l with ⟨v, p⟩; dsimp only [negLit]; cases τ v <;> cases p <;> rfl
  have hbf (b : Bool) : (b == false) = !b := by cases b <;> rfl
  cases gate with
  | compl wa =>
    simp only [gateOneInThreeClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, oneInThreeClause_satisfies_iff_bool, hbt, hbf, hconst, Bool.not_true, hw wa,
      BooleanCircuit.Gate.evalVal_compl, gateAuxBits]
    exact gate1in3_compl_bool _ _ _ _ _
  | inf wa wb =>
    simp only [gateOneInThreeClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, oneInThreeClause_satisfies_iff_bool, hbt, hneg wa, hneg wb,
      BooleanCircuit.Gate.evalVal_inf, gateAuxBits, ↓reduceIte,
      show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide]
    exact gate1in3_inf_bool _ _ _ _ _ _
  | sup wa wb =>
    simp only [gateOneInThreeClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, oneInThreeClause_satisfies_iff_bool, negLit_mk, Bool.not_true, hbt, hbf,
      hw wa, hw wb, BooleanCircuit.Gate.evalVal_sup, gateAuxBits, ↓reduceIte,
      show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide]
    exact gate1in3_sup_bool _ _ _ _ _ _

private def gateAuxAt (C : CircuitSATInstance) (x : Fin C.numInputs → Bool) (k r : ℕ) : Bool :=
  if hk : k < C.circuit.size then
    gateAuxBits (C.circuit.gates ⟨k, hk⟩) x
      (fun j : Fin k ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt hk⟩) r
  else false

private def circuitExtOneInThree (C : CircuitSATInstance) (x : Fin C.numInputs → Bool) :
    Fin (C.numInputs + C.circuit.size + 1 + 3 * C.circuit.size) → Bool := fun i ↦
  if h₁ : i.val < C.numInputs then x ⟨i.val, h₁⟩
  else if h₂ : i.val < C.numInputs + C.circuit.size then
    C.circuit.gateVal x ⟨i.val - C.numInputs, by omega⟩
  else if _ : i.val = C.numInputs + C.circuit.size then true
  else
    let off := i.val - (C.numInputs + C.circuit.size + 1)
    gateAuxAt C x (off / 3) (off % 3)

/-- Exact parsimoniousness of `circuitSATToOneInThreeSAT`:
`countOneInThreeSAT (circuitSATToOneInThreeSAT C) = countCircuitSAT C`. -/
theorem countOneInThreeSAT_circuitSATToOneInThreeSAT (C : CircuitSATInstance) :
    countOneInThreeSAT (circuitSATToOneInThreeSAT C) = countCircuitSAT C := by
  rw [countOneInThreeSAT_def, countCircuitSAT_def, circuitSATToOneInThreeSAT_def]
  dsimp only; symm
  refine Finset.card_bij (fun x _ ↦ circuitExtOneInThree C x) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hin : ∀ i : Fin C.numInputs, circuitExtOneInThree C x ⟨i.val, by omega⟩ = x i :=
      fun i ↦ by simp [circuitExtOneInThree, i.isLt]
    have hconst :
        circuitExtOneInThree C x ⟨C.numInputs + C.circuit.size, by omega⟩ = true := by
      simp [circuitExtOneInThree]
    have hgates : ∀ j : Fin C.circuit.size,
        circuitExtOneInThree C x ⟨C.numInputs + j.val, by omega⟩ = C.circuit.gateVal x j :=
      fun j ↦ by
        simp [circuitExtOneInThree, show ¬ (C.numInputs + j.val < C.numInputs) by omega,
          show C.numInputs + j.val < C.numInputs + C.circuit.size by omega]
    have haux (g : Fin C.circuit.size) (r : ℕ) (hr : r < 3) :
        circuitExtOneInThree C x ⟨C.numInputs + C.circuit.size + 1 + 3 * g.val + r, by omega⟩ =
          gateAuxBits (C.circuit.gates g) x
            (fun j : Fin g.val ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt g.isLt⟩) r := by
      simp only [circuitExtOneInThree,
        show ¬ (C.numInputs + C.circuit.size + 1 + 3 * g.val + r < C.numInputs) by omega,
        show ¬ (C.numInputs + C.circuit.size + 1 + 3 * g.val + r < C.numInputs + C.circuit.size)
          by omega,
        show ¬ (C.numInputs + C.circuit.size + 1 + 3 * g.val + r = C.numInputs + C.circuit.size)
          by omega,
        ↓reduceDIte]
      rw [show C.numInputs + C.circuit.size + 1 + 3 * g.val + r -
          (C.numInputs + C.circuit.size + 1) = 3 * g.val + r by omega,
        show (3 * g.val + r) / 3 = g.val by omega, show (3 * g.val + r) % 3 = r by omega,
        gateAuxAt, dite_eq_left g.isLt]
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc
    · rw [oneInThreeClause_satisfies_iff_bool]; simp [hconst, oneInThreeBool]
    · rcases List.mem_cons.mp hc with rfl | hc
      · rw [oneInThreeClause_satisfies_iff_bool]
        have ho := (evalLit_wireToLit C x (circuitExtOneInThree C x) hin hconst le_rfl
          (fun j ↦ hgates j) C.circuit.output).trans hx
        dsimp only at ho ⊢; rw [ho, hconst]; rfl
      · rcases List.mem_flatMap.mp hc with ⟨g, _, hcg⟩
        exact ((gateOneInThreeClauses_iff C.numInputs C.circuit.size g (C.circuit.gates g)
          (circuitExtOneInThree C x) x
          (fun j : Fin g.val ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt g.isLt⟩) hconst
          (fun w ↦ evalLit_wireToLit C x (circuitExtOneInThree C x) hin hconst (Nat.le_of_lt g.isLt)
            (fun j ↦ hgates ⟨j.val, lt_trans j.isLt g.isLt⟩) w)).mpr
          ⟨(hgates g).trans (C.circuit.gateVal_eq x g),
            haux g 0 (by omega), haux g 1 (by omega), haux g 2 (by omega)⟩) c hcg
  · intro x₁ _ x₂ _ heq; funext i
    simpa [circuitExtOneInThree, i.isLt] using congrFun heq ⟨i.val, by omega⟩
  · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    let x : Fin C.numInputs → Bool := fun i ↦ τ ⟨i.val, by omega⟩
    have hconst : τ ⟨C.numInputs + C.circuit.size, by omega⟩ = true := by
      have hc := (oneInThreeClause_satisfies_iff_bool _ τ).mp (hτ _ (List.mem_cons_self ..))
      cases h : τ ⟨C.numInputs + C.circuit.size, by omega⟩
      · simp [h, oneInThreeBool] at hc
      · rfl
    have hgates : ∀ (k : ℕ) (hk : k < C.circuit.size),
        τ ⟨C.numInputs + k, by omega⟩ = C.circuit.gateVal x ⟨k, hk⟩ ∧
        τ ⟨C.numInputs + C.circuit.size + 1 + 3 * k, by omega⟩ =
          gateAuxBits (C.circuit.gates ⟨k, hk⟩) x
            (fun j : Fin k ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt hk⟩) 0 ∧
        τ ⟨C.numInputs + C.circuit.size + 1 + 3 * k + 1, by omega⟩ =
          gateAuxBits (C.circuit.gates ⟨k, hk⟩) x
            (fun j : Fin k ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt hk⟩) 1 ∧
        τ ⟨C.numInputs + C.circuit.size + 1 + 3 * k + 2, by omega⟩ =
          gateAuxBits (C.circuit.gates ⟨k, hk⟩) x
            (fun j : Fin k ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt hk⟩) 2 := fun k ↦ by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk; let g : Fin C.circuit.size := ⟨k, hk⟩
        have hcl : ∀ c ∈ gateOneInThreeClauses C.numInputs C.circuit.size g (C.circuit.gates g),
            c.Satisfies τ := fun c hc ↦ hτ c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hc⟩)))
        have hspec := (gateOneInThreeClauses_iff C.numInputs C.circuit.size g (C.circuit.gates g)
          τ x (fun j : Fin g.val ↦ C.circuit.gateVal x ⟨j.val, lt_trans j.isLt g.isLt⟩) hconst
          (fun w ↦ evalLit_wireToLit C x τ (fun _ ↦ rfl) hconst (Nat.le_of_lt g.isLt)
            (fun j ↦ (ih j.val j.isLt (lt_trans j.isLt hk)).1) w)).mp hcl
        exact ⟨hspec.1.trans (C.circuit.gateVal_eq x g).symm, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
    refine ⟨x, ?_, funext fun ⟨i, hi⟩ ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [CircuitSATInstance.eval_def, BooleanCircuit.Circuit.eval_def]
      have ho := (oneInThreeClause_satisfies_iff_bool _ τ).mp
        (hτ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      dsimp only at ho; rw [hconst] at ho
      have hot : (τ (wireToLit C.numInputs C.circuit.size le_rfl C.circuit.output).1 ==
          (wireToLit C.numInputs C.circuit.size le_rfl C.circuit.output).2) = true := by
        cases h : (τ (wireToLit C.numInputs C.circuit.size le_rfl C.circuit.output).1 ==
            (wireToLit C.numInputs C.circuit.size le_rfl C.circuit.output).2)
        · simp [h, oneInThreeBool] at ho
        · rfl
      rw [← evalLit_wireToLit C x τ (fun _ ↦ rfl) hconst le_rfl
        (fun j ↦ (hgates j.val j.isLt).1) C.circuit.output, hot]
    · by_cases h₁ : i < C.numInputs
      · simp only [circuitExtOneInThree, h₁, ↓reduceDIte, x]
      · by_cases h₂ : i < C.numInputs + C.circuit.size
        · simp only [circuitExtOneInThree, h₁, ↓reduceDIte, h₂]
          rw [← (hgates (i - C.numInputs) (by omega)).1]; congr 1; apply Fin.ext; dsimp only; omega
        · by_cases h₃ : i = C.numInputs + C.circuit.size
          · subst h₃; simp only [circuitExtOneInThree, h₁, h₂, ↓reduceDIte]; exact hconst.symm
          · simp only [circuitExtOneInThree, h₁, h₂, h₃, ↓reduceDIte]
            let off := i - (C.numInputs + C.circuit.size + 1)
            have hg : off / 3 < C.circuit.size := by omega
            have hs := (hgates (off / 3) hg).2
            change gateAuxAt C x (off / 3) (off % 3) = τ ⟨i, hi⟩
            rw [gateAuxAt, dite_eq_left hg]
            rcases (show off % 3 = 0 ∨ off % 3 = 1 ∨ off % 3 = 2 by omega) with hr | hr | hr
            · rw [hr, ← hs.1]; congr 1; apply Fin.ext; dsimp only; omega
            · rw [hr, ← hs.2.1]; congr 1; apply Fin.ext; dsimp only; omega
            · rw [hr, ← hs.2.2]; congr 1; apply Fin.ext; dsimp only; omega

private lemma wireLit_tok_eq (n s : ℕ) {k : ℕ} (hk : k ≤ s) (w : BooleanCircuit.Wire (Fin n) k) :
    (wireToLit n s hk w).1.val =
      (if (wireTokens w).getD 0 0 = 0 then n + s
       else if (wireTokens w).getD 0 0 = 1 then (wireTokens w).getD 1 0
       else n + (wireTokens w).getD 1 0) ∧
    (cond (wireToLit n s hk w).2 1 0 : ℕ) =
      (if (wireTokens w).getD 0 0 = 0 then (wireTokens w).getD 1 0 else 1) := by
  cases w <;> simp [wireToLit]

private lemma encClause_eq {n : ℕ} (c : OneInThreeClause n) :
    ([c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0,
      c.2.2.1.val, cond c.2.2.2 1 0]).flatMap encodeUnaryToken =
    encClause6 c.1.1.val (cond c.1.2 1 0) c.2.1.1.val (cond c.2.1.2 1 0)
      c.2.2.1.val (cond c.2.2.2 1 0) := by
  simp [encClause6, List.append_assoc]

private def gateOneInThreeChunk (n s g gt t1 i1 t2 i2 : ℕ) : List Bool :=
  let v1 := if decide (t1 = 0) then n + s else if decide (t1 = 1) then i1 else n + i1
  let p1 := if decide (t1 = 0) then i1 else 1
  let v2 := if decide (t2 = 0) then n + s else if decide (t2 = 1) then i2 else n + i2
  let p2 := if decide (t2 = 0) then i2 else 1
  let u := n + s + 1 + 3 * g; let v := u + 1; let w := u + 2
  if decide (gt = 0) then
    encClause6 (n + g) 1 v1 p1 (n + s) 0 ++ encClause6 u 1 v 1 (n + s) 1 ++
      encClause6 w 1 (n + s) 0 (n + s) 1
  else if decide (gt = 1) then
    encClause6 (n + g) 1 v1 (1 - p1) u 1 ++ encClause6 (n + g) 1 v2 (1 - p2) v 1 ++
      encClause6 u 1 v 1 w 1
  else
    encClause6 (n + g) 0 v1 p1 u 1 ++ encClause6 (n + g) 0 v2 p2 v 1 ++
      encClause6 u 1 v 1 w 1

private lemma encodeGateOneInThree_eq (n s : ℕ) (g : Fin s)
    (gate : BooleanCircuit.Gate (Fin n) g.val) :
    ((gateOneInThreeClauses n s g gate).flatMap fun c ↦
      encClause6 c.1.1.val (cond c.1.2 1 0) c.2.1.1.val (cond c.2.1.2 1 0)
        c.2.2.1.val (cond c.2.2.2 1 0)) =
    gateOneInThreeChunk n s g.val ((gateTokens gate).getD 0 0) ((gateTokens gate).getD 1 0)
      ((gateTokens gate).getD 2 0) ((gateTokens gate).getD 3 0) ((gateTokens gate).getD 4 0) := by
  have hneg (b : Bool) : (cond (!b) 1 0 : ℕ) = 1 - cond b 1 0 := by cases b <;> rfl
  cases gate with
  | compl wa =>
    have hw := wireLit_tok_eq n s (Nat.le_of_lt g.isLt) wa
    have ht1 : (gateTokens (.compl wa)).getD 1 0 = (wireTokens wa).getD 0 0 := by cases wa <;> rfl
    have hi1 : (gateTokens (.compl wa)).getD 2 0 = (wireTokens wa).getD 1 0 := by cases wa <;> rfl
    have hgt : (gateTokens (.compl wa)).getD 0 0 = 0 := rfl
    simp only [gateOneInThreeClauses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      gateOneInThreeChunk, hgt, ht1, hi1, decide_true, ↓reduceIte, Bool.cond_true, Bool.cond_false,
      hw.1, hw.2, decide_eq_true_eq, List.append_assoc]
  | inf wa wb =>
    have hw1 := wireLit_tok_eq n s (Nat.le_of_lt g.isLt) wa
    have hw2 := wireLit_tok_eq n s (Nat.le_of_lt g.isLt) wb
    have ht1 : (gateTokens (.inf wa wb)).getD 1 0 = (wireTokens wa).getD 0 0 := by cases wa <;> rfl
    have hi1 : (gateTokens (.inf wa wb)).getD 2 0 = (wireTokens wa).getD 1 0 := by cases wa <;> rfl
    have ht2 : (gateTokens (.inf wa wb)).getD 3 0 = (wireTokens wb).getD 0 0 := by
      cases wa <;> cases wb <;> rfl
    have hi2 : (gateTokens (.inf wa wb)).getD 4 0 = (wireTokens wb).getD 1 0 := by
      cases wa <;> cases wb <;> rfl
    have hgt : (gateTokens (.inf wa wb)).getD 0 0 = 1 := rfl
    simp only [gateOneInThreeClauses, negLit, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      gateOneInThreeChunk, hgt, ht1, hi1, ht2, hi2, decide_true, show ¬ (1 = 0) by decide,
      ↓reduceIte, Bool.cond_true, hneg, hw1.1, hw1.2, hw2.1, hw2.2, decide_eq_true_eq,
      List.append_assoc]
  | sup wa wb =>
    have hw1 := wireLit_tok_eq n s (Nat.le_of_lt g.isLt) wa
    have hw2 := wireLit_tok_eq n s (Nat.le_of_lt g.isLt) wb
    have ht1 : (gateTokens (.sup wa wb)).getD 1 0 = (wireTokens wa).getD 0 0 := by cases wa <;> rfl
    have hi1 : (gateTokens (.sup wa wb)).getD 2 0 = (wireTokens wa).getD 1 0 := by cases wa <;> rfl
    have ht2 : (gateTokens (.sup wa wb)).getD 3 0 = (wireTokens wb).getD 0 0 := by
      cases wa <;> cases wb <;> rfl
    have hi2 : (gateTokens (.sup wa wb)).getD 4 0 = (wireTokens wb).getD 1 0 := by
      cases wa <;> cases wb <;> rfl
    have hgt : (gateTokens (.sup wa wb)).getD 0 0 = 2 := rfl
    simp only [gateOneInThreeClauses, negLit, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      gateOneInThreeChunk, hgt, ht1, hi1, ht2, hi2, show ¬ (2 = 0) by decide,
      show ¬ (2 = 1) by decide, ↓reduceIte, Bool.cond_true, Bool.not_true, Bool.cond_false,
      hw1.1, hw1.2, hw2.1, hw2.2, decide_eq_true_eq, List.append_assoc]

private def circuitToOneInThreeHeaderBits (C : CircuitSATInstance) : List Bool :=
  let n := C.numInputs; let s := C.circuit.size
  let oLit := wireToLit n s le_rfl C.circuit.output
  ((encodeUnaryToken (n + s + 1 + 3 * s) ++ encodeUnaryToken (2 + 3 * s)) ++
    encClause6 (n + s) 1 (n + s) 0 (n + s) 0) ++
    encClause6 oLit.1.val (cond oLit.2 1 0) (n + s) 0 (n + s) 0

private def circuitToOneInThreeBodyBits (C : CircuitSATInstance) : List Bool :=
  (List.range C.circuit.size).flatMap fun g ↦
    gateOneInThreeChunk C.numInputs C.circuit.size g
      (nthUnaryTok (encodeCircuitSAT C) (4 + 5 * g + 0))
      (nthUnaryTok (encodeCircuitSAT C) (4 + 5 * g + 1))
      (nthUnaryTok (encodeCircuitSAT C) (4 + 5 * g + 2))
      (nthUnaryTok (encodeCircuitSAT C) (4 + 5 * g + 3))
      (nthUnaryTok (encodeCircuitSAT C) (4 + 5 * g + 4))

private lemma circuitToOneInThreeHeaderBits_computable :
    ComputableInPolyTime encodeCircuitSAT (id : List Bool → List Bool)
      circuitToOneInThreeHeaderBits := by
  have hn := computableInPolyTime_numInputs_circuitSAT
  have hs := computableInPolyTime_size_circuitSAT
  have hns := padd hn hs; have h3s := pmul (pconst 3) hs
  have hhdr := papp (petok (padd (padd hns (pconst 1)) h3s)) (petok (padd (pconst 2) h3s))
  have hcCl := pencClause6 hns (pconst 1) hns (pconst 0) hns (pconst 0)
  have hotag := computableInPolyTime_circuitTok 2; have hoidx := computableInPolyTime_circuitTok 3
  have hov := ComputableInPolyTime.ite (peq hotag (pconst 0)) hns
    (ComputableInPolyTime.ite (peq hotag (pconst 1)) hoidx (padd hn hoidx))
  have hop := ComputableInPolyTime.ite (peq hotag (pconst 0)) hoidx (pconst 1)
  have hoCl := pencClause6 hov hop hns (pconst 0) hns (pconst 0)
  refine (papp (papp hhdr hcCl) hoCl).of_eq fun C ↦ ?_
  dsimp only [circuitToOneInThreeHeaderBits]
  have hot2 : nthUnaryTok (encodeCircuitSAT C) 2 = (wireTokens C.circuit.output).getD 0 0 := by
    rw [nthUnaryTok_encodeCircuitSAT, circuitSATTokens_def]; cases C.circuit.output <;> rfl
  have hot3 : nthUnaryTok (encodeCircuitSAT C) 3 = (wireTokens C.circuit.output).getD 1 0 := by
    rw [nthUnaryTok_encodeCircuitSAT, circuitSATTokens_def]; cases C.circuit.output <;> rfl
  have hw := wireLit_tok_eq C.numInputs C.circuit.size le_rfl C.circuit.output
  rw [hot2, hot3, hw.1, hw.2]; simp only [decide_eq_true_eq]

private lemma circuitToOneInThreeBodyBits_computable :
    ComputableInPolyTime encodeCircuitSAT (id : List Bool → List Bool)
      circuitToOneInThreeBodyBits := by
  have hn := computableInPolyTime_numInputs_circuitSAT
  have hs := computableInPolyTime_size_circuitSAT
  let encP := encodeProdList encodeCircuitSAT unaryUnit
  have hnP : ComputableInPolyTime encP unaryUnit (fun p : CircuitSATInstance × ℕ ↦ p.1.numInputs) :=
    pfst.comp hn
  have hnsP := padd hnP (pfst.comp hs); have hgt := computableInPolyTime_gateTok 0
  have ht1 := computableInPolyTime_gateTok 1; have hi1 := computableInPolyTime_gateTok 2
  have ht2 := computableInPolyTime_gateTok 3; have hi2 := computableInPolyTime_gateTok 4
  have hv1 := ComputableInPolyTime.ite (peq ht1 (pconst 0)) hnsP
    (ComputableInPolyTime.ite (peq ht1 (pconst 1)) hi1 (padd hnP hi1))
  have hp1 := ComputableInPolyTime.ite (peq ht1 (pconst 0)) hi1 (pconst 1)
  have hv2 := ComputableInPolyTime.ite (peq ht2 (pconst 0)) hnsP
    (ComputableInPolyTime.ite (peq ht2 (pconst 1)) hi2 (padd hnP hi2))
  have hp2 := ComputableInPolyTime.ite (peq ht2 (pconst 0)) hi2 (pconst 1)
  have hnp1 := psub (pconst 1) hp1; have hnp2 := psub (pconst 1) hp2
  have hvg := padd hnP psnd
  have hu := padd (padd hnsP (pconst 1)) (pmul (pconst 3) psnd)
  have hv := padd hu (pconst 1); have hw := padd hu (pconst 2)
  have hcompl := papp (papp (pencClause6 hvg (pconst 1) hv1 hp1 hnsP (pconst 0))
    (pencClause6 hu (pconst 1) hv (pconst 1) hnsP (pconst 1)))
    (pencClause6 hw (pconst 1) hnsP (pconst 0) hnsP (pconst 1))
  have hinf := papp (papp (pencClause6 hvg (pconst 1) hv1 hnp1 hu (pconst 1))
    (pencClause6 hvg (pconst 1) hv2 hnp2 hv (pconst 1)))
    (pencClause6 hu (pconst 1) hv (pconst 1) hw (pconst 1))
  have hsup := papp (papp (pencClause6 hvg (pconst 0) hv1 hp1 hu (pconst 1))
    (pencClause6 hvg (pconst 0) hv2 hp2 hv (pconst 1)))
    (pencClause6 hu (pconst 1) hv (pconst 1) hw (pconst 1))
  have hchunk : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p ↦ gateOneInThreeChunk p.1.numInputs p.1.circuit.size p.2
        (nthUnaryTok (encodeCircuitSAT p.1) (4 + 5 * p.2 + 0))
        (nthUnaryTok (encodeCircuitSAT p.1) (4 + 5 * p.2 + 1))
        (nthUnaryTok (encodeCircuitSAT p.1) (4 + 5 * p.2 + 2))
        (nthUnaryTok (encodeCircuitSAT p.1) (4 + 5 * p.2 + 3))
        (nthUnaryTok (encodeCircuitSAT p.1) (4 + 5 * p.2 + 4))) :=
    (ComputableInPolyTime.ite (peq hgt (pconst 0)) hcompl
      (ComputableInPolyTime.ite (peq hgt (pconst 1)) hinf hsup)).of_eq fun _ ↦ rfl
  exact (hs.build_flatMap_bool hchunk).of_eq fun _ ↦ rfl

/-- The direct parsimonious reduction `circuitSATToOneInThreeSAT` is computable in polynomial
time. -/
theorem computableInPolyTime_circuitSATToOneInThreeSAT :
    ComputableInPolyTime encodeCircuitSAT encodeOneInThreeSAT circuitSATToOneInThreeSAT := by
  refine pof_encode_eq (papp circuitToOneInThreeHeaderBits_computable
    circuitToOneInThreeBodyBits_computable) fun C ↦ ?_
  rw [encodeOneInThreeSAT_def, oneInThreeSATTokens_def, List.flatMap_append, List.flatMap_assoc,
    circuitSATToOneInThreeSAT_clauses_length, circuitSATToOneInThreeSAT_def]
  dsimp only [circuitToOneInThreeHeaderBits]
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_congr fun c _ ↦ encClause_eq c, List.flatMap_cons, List.flatMap_cons]
  have hbody : circuitToOneInThreeBodyBits C =
      ((List.finRange C.circuit.size).flatMap fun g ↦
          gateOneInThreeClauses C.numInputs C.circuit.size g (C.circuit.gates g)).flatMap fun c ↦
        encClause6 c.1.1.val (cond c.1.2 1 0) c.2.1.1.val (cond c.2.1.2 1 0)
          c.2.2.1.val (cond c.2.2.2 1 0) := by
    dsimp only [circuitToOneInThreeBodyBits]
    rw [List.flatMap_assoc]; symm
    refine flatMap_finRange_eq_range C.circuit.size _ _ fun g ↦ ?_
    have htok (r : ℕ) (hr : r < 5) : nthUnaryTok (encodeCircuitSAT C) (4 + 5 * g.val + r) =
        (gateTokens (C.circuit.gates g)).getD r 0 := by
      rw [nthUnaryTok_encodeCircuitSAT, circuitSATTokens_gate_getD C g r hr]
    rw [encodeGateOneInThree_eq C.numInputs C.circuit.size g (C.circuit.gates g),
      htok 0 (by omega), htok 1 (by omega), htok 2 (by omega), htok 3 (by omega), htok 4 (by omega)]
  simp only [hbody, List.append_assoc]; rfl

/-! ### Section 2: Non-Parsimoniousness of Schaefer's 3-Clause Gadget -/

/-- Schaefer's 3-clause `1-in-3SAT` gadget `1in3(¬x, u₁, u₂) ∧ 1in3(y, u₂, u₃) ∧ 1in3(¬z, u₃, u₄)`
over 7 variables (`0 = x, 1 = y, 2 = z, 3..6 = u₁..u₄`). -/
def schaeferGadgetClauses : List (OneInThreeClause 7) :=
  [((⟨0, by omega⟩, false), (⟨3, by omega⟩, true), (⟨4, by omega⟩, true)),
   ((⟨1, by omega⟩, true), (⟨4, by omega⟩, true), (⟨5, by omega⟩, true)),
   ((⟨2, by omega⟩, false), (⟨5, by omega⟩, true), (⟨6, by omega⟩, true))]

/-- Counterexample showing Schaefer's 3-clause `1-in-3SAT` gadget is not parsimonious: on
`(x, y, z) = (true, false, true)` both `(false, true, false, true)` and
`(true, false, true, false)` satisfy all three clauses. -/
theorem schaeferGadget_not_parsimonious :
    ∃ τ₁ τ₂ : Fin 7 → Bool, τ₁ ≠ τ₂ ∧
      (∀ i : Fin 3, τ₁ ⟨i.val, by omega⟩ = τ₂ ⟨i.val, by omega⟩) ∧
      (∀ c ∈ schaeferGadgetClauses, c.Satisfies τ₁) ∧
      (∀ c ∈ schaeferGadgetClauses, c.Satisfies τ₂) := by
  let τ₁ : Fin 7 → Bool := fun i ↦ match i.val with
    | 0 | 2 | 4 | 6 => true | _ => false
  let τ₂ : Fin 7 → Bool := fun i ↦ match i.val with
    | 0 | 2 | 3 | 5 => true | _ => false
  refine ⟨τ₁, τ₂, fun h ↦ by have := congrFun h ⟨3, by omega⟩; simp [τ₁, τ₂] at this,
    fun i ↦ by fin_cases i <;> rfl, ?_, ?_⟩ <;>
  · intro c hc; simp only [schaeferGadgetClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide

end Computability
