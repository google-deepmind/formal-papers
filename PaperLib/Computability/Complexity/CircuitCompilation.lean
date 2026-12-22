module

public import PaperLib.Computability.Circuit.Grafting
public import PaperLib.Computability.Circuit.ShannonCount
public import PaperLib.Computability.Complexity.CookLevin.Tableau
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

/-!
# Polynomial-Time Spacetime Circuit Compilation ($\mathrm{P} \subseteq \mathrm{P}/\mathrm{poly}$)

This module compiles deterministic polynomial-time multi-stack Turing machines (`Turing.FinTM2`)
into polynomial-size De Morgan Boolean circuits (`BooleanCircuit.Circuit`):

- **Parallel finite-type gate-array grafting**: `BooleanCircuit.GateArray.appendFamily`,
  `BooleanCircuit.GateArray.appendFamilyOut`, `BooleanCircuit.GateArray.appendFintype`, and
  `BooleanCircuit.GateArray.appendFintypeOut`, grafting indexed families of subcircuits reading
  earlier stage wires with exact additive gate counts.
- **Deterministic spacetime circuit compilation ($\mathrm{P} \subseteq \mathrm{P}/\mathrm{poly}$)**:
  `Turing.TM2ComputableInPolyTime.circuit` and `Turing.TM2ComputableInPolyTime.circuitPoly`,
  unrolling `Computability.compileFinTM2` across `T(m)` micro-steps into a polynomial-size
  `BooleanCircuit.Circuit (Fin m)`, yielding `Computability.InP.exists_poly_circuit`.

## Main declarations

- `BooleanCircuit.GateArray.appendFamily`, `BooleanCircuit.GateArray.appendFamilyOut`,
  `BooleanCircuit.GateArray.appendFintype`, `BooleanCircuit.GateArray.appendFintypeOut`: parallel
  gate-array subcircuit grafting.
- `Turing.TM2ComputableInPolyTime.circuit`, `Turing.TM2ComputableInPolyTime.circuitPoly`,
  `Turing.TM2ComputableInPolyTime.size_circuit_le`, `Turing.TM2ComputableInPolyTime.eval_circuit`,
  `Computability.InP.exists_poly_circuit`, `Computability.exists_inP_circuit_nontrivial`: spacetime
  circuit unrolling and $\mathrm{P} \subseteq \mathrm{P}/\mathrm{poly}$.

## References

* Jan Krajíček, *A limitation on the KPT interpolation*, arXiv:2004.02448 (2020) (source
  licensed under CC BY 4.0).
-/

public section

namespace BooleanCircuit

namespace GateArray

section ParallelGrafting

variable {β B : Type*}

private def appendFamilyAux (G : GateArray β) :
    ∀ (n : ℕ) {α : Fin n → Type*} (_cs : (i : Fin n) → Circuit (α i))
      (_wMaps : (i : Fin n) → α i → Wire β G.size), {G' : GateArray β // G.IsPrefixOf G'}
  | 0, _, _, _ => ⟨G, IsPrefixOf.refl G⟩
  | n + 1, _, cs, wMaps =>
    let prev := appendFamilyAux G n (fun i ↦ cs i.castSucc) (fun i ↦ wMaps i.castSucc)
    ⟨prev.val.appendGates (cs (Fin.last n))
      (fun x ↦ (wMaps (Fin.last n) x).castLE prev.property.size_le),
     prev.property.trans (isPrefixOf_appendGates _ _ _)⟩

/-- Sequentially grafts an indexed family of `n` circuits `cs : (i : Fin n) → Circuit (α i)` onto
`G : GateArray β`, where every circuit's input map `wMaps i` reads stage-`G.size` wires of `G`. -/
def appendFamily (G : GateArray β) (n : ℕ) {α : Fin n → Type*}
    (cs : (i : Fin n) → Circuit (α i)) (wMaps : (i : Fin n) → α i → Wire β G.size) :
    GateArray β :=
  (appendFamilyAux G n cs wMaps).val

/-- `G` is a gate-array prefix of `G.appendFamily n cs wMaps`. -/
theorem isPrefixOf_appendFamily (G : GateArray β) (n : ℕ) {α : Fin n → Type*}
    (cs : (i : Fin n) → Circuit (α i)) (wMaps : (i : Fin n) → α i → Wire β G.size) :
    G.IsPrefixOf (G.appendFamily n cs wMaps) :=
  (appendFamilyAux G n cs wMaps).property

/-- Exact gate-size law for `GateArray.appendFamily`. -/
@[simp, grind =] theorem size_appendFamily (G : GateArray β) :
    ∀ (n : ℕ) {α : Fin n → Type*} (cs : (i : Fin n) → Circuit (α i))
      (wMaps : (i : Fin n) → α i → Wire β G.size),
      (G.appendFamily n cs wMaps).size = G.size + ∑ i : Fin n, (cs i).size
  | 0, _, _, _ => by simp [appendFamily, appendFamilyAux]
  | n + 1, _, cs, wMaps => by
    have ih := size_appendFamily G n (fun i ↦ cs i.castSucc) (fun i ↦ wMaps i.castSucc)
    dsimp only [appendFamily, appendFamilyAux] at ih ⊢
    rw [size_appendGates, ih, Fin.sum_univ_castSucc]
    omega

/-- Output wires in `G.appendFamily n cs wMaps` corresponding to the `n` grafted subcircuits. -/
def appendFamilyOut (G : GateArray β) :
    ∀ (n : ℕ) {α : Fin n → Type*} (cs : (i : Fin n) → Circuit (α i))
      (wMaps : (i : Fin n) → α i → Wire β G.size),
      Fin n → Wire β (G.appendFamily n cs wMaps).size
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, _, cs, wMaps, i =>
    if h : i.val < n then
      (G.appendFamilyOut n (fun j ↦ cs j.castSucc) (fun j ↦ wMaps j.castSucc) ⟨i.val, h⟩).castLE
        (by
          dsimp only [appendFamily, appendFamilyAux]
          rw [size_appendGates]
          exact Nat.le_add_right _ _)
    else
      ((G.appendFamily n (fun j ↦ cs j.castSucc) (fun j ↦ wMaps j.castSucc)).appendOut
        (cs (Fin.last n))
        (fun x ↦ (wMaps (Fin.last n) x).castLE
          (G.isPrefixOf_appendFamily n _ _).size_le)).castLE
        (by dsimp only [appendFamily, appendFamilyAux, isPrefixOf_appendFamily]; exact le_rfl)

/-- Exact evaluation law for `GateArray.appendFamilyOut`. -/
theorem wireVal_appendFamilyOut [BooleanAlgebra B] (G : GateArray β) :
    ∀ (n : ℕ) {α : Fin n → Type*} (cs : (i : Fin n) → Circuit (α i))
      (wMaps : (i : Fin n) → α i → Wire β G.size) (v : β → B) (i : Fin n),
      (G.appendFamily n cs wMaps).wireVal v le_rfl (G.appendFamilyOut n cs wMaps i) =
        (cs i).eval (fun x ↦ G.wireVal v le_rfl (wMaps i x))
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, _, cs, wMaps, v, i => by
    let prev := appendFamilyAux G n (fun j ↦ cs j.castSucc) (fun j ↦ wMaps j.castSucc)
    have hp₁ : G.IsPrefixOf prev.val := prev.property
    have hp₂ : (G.appendFamily n (fun j ↦ cs j.castSucc) (fun j ↦ wMaps j.castSucc)).IsPrefixOf
        (G.appendFamily (n + 1) cs wMaps) := isPrefixOf_appendGates _ _ _
    by_cases h : i.val < n
    · have hi : i = (⟨i.val, h⟩ : Fin n).castSucc := by ext; rfl
      simp only [appendFamilyOut, h, ↓reduceDIte]
      rw [wireVal_castLE, wireVal_of_isPrefixOf hp₂ v le_rfl,
        wireVal_appendFamilyOut G n _ _ v ⟨i.val, h⟩, ← hi]
    · have hi : i = Fin.last n := by ext; simp only [Fin.val_last]; omega
      subst hi
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, appendFamilyOut, wireVal_castLE]
      change (prev.val.appendGates (cs (Fin.last n)) _).wireVal v le_rfl
        (prev.val.appendOut (cs (Fin.last n)) _) = _
      rw [wireVal_appendOut]
      refine (cs (Fin.last n)).eval_congr fun x ↦ ?_
      rw [wireVal_castLE, wireVal_of_isPrefixOf hp₁ v le_rfl]

/-- Parallel grafting of a `[Fintype ι]`-indexed family of circuits onto `G : GateArray β`. -/
noncomputable def appendFintype (G : GateArray β) {ι : Type*} [Fintype ι] {α : ι → Type*}
    (cs : (i : ι) → Circuit (α i)) (wMaps : (i : ι) → α i → Wire β G.size) : GateArray β :=
  let e := Fintype.equivFin ι
  G.appendFamily (Fintype.card ι) (fun r ↦ cs (e.symm r)) (fun r ↦ wMaps (e.symm r))

/-- `G` is a gate-array prefix of `G.appendFintype cs wMaps`. -/
theorem isPrefixOf_appendFintype (G : GateArray β) {ι : Type*} [Fintype ι] {α : ι → Type*}
    (cs : (i : ι) → Circuit (α i)) (wMaps : (i : ι) → α i → Wire β G.size) :
    G.IsPrefixOf (G.appendFintype cs wMaps) :=
  G.isPrefixOf_appendFamily _ _ _

/-- Exact gate-size law for `GateArray.appendFintype`. -/
@[simp, grind =] theorem size_appendFintype (G : GateArray β) {ι : Type*} [Fintype ι]
    {α : ι → Type*} (cs : (i : ι) → Circuit (α i)) (wMaps : (i : ι) → α i → Wire β G.size) :
    (G.appendFintype cs wMaps).size = G.size + ∑ i : ι, (cs i).size := by
  dsimp only [appendFintype]
  rw [size_appendFamily]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i ↦ (cs i).size)

/-- Output wires in `G.appendFintype cs wMaps` indexed directly by `i : ι`. -/
noncomputable def appendFintypeOut (G : GateArray β) {ι : Type*} [Fintype ι] {α : ι → Type*}
    (cs : (i : ι) → Circuit (α i)) (wMaps : (i : ι) → α i → Wire β G.size) (i : ι) :
    Wire β (G.appendFintype cs wMaps).size :=
  let e := Fintype.equivFin ι
  G.appendFamilyOut (Fintype.card ι) (fun r ↦ cs (e.symm r)) (fun r ↦ wMaps (e.symm r)) (e i)

/-- Exact evaluation law for `GateArray.appendFintypeOut`. -/
theorem wireVal_appendFintypeOut [BooleanAlgebra B] (G : GateArray β) {ι : Type*} [Fintype ι]
    {α : ι → Type*} (cs : (i : ι) → Circuit (α i)) (wMaps : (i : ι) → α i → Wire β G.size)
    (v : β → B) (i : ι) :
    (G.appendFintype cs wMaps).wireVal v le_rfl (G.appendFintypeOut cs wMaps i) =
      (cs i).eval (fun x ↦ G.wireVal v le_rfl (wMaps i x)) := by
  dsimp only [appendFintype, appendFintypeOut]
  rw [wireVal_appendFamilyOut, (Fintype.equivFin ι).symm_apply_apply]

end ParallelGrafting

end GateArray

end BooleanCircuit

namespace Turing

open BooleanCircuit Computability

section SpacetimeUnrolling

private abbrev CtrlIn {tm : FinTM2} (M : MicroCompiled tm) : Type :=
  Fin (microBCtrl M) ⊕ (Fin M.nK × Fin (microBSym M))

private abbrev CellIn {tm : FinTM2} (M : MicroCompiled tm) : Type :=
  Fin (microBCtrl M) ⊕ (Fin 3 × Fin (microBSym M))

private abbrev LayerIdx {tm : FinTM2} (M : MicroCompiled tm) (S : ℕ) : Type :=
  Fin (microBCtrl M) ⊕ (Fin M.nK × Fin S × Fin (microBSym M))

private def nextCtrlBitFn {tm : FinTM2} (M : MicroCompiled tm) (b : Fin (microBCtrl M))
    (w : CtrlIn M → Bool) : Bool :=
  let c0 := decodeCtrlBits M.nPC M.nσ (fun i ↦ w (.inl i))
  let top : Fin M.nK → Option (Fin M.C) :=
    fun k ↦ decodeOptFinBits M.C (fun i ↦ w (.inr (k, i)))
  let hs : Option (Fin M.C) :=
    match c0.1 with
    | none => none
    | some pc =>
      match M.prog pc with
      | .peek k _ _ | .pop k _ _ => top k
      | _ => none
  match c0.2 with
  | some v0 =>
    let nxt := microStepCtrl M.prog c0.1 v0 hs
    encodeCtrlBits M.nPC M.nσ nxt.1 nxt.2 b
  | none => false

private def nextCellBitFn {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero : Bool)
    (b : Fin (microBSym M)) (w : CellIn M → Bool) : Bool :=
  let c0 := decodeCtrlBits M.nPC M.nσ (fun i ↦ w (.inl i))
  let left := decodeOptFinBits M.C (fun i ↦ w (.inr (0, i)))
  let cur := decodeOptFinBits M.C (fun i ↦ w (.inr (1, i)))
  let right := decodeOptFinBits M.C (fun i ↦ w (.inr (2, i)))
  let nxtSym : Option (Fin M.C) :=
    match c0.1, c0.2 with
    | none, some _ => cur
    | some pc, some v0 =>
      match M.prog pc with
      | .push k' f _ => if k' = k then (if isZero then some (f v0) else left) else cur
      | .pop k' _ _ => if k' = k then right else cur
      | _ => cur
    | _, _ => none
  encodeOptFinBits M.C nxtSym b

private noncomputable def ctrlStepCircuit {tm : FinTM2} (M : MicroCompiled tm)
    (b : Fin (microBCtrl M)) : Circuit (CtrlIn M) :=
  dnfCircuit (nextCtrlBitFn M b)

private noncomputable def cellStepCircuit {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (isZero : Bool) (b : Fin (microBSym M)) : Circuit (CellIn M) :=
  dnfCircuit (nextCellBitFn M k isZero b)

private def maxCellBitGates {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  2 ^ Fintype.card (CellIn M) * (2 * Fintype.card (CellIn M) + 1)

private lemma size_cellStepCircuit_le {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (z : Bool) (b : Fin (microBSym M)) :
    (cellStepCircuit M k z b).size ≤ maxCellBitGates M := by
  dsimp only [cellStepCircuit, maxCellBitGates]
  refine (size_dnfCircuit_le_card_filter (nextCellBitFn M k z b)).trans ?_
  refine Nat.mul_le_mul_right _ ?_
  calc (Finset.univ.filter fun a : CellIn M → Bool ↦ nextCellBitFn M k z b a = true).card
      ≤ (Finset.univ : Finset (CellIn M → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ Fintype.card (CellIn M) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

private noncomputable def ctrlLayerGates {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  ∑ b : Fin (microBCtrl M), (ctrlStepCircuit M b).size

private def initNegGates (m : ℕ) : GateArray (Fin m) :=
  ⟨m, fun k ↦ .compl (.input k)⟩

private lemma wireVal_initNegGates_gate (m : ℕ) (x : Fin m → Bool) (i : Fin m) :
    (initNegGates m).wireVal x le_rfl (.gate ⟨i.val, i.isLt⟩) = !(x i) := by
  let C : Circuit (Fin m) := ⟨m, fun k ↦ .compl (.input k), .const false⟩
  change C.gateVal x ⟨i.val, i.isLt⟩ = !(x i)
  rw [C.gateVal_eq]
  rfl

private def inputBitWire {m : ℕ} (bF bT : Bool) (i : Fin m) : Wire (Fin m) (initNegGates m).size :=
  match bF, bT with
  | false, false => .const false
  | true, true => .const true
  | false, true => .input i
  | true, false => .gate ⟨i.val, i.isLt⟩

private lemma wireVal_inputBitWire {m : ℕ} (bF bT : Bool) (x : Fin m → Bool) (i : Fin m) :
    (initNegGates m).wireVal x le_rfl (inputBitWire bF bT i) = (if x i then bT else bF) := by
  cases bF <;> cases bT
  · rw [inputBitWire, GateArray.wireVal_const_bool]; cases x i <;> rfl
  · rw [inputBitWire, GateArray.wireVal_input]; cases x i <;> rfl
  · rw [inputBitWire, wireVal_initNegGates_gate]; cases x i <;> rfl
  · rw [inputBitWire, GateArray.wireVal_const_bool]; cases x i <;> rfl

private def initLayerWires {α β : Type} {f : List Bool → β} {eb : β → List α}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) :
    LayerIdx M S → Wire (Fin m) (initNegGates m).size
  | .inl b => .const (encodeCtrlBits M.nPC M.nσ (some M.pcMain) M.vInit b)
  | .inr (k, j, b) =>
    if k = M.eK MV.tm.k₀ then
      if hj : j.val < m then
        inputBitWire
          (encodeOptFinBits M.C (some (M.inSym (MV.inputAlphabet.invFun false))) b)
          (encodeOptFinBits M.C (some (M.inSym (MV.inputAlphabet.invFun true))) b)
          ⟨j.val, hj⟩
      else .const (encodeOptFinBits M.C none b)
    else .const (encodeOptFinBits M.C none b)

private abbrev layerInType {tm : FinTM2} (M : MicroCompiled tm) (S : ℕ) : LayerIdx M S → Type
  | .inl _ => CtrlIn M
  | .inr _ => CellIn M

private noncomputable def layerSubcircuit {tm : FinTM2} (M : MicroCompiled tm) (S : ℕ) :
    (idx : LayerIdx M S) → Circuit (layerInType M S idx)
  | .inl b => ctrlStepCircuit M b
  | .inr (k, j, b) => cellStepCircuit M k (decide (j.val = 0)) b

private def layerWireMap {tm : FinTM2} (M : MicroCompiled tm) {m S : ℕ} (hS : 0 < S)
    (G : GateArray (Fin m)) (prev : LayerIdx M S → Wire (Fin m) G.size) :
    (idx : LayerIdx M S) → layerInType M S idx → Wire (Fin m) G.size
  | .inl _, .inl c => prev (.inl c)
  | .inl _, .inr (k, s) => prev (.inr (k, ⟨0, hS⟩, s))
  | .inr _, .inl c => prev (.inl c)
  | .inr (k, j, _), .inr (r, s) =>
    if r.val = 0 then
      if _ : j.val = 0 then .const (encodeOptFinBits M.C none s)
      else prev (.inr (k, ⟨j.val - 1, by have := j.isLt; omega⟩, s))
    else if r.val = 1 then
      prev (.inr (k, j, s))
    else
      if hj1 : j.val + 1 < S then prev (.inr (k, ⟨j.val + 1, hj1⟩, s))
      else .const (encodeOptFinBits M.C none s)

private noncomputable def stepLayerFamily {tm : FinTM2} (M : MicroCompiled tm) {m S : ℕ}
    (hS : 0 < S) (G : GateArray (Fin m)) (prev : LayerIdx M S → Wire (Fin m) G.size) :
    Σ G' : GateArray (Fin m), LayerIdx M S → Wire (Fin m) G'.size :=
  ⟨G.appendFintype (layerSubcircuit M S) (layerWireMap M hS G prev),
   G.appendFintypeOut (layerSubcircuit M S) (layerWireMap M hS G prev)⟩

private noncomputable def unrollLayers {α β : Type} {f : List Bool → β} {eb : β → List α}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) (hS : 0 < S) :
    ℕ → Σ G : GateArray (Fin m), LayerIdx M S → Wire (Fin m) G.size
  | 0 => ⟨initNegGates m, initLayerWires MV M m S⟩
  | t + 1 =>
    let cur := unrollLayers MV M m S hS t
    stepLayerFamily M hS cur.1 cur.2

private lemma size_stepLayerFamily_le {tm : FinTM2} (M : MicroCompiled tm) {m S : ℕ}
    (hS : 0 < S) (G : GateArray (Fin m)) (prev : LayerIdx M S → Wire (Fin m) G.size) :
    (stepLayerFamily M hS G prev).1.size ≤
      G.size + (ctrlLayerGates M + M.nK * S * microBSym M * maxCellBitGates M) := by
  dsimp only [stepLayerFamily]
  rw [GateArray.size_appendFintype, Fintype.sum_sum_type]
  have hctrl :
      (∑ b : Fin (microBCtrl M), (layerSubcircuit M S (.inl b)).size) = ctrlLayerGates M := rfl
  have hcell : (∑ p : Fin M.nK × Fin S × Fin (microBSym M),
      (layerSubcircuit M S (.inr p)).size) ≤
      M.nK * S * microBSym M * maxCellBitGates M := by
    calc (∑ p : Fin M.nK × Fin S × Fin (microBSym M),
          (cellStepCircuit M p.1 (decide (p.2.1.val = 0)) p.2.2).size)
        ≤ ∑ _p : Fin M.nK × Fin S × Fin (microBSym M), maxCellBitGates M :=
          Finset.sum_le_sum fun p _ ↦ size_cellStepCircuit_le M p.1 _ p.2.2
      _ = M.nK * S * microBSym M * maxCellBitGates M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  omega

private lemma size_unrollLayers_le {α β : Type} {f : List Bool → β} {eb : β → List α}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) (hS : 0 < S) (t : ℕ) :
    (unrollLayers MV M m S hS t).1.size ≤
      m + t * (ctrlLayerGates M + M.nK * S * microBSym M * maxCellBitGates M) := by
  induction t with
  | zero => simp [unrollLayers, initNegGates]
  | succ t ih =>
    dsimp only [unrollLayers]
    have hstep := size_stepLayerFamily_le M hS (unrollLayers MV M m S hS t).1
      (unrollLayers MV M m S hS t).2
    rw [Nat.succ_mul]
    omega

private lemma wireVal_unrollLayers {α β : Type} {f : List Bool → β} {eb : β → List α}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) eb f)
    (M : MicroCompiled MV.tm) (m S : ℕ) (hS : 0 < S) (x : Fin m → Bool) :
    let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit,
        fun k ↦ if k = M.eK MV.tm.k₀ then
          ((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym else [])
    ∀ (t : ℕ), m + t ≤ S →
      let cfg := (microStep M.prog)^[t] initCfg
      let cur := unrollLayers MV M m S hS t
      (∀ b : Fin (microBCtrl M),
        cur.1.wireVal x le_rfl (cur.2 (.inl b)) = encodeCtrlBits M.nPC M.nσ cfg.1 cfg.2.1 b) ∧
      (∀ (k : Fin M.nK) (j : Fin S) (b : Fin (microBSym M)),
        cur.1.wireVal x le_rfl (cur.2 (.inr (k, j, b))) =
          encodeOptFinBits M.C (cfg.2.2 k)[j.val]? b) := by
  intro initCfg t hmt
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, unrollLayers]
    refine ⟨fun b ↦ GateArray.wireVal_const_bool _ _ _ _, fun k j b ↦ ?_⟩
    dsimp only [initLayerWires, initCfg]
    by_cases hk : k = M.eK MV.tm.k₀
    · simp only [hk, ↓reduceIte]
      by_cases hj : j.val < m
      · simp only [hj, ↓reduceDIte, wireVal_inputBitWire]
        have hget : (((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym)[j.val]? =
            some (M.inSym (MV.inputAlphabet.invFun (x ⟨j.val, hj⟩))) := by
          simp [hj]
        rw [hget]
        cases x ⟨j.val, hj⟩ <;> rfl
      · simp only [hj, ↓reduceDIte, GateArray.wireVal_const_bool]
        have hnone : (((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym)[j.val]? = none :=
          List.getElem?_eq_none (by simp; omega)
        rw [hnone]
    · simp [hk]
  | succ t ih =>
    obtain ⟨ihCtrl, ihCell⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set cfg := (microStep M.prog)^[t] initCfg
    rw [microStep_def]
    have hlen : ∀ k : Fin M.nK, (cfg.2.2 k).length ≤ m + t := fun k ↦ by
      have h0 : (initCfg.2.2 k).length ≤ m := by
        dsimp only [initCfg]; split_ifs <;> simp
      exact (length_iterate_microStep_le M.prog initCfg t k).trans (by omega)
    dsimp only [unrollLayers, stepLayerFamily]
    set cur := unrollLayers MV M m S hS t
    refine ⟨fun b ↦ ?_, fun k j b ↦ ?_⟩
    · rw [GateArray.wireVal_appendFintypeOut]
      dsimp only [layerSubcircuit, ctrlStepCircuit, layerWireMap]
      rw [eval_dnfCircuit]
      dsimp only [nextCtrlBitFn]
      have hc : (fun i ↦ cur.1.wireVal x le_rfl (cur.2 (.inl i))) =
          encodeCtrlBits M.nPC M.nσ cfg.1 cfg.2.1 := funext ihCtrl
      have htop : ∀ k : Fin M.nK,
          (fun i ↦ cur.1.wireVal x le_rfl (cur.2 (.inr (k, ⟨0, hS⟩, i)))) =
          encodeOptFinBits M.C (cfg.2.2 k).head? := fun k ↦ by
        ext i; rw [ihCell k ⟨0, hS⟩ i, List.head?_eq_getElem?]
      simp only [hc, decodeCtrlBits_encodeCtrlBits, htop, decodeOptFinBits_encodeOptFinBits]
      rw [microReadHead_def]
      cases cfg.1 with
      | none => rfl
      | some pc => dsimp only; cases M.prog pc <;> rfl
    · rw [GateArray.wireVal_appendFintypeOut]
      dsimp only [layerSubcircuit, cellStepCircuit, layerWireMap]
      rw [eval_dnfCircuit]
      dsimp only [nextCellBitFn]
      have hc : (fun i ↦ cur.1.wireVal x le_rfl (cur.2 (.inl i))) =
          encodeCtrlBits M.nPC M.nσ cfg.1 cfg.2.1 := funext ihCtrl
      have hleft : (fun s ↦ cur.1.wireVal x le_rfl
          (if _ : j.val = 0 then .const (encodeOptFinBits M.C none s)
           else cur.2 (.inr (k, ⟨j.val - 1, by have := j.isLt; omega⟩, s)))) =
          encodeOptFinBits M.C (if j.val = 0 then none else (cfg.2.2 k)[j.val - 1]?) := by
        ext s; split_ifs with hj0
        · exact GateArray.wireVal_const_bool _ _ _ _
        · exact ihCell k ⟨j.val - 1, by have := j.isLt; omega⟩ s
      have hcur : (fun s ↦ cur.1.wireVal x le_rfl (cur.2 (.inr (k, j, s)))) =
          encodeOptFinBits M.C (cfg.2.2 k)[j.val]? := funext (ihCell k j)
      have hright : (fun s ↦ cur.1.wireVal x le_rfl
          (if hj1 : j.val + 1 < S then cur.2 (.inr (k, ⟨j.val + 1, hj1⟩, s))
           else .const (encodeOptFinBits M.C none s))) =
          encodeOptFinBits M.C (cfg.2.2 k)[j.val + 1]? := by
        ext s; split_ifs with hj1
        · exact ihCell k ⟨j.val + 1, hj1⟩ s
        · rw [GateArray.wireVal_const_bool]
          have hnone : (cfg.2.2 k)[j.val + 1]? = none :=
            List.getElem?_eq_none (by have := hlen k; omega)
          rw [hnone]
      simp only [Fin.val_zero, Fin.val_one, Fin.isValue,
        show (2 : Fin 3).val = 2 from rfl, ↓reduceIte, Nat.one_ne_zero,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        hc, decodeCtrlBits_encodeCtrlBits, hleft, hcur, hright, decodeOptFinBits_encodeOptFinBits]
      congr 1
      rw [microStepStk_def]
      cases cfg.1 with
      | none => rfl
      | some pc =>
        dsimp only
        cases M.prog pc with
        | push k' f _ =>
          by_cases hkk : k' = k
          · simp only [hkk, ↓reduceIte]
            rcases eq_or_ne j.val 0 with hj0 | hj0
            · simp [hj0]
            · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
              simp [hj']
          · simp [hkk]
        | pop k' _ _ =>
          by_cases hkk : k' = k
          · simp [hkk]
          · simp [hkk]
        | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

/-- Compiles a polynomial-time Boolean `FinTM2` machine `MV` at input length `m : ℕ` into a
De Morgan circuit `Circuit (Fin m)` computing `x ↦ d (List.ofFn x)`. -/
noncomputable def TM2ComputableInPolyTime.circuit {d : List Bool → Bool}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool d) (m : ℕ) :
    Circuit (Fin m) :=
  let M := compileFinTM2 MV.tm
  let T := M.maxDepth * MV.time.eval m
  let S := m + T + 1
  have hS : 0 < S := by omega
  let finLayer := unrollLayers MV M m S hS T
  let outBlock : Circuit (Fin (microBSym M)) :=
    dnfCircuit fun w ↦
      ((decodeOptFinBits M.C w).bind (M.ev MV.tm.k₁)).map MV.outputAlphabet.toFun == some true
  let outWires : Fin (microBSym M) → Wire (Fin m) finLayer.1.size :=
    fun b ↦ finLayer.2 (.inr (M.eK MV.tm.k₁, ⟨0, hS⟩, b))
  (finLayer.1.appendGates outBlock outWires).toCircuit
    (finLayer.1.appendOut outBlock outWires)

/-- Polynomial gate-size bound `p(m)` for `MV.circuit m`. -/
noncomputable def TM2ComputableInPolyTime.circuitPoly {d : List Bool → Bool}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool d) : Polynomial ℕ :=
  let M := compileFinTM2 MV.tm
  let tPoly : Polynomial ℕ := Polynomial.C M.maxDepth * MV.time
  let sPoly : Polynomial ℕ := Polynomial.X + tPoly + Polynomial.C 1
  let outBlock : Circuit (Fin (microBSym M)) :=
    dnfCircuit fun w ↦
      ((decodeOptFinBits M.C w).bind (M.ev MV.tm.k₁)).map MV.outputAlphabet.toFun == some true
  Polynomial.X +
    tPoly * (Polynomial.C (ctrlLayerGates M) +
      Polynomial.C (M.nK * microBSym M * maxCellBitGates M) * sPoly) +
    Polynomial.C outBlock.size

/-- Every unrolled circuit `MV.circuit m` has gate size bounded by `MV.circuitPoly.eval m`. -/
theorem TM2ComputableInPolyTime.size_circuit_le {d : List Bool → Bool}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool d) (m : ℕ) :
    (MV.circuit m).size ≤ MV.circuitPoly.eval m := by
  dsimp only [TM2ComputableInPolyTime.circuit, TM2ComputableInPolyTime.circuitPoly]
  set M := compileFinTM2 MV.tm
  set T := M.maxDepth * MV.time.eval m
  set S := m + T + 1
  rw [GateArray.size_toCircuit, GateArray.size_appendGates]
  have hunroll := size_unrollLayers_le MV M m S (by omega) T
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hmul : M.nK * S * microBSym M * maxCellBitGates M =
      M.nK * microBSym M * maxCellBitGates M * S := by ring
  rw [hmul] at hunroll
  exact Nat.add_le_add_right hunroll _

/-- Exact evaluation law for `MV.circuit m`: evaluating at `x : Fin m → Bool` computes
`d (List.ofFn x)`. -/
@[simp, grind =] theorem TM2ComputableInPolyTime.eval_circuit {d : List Bool → Bool}
    (MV : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool d) (m : ℕ)
    (x : Fin m → Bool) :
    (MV.circuit m).eval x = d (List.ofFn x) := by
  dsimp only [TM2ComputableInPolyTime.circuit]
  set M := compileFinTM2 MV.tm
  set T := M.maxDepth * MV.time.eval m
  set S := m + T + 1
  have hS : 0 < S := by omega
  rw [GateArray.eval_toCircuit, GateArray.wireVal_appendOut, eval_dnfCircuit]
  have ⟨_, hCell⟩ := wireVal_unrollLayers MV M m S hS x T (by omega)
  have hout := MV.outputsFun (List.ofFn x)
  have hlen_x : (List.ofFn x).length = m := List.length_ofFn
  have hout' : TM2OutputsInTime MV.tm ((List.ofFn x).map MV.inputAlphabet.invFun)
      (some ((encodeBool (d (List.ofFn x))).map MV.outputAlphabet.invFun)) (MV.time.eval m) := by
    simpa [hlen_x] using hout
  have hsim := M.simulate_outputsInTime hout'
  have hwires : (fun b ↦ (unrollLayers MV M m S hS T).1.wireVal x le_rfl
      ((unrollLayers MV M m S hS T).2 (.inr (M.eK MV.tm.k₁, ⟨0, hS⟩, b)))) =
      encodeOptFinBits M.C
        (((microStep M.prog)^[T]
          (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
            ((List.ofFn x).map MV.inputAlphabet.invFun).map M.inSym else [])).2.2
            (M.eK MV.tm.k₁)).head? := by
    ext b; rw [hCell (M.eK MV.tm.k₁) ⟨0, hS⟩ b, List.head?_eq_getElem?]
  rw [hwires, decodeOptFinBits_encodeOptFinBits, hsim.2]
  cases d (List.ofFn x) <;> simp [encodeBool]

end SpacetimeUnrolling

end Turing

namespace Computability

open BooleanCircuit Turing

/-- Uniform-to-nonuniform inclusion $\mathrm{P} \subseteq \mathrm{P}/\mathrm{poly}$: every binary
language `L ∈ InP id` is decided by a polynomial-size family of De Morgan Boolean circuits. -/
theorem InP.exists_poly_circuit {L : Set (List Bool)}
    (hL : InP (id : List Bool → List Bool) L) :
    ∃ p : Polynomial ℕ, ∀ n : ℕ, ∃ C : Circuit (Fin n),
      C.size ≤ p.eval n ∧ ∀ x : Fin n → Bool, C.eval x = true ↔ List.ofFn x ∈ L := by
  rcases inP_iff.mp hL with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨MV⟩
  exact ⟨MV.circuitPoly, fun n ↦ ⟨MV.circuit n, MV.size_circuit_le n,
    fun x ↦ by rw [MV.eval_circuit, hdL]⟩⟩

/-- Non-vacuity witness for `InP.exists_poly_circuit`: the non-constant polynomial-time language of
binary strings starting with `true` compiles to circuits distinguishing `(true, false)` from
`(false, true)` at length `n = 2`. -/
theorem exists_inP_circuit_nontrivial :
    ∃ (L : Set (List Bool)) (p : Polynomial ℕ) (C : Circuit (Fin 2)),
      InP (id : List Bool → List Bool) L ∧ C.size ≤ p.eval 2 ∧
      C.eval (fun i : Fin 2 ↦ i.val == 0) = true ∧
      C.eval (fun i : Fin 2 ↦ i.val == 1) = false := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hL : InP (id : List Bool → List Bool) L :=
    InP.of_bool_computableInPolyTime _ computableInPolyTime_list_headD
  obtain ⟨p, hp⟩ := hL.exists_poly_circuit
  obtain ⟨C, hsz, hC⟩ := hp 2
  refine ⟨L, p, C, hL, hsz, ?_, ?_⟩
  · exact (hC _).mpr (by decide)
  · rw [Bool.eq_false_iff]
    intro htrue
    have hmem : List.ofFn (fun i : Fin 2 ↦ i.val == 1) ∈ L := (hC _).mp htrue
    exact absurd hmem (by decide)

end Computability
