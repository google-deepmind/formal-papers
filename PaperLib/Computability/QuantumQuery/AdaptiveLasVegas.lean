module

public import PaperLib.Computability.QuantumQuery.Adaptive
public import PaperLib.Computability.QuantumQuery.ControlledGrover
public import PaperLib.Computability.QueryComplexity.RelationalYao

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Bit-Flip Quantum Queries and Adaptive Las Vegas Compilation

This module develops the canonical boolean bit-flip quantum query family `stdBitQuery`,
single-measurement simulation combinators (`extendAncilla`, `liftExtend`, `padDummyQueries`,
`simulateMap`, `simulateXor`), quantum compilation of deterministic and randomized classical
decision trees (`ofDTree`, `ofRandDTree`), and finite-branching adaptive expected-time quantum
query algorithms (`AdaptiveQuantumAlg`) with Markov truncation (`toBoundedSingleAlgRel`,
`toBoundedSingleAlg`) under standard Lean axioms.

## References

* Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev, *Complexity of learning matchings and half
  graphs via edge queries*, arXiv:2507.03151 (2026) (source licensed under CC BY 4.0).
-/

public section
open scoped ENNReal
universe u v w

namespace QuantumQuery

/-! ### Ancilla Extension Associativity and Recasting -/

section ExtendQueryAPI
variable {D R G : Type*}

@[simp, grind =] theorem extendQuery_zero (Q : QuantumQuery D R) : extendQuery Q 0 = Q := by rfl
@[simp, grind =] theorem extendQuery_m' (Q : QuantumQuery D R) (d : ℕ) :
    (extendQuery Q d).m' = Q.m' := by rfl
@[simp, grind =] theorem extendQuery_m'' (Q : QuantumQuery D R) (d : ℕ) :
    (extendQuery Q d).m'' = Q.m'' := by rfl
@[simp, grind =] theorem extendQuery_Z (Q : QuantumQuery D R) (d : ℕ) :
    (extendQuery Q d).Z = Q.Z := by rfl
@[simp, grind =] theorem extendQuery_τ (Q : QuantumQuery D R) (d : ℕ) :
    (extendQuery Q d).τ = Q.τ := by rfl
@[simp, grind =] theorem extendQuery_β (Q : QuantumQuery D R) (d : ℕ) :
    (extendQuery Q d).β = Q.β := by rfl

/-- Extending `Q` sequentially by `d₁` and `d₂` ancilla qubits equals extending by `d₁ + d₂`. -/
theorem extendQuery_extendQuery (Q : QuantumQuery D R) (d₁ d₂ : ℕ) :
    extendQuery (extendQuery Q d₁) d₂ = extendQuery Q (d₁ + d₂) := by
  rcases Q with ⟨m, m', m'', hm, Z, hZ, τ, β⟩
  change (⟨(m + d₁) + d₂, m', m'', _, Z, hZ, τ, β⟩ : QuantumQuery D R) =
    ⟨m + (d₁ + d₂), m', m'', _, Z, hZ, τ, β⟩
  congr 1; exact Nat.add_assoc m d₁ d₂

/-- Transport a single-measurement quantum algorithm along `A.query = Q₂`. -/
noncomputable def QuantumAlgorithm.recastQuery
    (A : QuantumAlgorithm D R G) {Q₂ : QuantumQuery D R} (hQ : A.query = Q₂) :
    QuantumAlgorithm D R G :=
  { query := Q₂, numQueries := A.numQueries, initState := Fin.cast (by rw [hQ]) A.initState,
    unitaries := fun r ↦
      ((castQubitHilbert (congrArg QuantumQuery.m hQ)).symm.trans (A.unitaries r)).trans
        (castQubitHilbert (congrArg QuantumQuery.m hQ)),
    output := fun idx ↦ A.output (Fin.cast (by rw [← hQ]) idx) }
@[simp, grind =] theorem QuantumAlgorithm.recastQuery_query
    (A : QuantumAlgorithm D R G) {Q₂ : QuantumQuery D R} (hQ : A.query = Q₂) :
    (A.recastQuery hQ).query = Q₂ := by rfl
@[simp, grind =] theorem QuantumAlgorithm.recastQuery_numQueries
    (A : QuantumAlgorithm D R G) {Q₂ : QuantumQuery D R} (hQ : A.query = Q₂) :
    (A.recastQuery hQ).numQueries = A.numQueries := by rfl
@[simp, grind =] theorem QuantumAlgorithm.recastQuery_prob
    (A : QuantumAlgorithm D R G) {Q₂ : QuantumQuery D R} (hQ : A.query = Q₂)
    (f : D → R) (C : Set G) : (A.recastQuery hQ).prob f C = A.prob f C := by
  classical
  rcases A with ⟨Q₁, n, U, init, out⟩; dsimp only at hQ; subst hQ
  rw [QuantumAlgorithm.prob_def, QuantumAlgorithm.prob_def]
  have hfinal : (QuantumAlgorithm.recastQuery ⟨Q₁, n, U, init, out⟩ rfl).finalState f =
      (⟨Q₁, n, U, init, out⟩ : QuantumAlgorithm D R G).finalState f := by
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.finalState_def,
      QuantumAlgorithm.evalOp_def, QuantumAlgorithm.evalOp_def]
    dsimp only [QuantumAlgorithm.recastQuery]
    simp only [Fin.cast_refl, id_eq, castQubitHilbert_refl]; congr 2
  rw [hfinal]; congr 1

/-- Transport a single-measurement quantum algorithm along `A.numQueries = n₂`. -/
noncomputable def QuantumAlgorithm.recastNumQueries
    (A : QuantumAlgorithm D R G) {n₂ : ℕ} (hn : A.numQueries = n₂) : QuantumAlgorithm D R G :=
  { query := A.query, numQueries := n₂, unitaries := fun r ↦ A.unitaries (r.cast (by rw [hn])),
    initState := A.initState, output := A.output }
@[simp, grind =] theorem QuantumAlgorithm.recastNumQueries_query
    (A : QuantumAlgorithm D R G) {n₂ : ℕ} (hn : A.numQueries = n₂) :
    (A.recastNumQueries hn).query = A.query := by rfl
@[simp, grind =] theorem QuantumAlgorithm.recastNumQueries_numQueries
    (A : QuantumAlgorithm D R G) {n₂ : ℕ} (hn : A.numQueries = n₂) :
    (A.recastNumQueries hn).numQueries = n₂ := by rfl
@[simp, grind =] theorem QuantumAlgorithm.recastNumQueries_prob
    (A : QuantumAlgorithm D R G) {n₂ : ℕ} (hn : A.numQueries = n₂)
    (f : D → R) (C : Set G) : (A.recastNumQueries hn).prob f C = A.prob f C := by
  classical
  rw [(A.recastNumQueries hn).prob_def, A.prob_def]
  have hfinal : (A.recastNumQueries hn).finalState f = A.finalState f := by
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.finalState_def,
      QuantumAlgorithm.evalOp_def, QuantumAlgorithm.evalOp_def]
    exact congrArg (fun L ↦ L (EuclideanSpace.single A.initState 1))
      (evalOpAux_cast A.query f hn.symm A.unitaries)
  rw [hfinal]; dsimp only [QuantumAlgorithm.recastNumQueries]; rfl

private lemma evalBlockSeq_embedAncilla {α β : Type*} [Fintype α] [Fintype β]
    {Bα : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α}
    {B : EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β)} (b₀ : β)
    (hB : ∀ z, B (embedAncilla b₀ z) = embedAncilla b₀ (Bα z)) :
    (t : ℕ) → (Ut : Fin (t + 1) → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) →
    (z : EuclideanSpace ℂ α) →
    evalBlockSeq B t (fun r ↦ tensorRight (Ut r)) (embedAncilla b₀ z) =
      embedAncilla b₀ (evalBlockSeq Bα t Ut z)
  | 0, _, _ => by simp [evalBlockSeq_zero, tensorRight_embedAncilla]
  | s + 1, Ut, z => by
    rw [evalBlockSeq_succ, evalBlockSeq_succ]; simp only [LinearIsometryEquiv.trans_apply]
    rw [evalBlockSeq_embedAncilla b₀ hB s (fun j ↦ Ut j.castSucc) z, hB, tensorRight_embedAncilla]

/-- Embed `A` into `extendQuery A.query d` by initializing `d` fresh ancilla qubits to `0`. -/
noncomputable def QuantumAlgorithm.extendAncilla
    (A : QuantumAlgorithm D R G) (d : ℕ) : QuantumAlgorithm D R G :=
  let e := extendStateEquiv A.query d
  let Φ : EuclideanSpace ℂ (Fin (2 ^ A.query.m) × Fin (2 ^ d)) ≃ₗᵢ[ℂ]
      QubitHilbert (extendQuery A.query d).m := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  { query := extendQuery A.query d, numQueries := A.numQueries, initState := e (A.initState, 0),
    unitaries := fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ,
    output := fun idx ↦ A.output (e.symm idx).1 }
@[simp, grind =] theorem QuantumAlgorithm.extendAncilla_query
    (A : QuantumAlgorithm D R G) (d : ℕ) : (A.extendAncilla d).query = extendQuery A.query d := by
  rfl
@[simp, grind =] theorem QuantumAlgorithm.extendAncilla_numQueries
    (A : QuantumAlgorithm D R G) (d : ℕ) : (A.extendAncilla d).numQueries = A.numQueries := by rfl
@[simp, grind =] theorem QuantumAlgorithm.extendAncilla_prob
    (A : QuantumAlgorithm D R G) (d : ℕ) (f : D → R) (C : Set G) :
    (A.extendAncilla d).prob f C = A.prob f C := by
  classical
  let Q' := (A.extendAncilla d).query
  let e : (Fin (2 ^ A.query.m) × Fin (2 ^ d)) ≃ Fin (2 ^ Q'.m) := extendStateEquiv A.query d
  let Φ : EuclideanSpace ℂ (Fin (2 ^ A.query.m) × Fin (2 ^ d)) ≃ₗᵢ[ℂ] QubitHilbert Q'.m :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hB : (Φ.trans (Q'.unitary f)).trans Φ.symm = tensorRight (A.query.unitary f) :=
    extendQuery_unitary_conj A.query d f
  have hfinal : (A.extendAncilla d).finalState f =
      Φ (embedAncilla (0 : Fin (2 ^ d)) (A.finalState f)) := by
    rw [(A.extendAncilla d).finalState_def, (A.extendAncilla d).evalOp_def,
      evalOpAux_eq_evalBlockSeq]
    change evalBlockSeq (Q'.unitary f) A.numQueries
      (fun r ↦ (Φ.symm.trans (tensorRight (A.unitaries r))).trans Φ)
      (EuclideanSpace.single (e (A.initState, 0)) 1) = _
    rw [evalBlockSeq_conj Φ (tensorRight (A.query.unitary f)) (Q'.unitary f) hB]
    simp only [LinearIsometryEquiv.trans_apply]; congr 1
    have hinit : Φ.symm (EuclideanSpace.single (e (A.initState, 0)) (1 : ℂ)) =
        embedAncilla 0 (EuclideanSpace.single A.initState 1) := by
      rw [embedAncilla_single]; dsimp only [Φ]
      rw [LinearIsometryEquiv.piLpCongrLeft_symm, EuclideanSpace.piLpCongrLeft_single,
        Equiv.symm_apply_apply]
    rw [hinit, evalBlockSeq_embedAncilla 0 (fun z ↦ tensorRight_embedAncilla _ 0 z),
      ← evalOpAux_eq_evalBlockSeq, ← A.evalOp_def, ← A.finalState_def]
  rw [(A.extendAncilla d).prob_def, hfinal, A.prob_def]
  exact sum_norm_sq_embedAncilla_equiv e 0 (A.finalState f) A.output C

/-- Lift `A` on `extendQuery Q d₁` to `extendQuery Q d₂` whenever `d₁ ≤ d₂`. -/
noncomputable def QuantumAlgorithm.liftExtend {Q : QuantumQuery D R}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (A : QuantumAlgorithm D R G)
    (hQ : A.query = extendQuery Q d₁) : QuantumAlgorithm D R G :=
  ((A.recastQuery hQ).extendAncilla (d₂ - d₁)).recastQuery (by
    rw [extendAncilla_query, recastQuery_query, extendQuery_extendQuery, Nat.add_sub_of_le hle])
@[simp, grind =] theorem QuantumAlgorithm.liftExtend_query {Q : QuantumQuery D R}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (A : QuantumAlgorithm D R G) (hQ : A.query = extendQuery Q d₁) :
    (A.liftExtend hle hQ).query = extendQuery Q d₂ := by
  dsimp only [QuantumAlgorithm.liftExtend]; exact recastQuery_query _ _
@[simp, grind =] theorem QuantumAlgorithm.liftExtend_numQueries {Q : QuantumQuery D R}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (A : QuantumAlgorithm D R G) (hQ : A.query = extendQuery Q d₁) :
    (A.liftExtend hle hQ).numQueries = A.numQueries := by
  dsimp only [QuantumAlgorithm.liftExtend]
  rw [recastQuery_numQueries, extendAncilla_numQueries, recastQuery_numQueries]
@[simp, grind =] theorem QuantumAlgorithm.liftExtend_prob {Q : QuantumQuery D R}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (A : QuantumAlgorithm D R G)
    (hQ : A.query = extendQuery Q d₁) (f : D → R) (C : Set G) :
    (A.liftExtend hle hQ).prob f C = A.prob f C := by
  dsimp only [QuantumAlgorithm.liftExtend]
  rw [recastQuery_prob, extendAncilla_prob, recastQuery_prob]
end ExtendQueryAPI

/-! ### Canonical Bit-Flip Query Family and Single-Measurement Simulations -/

section StdBitQuery
private lemma addMod_zero_fin {k : ℕ} (a : Fin (2 ^ k)) : addMod 0 a = a := addMod_zero_left a

/-- Canonical boolean bit-flip quantum query on `D → Bool` for a finite nonempty domain `D`,
with `k + 1` index qubits (`k = Nat.clog 2 (Fintype.card D)` plus a `Fin 2` active-query flag),
`1` output qubit (`β b = if b then 1 else 0`), and `0` ancilla qubits. -/
noncomputable def stdBitQuery (D : Type*) [Fintype D] [Nonempty D] : QuantumQuery D Bool :=
  let N := Fintype.card D; let k := Nat.clog 2 N; let eD : Fin N ≃ D := (Fintype.equivFin D).symm
  let eIdx : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
  { m := k + 1 + 1, m' := k + 1, m'' := 1, hm := le_rfl,
    Z := {idx | (eIdx.symm idx).2 = 0 ∧ (eIdx.symm idx).1.val < N},
    hZ := ⟨eIdx (⟨0, Nat.pos_of_ne_zero (by positivity)⟩, 0), by
      change (eIdx.symm (eIdx _)).2 = 0 ∧ (eIdx.symm (eIdx _)).1.val < Fintype.card D
      rw [Equiv.symm_apply_apply]; exact ⟨rfl, Fintype.card_pos⟩⟩,
    τ := fun ⟨idx, hidx⟩ ↦ eD ⟨(eIdx.symm idx).1.val, hidx.2⟩,
    β := fun b : Bool ↦ if b then 1 else 0 }
@[simp, grind =] theorem stdBitQuery_m (D : Type*) [Fintype D] [Nonempty D] :
    (stdBitQuery D).m = Nat.clog 2 (Fintype.card D) + 1 + 1 := by rfl
@[simp, grind =] theorem stdBitQuery_m' (D : Type*) [Fintype D] [Nonempty D] :
    (stdBitQuery D).m' = Nat.clog 2 (Fintype.card D) + 1 := by rfl
@[simp, grind =] theorem stdBitQuery_m'' (D : Type*) [Fintype D] [Nonempty D] :
    (stdBitQuery D).m'' = 1 := by rfl
@[simp, grind =] theorem stdBitQuery_β (D : Type*) [Fintype D] [Nonempty D] (b : Bool) :
    (stdBitQuery D).β b = if b then 1 else 0 := by rfl
@[grind =] theorem val_stdBitQuery_β (D : Type*) [Fintype D] [Nonempty D] (b : Bool) :
    ((stdBitQuery D).β b).val = if b then 1 else 0 := by cases b <;> rfl
/-- Exact compatibility between `bhmtQuery` at `m_star = 1` and `extendQuery (stdBitQuery D)`. -/
theorem bhmtQuery_eq_extendQuery_stdBitQuery (D : Type*) [Fintype D] [Nonempty D] (t : ℕ) :
    bhmtQuery (ι := D) 1 t (fun b : Bool ↦ if b then 1 else 0) =
      extendQuery (stdBitQuery D) (1 + t) := by rfl

private noncomputable def dummyUnitAlg {D R : Type*} (Q : QuantumQuery D R) (k : ℕ) :
    QuantumAlgorithm D R Unit :=
  { query := Q, numQueries := k, unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _,
    initState := 0, output := fun _ ↦ () }
private lemma dummyUnitAlg_query {D R : Type*} (Q : QuantumQuery D R) (k : ℕ) :
    (dummyUnitAlg Q k).query = Q := by rfl
private lemma dummyUnitAlg_numQueries {D R : Type*} (Q : QuantumQuery D R) (k : ℕ) :
    (dummyUnitAlg Q k).numQueries = k := by rfl
private lemma dummyUnitAlg_prob_singleton {D R : Type*} (Q : QuantumQuery D R) (k : ℕ)
    (f : D → R) : (dummyUnitAlg Q k).prob f {()} = 1 := by
  have huniv : ({()} : Set Unit) = Set.univ := by ext u; cases u; simp
  rw [huniv, QuantumAlgorithm.prob_univ]

/-- Pad `A` on `extendQuery (stdBitQuery D) d` with `k` dummy queries while preserving `prob`. -/
noncomputable def QuantumAlgorithm.padDummyQueries {D : Type*} [Fintype D] [Nonempty D]
    {G : Type*} {d : ℕ} (A : QuantumAlgorithm D Bool G)
    (hQ : A.query = extendQuery (stdBitQuery D) d) (k : ℕ) : QuantumAlgorithm D Bool G :=
  let Q₀ := extendQuery (stdBitQuery D) d
  let comp := composeAdaptive Q₀ (dummyUnitAlg Q₀ k) (dummyUnitAlg_query Q₀ k)
    (dummyUnitAlg_numQueries Q₀ k) (fun _ : Unit ↦ A.recastQuery hQ)
    (fun _ ↦ A.recastQuery_query hQ) (fun _ ↦ A.recastQuery_numQueries hQ)
  (comp.recastNumQueries ((composeAdaptive_numQueries _ _ _ _ _ _ _).trans
    (Nat.add_comm k A.numQueries))).recastQuery
    (by rw [recastNumQueries_query, composeAdaptive_query, extendQuery_extendQuery])

@[simp, grind =] theorem QuantumAlgorithm.padDummyQueries_query
    {D : Type*} [Fintype D] [Nonempty D] {G : Type*} {d : ℕ} (A : QuantumAlgorithm D Bool G)
    (hQ : A.query = extendQuery (stdBitQuery D) d) (k : ℕ) :
    (A.padDummyQueries hQ k).query =
      extendQuery (stdBitQuery D) (d + (extendQuery (stdBitQuery D) d).m) := by
  dsimp only [QuantumAlgorithm.padDummyQueries]; exact recastQuery_query _ _
@[simp, grind =] theorem QuantumAlgorithm.padDummyQueries_numQueries
    {D : Type*} [Fintype D] [Nonempty D] {G : Type*} {d : ℕ} (A : QuantumAlgorithm D Bool G)
    (hQ : A.query = extendQuery (stdBitQuery D) d) (k : ℕ) :
    (A.padDummyQueries hQ k).numQueries = A.numQueries + k := by
  dsimp only [QuantumAlgorithm.padDummyQueries]
  rw [recastQuery_numQueries, recastNumQueries_numQueries]
@[simp, grind =] theorem QuantumAlgorithm.padDummyQueries_prob
    {D : Type*} [Fintype D] [Nonempty D] {G : Type*} {d : ℕ} (A : QuantumAlgorithm D Bool G)
    (hQ : A.query = extendQuery (stdBitQuery D) d) (k : ℕ) (x : D → Bool) (C : Set G) :
    (A.padDummyQueries hQ k).prob x C = A.prob x C := by
  dsimp only [QuantumAlgorithm.padDummyQueries]
  rw [recastQuery_prob, recastNumQueries_prob, composeAdaptive_prob_fintype,
    Fintype.sum_unique, dummyUnitAlg_prob_singleton, one_mul, recastQuery_prob]

private lemma exists_composeStdBit {D Ω G : Type*} [Fintype D] [Nonempty D] [Fintype Ω]
    {d₁ n₁ n₂ : ℕ} (A₁ : QuantumAlgorithm D Bool Ω)
    (hQ₁ : A₁.query = extendQuery (stdBitQuery D) d₁) (hn₁ : A₁.numQueries = n₁)
    (d₂ : Ω → ℕ) (fam : Ω → QuantumAlgorithm D Bool G)
    (hQ₂ : ∀ ω, (fam ω).query = extendQuery (stdBitQuery D) (d₂ ω))
    (hn₂ : ∀ ω, (fam ω).numQueries ≤ n₂) :
    ∃ (d : ℕ) (B : QuantumAlgorithm D Bool G),
      B.query = extendQuery (stdBitQuery D) d ∧ B.numQueries = n₁ + n₂ ∧
      ∀ (x : D → Bool) (C : Set G), B.prob x C = ∑ ω : Ω, A₁.prob x {ω} * (fam ω).prob x C := by
  let Bpad : Ω → QuantumAlgorithm D Bool G := fun ω ↦
    ((fam ω).padDummyQueries (hQ₂ ω) (n₂ - (fam ω).numQueries)).recastNumQueries (n₂ := n₂)
      (((fam ω).padDummyQueries_numQueries (hQ₂ ω) _).trans (Nat.add_sub_of_le (hn₂ ω)))
  let dp : Ω → ℕ := fun ω ↦ d₂ ω + (extendQuery (stdBitQuery D) (d₂ ω)).m
  let dMax := max d₁ (Finset.univ.sup dp); let Qm := extendQuery (stdBitQuery D) dMax
  let A_lift := A₁.liftExtend (le_max_left d₁ (Finset.univ.sup dp)) hQ₁
  let B_lift : Ω → QuantumAlgorithm D Bool G := fun ω ↦
    (Bpad ω).liftExtend
      ((Finset.le_sup (f := dp) (Finset.mem_univ ω)).trans (le_max_right d₁ (Finset.univ.sup dp)))
      ((QuantumAlgorithm.recastNumQueries_query _ _).trans
        ((fam ω).padDummyQueries_query (hQ₂ ω) _))
  have hAq : A_lift.query = Qm := QuantumAlgorithm.liftExtend_query _ _ _
  have hAn : A_lift.numQueries = n₁ := (QuantumAlgorithm.liftExtend_numQueries _ _ _).trans hn₁
  have hBq : ∀ ω, (B_lift ω).query = Qm := fun _ ↦ QuantumAlgorithm.liftExtend_query _ _ _
  have hBn : ∀ ω, (B_lift ω).numQueries = n₂ := fun _ ↦
    (QuantumAlgorithm.liftExtend_numQueries _ _ _).trans
      (QuantumAlgorithm.recastNumQueries_numQueries _ _)
  let raw := composeAdaptive Qm A_lift hAq hAn B_lift hBq hBn
  let comp := raw.recastQuery ((composeAdaptive_query Qm A_lift hAq hAn B_lift hBq hBn).trans
    (extendQuery_extendQuery (stdBitQuery D) dMax Qm.m))
  refine ⟨dMax + Qm.m, comp, QuantumAlgorithm.recastQuery_query _ _, ?_, fun x C ↦ ?_⟩
  · dsimp only [comp, raw]; simp [composeAdaptive_numQueries]
  · dsimp only [comp, raw]; rw [QuantumAlgorithm.recastQuery_prob, composeAdaptive_prob_fintype]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [A_lift, B_lift, Bpad]

private def stdBitIdxEquiv (D : Type*) [Fintype D] :
    Fin (2 ^ Nat.clog 2 (Fintype.card D)) × Fin 2 ≃
      Fin (2 ^ (Nat.clog 2 (Fintype.card D) + 1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
private noncomputable def encodeDomain {D : Type*} [Fintype D] [Nonempty D] (a : D) :
    Fin (2 ^ (stdBitQuery D).m') :=
  stdBitIdxEquiv D (⟨(Fintype.equivFin D a).val,
    lt_of_lt_of_le (Fintype.equivFin D a).isLt (Nat.le_pow_clog (by norm_num) _)⟩, 0)
private lemma encodeDomain_mem_Z {D : Type*} [Fintype D] [Nonempty D] (a : D) :
    encodeDomain a ∈ (stdBitQuery D).Z := by
  change ((stdBitIdxEquiv D).symm (encodeDomain a)).2 = 0 ∧
    ((stdBitIdxEquiv D).symm (encodeDomain a)).1.val < Fintype.card D
  dsimp only [encodeDomain]; rw [Equiv.symm_apply_apply]; exact ⟨rfl, (Fintype.equivFin D a).isLt⟩
private lemma stdBitQuery_τ_encodeDomain {D : Type*} [Fintype D] [Nonempty D] (a : D) :
    (stdBitQuery D).τ ⟨encodeDomain a, encodeDomain_mem_Z a⟩ = a := by
  change (Fintype.equivFin D).symm ⟨((stdBitIdxEquiv D).symm (encodeDomain a)).1.val, _⟩ = a
  dsimp only [encodeDomain]; simp only [Equiv.symm_apply_apply, Fin.eta]
private def inactiveIdx (D : Type*) [Fintype D] [Nonempty D] : Fin (2 ^ (stdBitQuery D).m') :=
  stdBitIdxEquiv D (⟨0, Nat.pos_of_ne_zero (by positivity)⟩, 1)
private lemma inactiveIdx_notMem_Z (D : Type*) [Fintype D] [Nonempty D] :
    inactiveIdx D ∉ (stdBitQuery D).Z := by
  change ¬ (((stdBitIdxEquiv D).symm (inactiveIdx D)).2 = 0 ∧ _)
  dsimp only [inactiveIdx]; rw [Equiv.symm_apply_apply]
  rintro ⟨h, _⟩; exact absurd (congrArg Fin.val h) (by norm_num)

private noncomputable abbrev SimHilbert (D₁ D₂ : Type*) [Fintype D₁] [Nonempty D₁]
    [Fintype D₂] [Nonempty D₂] (d₁ : ℕ) :=
  QubitHilbert (extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m).m

section OracleSimulation
variable {D₁ D₂ : Type*} [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂]

private noncomputable def simEmbedEquiv (d₁ : ℕ) :
    (Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m) × Fin (2 ^ (stdBitQuery D₂).m)) ≃
      Fin (2 ^ (extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m).m) :=
  (Equiv.prodComm _ _).trans (extendStateEquiv (stdBitQuery D₂) _)
private noncomputable def simEmbedIso (d₁ : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m) ×
      Fin (2 ^ (stdBitQuery D₂).m)) ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (simEmbedEquiv d₁)

private noncomputable def simTargetIdx (w : D₁ → D₂) (d₁ : ℕ)
    (i₁ : Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m')) : Fin (2 ^ (stdBitQuery D₂).m') := by
  classical
  exact if hi₁ : i₁ ∈ (extendQuery (stdBitQuery D₁) d₁).Z then
    encodeDomain (w ((extendQuery (stdBitQuery D₁) d₁).τ ⟨i₁, hi₁⟩))
  else inactiveIdx D₂

private lemma simTargetIdx_of_mem (w : D₁ → D₂) (d₁ : ℕ)
    {i₁ : Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m')}
    (hi₁ : i₁ ∈ (extendQuery (stdBitQuery D₁) d₁).Z) :
    simTargetIdx w d₁ i₁ = encodeDomain (w ((extendQuery (stdBitQuery D₁) d₁).τ ⟨i₁, hi₁⟩)) := by
  dsimp only [simTargetIdx]; split_ifs; rfl
private lemma simTargetIdx_of_notMem (w : D₁ → D₂) (d₁ : ℕ)
    {i₁ : Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m')}
    (hi₁ : i₁ ∉ (extendQuery (stdBitQuery D₁) d₁).Z) :
    simTargetIdx w d₁ i₁ = inactiveIdx D₂ := by dsimp only [simTargetIdx]; split_ifs; rfl

private noncomputable def simPrepPerm (w : D₁ → D₂) (d₁ : ℕ) :
    Equiv.Perm (Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m) × Fin (2 ^ (stdBitQuery D₂).m)) :=
  let Q₁ := extendQuery (stdBitQuery D₁) d₁; let Q₂ := stdBitQuery D₂
  let r₁ := registerEquiv Q₁.hm; let r₂ := registerEquiv Q₂.hm
  let hm12 : 2 ^ Q₂.m'' = 2 ^ Q₁.m'' := by simp [Q₁, Q₂]
  { toFun := fun ⟨s₁, s₂⟩ ↦
      let p₁ := r₁ s₁; let p₂ := r₂ s₂
      (r₁.symm (p₁.1, Fin.cast hm12 p₂.2.1, p₁.2.2),
       r₂.symm (addMod p₂.1 (simTargetIdx w d₁ p₁.1), Fin.cast hm12.symm p₁.2.1, p₂.2.2))
    invFun := fun ⟨s₁, s₂⟩ ↦
      let p₁ := r₁ s₁; let p₂ := r₂ s₂
      (r₁.symm (p₁.1, Fin.cast hm12 p₂.2.1, p₁.2.2),
       r₂.symm (subMod p₂.1 (simTargetIdx w d₁ p₁.1), Fin.cast hm12.symm p₁.2.1, p₂.2.2))
    left_inv := fun ⟨s₁, s₂⟩ ↦ by
      dsimp only
      simp only [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq, subMod_addMod]
      exact Prod.ext (r₁.symm_apply_apply s₁) (r₂.symm_apply_apply s₂)
    right_inv := fun ⟨s₁, s₂⟩ ↦ by
      dsimp only
      simp only [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq, addMod_subMod]
      exact Prod.ext (r₁.symm_apply_apply s₁) (r₂.symm_apply_apply s₂) }

private lemma prodQuery_conj_eq (d₁ : ℕ) (x : D₂ → Bool) :
    ((simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁).trans
      ((extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m).unitary x)).trans
      (simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁).symm =
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (Equiv.refl _) ((stdBitQuery D₂).queryPerm x)) := by
  dsimp only [simEmbedIso]
  rw [(extendQuery (stdBitQuery D₂) _).unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    piLpCongrLeft_trans_eq, piLpCongrLeft_trans_eq]
  congr 1; apply Equiv.ext; rintro ⟨s₁, s₂⟩
  change (simEmbedEquiv d₁).symm ((extendQuery (stdBitQuery D₂) _).queryPerm x
    (simEmbedEquiv d₁ (s₁, s₂))) = (s₁, (stdBitQuery D₂).queryPerm x s₂)
  dsimp only [simEmbedEquiv, Equiv.trans_apply, Equiv.prodComm_apply]
  rw [extendQuery_queryPerm_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]; rfl

private lemma simStepPerm_apply_zero (w : D₁ → D₂) (d₁ : ℕ) (x : D₂ → Bool)
    (s₁ : Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m)) :
    let Q₁ := extendQuery (stdBitQuery D₁) d₁; let Q₂ := stdBitQuery D₂
    let b₀ : Fin (2 ^ Q₂.m) := (registerEquiv Q₂.hm).symm (0, 0, 0)
    (((simPrepPerm w d₁).trans
      (Equiv.prodCongr (Equiv.refl _) (Q₂.queryPerm x))).trans (simPrepPerm w d₁).symm)
      (s₁, b₀) = (Q₁.queryPerm (x ∘ w) s₁, b₀) := by
  intro Q₁ Q₂ b₀
  obtain ⟨⟨i₁, y₁, z₁⟩, rfl⟩ := (registerEquiv Q₁.hm).symm.surjective s₁
  let hm12 : 2 ^ Q₂.m'' = 2 ^ Q₁.m'' := by simp [Q₁, Q₂]
  have hcast0 : Fin.cast hm12 (0 : Fin (2 ^ Q₂.m'')) = 0 := Fin.ext rfl
  have hstep1 : simPrepPerm w d₁ ((registerEquiv Q₁.hm).symm (i₁, y₁, z₁), b₀) =
      ((registerEquiv Q₁.hm).symm (i₁, 0, z₁),
       (registerEquiv Q₂.hm).symm (simTargetIdx w d₁ i₁, Fin.cast hm12.symm y₁, 0)) := by
    dsimp only [simPrepPerm, b₀, Equiv.coe_fn_mk]
    simp only [Equiv.apply_symm_apply]; rw [hcast0, addMod_zero_fin]
  change (simPrepPerm w d₁).symm
    ((Equiv.prodCongr (Equiv.refl _) (Q₂.queryPerm x))
      (simPrepPerm w d₁ ((registerEquiv Q₁.hm).symm (i₁, y₁, z₁), b₀))) = _
  rw [hstep1]; simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  by_cases hi₁ : i₁ ∈ Q₁.Z
  · rw [simTargetIdx_of_mem w d₁ hi₁, Q₂.queryPerm_apply_register_mem x (encodeDomain_mem_Z _)]
    dsimp only [simPrepPerm, Equiv.coe_fn_symm_mk]; simp only [Equiv.apply_symm_apply]
    rw [simTargetIdx_of_mem w d₁ hi₁, subMod_self, stdBitQuery_τ_encodeDomain,
      Q₁.queryPerm_apply_register_mem (x ∘ w) hi₁]
    apply Prod.ext
    · apply congrArg (registerEquiv Q₁.hm).symm; refine Prod.ext rfl (Prod.ext ?_ rfl)
      apply Fin.ext
      dsimp only [Q₁, Q₂, Function.comp_apply]; rw [Fin.val_cast, val_addMod, val_addMod]
      simp only [Fin.val_cast, extendQuery_m'', extendQuery_β, stdBitQuery_m'', val_stdBitQuery_β]
    · apply congrArg (registerEquiv Q₂.hm).symm; exact Prod.ext rfl (Prod.ext (Fin.ext rfl) rfl)
  · rw [simTargetIdx_of_notMem w d₁ hi₁,
      Q₂.queryPerm_apply_register_notMem x (inactiveIdx_notMem_Z D₂)]
    dsimp only [simPrepPerm, Equiv.coe_fn_symm_mk]
    simp only [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    rw [simTargetIdx_of_notMem w d₁ hi₁, subMod_self,
      Q₁.queryPerm_apply_register_notMem (x ∘ w) hi₁]
    refine Prod.ext rfl (congrArg (registerEquiv Q₂.hm).symm ?_)
    exact Prod.ext rfl (Prod.ext (Fin.ext rfl) rfl)

private noncomputable def simSingleBlock (w : D₁ → D₂) (d₁ : ℕ) :
    Fin 2 → (SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁) :=
  let Φ := simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁
  let Pw := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (simPrepPerm w d₁)
  singleQueryUnitaries ((Φ.symm.trans Pw).trans Φ) ((Φ.symm.trans Pw.symm).trans Φ)

private lemma simSingleBlock_conj (w : D₁ → D₂) (d₁ : ℕ) (x : D₂ → Bool) :
    let Q₂ := extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m
    let Φ := simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁
    (Φ.trans (evalOpAux Q₂ x 1 (simSingleBlock w d₁))).trans Φ.symm =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (((simPrepPerm w d₁).trans
          (Equiv.prodCongr (Equiv.refl _) ((stdBitQuery D₂).queryPerm x))).trans
          (simPrepPerm w d₁).symm) := by
  intro Q₂ Φ
  let Pw := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (simPrepPerm w d₁)
  change (Φ.trans (evalOpAux Q₂ x 1
    (singleQueryUnitaries ((Φ.symm.trans Pw).trans Φ) ((Φ.symm.trans Pw.symm).trans Φ)))).trans
    Φ.symm = _
  rw [evalOpAux_singleQueryUnitaries]
  have hassoc : (Φ.trans ((((Φ.symm.trans Pw).trans Φ).trans (Q₂.unitary x)).trans
      ((Φ.symm.trans Pw.symm).trans Φ))).trans Φ.symm =
      (Pw.trans ((Φ.trans (Q₂.unitary x)).trans Φ.symm)).trans Pw.symm := by
    apply LinearIsometryEquiv.ext; intro z
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hassoc, prodQuery_conj_eq d₁ x]; dsimp only [Pw]
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, piLpCongrLeft_trans_eq, piLpCongrLeft_trans_eq]

private noncomputable def simBlockAlg {G : Type*} {d₁ nBlock : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (hQ : A.query = extendQuery (stdBitQuery D₁) d₁)
    (B : Fin (nBlock + 1) → (SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁)) :
    QuantumAlgorithm D₂ Bool G :=
  let Q₁ := extendQuery (stdBitQuery D₁) d₁; let Q₂ := extendQuery (stdBitQuery D₂) Q₁.m
  let hm := congrArg QuantumQuery.m hQ; let Φ := simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁
  let b₀ : Fin (2 ^ (stdBitQuery D₂).m) := (registerEquiv (stdBitQuery D₂).hm).symm (0, 0, 0)
  let V : Fin (A.numQueries + 1) → (SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁) := fun r ↦
    (Φ.symm.trans (tensorRight
      (((castQubitHilbert hm).symm.trans (A.unitaries r)).trans (castQubitHilbert hm)))).trans Φ
  { query := Q₂, numQueries := nBlock * A.numQueries,
    unitaries := repeatBlockUnitaries A.numQueries V B,
    initState := simEmbedEquiv d₁ (Fin.cast (by rw [hQ]) A.initState, b₀),
    output := fun idx ↦ A.output (Fin.cast (by rw [← hQ]) ((simEmbedEquiv d₁).symm idx).1) }
private lemma simBlockAlg_query {G : Type*} {d₁ nBlock : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (hQ : A.query = extendQuery (stdBitQuery D₁) d₁)
    (B : Fin (nBlock + 1) → (SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁)) :
    (simBlockAlg A hQ B).query =
      extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m := by rfl
private lemma simBlockAlg_numQueries {G : Type*} {d₁ nBlock : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (hQ : A.query = extendQuery (stdBitQuery D₁) d₁)
    (B : Fin (nBlock + 1) → (SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁)) :
    (simBlockAlg A hQ B).numQueries = nBlock * A.numQueries := by rfl

private lemma simBlockAlg_prob {G : Type*} {d₁ nBlock : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (hQ : A.query = extendQuery (stdBitQuery D₁) d₁)
    (B : Fin (nBlock + 1) → (SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁))
    (x : D₂ → Bool) (g : D₁ → Bool)
    (Bop : EuclideanSpace ℂ (Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m) ×
        Fin (2 ^ (stdBitQuery D₂).m)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ (extendQuery (stdBitQuery D₁) d₁).m) ×
        Fin (2 ^ (stdBitQuery D₂).m)))
    (hB : ((simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁).trans
        (evalOpAux (extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m) x nBlock
          B)).trans (simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁).symm = Bop)
    (hEmb : ∀ z, Bop (embedAncilla ((registerEquiv (stdBitQuery D₂).hm).symm (0, 0, 0)) z) =
      embedAncilla ((registerEquiv (stdBitQuery D₂).hm).symm (0, 0, 0))
        ((extendQuery (stdBitQuery D₁) d₁).unitary g z))
    (C : Set G) : (simBlockAlg A hQ B).prob x C = A.prob g C := by
  classical
  rcases A with ⟨QA, nA, UA, initA, outA⟩; dsimp only at hQ; subst hQ
  let Q₁ := extendQuery (stdBitQuery D₁) d₁; let Q₂ := extendQuery (stdBitQuery D₂) Q₁.m
  let Φ := simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁
  let b₀ : Fin (2 ^ (stdBitQuery D₂).m) := (registerEquiv (stdBitQuery D₂).hm).symm (0, 0, 0)
  let A_orig : QuantumAlgorithm D₁ Bool G := ⟨Q₁, nA, UA, initA, outA⟩
  have hV : (fun r : Fin (nA + 1) ↦
      ((Φ.symm.trans (tensorRight
        (((castQubitHilbert (rfl : Q₁.m = Q₁.m)).symm.trans (UA r)).trans
          (castQubitHilbert rfl)))).trans Φ : SimHilbert D₁ D₂ d₁ ≃ₗᵢ[ℂ] SimHilbert D₁ D₂ d₁)) =
      (fun r ↦ (Φ.symm.trans (tensorRight (UA r))).trans Φ) := by
    funext r
    have hX : ((castQubitHilbert (rfl : Q₁.m = Q₁.m)).symm.trans (UA r)).trans
        (castQubitHilbert rfl) = UA r := by
      rw [castQubitHilbert_refl]; apply LinearIsometryEquiv.ext; intro z; rfl
    rw [hX]
  have hfinal : (simBlockAlg A_orig rfl B).finalState x =
      Φ (embedAncilla b₀ (A_orig.finalState g)) := by
    rw [(simBlockAlg A_orig rfl B).finalState_def, (simBlockAlg A_orig rfl B).evalOp_def]
    change evalOpAux Q₂ x (nBlock * nA)
      (repeatBlockUnitaries nA
        (fun r ↦ (Φ.symm.trans (tensorRight
          (((castQubitHilbert rfl).symm.trans (UA r)).trans (castQubitHilbert rfl)))).trans Φ) B)
      (EuclideanSpace.single (simEmbedEquiv d₁ (initA, b₀)) 1) = _
    rw [hV, evalOpAux_repeatBlockUnitaries, evalBlockSeq_conj Φ Bop (evalOpAux Q₂ x nBlock B) hB]
    simp only [LinearIsometryEquiv.trans_apply]; congr 1
    have hinit : Φ.symm (EuclideanSpace.single (simEmbedEquiv d₁ (initA, b₀)) (1 : ℂ)) =
        embedAncilla b₀ (EuclideanSpace.single initA 1) := by
      rw [embedAncilla_single]; dsimp only [Φ, simEmbedIso]
      rw [LinearIsometryEquiv.piLpCongrLeft_symm, EuclideanSpace.piLpCongrLeft_single,
        Equiv.symm_apply_apply]
    rw [hinit, evalBlockSeq_embedAncilla b₀ hEmb, ← evalOpAux_eq_evalBlockSeq,
      ← A_orig.evalOp_def, ← A_orig.finalState_def]
  rw [(simBlockAlg A_orig rfl B).prob_def, hfinal, A_orig.prob_def]
  exact sum_norm_sq_embedAncilla_equiv (simEmbedEquiv d₁) b₀ (A_orig.finalState g) outA C

/-- Pull back a single-measurement quantum algorithm `A` along `u : D₁ → D₂` with factor-`1`
query count. -/
noncomputable def QuantumAlgorithm.simulateMap {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) : QuantumAlgorithm D₂ Bool G :=
  (simBlockAlg A hQ (simSingleBlock u d₁)).recastNumQueries
    ((simBlockAlg_numQueries A hQ (simSingleBlock u d₁)).trans (Nat.one_mul A.numQueries))

@[simp, grind =] theorem QuantumAlgorithm.simulateMap_query {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) :
    (A.simulateMap u hQ).query =
      extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m := by
  dsimp only [QuantumAlgorithm.simulateMap]
  exact (recastNumQueries_query _ _).trans (simBlockAlg_query A hQ _)
@[simp, grind =] theorem QuantumAlgorithm.simulateMap_numQueries {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) :
    (A.simulateMap u hQ).numQueries = A.numQueries := by
  dsimp only [QuantumAlgorithm.simulateMap]; exact recastNumQueries_numQueries _ _
@[simp, grind =] theorem QuantumAlgorithm.simulateMap_prob {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) (x : D₂ → Bool) (C : Set G) :
    (A.simulateMap u hQ).prob x C = A.prob (x ∘ u) C := by
  dsimp only [QuantumAlgorithm.simulateMap]; rw [recastNumQueries_prob]
  refine simBlockAlg_prob A hQ (simSingleBlock u d₁) x (x ∘ u) _
    (simSingleBlock_conj u d₁ x) (fun z ↦ ?_) C
  rw [(extendQuery (stdBitQuery D₁) d₁).unitary_def]
  exact piLpCongrLeft_embedAncilla _ _ _ (simStepPerm_apply_zero u d₁ x) z

private lemma queryPerm_trans_xor (d₁ : ℕ) (x₁ x₂ : D₁ → Bool) :
    let Q₁ := extendQuery (stdBitQuery D₁) d₁
    (Q₁.queryPerm x₁).trans (Q₁.queryPerm x₂) = Q₁.queryPerm (fun i ↦ xor (x₁ i) (x₂ i)) := by
  intro Q₁; apply Equiv.ext; intro s
  obtain ⟨⟨i, b, y⟩, rfl⟩ := (registerEquiv Q₁.hm).symm.surjective s
  by_cases hi : i ∈ Q₁.Z
  · rw [Equiv.trans_apply, Q₁.queryPerm_apply_register_mem x₁ hi,
      Q₁.queryPerm_apply_register_mem x₂ hi, Q₁.queryPerm_apply_register_mem _ hi]
    apply congrArg (registerEquiv Q₁.hm).symm; refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply Fin.ext
    have hb_lt : b.val < 2 := b.isLt
    have hβ : ∀ c : Bool, (Q₁.β c).val = if c then 1 else 0 := fun c ↦ by cases c <;> rfl
    have hm2 : Q₁.m'' = 1 := rfl
    simp only [val_addMod, hβ, hm2]
    cases x₁ (Q₁.τ ⟨i, hi⟩) <;> cases x₂ (Q₁.τ ⟨i, hi⟩) <;> dsimp <;> omega
  · rw [Equiv.trans_apply, Q₁.queryPerm_apply_register_notMem x₁ hi,
      Q₁.queryPerm_apply_register_notMem x₂ hi, Q₁.queryPerm_apply_register_notMem _ hi]

/-- Simulate any single-measurement quantum algorithm `A` against a pairwise XOR oracle
`fun i ↦ xor (x (u i)) (x (v i))` using `2 * A.numQueries` queries. -/
noncomputable def QuantumAlgorithm.simulateXor {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u v : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) : QuantumAlgorithm D₂ Bool G :=
  simBlockAlg A hQ (appendUnitaries (simSingleBlock u d₁) (simSingleBlock v d₁))

@[simp, grind =] theorem QuantumAlgorithm.simulateXor_query {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u v : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) :
    (A.simulateXor u v hQ).query =
      extendQuery (stdBitQuery D₂) (extendQuery (stdBitQuery D₁) d₁).m := by rfl
@[simp, grind =] theorem QuantumAlgorithm.simulateXor_numQueries {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u v : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) :
    (A.simulateXor u v hQ).numQueries = 2 * A.numQueries := by rfl
@[simp, grind =] theorem QuantumAlgorithm.simulateXor_prob {G : Type*} {d₁ : ℕ}
    (A : QuantumAlgorithm D₁ Bool G) (u v : D₁ → D₂)
    (hQ : A.query = extendQuery (stdBitQuery D₁) d₁) (x : D₂ → Bool) (C : Set G) :
    (A.simulateXor u v hQ).prob x C = A.prob (fun i ↦ xor (x (u i)) (x (v i))) C := by
  dsimp only [QuantumAlgorithm.simulateXor]
  let Q₁ := extendQuery (stdBitQuery D₁) d₁; let Q₂ := extendQuery (stdBitQuery D₂) Q₁.m
  let Φ := simEmbedIso (D₁ := D₁) (D₂ := D₂) d₁
  let πu := ((simPrepPerm u d₁).trans
    (Equiv.prodCongr (Equiv.refl _) ((stdBitQuery D₂).queryPerm x))).trans (simPrepPerm u d₁).symm
  let πv := ((simPrepPerm v d₁).trans
    (Equiv.prodCongr (Equiv.refl _) ((stdBitQuery D₂).queryPerm x))).trans (simPrepPerm v d₁).symm
  let Buv := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ πu).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ πv)
  have hB : (Φ.trans (evalOpAux Q₂ x (1 + 1)
      (appendUnitaries (simSingleBlock u d₁) (simSingleBlock v d₁)))).trans Φ.symm = Buv := by
    rw [evalOpAux_appendUnitaries]
    have hassoc : (Φ.trans ((evalOpAux Q₂ x 1 (simSingleBlock u d₁)).trans
        (evalOpAux Q₂ x 1 (simSingleBlock v d₁)))).trans Φ.symm =
        ((Φ.trans (evalOpAux Q₂ x 1 (simSingleBlock u d₁))).trans Φ.symm).trans
          ((Φ.trans (evalOpAux Q₂ x 1 (simSingleBlock v d₁))).trans Φ.symm) := by
      ext z; simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hassoc, simSingleBlock_conj u d₁ x, simSingleBlock_conj v d₁ x]
  refine simBlockAlg_prob A hQ _ x (fun i ↦ xor (x (u i)) (x (v i))) Buv hB (fun z ↦ ?_) C
  dsimp only [Buv]; rw [LinearIsometryEquiv.trans_apply,
    piLpCongrLeft_embedAncilla πu _ _ (simStepPerm_apply_zero u d₁ x),
    piLpCongrLeft_embedAncilla πv _ _ (simStepPerm_apply_zero v d₁ x),
    ← LinearIsometryEquiv.trans_apply, piLpCongrLeft_trans_eq, queryPerm_trans_xor,
    Q₁.unitary_def]; rfl

end OracleSimulation

/-! ### Classical and Randomized Decision-Tree Compilation -/

private noncomputable def constStdBitAlg (D : Type*) [Fintype D] [Nonempty D]
    {G : Type*} (g : G) : QuantumAlgorithm D Bool G :=
  { query := extendQuery (stdBitQuery D) 0, numQueries := 0,
    unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _, initState := 0, output := fun _ ↦ g }

private lemma constStdBitAlg_prob {D : Type*} [Fintype D] [Nonempty D]
    {G : Type*} (g : G) (x : D → Bool) (C : Set G) [Decidable (g ∈ C)] :
    (constStdBitAlg D g).prob x C = if g ∈ C then 1 else 0 := by
  classical
  rw [(constStdBitAlg D g).prob_def]
  by_cases hg : g ∈ C
  · have huniv : Finset.univ.filter (fun i ↦ (constStdBitAlg D g).output i ∈ C) =
        Finset.univ := by ext i; simp [constStdBitAlg, hg]
    simp only [huniv, hg, ↓reduceIte]; exact (constStdBitAlg D g).sum_norm_sq_finalState x
  · have hemp : Finset.univ.filter (fun i ↦ (constStdBitAlg D g).output i ∈ C) = ∅ := by
      ext i; simp [constStdBitAlg, hg]; rfl
    simp [hemp, hg]

private noncomputable def readBitAlg (D : Type*) [Fintype D] [Nonempty D] (a : D) :
    QuantumAlgorithm D Bool Bool :=
  { query := stdBitQuery D, numQueries := 1, unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _,
    initState := (registerEquiv (stdBitQuery D).hm).symm (encodeDomain a, 0, 0),
    output := fun idx ↦ decide ((registerEquiv (stdBitQuery D).hm idx).2.1.val = 1) }

private lemma readBitAlg_query (D : Type*) [Fintype D] [Nonempty D] (a : D) :
    (readBitAlg D a).query = extendQuery (stdBitQuery D) 0 := by rfl
private lemma readBitAlg_numQueries (D : Type*) [Fintype D] [Nonempty D] (a : D) :
    (readBitAlg D a).numQueries = 1 := by rfl

private lemma readBitAlg_prob_self {D : Type*} [Fintype D] [Nonempty D]
    (a : D) (x : D → Bool) : (readBitAlg D a).prob x {x a} = 1 := by
  classical
  let Q := stdBitQuery D
  let k₀ : Fin (2 ^ (readBitAlg D a).query.m) :=
    (registerEquiv Q.hm).symm (encodeDomain a, Q.β (x a), 0)
  have hfinal : (readBitAlg D a).finalState x = EuclideanSpace.single k₀ 1 := by
    rw [(readBitAlg D a).finalState_def, (readBitAlg D a).evalOp_def]
    change Q.unitary x
      (EuclideanSpace.single ((registerEquiv Q.hm).symm (encodeDomain a, 0, 0)) 1) =
      EuclideanSpace.single k₀ 1
    rw [Q.unitary_single, Q.queryPerm_apply_register_mem x (encodeDomain_mem_Z a),
      stdBitQuery_τ_encodeDomain, addMod_zero_fin]; rfl
  have hout : (readBitAlg D a).output k₀ ∈ ({x a} : Set Bool) := by
    rw [Set.mem_singleton_iff]; dsimp only [readBitAlg, k₀]
    rw [registerEquiv_symm_apply, val_stdBitQuery_β]; cases x a <;> simp
  have hle1 := (readBitAlg D a).prob_le_one x {x a}
  rw [(readBitAlg D a).prob_def, hfinal] at hle1 ⊢
  refine le_antisymm hle1 ?_
  have h1 : (1 : ℝ) = ‖(EuclideanSpace.single k₀ (1 : ℂ)).ofLp k₀‖ ^ 2 := by
    simp [EuclideanSpace.single]
  rw [h1]
  refine Finset.single_le_sum (f := fun i ↦ ‖(EuclideanSpace.single k₀ (1 : ℂ)).ofLp i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) ?_
  rw [Finset.mem_filter]; exact ⟨Finset.mem_univ k₀, hout⟩

private lemma sum_prob_singleton {D R Ω : Type*} [Fintype Ω]
    (A : QuantumAlgorithm D R Ω) (f : D → R) : ∑ ω : Ω, A.prob f {ω} = 1 := by
  have h := composeAdaptive_prob_fintype A.query A rfl rfl (fun _ ↦ dummyUnitAlg A.query 0)
    (fun _ ↦ dummyUnitAlg_query _ _) (fun _ ↦ dummyUnitAlg_numQueries _ _) f Set.univ
  simp only [QuantumAlgorithm.prob_univ, mul_one] at h; exact h.symm

private lemma prob_singleton_eq_zero_of_prob_singleton_eq_one {D R Ω : Type*}
    {A : QuantumAlgorithm D R Ω} {f : D → R} {ω₀ ω : Ω}
    (h1 : A.prob f {ω₀} = 1) (hne : ω ≠ ω₀) : A.prob f {ω} = 0 := by
  have hdisj : Disjoint ({ω₀} : Set Ω) {ω} := Set.disjoint_singleton.mpr (Ne.symm hne)
  linarith [A.prob_disjoint_add f hdisj, A.prob_le_one f ({ω₀} ∪ {ω}), A.prob_nonneg f {ω}]

/-- Compile any deterministic decision tree `T : QueryComplexity.DTree D Bool G` into a
single-measurement quantum algorithm with query count `≤ T.depth` and zero error. -/
theorem QuantumAlgorithm.ofDTree {D : Type*} [Fintype D] [Nonempty D] {G : Type*}
    (T : QueryComplexity.DTree D Bool G) :
    ∃ (d : ℕ) (A : QuantumAlgorithm D Bool G),
      A.query = extendQuery (stdBitQuery D) d ∧ A.numQueries ≤ T.depth ∧
      ∀ x : D → Bool, A.prob x {T.eval x} = 1 := by
  induction T with
  | leaf g =>
    refine ⟨0, constStdBitAlg D g, rfl, le_rfl, fun x ↦ ?_⟩
    classical rw [QueryComplexity.DTree.eval_leaf, constStdBitAlg_prob]; simp
  | node a k ih =>
    rcases ih false with ⟨d₀, A₀, hQ₀, hn₀, hp₀⟩; rcases ih true with ⟨d₁, A₁, hQ₁, hn₁, hp₁⟩
    let n₂ := max A₀.numQueries A₁.numQueries
    obtain ⟨d, B, hQB, hnB, hpB⟩ := exists_composeStdBit (n₂ := n₂)
      (readBitAlg D a) (readBitAlg_query D a) (readBitAlg_numQueries D a)
      (fun b ↦ if b then d₁ else d₀) (fun b ↦ if b then A₁ else A₀)
      (fun | false => hQ₀ | true => hQ₁)
      (fun | false => le_max_left _ _ | true => le_max_right _ _)
    refine ⟨d, B, hQB, ?_, fun x ↦ ?_⟩
    · rw [hnB, QueryComplexity.DTree.depth_node]
      have hsup : n₂ ≤ Finset.univ.sup (fun b : Bool ↦ (k b).depth) := max_le
        (hn₀.trans (Finset.le_sup (f := fun b : Bool ↦ (k b).depth) (Finset.mem_univ false)))
        (hn₁.trans (Finset.le_sup (f := fun b : Bool ↦ (k b).depth) (Finset.mem_univ true)))
      omega
    · rw [hpB, QueryComplexity.DTree.eval_node]; have hR1 := readBitAlg_prob_self a x
      cases hxa : x a
      · rw [hxa] at hR1
        have hRt : (readBitAlg D a).prob x {true} = 0 :=
          prob_singleton_eq_zero_of_prob_singleton_eq_one hR1 (by decide)
        rw [Fintype.sum_bool, hRt, zero_mul, zero_add, hR1, one_mul]; exact hp₀ x
      · rw [hxa] at hR1
        have hRf : (readBitAlg D a).prob x {false} = 0 :=
          prob_singleton_eq_zero_of_prob_singleton_eq_one hR1 (by decide)
        rw [Fintype.sum_bool, hR1, one_mul, hRf, zero_mul, add_zero]; exact hp₁ x

private noncomputable def sampleDistVec {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) :
    EuclideanSpace ℂ (Fin (2 ^ Nat.clog 2 (Fintype.card Ω))) :=
  let M := Fintype.card Ω; let eΩ : Fin M ≃ Ω := (Fintype.equivFin Ω).symm
  WithLp.toLp 2 fun j : Fin (2 ^ Nat.clog 2 M) ↦
    if hj : j.val < M then ((Real.sqrt (w (eΩ ⟨j.val, hj⟩)) : ℝ) : ℂ) else 0

private lemma sampleDistVec_norm {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1) : ‖sampleDistVec w‖ = 1 := by
  let M := Fintype.card Ω; let eΩ : Fin M ≃ Ω := (Fintype.equivFin Ω).symm; let r := Nat.clog 2 M
  have hsq : ‖sampleDistVec w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let emb : Fin M → Fin (2 ^ r) :=
      fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_pow_clog (by norm_num) M)⟩
    have hinj : Function.Injective emb := fun j₁ j₂ h ↦
      Fin.ext (congrArg (fun z : Fin (2 ^ r) ↦ z.val) h)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun j _ hj ↦ by
      have hge : ¬ j.val < M := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [sampleDistVec, M, hge]), Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    calc ∑ j : Fin M, ‖(sampleDistVec w).ofLp (emb j)‖ ^ 2
        = ∑ j : Fin M, w (eΩ j) := Finset.sum_congr rfl fun j _ ↦ by
            simp [sampleDistVec, M, eΩ, emb, j.isLt, Real.sq_sqrt (hw0 (eΩ j))]
      _ = ∑ ω : Ω, w ω := Equiv.sum_comp eΩ w
      _ = 1 := hw1
  nlinarith [norm_nonneg (sampleDistVec w)]

private lemma sampleDistVec_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ (sampleDistVec w).ofLp ⟨0, by positivity⟩ = (c : ℂ) := by
  refine ⟨Real.sqrt (w ((Fintype.equivFin Ω).symm ⟨0, Fintype.card_pos⟩)),
    Real.sqrt_nonneg _, ?_⟩
  dsimp only [sampleDistVec, WithLp.ofLp_toLp]; split_ifs with hj
  · rfl
  · exact absurd Fintype.card_pos hj

private noncomputable def sampleDistAlg (D : Type*) [Fintype D] [Nonempty D]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1) : QuantumAlgorithm D Bool Ω :=
  let M := Fintype.card Ω; let eΩ : Fin M ≃ Ω := (Fintype.equivFin Ω).symm; let r := Nat.clog 2 M
  let Uprep := unitaryFromZeroReal (by positivity : 0 < 2 ^ r) (sampleDistVec w)
    (sampleDistVec_norm hw0 hw1) (sampleDistVec_zero w)
  let e := (Equiv.prodComm (Fin (2 ^ r)) (Fin (2 ^ (stdBitQuery D).m))).trans
    (extendStateEquiv (stdBitQuery D) r)
  let Φ : EuclideanSpace ℂ (Fin (2 ^ r) × Fin (2 ^ (stdBitQuery D).m)) ≃ₗᵢ[ℂ]
      QubitHilbert (extendQuery (stdBitQuery D) r).m := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  { query := extendQuery (stdBitQuery D) r, numQueries := 0, initState := e (0, 0),
    unitaries := fun _ ↦ (Φ.symm.trans (tensorRight Uprep)).trans Φ,
    output := fun idx ↦
      let j := (e.symm idx).1
      if hj : j.val < M then eΩ ⟨j.val, hj⟩ else eΩ ⟨0, Fintype.card_pos⟩ }

private lemma sampleDistAlg_query (D : Type*) [Fintype D] [Nonempty D]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    (sampleDistAlg D w hw0 hw1).query =
      extendQuery (stdBitQuery D) (Nat.clog 2 (Fintype.card Ω)) := by rfl
private lemma sampleDistAlg_numQueries (D : Type*) [Fintype D] [Nonempty D]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    (sampleDistAlg D w hw0 hw1).numQueries = 0 := by rfl

private lemma sampleDistAlg_prob_singleton (D : Type*) [Fintype D] [Nonempty D]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1) (x : D → Bool) (ω : Ω) :
    (sampleDistAlg D w hw0 hw1).prob x {ω} = w ω := by
  classical
  let A := sampleDistAlg D w hw0 hw1
  let M := Fintype.card Ω; let eΩ : Fin M ≃ Ω := (Fintype.equivFin Ω).symm; let r := Nat.clog 2 M
  let e : (Fin (2 ^ r) × Fin (2 ^ (stdBitQuery D).m)) ≃ Fin (2 ^ A.query.m) :=
    (Equiv.prodComm (Fin (2 ^ r)) (Fin (2 ^ (stdBitQuery D).m))).trans
      (extendStateEquiv (stdBitQuery D) r)
  let Φ : EuclideanSpace ℂ (Fin (2 ^ r) × Fin (2 ^ (stdBitQuery D).m)) ≃ₗᵢ[ℂ]
      QubitHilbert A.query.m := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hfinal : A.finalState x = Φ (embedAncilla 0 (sampleDistVec w)) := by
    rw [A.finalState_def, A.evalOp_def]
    let Uprep := unitaryFromZeroReal (by positivity : 0 < 2 ^ r) (sampleDistVec w)
      (sampleDistVec_norm hw0 hw1) (sampleDistVec_zero w)
    change ((Φ.symm.trans (tensorRight Uprep)).trans Φ) (EuclideanSpace.single (e (0, 0)) 1) = _
    simp only [LinearIsometryEquiv.trans_apply]; congr 1
    have hinit : Φ.symm (EuclideanSpace.single (e (0, 0)) (1 : ℂ)) =
        embedAncilla 0 (EuclideanSpace.single 0 1) := by
      rw [embedAncilla_single]; dsimp only [Φ]
      rw [LinearIsometryEquiv.piLpCongrLeft_symm, EuclideanSpace.piLpCongrLeft_single,
        Equiv.symm_apply_apply]
    have h0 : (0 : Fin (2 ^ r)) = ⟨0, by positivity⟩ := rfl
    rw [hinit, tensorRight_embedAncilla, h0]; dsimp only [Uprep]; rw [unitaryFromZeroReal_zero]
  let outJ : Fin (2 ^ r) → Ω := fun j ↦
    if hj : j.val < M then eΩ ⟨j.val, hj⟩ else eΩ ⟨0, Fintype.card_pos⟩
  rw [A.prob_def, hfinal]
  have hsum := sum_norm_sq_embedAncilla_equiv e 0 (sampleDistVec w) outJ {ω}
  change ∑ idx ∈ Finset.univ.filter (fun idx ↦ outJ (e.symm idx).1 ∈ ({ω} : Set Ω)),
      ‖(Φ (embedAncilla 0 (sampleDistVec w))).ofLp idx‖ ^ 2 = w ω
  rw [hsum]
  let j₀ : Fin (2 ^ r) :=
    ⟨(eΩ.symm ω).val, lt_of_lt_of_le (eΩ.symm ω).isLt (Nat.le_pow_clog (by norm_num) M)⟩
  rw [Finset.sum_filter, Finset.sum_eq_single j₀]
  · have hj₀ : j₀.val < M := (eΩ.symm ω).isLt
    have hout : outJ j₀ = ω := by simp [outJ, j₀, hj₀]
    simp only [Set.mem_singleton_iff, hout, ↓reduceIte]
    simp [sampleDistVec, M, eΩ, j₀, Real.sq_sqrt (hw0 ω)]
  · intro j _ hj_ne
    by_cases hj : j.val < M
    · have hout_ne : outJ j ≠ ω := by
        dsimp only [outJ]; split_ifs; intro heq; apply hj_ne; ext
        simpa [j₀] using congrArg Fin.val (congrArg eΩ.symm heq)
      simp [hout_ne]
    · simp [sampleDistVec, M, hj]
  · intro habs; exact absurd (Finset.mem_univ j₀) habs

/-- Compile any total relational problem `R : (D → Bool) → G → Prop` on finite nonempty `D, G`
into a single-measurement quantum algorithm making at most
`QueryComplexity.RandDTree.relQueryComplexity ε R` queries with success probability `≥ 1 - ε`. -/
theorem QuantumAlgorithm.ofRandDTree {D G : Type*} [Fintype D] [Nonempty D]
    [Finite G] [Nonempty G] {ε : ℝ} (hε : 0 ≤ ε)
    (R : (D → Bool) → G → Prop) (hR : ∀ x, ∃ g, R x g) :
    ∃ (d : ℕ) (A : QuantumAlgorithm D Bool G),
      A.query = extendQuery (stdBitQuery D) d ∧
      A.numQueries ≤ QueryComplexity.RandDTree.relQueryComplexity ε R ∧
      ∀ x : D → Bool, 1 - ε ≤ A.prob x {g | R x g} := by
  cases nonempty_fintype G; classical
  let k := QueryComplexity.RandDTree.relQueryComplexity ε R
  have hex_set : ({d : ℕ | ∃ A_tree : QueryComplexity.RandDTree D Bool G,
      A_tree.ComputesRelWithError ε R ∧ A_tree.maxDepth ≤ d}).Nonempty := by
    obtain ⟨T₀, hT₀, _⟩ := QueryComplexity.DTree.exists_computesRel_of_total hR
    exact ⟨T₀.depth, QueryComplexity.RandDTree.ofDTree T₀,
      QueryComplexity.RandDTree.computesRelWithError_ofDTree hε hT₀,
      (QueryComplexity.RandDTree.maxDepth_ofDTree T₀).le⟩
  obtain ⟨A_tree, hA_err, hA_depth⟩ := Nat.sInf_mem hex_set
  rw [← QueryComplexity.RandDTree.relQueryComplexity_def ε R] at hA_depth
  let τ_fin := QueryComplexity.BoundedDTree D Bool G k
  let t₀ : τ_fin := Classical.arbitrary τ_fin
  let toBdd : QueryComplexity.DTree D Bool G → τ_fin :=
    fun T ↦ if h : T.depth ≤ k then T.toBoundedDTree k h else t₀
  let μ : PMF τ_fin := A_tree.dist.map toBdd; let w : τ_fin → ℝ := fun t ↦ (μ t).toReal
  have hw0 : ∀ t, 0 ≤ w t := fun _ ↦ ENNReal.toReal_nonneg
  have hw1 : ∑ t : τ_fin, w t = 1 := by
    have htsum := μ.tsum_coe; rw [tsum_fintype] at htsum
    have h := congrArg ENNReal.toReal htsum
    rwa [ENNReal.toReal_sum (fun t _ ↦ μ.apply_ne_top t), ENNReal.toReal_one] at h
  choose dt₀ Bt₀ hQt₀ hnt₀ hpt₀ using fun t : τ_fin ↦ QuantumAlgorithm.ofDTree t.toDTree
  obtain ⟨d, comp, hQc, hnc, hpc⟩ := exists_composeStdBit (n₂ := k)
    (sampleDistAlg D w hw0 hw1) (sampleDistAlg_query D w hw0 hw1)
    (sampleDistAlg_numQueries D w hw0 hw1) dt₀ Bt₀ hQt₀
    (fun t ↦ (hnt₀ t).trans t.depth_toDTree_le)
  refine ⟨d, comp, hQc, by omega, fun x ↦ ?_⟩; rw [hpc]
  have herr_eq : ∑ t ∈ Finset.univ.filter (fun t : τ_fin ↦ ¬ R x (t.toDTree.eval x)), w t =
      A_tree.errorProb R x := by
    let badB : Set τ_fin := {t | ¬ R x (t.toDTree.eval x)}
    let badT : Set (QueryComplexity.DTree D Bool G) := {T | ¬ R x (T.eval x)}
    have hout : μ.toOuterMeasure badB = A_tree.dist.toOuterMeasure badT := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      congr 1; ext T
      by_cases hT : T ∈ A_tree.dist.support
      · have hd : T.depth ≤ k :=
          (QueryComplexity.RandDTree.maxDepth_le_iff A_tree).mp hA_depth T hT
        have htb : (toBdd T).toDTree = T := by
          dsimp only [toBdd]; split_ifs; exact T.toDTree_toBoundedDTree k hd
        by_cases hRx : R x (T.eval x) <;> simp [badB, badT, htb, hRx]
      · have hzero : A_tree.dist T = 0 := by rwa [PMF.mem_support_iff, not_not] at hT
        simp [Set.indicator_apply, hzero]
    have hfin : ∀ t : τ_fin, badB.indicator μ t ≠ ⊤ := fun t ↦
      ne_top_of_le_ne_top (μ.apply_ne_top t) (Set.indicator_le_self _ _ _)
    rw [QueryComplexity.RandDTree.errorProb_def, ← hout, PMF.toOuterMeasure_apply,
      tsum_fintype, ENNReal.toReal_sum fun t _ ↦ hfin t, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : R x (t.toDTree.eval x) <;> simp [badB, w, h]
  have hgood_sum :
      1 - ε ≤ ∑ t ∈ Finset.univ.filter (fun t : τ_fin ↦ R x (t.toDTree.eval x)), w t := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : τ_fin ↦ R x (t.toDTree.eval x)) w
    linarith [(QueryComplexity.RandDTree.computesRelWithError_iff A_tree ε R).mp hA_err x]
  refine hgood_sum.trans ?_
  calc ∑ t ∈ Finset.univ.filter (fun t : τ_fin ↦ R x (t.toDTree.eval x)), w t
      = ∑ t ∈ Finset.univ.filter (fun t : τ_fin ↦ R x (t.toDTree.eval x)),
          (sampleDistAlg D w hw0 hw1).prob x {t} * (Bt₀ t).prob x {g | R x g} := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hRt : R x (t.toDTree.eval x) := (Finset.mem_filter.mp ht).2
        have hpB : (Bt₀ t).prob x {g | R x g} = 1 :=
          le_antisymm ((Bt₀ t).prob_le_one x _)
            ((hpt₀ t x).symm.trans_le ((Bt₀ t).prob_mono x (Set.singleton_subset_iff.mpr hRt)))
        rw [sampleDistAlg_prob_singleton, hpB, mul_one]
    _ ≤ ∑ t : τ_fin, (sampleDistAlg D w hw0 hw1).prob x {t} * (Bt₀ t).prob x {g | R x g} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦
          mul_nonneg ((sampleDistAlg D w hw0 hw1).prob_nonneg x _) ((Bt₀ t).prob_nonneg x _)

end StdBitQuery

/-! ### Adaptive Expected-Cost Quantum Query Algorithms -/

/-- Finite-branching adaptive expected-time quantum query algorithm on `D → Bool`: either returns
`g : G` with `0` queries (`ret g`), or runs a single-measurement quantum algorithm `A` on
`extendQuery (stdBitQuery D) d` producing an outcome in `Fin N` and continues (`step`). -/
inductive AdaptiveQuantumAlg (D : Type u) [Fintype D] [Nonempty D] (G : Type v) :
    Type (max u v) where
  | ret (g : G) : AdaptiveQuantumAlg D G
  | step {N : ℕ} (d : ℕ) (A : QuantumAlgorithm D Bool (Fin N))
      (hQ : A.query = extendQuery (stdBitQuery D) d)
      (next : Fin N → AdaptiveQuantumAlg D G) : AdaptiveQuantumAlg D G

namespace AdaptiveQuantumAlg

section CoreAPI
variable {D : Type u} [Fintype D] [Nonempty D] {G : Type v} {G' : Type w}

private lemma mapOutput_query_eq {D' R' Ω Ω' : Type*}
    (A : QuantumAlgorithm D' R' Ω) (ψ : Ω → Ω') : (A.mapOutput ψ).query = A.query := by rfl

/-- Smart constructor branching on any `Fintype` measurement outcome type `Ω`. -/
noncomputable def stepFintype {Ω : Type*} [Fintype Ω] (d : ℕ)
    (A : QuantumAlgorithm D Bool Ω) (hQ : A.query = extendQuery (stdBitQuery D) d)
    (next : Ω → AdaptiveQuantumAlg D G) : AdaptiveQuantumAlg D G :=
  let e := Fintype.equivFin Ω
  step d (A.mapOutput e) ((mapOutput_query_eq A e).trans hQ) (fun i ↦ next (e.symm i))

/-- Output probability that adaptive execution of `M` on `x : D → Bool` lands in `C : Set G`. -/
noncomputable def prob : AdaptiveQuantumAlg D G → (D → Bool) → Set G → ℝ
  | ret g, _, C => by classical exact if g ∈ C then 1 else 0
  | step _ A _ next, x, C => ∑ i, A.prob x {i} * (next i).prob x C

theorem prob_def (M : AdaptiveQuantumAlg D G) (x : D → Bool) (C : Set G) :
    M.prob x C = match M with
      | ret g => by classical exact if g ∈ C then 1 else 0
      | step _ A _ next => ∑ i, A.prob x {i} * (next i).prob x C := by cases M <;> rfl

theorem prob_ret (g : G) (x : D → Bool) (C : Set G) [Decidable (g ∈ C)] :
    (ret g : AdaptiveQuantumAlg D G).prob x C = if g ∈ C then 1 else 0 := by
  dsimp only [prob]; split_ifs <;> rfl

@[simp, grind =] theorem prob_ret_of_mem {g : G} (x : D → Bool) {C : Set G} (hg : g ∈ C) :
    (ret g : AdaptiveQuantumAlg D G).prob x C = 1 := by classical rw [prob_ret]; simp [hg]
@[simp, grind =] theorem prob_ret_of_notMem {g : G} (x : D → Bool) {C : Set G} (hg : g ∉ C) :
    (ret g : AdaptiveQuantumAlg D G).prob x C = 0 := by classical rw [prob_ret]; simp [hg]
@[simp, grind =] theorem prob_step {N : ℕ} (d : ℕ) (A : QuantumAlgorithm D Bool (Fin N))
    (hQ : A.query = extendQuery (stdBitQuery D) d) (next : Fin N → AdaptiveQuantumAlg D G)
    (x : D → Bool) (C : Set G) :
    (step d A hQ next).prob x C = ∑ i : Fin N, A.prob x {i} * (next i).prob x C := by rfl
@[simp, grind =] theorem prob_stepFintype {Ω : Type*} [Fintype Ω] (d : ℕ)
    (A : QuantumAlgorithm D Bool Ω) (hQ : A.query = extendQuery (stdBitQuery D) d)
    (next : Ω → AdaptiveQuantumAlg D G) (x : D → Bool) (C : Set G) :
    (stepFintype d A hQ next).prob x C = ∑ ω : Ω, A.prob x {ω} * (next ω).prob x C := by
  let e := Fintype.equivFin Ω; dsimp only [stepFintype]; rw [prob_step, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : e ⁻¹' ({i} : Set (Fin (Fintype.card Ω))) = {e.symm i} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [A.prob_postcomp, hpre]

theorem prob_nonneg (M : AdaptiveQuantumAlg D G) (x : D → Bool) (C : Set G) : 0 ≤ M.prob x C := by
  induction M with
  | ret g => classical rw [prob_ret]; split_ifs <;> norm_num
  | step _ A _ _ ih => exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (A.prob_nonneg x _) (ih i)

@[simp, grind =] theorem prob_univ (M : AdaptiveQuantumAlg D G) (x : D → Bool) :
    M.prob x Set.univ = 1 := by
  induction M with
  | ret _ => simp
  | step _ A _ _ ih => simp only [prob_step, ih, mul_one]; exact sum_prob_singleton A x
@[simp, grind =] theorem prob_empty (M : AdaptiveQuantumAlg D G) (x : D → Bool) :
    M.prob x ∅ = 0 := by
  induction M with | ret _ => simp | step _ _ _ _ ih => simp [ih]

theorem prob_mono (M : AdaptiveQuantumAlg D G) (x : D → Bool) {C₁ C₂ : Set G}
    (h : C₁ ⊆ C₂) : M.prob x C₁ ≤ M.prob x C₂ := by
  induction M with
  | ret g =>
    classical rw [prob_ret, prob_ret]
    by_cases hg : g ∈ C₁
    · simp [hg, h hg]
    · split_ifs <;> norm_num
  | step _ A _ _ ih =>
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (A.prob_nonneg x _)

theorem prob_le_one (M : AdaptiveQuantumAlg D G) (x : D → Bool) (C : Set G) :
    M.prob x C ≤ 1 := (M.prob_mono x (Set.subset_univ C)).trans (M.prob_univ x).le

theorem prob_disjoint_add (M : AdaptiveQuantumAlg D G) (x : D → Bool) {C₁ C₂ : Set G}
    (h : Disjoint C₁ C₂) : M.prob x (C₁ ∪ C₂) = M.prob x C₁ + M.prob x C₂ := by
  induction M with
  | ret g =>
    classical
    by_cases hg₁ : g ∈ C₁
    · simp [hg₁, Set.disjoint_left.mp h hg₁]
    · by_cases hg₂ : g ∈ C₂ <;> simp [hg₁, hg₂]
  | step _ _ _ _ ih => simp only [prob_step, ih, mul_add, Finset.sum_add_distrib]

theorem prob_compl (M : AdaptiveQuantumAlg D G) (x : D → Bool) (C : Set G) :
    M.prob x Cᶜ = 1 - M.prob x C := by
  have h := M.prob_disjoint_add x (disjoint_compl_right : Disjoint C Cᶜ)
  rw [Set.union_compl_self, M.prob_univ x] at h; linarith

theorem prob_eq_one_iff (M : AdaptiveQuantumAlg D G) (x : D → Bool) (C : Set G) :
    M.prob x C = 1 ↔ M.prob x Cᶜ = 0 := by
  rw [M.prob_compl x C]; constructor <;> intro h <;> linarith

/-- Expected number of oracle queries made by `M` on `x : D → Bool`. -/
noncomputable def expectedQueries : AdaptiveQuantumAlg D G → (D → Bool) → ℝ
  | ret _, _ => 0
  | step _ A _ next, x => (A.numQueries : ℝ) + ∑ i, A.prob x {i} * (next i).expectedQueries x

theorem expectedQueries_def (M : AdaptiveQuantumAlg D G) (x : D → Bool) :
    M.expectedQueries x = match M with
      | ret _ => 0
      | step _ A _ next =>
          (A.numQueries : ℝ) + ∑ i, A.prob x {i} * (next i).expectedQueries x := by
  cases M <;> rfl

@[simp, grind =] theorem expectedQueries_ret (g : G) (x : D → Bool) :
    (ret g : AdaptiveQuantumAlg D G).expectedQueries x = 0 := by rfl
@[simp, grind =] theorem expectedQueries_step {N : ℕ} (d : ℕ)
    (A : QuantumAlgorithm D Bool (Fin N)) (hQ : A.query = extendQuery (stdBitQuery D) d)
    (next : Fin N → AdaptiveQuantumAlg D G) (x : D → Bool) :
    (step d A hQ next).expectedQueries x =
      (A.numQueries : ℝ) + ∑ i : Fin N, A.prob x {i} * (next i).expectedQueries x := by rfl
@[simp, grind =] theorem expectedQueries_stepFintype {Ω : Type*} [Fintype Ω] (d : ℕ)
    (A : QuantumAlgorithm D Bool Ω) (hQ : A.query = extendQuery (stdBitQuery D) d)
    (next : Ω → AdaptiveQuantumAlg D G) (x : D → Bool) :
    (stepFintype d A hQ next).expectedQueries x =
      (A.numQueries : ℝ) + ∑ ω : Ω, A.prob x {ω} * (next ω).expectedQueries x := by
  let e := Fintype.equivFin Ω; dsimp only [stepFintype]
  rw [expectedQueries_step, A.mapOutput_numQueries, ← Equiv.sum_comp e.symm]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : e ⁻¹' ({i} : Set (Fin (Fintype.card Ω))) = {e.symm i} := by
    ext ω; simp [Equiv.eq_symm_apply]
  rw [A.prob_postcomp, hpre]

theorem expectedQueries_nonneg (M : AdaptiveQuantumAlg D G) (x : D → Bool) :
    0 ≤ M.expectedQueries x := by
  induction M with
  | ret _ => exact le_rfl
  | step _ A _ _ ih =>
    exact add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (A.prob_nonneg x _) (ih i))

/-! ### Functorial, Monadic, Sampling, Query, and Simulation Combinators -/

/-- Postprocess the return value of an adaptive quantum algorithm by `f : G → G'`. -/
def map (f : G → G') : AdaptiveQuantumAlg D G → AdaptiveQuantumAlg D G'
  | ret g => ret (f g)
  | step d A hQ next => step d A hQ (fun i ↦ map f (next i))

@[simp, grind =] theorem map_ret (f : G → G') (g : G) :
    (ret g : AdaptiveQuantumAlg D G).map f = ret (f g) := by rfl
@[simp, grind =] theorem map_step (f : G → G') {N : ℕ} (d : ℕ)
    (A : QuantumAlgorithm D Bool (Fin N)) (hQ : A.query = extendQuery (stdBitQuery D) d)
    (next : Fin N → AdaptiveQuantumAlg D G) :
    (step d A hQ next).map f = step d A hQ (fun i ↦ (next i).map f) := by rfl
@[simp, grind =] theorem prob_map (f : G → G') (M : AdaptiveQuantumAlg D G)
    (x : D → Bool) (C : Set G') : (M.map f).prob x C = M.prob x (f ⁻¹' C) := by
  induction M with
  | ret g => classical rw [map_ret, prob_ret, prob_ret]; rfl
  | step _ _ _ _ ih => simp [ih]
@[simp, grind =] theorem expectedQueries_map (f : G → G') (M : AdaptiveQuantumAlg D G)
    (x : D → Bool) : (M.map f).expectedQueries x = M.expectedQueries x := by
  induction M with | ret _ => simp | step _ _ _ _ ih => simp [ih]

/-- Monadic sequential composition of adaptive quantum query algorithms. -/
def bind : AdaptiveQuantumAlg D G → (G → AdaptiveQuantumAlg D G') → AdaptiveQuantumAlg D G'
  | ret g, K => K g
  | step d A hQ next, K => step d A hQ (fun i ↦ bind (next i) K)

@[simp, grind =] theorem bind_ret (g : G) (K : G → AdaptiveQuantumAlg D G') :
    (ret g : AdaptiveQuantumAlg D G).bind K = K g := by rfl
@[simp, grind =] theorem bind_step {N : ℕ} (d : ℕ) (A : QuantumAlgorithm D Bool (Fin N))
    (hQ : A.query = extendQuery (stdBitQuery D) d) (next : Fin N → AdaptiveQuantumAlg D G)
    (K : G → AdaptiveQuantumAlg D G') :
    (step d A hQ next).bind K = step d A hQ (fun i ↦ (next i).bind K) := by rfl

theorem prob_bind [Fintype G] (M : AdaptiveQuantumAlg D G)
    (K : G → AdaptiveQuantumAlg D G') (x : D → Bool) (C : Set G') :
    (M.bind K).prob x C = ∑ g : G, M.prob x {g} * (K g).prob x C := by
  induction M with
  | ret g₀ =>
    rw [bind_ret, Finset.sum_eq_single g₀]
    · simp
    · intro g _ hne; rw [prob_ret_of_notMem x (Set.mem_singleton_iff.not.mpr hne.symm), zero_mul]
    · intro habs; exact absurd (Finset.mem_univ g₀) habs
  | step _ _ _ _ ih =>
    simp only [bind_step, prob_step, ih, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_; simp only [Finset.sum_mul, mul_assoc]

theorem expectedQueries_bind [Fintype G] (M : AdaptiveQuantumAlg D G)
    (K : G → AdaptiveQuantumAlg D G') (x : D → Bool) :
    (M.bind K).expectedQueries x =
      M.expectedQueries x + ∑ g : G, M.prob x {g} * (K g).expectedQueries x := by
  induction M with
  | ret g₀ =>
    rw [bind_ret, expectedQueries_ret, zero_add, Finset.sum_eq_single g₀]
    · simp
    · intro g _ hne; rw [prob_ret_of_notMem x (Set.mem_singleton_iff.not.mpr hne.symm), zero_mul]
    · intro habs; exact absurd (Finset.mem_univ g₀) habs
  | step _ _ _ _ ih =>
    simp only [bind_step, expectedQueries_step, prob_step, ih, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_assoc]; congr 1; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_; simp only [Finset.sum_mul, mul_assoc]

private lemma step_det_branch {N : ℕ} {d : ℕ} {A : QuantumAlgorithm D Bool (Fin N)}
    {hQ : A.query = extendQuery (stdBitQuery D) d} {next : Fin N → AdaptiveQuantumAlg D G}
    {x : D → Bool} {g₀ : G} (hdet : (step d A hQ next).prob x {g₀} = 1) (i : Fin N)
    (hi : A.prob x {i} ≠ 0) : (next i).prob x {g₀} = 1 := by
  rw [prob_step] at hdet
  have hdiff : ∑ j : Fin N, A.prob x {j} * (1 - (next j).prob x {g₀}) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_prob_singleton A x, hdet, sub_self]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (A.prob_nonneg x _) (sub_nonneg.mpr ((next j).prob_le_one x {g₀}))).mp hdiff
    i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm0 with hA0 | hsub0
  · exact absurd hA0 hi
  · linarith

theorem prob_bind_of_det (M : AdaptiveQuantumAlg D G)
    (K : G → AdaptiveQuantumAlg D G') {x : D → Bool} {g₀ : G}
    (hdet : M.prob x {g₀} = 1) (C : Set G') : (M.bind K).prob x C = (K g₀).prob x C := by
  induction M with
  | ret g =>
    by_cases hgg : g = g₀
    · subst hgg; simp
    · rw [prob_ret_of_notMem x (Set.mem_singleton_iff.not.mpr hgg)] at hdet; norm_num at hdet
  | step _ A _ next ih =>
    rw [bind_step, prob_step]
    calc ∑ i, A.prob x {i} * ((next i).bind K).prob x C
        = ∑ i, A.prob x {i} * (K g₀).prob x C := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : A.prob x {i} = 0
            · simp [hi]
            · rw [ih i (step_det_branch hdet i hi)]
      _ = (∑ i, A.prob x {i}) * (K g₀).prob x C := (Finset.sum_mul _ _ _).symm
      _ = (K g₀).prob x C := by rw [sum_prob_singleton A x, one_mul]

theorem expectedQueries_bind_of_det (M : AdaptiveQuantumAlg D G)
    (K : G → AdaptiveQuantumAlg D G') {x : D → Bool} {g₀ : G}
    (hdet : M.prob x {g₀} = 1) :
    (M.bind K).expectedQueries x = M.expectedQueries x + (K g₀).expectedQueries x := by
  induction M with
  | ret g =>
    by_cases hgg : g = g₀
    · subst hgg; simp
    · rw [prob_ret_of_notMem x (Set.mem_singleton_iff.not.mpr hgg)] at hdet; norm_num at hdet
  | step _ A _ next ih =>
    rw [bind_step, expectedQueries_step, expectedQueries_step]
    have hcongr : ∑ i, A.prob x {i} * ((next i).bind K).expectedQueries x =
        ∑ i, A.prob x {i} * ((next i).expectedQueries x + (K g₀).expectedQueries x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : A.prob x {i} = 0
        · simp [hi]
        · rw [ih i (step_det_branch hdet i hi)]
    rw [hcongr]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob_singleton A x,
      one_mul, add_assoc]

/-- Uniform zero-query quantum coin flip over `Fin m` (`1 ≤ m`). -/
noncomputable def coinFlip (m : ℕ) (hm : 1 ≤ m) : AdaptiveQuantumAlg D (Fin m) :=
  have hw0 : ∀ _ : Fin m, 0 ≤ (m : ℝ)⁻¹ := fun _ ↦ by positivity
  have hw1 : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); simp [hm0]
  step (Nat.clog 2 (Fintype.card (Fin m)))
    (@sampleDistAlg D _ _ (Fin m) _ ⟨⟨0, hm⟩⟩ (fun _ ↦ (m : ℝ)⁻¹) hw0 hw1)
    (@sampleDistAlg_query D _ _ (Fin m) _ ⟨⟨0, hm⟩⟩ (fun _ ↦ (m : ℝ)⁻¹) hw0 hw1) ret
@[simp, grind =] theorem expectedQueries_coinFlip (m : ℕ) (hm : 1 ≤ m) (x : D → Bool) :
    (coinFlip (D := D) m hm).expectedQueries x = 0 := by
  dsimp only [coinFlip]
  rw [expectedQueries_step, @sampleDistAlg_numQueries D _ _ (Fin m) _ ⟨⟨0, hm⟩⟩]; simp
@[simp, grind =] theorem prob_coinFlip_singleton (m : ℕ) (hm : 1 ≤ m)
    (x : D → Bool) (i : Fin m) : (coinFlip (D := D) m hm).prob x {i} = (m : ℝ)⁻¹ := by
  dsimp only [coinFlip]; rw [prob_step, Finset.sum_eq_single i]
  · rw [prob_ret_of_mem x (Set.mem_singleton i), mul_one]
    exact @sampleDistAlg_prob_singleton D _ _ (Fin m) _ ⟨⟨0, hm⟩⟩ _ _ _ x i
  · intro j _ hne; rw [prob_ret_of_notMem x (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  · intro habs; exact absurd (Finset.mem_univ i) habs

/-- Single-query adaptive read of coordinate `a : D`. -/
noncomputable def queryBit (a : D) : AdaptiveQuantumAlg D Bool :=
  stepFintype 0 (readBitAlg D a) (readBitAlg_query D a) ret
@[simp, grind =] theorem expectedQueries_queryBit (a : D) (x : D → Bool) :
    (queryBit a).expectedQueries x = 1 := by
  dsimp only [queryBit]; rw [expectedQueries_stepFintype, readBitAlg_numQueries]; simp
@[simp, grind =] theorem prob_queryBit_self (a : D) (x : D → Bool) :
    (queryBit a).prob x {x a} = 1 := by
  dsimp only [queryBit]; rw [prob_stepFintype, Finset.sum_eq_single (x a)]
  · rw [prob_ret_of_mem x (Set.mem_singleton (x a)), mul_one]; exact readBitAlg_prob_self a x
  · intro b _ hne; rw [prob_ret_of_notMem x (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  · intro habs; exact absurd (Finset.mem_univ (x a)) habs

/-- Sequential adaptive read of `m` coordinates `u : Fin m → D` using `m` queries. -/
noncomputable def queryVec : {m : ℕ} → (Fin m → D) → AdaptiveQuantumAlg D (Fin m → Bool)
  | 0, _ => ret Fin.elim0
  | _ + 1, u =>
      (queryBit (u 0)).bind fun b₀ ↦
        (queryVec (fun j ↦ u j.succ)).map (Fin.cons (α := fun _ ↦ Bool) b₀)
@[simp, grind =] theorem expectedQueries_queryVec {m : ℕ} (u : Fin m → D) (x : D → Bool) :
    (queryVec u).expectedQueries x = m := by
  induction m with
  | zero => dsimp only [queryVec]; simp
  | succ k ih =>
    dsimp only [queryVec]
    rw [expectedQueries_bind_of_det _ _ (prob_queryBit_self (u 0) x),
      expectedQueries_queryBit, expectedQueries_map, ih]; push_cast; ring
@[simp, grind =] theorem prob_queryVec {m : ℕ} (u : Fin m → D) (x : D → Bool) :
    (queryVec u).prob x {fun j ↦ x (u j)} = 1 := by
  induction m with
  | zero =>
    dsimp only [queryVec]
    have heq : (Fin.elim0 : Fin 0 → Bool) = fun j ↦ x (u j) := funext fun j ↦ j.elim0
    rw [heq, prob_ret_of_mem x (Set.mem_singleton _)]
  | succ k ih =>
    dsimp only [queryVec]; rw [prob_bind_of_det _ _ (prob_queryBit_self (u 0) x), prob_map]
    apply le_antisymm (prob_le_one _ x _)
    have hsub : ({fun j : Fin k ↦ x (u j.succ)} : Set (Fin k → Bool)) ⊆
        (Fin.cons (α := fun _ ↦ Bool) (x (u 0))) ⁻¹' {fun j : Fin (k + 1) ↦ x (u j)} := by
      rw [Set.singleton_subset_iff, Set.mem_preimage, Set.mem_singleton_iff]
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    exact (ih (fun j ↦ u j.succ)).symm.trans_le (prob_mono _ x hsub)

end CoreAPI

section SimulationOps
variable {D₁ D₂ : Type*} [Fintype D₁] [Nonempty D₁] [Fintype D₂] [Nonempty D₂] {G : Type*}

/-- Pull back an adaptive quantum algorithm along `u : D₁ → D₂` with factor-`1` query overhead. -/
noncomputable def comap (u : D₁ → D₂) : AdaptiveQuantumAlg D₁ G → AdaptiveQuantumAlg D₂ G
  | ret g => ret g
  | step _ A hQ next =>
      step _ (A.simulateMap u hQ) (A.simulateMap_query u hQ) (fun i ↦ comap u (next i))
@[simp, grind =] theorem prob_comap (u : D₁ → D₂) (M : AdaptiveQuantumAlg D₁ G)
    (x : D₂ → Bool) (C : Set G) : (M.comap u).prob x C = M.prob (x ∘ u) C := by
  induction M with
  | ret g => classical dsimp only [comap]; rw [prob_ret, prob_ret]
  | step _ _ _ _ ih => dsimp only [comap]; simp [ih]
@[simp, grind =] theorem expectedQueries_comap (u : D₁ → D₂) (M : AdaptiveQuantumAlg D₁ G)
    (x : D₂ → Bool) : (M.comap u).expectedQueries x = M.expectedQueries (x ∘ u) := by
  induction M with
  | ret _ => dsimp only [comap]; simp
  | step _ _ _ _ ih => dsimp only [comap]; simp [ih]

/-- Simulate an adaptive quantum algorithm against a pairwise XOR oracle
`fun i ↦ xor (x (u i)) (x (v i))` with exact factor-`2` expected query cost. -/
noncomputable def simulateXor (u v : D₁ → D₂) :
    AdaptiveQuantumAlg D₁ G → AdaptiveQuantumAlg D₂ G
  | ret g => ret g
  | step _ A hQ next => step _ (A.simulateXor u v hQ) (A.simulateXor_query u v hQ)
      (fun i ↦ simulateXor u v (next i))
@[simp, grind =] theorem prob_simulateXor (u v : D₁ → D₂) (M : AdaptiveQuantumAlg D₁ G)
    (x : D₂ → Bool) (C : Set G) :
    (M.simulateXor u v).prob x C = M.prob (fun i ↦ xor (x (u i)) (x (v i))) C := by
  induction M with
  | ret g => classical dsimp only [simulateXor]; rw [prob_ret, prob_ret]
  | step _ _ _ _ ih => dsimp only [simulateXor]; simp [ih]
@[simp, grind =] theorem expectedQueries_simulateXor (u v : D₁ → D₂)
    (M : AdaptiveQuantumAlg D₁ G) (x : D₂ → Bool) :
    (M.simulateXor u v).expectedQueries x =
      2 * M.expectedQueries (fun i ↦ xor (x (u i)) (x (v i))) := by
  induction M with
  | ret _ => dsimp only [simulateXor]; simp
  | step _ A hQ next ih =>
    dsimp only [simulateXor]
    rw [expectedQueries_step, expectedQueries_step, A.simulateXor_numQueries u v hQ]
    push_cast; rw [mul_add, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [A.simulateXor_prob u v hQ, ih i]; ring

end SimulationOps

section Truncation
variable {D : Type u} [Fintype D] [Nonempty D] {G : Type v}

/-- Worst-case total query depth across all branches of an adaptive quantum query algorithm. -/
def worstCaseQueries : AdaptiveQuantumAlg D G → ℕ
  | ret _ => 0
  | step _ A _ next => A.numQueries + Finset.univ.sup fun i ↦ worstCaseQueries (next i)

theorem worstCaseQueries_def (M : AdaptiveQuantumAlg D G) :
    M.worstCaseQueries = match M with
      | ret _ => 0
      | step _ A _ next => A.numQueries + Finset.univ.sup fun i ↦ (next i).worstCaseQueries := by
  cases M <;> rfl
@[simp, grind =] theorem worstCaseQueries_ret (g : G) :
    (ret g : AdaptiveQuantumAlg D G).worstCaseQueries = 0 := by rfl
@[simp, grind =] theorem worstCaseQueries_step {N : ℕ} (d : ℕ)
    (A : QuantumAlgorithm D Bool (Fin N)) (hQ : A.query = extendQuery (stdBitQuery D) d)
    (next : Fin N → AdaptiveQuantumAlg D G) :
    (step d A hQ next).worstCaseQueries =
      A.numQueries + Finset.univ.sup fun i ↦ (next i).worstCaseQueries := by rfl

/-- Compile any `AdaptiveQuantumAlg D G` into a single-measurement `QuantumAlgorithm D Bool G`
on `extendQuery (stdBitQuery D) d` with `numQueries = M.worstCaseQueries` and identical `prob`. -/
theorem toSingleAlg (M : AdaptiveQuantumAlg D G) :
    ∃ (d : ℕ) (A : QuantumAlgorithm D Bool G),
      A.query = extendQuery (stdBitQuery D) d ∧ A.numQueries = M.worstCaseQueries ∧
      ∀ (x : D → Bool) (C : Set G), A.prob x C = M.prob x C := by
  induction M with
  | ret g =>
    refine ⟨0, constStdBitAlg D g, rfl, by simp [constStdBitAlg], fun x C ↦ ?_⟩
    classical rw [constStdBitAlg_prob, prob_ret]
  | @step N d₀ A₀ hQ₀ next ih =>
    choose di Bi hQi hni hpi using ih
    let n₂ := Finset.univ.sup fun i : Fin N ↦ (next i).worstCaseQueries
    have hle_n₂ : ∀ i : Fin N, (Bi i).numQueries ≤ n₂ := fun i ↦ by
      rw [hni i]
      exact Finset.le_sup (f := fun j : Fin N ↦ (next j).worstCaseQueries) (Finset.mem_univ i)
    obtain ⟨d, comp, hQc, hnc, hpc⟩ := exists_composeStdBit (n₂ := n₂) A₀ hQ₀ rfl di Bi hQi hle_n₂
    refine ⟨d, comp, hQc, hnc, fun x C ↦ ?_⟩
    rw [hpc, prob_step]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpi i x C]

private noncomputable def truncateOpt (B : ℕ) :
    AdaptiveQuantumAlg D G → AdaptiveQuantumAlg D (Option G)
  | ret g => ret (some g)
  | step d A hQ next =>
      if A.numQueries ≤ B then step d A hQ (fun i ↦ truncateOpt (B - A.numQueries) (next i))
      else ret none

private lemma truncateOpt_worstCaseQueries_le (M : AdaptiveQuantumAlg D G) :
    ∀ B : ℕ, (truncateOpt B M).worstCaseQueries ≤ B := by
  induction M with
  | ret _ => intro B; simp [truncateOpt]
  | step d A hQ next ih =>
    intro B; dsimp only [truncateOpt]; split_ifs with h
    · rw [worstCaseQueries_step]
      have hsup : (Finset.univ.sup fun i ↦
            (truncateOpt (B - A.numQueries) (next i)).worstCaseQueries) ≤ B - A.numQueries :=
        Finset.sup_le fun i _ ↦ ih i (B - A.numQueries)
      omega
    · simp

private lemma truncateOpt_prob_none_mul_le (M : AdaptiveQuantumAlg D G) (x : D → Bool) :
    ∀ B : ℕ, ((B + 1 : ℕ) : ℝ) * (truncateOpt B M).prob x {none} ≤ M.expectedQueries x := by
  induction M with
  | ret g =>
    intro B; dsimp only [truncateOpt]
    rw [prob_ret_of_notMem x (by simp), mul_zero, expectedQueries_ret]
  | step d A hQ next ih =>
    intro B; dsimp only [truncateOpt]; split_ifs with h
    · rw [prob_step, expectedQueries_step]
      have hsplit : ((B + 1 : ℕ) : ℝ) =
          (A.numQueries : ℝ) + (((B - A.numQueries) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : B + 1 = A.numQueries + ((B - A.numQueries) + 1))
      rw [hsplit, add_mul]
      have hsum_le : ∑ i, A.prob x {i} *
          (truncateOpt (B - A.numQueries) (next i)).prob x {none} ≤ 1 := by
        calc ∑ i, A.prob x {i} * (truncateOpt (B - A.numQueries) (next i)).prob x {none}
            ≤ ∑ i, A.prob x {i} * 1 := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (prob_le_one _ x _) (A.prob_nonneg x _)
          _ = 1 := by simp [sum_prob_singleton A x]
      have h1 : (A.numQueries : ℝ) *
          ∑ i, A.prob x {i} * (truncateOpt (B - A.numQueries) (next i)).prob x {none} ≤
          (A.numQueries : ℝ) :=
        (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)).trans (mul_one _).le
      have h2 : (((B - A.numQueries) + 1 : ℕ) : ℝ) *
          ∑ i, A.prob x {i} * (truncateOpt (B - A.numQueries) (next i)).prob x {none} ≤
          ∑ i, A.prob x {i} * (next i).expectedQueries x := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        calc (((B - A.numQueries) + 1 : ℕ) : ℝ) *
              (A.prob x {i} * (truncateOpt (B - A.numQueries) (next i)).prob x {none})
            = A.prob x {i} * ((((B - A.numQueries) + 1 : ℕ) : ℝ) *
                (truncateOpt (B - A.numQueries) (next i)).prob x {none}) := by ring
          _ ≤ A.prob x {i} * (next i).expectedQueries x :=
              mul_le_mul_of_nonneg_left (ih i (B - A.numQueries)) (A.prob_nonneg x _)
      linarith
    · rw [prob_ret_of_mem x (Set.mem_singleton none), mul_one, expectedQueries_step]
      have hcast : ((B + 1 : ℕ) : ℝ) ≤ (A.numQueries : ℝ) := by
        exact_mod_cast (by omega : B + 1 ≤ A.numQueries)
      have hnonneg : 0 ≤ ∑ i, A.prob x {i} * (next i).expectedQueries x :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (A.prob_nonneg x _) (expectedQueries_nonneg _ x)
      linarith

private lemma truncateOpt_prob_none_union_some (M : AdaptiveQuantumAlg D G) (x : D → Bool)
    (C : Set G) : ∀ B : ℕ, M.prob x C ≤ (truncateOpt B M).prob x ({none} ∪ (some '' C)) := by
  induction M with
  | ret g =>
    intro B; dsimp only [truncateOpt]
    by_cases hg : g ∈ C
    · rw [prob_ret_of_mem x hg,
          prob_ret_of_mem x (Set.mem_union_right _ (Set.mem_image_of_mem some hg))]
    · rw [prob_ret_of_notMem x hg]; exact prob_nonneg _ x _
  | step d A hQ next ih =>
    intro B; dsimp only [truncateOpt]; split_ifs with h
    · rw [prob_step, prob_step]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (ih i (B - A.numQueries)) (A.prob_nonneg x _)
    · rw [prob_ret_of_mem x (Set.mem_union_left _ (Set.mem_singleton none))]
      exact prob_le_one _ x C

/-- **Relational Markov Truncation and Single-Measurement Compilation**: any zero-error adaptive
quantum query algorithm `M` solving `R` on `S ⊆ (D → Bool)` with expected query bound `E` compiles
into a single-measurement quantum algorithm on `extendQuery (stdBitQuery D) d` with at most
`⌊E / ε⌋₊` queries and success probability at least `1 - ε`. -/
theorem toBoundedSingleAlgRel (g₀ : G) (M : AdaptiveQuantumAlg D G) (S : Set (D → Bool))
    (R : (D → Bool) → G → Prop) {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 < ε)
    (hprob : ∀ x ∈ S, M.prob x {g | R x g} = 1) (hexp : ∀ x ∈ S, M.expectedQueries x ≤ E) :
    ∃ (d : ℕ) (A : QuantumAlgorithm D Bool G),
      A.query = extendQuery (stdBitQuery D) d ∧ A.numQueries ≤ ⌊E / ε⌋₊ ∧
      ∀ x ∈ S, 1 - ε ≤ A.prob x {g | R x g} := by
  let B : ℕ := ⌊E / ε⌋₊
  let M_trunc : AdaptiveQuantumAlg D G := (truncateOpt B M).map (fun o ↦ o.getD g₀)
  obtain ⟨d, A, hQ, hn, hp⟩ := toSingleAlg M_trunc
  refine ⟨d, A, hQ, ?_, fun x hx ↦ ?_⟩
  · rw [hn]
    have hmap_wc : M_trunc.worstCaseQueries = (truncateOpt B M).worstCaseQueries := by
      dsimp only [M_trunc]; generalize truncateOpt B M = T
      induction T with | ret _ => simp | step _ _ _ _ ih => simp [ih]
    rw [hmap_wc]; exact truncateOpt_worstCaseQueries_le M B
  · rw [hp x {g | R x g}]; dsimp only [M_trunc]; rw [prob_map]
    let C := {g : G | R x g}
    have hsub : some '' C ⊆ (fun o : Option G ↦ o.getD g₀) ⁻¹' C := by
      rintro _ ⟨g, hg, rfl⟩; exact hg
    have hmono := prob_mono (truncateOpt B M) x hsub
    have hunion1 : (truncateOpt B M).prob x ({none} ∪ (some '' C)) = 1 :=
      le_antisymm (prob_le_one _ x _)
        ((hprob x hx).symm.trans_le (truncateOpt_prob_none_union_some M x C B))
    have hdisj : Disjoint ({none} : Set (Option G)) (some '' C) := by
      rw [Set.disjoint_singleton_left]; rintro ⟨g, _, h⟩; cases h
    have hadd := prob_disjoint_add (truncateOpt B M) x hdisj; rw [hunion1] at hadd
    have hp_none : (truncateOpt B M).prob x {none} ≤ ε := by
      have hBpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
      have hmarkov := (truncateOpt_prob_none_mul_le M x B).trans (hexp x hx)
      have hlt_floor : E / ε < ((B + 1 : ℕ) : ℝ) := by
        push_cast; exact ((Nat.floor_eq_iff (div_nonneg hE hε.le)).mp rfl).2
      have hE_lt : E < ((B + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hlt_floor
      nlinarith
    linarith

/-- **Markov Truncation and Single-Measurement Compilation**: given `g₀ : G` and a zero-error
adaptive quantum algorithm `M` computing `f : S → G` with expected queries at most `E`, there is a
single-measurement `QuantumAlgorithm D Bool G` on `extendQuery (stdBitQuery D) d` making at most
`⌊E / ε⌋₊` queries with success probability at least `1 - ε` on every `x : S`. -/
theorem toBoundedSingleAlg (g₀ : G) (M : AdaptiveQuantumAlg D G) (S : Set (D → Bool))
    (f : S → G) {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 < ε)
    (hprob : ∀ x : S, M.prob x.val {f x} = 1) (hexp : ∀ x : S, M.expectedQueries x.val ≤ E) :
    ∃ (d : ℕ) (A : QuantumAlgorithm D Bool G),
      A.query = extendQuery (stdBitQuery D) d ∧ A.numQueries ≤ ⌊E / ε⌋₊ ∧
      ∀ x : S, 1 - ε ≤ A.prob x.val {f x} := by
  let R : (D → Bool) → G → Prop := fun x g ↦ ∃ hx : x ∈ S, g = f ⟨x, hx⟩
  have hset : ∀ x : S, {g : G | R x.val g} = {f x} := fun ⟨x, hx⟩ ↦ by ext g; simp [R, hx]
  obtain ⟨d, A, hQ, hn, hp⟩ := toBoundedSingleAlgRel g₀ M S R hE hε
    (fun x hx ↦ by simpa [hset ⟨x, hx⟩] using hprob ⟨x, hx⟩)
    (fun x hx ↦ hexp ⟨x, hx⟩)
  exact ⟨d, A, hQ, hn, fun x ↦ by simpa [hset x] using hp x.val x.property⟩

end Truncation
end AdaptiveQuantumAlg
end QuantumQuery
end
