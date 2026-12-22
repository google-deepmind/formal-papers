module

public import PaperLib.Computability.QuantumQuery.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Function Bit-Query Quantum Complexity and Oracle Simulations

This module develops standard $1$-bit Boolean XOR quantum queries (`IsBitQuery`), domain pullbacks
(`comapDomain`), discrete partial-function quantum query complexity (`partialQueryComplexity`) and
bit-query complexity (`bitQueryComplexity`), bijective domain/output invariance, subset
monotonicity, and coordinate-or-constant simulation reductions (`coordOrConstEmbed`,
`le_bitQueryComplexity_of_simulation`) under standard Lean axioms.

## Main declarations

- `QuantumQuery.boolBit`, `QuantumQuery.IsBitQuery`: standard $1$-bit Boolean encoding and bit-query
  predicate.
- `QuantumQuery.comapDomain`, `QuantumQuery.QuantumAlgorithm.comapDomain`,
  `QuantumQuery.constBitQuantumAlgorithm`: domain pullback and $0$-query constant bit-query
  algorithms.
- `QuantumQuery.partialQueryComplexity`, `QuantumQuery.bitQueryComplexity`: bounded-error quantum
  query complexities of partial functions $f : S \to O$.
- `QuantumQuery.exists_bitQuery_alg_of_fintype`, `QuantumQuery.exists_alg_of_finite_set`,
  `QuantumQuery.partialQueryComplexity_le_bitQueryComplexity`: full-oracle algorithms and comparison
  between general and bit-query complexity.
- `QuantumQuery.partialQueryComplexity_congr`, `QuantumQuery.bitQueryComplexity_congr`,
  `QuantumQuery.partialQueryComplexity_mono_subset`, `QuantumQuery.bitQueryComplexity_mono_subset`:
  invariance under equivalences and monotonicity under promise-set inclusion.
- `QuantumQuery.coordOrConstEmbed`, `QuantumQuery.le_bitQueryComplexity_of_simulation`: simulation
  under coordinate-or-constant oracle embeddings.
- `QuantumQuery.partialQueryComplexity_const`, `QuantumQuery.bitQueryComplexity_const`: $0$-query
  sharpness witnesses for constant partial functions.

## References

* Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev, *Complexity of learning matchings and half
  graphs via edge queries*, arXiv:2507.03151 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumQuery

/-! ### Bit-flip queries, discrete query complexity, and domain pullbacks -/

/-- Standard $1$-qubit encoding of a Boolean value (`false ↦ 0`, `true ↦ 1`). -/
def boolBit (b : Bool) : Fin (2 ^ 1) := if b then 1 else 0

theorem boolBit_def (b : Bool) : boolBit b = if b then 1 else 0 := by rfl

@[simp, grind =]
theorem boolBit_false : boolBit false = 0 := by rfl

@[simp, grind =]
theorem boolBit_true : boolBit true = 1 := by rfl

@[simp, grind =]
theorem val_boolBit (b : Bool) : (boolBit b).val = if b then 1 else 0 := by cases b <;> rfl

/-- Predicate stating that `Q : QuantumQuery D Bool` is a standard $1$-bit XOR query with
output register size $m'' = 1$ and Boolean encoding `false ↦ 0`, `true ↦ 1`. -/
def IsBitQuery {D : Type*} (Q : QuantumQuery D Bool) : Prop :=
  Q.m'' = 1 ∧ ∀ b : Bool, (Q.β b).val = if b then 1 else 0

theorem isBitQuery_def {D : Type*} (Q : QuantumQuery D Bool) :
    IsBitQuery Q = (Q.m'' = 1 ∧ ∀ b : Bool, (Q.β b).val = if b then 1 else 0) := by rfl

@[grind =]
theorem isBitQuery_iff {D : Type*} (Q : QuantumQuery D Bool) :
    IsBitQuery Q ↔ Q.m'' = 1 ∧ ∀ b : Bool, (Q.β b).val = if b then 1 else 0 := by rfl

/-- Pull back a quantum query `Q : QuantumQuery D₁ R` along a domain map `φ : D₁ → D₂`. -/
@[expose] def comapDomain {D₁ D₂ R : Type*} (φ : D₁ → D₂) (Q : QuantumQuery D₁ R) :
    QuantumQuery D₂ R where
  m := Q.m
  m' := Q.m'
  m'' := Q.m''
  hm := Q.hm
  Z := Q.Z
  hZ := Q.hZ
  τ := φ ∘ Q.τ
  β := Q.β

theorem comapDomain_def {D₁ D₂ R : Type*} (φ : D₁ → D₂) (Q : QuantumQuery D₁ R) :
    Q.comapDomain φ =
      { m := Q.m, m' := Q.m', m'' := Q.m'', hm := Q.hm, Z := Q.Z, hZ := Q.hZ,
        τ := φ ∘ Q.τ, β := Q.β } := by rfl

@[simp, grind =]
theorem isBitQuery_comapDomain {D₁ D₂ : Type*} (φ : D₁ → D₂) (Q : QuantumQuery D₁ Bool) :
    IsBitQuery (Q.comapDomain φ) ↔ IsBitQuery Q := by rfl

@[simp]
theorem queryPerm_comapDomain {D₁ D₂ R : Type*} (φ : D₁ → D₂) (Q : QuantumQuery D₁ R)
    (f : D₂ → R) : (Q.comapDomain φ).queryPerm f = Q.queryPerm (f ∘ φ) := by rfl

@[simp]
theorem unitary_comapDomain {D₁ D₂ R : Type*} (φ : D₁ → D₂) (Q : QuantumQuery D₁ R)
    (f : D₂ → R) : (Q.comapDomain φ).unitary f = Q.unitary (f ∘ φ) := by rfl

/-- Pull back a quantum algorithm `A : QuantumAlgorithm D₁ R G` along `φ : D₁ → D₂`. -/
@[expose] def QuantumAlgorithm.comapDomain {D₁ D₂ R G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ R G) : QuantumAlgorithm D₂ R G where
  query := A.query.comapDomain φ
  numQueries := A.numQueries
  unitaries := A.unitaries
  initState := A.initState
  output := A.output

theorem QuantumAlgorithm.comapDomain_def {D₁ D₂ R G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ R G) :
    A.comapDomain φ =
      { query := A.query.comapDomain φ, numQueries := A.numQueries,
        unitaries := A.unitaries, initState := A.initState, output := A.output } := by rfl

@[simp, grind =]
theorem QuantumAlgorithm.query_comapDomain {D₁ D₂ R G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ R G) :
    (A.comapDomain φ).query = A.query.comapDomain φ := by rfl

@[simp, grind =]
theorem QuantumAlgorithm.numQueries_comapDomain {D₁ D₂ R G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ R G) :
    (A.comapDomain φ).numQueries = A.numQueries := by rfl

@[grind =]
theorem QuantumAlgorithm.isBitQuery_comapDomain {D₁ D₂ G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ Bool G) :
    IsBitQuery (A.comapDomain φ).query ↔ IsBitQuery A.query := by rfl

private lemma evalOpAux_comapDomain {D₁ D₂ R : Type*} (φ : D₁ → D₂) (Q : QuantumQuery D₁ R)
    (f : D₂ → R) :
    ∀ (n : ℕ) (U : Fin (n + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)),
      evalOpAux (Q.comapDomain φ) f n U = evalOpAux Q (f ∘ φ) n U
  | 0, _ => rfl
  | n + 1, U => by
    change (((Q.comapDomain φ).evalOpAux f n fun j ↦ U j.castSucc).trans
        ((Q.comapDomain φ).unitary f)).trans (U (Fin.last (n + 1))) = _
    rw [evalOpAux_comapDomain φ Q f n, unitary_comapDomain]; rfl

@[simp]
theorem QuantumAlgorithm.finalState_comapDomain {D₁ D₂ R G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ R G) (f : D₂ → R) :
    (A.comapDomain φ).finalState f = A.finalState (f ∘ φ) := by
  simp only [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def,
    QuantumAlgorithm.comapDomain]
  rw [evalOpAux_comapDomain]; rfl

@[simp, grind =]
theorem QuantumAlgorithm.prob_comapDomain {D₁ D₂ R G : Type*}
    (φ : D₁ → D₂) (A : QuantumAlgorithm D₁ R G) (f : D₂ → R) (C : Set G) :
    (A.comapDomain φ).prob f C = A.prob (f ∘ φ) C := by
  classical
  rw [(A.comapDomain φ).prob_def, A.prob_def]; simp only [finalState_comapDomain]; rfl

/-- Trivial $0$-query bit-query quantum algorithm outputting a fixed element `o₀ : O`. -/
noncomputable def constBitQuantumAlgorithm {D O : Type*} (d₀ : D) (o₀ : O) :
    QuantumAlgorithm D Bool O where
  query := {
    m := 1, m' := 0, m'' := 1, hm := le_rfl
    Z := Set.univ, hZ := ⟨0, trivial⟩, τ := fun _ ↦ d₀, β := boolBit
  }
  numQueries := 0
  unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _
  initState := 0
  output := fun _ ↦ o₀

@[simp, grind =]
theorem numQueries_constBitQuantumAlgorithm {D O : Type*} (d₀ : D) (o₀ : O) :
    (constBitQuantumAlgorithm d₀ o₀).numQueries = 0 := by rfl

@[simp]
theorem isBitQuery_constBitQuantumAlgorithm {D O : Type*} (d₀ : D) (o₀ : O) :
    IsBitQuery (constBitQuantumAlgorithm d₀ o₀).query := by exact ⟨rfl, val_boolBit⟩

@[simp]
theorem prob_constBitQuantumAlgorithm_of_mem {D O : Type*} (d₀ : D) {o₀ : O}
    (x : D → Bool) {C : Set O} (ho : o₀ ∈ C) :
    (constBitQuantumAlgorithm d₀ o₀).prob x C = 1 := by
  classical
  rw [(constBitQuantumAlgorithm d₀ o₀).prob_def,
    show Finset.univ.filter (fun i ↦ (constBitQuantumAlgorithm d₀ o₀).output i ∈ C) = Finset.univ
      by ext i; simp [constBitQuantumAlgorithm, ho]]
  exact (constBitQuantumAlgorithm d₀ o₀).sum_norm_sq_finalState x

@[simp]
theorem prob_constBitQuantumAlgorithm_of_notMem {D O : Type*} (d₀ : D) {o₀ : O}
    (x : D → Bool) {C : Set O} (ho : o₀ ∉ C) :
    (constBitQuantumAlgorithm d₀ o₀).prob x C = 0 := by
  classical
  rw [(constBitQuantumAlgorithm d₀ o₀).prob_def,
    show Finset.univ.filter (fun i ↦ (constBitQuantumAlgorithm d₀ o₀).output i ∈ C) = ∅
      by exact Finset.filter_eq_empty_iff.mpr fun _ _ ↦ ho]; simp

/-- Bounded-error quantum query complexity of a partial function `f : S → O` with error
threshold `θ`, over arbitrary finite-precision quantum queries on `D → R`. -/
noncomputable def partialQueryComplexity {D R O : Type*}
    (θ : ℝ) (S : Set (D → R)) (f : S → O) : ℕ :=
  sInf {t : ℕ | ∃ A : QuantumAlgorithm D R O,
    (∀ x : S, 1 - θ ≤ A.prob x.val {f x}) ∧ A.numQueries ≤ t}

theorem partialQueryComplexity_def {D R O : Type*}
    (θ : ℝ) (S : Set (D → R)) (f : S → O) :
    partialQueryComplexity θ S f =
      sInf {t : ℕ | ∃ A : QuantumAlgorithm D R O,
        (∀ x : S, 1 - θ ≤ A.prob x.val {f x}) ∧ A.numQueries ≤ t} := by rfl

/-- Bounded-error bit-query complexity of a Boolean partial function `f : S → O` with error
threshold `θ`, restricted to standard $1$-bit queries satisfying `IsBitQuery`. -/
noncomputable def bitQueryComplexity {D O : Type*}
    (θ : ℝ) (S : Set (D → Bool)) (f : S → O) : ℕ :=
  sInf {t : ℕ | ∃ A : QuantumAlgorithm D Bool O,
    IsBitQuery A.query ∧ (∀ x : S, 1 - θ ≤ A.prob x.val {f x}) ∧ A.numQueries ≤ t}

theorem bitQueryComplexity_def {D O : Type*}
    (θ : ℝ) (S : Set (D → Bool)) (f : S → O) :
    bitQueryComplexity θ S f =
      sInf {t : ℕ | ∃ A : QuantumAlgorithm D Bool O,
        IsBitQuery A.query ∧ (∀ x : S, 1 - θ ≤ A.prob x.val {f x}) ∧ A.numQueries ≤ t} := by rfl

/-- Any valid quantum algorithm for `f : S → O` upper-bounds `partialQueryComplexity`. -/
theorem partialQueryComplexity_le_of_alg {D R O : Type*}
    {θ : ℝ} {S : Set (D → R)} {f : S → O}
    (A : QuantumAlgorithm D R O) (hprob : ∀ x : S, 1 - θ ≤ A.prob x.val {f x}) :
    partialQueryComplexity θ S f ≤ A.numQueries :=
  Nat.sInf_le ⟨A, hprob, le_rfl⟩

/-- Any valid bit-query quantum algorithm for `f : S → O` upper-bounds `bitQueryComplexity`. -/
theorem bitQueryComplexity_le_of_alg {D O : Type*}
    {θ : ℝ} {S : Set (D → Bool)} {f : S → O}
    (A : QuantumAlgorithm D Bool O) (hbit : IsBitQuery A.query)
    (hprob : ∀ x : S, 1 - θ ≤ A.prob x.val {f x}) :
    bitQueryComplexity θ S f ≤ A.numQueries :=
  Nat.sInf_le ⟨A, hbit, hprob, le_rfl⟩

@[simp, grind =]
theorem QuantumAlgorithm.isBitQuery_mapOutput {D G G' : Type*}
    (A : QuantumAlgorithm D Bool G) (ψ : G → G') :
    IsBitQuery (A.mapOutput ψ).query ↔ IsBitQuery A.query := by rfl

/-! ### Finite-domain full-oracle query algorithms and basic complexity reductions -/

private lemma exists_full_query_alg {D R O : Type*} [Fintype D] [Nonempty D] [Nonempty O]
    (m'' : ℕ) (β : R → Fin (2 ^ m'')) (S : Set (D → R)) (f : S → O)
    (hinj : ∀ x y : S, (∀ d : D, β (x.val d) = β (y.val d)) → f x = f y) :
    ∃ A : QuantumAlgorithm D R O,
      A.query.m'' = m'' ∧ (∀ r : R, (A.query.β r).val = (β r).val) ∧
        A.numQueries = Fintype.card D ∧ ∀ x : S, A.prob x.val {f x} = 1 := by
  classical
  let N := Fintype.card D
  have hN : 0 < N := Fintype.card_pos
  let eD : Fin N ≃ D := (Fintype.equivFin D).symm
  let o₀ : O := Classical.arbitrary O
  let Tot := N + m'' + N * m''
  have hm_tot : N + m'' ≤ Tot := by omega
  have hrest : Tot - N - m'' = N * m'' := by omega
  let eA : (Fin N → Fin (2 ^ m'')) ≃ Fin (2 ^ (Tot - N - m'')) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_pi]; simp [Finset.prod_const, ← pow_mul, mul_comm m'' N, hrest])
  let Q : QuantumQuery D R := {
    m := Tot, m' := N, m'' := m'', hm := hm_tot
    Z := {j : Fin (2 ^ N) | j.val < N}
    hZ := ⟨⟨0, by positivity⟩, hN⟩
    τ := fun ⟨j, hj⟩ ↦ eD ⟨j.val, hj⟩, β := β
  }
  let eState : Fin (2 ^ N) × Fin (2 ^ m'') × (Fin N → Fin (2 ^ m'')) ≃ Fin (2 ^ Tot) :=
    { toFun := fun ⟨idx, out, a⟩ ↦ (registerEquiv Q.hm).symm (idx, out, eA a)
      invFun := fun i ↦ let r := registerEquiv Q.hm i; (r.1, r.2.1, eA.symm r.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ by simp
      right_inv := fun _ ↦ by simp }
  let rPad (r : Fin N) : Fin (2 ^ N) := ⟨r.val, r.isLt.trans Nat.lt_two_pow_self⟩
  let routeReg (r : Fin N) :
      Equiv.Perm (Fin (2 ^ N) × Fin (2 ^ m'') × (Fin N → Fin (2 ^ m''))) :=
    { toFun := fun ⟨idx, out, a⟩ ↦ (addMod idx (rPad r), a r, Function.update a r out)
      invFun := fun ⟨idx, out, a⟩ ↦ (subMod idx (rPad r), a r, Function.update a r out)
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp }
  let routePerm (r : Fin N) := (eState.symm.trans (routeReg r)).trans eState
  let routeU (r : Fin N) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routePerm r)
  have hsum1 : ∑ _ : Fin N, (1 : ℕ) = N := by simp
  let zIdx : Fin (2 ^ N) := ⟨0, by positivity⟩
  let zOut : Fin (2 ^ m'') := ⟨0, by positivity⟩
  let initA : Fin N → Fin (2 ^ m'') := fun _ ↦ zOut
  let emb (a : Fin N → Fin (2 ^ m'')) : Fin (2 ^ Tot) := eState (zIdx, zOut, a)
  let decode (k : Fin (2 ^ Tot)) : O :=
    if h : ∃ x : S, (eState.symm k).2.2 = fun r ↦ β (x.val (eD r)) then f h.choose else o₀
  let A : QuantumAlgorithm D R O := {
    query := Q, numQueries := N
    unitaries := fun i ↦ concatUnitariesAux N (fun _ ↦ 1)
      (fun r ↦ singleQueryUnitaries (routeU r) (routeU r).symm) (i.cast (by rw [hsum1]))
    initState := emb initA, output := decode
  }
  refine ⟨A, rfl, fun _ ↦ rfl, rfl, fun x ↦ ?_⟩
  let stepPerm (r : Fin N) := ((routePerm r).trans (Q.queryPerm x.val)).trans (routePerm r).symm
  have hstep : ∀ (r : Fin N) (a : Fin N → Fin (2 ^ m'')),
      a r = initA r → stepPerm r (emb a) = emb (Function.update a r (β (x.val (eD r)))) := by
    intro r a har
    simp only [stepPerm, Equiv.trans_apply, routePerm, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply, emb]
    dsimp only [routeReg, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [addMod_zero_left]
    have hq : Q.queryPerm x.val (eState (rPad r, a r, Function.update a r zOut)) =
        eState (rPad r, β (x.val (eD r)), Function.update a r zOut) := by
      change Q.queryPerm x.val ((registerEquiv Q.hm).symm _) = (registerEquiv Q.hm).symm _
      rw [Q.queryPerm_apply_register_mem x.val (show rPad r ∈ Q.Z from r.isLt), har,
        addMod_zero_left]
    rw [hq, Equiv.symm_apply_apply]
    simp only [subMod_self, Function.update_self, Function.update_idem]
    rfl
  let kFinal := emb (fun r ↦ β (x.val (eD r)))
  have hfinal : A.finalState x.val = EuclideanSpace.single kFinal 1 := by
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def]
    change evalOpAux Q x.val N
      (fun i ↦ concatUnitariesAux N (fun _ ↦ 1) _ (i.cast (by rw [hsum1]))) _ = _
    rw [evalOpAux_cast Q x.val hsum1.symm, evalOpAux_concatUnitariesAux,
      show (fun r : Fin N ↦ evalOpAux Q x.val 1 (singleQueryUnitaries (routeU r) (routeU r).symm)) =
        fun r ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (stepPerm r) from funext fun r ↦ by
          rw [evalOpAux_singleQueryUnitaries]
          simp only [routeU, Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
            piLpCongrLeft_trans_eq, stepPerm],
      composeFin_piLpCongrLeft, EuclideanSpace.piLpCongrLeft_single]
    congr 1
    simpa only [Fin.is_lt, ↓reduceIte] using
      composePerm_update_fin emb stepPerm initA (fun r ↦ β (x.val (eD r))) hstep N le_rfl
  have hout : decode kFinal = f x := by
    have hex : ∃ y : S, (eState.symm kFinal).2.2 = fun r ↦ β (y.val (eD r)) :=
      ⟨x, by simp [kFinal, emb]⟩
    dsimp only [decode]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    apply hinj hex.choose x
    intro d
    have hd := congrFun hex.choose_spec (eD.symm d)
    simpa [kFinal, emb] using hd.symm
  rw [A.prob_def, hfinal]
  have hmem : kFinal ∈ Finset.univ.filter (fun i ↦ A.output i ∈ ({f x} : Set O)) := by
    simp [A, hout]
  rw [Finset.sum_eq_single kFinal]
  · simp [EuclideanSpace.single]
  · intro b _ hb; simp [EuclideanSpace.single, hb]
  · intro hnot; exact absurd hmem hnot

/-- On any finite nonempty domain `D` and nonempty output type `O`, every partial Boolean
function `f : S → O` admits an exact `Fintype.card D`-query bit-query quantum algorithm. -/
theorem exists_bitQuery_alg_of_fintype {D O : Type*} [Fintype D] [Nonempty D] [Nonempty O]
    (S : Set (D → Bool)) (f : S → O) :
    ∃ A : QuantumAlgorithm D Bool O,
      IsBitQuery A.query ∧ A.numQueries = Fintype.card D ∧
        ∀ x : S, A.prob x.val {f x} = 1 := by
  have hinj : ∀ x y : S, (∀ d : D, boolBit (x.val d) = boolBit (y.val d)) → f x = f y := by
    intro x y h
    congr 1; apply Subtype.ext; funext d
    have hd := h d
    cases hxd : x.val d <;> cases hyd : y.val d <;> simp_all [boolBit]
  rcases exists_full_query_alg 1 boolBit S f hinj with ⟨A, hm'', hβ, hnum, hprob⟩
  refine ⟨A, ?_, hnum, hprob⟩
  rw [isBitQuery_iff]
  exact ⟨hm'', fun b ↦ by rw [hβ b, val_boolBit]⟩

/-- Bit-query complexity on a finite nonempty domain is at most `Fintype.card D` for `0 ≤ θ`. -/
theorem bitQueryComplexity_le_card {D O : Type*} [Fintype D] [Nonempty D] [Nonempty O]
    {θ : ℝ} (hθ : 0 ≤ θ) (S : Set (D → Bool)) (f : S → O) :
    bitQueryComplexity θ S f ≤ Fintype.card D := by
  rcases exists_bitQuery_alg_of_fintype S f with ⟨A, hbit, hnum, hprob⟩
  exact (bitQueryComplexity_le_of_alg A hbit fun x ↦ by linarith [hprob x]).trans hnum.le

/-- On any finite nonempty domain `D`, nonempty output type `O`, and finite input set `S`,
every `f : S → O` admits an exact `Fintype.card D`-query quantum algorithm. -/
theorem exists_alg_of_finite_set {D R O : Type*} [Fintype D] [Nonempty D] [Nonempty O]
    (S : Set (D → R)) [Finite S] (f : S → O) :
    ∃ A : QuantumAlgorithm D R O,
      A.numQueries = Fintype.card D ∧ ∀ x : S, A.prob x.val {f x} = 1 := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let vals : Finset R :=
    Finset.univ.biUnion fun d : D ↦ Finset.univ.image fun x : S ↦ x.val d
  let m'' := Fintype.card vals
  let eV : vals ≃ Fin m'' := Fintype.equivFin vals
  let β (r : R) : Fin (2 ^ m'') :=
    if hr : r ∈ vals then ⟨(eV ⟨r, hr⟩).val, (eV ⟨r, hr⟩).isLt.trans Nat.lt_two_pow_self⟩
    else ⟨0, by positivity⟩
  have hinj : ∀ x y : S, (∀ d : D, β (x.val d) = β (y.val d)) → f x = f y := by
    intro x y h
    congr 1; apply Subtype.ext; funext d
    have hx : x.val d ∈ vals :=
      Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    have hy : y.val d ∈ vals :=
      Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
    have hd := congrArg Fin.val (h d)
    simp only [β, hx, hy, ↓reduceDIte] at hd
    exact congrArg Subtype.val (eV.injective (Fin.ext hd))
  rcases exists_full_query_alg m'' β S f hinj with ⟨A, _, _, hnum, hprob⟩
  exact ⟨A, hnum, hprob⟩

/-- Partial query complexity on a finite nonempty domain and finite set `S` is at most
`Fintype.card D` for `0 ≤ θ`. -/
theorem partialQueryComplexity_le_card {D R O : Type*} [Fintype D] [Nonempty D] [Nonempty O]
    {θ : ℝ} (hθ : 0 ≤ θ) (S : Set (D → R)) [Finite S] (f : S → O) :
    partialQueryComplexity θ S f ≤ Fintype.card D := by
  rcases exists_alg_of_finite_set S f with ⟨A, hnum, hprob⟩
  exact (partialQueryComplexity_le_of_alg A fun x ↦ by linarith [hprob x]).trans hnum.le

/-- Whenever `f : S → O` admits at least one valid bit-query quantum algorithm, general
`partialQueryComplexity` is bounded above by `bitQueryComplexity`. -/
theorem partialQueryComplexity_le_bitQueryComplexity_of_exists {D O : Type*}
    {θ : ℝ} {S : Set (D → Bool)} {f : S → O}
    (hfeas : ∃ A : QuantumAlgorithm D Bool O,
      IsBitQuery A.query ∧ ∀ x : S, 1 - θ ≤ A.prob x.val {f x}) :
    partialQueryComplexity θ S f ≤ bitQueryComplexity θ S f := by
  rw [partialQueryComplexity_def, bitQueryComplexity_def]
  rcases hfeas with ⟨A₀, hbit₀, hp₀⟩
  exact csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    ⟨A₀.numQueries, A₀, hbit₀, hp₀, le_rfl⟩ fun t ⟨A, _, hp, ht⟩ ↦ ⟨A, hp, ht⟩

/-- General quantum query complexity is bounded above by bit-query complexity on any finite
nonempty domain for `0 ≤ θ`. -/
theorem partialQueryComplexity_le_bitQueryComplexity {D O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Set (D → Bool)) (f : S → O) :
    partialQueryComplexity θ S f ≤ bitQueryComplexity θ S f := by
  let _ : Fintype D := Fintype.ofFinite D
  rcases exists_bitQuery_alg_of_fintype S f with ⟨A₀, hbit₀, _, hp₀⟩
  exact partialQueryComplexity_le_bitQueryComplexity_of_exists
    ⟨A₀, hbit₀, fun x ↦ by linarith [hp₀ x]⟩

private lemma queryComplexity_congr_set {D₁ D₂ R O₁ O₂ : Type*}
    (eD : D₁ ≃ D₂) (eO : O₁ ≃ O₂) (θ : ℝ)
    (P₁ : QuantumQuery D₁ R → Prop) (P₂ : QuantumQuery D₂ R → Prop)
    (hP₁₂ : ∀ Q : QuantumQuery D₁ R, P₁ Q → P₂ (Q.comapDomain eD))
    (hP₂₁ : ∀ Q : QuantumQuery D₂ R, P₂ Q → P₁ (Q.comapDomain eD.symm))
    (S₁ : Set (D₁ → R)) (S₂ : Set (D₂ → R))
    (hS : ∀ y : D₂ → R, y ∈ S₂ ↔ (y ∘ eD) ∈ S₁)
    (f₁ : S₁ → O₁) (f₂ : S₂ → O₂)
    (hf : ∀ (y : D₂ → R) (hy : y ∈ S₂), f₂ ⟨y, hy⟩ = eO (f₁ ⟨y ∘ eD, (hS y).mp hy⟩)) :
    {t : ℕ | ∃ A : QuantumAlgorithm D₁ R O₁, P₁ A.query ∧
        (∀ x : S₁, 1 - θ ≤ A.prob x.val {f₁ x}) ∧ A.numQueries ≤ t} =
      {t : ℕ | ∃ B : QuantumAlgorithm D₂ R O₂, P₂ B.query ∧
        (∀ y : S₂, 1 - θ ≤ B.prob y.val {f₂ y}) ∧ B.numQueries ≤ t} := by
  ext t; constructor
  · rintro ⟨A, hP, hp, ht⟩
    refine ⟨(A.comapDomain eD).mapOutput eO, hP₁₂ A.query hP, fun ⟨y, hy⟩ ↦ ?_, by simpa using ht⟩
    rw [QuantumAlgorithm.prob_postcomp, QuantumAlgorithm.prob_comapDomain, hf y hy]
    have hpre : eO ⁻¹' {eO (f₁ ⟨y ∘ eD, (hS y).mp hy⟩)} = {f₁ ⟨y ∘ eD, (hS y).mp hy⟩} := by
      ext z; simp [eO.injective.eq_iff]
    rw [hpre]; exact hp ⟨y ∘ eD, (hS y).mp hy⟩
  · rintro ⟨B, hP, hp, ht⟩
    refine ⟨(B.comapDomain eD.symm).mapOutput eO.symm, hP₂₁ B.query hP, fun ⟨x, hx⟩ ↦ ?_,
      by simpa using ht⟩
    have hx' : (x ∘ eD.symm) ∈ S₂ := (hS (x ∘ eD.symm)).mpr (by
      have : (x ∘ eD.symm) ∘ eD = x := by funext d; simp
      rwa [this])
    rw [QuantumAlgorithm.prob_postcomp, QuantumAlgorithm.prob_comapDomain]
    have hfx : f₁ ⟨x, hx⟩ = eO.symm (f₂ ⟨x ∘ eD.symm, hx'⟩) := by
      rw [hf (x ∘ eD.symm) hx', eO.symm_apply_apply]
      congr 1; apply Subtype.ext; funext d; simp
    rw [hfx]
    have hpre : eO.symm ⁻¹' {eO.symm (f₂ ⟨x ∘ eD.symm, hx'⟩)} = {f₂ ⟨x ∘ eD.symm, hx'⟩} := by
      ext z; simp [eO.symm.injective.eq_iff]
    rw [hpre]; exact hp ⟨x ∘ eD.symm, hx'⟩

/-- Partial query complexity is invariant under bijections on the domain and output types. -/
theorem partialQueryComplexity_congr {D₁ D₂ R O₁ O₂ : Type*}
    (eD : D₁ ≃ D₂) (eO : O₁ ≃ O₂) (θ : ℝ)
    (S₁ : Set (D₁ → R)) (S₂ : Set (D₂ → R))
    (hS : ∀ y : D₂ → R, y ∈ S₂ ↔ (y ∘ eD) ∈ S₁)
    (f₁ : S₁ → O₁) (f₂ : S₂ → O₂)
    (hf : ∀ (y : D₂ → R) (hy : y ∈ S₂),
      f₂ ⟨y, hy⟩ = eO (f₁ ⟨y ∘ eD, (hS y).mp hy⟩)) :
    partialQueryComplexity θ S₁ f₁ = partialQueryComplexity θ S₂ f₂ := by
  have h := queryComplexity_congr_set eD eO θ (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) S₁ S₂ hS f₁ f₂ hf
  simpa only [partialQueryComplexity_def, true_and] using congrArg sInf h

/-- Bit-query complexity is invariant under bijections on the domain and output types. -/
theorem bitQueryComplexity_congr {D₁ D₂ O₁ O₂ : Type*}
    (eD : D₁ ≃ D₂) (eO : O₁ ≃ O₂) (θ : ℝ)
    (S₁ : Set (D₁ → Bool)) (S₂ : Set (D₂ → Bool))
    (hS : ∀ y : D₂ → Bool, y ∈ S₂ ↔ (y ∘ eD) ∈ S₁)
    (f₁ : S₁ → O₁) (f₂ : S₂ → O₂)
    (hf : ∀ (y : D₂ → Bool) (hy : y ∈ S₂),
      f₂ ⟨y, hy⟩ = eO (f₁ ⟨y ∘ eD, (hS y).mp hy⟩)) :
    bitQueryComplexity θ S₁ f₁ = bitQueryComplexity θ S₂ f₂ := by
  rw [bitQueryComplexity_def, bitQueryComplexity_def]
  exact congrArg sInf (queryComplexity_congr_set eD eO θ IsBitQuery IsBitQuery
    (fun _ h ↦ h) (fun _ h ↦ h) S₁ S₂ hS f₁ f₂ hf)

/-- Restricting `S₁ ⊆ S₂` does not increase `partialQueryComplexity` on a finite domain and
finite promise set `S₂` for `0 ≤ θ`. -/
theorem partialQueryComplexity_mono_subset {D R O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] {θ : ℝ} (hθ : 0 ≤ θ)
    {S₁ S₂ : Set (D → R)} [Finite S₂] (hsub : S₁ ⊆ S₂) (f : S₂ → O) :
    partialQueryComplexity θ S₁ (fun x ↦ f ⟨x.val, hsub x.property⟩) ≤
      partialQueryComplexity θ S₂ f := by
  let _ : Fintype D := Fintype.ofFinite D
  rw [partialQueryComplexity_def, partialQueryComplexity_def]
  rcases exists_alg_of_finite_set S₂ f with ⟨A₀, _, hp₀⟩
  exact csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    ⟨A₀.numQueries, A₀, fun x ↦ by linarith [hp₀ x], le_rfl⟩
    fun t ⟨A, hp, ht⟩ ↦ ⟨A, fun x ↦ hp ⟨x.val, hsub x.property⟩, ht⟩

/-- Restricting `S₁ ⊆ S₂` does not increase `bitQueryComplexity` on a finite domain for
`0 ≤ θ`. -/
theorem bitQueryComplexity_mono_subset {D O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] {θ : ℝ} (hθ : 0 ≤ θ)
    {S₁ S₂ : Set (D → Bool)} (hsub : S₁ ⊆ S₂) (f : S₂ → O) :
    bitQueryComplexity θ S₁ (fun x ↦ f ⟨x.val, hsub x.property⟩) ≤
      bitQueryComplexity θ S₂ f := by
  let _ : Fintype D := Fintype.ofFinite D
  rw [bitQueryComplexity_def, bitQueryComplexity_def]
  rcases exists_bitQuery_alg_of_fintype S₂ f with ⟨A₀, hbit₀, _, hp₀⟩
  exact csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    ⟨A₀.numQueries, A₀, hbit₀, fun x ↦ by linarith [hp₀ x], le_rfl⟩
    fun t ⟨A, hbit, hp, ht⟩ ↦ ⟨A, hbit, fun x ↦ hp ⟨x.val, hsub x.property⟩, ht⟩

/-- Coordinate-or-constant oracle embedding induced by `enc : D₂ → D₁ ⊕ Bool`: each coordinate
`d₂ : D₂` either reads a coordinate `d₁ : D₁` or takes a fixed Boolean constant. -/
def coordOrConstEmbed {D₁ D₂ : Type*} (enc : D₂ → D₁ ⊕ Bool) (x : D₁ → Bool) : D₂ → Bool :=
  fun d₂ ↦ match enc d₂ with
    | .inl d₁ => x d₁
    | .inr b => b

theorem coordOrConstEmbed_def {D₁ D₂ : Type*} (enc : D₂ → D₁ ⊕ Bool) (x : D₁ → Bool) :
    coordOrConstEmbed enc x = fun d₂ ↦ match enc d₂ with | .inl d₁ => x d₁ | .inr b => b := by
  rfl

@[simp, grind =]
theorem coordOrConstEmbed_apply {D₁ D₂ : Type*} (enc : D₂ → D₁ ⊕ Bool) (x : D₁ → Bool)
    (d₂ : D₂) :
    coordOrConstEmbed enc x d₂ = Sum.elim x id (enc d₂) := by
  cases h : enc d₂ <;> simp [coordOrConstEmbed, h]

theorem coordOrConstEmbed_inl {D₁ D₂ : Type*} (enc : D₂ → D₁ ⊕ Bool) (x : D₁ → Bool)
    {d₂ : D₂} {d₁ : D₁} (h : enc d₂ = .inl d₁) :
    coordOrConstEmbed enc x d₂ = x d₁ := by
  simp [h]

theorem coordOrConstEmbed_inr {D₁ D₂ : Type*} (enc : D₂ → D₁ ⊕ Bool) (x : D₁ → Bool)
    {d₂ : D₂} {b : Bool} (h : enc d₂ = .inr b) :
    coordOrConstEmbed enc x d₂ = b := by
  simp [h]

private lemma evalOpAux_absorb_right {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    (W V : QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m) (hWV : (Q.unitary f).trans V = W) :
    ∀ (n : ℕ) (U : Fin (n + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)),
      evalOpAux Q f n (fun j ↦ if j.val = 0 then U 0 else V.trans (U j)) = evalBlockSeq W n U
  | 0, _ => by simp
  | n + 1, U => by
    have hcast : (fun j : Fin (n + 1) ↦
        (if (j.castSucc).val = 0 then U 0 else V.trans (U j.castSucc))) =
        fun j : Fin (n + 1) ↦ if j.val = 0 then (fun r : Fin (n + 1) ↦ U r.castSucc) 0
          else V.trans ((fun r : Fin (n + 1) ↦ U r.castSucc) j) := rfl
    have hlast : ¬ (Fin.last (n + 1)).val = 0 := by simp
    simp only [evalOpAux_succ, evalBlockSeq_succ, hcast,
      evalOpAux_absorb_right Q f W V hWV n (fun r ↦ U r.castSucc), hlast, ↓reduceIte]
    ext v k; simp only [LinearIsometryEquiv.trans_apply, ← hWV]

private lemma evalBlockSeq_eq_evalOpAux {D R : Type*} (Q : QuantumQuery D R) (f : D → R) :
    ∀ (n : ℕ) (U : Fin (n + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)),
      evalBlockSeq (Q.unitary f) n U = evalOpAux Q f n U
  | 0, _ => rfl
  | n + 1, U => by simp [evalBlockSeq_eq_evalOpAux Q f n]

private lemma exists_bitQuery_coordOrConst_sim {D₁ D₂ O₁ O₂ : Type*} [Nonempty D₁]
    (enc : D₂ → D₁ ⊕ Bool) (proj : O₂ → O₁)
    (A : QuantumAlgorithm D₂ Bool O₂) (hbit : IsBitQuery A.query) :
    ∃ B : QuantumAlgorithm D₁ Bool O₁,
      IsBitQuery B.query ∧ B.numQueries ≤ A.numQueries ∧
        ∀ (x : D₁ → Bool) (C : Set O₁),
          B.prob x C = (A.mapOutput proj).prob (coordOrConstEmbed enc x) C := by
  classical
  let d₁₀ : D₁ := Classical.arbitrary D₁
  let Q := A.query
  let Zvar : Set (Fin (2 ^ Q.m')) :=
    {i | ∃ hi : i ∈ Q.Z, ∃ d₁ : D₁, enc (Q.τ ⟨i, hi⟩) = .inl d₁}
  by_cases hZvar : Zvar.Nonempty
  · let Qvar : QuantumQuery D₁ Bool := {
      m := Q.m, m' := Q.m', m'' := Q.m'', hm := Q.hm, Z := Zvar, hZ := hZvar
      τ := fun ⟨i, hi⟩ ↦ match enc (Q.τ ⟨i, hi.1⟩) with | .inl d₁ => d₁ | .inr _ => d₁₀
      β := Q.β
    }
    let constReg : Equiv.Perm
        (Fin (2 ^ Q.m') × Fin (2 ^ Q.m'') × Fin (2 ^ (Q.m - Q.m' - Q.m''))) :=
      { toFun := fun ⟨i, r, y⟩ ↦
          if hi : i ∈ Q.Z then
            (i, match enc (Q.τ ⟨i, hi⟩) with | .inl _ => r | .inr b => addMod r (Q.β b), y)
          else (i, r, y)
        invFun := fun ⟨i, r, y⟩ ↦
          if hi : i ∈ Q.Z then
            (i, match enc (Q.τ ⟨i, hi⟩) with | .inl _ => r | .inr b => subMod r (Q.β b), y)
          else (i, r, y)
        left_inv := fun ⟨i, r, y⟩ ↦ by
          by_cases hi : i ∈ Q.Z
          · simp only [hi, ↓reduceDIte]; cases enc (Q.τ ⟨i, hi⟩) <;> simp
          · simp [hi]
        right_inv := fun ⟨i, r, y⟩ ↦ by
          by_cases hi : i ∈ Q.Z
          · simp only [hi, ↓reduceDIte]; cases enc (Q.τ ⟨i, hi⟩) <;> simp
          · simp [hi] }
    let constPerm := ((registerEquiv Q.hm).trans constReg).trans (registerEquiv Q.hm).symm
    let V := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ constPerm
    let B : QuantumAlgorithm D₁ Bool O₁ := {
      query := Qvar, numQueries := A.numQueries
      unitaries := fun j ↦ if j.val = 0 then A.unitaries 0 else V.trans (A.unitaries j)
      initState := A.initState, output := proj ∘ A.output
    }
    refine ⟨B, hbit, le_rfl, fun x C ↦ ?_⟩
    have hWV : (Qvar.unitary x).trans V = Q.unitary (coordOrConstEmbed enc x) := by
      rw [Qvar.unitary_def, Q.unitary_def]; dsimp only [V]; rw [piLpCongrLeft_trans_eq]
      congr 1; ext k
      obtain ⟨⟨i, r, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
      by_cases hi : i ∈ Q.Z
      · cases henc : enc (Q.τ ⟨i, hi⟩) with
        | inl d₁ =>
          have hivar : i ∈ Zvar := ⟨hi, d₁, henc⟩
          have h1 : Qvar.queryPerm x ((registerEquiv Q.hm).symm (i, r, y)) =
              (registerEquiv Q.hm).symm (i, addMod r (Q.β (x d₁)), y) := by
            have hq := Qvar.queryPerm_apply_register_mem x hivar r y
            simpa only [Qvar, henc] using hq
          have h2 : constPerm ((registerEquiv Q.hm).symm (i, addMod r (Q.β (x d₁)), y)) =
              (registerEquiv Q.hm).symm (i, addMod r (Q.β (x d₁)), y) := by
            simp [constPerm, constReg, hi, henc]
          have h3 := Q.queryPerm_apply_register_mem (coordOrConstEmbed enc x) hi r y
          rw [coordOrConstEmbed_inl enc x henc] at h3; simp [h1, h2, h3]
        | inr b =>
          have hnot : i ∉ Zvar := by rintro ⟨_, d₁, h⟩; rw [henc] at h; cases h
          have h1 := Qvar.queryPerm_apply_register_notMem x hnot r y
          have h2 : constPerm ((registerEquiv Q.hm).symm (i, r, y)) =
              (registerEquiv Q.hm).symm (i, addMod r (Q.β b), y) := by
            simp [constPerm, constReg, hi, henc]
          have h3 := Q.queryPerm_apply_register_mem (coordOrConstEmbed enc x) hi r y
          rw [coordOrConstEmbed_inr enc x henc] at h3; simp [h1, h2, h3]
      · have h1 := Qvar.queryPerm_apply_register_notMem x (fun h ↦ hi h.1) r y
        have h2 : constPerm ((registerEquiv Q.hm).symm (i, r, y)) =
            (registerEquiv Q.hm).symm (i, r, y) := by simp [constPerm, constReg, hi]
        have h3 := Q.queryPerm_apply_register_notMem (coordOrConstEmbed enc x) hi r y
        simp [h1, h2, h3]
    have hfinal : B.finalState x = A.finalState (coordOrConstEmbed enc x) := by
      simp only [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def, B]
      rw [evalOpAux_absorb_right Qvar x _ V hWV, evalBlockSeq_eq_evalOpAux]
    rw [B.prob_def, (A.mapOutput proj).prob_def, QuantumAlgorithm.mapOutput_finalState, hfinal]
    rfl
  · let x₀ : D₁ → Bool := fun _ ↦ false
    let Q₀ : QuantumQuery D₁ Bool := {
      m := Q.m, m' := 0, m'' := 1
      hm := by have := Q.hm; have := ((isBitQuery_iff Q).mp hbit).1; omega
      Z := Set.univ, hZ := ⟨0, trivial⟩, τ := fun _ ↦ d₁₀, β := boolBit
    }
    let B : QuantumAlgorithm D₁ Bool O₁ := {
      query := Q₀, numQueries := 0, unitaries := fun _ ↦ A.evalOp (coordOrConstEmbed enc x₀)
      initState := A.initState, output := proj ∘ A.output
    }
    refine ⟨B, ⟨rfl, val_boolBit⟩, Nat.zero_le _, fun x C ↦ ?_⟩
    have hperm_eq : Q.queryPerm (coordOrConstEmbed enc x) =
        Q.queryPerm (coordOrConstEmbed enc x₀) := by
      ext k; obtain ⟨⟨i, r, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
      by_cases hi : i ∈ Q.Z
      · cases henc : enc (Q.τ ⟨i, hi⟩) with
        | inl d₁ => exact absurd ⟨i, hi, d₁, henc⟩ hZvar
        | inr b =>
          rw [Q.queryPerm_apply_register_mem _ hi r y, Q.queryPerm_apply_register_mem _ hi r y,
            coordOrConstEmbed_inr enc x henc, coordOrConstEmbed_inr enc x₀ henc]
      · rw [Q.queryPerm_apply_register_notMem _ hi r y,
          Q.queryPerm_apply_register_notMem _ hi r y]
    have hunit_eq : Q.unitary (coordOrConstEmbed enc x) =
        Q.unitary (coordOrConstEmbed enc x₀) := by rw [Q.unitary_def, Q.unitary_def, hperm_eq]
    have heval_eq : ∀ (n : ℕ) (U : Fin (n + 1) → _),
        evalOpAux Q (coordOrConstEmbed enc x) n U =
          evalOpAux Q (coordOrConstEmbed enc x₀) n U := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro U; simp only [evalOpAux_succ, ih (fun j ↦ U j.castSucc), hunit_eq]
    have hfinal : B.finalState x = A.finalState (coordOrConstEmbed enc x) := by
      simp only [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def, B, evalOpAux_zero]
      rw [heval_eq]
    rw [B.prob_def, (A.mapOutput proj).prob_def, QuantumAlgorithm.mapOutput_finalState, hfinal]
    rfl

/-- Simulation under coordinate-or-constant embeddings (assuming a feasible target bit-query
algorithm exists, without finiteness restrictions on `D₁` or `D₂`). -/
theorem le_bitQueryComplexity_of_simulation_of_exists {D₁ D₂ O₁ O₂ : Type*} [Nonempty D₁]
    {θ : ℝ} {S₁ : Set (D₁ → Bool)} {S₂ : Set (D₂ → Bool)}
    {f₁ : S₁ → O₁} {f₂ : S₂ → O₂} (proj : O₂ → O₁) (enc : D₂ → D₁ ⊕ Bool)
    (hx : ∀ x : S₁, coordOrConstEmbed enc x.val ∈ S₂)
    (hf : ∀ x : S₁, proj (f₂ ⟨coordOrConstEmbed enc x.val, hx x⟩) = f₁ x)
    (hfeas : ∃ A : QuantumAlgorithm D₂ Bool O₂,
      IsBitQuery A.query ∧ ∀ y : S₂, 1 - θ ≤ A.prob y.val {f₂ y}) :
    bitQueryComplexity θ S₁ f₁ ≤ bitQueryComplexity θ S₂ f₂ := by
  rw [bitQueryComplexity_def]
  let T₂ := {t : ℕ | ∃ A : QuantumAlgorithm D₂ Bool O₂,
    IsBitQuery A.query ∧ (∀ y : S₂, 1 - θ ≤ A.prob y.val {f₂ y}) ∧ A.numQueries ≤ t}
  change bitQueryComplexity θ S₁ f₁ ≤ sInf T₂
  rcases hfeas with ⟨A₀, hbit₀, hp₀⟩
  rcases Nat.sInf_mem (s := T₂) ⟨A₀.numQueries, A₀, hbit₀, hp₀, le_rfl⟩ with ⟨A, hbit, hp, ht⟩
  rcases exists_bitQuery_coordOrConst_sim enc proj A hbit with ⟨B, hbitB, hnumB, hprobB⟩
  refine (bitQueryComplexity_le_of_alg B hbitB fun x ↦ ?_).trans (hnumB.trans ht)
  rw [hprobB, QuantumAlgorithm.prob_postcomp, ← hf x]
  exact (hp ⟨coordOrConstEmbed enc x.val, hx x⟩).trans
    (A.prob_mono _ (Set.singleton_subset_iff.mpr rfl))

/-- Simulation under coordinate-or-constant embeddings on a finite target domain `D₂` for
`0 ≤ θ`: if `coordOrConstEmbed enc` maps `S₁` into `S₂` with `proj (f₂ (embed x)) = f₁ x`,
then `bitQueryComplexity θ S₁ f₁ ≤ bitQueryComplexity θ S₂ f₂`. -/
theorem le_bitQueryComplexity_of_simulation {D₁ D₂ O₁ O₂ : Type*}
    [Nonempty D₁] [Finite D₂] [Nonempty D₂] [Nonempty O₂]
    {θ : ℝ} (hθ : 0 ≤ θ) {S₁ : Set (D₁ → Bool)} {S₂ : Set (D₂ → Bool)}
    {f₁ : S₁ → O₁} {f₂ : S₂ → O₂} (proj : O₂ → O₁) (enc : D₂ → D₁ ⊕ Bool)
    (hx : ∀ x : S₁, coordOrConstEmbed enc x.val ∈ S₂)
    (hf : ∀ x : S₁, proj (f₂ ⟨coordOrConstEmbed enc x.val, hx x⟩) = f₁ x) :
    bitQueryComplexity θ S₁ f₁ ≤ bitQueryComplexity θ S₂ f₂ := by
  let _ : Fintype D₂ := Fintype.ofFinite D₂
  rcases exists_bitQuery_alg_of_fintype S₂ f₂ with ⟨A₀, hbit₀, _, hp₀⟩
  exact le_bitQueryComplexity_of_simulation_of_exists proj enc hx hf
    ⟨A₀, hbit₀, fun y ↦ by linarith [hp₀ y]⟩


/-- Constant partial functions require $0$ quantum queries at any error threshold $\theta \ge 0$. -/
theorem partialQueryComplexity_const {D O : Type*} [Nonempty D] {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Set (D → Bool)) (o₀ : O) :
    partialQueryComplexity θ S (fun _ ↦ o₀) = 0 := by
  let d₀ : D := Classical.arbitrary D
  refine Nat.eq_zero_of_le_zero ((partialQueryComplexity_le_of_alg
    (constBitQuantumAlgorithm d₀ o₀) fun x ↦ ?_).trans
      (numQueries_constBitQuantumAlgorithm d₀ o₀).le)
  rw [prob_constBitQuantumAlgorithm_of_mem d₀ x.val rfl]; linarith

/-- Constant partial functions require $0$ bit-queries at any error threshold $\theta \ge 0$. -/
theorem bitQueryComplexity_const {D O : Type*} [Nonempty D] {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Set (D → Bool)) (o₀ : O) :
    bitQueryComplexity θ S (fun _ ↦ o₀) = 0 := by
  let d₀ : D := Classical.arbitrary D
  refine Nat.eq_zero_of_le_zero ((bitQueryComplexity_le_of_alg
    (constBitQuantumAlgorithm d₀ o₀) (isBitQuery_constBitQuantumAlgorithm d₀ o₀) fun x ↦ ?_).trans
      (numQueries_constBitQuantumAlgorithm d₀ o₀).le)
  rw [prob_constBitQuantumAlgorithm_of_mem d₀ x.val rfl]; linarith

end QuantumQuery

end
