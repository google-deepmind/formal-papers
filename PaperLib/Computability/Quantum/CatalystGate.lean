/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Hadamard-Eigenstate Catalyst and Controlled Gate Enumeration

This module constructs the normalized single-qubit `+1`-eigenstate `catalystQubit` of the Hadamard
gate, implements exact classically-controlled Hadamard, NOT, CNOT, and Toffoli gates over
`{Hadamard, NOT, CNOT, Toffoli}` via Fredkin (`CNOT`–`Toffoli`–`CNOT`) controlled-swap conjugation
(`controlledGateCodes`), and proves polynomial-time enumeration of all well-formed gates on `W`
qubits (`allValidGates`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.catalystQubit`: unit 1-qubit state fixed by the Hadamard gate.
* `PaperLib.Computability.Quantum.fredkinCodes`,
  `PaperLib.Computability.Quantum.controlledGateCodes`: Fredkin controlled-swap and controlled gate
  simulation over `{Hadamard, NOT, CNOT, Toffoli}`.
* `PaperLib.Computability.Quantum.allValidGates`: complete polynomial-size list of well-formed gates
  on `W` qubits.

## Main results

* `PaperLib.Computability.Quantum.norm_catalystQubit`,
  `PaperLib.Computability.Quantum.eval_hadamard_catalystQubit`: `catalystQubit` has unit norm and
  satisfies `H |cat⟩ = |cat⟩`.
* `PaperLib.Computability.Quantum.eval_controlledGateCodes`: exact conditional gate evaluation
  leaving `catalystQubit` unentangled.
* `PaperLib.Computability.Quantum.wellFormed_mem_allValidGates`,
  `PaperLib.Computability.Quantum.computableInPolyTime_allValidGates`: completeness and
  polynomial-time computability of `allValidGates`.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation* (2002), Graduate
  Studies in Mathematics 47, American Mathematical Society, Section 8.3, ISBN 978-0-8218-3229-5.

## Tags

quantum circuits, catalyst state, controlled Hadamard, Fredkin gate, universal quantum simulation
-/
public section
namespace PaperLib.Computability.Quantum
open Finset PaperLib.Computability
open _root_.Computability
/-! ### 0. Self-contained quantum circuit and gate-code foundations -/
namespace CatalystGateModel
/-- State space of an `m`-qubit quantum register. -/
abbrev Qubits (m : ℕ) : Type := EuclideanSpace ℂ (Fin m → Bool)
/-- Computational basis vector `|x⟩` in `EuclideanSpace ℂ ι`. -/
@[expose] noncomputable def ket {ι : Type*} [DecidableEq ι] (x : ι) : EuclideanSpace ℂ ι :=
  EuclideanSpace.single x (1 : ℂ)
theorem ket_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by simp [ket]
theorem sum_smul_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) : ∑ x : ι, ψ.ofLp x • ket x = ψ := by ext y; simp [ket_apply]
/-- Contiguous block embedding `Fin k ↪ Fin m` starting at offset `o`. -/
@[expose] def blockEmb {k m : ℕ} (o : ℕ) (h : o + k ≤ m) : Fin k ↪ Fin m where
  toFun i := ⟨o + i.val, by omega⟩
  inj' i j hij := Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
@[simp] theorem blockEmb_apply_val {k m : ℕ} (o : ℕ) (h : o + k ≤ m) (i : Fin k) :
    (blockEmb o h i).val = o + i.val := rfl
/-- Agreement of two bitstrings outside the image of a wire embedding `emb`. -/
@[expose] def AgreeOff {k m : ℕ} (emb : Fin k ↪ Fin m) (y bg : Fin m → Bool) : Prop :=
  ∀ j : Fin m, (∀ i : Fin k, emb i ≠ j) → y j = bg j
/-- Glue a sub-register bitstring `x` along `emb` onto background bits `bg`. -/
@[expose] noncomputable def glue {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ by classical exact if h : ∃ i : Fin k, emb i = j then x h.choose else bg j
theorem glue_apply_emb {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) (i : Fin k) : glue emb x bg (emb i) = x i := by
  classical
  have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
  simp only [glue, hex, ↓reduceDIte]; exact congrArg x (emb.injective hex.choose_spec)
theorem glue_of_not {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) {j : Fin m} (hj : ∀ i : Fin k, emb i ≠ j) : glue emb x bg j = bg j := by
  classical simp [glue, show ¬ ∃ i : Fin k, emb i = j from fun ⟨i, hi⟩ ↦ hj i hi]
theorem glue_comp {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : glue emb x bg ∘ emb = x := funext fun i ↦ glue_apply_emb emb x bg i
theorem agreeOff_glue {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : AgreeOff emb (glue emb x bg) bg := fun _ hj ↦ glue_of_not emb x bg hj
theorem glue_eq_self_of_agreeOff {k m : ℕ} {emb : Fin k ↪ Fin m} {y bg : Fin m → Bool}
    (ha : AgreeOff emb y bg) : glue emb (y ∘ emb) bg = y := by
  funext j
  by_cases h : ∃ i : Fin k, emb i = j
  · rcases h with ⟨i, rfl⟩; exact glue_apply_emb emb (y ∘ emb) bg i
  · push Not at h; rw [glue_of_not emb _ bg h, ha j h]
theorem sum_agreeOff {k m : ℕ} {M : Type*} [AddCommMonoid M] (emb : Fin k ↪ Fin m)
    (bg : Fin m → Bool) (f : (Fin m → Bool) → M) [DecidablePred (fun y ↦ AgreeOff emb y bg)] :
    (∑ y : Fin m → Bool, if AgreeOff emb y bg then f y else 0) =
      ∑ x : Fin k → Bool, f (glue emb x bg) := by
  classical rw [← sum_filter]
  refine (sum_bij (fun (x : Fin k → Bool) _ ↦ glue emb x bg)
    (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, agreeOff_glue emb x bg⟩)
    (fun _ _ _ _ h ↦ by simpa [glue_comp] using congrArg (· ∘ emb) h)
    (fun y hy ↦ ⟨y ∘ emb, mem_univ _, glue_eq_self_of_agreeOff (mem_filter.mp hy).2⟩)
    (fun _ _ ↦ rfl)).symm
/-- Isometric embedding of `Qubits k` into `Qubits m` along `emb` with background `bg`. -/
@[expose] noncomputable def embedState {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool) :
    Qubits k →ₗᵢ[ℂ] Qubits m := by
  classical exact
    { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hterm (y : Fin m → Bool) : ‖(if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)‖ ^ 2 =
              if AgreeOff emb y bg then ‖ψ.ofLp (y ∘ emb)‖ ^ 2 else 0 := by split_ifs <;> simp
        change (∑ y : Fin m → Bool, ‖(if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)‖ ^ 2) = _
        simp_rw [hterm]; rw [sum_agreeOff emb bg (fun y ↦ ‖ψ.ofLp (y ∘ emb)‖ ^ 2)]
        exact sum_congr rfl fun x _ ↦ by rw [glue_comp] }
theorem embedState_apply {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) (y : Fin m → Bool) [Decidable (AgreeOff emb y bg)] :
    (embedState emb bg ψ).ofLp y = if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0 := by
  classical
  dsimp [embedState]; split_ifs <;> rfl
theorem embedState_ket {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (x : Fin k → Bool) : embedState emb bg (ket x) = ket (glue emb x bg) := by
  classical
  ext y; rw [embedState_apply, ket_apply, ket_apply]
  by_cases ha : AgreeOff emb y bg
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
    by_cases hxy : y ∘ emb = x
    · have hy : y = glue emb x bg := by rw [← hxy, glue_eq_self_of_agreeOff ha]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxy).elim, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
    · have hy : y ≠ glue emb x bg := fun h ↦ hxy (by rw [h, glue_comp])
      rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim, ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    have hy : y ≠ glue emb x bg := fun h ↦ ha (h ▸ agreeOff_glue emb x bg)
    rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
private theorem embedState_eq_sum {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) :
    embedState emb bg ψ = ∑ z : Fin k → Bool, ψ.ofLp z • ket (glue emb z bg) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul, embedState_ket]
/-- Read bit `q` from a register bitstring `x : Fin m → Bool`, defaulting to `false`. -/
@[expose]
def readBit {m : ℕ} (x : Fin m → Bool) (q : ℕ) : Bool := if h : q < m then x ⟨q, h⟩ else false
theorem readBit_of_lt {m : ℕ} (x : Fin m → Bool) {q : ℕ} (hq : q < m) :
    readBit x q = x ⟨q, hq⟩ := by simp [readBit, hq]
theorem readBit_of_le {m : ℕ} (x : Fin m → Bool) {q : ℕ} (hq : m ≤ q) :
    readBit x q = false := by simp [readBit, show ¬ q < m by omega]
private theorem funext_readBit {m : ℕ} {x y : Fin m → Bool}
    (h : ∀ q : ℕ, readBit x q = readBit y q) : x = y := by
  funext i; have := h i.val; rwa [readBit_of_lt x i.isLt, readBit_of_lt y i.isLt] at this
private theorem readBit_glue_of_forall_ne {k m : ℕ} (emb : Fin k ↪ Fin m) (z : Fin k → Bool)
    (bg : Fin m → Bool) {q : ℕ} (h : ∀ j : Fin k, (emb j).val ≠ q) :
    readBit (glue emb z bg) q = readBit bg q := by
  by_cases hqm : q < m
  · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm]
    exact glue_of_not emb z bg fun j hj ↦ h j (congrArg Fin.val hj)
  · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]
/-- Elementary unitary gate on `ar` qubits represented as a linear isometry. -/
abbrev Gate (ar : ℕ) : Type := Qubits ar →ₗᵢ[ℂ] Qubits ar
/-- Single-qubit Hadamard gate. -/
@[expose] noncomputable def Gate.hadamard : Gate 1 where
  toFun ψ := WithLp.toLp 2 fun y ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (ψ.ofLp (fun _ ↦ false) + (if y 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true))
  map_add' ψ₁ ψ₂ := by
    ext y; change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * _ = _
    simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' c ψ := by
    ext y; change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * _ = _
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun f ↦ f 0, invFun := fun b _ ↦ b,
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
    change (∑ i : Fin 1 → Bool, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (ψ.ofLp (fun _ ↦ false) + (if i 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true))‖ ^ 2) = _
    rw [Fintype.sum_equiv e (fun i ↦ ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (fun _ ↦ false) + (if i 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true))‖ ^ 2)
        (fun b ↦ ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp (fun _ ↦ false) + (if b then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true))‖ ^ 2)
        (fun _ ↦ rfl),
      Fintype.sum_equiv e (fun i ↦ ‖ψ.ofLp i‖ ^ 2) (fun b ↦ ‖ψ.ofLp (fun _ ↦ b)‖ ^ 2)
        (fun f ↦ by congr 1; exact congrArg (fun g ↦ ‖ψ.ofLp g‖) (e.left_inv f).symm)]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set a := ψ.ofLp (fun _ ↦ false); set b := ψ.ofLp (fun _ ↦ true)
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have h := parallelogram_law_with_norm (𝕜 := ℂ) a b; nlinarith
    have hsub : a + -b = a - b := (sub_eq_add_neg a b).symm
    rw [hsub]; linarith
private theorem Gate.hadamard_self_inv (ψ : Qubits 1) : Gate.hadamard (Gate.hadamard ψ) = ψ := by
  ext y
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp (fun _ ↦ false) + (if false then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true)) +
        (if y 0 then (-1 : ℂ) else 1) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (ψ.ofLp (fun _ ↦ false) + (if true then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true)))) =
      ψ.ofLp y
  cases hy : y 0
  · have hyf : y = fun _ ↦ false := funext fun i ↦ by fin_cases i; exact hy
    rw [hyf]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    linear_combination (2 * ψ.ofLp (fun _ ↦ false)) * hsq
  · have hyt : y = fun _ ↦ true := funext fun i ↦ by fin_cases i; exact hy
    rw [hyt]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    linear_combination (2 * ψ.ofLp (fun _ ↦ true)) * hsq
/-- Classical permutation gate on `ar` qubits induced by a bijection on basis states. -/
@[expose]
noncomputable def Gate.perm {ar : ℕ} (σ : (Fin ar → Bool) ≃ (Fin ar → Bool)) : Gate ar where
  toFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp (σ.symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv σ.symm (fun y ↦ ‖ψ.ofLp (σ.symm y)‖ ^ 2)
      (fun y ↦ ‖ψ.ofLp y‖ ^ 2) (fun _ ↦ rfl)
private theorem Gate.perm_apply {ar : ℕ} (σ : (Fin ar → Bool) ≃ (Fin ar → Bool))
    (ψ : Qubits ar) (y : Fin ar → Bool) : (Gate.perm σ ψ).ofLp y = ψ.ofLp (σ.symm y) := rfl
private theorem Gate.perm_involutive {ar : ℕ} (σ : (Fin ar → Bool) ≃ (Fin ar → Bool))
    (hinv : Function.Involutive σ) (ψ : Qubits ar) : Gate.perm σ (Gate.perm σ ψ) = ψ := by
  ext y; have hsymm : ∀ z, σ.symm z = σ z := fun z ↦ σ.symm_apply_eq.mpr (hinv z).symm
  rw [Gate.perm_apply, Gate.perm_apply, hsymm, hsymm, hinv y]
/-- Single-qubit NOT (`X`) gate. -/
@[expose] noncomputable def Gate.not : Gate 1 :=
  Gate.perm (Equiv.ofBijective (fun x : Fin 1 → Bool ↦ fun _ ↦ !x 0)
    (Function.Involutive.bijective fun x ↦ funext fun i ↦ by fin_cases i; simp))
/-- Two-qubit CNOT gate (wire `0` controls wire `1`). -/
@[expose] noncomputable def Gate.cnot : Gate 2 :=
  Gate.perm (Equiv.ofBijective (fun x : Fin 2 → Bool ↦ Function.update x 1 (x 1 ^^ x 0))
    (Function.Involutive.bijective fun x ↦ funext fun i ↦ by fin_cases i <;> simp))
/-- Three-qubit Toffoli gate (wires `0, 1` control wire `2`). -/
@[expose] noncomputable def Gate.toffoli : Gate 3 :=
  Gate.perm (Equiv.ofBijective (fun x : Fin 3 → Bool ↦ Function.update x 2 (x 2 ^^ (x 0 && x 1)))
    (Function.Involutive.bijective fun x ↦ funext fun i ↦ by fin_cases i <;> simp))
/-- A gate placed on distinct wires of an `m`-qubit register. -/
structure PlacedGate (m : ℕ) where
  /-- Number of qubits the gate acts on. -/
  arity : ℕ
  /-- The underlying unitary gate. -/
  gate : Gate arity
  /-- Injection selecting the target wires of the register. -/
  wires : Fin arity ↪ Fin m
/-- Relabel the wires of a placed gate along an embedding `emb`. -/
@[expose] def PlacedGate.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (g : PlacedGate n) :
    PlacedGate m :=
  ⟨g.arity, g.gate, g.wires.trans emb⟩
/-- Evaluate a placed gate as a linear isometry on `Qubits m`. -/
@[expose] noncomputable def PlacedGate.eval {m : ℕ} (g : PlacedGate m) :
    Qubits m →ₗᵢ[ℂ] Qubits m where
  toFun ψ := WithLp.toLp 2 fun y ↦
    (g.gate (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y))).ofLp (y ∘ g.wires)
  map_add' ψ₁ ψ₂ := by
    ext y
    change (g.gate ((WithLp.toLp 2 fun z ↦ ψ₁.ofLp (glue g.wires z y)) +
      (WithLp.toLp 2 fun z ↦ ψ₂.ofLp (glue g.wires z y)))).ofLp (y ∘ g.wires) = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext y
    change (g.gate (c • (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y)))).ofLp (y ∘ g.wires) = _
    rw [map_smul]; rfl
  norm_map' ψ := by
    classical
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let compEquiv :
        (Fin m → Bool) ≃ (Fin g.arity → Bool) × ({j : Fin m // ∀ i, g.wires i ≠ j} → Bool) :=
      { toFun := fun y ↦ (y ∘ g.wires, fun j ↦ y j.val), invFun := fun p j ↦
          if h : ∃ i, g.wires i = j then p.1 h.choose else p.2 ⟨j, fun i hi ↦ h ⟨i, hi⟩⟩
        left_inv := fun y ↦ funext fun j ↦ by
          by_cases h : ∃ i, g.wires i = j
          · simp only [h, ↓reduceDIte, Function.comp_apply, h.choose_spec]
          · simp [h]
        right_inv := fun ⟨x, r⟩ ↦ Prod.ext (funext fun i ↦ by
            have h : ∃ i', g.wires i' = g.wires i := ⟨i, rfl⟩
            simp only [Function.comp_apply, h, ↓reduceDIte]
            exact congrArg x (g.wires.injective h.choose_spec))
          (funext fun ⟨j, hj⟩ ↦ by simp [show ¬ ∃ i, g.wires i = j from fun ⟨i, hi⟩ ↦ hj i hi]) }
    have hglue_inv (z x : Fin g.arity → Bool) (r : {j : Fin m // ∀ i, g.wires i ≠ j} → Bool) :
        glue g.wires z (compEquiv.symm (x, r)) = compEquiv.symm (z, r) := by
      funext j
      by_cases h : ∃ i, g.wires i = j
      · rcases h with ⟨i, rfl⟩; rw [glue_apply_emb]
        have h' : ∃ i', g.wires i' = g.wires i := ⟨i, rfl⟩
        dsimp [compEquiv]; simp only [h', ↓reduceDIte]
        exact congrArg z (g.wires.injective h'.choose_spec).symm
      · push Not at h; rw [glue_of_not g.wires _ _ h]
        dsimp [compEquiv]; simp [show ¬ ∃ i, g.wires i = j from fun ⟨i, hi⟩ ↦ h i hi]
    change (∑ y : Fin m → Bool,
      ‖(g.gate (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y))).ofLp (y ∘ g.wires)‖ ^ 2) = _
    rw [Fintype.sum_equiv compEquiv _ (fun p ↦ ‖(g.gate (WithLp.toLp 2 fun z ↦
          ψ.ofLp (compEquiv.symm (z, p.2)))).ofLp p.1‖ ^ 2)
        (fun y ↦ by
          have hy : y = compEquiv.symm (compEquiv y) := (compEquiv.symm_apply_apply y).symm
          have harg : (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y)) =
              (WithLp.toLp 2 fun z ↦ ψ.ofLp (compEquiv.symm (z, (compEquiv y).2))) := by
            ext z; change ψ.ofLp (glue g.wires z y) = ψ.ofLp (compEquiv.symm (z, (compEquiv y).2))
            conv_lhs => rw [hy]
            rw [hglue_inv]
          rw [harg]; rfl),
      Fintype.sum_equiv compEquiv (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
        (fun p ↦ ‖ψ.ofLp (compEquiv.symm p)‖ ^ 2) (fun y ↦ by rw [compEquiv.symm_apply_apply]),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ ↦ ?_
    have hnorm := congrArg (· ^ 2)
      (g.gate.norm_map (WithLp.toLp 2 fun z ↦ ψ.ofLp (compEquiv.symm (z, r))))
    simpa only [EuclideanSpace.norm_sq_eq] using hnorm
private theorem PlacedGate.eval_apply {m : ℕ} (g : PlacedGate m) (ψ : Qubits m)
    (y : Fin m → Bool) :
    (g.eval ψ).ofLp y =
      (g.gate (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y))).ofLp (y ∘ g.wires) := rfl
private theorem PlacedGate.eval_mapWires_embedState {n m : ℕ} (emb : Fin n ↪ Fin m)
    (bg : Fin m → Bool) (g : PlacedGate n) (ψ : Qubits n) :
    (g.mapWires emb).eval (embedState emb bg ψ) = embedState emb bg (g.eval ψ) := by
  classical
  ext y; rw [embedState_apply]
  dsimp only [PlacedGate.eval, PlacedGate.mapWires, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp]
  have hagree_iff (z : Fin g.arity → Bool) :
      AgreeOff emb (glue (g.wires.trans emb) z y) bg ↔ AgreeOff emb y bg := by
    constructor <;> intro ha j hj
    · exact (glue_of_not (g.wires.trans emb) z y fun i ↦ hj (g.wires i)).symm.trans (ha j hj)
    · exact (glue_of_not (g.wires.trans emb) z y fun i ↦ hj (g.wires i)).trans (ha j hj)
  by_cases ha : AgreeOff emb y bg
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
    have hslice :
        (WithLp.toLp 2 fun z ↦ (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y)) =
        (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z (y ∘ emb))) := by
      ext z
      change (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y) =
        ψ.ofLp (glue g.wires z (y ∘ emb))
      rw [embedState_apply, ite_eq_left_iff.mpr fun h ↦ (h ((hagree_iff z).mpr ha)).elim]
      refine congrArg ψ.ofLp (funext fun k ↦ ?_)
      by_cases hk : ∃ i : Fin g.arity, g.wires i = k
      · rcases hk with ⟨i, rfl⟩
        change glue (g.wires.trans emb) z y ((g.wires.trans emb) i) = _
        rw [glue_apply_emb, glue_apply_emb]
      · push Not at hk; change glue (g.wires.trans emb) z y (emb k) = _
        rw [glue_of_not _ _ _ fun i hi ↦ hk i (emb.injective hi), glue_of_not _ _ _ hk]; rfl
    rw [hslice]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    have hzero :
        (WithLp.toLp 2 fun z ↦ (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y)) = 0 := by
      ext z; change (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y) = 0
      rw [embedState_apply, ite_eq_right_iff.mpr fun h ↦ (ha ((hagree_iff z).mp h)).elim]
    rw [hzero, map_zero]; rfl
private theorem PlacedGate.eval_self_inv {m : ℕ} (g : PlacedGate m)
    (hinv : ∀ φ : Qubits g.arity, g.gate (g.gate φ) = φ) (ψ : Qubits m) :
    g.eval (g.eval ψ) = ψ := by
  ext y
  dsimp only [PlacedGate.eval, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  have hinner : ∀ z : Fin g.arity → Bool,
      (WithLp.toLp 2 fun z' ↦ ψ.ofLp (glue g.wires z' (glue g.wires z y))) =
      (WithLp.toLp 2 fun z' ↦ ψ.ofLp (glue g.wires z' y)) := fun z ↦ by
    ext z'; change ψ.ofLp _ = ψ.ofLp _; refine congrArg ψ.ofLp (funext fun j ↦ ?_)
    by_cases h : ∃ i, g.wires i = j
    · rcases h with ⟨i, rfl⟩; rw [glue_apply_emb, glue_apply_emb]
    · push Not at h; rw [glue_of_not g.wires _ _ h, glue_of_not g.wires _ _ h,
        glue_of_not g.wires _ _ h]
  have hvec : (WithLp.toLp 2 fun z ↦
      (g.gate (WithLp.toLp 2 fun z' ↦ ψ.ofLp (glue g.wires z' (glue g.wires z y)))).ofLp
        (glue g.wires z y ∘ g.wires)) =
      g.gate (WithLp.toLp 2 fun z' ↦ ψ.ofLp (glue g.wires z' y)) := by
    ext z; change (g.gate _).ofLp (glue g.wires z y ∘ g.wires) = (g.gate _).ofLp z
    rw [hinner z, glue_comp]
  rw [hvec, hinv]; change ψ.ofLp (glue g.wires (y ∘ g.wires) y) = ψ.ofLp y
  rw [glue_eq_self_of_agreeOff fun _ _ ↦ rfl]
/-- Concrete gate instruction over `{Hadamard, NOT, CNOT, Toffoli}`. -/
abbrev GateCode : Type := Bool × ℕ × List ℕ
/-- Well-formedness of a `GateCode` on `m` qubits. -/
@[expose] def WellFormed (m : ℕ) : GateCode → Prop
  | (true, t, cs) => t < m ∧ cs = []
  | (false, t, cs) => cs.length ≤ 2 ∧ (t :: cs).Nodup ∧ ∀ i ∈ t :: cs, i < m
/-- Convert a `GateCode` to a `PlacedGate m` when well formed. -/
@[expose] noncomputable def toPlacedGate? (m : ℕ) : GateCode → Option (PlacedGate m)
  | (true, t, []) => if ht : t < m then
      some ⟨1, Gate.hadamard, ⟨![⟨t, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩ else none
  | (true, _, _ :: _) => none
  | (false, t, []) => if ht : t < m then
      some ⟨1, Gate.not, ⟨![⟨t, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩ else none
  | (false, t, [c]) => if h : c < m ∧ t < m ∧ c ≠ t then
      some ⟨2, Gate.cnot, ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, h.2.2, h.2.2.symm]⟩⟩ else none
  | (false, t, [c₁, c₂]) => if h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      some ⟨3, Gate.toffoli, ⟨![⟨c₁, h.1⟩, ⟨c₂, h.2.1⟩, ⟨t, h.2.2.1⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, h.2.2.2.1, h.2.2.2.1.symm,
          h.2.2.2.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.2.symm]⟩⟩ else none
  | (false, _, _ :: _ :: _ :: _) => none
/-- Quantum circuit as a list of placed gates on `m` qubits. -/
abbrev Circuit (m : ℕ) : Type := List (PlacedGate m)
/-- Compile a list of gate codes into a circuit on `m` qubits. -/
@[expose] noncomputable def Circuit.ofCodes (m : ℕ) (gs : List GateCode) : Circuit m :=
  gs.filterMap (toPlacedGate? m)
theorem Circuit.ofCodes_append (m : ℕ) (gs₁ gs₂ : List GateCode) :
    Circuit.ofCodes m (gs₁ ++ gs₂) = Circuit.ofCodes m gs₁ ++ Circuit.ofCodes m gs₂ :=
  List.filterMap_append
/-- Relabel all wire indices in a circuit along `emb`. -/
@[expose] def Circuit.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (C : Circuit n) : Circuit m :=
  C.map (PlacedGate.mapWires emb)
/-- Evaluate a quantum circuit as a linear isometry on `Qubits m`. -/
@[expose] noncomputable def Circuit.eval {m : ℕ} : Circuit m → (Qubits m →ₗᵢ[ℂ] Qubits m)
  | [] => LinearIsometry.id
  | g :: gs => (Circuit.eval gs).comp g.eval
theorem Circuit.eval_append {m : ℕ} (C₁ C₂ : Circuit m) (ψ : Qubits m) :
    Circuit.eval (C₁ ++ C₂) ψ = Circuit.eval C₂ (Circuit.eval C₁ ψ) := by
  induction C₁ generalizing ψ with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, Circuit.eval, LinearIsometry.coe_comp,
      Function.comp_apply]; exact ih (g.eval ψ)
private theorem Circuit.eval_mapWires_embedState {n m : ℕ} (emb : Fin n ↪ Fin m)
    (bg : Fin m → Bool) (C : Circuit n) (ψ : Qubits n) :
    Circuit.eval (C.mapWires emb) (embedState emb bg ψ) = embedState emb bg (Circuit.eval C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circuit.mapWires, List.map_cons, Circuit.eval, LinearIsometry.coe_comp,
      Function.comp_apply, PlacedGate.eval_mapWires_embedState]; exact ih (g.eval ψ)
private theorem eval_toPlacedGate?_self_inv {m : ℕ} {code : GateCode} {g : PlacedGate m}
    (hg : toPlacedGate? m code = some g) (ψ : Qubits m) : g.eval (g.eval ψ) = ψ := by
  match code with
  | (true, t, []) =>
    simp only [toPlacedGate?] at hg; split_ifs at hg; cases hg
    exact PlacedGate.eval_self_inv _ Gate.hadamard_self_inv ψ
  | (true, _, _ :: _) => simp [toPlacedGate?] at hg
  | (false, t, []) =>
    simp only [toPlacedGate?] at hg; split_ifs at hg; cases hg
    exact PlacedGate.eval_self_inv _ (Gate.perm_involutive _ fun x ↦ funext fun i ↦ by
      fin_cases i; simp) ψ
  | (false, t, [c]) =>
    simp only [toPlacedGate?] at hg; split_ifs at hg; cases hg
    exact PlacedGate.eval_self_inv _ (Gate.perm_involutive _ fun x ↦ funext fun i ↦ by
      fin_cases i <;> simp) ψ
  | (false, t, [c₁, c₂]) =>
    simp only [toPlacedGate?] at hg; split_ifs at hg; cases hg
    exact PlacedGate.eval_self_inv _ (Gate.perm_involutive _ fun x ↦ funext fun i ↦ by
      fin_cases i <;> simp) ψ
  | (false, _, _ :: _ :: _ :: _) => simp [toPlacedGate?] at hg
private theorem Circuit.eval_ofCodes_reverse {m : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, WellFormed m g) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m gs.reverse) (Circuit.eval (Circuit.ofCodes m gs) ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons c cs ih =>
    have hsome : ∃ g, toPlacedGate? m c = some g := by
      have hc := hwf c List.mem_cons_self
      match c, hc with
      | (true, t, []), h => exact ⟨_, by rw [toPlacedGate?, dite_eq_left_of_eq_true (eq_true h.1)]⟩
      | (true, _, _ :: _), h => exact absurd h.2 (List.cons_ne_nil _ _)
      | (false, t, []), h =>
        exact ⟨_, by rw [toPlacedGate?, dite_eq_left_of_eq_true (eq_true (h.2.2 t (by simp)))]⟩
      | (false, t, [c₀]), h =>
        have hcond : c₀ < m ∧ t < m ∧ c₀ ≠ t :=
          ⟨h.2.2 c₀ (by simp), h.2.2 t (by simp), Ne.symm (by simpa using h.2.1)⟩
        exact ⟨_, by rw [toPlacedGate?, dite_eq_left_of_eq_true (eq_true hcond)]⟩
      | (false, t, [c₁, c₂]), h =>
        have hnd := h.2.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true, not_false_eq_true] at hnd
        have hcond : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
          ⟨h.2.2 c₁ (by simp), h.2.2 c₂ (by simp), h.2.2 t (by simp), hnd.2,
            fun h' ↦ hnd.1 (Or.inl h'.symm), fun h' ↦ hnd.1 (Or.inr h'.symm)⟩
        exact ⟨_, by rw [toPlacedGate?, dite_eq_left_of_eq_true (eq_true hcond)]⟩
      | (false, _, _ :: _ :: _ :: _), h => exact absurd h.1 (by simp)
    obtain ⟨g, hg⟩ := hsome
    rw [List.reverse_cons, Circuit.ofCodes_append, Circuit.eval_append]
    have hcons : Circuit.ofCodes m (c :: cs) = g :: Circuit.ofCodes m cs := by
      simp [Circuit.ofCodes, hg]
    have hsing : Circuit.ofCodes m [c] = [g] := by simp [Circuit.ofCodes, hg]
    simp only [hcons, hsing, Circuit.eval, LinearIsometry.coe_comp, LinearIsometry.coe_id,
      Function.comp_apply, id_eq]
    rw [ih (fun g' hg' ↦ hwf g' (List.mem_cons_of_mem _ hg')) (g.eval ψ)]
    exact eval_toPlacedGate?_self_inv hg ψ
/-- Predicate that a gate list consists purely of well-formed classical gates. -/
@[expose]
def IsClassical (m : ℕ) (gs : List GateCode) : Prop := ∀ g ∈ gs, g.1 = false ∧ WellFormed m g
/-- Single classical gate transition on a basis bitstring `x : Fin m → Bool`. -/
@[expose]
def classicalStep {m : ℕ} (g : GateCode) (x : Fin m → Bool) : Fin m → Bool := if ht : g.2.1 < m then
    Function.update x ⟨g.2.1, ht⟩ (x ⟨g.2.1, ht⟩ ^^ g.2.2.all (readBit x)) else x
/-- Run a list of classical gates sequentially on a basis bitstring. -/
@[expose] def classicalRun {m : ℕ} : List GateCode → (Fin m → Bool) → (Fin m → Bool)
  | [], x => x
  | g :: gs, x => classicalRun gs (classicalStep g x)
theorem classicalRun_nil {m : ℕ} (x : Fin m → Bool) : classicalRun [] x = x := rfl
theorem classicalRun_cons {m : ℕ} (g : GateCode) (gs : List GateCode) (x : Fin m → Bool) :
    classicalRun (g :: gs) x = classicalRun gs (classicalStep g x) := rfl
theorem readBit_classicalStep {m : ℕ} (g : GateCode) (x : Fin m → Bool) (q : ℕ) :
    readBit (classicalStep g x) q =
      (readBit x q ^^ (decide (q = g.2.1 ∧ g.2.1 < m) && g.2.2.all (readBit x))) := by
  by_cases ht : g.2.1 < m
  · simp only [classicalStep, ht, ↓reduceDIte, and_true]
    by_cases hqt : q = g.2.1
    · subst hqt; simp [readBit_of_lt _ ht]
    · simp only [hqt, decide_false, Bool.false_and, Bool.xor_false]
      by_cases hqm : q < m
      · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm,
          Function.update_of_ne (fun h ↦ hqt (congrArg Fin.val h))]
      · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]
  · simp [classicalStep, ht]
private theorem eval_perm_placed_ket {m ar : ℕ} (σ : (Fin ar → Bool) ≃ (Fin ar → Bool))
    (hinv : Function.Involutive σ) (A : Fin ar ↪ Fin m) (x : Fin m → Bool) :
    (⟨ar, Gate.perm σ, A⟩ : PlacedGate m).eval (ket x) = ket (glue A (σ (x ∘ A)) x) := by
  have hsymm : ∀ z, σ.symm z = σ z := fun z ↦ σ.symm_apply_eq.mpr (hinv z).symm
  ext y
  rw [PlacedGate.eval_apply, Gate.perm_apply]
  change (ket x).ofLp (glue A (σ.symm (y ∘ A)) y) = (ket (glue A (σ (x ∘ A)) x)).ofLp y
  rw [ket_apply, ket_apply, hsymm]
  have hiff : glue A (σ (y ∘ A)) y = x ↔ y = glue A (σ (x ∘ A)) x := by
    constructor <;> (rintro rfl; funext j; by_cases h : ∃ i, A i = j)
    · rcases h with ⟨i, rfl⟩; rw [glue_apply_emb, glue_comp, hinv (y ∘ A)]; rfl
    · push Not at h; rw [glue_of_not A _ _ h, glue_of_not A _ _ h]
    · rcases h with ⟨i, rfl⟩; rw [glue_apply_emb, glue_comp, hinv (x ∘ A)]; rfl
    · push Not at h; rw [glue_of_not A _ _ h, glue_of_not A _ _ h]
  by_cases h : y = glue A (σ (x ∘ A)) x
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mpr h)).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  · rw [ite_eq_right_iff.mpr fun hp ↦ (h (hiff.mp hp)).elim,
      ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
private theorem eval_classical_gate_ket {m : ℕ} {g : GateCode} (h0 : g.1 = false)
    (hwf : WellFormed m g) (x : Fin m → Bool) :
    Circuit.eval (Circuit.ofCodes m [g]) (ket x) = ket (classicalStep g x) := by
  match g, h0, hwf with
  | (false, t, []), _, hwf =>
    have ht : t < m := hwf.2.2 t (by simp)
    have hof : Circuit.ofCodes m [(false, t, [])] =
        [⟨1, Gate.not, ⟨![⟨t, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩] := by
      simp [Circuit.ofCodes, toPlacedGate?, ht]
    rw [hof, Circuit.eval, LinearIsometry.coe_comp, Function.comp_apply, Gate.not,
      eval_perm_placed_ket _ (fun z ↦ funext fun i ↦ by fin_cases i; simp)]
    change ket _ = ket _; congr 1; funext j
    simp only [classicalStep, ht, ↓reduceDIte, List.all_nil, Bool.xor_true]
    by_cases hjt : j = ⟨t, ht⟩
    · subst hjt; rw [Function.update_self]; exact glue_apply_emb ⟨![⟨t, ht⟩], _⟩ _ x 0
    · rw [Function.update_of_ne hjt]; exact glue_of_not ⟨![⟨t, ht⟩], _⟩ _ x fun i hi ↦ by
        rw [Subsingleton.elim i 0] at hi; exact hjt hi.symm
  | (false, t, [c]), _, hwf =>
    have ht : t < m := hwf.2.2 t (by simp); have hc : c < m := hwf.2.2 c (by simp)
    have hct : c ≠ t := Ne.symm (by simpa using hwf.2.1)
    have hcond : c < m ∧ t < m ∧ c ≠ t := ⟨hc, ht, hct⟩
    let A : Fin 2 ↪ Fin m := ⟨![⟨c, hc⟩, ⟨t, ht⟩], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, hct.symm]⟩
    have hof : Circuit.ofCodes m [(false, t, [c])] = [⟨2, Gate.cnot, A⟩] := by
      simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, toPlacedGate?,
        dite_eq_left_of_eq_true (eq_true hcond)]; rfl
    rw [hof, Circuit.eval, LinearIsometry.coe_comp, Function.comp_apply, Gate.cnot,
      eval_perm_placed_ket _ (fun z ↦ funext fun i ↦ by fin_cases i <;> simp)]
    change ket _ = ket _; congr 1; funext j
    simp only [classicalStep, ht, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true,
      readBit_of_lt _ hc]
    by_cases hjt : j = ⟨t, ht⟩
    · subst hjt; rw [Function.update_self]
      have hA1 : A 1 = ⟨t, ht⟩ := rfl
      rw [← hA1, glue_apply_emb]; rfl
    · rw [Function.update_of_ne hjt]
      by_cases hjc : j = ⟨c, hc⟩
      · subst hjc; have hA0 : A 0 = ⟨c, hc⟩ := rfl; rw [← hA0, glue_apply_emb]; rfl
      · exact glue_of_not A _ x fun i hi ↦ by
          fin_cases i
          · exact hjc hi.symm
          · exact hjt hi.symm
  | (false, t, [c₁, c₂]), _, hwf =>
    have ht : t < m := hwf.2.2 t (by simp); have hc₁ : c₁ < m := hwf.2.2 c₁ (by simp)
    have hc₂ : c₂ < m := hwf.2.2 c₂ (by simp)
    have hnd := hwf.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hcond : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
      ⟨hc₁, hc₂, ht, hnd.2, fun h ↦ hnd.1 (Or.inl h.symm), fun h ↦ hnd.1 (Or.inr h.symm)⟩
    let A : Fin 3 ↪ Fin m := ⟨![⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨t, ht⟩], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, hcond.2.2.2.1, hcond.2.2.2.1.symm,
        hcond.2.2.2.2.1, hcond.2.2.2.2.1.symm, hcond.2.2.2.2.2, hcond.2.2.2.2.2.symm]⟩
    have hof : Circuit.ofCodes m [(false, t, [c₁, c₂])] = [⟨3, Gate.toffoli, A⟩] := by
      simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, toPlacedGate?,
        dite_eq_left_of_eq_true (eq_true hcond)]; rfl
    rw [hof, Circuit.eval, LinearIsometry.coe_comp, Function.comp_apply, Gate.toffoli,
      eval_perm_placed_ket _ (fun z ↦ funext fun i ↦ by fin_cases i <;> simp)]
    change ket _ = ket _; congr 1; funext j
    simp only [classicalStep, ht, ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true,
      readBit_of_lt _ hc₁, readBit_of_lt _ hc₂]
    by_cases hjt : j = ⟨t, ht⟩
    · subst hjt; rw [Function.update_self]
      have hA2 : A 2 = ⟨t, ht⟩ := rfl; rw [← hA2, glue_apply_emb]; rfl
    · rw [Function.update_of_ne hjt]
      by_cases hjc1 : j = ⟨c₁, hc₁⟩
      · subst hjc1; have hA0 : A 0 = ⟨c₁, hc₁⟩ := rfl; rw [← hA0, glue_apply_emb]; rfl
      · by_cases hjc2 : j = ⟨c₂, hc₂⟩
        · subst hjc2; have hA1 : A 1 = ⟨c₂, hc₂⟩ := rfl; rw [← hA1, glue_apply_emb]; rfl
        · exact glue_of_not A _ x fun i hi ↦ by
            fin_cases i
            · exact hjc1 hi.symm
            · exact hjc2 hi.symm
            · exact hjt hi.symm
  | (false, _, _ :: _ :: _ :: _), _, hwf => exact absurd hwf.1 (by simp)
theorem Circuit.eval_ofCodes_ket {m : ℕ} {gs : List GateCode} (hcl : IsClassical m gs)
    (x : Fin m → Bool) :
    Circuit.eval (Circuit.ofCodes m gs) (ket x) = ket (classicalRun gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have h1 := hcl g List.mem_cons_self
    have h2 : IsClassical m gs := fun g' hg' ↦ hcl g' (List.mem_cons_of_mem _ hg')
    rw [classicalRun_cons, show g :: gs = [g] ++ gs from rfl, Circuit.ofCodes_append,
      Circuit.eval_append, eval_classical_gate_ket h1.1 h1.2, ih h2]
/-- Injective binary encoding of a `GateCode` via `CslibBridge` prefix-free embeddings. -/
@[expose] def encGateCode : GateCode ↪ List Bool :=
  encPair encBool (encPair encUnary (encList encUnary))
theorem encList_eq_flatMap {α : Type} (e : α ↪ List Bool) (xs : List α) :
    encList e xs = xs.flatMap fun x ↦ frameBits (e x) := by
  induction xs with
  | nil => exact encList_nil e
  | cons x xs ih => rw [encList_cons, List.flatMap_cons, ih]
theorem encGateCode_apply (b : Bool) (t : ℕ) (cs : List ℕ) :
    encGateCode (b, t, cs) = frameBits [b] ++ (frameBits (encUnary t) ++ encList encUnary cs) := by
  simp only [encGateCode, encPair_apply]; rfl
private theorem poly_frameBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ frameBits (f x)) := by
  let enc := encodeProdList ea unaryUnit
  let hbody : ComputableInPolyTime enc id (fun p : α × ℕ ↦ [true, (f p.1).getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const enc encodeBool true) (polyTime_list_cons
        (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hf)
          (computableInPolyTime_snd ea unaryUnit))
        (computableInPolyTime_const enc id []))
  have hfm := (hf.comp (computableInPolyTime_length
    (id : List Bool → List Bool))).build_flatMap_bool hbody
  refine (polyTime_list_append hfm (computableInPolyTime_const ea id [false])).of_eq fun x ↦ ?_
  have hflat : ∀ w : List Bool, (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap (fun b ↦ [true, b]) := fun w ↦ by
    induction w with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]; simpa using congrArg ([true, b] ++ ·) ih
  change (List.range (f x).length).flatMap (fun i ↦ [true, (f x).getD i false]) ++ [false] =
    frameBits (f x)
  rw [hflat, frameBits]
private theorem poly_encUnaryBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea id (fun x ↦ encUnary (f x)) :=
  (polyTime_list_replicate hf (computableInPolyTime_const ea encodeBool true)).of_eq fun _ ↦ rfl
private theorem poly_encGateCode {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft : α → ℕ} {fcs : α → List Bool}
    (hfb : ComputableInPolyTime ea encodeBool fb)
    (hft : ComputableInPolyTime ea unaryUnit ft)
    (hfcs : ComputableInPolyTime ea id fcs) :
    ComputableInPolyTime ea id
      (fun x ↦ frameBits [fb x] ++ (frameBits (encUnary (ft x)) ++ fcs x)) :=
  polyTime_list_append
    (poly_frameBits (polyTime_list_cons hfb (computableInPolyTime_const ea id [])))
    (polyTime_list_append (poly_frameBits (poly_encUnaryBits hft)) hfcs)
private theorem unaryTokens_count_false (cs : List ℕ) :
    let s := cs.flatMap fun d ↦ List.replicate d true ++ [false]
    ((List.range s.length).filter fun i ↦ !s.getD i false).length = cs.length := by
  dsimp only; rw [← List.countP_eq_length_filter]
  induction cs with
  | nil => rfl
  | cons d cs ih =>
    set blk := List.replicate d true ++ [false]
    set tail := cs.flatMap fun d ↦ List.replicate d true ++ [false]
    have hblen : blk.length = d + 1 := by simp [blk]
    rw [List.flatMap_cons, List.length_append, List.range_add, List.countP_append,
      List.countP_map, List.length_cons]
    have hgetL : ∀ i < d, (blk ++ tail).getD i false = true := fun i hi ↦ by
      simp [blk, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i < (List.replicate d true).length by simpa), hi]
    have hgetD : (blk ++ tail).getD d false = false := by simp [blk, List.getD_eq_getElem?_getD]
    have hgetR : ∀ k, (blk ++ tail).getD (blk.length + k) false = tail.getD k false := fun k ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have h1 : (List.range blk.length).countP (fun i ↦ !(blk ++ tail).getD i false) = 1 := by
      rw [hblen, List.range_succ, List.countP_append, List.countP_singleton, hgetD]
      have h0 : (List.range d).countP (fun i ↦ !(blk ++ tail).getD i false) = 0 := by
        rw [List.countP_eq_zero]; intro i hi; rw [hgetL i (List.mem_range.mp hi)]; decide
      rw [h0]; rfl
    have h2 : (List.range tail.length).countP
        ((fun i ↦ !(blk ++ tail).getD i false) ∘ (blk.length + ·)) = cs.length := by
      rw [← ih]; refine List.countP_congr fun i _ ↦ ?_; dsimp only [Function.comp_apply]; rw [hgetR]
    rw [h1, h2]; omega
private theorem unaryTokens_getD (cs : List ℕ) (r : ℕ) :
    let s := cs.flatMap fun d ↦ List.replicate d true ++ [false]
    ((List.range s.length).filter fun i ↦ s.getD i false &&
      decide (((List.range i).filter fun j ↦ !s.getD j false).length = r)).length =
      cs.getD r 0 := by
  dsimp only
  simp_rw [← List.countP_eq_length_filter]
  induction cs generalizing r with
  | nil => simp
  | cons d cs ih =>
    set blk := List.replicate d true ++ [false]
    set tail := cs.flatMap fun d ↦ List.replicate d true ++ [false]
    have hblen : blk.length = d + 1 := by simp [blk]
    rw [List.flatMap_cons, List.length_append, List.range_add, List.countP_append, List.countP_map]
    have hgetL : ∀ i < d, (blk ++ tail).getD i false = true := fun i hi ↦ by
      simp [blk, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i < (List.replicate d true).length by simpa), hi]
    have hgetD : (blk ++ tail).getD d false = false := by simp [blk, List.getD_eq_getElem?_getD]
    have hgetR : ∀ k, (blk ++ tail).getD (blk.length + k) false = tail.getD k false := fun k ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hcnt_lt : ∀ i ≤ d, (List.range i).countP (fun j ↦ !(blk ++ tail).getD j false) = 0 := by
      intro i hi; rw [List.countP_eq_zero]; intro j hj
      rw [hgetL j (by have := List.mem_range.mp hj; omega)]; decide
    have hcnt_tail : ∀ k, (List.range (blk.length + k)).countP
        (fun j ↦ !(blk ++ tail).getD j false) =
        1 + (List.range k).countP (fun j ↦ !tail.getD j false) := by
      intro k
      rw [List.range_add, List.countP_append, List.countP_map, hblen, List.range_succ,
        List.countP_append, List.countP_singleton, hcnt_lt d le_rfl, hgetD]
      simp only [Bool.not_false, ↓reduceIte, zero_add]; congr 1
      refine List.countP_congr fun j _ ↦ ?_
      dsimp only [Function.comp_apply]; rw [← hblen, hgetR]
    cases r with
    | zero =>
      have hL : (List.range blk.length).countP (fun i ↦ (blk ++ tail).getD i false &&
            decide ((List.range i).countP (fun j ↦ !(blk ++ tail).getD j false) = 0)) = d := by
        rw [hblen, List.range_succ, List.countP_append, List.countP_singleton, hgetD]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hall : ∀ i ∈ List.range d, ((blk ++ tail).getD i false &&
            decide ((List.range i).countP (fun j ↦ !(blk ++ tail).getD j false) = 0)) = true := by
          intro i hi; have hi' : i < d := List.mem_range.mp hi
          rw [hgetL i hi', hcnt_lt i (Nat.le_of_lt hi')]; rfl
        rw [List.countP_eq_length.mpr hall, List.length_range]
      have hR : (List.range tail.length).countP ((fun i ↦ (blk ++ tail).getD i false &&
            decide ((List.range i).countP (fun j ↦ !(blk ++ tail).getD j false) = 0)) ∘
          (blk.length + ·)) = 0 := by
        rw [List.countP_eq_zero]; intro k _
        dsimp only [Function.comp_apply]; rw [hcnt_tail k]; simp
      rw [hL, hR]; simp
    | succ r =>
      have hL : (List.range blk.length).countP (fun i ↦ (blk ++ tail).getD i false &&
            decide ((List.range i).countP (fun j ↦ !(blk ++ tail).getD j false) = r + 1)) = 0 := by
        rw [List.countP_eq_zero]; intro i hi
        rw [hcnt_lt i (by have := List.mem_range.mp hi; omega)]; simp
      have hR : (List.range tail.length).countP ((fun i ↦ (blk ++ tail).getD i false &&
            decide ((List.range i).countP (fun j ↦ !(blk ++ tail).getD j false) = r + 1)) ∘
          (blk.length + ·)) = cs.getD r 0 := by
        rw [← ih r]; refine List.countP_congr fun k _ ↦ ?_
        dsimp only [Function.comp_apply]; rw [hgetR k, hcnt_tail k]
        have hiff : (1 + (List.range k).countP (fun j ↦ !tail.getD j false) = r + 1) ↔
            ((List.range k).countP (fun j ↦ !tail.getD j false) = r) := by omega
        simp only [hiff]
      rw [hL, hR, zero_add]; rfl
private theorem poly_list_length_getD {γ : Type} {enc : γ ↪ List Bool} {g : γ → GateCode}
    (hg : MultiTapePolyTime g enc encGateCode) :
    ComputableInPolyTime enc encodeBool (fun c ↦ (g c).1) ∧
    ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.1) ∧
    ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.2.length) ∧
    ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.2.headD 0) ∧
    ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.2.getD 1 0) := by
  let eTok : List ℕ → List Bool := fun xs ↦ xs.flatMap fun d ↦ List.replicate d true ++ [false]
  have hTokInst : HasCslibEncoding eTok (encList encUnary) :=
    HasCslibEncoding.of_unaryTokenList fun _ ↦ rfl
  have hgPair : ComputableInPolyTime enc
      (encodeProdList encodeBool (encodeProdList unaryUnit eTok)) g :=
    hg.comp (instHasCslibEncodingProd (ha := instHasCslibEncodingBool)
      (hb := instHasCslibEncodingProd (ha := instHasCslibEncodingUnary) (hb := hTokInst))).of_cslib
  have hb : ComputableInPolyTime enc encodeBool (fun c ↦ (g c).1) :=
    hgPair.comp (computableInPolyTime_fst _ _)
  have h2 := hgPair.comp (computableInPolyTime_snd _ _)
  have ht : ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.1) :=
    h2.comp (computableInPolyTime_fst _ _)
  have htok : ComputableInPolyTime enc id (fun c ↦ eTok (g c).2.2) :=
    computableInPolyTime_of_encode_eq (h2.comp (computableInPolyTime_snd _ _)) (fun _ ↦ rfl)
  have hslen := htok.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let enc1 := encodeProdList enc unaryUnit
  have hlen : ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.2.length) := by
    have hpred : ComputableInPolyTime enc1 encodeBool
        (fun p : γ × ℕ ↦ !(eTok (g p.1).2.2).getD p.2 false) :=
      (polyTime_list_getD ((computableInPolyTime_fst _ _).comp htok)
        (computableInPolyTime_snd _ _)).not
    exact (hslen.count_lt hpred).of_eq fun c ↦ unaryTokens_count_false (g c).2.2
  have hgetR (r : ℕ) : ComputableInPolyTime enc unaryUnit (fun c ↦ (g c).2.2.getD r 0) := by
    let enc2 := encodeProdList enc1 unaryUnit
    have hpred2 : ComputableInPolyTime enc2 encodeBool
        (fun q : (γ × ℕ) × ℕ ↦ !(eTok (g q.1.1).2.2).getD q.2 false) :=
      (polyTime_list_getD (((computableInPolyTime_fst _ _).comp
        (computableInPolyTime_fst _ _)).comp htok) (computableInPolyTime_snd _ _)).not
    have hcnt := (computableInPolyTime_snd enc unaryUnit).count_lt hpred2
    have hpred1 : ComputableInPolyTime enc1 encodeBool
        (fun p : γ × ℕ ↦ (eTok (g p.1).2.2).getD p.2 false &&
          decide (((List.range p.2).filter fun j ↦ !(eTok (g p.1).2.2).getD j false).length = r)) :=
      (polyTime_list_getD ((computableInPolyTime_fst _ _).comp htok)
        (computableInPolyTime_snd _ _)).and
        (polyTime_eq hcnt (computableInPolyTime_const enc1 unaryUnit r))
    exact (hslen.count_lt hpred1).of_eq fun c ↦ unaryTokens_getD (g c).2.2 r
  refine ⟨hb, ht, hlen, (hgetR 0).of_eq fun c ↦ ?_, hgetR 1⟩
  cases (g c).2.2 <;> rfl
end CatalystGateModel
open CatalystGateModel

/-! ### 1. Hadamard-eigenstate catalyst, Fredkin controlled gates, and gate enumeration -/
/-- Unnormalized `+1`-eigenvector `|0⟩ + H |0⟩` of the single-qubit Hadamard gate. -/
private noncomputable def rawCatalyst : Qubits 1 := ket (fun _ ↦ false) +
    Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ false))
private lemma rawCatalyst_ne_zero : rawCatalyst ≠ 0 := by
  intro h
  have h0 : rawCatalyst.ofLp (fun _ ↦ false) = 0 := by rw [h]; rfl
  have hof : Circuit.ofCodes 1 [(true, 0, [])] =
      [⟨1, Gate.hadamard, ⟨![0], fun i j _ ↦ Subsingleton.elim i j⟩⟩] := by
    simp [Circuit.ofCodes, toPlacedGate?]
  have hval : (Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ false))).ofLp
      (fun _ ↦ false) = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [hof]
    dsimp only [Circuit.eval, PlacedGate.eval, Gate.hadamard, LinearIsometry.coe_comp,
      LinearIsometry.coe_id, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply, id_eq, WithLp.ofLp_toLp]
    have hg0 : glue (⟨![0], fun i j _ ↦ Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1)
        (fun _ ↦ false) (fun _ ↦ false) = fun _ ↦ false :=
      funext fun i ↦ by fin_cases i; exact glue_apply_emb _ _ _ 0
    have hg1 : glue (⟨![0], fun i j _ ↦ Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1)
        (fun _ ↦ true) (fun _ ↦ false) = fun _ ↦ true :=
      funext fun i ↦ by fin_cases i; exact glue_apply_emb _ _ _ 0
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
      intro heq; have := congrFun heq 0; simp at this
    rw [hg0, hg1, ket_apply, ket_apply, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim,
      ite_eq_right_iff.mpr fun hp ↦ (hne hp).elim]; simp
  have h10 : (1 : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ = 0 := by simpa [rawCatalyst, ket_apply, hval] using h0
  have h0' : ((1 + (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 0 := by push_cast; exact h10
  have hreal : (1 : ℝ) + (Real.sqrt 2)⁻¹ = 0 := Complex.ofReal_eq_zero.mp h0'
  have : 0 < (Real.sqrt 2)⁻¹ := by positivity
  linarith
/-- Normalized single-qubit **catalyst state** `(|0⟩ + H |0⟩) / ‖|0⟩ + H |0⟩‖` on `Qubits 1`. -/
noncomputable def catalystQubit : Qubits 1 := ((‖rawCatalyst‖⁻¹ : ℝ) : ℂ) • rawCatalyst
/-- `catalystQubit` has unit norm. -/
@[simp]
theorem norm_catalystQubit : ‖catalystQubit‖ = 1 := by
  have hne : ‖rawCatalyst‖ ≠ 0 := norm_ne_zero_iff.mpr rawCatalyst_ne_zero
  rw [catalystQubit, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ hne]
/-- `catalystQubit` is fixed by the single-qubit Hadamard gate (`H |cat⟩ = |cat⟩`). -/
@[simp]
theorem eval_hadamard_catalystQubit :
    Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) catalystQubit = catalystQubit := by
  have hwf : ∀ g ∈ ([(true, 0, [])] : List GateCode), WellFormed 1 g := by simp [WellFormed]
  have hinv := Circuit.eval_ofCodes_reverse hwf (ket (fun _ ↦ false))
  simp only [List.reverse_singleton] at hinv
  rw [catalystQubit, map_smul, rawCatalyst, map_add, hinv, add_comm]
/-- 3-gate Fredkin (`CNOT`–`Toffoli`–`CNOT`) controlled-swap of `t` and `cat` controlled by `ctrl`.
-/
@[expose] def fredkinCodes (ctrl t cat : ℕ) : List GateCode :=
  [(false, t, [cat]), (false, cat, [ctrl, t]), (false, t, [cat])]
/-- Controlled simulation of any gate `g` using classical control wire `ctrl`, clean `0`-scratch
wire `andWire`, and `catalystQubit` wire `catWire`. -/
@[expose] def controlledGateCodes (ctrl andWire catWire : ℕ) : GateCode → List GateCode
  | (true, t, _) =>
    fredkinCodes ctrl t catWire ++ [(true, catWire, [])] ++ fredkinCodes ctrl t catWire
  | (false, t, []) => [(false, t, [ctrl])]
  | (false, t, [c]) => [(false, t, [ctrl, c])]
  | (false, t, [c₁, c₂]) =>
    [(false, andWire, [c₁, c₂]), (false, t, [ctrl, andWire]), (false, andWire, [c₁, c₂])]
  | (false, _, _) => []
/-- Controlled-simulation property `wellFormed_controlledGateCodes`. -/
theorem wellFormed_controlledGateCodes {W Wtot ctrl andWire catWire : ℕ}
    (hW : W ≤ ctrl) (hctrl : ctrl < andWire) (hand : andWire < catWire) (hcat : catWire < Wtot)
    {g : GateCode} (hg : WellFormed W g) :
    ∀ c ∈ controlledGateCodes ctrl andWire catWire g, WellFormed Wtot c := by
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < W := hg.1; intro c hc
    simp only [controlledGateCodes, fredkinCodes, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl) <;> simp [WellFormed] <;> omega
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W := hg.2.2 t (by simp)
    intro c hc; rw [controlledGateCodes, List.mem_singleton] at hc; subst hc
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  | (false, t, [c₀]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp); have hc₀ : c₀ < W := hlt c₀ (by simp)
    have hct : c₀ ≠ t := by simp at hnd; omega
    intro c hc; rw [controlledGateCodes, List.mem_singleton] at hc; subst hc
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp); have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true] at hnd
    intro c hc; simp only [controlledGateCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by simp, by simp; omega, by simp; omega⟩
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
/-- Controlled-simulation property `eval_controlledGateCodes`. -/
theorem eval_controlledGateCodes {W Wtot ctrl andWire catWire : ℕ}
    (hW : W ≤ ctrl) (hctrl : ctrl < andWire) (hand : andWire < catWire) (hcat : catWire < Wtot)
    {g : GateCode} (hg : WellFormed W g) (aux : Fin Wtot → Bool)
    (hand_zero : aux ⟨andWire, by omega⟩ = false) (ψ : Qubits W) :
    let eSim : Fin W ↪ Fin Wtot := blockEmb 0 (by omega)
    let eCat : Fin 1 ↪ Fin Wtot := ⟨![⟨catWire, hcat⟩], fun i j _ ↦ Subsingleton.elim i j⟩
    let lift (φ : Qubits W) : Qubits Wtot :=
      ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • embedState eSim (glue eCat b aux) φ
    Circuit.eval (Circuit.ofCodes Wtot (controlledGateCodes ctrl andWire catWire g)) (lift ψ) =
      if aux ⟨ctrl, by omega⟩ then lift (Circuit.eval (Circuit.ofCodes W [g]) ψ) else lift ψ := by
  intro eSim eCat lift
  have heSim_not {k : ℕ} (hk : W ≤ k) (hktot : k < Wtot) :
      ∀ j : Fin W, eSim j ≠ ⟨k, hktot⟩ := fun j hj ↦ by
    have := congrArg Fin.val hj; simp [eSim] at this; omega
  have heCat_not {k : ℕ} (hk : k ≠ catWire) (hktot : k < Wtot) :
      ∀ j : Fin 1, eCat j ≠ ⟨k, hktot⟩ := fun j hj ↦ by
    rw [Subsingleton.elim j 0] at hj; exact hk (congrArg Fin.val hj).symm
  have hcat_map (aux' : Fin Wtot → Bool) (φ : Qubits 1) :
      Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])]) (embedState eCat aux' φ) =
      embedState eCat aux' (Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) φ) := by
    have hmap : Circuit.ofCodes Wtot [(true, catWire, [])] =
        (Circuit.ofCodes 1 [(true, 0, [])]).mapWires eCat := by
      simp only [Circuit.ofCodes, Circuit.mapWires, toPlacedGate?, hcat, show (0 : ℕ) < 1 by omega,
        ↓reduceDIte, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        PlacedGate.mapWires]
      congr 2; ext i; fin_cases i; rfl
    rw [hmap, Circuit.eval_mapWires_embedState]
  have hcl_lift {cs_c cs_g : List GateCode} (hcl_c : IsClassical Wtot cs_c)
      (hcl_g : IsClassical W cs_g)
      (hrun : ∀ (b : Fin 1 → Bool) (z : Fin W → Bool),
        classicalRun cs_c (glue eSim z (glue eCat b aux)) =
        if aux ⟨ctrl, by omega⟩ then glue eSim (classicalRun cs_g z) (glue eCat b aux)
        else glue eSim z (glue eCat b aux)) :
      Circuit.eval (Circuit.ofCodes Wtot cs_c) (lift ψ) =
        if aux ⟨ctrl, by omega⟩ then
          lift (Circuit.eval (Circuit.ofCodes W cs_g) ψ) else lift ψ := by
    dsimp only [lift]; rw [map_sum]
    cases hc : aux ⟨ctrl, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_; rw [map_smul]; congr 1
      rw [embedState_eq_sum, map_sum]; refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl_c, hrun]; simp [hc]
    · simp only [↓reduceIte]; refine sum_congr rfl fun b _ ↦ ?_; rw [map_smul]; congr 1
      conv_lhs => rw [← sum_smul_ket ψ]
      conv_rhs => rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_; congr 1
      rw [Circuit.eval_ofCodes_ket hcl_c, Circuit.eval_ofCodes_ket hcl_g, embedState_ket, hrun]
      simp [hc]
  have hctrl_gl (b : Fin 1 → Bool) (z : Fin W → Bool) :
      readBit (glue eSim z (glue eCat b aux)) ctrl = aux ⟨ctrl, by omega⟩ := by
    rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not hW (by omega)),
      glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
  have hsim_gl (b : Fin 1 → Bool) (z : Fin W → Bool) {q : ℕ} (hq : q < W) :
      readBit (glue eSim z (glue eCat b aux)) q = z ⟨q, hq⟩ := by
    rw [readBit_of_lt _ (by omega)]
    have : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, hq⟩ := Fin.ext (by simp [eSim])
    rw [this, glue_apply_emb]
  have hoff_gl (b : Fin 1 → Bool) (z₁ z₂ : Fin W → Bool) {q : ℕ} (hq : ¬ q < W) :
      readBit (glue eSim z₁ (glue eCat b aux)) q = readBit (glue eSim z₂ (glue eCat b aux)) q := by
    rw [readBit_glue_of_forall_ne eSim _ _ (fun j hj ↦ by have := j.isLt; simp [eSim] at hj; omega),
      readBit_glue_of_forall_ne eSim _ _ (fun j hj ↦ by have := j.isLt; simp [eSim] at hj; omega)]
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < W := hg.1
    have hfred_cl : IsClassical Wtot (fredkinCodes ctrl t catWire) := by
      simp only [fredkinCodes, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and]
      exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
        ⟨by simp, by simp; omega, by simp; omega⟩, ⟨by simp, by simp; omega, by simp; omega⟩⟩
    have hfred_run (Y : Fin Wtot → Bool) : classicalRun (fredkinCodes ctrl t catWire) Y =
          if Y ⟨ctrl, by omega⟩ then
            Function.update (Function.update Y ⟨t, by omega⟩ (Y ⟨catWire, hcat⟩))
              ⟨catWire, hcat⟩ (Y ⟨t, by omega⟩) else Y := by
      have hne_tc : t ≠ catWire := by omega
      have hne_ct : ctrl ≠ t := by omega
      set Y₁ := classicalStep (false, t, [catWire]) Y
      set Y₂ := classicalStep (false, catWire, [ctrl, t]) Y₁
      have hY₁_t : readBit Y₁ t = (Y ⟨t, by omega⟩ ^^ Y ⟨catWire, hcat⟩) := by
        rw [readBit_classicalStep]
        simp [show t < Wtot by omega, readBit_of_lt _ (show t < Wtot by omega),
          readBit_of_lt _ hcat]
      have hY₁_ctrl : readBit Y₁ ctrl = Y ⟨ctrl, by omega⟩ := by
        rw [readBit_classicalStep]; simp [hne_ct, readBit_of_lt _ (show ctrl < Wtot by omega)]
      have hY₁_cat : readBit Y₁ catWire = Y ⟨catWire, hcat⟩ := by
        rw [readBit_classicalStep]; simp [hne_tc.symm, readBit_of_lt _ hcat]
      have hY₂_cat : readBit Y₂ catWire = (Y ⟨catWire, hcat⟩ ^^
          (Y ⟨ctrl, by omega⟩ && (Y ⟨t, by omega⟩ ^^ Y ⟨catWire, hcat⟩))) := by
        rw [readBit_classicalStep]; simp [hcat, hY₁_cat, hY₁_ctrl, hY₁_t]
      have hY₂_t : readBit Y₂ t = (Y ⟨t, by omega⟩ ^^ Y ⟨catWire, hcat⟩) := by
        rw [readBit_classicalStep]; simp [hne_tc, hY₁_t]
      refine funext_readBit fun c ↦ ?_
      rw [fredkinCodes, classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
      change readBit (classicalStep (false, t, [catWire]) Y₂) c = _
      rw [readBit_classicalStep]
      simp only [show t < Wtot by omega, and_true, List.all_cons, List.all_nil, Bool.and_true,
        hY₂_cat]
      by_cases h1 : c = t
      · simp only [h1, decide_true, Bool.true_and, hY₂_t]
        have hfin_tc : (⟨t, by omega⟩ : Fin Wtot) ≠ ⟨catWire, hcat⟩ :=
          fun h ↦ hne_tc (congrArg Fin.val h)
        split_ifs with hctrl_y
        · rw [readBit_of_lt _ (show t < Wtot by omega), Function.update_of_ne hfin_tc,
            Function.update_self]
          cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hctrl_y]
        · rw [readBit_of_lt _ (show t < Wtot by omega)]
          have hcf : Y ⟨ctrl, by omega⟩ = false := Bool.eq_false_iff.mpr hctrl_y
          cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hcf]
      · simp only [h1, decide_false, Bool.false_and, Bool.xor_false]
        by_cases h2 : c = catWire
        · rw [h2, hY₂_cat]; split_ifs with hctrl_y
          · rw [readBit_of_lt _ hcat, Function.update_self]
            cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hctrl_y]
          · rw [readBit_of_lt _ hcat]
            have hcf : Y ⟨ctrl, by omega⟩ = false := Bool.eq_false_iff.mpr hctrl_y
            cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hcf]
        · have hY₂_c : readBit Y₂ c = readBit Y c := by
            rw [readBit_classicalStep]
            simp only [h2, false_and, decide_false, Bool.false_and, Bool.xor_false]
            rw [readBit_classicalStep]; simp [h1]
          rw [hY₂_c]; cases Y ⟨ctrl, by omega⟩
          · rfl
          · simp only [↓reduceIte]
            by_cases hcW : c < Wtot
            · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
                Function.update_of_ne (fun h ↦ h2 (congrArg Fin.val h)),
                Function.update_of_ne (fun h ↦ h1 (congrArg Fin.val h))]
            · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
    rw [controlledGateCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.eval_append, Circuit.eval_append]
    by_cases hctrl_val : aux ⟨ctrl, by omega⟩ = true
    · simp only [hctrl_val, ↓reduceIte]
      suffices hket : ∀ z : Fin W → Bool,
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire))
            (Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])])
              (Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire)) (lift (ket z)))) =
            lift (Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket z)) by
        have hlift_sum (f : (Fin W → Bool) → Qubits W) :
            lift (∑ z : Fin W → Bool, f z) = ∑ z : Fin W → Bool, lift (f z) := by
          dsimp [lift]; simp_rw [map_sum, smul_sum]; exact sum_comm
        have hlift_smul (c : ℂ) (φ : Qubits W) : lift (c • φ) = c • lift φ := by
          dsimp [lift]; simp_rw [map_smul, smul_sum, smul_comm _ c]
        have hlift_exp (φ : Qubits W) : lift φ = ∑ z, φ.ofLp z • lift (ket z) := by
          conv_lhs => rw [← sum_smul_ket φ]
          exact (hlift_sum _).trans (sum_congr rfl fun z _ ↦ hlift_smul _ _)
        rw [hlift_exp ψ, map_sum, map_sum, map_sum]
        simp_rw [map_smul, hket]
        rw [← (hlift_sum _).trans (sum_congr rfl fun z _ ↦ hlift_smul _ _)]
        congr 1; conv_rhs => rw [← sum_smul_ket ψ]
        rw [map_sum]; exact sum_congr rfl fun z _ ↦ (map_smul _ _ _).symm
      intro z
      let e_t : Fin 1 ↪ Fin W := ⟨![⟨t, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩
      have hswap1 :
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire)) (lift (ket z)) =
            ∑ c : Fin 1 → Bool, embedState eCat (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux)
                (catalystQubit.ofLp c • ket (fun _ ↦ z ⟨t, ht⟩)) := by
        dsimp [lift]
        simp only [embedState_ket, map_sum, map_smul, Circuit.eval_ofCodes_ket hfred_cl]
        refine sum_congr rfl fun c _ ↦ ?_; congr 2; rw [hfred_run]
        have hctrl_g : glue eSim z (glue eCat c aux) ⟨ctrl, by omega⟩ = true := by
          rw [glue_of_not eSim _ _ (heSim_not hW (by omega)),
            glue_of_not eCat _ _ (heCat_not (by omega) (by omega)), hctrl_val]
        have ht_g : glue eSim z (glue eCat c aux) ⟨t, by omega⟩ = z ⟨t, ht⟩ := by
          have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
          rw [this, glue_apply_emb]
        have hcat_g : glue eSim z (glue eCat c aux) ⟨catWire, hcat⟩ = c 0 := by
          rw [glue_of_not eSim _ _ (heSim_not (by omega) hcat)]; exact glue_apply_emb eCat c aux 0
        simp only [hctrl_g, ↓reduceIte, ht_g, hcat_g]; funext q
        by_cases hq_cat : q = ⟨catWire, hcat⟩
        · subst hq_cat; have hcat0 : (⟨catWire, hcat⟩ : Fin Wtot) = eCat 0 := rfl
          rw [Function.update_self, hcat0]; exact (glue_apply_emb eCat (fun _ ↦ z ⟨t, ht⟩) _ 0).symm
        · rw [Function.update_of_ne hq_cat, glue_of_not eCat _ _ (fun j hj ↦ by
              rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
          by_cases hq_t : q = ⟨t, by omega⟩
          · subst hq_t
            have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
            rw [Function.update_self, this, glue_apply_emb, Function.update_self]
          · rw [Function.update_of_ne hq_t]
            by_cases hqW : q.val < W
            · have hsub : q = eSim ⟨q.val, hqW⟩ := Fin.ext (by simp [eSim])
              have hqt_fin : (⟨q.val, hqW⟩ : Fin W) ≠ ⟨t, ht⟩ :=
                fun h ↦ hq_t (Fin.ext (congrArg (Fin.val : Fin W → ℕ) h))
              rw [hsub, glue_apply_emb, glue_apply_emb, Function.update_of_ne hqt_fin]
            · rw [glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.isLt),
                glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.isLt),
                glue_of_not eCat _ _ (fun j hj ↦ by
                  rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
      rw [hswap1, map_sum]; simp_rw [map_smul, hcat_map]
      let hVec := Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z ⟨t, ht⟩))
      have hhVec : Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z ⟨t, ht⟩)) =
            ∑ d : Fin 1 → Bool, hVec.ofLp d • ket d := (sum_smul_ket hVec).symm
      have hstep (c : Fin 1 → Bool) :
          embedState eCat (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux)
              (Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z ⟨t, ht⟩))) =
            ∑ d : Fin 1 → Bool, hVec.ofLp d •
              ket (glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux)) := by
        rw [hhVec, map_sum]; refine sum_congr rfl fun d _ ↦ by rw [map_smul, embedState_ket]
      simp_rw [hstep, smul_sum, map_sum, map_smul, Circuit.eval_ofCodes_ket hfred_cl, smul_smul]
      have ht_map : Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket z) =
            ∑ d : Fin 1 → Bool, hVec.ofLp d • ket (Function.update z ⟨t, ht⟩ (d 0)) := by
        have hcode_eq : Circuit.ofCodes W [(true, t, [])] =
            (Circuit.ofCodes 1 [(true, 0, [])]).mapWires e_t := by
          simp only [Circuit.ofCodes, Circuit.mapWires, toPlacedGate?, ht,
            show (0 : ℕ) < 1 by omega, ↓reduceDIte, List.filterMap_cons, List.filterMap_nil,
            List.map_cons, List.map_nil, PlacedGate.mapWires]
          congr 2; ext i; fin_cases i; rfl
        have hz_emb : ket z = embedState e_t z (ket (fun _ ↦ z ⟨t, ht⟩)) := by
          rw [embedState_ket]; congr 1; funext q
          by_cases hqt : q = ⟨t, ht⟩
          · subst hqt; exact (glue_apply_emb e_t (fun _ ↦ z ⟨t, ht⟩) z 0).symm
          · exact (glue_of_not e_t _ _ fun i hi ↦ by
              rw [Subsingleton.elim i 0] at hi; exact hqt hi.symm).symm
        conv_lhs => rw [hz_emb, hcode_eq, Circuit.eval_mapWires_embedState]
        rw [hhVec, map_sum]; refine sum_congr rfl fun d _ ↦ ?_
        rw [map_smul, embedState_ket]; congr 2; funext q
        by_cases hqt : q = ⟨t, ht⟩
        · subst hqt; rw [Function.update_self]; exact glue_apply_emb e_t d z 0
        · exact (glue_of_not e_t d z fun i hi ↦ by
            rw [Subsingleton.elim i 0] at hi; exact hqt hi.symm).trans
            (Function.update_of_ne hqt ..).symm
      rw [ht_map]; dsimp [lift]
      simp_rw [map_sum, map_smul, embedState_ket, smul_sum, smul_smul]
      refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_; congr 1; rw [hfred_run]
      have hctrl_g2 :
          glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux) ⟨ctrl, by omega⟩ =
            true := by
        rw [glue_of_not eCat _ _ (heCat_not (by omega) (by omega)),
          glue_of_not eSim _ _ (heSim_not hW (by omega)), hctrl_val]
      have ht_g2 :
          glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux) ⟨t, by omega⟩ = c 0 := by
        rw [glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
        have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
        rw [this, glue_apply_emb, Function.update_self]
      have hcat_g2 :
          glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux) ⟨catWire, hcat⟩ = d 0 :=
        glue_apply_emb eCat d _ 0
      simp only [hctrl_g2, ↓reduceIte, ht_g2, hcat_g2]; congr 1; funext q
      by_cases hq_cat : q = ⟨catWire, hcat⟩
      · subst hq_cat; rw [Function.update_self, glue_of_not eSim _ _ (heSim_not (by omega) hcat)]
        exact (glue_apply_emb eCat c aux 0).symm
      · rw [Function.update_of_ne hq_cat]
        by_cases hq_t : q = ⟨t, by omega⟩
        · subst hq_t
          have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
          rw [Function.update_self, this, glue_apply_emb, Function.update_self]
        · rw [Function.update_of_ne hq_t, glue_of_not eCat _ _ (fun j hj ↦ by
              rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
          by_cases hqW : q.val < W
          · have hsub : q = eSim ⟨q.val, hqW⟩ := Fin.ext (by simp [eSim])
            have hqt_fin : (⟨q.val, hqW⟩ : Fin W) ≠ ⟨t, ht⟩ :=
              fun h ↦ hq_t (Fin.ext (congrArg (Fin.val : Fin W → ℕ) h))
            rw [hsub, glue_apply_emb, glue_apply_emb,
              Function.update_of_ne hqt_fin, Function.update_of_ne hqt_fin]
          · rw [glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.isLt),
              glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.isLt),
              glue_of_not eCat _ _ (fun j hj ↦ by
                rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
    · simp only [Bool.eq_false_iff.mpr hctrl_val, Bool.false_eq_true, ↓reduceIte]
      have hfred_id (φ : Qubits Wtot)
          (hsup : ∀ Y : Fin Wtot → Bool, φ.ofLp Y ≠ 0 → Y ⟨ctrl, by omega⟩ = false) :
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire)) φ = φ := by
        rw [← sum_smul_ket φ, map_sum]; refine sum_congr rfl fun Y _ ↦ ?_
        by_cases hY : φ.ofLp Y = 0
        · simp [hY]
        · rw [map_smul, Circuit.eval_ofCodes_ket hfred_cl, hfred_run]; simp [hsup Y hY]
      have hlift_eq : lift ψ =
          ∑ z : Fin W → Bool, ψ.ofLp z • embedState eCat (glue eSim z aux) catalystQubit := by
        dsimp [lift]
        conv_lhs => rw [← sum_smul_ket ψ]
        conv_rhs => rw [← sum_smul_ket catalystQubit]
        simp only [map_sum, map_smul, embedState_ket, smul_sum, smul_smul]; rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c _ ↦ ?_
        rw [mul_comm]; congr 2; funext q
        by_cases hq_cat : q = ⟨catWire, hcat⟩
        · subst hq_cat; rw [glue_of_not eSim _ _ (heSim_not (by omega) hcat)]
          exact (glue_apply_emb eCat c aux 0).trans (glue_apply_emb eCat c (glue eSim z aux) 0).symm
        · rw [glue_of_not eCat c (glue eSim z aux) (fun j hj ↦ by
            rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
          by_cases hqW : q.val < W
          · have hsub : q = eSim ⟨q.val, hqW⟩ := Fin.ext (by simp [eSim])
            rw [hsub, glue_apply_emb, glue_apply_emb]
          · rw [glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.isLt),
              glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.isLt),
              glue_of_not eCat _ _ (fun j hj ↦ by
                rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
      have hsup_lift : ∀ Y : Fin Wtot → Bool, (lift ψ).ofLp Y ≠ 0 → Y ⟨ctrl, by omega⟩ = false := by
        intro Y hY; by_contra hc; apply hY; dsimp [lift]; classical
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          embedState_apply, smul_eq_mul]
        refine sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ ?_
        split_ifs with ha
        · exfalso; apply hc; rw [ha ⟨ctrl, by omega⟩ (heSim_not hW (by omega)),
            glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
          exact Bool.eq_false_iff.mpr hctrl_val
        · rfl
      have hmid_had :
          Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])]) (lift ψ) = lift ψ := by
        rw [hlift_eq, map_sum]
        exact sum_congr rfl fun z _ ↦ by rw [map_smul, hcat_map, eval_hadamard_catalystQubit]
      rw [hfred_id (lift ψ) hsup_lift, hmid_had, hfred_id (lift ψ) hsup_lift]
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W := hg.2.2 t (by simp)
    dsimp only [controlledGateCodes]
    refine hcl_lift
      (by simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp; omega, by simp; omega⟩)
      (by simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp, by simpa using ht⟩)
      fun b z ↦ funext_readBit fun q ↦ ?_
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp only [show t < Wtot by omega, and_true, List.all_cons, List.all_nil, Bool.and_true,
      hctrl_gl]
    cases aux ⟨ctrl, by omega⟩
    · simp
    · simp only [↓reduceIte]
      by_cases hqW : q < W
      · rw [hsim_gl b z hqW, hsim_gl b _ hqW, classicalRun_cons, classicalRun_nil]
        have hr := readBit_classicalStep (m := W) (false, t, []) z q
        rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW] at hr
        by_cases hqt : q = t <;> simp_all
      · simp only [show q ≠ t by omega, decide_false, Bool.false_and, Bool.xor_false]
        exact hoff_gl b z _ hqW
  | (false, t, [c₀]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp); have hc₀ : c₀ < W := hlt c₀ (by simp)
    have hct : c₀ ≠ t := by simp at hnd; omega
    dsimp only [controlledGateCodes]
    refine hcl_lift
      (by simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp; omega, by simp; omega⟩)
      (by simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp [Ne.symm hct], by simp [ht, hc₀]⟩)
      fun b z ↦ funext_readBit fun q ↦ ?_
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp only [show t < Wtot by omega, and_true, List.all_cons, List.all_nil, Bool.and_true,
      hctrl_gl, hsim_gl b z hc₀]
    cases aux ⟨ctrl, by omega⟩
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      by_cases hqW : q < W
      · rw [hsim_gl b z hqW, hsim_gl b _ hqW, classicalRun_cons, classicalRun_nil]
        have hr := readBit_classicalStep (m := W) (false, t, [c₀]) z q
        simp only [List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hqW,
          readBit_of_lt _ hc₀] at hr
        by_cases hqt : q = t <;> simp_all
      · simp only [show q ≠ t by omega, decide_false, Bool.false_and, Bool.xor_false]
        exact hoff_gl b z _ hqW
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp); have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hne_c1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
    have hne_c2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
    dsimp only [controlledGateCodes]
    refine hcl_lift
      (by simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, true_and]
          exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
            ⟨by simp, by simp; omega, by simp; omega⟩, ⟨by simp, by simp; omega, by simp; omega⟩⟩)
      (by simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp [hnd.1, hnd.2], by simp [ht, hc₁, hc₂]⟩)
      fun b z ↦ ?_
    set Y := glue eSim z (glue eCat b aux)
    have hY_and : readBit Y andWire = false := by
      dsimp only [Y]
      rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not (by omega) (by omega)),
        glue_of_not eCat _ _ (heCat_not (by omega) (by omega)), hand_zero]
    have hY_ctrl : readBit Y ctrl = aux ⟨ctrl, by omega⟩ := hctrl_gl b z
    have hY_c1 : readBit Y c₁ = z ⟨c₁, hc₁⟩ := hsim_gl b z hc₁
    have hY_c2 : readBit Y c₂ = z ⟨c₂, hc₂⟩ := hsim_gl b z hc₂
    refine funext_readBit fun q ↦ ?_
    rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil,
      readBit_classicalStep, readBit_classicalStep, readBit_classicalStep]
    simp only [show andWire < Wtot by omega, show t < Wtot by omega, and_true,
      List.all_cons, List.all_nil, Bool.and_true]
    have hs1_c1 : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) c₁ = z ⟨c₁, hc₁⟩ := by
      rw [readBit_classicalStep]; simp [show c₁ ≠ andWire by omega, hY_c1]
    have hs1_c2 : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) c₂ = z ⟨c₂, hc₂⟩ := by
      rw [readBit_classicalStep]; simp [show c₂ ≠ andWire by omega, hY_c2]
    have hs1_ctrl : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) ctrl =
        aux ⟨ctrl, by omega⟩ := by
      rw [readBit_classicalStep]; simp [show ctrl ≠ andWire by omega, hY_ctrl]
    have hs1_and : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) andWire =
        (z ⟨c₁, hc₁⟩ && z ⟨c₂, hc₂⟩) := by
      rw [readBit_classicalStep]; simp [show andWire < Wtot by omega, hY_and, hY_c1, hY_c2]
    have hs2_c1 : readBit (classicalStep (false, t, [ctrl, andWire])
        (classicalStep (false, andWire, [c₁, c₂]) Y)) c₁ = z ⟨c₁, hc₁⟩ := by
      rw [readBit_classicalStep]; simp [hne_c1t, hs1_c1]
    have hs2_c2 : readBit (classicalStep (false, t, [ctrl, andWire])
        (classicalStep (false, andWire, [c₁, c₂]) Y)) c₂ = z ⟨c₂, hc₂⟩ := by
      rw [readBit_classicalStep]; simp [hne_c2t, hs1_c2]
    simp only [hs2_c1, hs2_c2, hs1_ctrl, hs1_and, hY_c1, hY_c2]
    by_cases hqa : q = andWire
    · subst hqa
      simp only [decide_true, Bool.true_and, show q ≠ t by omega, decide_false,
        Bool.false_and, Bool.xor_false, hY_and, Bool.false_xor, Bool.xor_self]
      cases aux ⟨ctrl, by omega⟩
      · exact hY_and.symm
      · simp only [↓reduceIte]; exact (hoff_gl b _ z (by omega)).trans hY_and |>.symm
    · simp only [hqa, decide_false, Bool.false_and, Bool.xor_false]
      cases aux ⟨ctrl, by omega⟩
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        by_cases hqW : q < W
        · rw [hsim_gl b z hqW, hsim_gl b _ hqW, classicalRun_cons, classicalRun_nil]
          have hr := readBit_classicalStep (m := W) (false, t, [c₁, c₂]) z q
          simp only [List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hqW,
            readBit_of_lt _ hc₁, readBit_of_lt _ hc₂] at hr
          by_cases hqt : q = t <;> simp_all
        · simp only [show q ≠ t by omega, decide_false, Bool.false_and, Bool.xor_false]
          exact hoff_gl b z _ hqW
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
/-- Complete polynomial-size list of all well-formed `{Hadamard, NOT, CNOT, Toffoli}` gates on `W`
qubits. -/
@[expose] def allValidGates (W : ℕ) : List GateCode := ((List.range W).map fun t ↦ (true, t, [])) ++
    ((List.range W).map fun t ↦ (false, t, [])) ++
    ((List.range W).flatMap fun t ↦
      (List.range W).flatMap fun c ↦ if c = t then [] else [(false, t, [c])]) ++
    ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c₁ ↦ (List.range W).flatMap fun c₂ ↦
          if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then [] else [(false, t, [c₁, c₂])])
/-- Controlled-simulation property `wellFormed_mem_allValidGates`. -/
theorem wellFormed_mem_allValidGates {W : ℕ} {g : GateCode} :
    g ∈ allValidGates W ↔ WellFormed W g := by
  constructor
  · intro hg
    simp only [allValidGates, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap] at hg
    rcases hg with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, c, hc, hif⟩) |
        ⟨t, ht, c₁, hc₁, c₂, hc₂, hif⟩
    · exact ⟨ht, rfl⟩
    · exact ⟨by simp, by simp, by simpa using ht⟩
    · split_ifs at hif with hct
      · simp at hif
      · rw [List.mem_singleton] at hif; subst hif
        exact ⟨by simp, by simp [Ne.symm hct], by simp [ht, hc]⟩
    · split_ifs at hif with hcond
      · simp at hif
      · rw [List.mem_singleton] at hif; subst hif; push Not at hcond
        exact ⟨by simp, by simp [Ne.symm hcond.2.1, Ne.symm hcond.2.2, hcond.1],
          by simp [ht, hc₁, hc₂]⟩
  · intro hg
    simp only [allValidGates, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    match g, hg with
    | (true, t, []), hg => exact Or.inl (Or.inl (Or.inl ⟨t, hg.1, rfl⟩))
    | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
    | (false, t, []), hg => exact Or.inl (Or.inl (Or.inr ⟨t, hg.2.2 t (by simp), rfl⟩))
    | (false, t, [c]), hg =>
      obtain ⟨-, hnd, hlt⟩ := hg; have hct : c ≠ t := by simp at hnd; omega
      exact Or.inl (Or.inr ⟨t, hlt t (by simp), c, hlt c (by simp), by simp [hct]⟩)
    | (false, t, [c₁, c₂]), hg =>
      obtain ⟨-, hnd, hlt⟩ := hg
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true] at hnd
      have hcond : ¬ (c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) := by omega
      exact Or.inr ⟨t, hlt t (by simp), c₁, hlt c₁ (by simp), c₂, hlt c₂ (by simp), by simp [hcond]⟩
    | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
/-- `allValidGates W` is nonempty whenever `0 < W`. -/
theorem length_allValidGates_pos {W : ℕ} (hW : 0 < W) : 0 < (allValidGates W).length := by
  rw [List.length_pos_iff_exists_mem]
  exact ⟨(true, 0, []), wellFormed_mem_allValidGates.mpr ⟨hW, rfl⟩⟩
/-- `controlledGateCodes` is computable in polynomial time from unary wire indices and a gate. -/
theorem computableInPolyTime_controlledGateCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrl andWire catWire : γ → ℕ} {g : γ → GateCode}
    (hctrl : MultiTapePolyTime ctrl enc encUnary)
    (hand : MultiTapePolyTime andWire enc encUnary)
    (hcat : MultiTapePolyTime catWire enc encUnary)
    (hg : MultiTapePolyTime g enc encGateCode) :
    MultiTapePolyTime (fun c ↦ controlledGateCodes (ctrl c) (andWire c) (catWire c) (g c))
      enc (encList encGateCode) := by
  have hcw : ComputableInPolyTime enc unaryUnit ctrl :=
    hctrl.comp instHasCslibEncodingUnary.of_cslib
  have haw : ComputableInPolyTime enc unaryUnit andWire :=
    hand.comp instHasCslibEncodingUnary.of_cslib
  have hqw : ComputableInPolyTime enc unaryUnit catWire :=
    hcat.comp instHasCslibEncodingUnary.of_cslib
  obtain ⟨hb, ht, hlen, hhd, h1⟩ := poly_list_length_getD hg
  let mk0 {fb ft} (hfb : ComputableInPolyTime enc encodeBool fb)
      (hft : ComputableInPolyTime enc unaryUnit ft) :=
    (poly_frameBits (poly_encGateCode hfb hft (computableInPolyTime_const enc id []))).of_eq
      (g := fun c ↦ frameBits (encGateCode (fb c, ft c, [])))
      fun _ ↦ by simp [encGateCode_apply, encList_nil]
  let mk1 {fb ft fc} (hfb : ComputableInPolyTime enc encodeBool fb)
      (hft : ComputableInPolyTime enc unaryUnit ft)
      (hfc : ComputableInPolyTime enc unaryUnit fc) :=
    (poly_frameBits (poly_encGateCode hfb hft
      (poly_frameBits (poly_encUnaryBits hfc)))).of_eq
      (g := fun c ↦ frameBits (encGateCode (fb c, ft c, [fc c])))
      fun _ ↦ by simp [encGateCode_apply, encList_cons, encList_nil]
  let mk2 {fb ft fc1 fc2} (hfb : ComputableInPolyTime enc encodeBool fb)
      (hft : ComputableInPolyTime enc unaryUnit ft)
      (hfc1 : ComputableInPolyTime enc unaryUnit fc1)
      (hfc2 : ComputableInPolyTime enc unaryUnit fc2) :=
    (poly_frameBits (poly_encGateCode hfb hft
      (polyTime_list_append (poly_frameBits (poly_encUnaryBits hfc1))
        (poly_frameBits (poly_encUnaryBits hfc2))))).of_eq
      (g := fun c ↦ frameBits (encGateCode (fb c, ft c, [fc1 c, fc2 c])))
      fun _ ↦ by simp [encGateCode_apply, encList_cons, encList_nil]
  have hf := computableInPolyTime_const enc encodeBool false
  have htr := computableInPolyTime_const enc encodeBool true
  have hfred := (polyTime_list_append (mk1 hf ht hqw)
      (polyTime_list_append (mk2 hf hqw hcw ht) (mk1 hf ht hqw))).of_eq
      (g := fun c ↦ encList encGateCode (fredkinCodes (ctrl c) (g c).2.1 (catWire c)))
      fun _ ↦ by simp [fredkinCodes, encList_cons, encList_nil]
  have hbrH := (polyTime_list_append (polyTime_list_append hfred (mk0 htr hqw)) hfred).of_eq
      (g := fun c ↦ encList encGateCode (fredkinCodes (ctrl c) (g c).2.1 (catWire c) ++
        [(true, catWire c, [])] ++ fredkinCodes (ctrl c) (g c).2.1 (catWire c)))
      fun _ ↦ by simp [encList_eq_flatMap, List.flatMap_append]
  have hbr0 := (mk1 hf ht hcw).of_eq
      (g := fun c ↦ encList encGateCode [(false, (g c).2.1, [ctrl c])])
      fun _ ↦ by simp [encList_cons, encList_nil]
  have hbr1 := (mk2 hf ht hcw hhd).of_eq
      (g := fun c ↦ encList encGateCode [(false, (g c).2.1, [ctrl c, (g c).2.2.headD 0])])
      fun _ ↦ by simp [encList_cons, encList_nil]
  have hbr2 := (polyTime_list_append (mk2 hf haw hhd h1)
      (polyTime_list_append (mk2 hf ht hcw haw) (mk2 hf haw hhd h1))).of_eq
      (g := fun c ↦ encList encGateCode
        [(false, andWire c, [(g c).2.2.headD 0, (g c).2.2.getD 1 0]),
          (false, (g c).2.1, [ctrl c, andWire c]),
          (false, andWire c, [(g c).2.2.headD 0, (g c).2.2.getD 1 0])])
      fun _ ↦ by simp [encList_cons, encList_nil]
  have hfull := ComputableInPolyTime.ite hb hbrH
    (ComputableInPolyTime.ite (polyTime_eq hlen (computableInPolyTime_const enc unaryUnit 0)) hbr0
      (ComputableInPolyTime.ite (polyTime_eq hlen (computableInPolyTime_const enc unaryUnit 1)) hbr1
        (ComputableInPolyTime.ite (polyTime_eq hlen (computableInPolyTime_const enc unaryUnit 2))
          hbr2 (computableInPolyTime_const enc id []))))
  refine computableInPolyTime_of_encode_eq hfull fun c ↦ ?_
  rcases hgc : g c with ⟨b, t, cs⟩
  cases b
  · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp [controlledGateCodes, encList_nil]
  · simp [controlledGateCodes]
/-- Controlled-simulation property `computableInPolyTime_allValidGates`. -/
theorem computableInPolyTime_allValidGates {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} (hW : MultiTapePolyTime W enc encUnary) :
    MultiTapePolyTime (fun c ↦ allValidGates (W c)) enc (encList encGateCode) := by
  have hWu : ComputableInPolyTime enc unaryUnit W := hW.comp instHasCslibEncodingUnary.of_cslib
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have mk1b (b : Bool) : ComputableInPolyTime enc id
      (fun c ↦ (List.range (W c)).flatMap fun t ↦ frameBits (encGateCode (b, t, []))) :=
    hWu.build_flatMap_bool ((poly_frameBits (poly_encGateCode
      (computableInPolyTime_const enc1 encodeBool b) (computableInPolyTime_snd enc unaryUnit)
      (computableInPolyTime_const enc1 id []))).of_eq
      (g := fun p : γ × ℕ ↦ frameBits (encGateCode (b, p.2, [])))
      fun _ ↦ by simp [encGateCode_apply, encList_nil])
  have h3_inner : ComputableInPolyTime enc2 id (fun q : (γ × ℕ) × ℕ ↦
        if q.2 = q.1.2 then [] else frameBits (encGateCode (false, q.1.2, [q.2]))) := by
    have ht2 := (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd enc unaryUnit)
    have hc2 := computableInPolyTime_snd enc1 unaryUnit
    exact (ComputableInPolyTime.ite (polyTime_eq hc2 ht2) (computableInPolyTime_const enc2 id [])
      ((poly_frameBits (poly_encGateCode (computableInPolyTime_const enc2 encodeBool false)
        ht2 (poly_frameBits (poly_encUnaryBits hc2)))).of_eq
        (g := fun q : (γ × ℕ) × ℕ ↦ frameBits (encGateCode (false, q.1.2, [q.2])))
        fun _ ↦ by simp [encGateCode_apply, encList_cons, encList_nil])).of_eq fun _ ↦ by simp
  have h3 := hWu.build_flatMap_bool
    (((computableInPolyTime_fst enc unaryUnit).comp hWu).build_flatMap_bool h3_inner)
  have h4_inner : ComputableInPolyTime enc3 id (fun q : ((γ × ℕ) × ℕ) × ℕ ↦
        if q.1.2 = q.2 ∨ q.1.2 = q.1.1.2 ∨ q.2 = q.1.1.2 then []
        else frameBits (encGateCode (false, q.1.1.2, [q.1.2, q.2]))) := by
    have ht3 := ((computableInPolyTime_fst enc2 unaryUnit).comp
      (computableInPolyTime_fst enc1 unaryUnit)).comp (computableInPolyTime_snd enc unaryUnit)
    have hc1 := (computableInPolyTime_fst enc2 unaryUnit).comp
      (computableInPolyTime_snd enc1 unaryUnit)
    have hc2 := computableInPolyTime_snd enc2 unaryUnit
    exact (ComputableInPolyTime.ite
      ((polyTime_eq hc1 hc2).or ((polyTime_eq hc1 ht3).or (polyTime_eq hc2 ht3)))
      (computableInPolyTime_const enc3 id [])
      ((poly_frameBits (poly_encGateCode (computableInPolyTime_const enc3 encodeBool false)
        ht3 (polyTime_list_append (poly_frameBits (poly_encUnaryBits hc1))
          (poly_frameBits (poly_encUnaryBits hc2))))).of_eq
        (g := fun q : ((γ × ℕ) × ℕ) × ℕ ↦ frameBits (encGateCode (false, q.1.1.2, [q.1.2, q.2])))
        fun _ ↦ by simp [encGateCode_apply, encList_cons, encList_nil])).of_eq fun _ ↦ by simp
  have h4 := hWu.build_flatMap_bool
    (((computableInPolyTime_fst enc unaryUnit).comp hWu).build_flatMap_bool
      ((((computableInPolyTime_fst enc1 unaryUnit).comp
        (computableInPolyTime_fst enc unaryUnit)).comp hWu).build_flatMap_bool h4_inner))
  refine computableInPolyTime_of_encode_eq
    (polyTime_list_append (polyTime_list_append (polyTime_list_append (mk1b true) (mk1b false)) h3)
      h4) fun c ↦ ?_
  have hfm_ite (p : Prop) [Decidable p] (g : GateCode) :
      (if p then ([] : List GateCode) else [g]).flatMap (fun x ↦ frameBits (encGateCode x)) =
        if p then [] else frameBits (encGateCode g) := by split_ifs <;> simp
  simp only [allValidGates, encList_eq_flatMap, List.flatMap_append, List.flatMap_map,
    List.flatMap_assoc, hfm_ite]
  rfl
-- Non-vacuity check: `catalystQubit` has unit norm and `(true, 0, []) ∈ allValidGates 1`.
example : ‖catalystQubit‖ = 1 ∧ (true, 0, []) ∈ allValidGates 1 :=
  ⟨norm_catalystQubit, wellFormed_mem_allValidGates.mpr ⟨Nat.zero_lt_one, rfl⟩⟩
end PaperLib.Computability.Quantum
