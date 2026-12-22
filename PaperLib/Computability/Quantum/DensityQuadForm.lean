/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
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
# Density-Matrix Quadratic Forms and Uniform Quantum Advice (`BQP/qpoly`)

This module develops density-matrix expectation quadratic forms `densityQuadForm`, proves the
Hermitian spectral convex decomposition of arbitrary density matrices into orthonormal pure states
(`exists_convex_pureState_of_isDensityMatrix`), defines uniform polynomial-time quantum computation
with polynomial-size quantum advice (`BQPQPoly`), and proves the equivalence of pure-state and
mixed-state quantum advice (`mem_BQPQPoly_iff_densityMatrix`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.densityQuadForm`: outcome expectation
  `Re ∑_{u, v} ρ_{u, v} ⟪L |v⟩, L |u⟩⟫` of a linear map `L` on a matrix `ρ`.
* `PaperLib.Computability.Quantum.verifierAcceptLinearMap`: acceptance linear map of a
  `UniformVerifierFamily`.
* `PaperLib.Computability.Quantum.BQPQPoly`: languages decided with bounded error `(1/3, 2/3)` by a
  polynomial-time uniform quantum verifier family given one unit advice state per input length.

## Main results

* `PaperLib.Computability.Quantum.exists_convex_pureState_of_isDensityMatrix`: spectral convex
  decomposition `ρ = ∑ i, w_i • pureState (b_i)` into orthonormal unit vectors.
* `PaperLib.Computability.Quantum.exists_densityMatrix_ge_iff_exists_unit_pure`: equivalence of pure
  and mixed completeness thresholds.
* `PaperLib.Computability.Quantum.BQP_subset_BQPQPoly`: `BQP ⊆ BQP/qpoly`.
* `PaperLib.Computability.Quantum.mem_BQPQPoly_iff_densityMatrix`: equivalence of pure and mixed
  quantum advice in `BQPQPoly`.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, 10th Anniversary Edition, ISBN 978-1-107-00217-3.
* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354,
  doi:10.1109/CCC.2006.32.

## Tags

density matrices, spectral decomposition, quantum advice, BQP/qpoly
-/

public section

namespace PaperLib.Computability.Quantum
open Finset Matrix PaperLib.Computability
open _root_.Computability
open scoped InnerProductSpace ComplexOrder

/-! ### 0. Self-contained quantum state, density matrix, and uniform circuit foundations -/
namespace DensityQuadForm
/-- State space of an `m`-qubit quantum register. -/
abbrev Qubits (m : ℕ) : Type := EuclideanSpace ℂ (Fin m → Bool)
/-- Computational basis vector `|x⟩` in `EuclideanSpace ℂ ι`. -/
@[expose] noncomputable def ket {ι : Type*} [DecidableEq ι] (x : ι) : EuclideanSpace ℂ ι :=
  EuclideanSpace.single x (1 : ℂ)
theorem ket_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by simp [ket]
theorem norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : ‖ket x‖ = 1 := by
  simp [ket]
theorem sum_smul_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) : ∑ x : ι, ψ.ofLp x • ket x = ψ := by ext y; simp [ket_apply]
/-- A density matrix on `ℂ^ι`: positive semidefinite with unit trace. -/
structure IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop where
  /-- Positive semidefiniteness. -/
  posSemidef : ρ.PosSemidef
  /-- Unit trace. -/
  trace_eq_one : ρ.trace = 1
/-- Rank-one pure state density matrix `|ψ⟩⟨ψ|`. -/
@[expose] noncomputable def pureState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  vecMulVec ψ.ofLp (star ψ.ofLp)
theorem pureState_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (i j : ι) :
    pureState ψ i j = ψ.ofLp i * star (ψ.ofLp j) := rfl
theorem trace_pureState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, trace]; push_cast
  refine sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, pureState_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl
theorem isDensityMatrix_pureState {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : IsDensityMatrix (pureState ψ) :=
  ⟨posSemidef_vecMulVec_self_star _, by rw [trace_pureState, hψ]; norm_num⟩
/-- Born-rule measurement probability on a subset of basis outcomes `S`. -/
@[expose] noncomputable def measureProb {ι : Type*} (ψ : EuclideanSpace ℂ ι) (S : Finset ι) : ℝ :=
  ∑ a ∈ S, ‖ψ.ofLp a‖ ^ 2
theorem measureProb_ket {ι : Type*} [DecidableEq ι] (a : ι) (S : Finset ι) :
    measureProb (ket a) S = if a ∈ S then 1 else 0 := by
  classical
  simp only [measureProb, ket_apply]
  by_cases ha : a ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim, sum_eq_single a]
    exacts [by simp, fun b _ hba ↦ by simp [hba], fun h ↦ (h ha).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    exact sum_eq_zero fun b hb ↦ by simp [show b ≠ a from fun h ↦ ha (h ▸ hb)]
/-- Accepting computational basis states of an `m`-qubit register (qubit `0` is `true`). -/
@[expose] def accepting (m : ℕ) : Finset (Fin m → Bool) :=
  univ.filter fun x ↦ if h : 0 < m then x ⟨0, h⟩ = true else False
theorem mem_accepting {m : ℕ} (hm : 0 < m) (x : Fin m → Bool) :
    x ∈ accepting m ↔ x ⟨0, hm⟩ = true := by simp [accepting, hm]
/-- Linear restriction of amplitudes to a subset `S` of basis outcomes. -/
@[expose] noncomputable def restrictOutcomes {ι : Type*} (S : Finset ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem norm_restrictOutcomes_sq {ι : Type*} (S : Finset ι)
    (ψ : EuclideanSpace ℂ ι) : ‖restrictOutcomes S ψ‖ ^ 2 = measureProb ψ S := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  exact Finset.sum_coe_sort S fun a ↦ ‖ψ.ofLp a‖ ^ 2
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
  classical
  rw [← sum_filter]
  refine (sum_bij (fun (x : Fin k → Bool) _ ↦ glue emb x bg)
    (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, agreeOff_glue emb x bg⟩)
    (fun _ _ _ _ h ↦ by simpa [glue_comp] using congrArg (· ∘ emb) h)
    (fun y hy ↦ ⟨y ∘ emb, mem_univ _, glue_eq_self_of_agreeOff (mem_filter.mp hy).2⟩)
    (fun _ _ ↦ rfl)).symm
/-- Isometric embedding of `Qubits k` into `Qubits m` along `emb` with classical background `bg`. -/
@[expose] noncomputable def embedState {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool) :
    Qubits k →ₗᵢ[ℂ] Qubits m := by
  classical
  exact
    { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext y
        change (if AgreeOff emb y bg then (ψ₁ + ψ₂).ofLp (y ∘ emb) else 0) =
          (if AgreeOff emb y bg then ψ₁.ofLp (y ∘ emb) else 0) +
          (if AgreeOff emb y bg then ψ₂.ofLp (y ∘ emb) else 0)
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext y
        change (if AgreeOff emb y bg then (c • ψ).ofLp (y ∘ emb) else 0) =
          c * (if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)
        split_ifs <;> simp
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hterm (y : Fin m → Bool) :
            ‖(if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)‖ ^ 2 =
              if AgreeOff emb y bg then ‖ψ.ofLp (y ∘ emb)‖ ^ 2 else 0 := by split_ifs <;> simp
        change (∑ y : Fin m → Bool, ‖(if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)‖ ^ 2) = _
        simp_rw [hterm]; rw [sum_agreeOff emb bg (fun y ↦ ‖ψ.ofLp (y ∘ emb)‖ ^ 2)]
        exact sum_congr rfl fun x _ ↦ by rw [glue_comp] }
theorem embedState_apply {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) (y : Fin m → Bool) [Decidable (AgreeOff emb y bg)] :
    (embedState emb bg ψ).ofLp y = if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0 := by
  classical dsimp [embedState]; split_ifs <;> rfl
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
/-- Input basis state placing classical bitstring `x` on the first wires and `false` elsewhere. -/
@[expose] def inputState (m : ℕ) (x : List Bool) : Fin m → Bool := fun i ↦ x.getD i.val false
/-- Elementary unitary gate on `ar` qubits represented as a linear isometry. -/
abbrev Gate (ar : ℕ) : Type := Qubits ar →ₗᵢ[ℂ] Qubits ar
/-- Single-qubit Hadamard gate. -/
@[expose] noncomputable def Gate.hadamard : Gate 1 where
  toFun ψ := WithLp.toLp 2 fun y ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (ψ.ofLp (fun _ ↦ false) + (if y 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true))
  map_add' ψ₁ ψ₂ := by
    ext y
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((ψ₁.ofLp (fun _ ↦ false) + ψ₂.ofLp (fun _ ↦ false)) +
          (if y 0 then (-1 : ℂ) else 1) * (ψ₁.ofLp (fun _ ↦ true) + ψ₂.ofLp (fun _ ↦ true))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ₁.ofLp (fun _ ↦ false) + (if y 0 then (-1 : ℂ) else 1) * ψ₁.ofLp (fun _ ↦ true)) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ₂.ofLp (fun _ ↦ false) + (if y 0 then (-1 : ℂ) else 1) * ψ₂.ofLp (fun _ ↦ true))
    ring
  map_smul' c ψ := by
    ext y
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((c * ψ.ofLp (fun _ ↦ false)) +
          (if y 0 then (-1 : ℂ) else 1) * (c * ψ.ofLp (fun _ ↦ true))) =
      c * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (fun _ ↦ false) + (if y 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true)))
    ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun f ↦ f 0, invFun := fun b _ ↦ b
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
      have h := parallelogram_law_with_norm (𝕜 := ℂ) a b
      nlinarith
    have hsub : a + -b = a - b := (sub_eq_add_neg a b).symm
    rw [hsub]; linarith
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
  /-- Underlying `arity`-qubit unitary gate. -/
  gate : Gate arity
  /-- Distinct target wires in `Fin m`. -/
  wires : Fin arity ↪ Fin m
/-- Relabel the wires of a placed gate along an embedding `emb`. -/
@[expose]
def PlacedGate.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (g : PlacedGate n) : PlacedGate m :=
  ⟨g.arity, g.gate, g.wires.trans emb⟩
/-- Evaluate a placed gate as a linear isometry on `Qubits m`. -/
@[expose]
noncomputable def PlacedGate.eval {m : ℕ} (g : PlacedGate m) : Qubits m →ₗᵢ[ℂ] Qubits m where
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
      { toFun := fun y ↦ (y ∘ g.wires, fun j ↦ y j.val)
        invFun := fun p j ↦
          if h : ∃ i, g.wires i = j then p.1 h.choose else p.2 ⟨j, fun i hi ↦ h ⟨i, hi⟩⟩
        left_inv := fun y ↦ funext fun j ↦ by
          by_cases h : ∃ i, g.wires i = j
          · simp only [h, ↓reduceDIte, Function.comp_apply, h.choose_spec]
          · simp [h]
        right_inv := fun ⟨x, r⟩ ↦ Prod.ext
          (funext fun i ↦ by
            have h : ∃ i', g.wires i' = g.wires i := ⟨i, rfl⟩
            simp only [Function.comp_apply, h, ↓reduceDIte]
            exact congrArg x (g.wires.injective h.choose_spec))
          (funext fun ⟨j, hj⟩ ↦ by simp [show ¬ ∃ i, g.wires i = j from fun ⟨i, hi⟩ ↦ hj i hi]) }
    have hglue_inv (z x : Fin g.arity → Bool)
        (r : {j : Fin m // ∀ i, g.wires i ≠ j} → Bool) :
        glue g.wires z (compEquiv.symm (x, r)) = compEquiv.symm (z, r) := by
      funext j
      by_cases h : ∃ i, g.wires i = j
      · rcases h with ⟨i, rfl⟩
        rw [glue_apply_emb]
        have h' : ∃ i', g.wires i' = g.wires i := ⟨i, rfl⟩
        dsimp [compEquiv]; simp only [h', ↓reduceDIte]
        exact congrArg z (g.wires.injective h'.choose_spec).symm
      · push Not at h
        rw [glue_of_not g.wires _ _ h]
        dsimp [compEquiv]; simp [show ¬ ∃ i, g.wires i = j from fun ⟨i, hi⟩ ↦ h i hi]
    change (∑ y : Fin m → Bool,
      ‖(g.gate (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y))).ofLp (y ∘ g.wires)‖ ^ 2) = _
    rw [Fintype.sum_equiv compEquiv _
        (fun p ↦ ‖(g.gate (WithLp.toLp 2 fun z ↦
          ψ.ofLp (compEquiv.symm (z, p.2)))).ofLp p.1‖ ^ 2)
        (fun y ↦ by
          have hy : y = compEquiv.symm (compEquiv y) := (compEquiv.symm_apply_apply y).symm
          have harg : (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y)) =
              (WithLp.toLp 2 fun z ↦ ψ.ofLp (compEquiv.symm (z, (compEquiv y).2))) := by
            ext z
            change ψ.ofLp (glue g.wires z y) = ψ.ofLp (compEquiv.symm (z, (compEquiv y).2))
            conv_lhs => rw [hy]
            rw [hglue_inv]
          rw [harg]; rfl),
      Fintype.sum_equiv compEquiv (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
        (fun p ↦ ‖ψ.ofLp (compEquiv.symm p)‖ ^ 2)
        (fun y ↦ by rw [compEquiv.symm_apply_apply]),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ ↦ ?_
    have hnorm := congrArg (· ^ 2)
      (g.gate.norm_map (WithLp.toLp 2 fun z ↦ ψ.ofLp (compEquiv.symm (z, r))))
    simpa only [EuclideanSpace.norm_sq_eq] using hnorm
private theorem PlacedGate.eval_mapWires_embedState {n m : ℕ} (emb : Fin n ↪ Fin m)
    (bg : Fin m → Bool) (g : PlacedGate n) (ψ : Qubits n) :
    (g.mapWires emb).eval (embedState emb bg ψ) = embedState emb bg (g.eval ψ) := by
  classical
  ext y; rw [embedState_apply]
  change (g.gate (WithLp.toLp 2 fun z ↦
      (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y))).ofLp (y ∘ (g.wires.trans emb)) = _
  have hagree_iff (z : Fin g.arity → Bool) :
      AgreeOff emb (glue (g.wires.trans emb) z y) bg ↔ AgreeOff emb y bg := by
    constructor <;> intro ha j hj
    · have hnot : ∀ i : Fin g.arity, (g.wires.trans emb) i ≠ j := fun i ↦ hj (g.wires i)
      exact (glue_of_not (g.wires.trans emb) z y hnot).symm.trans (ha j hj)
    · have hnot : ∀ i : Fin g.arity, (g.wires.trans emb) i ≠ j := fun i ↦ hj (g.wires i)
      exact (glue_of_not (g.wires.trans emb) z y hnot).trans (ha j hj)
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
      · push Not at hk
        change glue (g.wires.trans emb) z y (emb k) = _
        rw [glue_of_not _ _ _ fun i hi ↦ hk i (emb.injective hi), glue_of_not _ _ _ hk]; rfl
    rw [hslice]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    have hzero :
        (WithLp.toLp 2 fun z ↦ (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y)) = 0 := by
      ext z; change (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y) = 0
      rw [embedState_apply, ite_eq_right_iff.mpr fun h ↦ (ha ((hagree_iff z).mp h)).elim]
    rw [hzero, map_zero]; rfl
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
theorem Circuit.ofCodes_nil (m : ℕ) : Circuit.ofCodes m [] = [] := rfl
/-- Relabel all wire indices in a circuit along `emb`. -/
@[expose] def Circuit.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (C : Circuit n) : Circuit m :=
  C.map (PlacedGate.mapWires emb)
/-- Evaluate a quantum circuit as a linear isometry on `Qubits m`. -/
@[expose] noncomputable def Circuit.eval {m : ℕ} : Circuit m → (Qubits m →ₗᵢ[ℂ] Qubits m)
  | [] => LinearIsometry.id
  | g :: gs => (Circuit.eval gs).comp g.eval
theorem Circuit.eval_nil {m : ℕ} (ψ : Qubits m) :
    Circuit.eval ([] : Circuit m) ψ = ψ := rfl
private theorem Circuit.eval_mapWires_embedState {n m : ℕ} (emb : Fin n ↪ Fin m)
    (bg : Fin m → Bool) (C : Circuit n) (ψ : Qubits n) :
    Circuit.eval (C.mapWires emb) (embedState emb bg ψ) =
      embedState emb bg (Circuit.eval C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circuit.mapWires, List.map_cons, Circuit.eval, LinearIsometry.coe_comp,
      Function.comp_apply, PlacedGate.eval_mapWires_embedState]
    exact ih (g.eval ψ)
/-- Run a quantum circuit starting from computational basis state `|x⟩`. -/
@[expose] noncomputable def Circuit.run {m : ℕ} (C : Circuit m) (x : Fin m → Bool) : Qubits m :=
  Circuit.eval C (ket x)
/-- Acceptance probability of a circuit on classical basis input `x`. -/
@[expose] noncomputable def acceptProb {m : ℕ} (C : Circuit m) (x : Fin m → Bool) : ℝ :=
  measureProb (Circuit.run C x) (accepting m)
/-- Pair-token sequence for a single `GateCode`:
`(false, b)` followed by `0`-terminated unary wire blocks `(true, true)^w ++ [(true, false)]`. -/
@[expose] def gatePairs (g : GateCode) : List (Bool × Bool) :=
  (false, g.1) :: (g.2.1 :: g.2.2).flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]
/-- Flatten a list of bit pairs to `List Bool`. -/
@[expose] def pairBits (ps : List (Bool × Bool)) : List Bool :=
  ps.flatMap fun p ↦ [p.1, p.2]
theorem pairBits_append (ps qs : List (Bool × Bool)) :
    pairBits (ps ++ qs) = pairBits ps ++ pairBits qs := List.flatMap_append
private theorem length_pairBits (ps : List (Bool × Bool)) :
    (pairBits ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => rw [pairBits, List.flatMap_cons, List.length_append, ← pairBits, ih]; simp; omega
private theorem pairBits_getD_even (ps : List (Bool × Bool)) (i : ℕ) :
    (pairBits ps).getD (2 * i) false = (ps.getD i (false, false)).1 := by
  induction ps generalizing i with
  | nil => simp [pairBits]
  | cons p ps ih =>
    cases i with
    | zero => simp [pairBits]
    | succ i => simpa [pairBits, show 2 * (i + 1) = 2 * i + 2 by omega] using ih i
private theorem pairBits_getD_odd (ps : List (Bool × Bool)) (i : ℕ) :
    (pairBits ps).getD (2 * i + 1) false = (ps.getD i (false, false)).2 := by
  induction ps generalizing i with
  | nil => simp [pairBits]
  | cons p ps ih =>
    cases i with
    | zero => simp [pairBits]
    | succ i => simpa [pairBits, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using ih i
private def unpairBits : List Bool → List (Bool × Bool)
  | a :: b :: rest => (a, b) :: unpairBits rest
  | _ => []
private theorem unpairBits_pairBits (ps : List (Bool × Bool)) : unpairBits (pairBits ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [pairBits, List.flatMap_cons, ← pairBits]; simp [unpairBits, ih]
private def parseWire (ps : List (Bool × Bool)) : Option (ℕ × List (Bool × Bool)) :=
  match ps with
  | (true, true) :: rest => (parseWire rest).map fun p ↦ (p.1 + 1, p.2)
  | (true, false) :: rest => some (0, rest)
  | _ => none
private theorem parseWire_block (w : ℕ) (rest : List (Bool × Bool)) :
    parseWire (List.replicate w (true, true) ++ (true, false) :: rest) = some (w, rest) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, parseWire, ih]
private def parseWires : ℕ → List (Bool × Bool) → List ℕ × List (Bool × Bool)
  | 0, ps => ([], ps)
  | n + 1, ps =>
    match parseWire ps with
    | some (w, rest) => let p := parseWires n rest; (w :: p.1, p.2)
    | none => ([], ps)
private theorem parseWires_eq (ws : List ℕ) (rest : List (Bool × Bool))
    (hrest : match rest with | (true, _) :: _ => False | _ => True) :
    ∀ k, ws.length ≤ k →
      parseWires k ((ws.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) ++ rest) =
        (ws, rest) := by
  induction ws with
  | nil =>
    intro k _; cases k with
    | zero => rfl
    | succ k => cases rest with
      | nil => rfl | cons p ps => rcases p with ⟨_ | _, _⟩ <;> [rfl; exact hrest.elim]
  | cons w ws ih =>
    intro k hk; cases k with
    | zero => simp at hk
    | succ k =>
      have h1 : (List.replicate w (true, true) ++ [(true, false)]) ++
          ((ws.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) ++ rest) =
          List.replicate w (true, true) ++ (true, false) ::
            ((ws.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) ++ rest) := by
        simp [List.append_assoc]
      rw [List.flatMap_cons, List.append_assoc, h1, parseWires, parseWire_block]
      dsimp only; rw [ih k (by simpa using hk)]
private def parseGates : ℕ → List (Bool × Bool) → List GateCode
  | 0, _ => []
  | n + 1, (false, b) :: rest =>
    match parseWire rest with
    | some (t, rest') => let p := parseWires rest'.length rest'; (b, t, p.1) :: parseGates n p.2
    | none => []
  | _ + 1, _ => []
private theorem length_wires_le (ws : List ℕ) :
    ws.length ≤ (ws.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]).length := by
  induction ws with | nil => simp | cons _ _ ih => simp [List.flatMap_cons]; omega
private theorem parseGates_eq (gs : List GateCode) :
    ∀ k, gs.length ≤ k → parseGates k (gs.flatMap gatePairs) = gs := by
  induction gs with
  | nil => intro k _; cases k <;> rfl
  | cons g gs ih =>
    intro k hk; cases k with
    | zero => simp at hk
    | succ k =>
      rcases g with ⟨b, t, cs⟩
      have hrest : match gs.flatMap gatePairs with | (true, _) :: _ => False | _ => True := by
        cases gs with | nil => trivial | cons g' gs' => simp [gatePairs]
      have h1 : ((b, t, cs) :: gs).flatMap gatePairs =
          (false, b) :: (List.replicate t (true, true) ++ (true, false) ::
            ((cs.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) ++
              gs.flatMap gatePairs)) := by simp [gatePairs, List.flatMap_cons, List.append_assoc]
      rw [h1, parseGates, parseWire_block]; dsimp only
      have hlen : cs.length ≤
          ((cs.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) ++
            gs.flatMap gatePairs).length :=
        (length_wires_le cs).trans (by rw [List.length_append]; exact Nat.le_add_right _ _)
      rw [parseWires_eq cs _ hrest _ hlen, ih k (by simpa using hk)]
/-- Injective binary encoding of a list of gate codes. -/
@[expose] def encGateList : List GateCode ↪ List Bool where
  toFun gs := pairBits (gs.flatMap gatePairs)
  inj' gs₁ gs₂ h := by
    have hp : gs₁.flatMap gatePairs = gs₂.flatMap gatePairs := by
      simpa only [unpairBits_pairBits] using congrArg unpairBits h
    have h1 := parseGates_eq gs₁ (max gs₁.length gs₂.length) (le_max_left _ _)
    have h2 := parseGates_eq gs₂ (max gs₁.length gs₂.length) (le_max_right _ _)
    rw [← h1, hp, h2]
/-- Polynomial-time uniform family of quantum circuits over `{H, NOT, CNOT, Toffoli}`. -/
structure UniformCircuitFamily where
  /-- Number of qubits on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Gate list emitted for inputs of length `n`. -/
  gates : ℕ → List GateCode
  /-- Width is computable in polynomial time from `n` in unary. -/
  computableInPolyTime_width : MultiTapePolyTime width encUnary encUnary
  /-- Gate list is computable in polynomial time from `n` in unary. -/
  computableInPolyTime_gates : MultiTapePolyTime gates encUnary encGateList
  /-- Input bits fit inside the register. -/
  le_width : ∀ n, n ≤ width n
  /-- Output qubit `0` is always present. -/
  width_pos : ∀ n, 0 < width n
  /-- Every emitted gate is well formed on `width n` qubits. -/
  wellFormed : ∀ n, ∀ g ∈ gates n, WellFormed (width n) g
/-- Acceptance probability of a uniform circuit family on bitstring `x`. -/
@[expose]
noncomputable def UniformCircuitFamily.acceptProb (F : UniformCircuitFamily) (x : List Bool) : ℝ :=
  DensityQuadForm.acceptProb
    (Circuit.ofCodes (F.width x.length) (F.gates x.length))
    (inputState (F.width x.length) x)
/-- Bounded-error quantum polynomial time (`BQP`) over an injective binary encoding `enc`. -/
@[expose] def BQP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ F : UniformCircuitFamily, ∀ a : α,
    (a ∈ L → 2 / 3 ≤ F.acceptProb (enc a)) ∧ (a ∉ L → F.acceptProb (enc a) ≤ 1 / 3)}
/-- Polynomial-time uniform family of quantum verifiers taking a quantum witness/advice register. -/
structure UniformVerifierFamily extends UniformCircuitFamily where
  /-- Number of witness/advice qubits on inputs of length `n`. -/
  witnessLength : ℕ → ℕ
  /-- Witness length is computable in polynomial time from `n` in unary. -/
  computableInPolyTime_witnessLength : MultiTapePolyTime witnessLength encUnary encUnary
  /-- Input and witness registers fit inside `width n`. -/
  add_witnessLength_le : ∀ n, n + witnessLength n ≤ width n
/-- Wire embedding placing the `witnessLength n` witness qubits at positions `n, …, n + m - 1`. -/
@[expose] def UniformVerifierFamily.witnessQubits (V : UniformVerifierFamily) (n : ℕ) :
    Fin (V.witnessLength n) ↪ Fin (V.width n) where
  toFun i := ⟨n + i.val, by have := V.add_witnessLength_le n; omega⟩
  inj' i j hij := Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
@[simp] theorem witnessQubits_apply_val (V : UniformVerifierFamily) (n : ℕ)
    (i : Fin (V.witnessLength n)) : (V.witnessQubits n i).val = n + i.val := rfl
/-- Acceptance probability of a uniform quantum verifier on input `x` and witness state `ψ`. -/
@[expose]
noncomputable def UniformVerifierFamily.acceptProb (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) : ℝ :=
  measureProb
    (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
    (accepting (V.width x.length))
/-- Promote a `UniformCircuitFamily` to a `UniformVerifierFamily` with a `0`-qubit witness. -/
def UniformVerifierFamily.ofCircuitFamily (F : UniformCircuitFamily) : UniformVerifierFamily where
  toUniformCircuitFamily := F
  witnessLength := fun _ ↦ 0
  computableInPolyTime_witnessLength := computableInPolyTime_const encUnary encUnary 0
  add_witnessLength_le := fun n ↦ by simpa using F.le_width n
private theorem UniformVerifierFamily.acceptProb_ofCircuitFamily (F : UniformCircuitFamily)
    (x : List Bool)
    (ψ : Qubits ((UniformVerifierFamily.ofCircuitFamily F).witnessLength x.length)) :
    (UniformVerifierFamily.ofCircuitFamily F).acceptProb x ψ = ‖ψ‖ ^ 2 * F.acceptProb x := by
  classical
  let z0 : Fin ((UniformVerifierFamily.ofCircuitFamily F).witnessLength x.length) → Bool :=
    fun i ↦ False.elim (by have := i.isLt; change i.val < 0 at this; omega)
  have hemb : embedState ((UniformVerifierFamily.ofCircuitFamily F).witnessQubits x.length)
      (inputState ((UniformVerifierFamily.ofCircuitFamily F).width x.length) x) ψ =
      ψ.ofLp z0 •
        ket (inputState ((UniformVerifierFamily.ofCircuitFamily F).width x.length) x) := by
    ext y
    rw [embedState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hagree : AgreeOff ((UniformVerifierFamily.ofCircuitFamily F).witnessQubits x.length)
        y (inputState ((UniformVerifierFamily.ofCircuitFamily F).width x.length) x) ↔
        y = inputState ((UniformVerifierFamily.ofCircuitFamily F).width x.length) x := by
      constructor
      · intro h; funext j
        exact h j fun i ↦ False.elim (by have := i.isLt; change i.val < 0 at this; omega)
      · rintro rfl j _; rfl
    by_cases hy : y = inputState ((UniformVerifierFamily.ofCircuitFamily F).width x.length) x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hagree.mpr hy)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hy).elim, mul_one]
      exact congrArg ψ.ofLp (funext fun i ↦
        False.elim (by have := i.isLt; change i.val < 0 at this; omega))
    · rw [ite_eq_right_iff.mpr fun h ↦ (hy (hagree.mp h)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hy h).elim, mul_zero]
  have hnorm : ‖ψ‖ ^ 2 = ‖ψ.ofLp z0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_eq_single z0
      (fun g _ hne ↦ False.elim (hne (funext fun i ↦
        False.elim (by have := i.isLt; change i.val < 0 at this; omega))))
      (by simp)
  rw [UniformVerifierFamily.acceptProb, hemb, map_smul, UniformCircuitFamily.acceptProb,
    DensityQuadForm.acceptProb, Circuit.run, measureProb, measureProb, hnorm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rfl
/-! #### Polynomial-time combinators for `encUnary` and wire-shifting on `encGateList` -/
private theorem poly_unary_to_unit {f : ℕ → ℕ} (hf : MultiTapePolyTime f encUnary encUnary) :
    ComputableInPolyTime unaryUnit unaryUnit f :=
  (instHasCslibEncodingUnary.to_cslib.comp hf).comp instHasCslibEncodingUnary.of_cslib
private theorem poly_unit_to_unary {f : ℕ → ℕ} (hf : ComputableInPolyTime unaryUnit unaryUnit f) :
    MultiTapePolyTime f encUnary encUnary :=
  (instHasCslibEncodingUnary.of_cslib.comp hf).comp instHasCslibEncodingUnary.to_cslib
private theorem multiTapePolyTime_add_unary {f g : ℕ → ℕ}
    (hf : MultiTapePolyTime f encUnary encUnary) (hg : MultiTapePolyTime g encUnary encUnary) :
    MultiTapePolyTime (fun n ↦ f n + g n) encUnary encUnary :=
  poly_unit_to_unary (polyTime_add (poly_unary_to_unit hf) (poly_unary_to_unit hg))
private def isTruePair (bs : List Bool) (i : ℕ) : Bool :=
  bs.getD (2 * i) false && bs.getD (2 * i + 1) false
private def shiftPairChunk (bs : List Bool) (cut delta i : ℕ) : List Bool :=
  let b0 := bs.getD (2 * i) false; let b1 := bs.getD (2 * i + 1) false
  if b0 && !b1 then
    if decide (cut ≤ i) && (List.range cut).all (fun j ↦ isTruePair bs (i - 1 - j)) then
      List.replicate (2 * delta) true ++ [true, false]
    else [true, false]
  else [b0, b1]
private def shiftPair (ps : List (Bool × Bool)) (cut delta i : ℕ) : List (Bool × Bool) :=
  let p := ps.getD i (false, false)
  if p.1 && !p.2 then
    if decide (cut ≤ i) && (List.range cut).all (fun j ↦
        let q := ps.getD (i - 1 - j) (false, false); q.1 && q.2) then
      List.replicate delta (true, true) ++ [(true, false)]
    else [(true, false)]
  else [p]
private theorem pairBits_replicate_true (delta : ℕ) :
    pairBits (List.replicate delta (true, true)) = List.replicate (2 * delta) true := by
  induction delta with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, pairBits, List.flatMap_cons, ← pairBits, ih,
      show 2 * (d + 1) = (2 * d + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]; rfl
private theorem shiftPairChunk_eq_pairBits (ps : List (Bool × Bool)) (cut delta i : ℕ) :
    shiftPairChunk (pairBits ps) cut delta i = pairBits (shiftPair ps cut delta i) := by
  simp only [shiftPairChunk, shiftPair, isTruePair, pairBits_getD_even, pairBits_getD_odd]
  split_ifs
  · rw [pairBits_append, pairBits_replicate_true]; rfl
  · rfl
  · rfl
private theorem list_all_congr_eq {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with | nil => rfl | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
private theorem shiftPair_append (u v : List (Bool × Bool))
    (hlast : u = [] ∨ ∃ pref p, u = pref ++ [p] ∧ (p.1 && p.2) = false) (cut delta : ℕ) :
    (List.range (u ++ v).length).flatMap (shiftPair (u ++ v) cut delta) =
      (List.range u.length).flatMap (shiftPair u cut delta) ++
      (List.range v.length).flatMap (shiftPair v cut delta) := by
  rw [List.length_append, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < u.length := List.mem_range.mp hi
    have hget : ∀ k < u.length, (u ++ v).getD k (false, false) = u.getD k (false, false) :=
      fun k hk ↦ by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
    simp only [shiftPair, hget i hi']; congr 1
    by_cases hci : cut ≤ i
    · simp only [hci, decide_true, Bool.true_and]; congr 2
      refine list_all_congr_eq fun j hj ↦ ?_
      have hj' : j < cut := List.mem_range.mp hj; rw [hget (i - 1 - j) (by omega)]
    · simp [hci]
  · refine List.flatMap_congr fun i _ ↦ ?_
    have hgetR : ∀ k, (u ++ v).getD (u.length + k) (false, false) = v.getD k (false, false) :=
      fun k ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [shiftPair, hgetR i]
    have hcond :
        (decide (cut ≤ u.length + i) &&
          (List.range cut).all fun j ↦
            let q := (u ++ v).getD (u.length + i - 1 - j) (false, false); q.1 && q.2) =
        (decide (cut ≤ i) &&
          (List.range cut).all fun j ↦
            let q := v.getD (i - 1 - j) (false, false); q.1 && q.2) := by
      by_cases hci : cut ≤ i
      · have hcm : cut ≤ u.length + i := by omega
        simp only [hci, hcm, decide_true, Bool.true_and]
        refine list_all_congr_eq fun j hj ↦ ?_
        have hj' : j < cut := List.mem_range.mp hj
        rw [show u.length + i - 1 - j = u.length + (i - 1 - j) by omega, hgetR]
      · simp only [hci, decide_false, Bool.false_and]
        by_cases hcm : cut ≤ u.length + i
        · simp only [hcm, decide_true, Bool.true_and, List.all_eq_false]
          refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
          have hupos : 0 < u.length := by omega
          rw [show u.length + i - 1 - i = u.length - 1 by omega]
          rcases hlast with rfl | ⟨pref, p, rfl, hp⟩
          · simp at hupos
          · have h1 : (pref ++ [p] ++ v).getD ((pref ++ [p]).length - 1) (false, false) = p := by
              simp [List.append_assoc, List.getD_eq_getElem?_getD]
            rw [h1]; simp [hp]
        · simp [hcm]
    rw [hcond]
private theorem shiftPair_wire (w cut delta : ℕ) :
    let blk := List.replicate w (true, true) ++ [(true, false)]
    (List.range blk.length).flatMap (shiftPair blk cut delta) =
      List.replicate (if w < cut then w else w + delta) (true, true) ++ [(true, false)] := by
  dsimp only
  set blk := List.replicate w (true, true) ++ [(true, false)]
  have hlen : blk.length = w + 1 := by simp [blk]
  rw [hlen, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hpref : (List.range w).flatMap (shiftPair blk cut delta) =
      List.replicate w (true, true) := by
    have hconst : ∀ i ∈ List.range w, shiftPair blk cut delta i = [(true, true)] := by
      intro i hi; have hi' : i < w := List.mem_range.mp hi
      have hget : blk.getD i (false, false) = (true, true) := by
        simp [blk, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show i < (List.replicate w (true, true)).length by simpa), hi']
      rw [shiftPair, hget]; rfl
    rw [List.flatMap_congr hconst]; clear hconst hlen blk
    induction w with
    | zero => rfl
    | succ w ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl
  rw [hpref]
  have hgetw : blk.getD w (false, false) = (true, false) := by
    simp [blk, List.getD_eq_getElem?_getD]
  have hall : ∀ j < w, let q := blk.getD (w - 1 - j) (false, false); q.1 && q.2 = true := by
    intro j hj; have hlt : w - 1 - j < w := by omega
    have hget : blk.getD (w - 1 - j) (false, false) = (true, true) := by
      simp [blk, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show w - 1 - j < (List.replicate w (true, true)).length by
          simpa), hlt]
    dsimp only; rw [hget]; rfl
  simp only [shiftPair, hgetw, Bool.not_false, Bool.and_self, ↓reduceIte]
  by_cases hwc : w < cut
  · simp [hwc, show ¬ cut ≤ w by omega]
  · have hle : cut ≤ w := by omega
    have hall' : (List.range cut).all (fun j ↦
        let q := blk.getD (w - 1 - j) (false, false); q.1 && q.2) = true :=
      List.all_eq_true.mpr fun j hj ↦ hall j (by have := List.mem_range.mp hj; omega)
    simp only [hwc, hle, decide_true, hall', Bool.and_self, ↓reduceIte]
    rw [← List.append_assoc, ← List.replicate_add]
private theorem shiftPairChunk_gateList (gs : List GateCode) (cut delta : ℕ) :
    let sw := fun w ↦ if w < cut then w else w + delta
    let sg := fun g : GateCode ↦ (g.1, sw g.2.1, g.2.2.map sw)
    (List.range ((encGateList gs).length / 2)).flatMap (shiftPairChunk (encGateList gs) cut delta) =
      encGateList (gs.map sg) := by
  dsimp only
  change (List.range ((pairBits (gs.flatMap gatePairs)).length / 2)).flatMap
      (shiftPairChunk (pairBits (gs.flatMap gatePairs)) cut delta) =
    pairBits ((gs.map fun g ↦ (g.1, if g.2.1 < cut then g.2.1 else g.2.1 + delta,
      g.2.2.map fun w ↦ if w < cut then w else w + delta)).flatMap gatePairs)
  rw [length_pairBits, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have hconv : (List.range (gs.flatMap gatePairs).length).flatMap
      (shiftPairChunk (pairBits (gs.flatMap gatePairs)) cut delta) =
      pairBits ((List.range (gs.flatMap gatePairs).length).flatMap
        (shiftPair (gs.flatMap gatePairs) cut delta)) := by
    rw [List.flatMap_congr fun i _ ↦ shiftPairChunk_eq_pairBits _ _ _ i]
    simp only [pairBits, List.flatMap_assoc]
  rw [hconv]; congr 1; clear hconv
  have hwireList : ∀ ws : List ℕ,
      let s := ws.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]
      (List.range s.length).flatMap (shiftPair s cut delta) =
        (ws.map fun w ↦ if w < cut then w else w + delta).flatMap fun w ↦
          List.replicate w (true, true) ++ [(true, false)] := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih =>
      dsimp only at ih ⊢
      rw [List.flatMap_cons, List.map_cons, List.flatMap_cons,
        shiftPair_append _ _ (Or.inr ⟨List.replicate w (true, true), (true, false), rfl, rfl⟩),
        shiftPair_wire, ih]
  have hgate : ∀ g : GateCode,
      (List.range (gatePairs g).length).flatMap (shiftPair (gatePairs g) cut delta) =
        gatePairs (g.1, if g.2.1 < cut then g.2.1 else g.2.1 + delta,
          g.2.2.map fun w ↦ if w < cut then w else w + delta) := by
    rintro ⟨b, t, cs⟩
    have hgp : gatePairs (b, t, cs) = [(false, b)] ++
        ((t :: cs).flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) := rfl
    rw [hgp, shiftPair_append [(false, b)] _ (Or.inr ⟨[], (false, b), rfl, rfl⟩),
      hwireList (t :: cs)]
    rfl
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons]
    have hlast_g : gatePairs g = [] ∨
        ∃ pref p, gatePairs g = pref ++ [p] ∧ (p.1 && p.2) = false := by
      rcases g with ⟨b, t, cs⟩
      have hws : ∀ ws : List ℕ, ws ≠ [] →
          ∃ pref, (ws.flatMap fun w ↦ List.replicate w (true, true) ++ [(true, false)]) =
            pref ++ [(true, false)] := by
        intro ws hne; induction ws with
        | nil => exact (hne rfl).elim
        | cons w ws ihw =>
          cases ws with
          | nil => exact ⟨List.replicate w (true, true), by simp⟩
          | cons _ _ =>
            obtain ⟨pref, hpref⟩ := ihw (List.cons_ne_nil _ _)
            exact ⟨(List.replicate w (true, true) ++ [(true, false)]) ++ pref, by
              simp [List.flatMap_cons, hpref, List.append_assoc]⟩
      obtain ⟨pref, hpref⟩ := hws (t :: cs) (List.cons_ne_nil _ _)
      exact Or.inr ⟨(false, b) :: pref, (true, false), by simp [gatePairs, hpref], rfl⟩
    rw [shiftPair_append _ _ hlast_g, hgate g, ih]
private theorem computableInPolyTime_shiftGateList {fgs : ℕ → List GateCode}
    {fcut fdelta : ℕ → ℕ}
    (hfgs : MultiTapePolyTime fgs encUnary encGateList)
    (hfcut : MultiTapePolyTime fcut encUnary encUnary)
    (hfdelta : MultiTapePolyTime fdelta encUnary encUnary) :
    MultiTapePolyTime
      (fun n ↦ (fgs n).map fun g ↦
        (g.1, if g.2.1 < fcut n then g.2.1 else g.2.1 + fdelta n,
          g.2.2.map fun w ↦ if w < fcut n then w else w + fdelta n))
      encUnary encGateList := by
  have hgs : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n ↦ encGateList (fgs n)) :=
    computableInPolyTime_of_encode_eq (instHasCslibEncodingUnary.to_cslib.comp hfgs) (fun _ ↦ rfl)
  have hcut : ComputableInPolyTime unaryUnit unaryUnit fcut := poly_unary_to_unit hfcut
  have hdelta : ComputableInPolyTime unaryUnit unaryUnit fdelta := poly_unary_to_unit hfdelta
  let enc1 := encodeProdList unaryUnit unaryUnit
  let hn1 : ComputableInPolyTime enc1 unaryUnit Prod.fst := computableInPolyTime_fst _ _
  let hi1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  let hbs1 := hn1.comp hgs; let hcut1 := hn1.comp hcut; let hdelta1 := hn1.comp hdelta
  let hb0 := polyTime_list_getD hbs1 (polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hi1)
  let hb1 := polyTime_list_getD hbs1
    (polyTime_add (polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hi1)
      (computableInPolyTime_const _ unaryUnit 1))
  let hcond1 := hb0.and hb1.not
  let enc2 := encodeProdList enc1 unaryUnit
  let hp2 : ComputableInPolyTime enc2 enc1 Prod.fst := computableInPolyTime_fst _ _
  let hj2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := computableInPolyTime_snd _ _
  let hbs2 := hp2.comp hbs1
  let hidx2 := polyTime_sub (polyTime_sub (hp2.comp hi1) (computableInPolyTime_const _ unaryUnit 1))
    hj2
  let hpair2 : ComputableInPolyTime enc2 encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ isTruePair (encGateList (fgs q.1.1)) (q.1.2 - 1 - q.2)) :=
    (polyTime_list_getD hbs2 (polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hidx2)).and
      (polyTime_list_getD hbs2
        (polyTime_add (polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hidx2)
          (computableInPolyTime_const _ unaryUnit 1)))
  have hcond2 := (polyTime_le hcut1 hi1).and (hcut1.forall_lt hpair2)
  have hshiftChunk : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ shiftPairChunk (encGateList (fgs p.1)) (fcut p.1) (fdelta p.1) p.2) :=
    ComputableInPolyTime.ite hcond1
      (ComputableInPolyTime.ite hcond2
        (polyTime_list_append
          (polyTime_list_replicate
            (polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hdelta1)
            (computableInPolyTime_const _ encodeBool true))
          (computableInPolyTime_const _ id [true, false]))
        (computableInPolyTime_const _ id [true, false]))
      (polyTime_list_cons hb0 (polyTime_list_cons hb1 (computableInPolyTime_const _ id [])))
  have hhalf : ComputableInPolyTime unaryUnit unaryUnit
      (fun n ↦ (encGateList (fgs n)).length / 2) :=
    polyTime_div (hgs.comp (computableInPolyTime_length _)) (computableInPolyTime_const _ _ 2)
  exact computableInPolyTime_of_encode_eq
    (instHasCslibEncodingUnary.of_cslib.comp (hhalf.build_flatMap_bool hshiftChunk))
    fun n ↦ (shiftPairChunk_gateList (fgs n) (fcut n) (fdelta n)).symm
private theorem list_filterMap_congr {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self]
    cases g a <;> simp [ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
end DensityQuadForm
open DensityQuadForm

/-! ### 1. Density-matrix quadratic forms and spectral convex decomposition -/
/-- Outcome expectation `Re ∑_{u, v} ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ` of a linear map `L`
applied to a mixed state `ρ` on computational basis `ι`. -/
noncomputable def densityQuadForm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ρ : Matrix ι ι ℂ) : ℝ :=
  RCLike.re (∑ u : ι, ∑ v : ι, ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ)
/-- On the zero linear map, `densityQuadForm` vanishes identically. -/
@[simp]
theorem densityQuadForm_zero_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ρ : Matrix ι ι ℂ) :
    densityQuadForm (0 : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) ρ = 0 := by
  simp [densityQuadForm]
/-- Post-composing `L` with a linear isometry leaves `densityQuadForm` unchanged. -/
theorem densityQuadForm_comp_linearIsometry {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂]
    (e : EuclideanSpace ℂ κ₁ →ₗᵢ[ℂ] EuclideanSpace ℂ κ₂)
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ₁) (ρ : Matrix ι ι ℂ) :
    densityQuadForm (e.toLinearMap ∘ₗ L) ρ = densityQuadForm L ρ := by
  dsimp [densityQuadForm]; congr 1
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by simp [LinearIsometry.inner_map_map]
/-- On a pure state `pureState ψ = |ψ⟩⟨ψ|`, `densityQuadForm L` equals `‖L ψ‖ ^ 2`. -/
@[simp]
theorem densityQuadForm_pureState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ ι) :
    densityQuadForm L (pureState ψ) = ‖L ψ‖ ^ 2 := by
  have hsum :
      (∑ u : ι, ∑ v : ι, pureState ψ u v * ⟪L (ket v), L (ket u)⟫_ℂ) = ⟪L ψ, L ψ⟫_ℂ := by
    conv_rhs => rw [← sum_smul_ket ψ]
    rw [map_sum, sum_inner, sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, pureState_apply]
    simp only [Complex.star_def]; ring
  rw [densityQuadForm, hsum, inner_self_eq_norm_sq]
theorem densityQuadForm_add {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ρ σ : Matrix ι ι ℂ) :
    densityQuadForm L (ρ + σ) = densityQuadForm L ρ + densityQuadForm L σ := by
  simp only [densityQuadForm, Matrix.add_apply, add_mul, sum_add_distrib, map_add]
theorem densityQuadForm_smul_real {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (r : ℝ) (ρ : Matrix ι ι ℂ) :
    densityQuadForm L ((r : ℂ) • ρ) = r * densityQuadForm L ρ := by
  rw [densityQuadForm, densityQuadForm]
  set s : ℂ := ∑ u : ι, ∑ v : ι, ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ
  have h : (∑ u : ι, ∑ v : ι, ((r : ℂ) • ρ) u v * ⟪L (ket v), L (ket u)⟫_ℂ) = (r : ℂ) * s := by
    dsimp [s]; rw [mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]; exact sum_congr rfl fun v _ ↦ mul_assoc _ _ _
  rw [h]; exact Complex.re_ofReal_mul r s
theorem densityQuadForm_sum_real {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (s : Finset α)
    (w : α → ℝ) (σ : α → Matrix ι ι ℂ) :
    densityQuadForm L (∑ a ∈ s, (w a : ℂ) • σ a) = ∑ a ∈ s, w a * densityQuadForm L (σ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [densityQuadForm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, densityQuadForm_add, densityQuadForm_smul_real, ih]
/-- **Spectral convex decomposition of density matrices**: every density matrix `ρ` on `ℂ^ι` is a
convex combination `∑ i : ι, (w i : ℂ) • pureState (b i)` of orthonormal unit vectors `b :
OrthonormalBasis ι ℂ _` with `w i ≥ 0` and `∑ i, w i = 1`. -/
theorem exists_convex_pureState_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (w : ι → ℝ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ρ = ∑ i : ι, (w i : ℂ) • pureState (b i) := by
  classical
  have hH := hρ.posSemidef.isHermitian
  have hspec : ρ = ∑ i : ι, (hH.eigenvalues i : ℂ) • pureState (hH.eigenvectorBasis i) := by
    ext u v
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      hH.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply,
      smul_eq_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    change ((hH.eigenvectorBasis i).ofLp u : ℂ) * (hH.eigenvalues i : ℂ) *
        star ((hH.eigenvectorBasis i).ofLp v) =
      (hH.eigenvalues i : ℂ) *
        (((hH.eigenvectorBasis i).ofLp u : ℂ) * star ((hH.eigenvectorBasis i).ofLp v))
    ring
  refine ⟨hH.eigenvalues, hH.eigenvectorBasis, hρ.posSemidef.eigenvalues_nonneg, ?_, hspec⟩
  have htr := congrArg (fun M : Matrix ι ι ℂ ↦ RCLike.re M.trace) hspec
  rw [hρ.trace_eq_one, RCLike.one_re, trace_sum, map_sum] at htr
  refine (sum_congr rfl fun i _ ↦ ?_).trans htr.symm
  rw [trace_smul, smul_eq_mul, trace_pureState, hH.eigenvectorBasis.orthonormal.1 i]; simp
/-- On any density matrix `ρ`, `densityQuadForm L ρ` is nonnegative. -/
theorem densityQuadForm_nonneg_of_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ densityQuadForm L ρ := by
  obtain ⟨w, b, hw, -, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real]
  exact sum_nonneg fun i _ ↦ by rw [densityQuadForm_pureState]; positivity [hw i]
/-- Pointwise comparison of pure-state squared norms lifts to `densityQuadForm` on all density
matrices. -/
theorem densityQuadForm_le_of_isDensityMatrix {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ₁] [Fintype κ₂]
    (L₁ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ₁)
    (L₂ : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ₂)
    (hle : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ‖L₁ ψ‖ ^ 2 ≤ ‖L₂ ψ‖ ^ 2)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    densityQuadForm L₁ ρ ≤ densityQuadForm L₂ ρ := by
  obtain ⟨w, b, hw, -, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real, densityQuadForm_sum_real]
  refine sum_le_sum fun i _ ↦ ?_
  rw [densityQuadForm_pureState, densityQuadForm_pureState]
  exact mul_le_mul_of_nonneg_left (hle (b i) (b.orthonormal.1 i)) (hw i)
/-- Upper bound `densityQuadForm L ρ ≤ s` from a pure-state upper bound `‖L ψ‖^2 ≤ s`. -/
theorem densityQuadForm_le_const_of_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) {s : ℝ}
    (hs : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → ‖L ψ‖ ^ 2 ≤ s)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : densityQuadForm L ρ ≤ s := by
  obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real]
  calc ∑ i : ι, w i * densityQuadForm L (pureState (b i))
      ≤ ∑ i : ι, w i * s := sum_le_sum fun i _ ↦ by
        rw [densityQuadForm_pureState]
        exact mul_le_mul_of_nonneg_left (hs (b i) (b.orthonormal.1 i)) (hw i)
    _ = (∑ i : ι, w i) * s := (sum_mul _ _ _).symm
    _ = s := by rw [hsum, one_mul]
/-- Lower bound `c ≤ densityQuadForm L ρ` from a pure-state lower bound `c ≤ ‖L ψ‖^2`. -/
theorem const_le_densityQuadForm_of_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) {c : ℝ}
    (hc : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → c ≤ ‖L ψ‖ ^ 2)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : c ≤ densityQuadForm L ρ := by
  obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  rw [densityQuadForm_sum_real]
  calc c = (∑ i : ι, w i) * c := by rw [hsum, one_mul]
    _ = ∑ i : ι, w i * c := sum_mul _ _ _
    _ ≤ ∑ i : ι, w i * densityQuadForm L (pureState (b i)) := sum_le_sum fun i _ ↦ by
        rw [densityQuadForm_pureState]
        exact mul_le_mul_of_nonneg_left (hc (b i) (b.orthonormal.1 i)) (hw i)
/-- **Pure vs. mixed completeness**: some density matrix achieves `c ≤ densityQuadForm L ρ` if and
only if some unit vector achieves `c ≤ ‖L ψ‖ ^ 2`. -/
theorem exists_densityMatrix_ge_iff_exists_unit_pure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (c : ℝ) :
    (∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ c ≤ densityQuadForm L ρ) ↔
      ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ c ≤ ‖L ψ‖ ^ 2 := by
  constructor
  · rintro ⟨ρ, hρ, hc⟩
    obtain ⟨w, b, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
    rw [densityQuadForm_sum_real] at hc
    have hne : (univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hsum; norm_num at hsum
    obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i ↦ ‖L (b i)‖ ^ 2) hne
    refine ⟨b i₀, b.orthonormal.1 i₀, hc.trans ?_⟩
    calc ∑ i : ι, w i * densityQuadForm L (pureState (b i))
        ≤ ∑ i : ι, w i * ‖L (b i₀)‖ ^ 2 := sum_le_sum fun i _ ↦ by
          rw [densityQuadForm_pureState]
          exact mul_le_mul_of_nonneg_left (hi₀ i (mem_univ i)) (hw i)
      _ = (∑ i : ι, w i) * ‖L (b i₀)‖ ^ 2 := (sum_mul _ _ _).symm
      _ = ‖L (b i₀)‖ ^ 2 := by rw [hsum, one_mul]
  · rintro ⟨ψ, hψ, hc⟩
    exact ⟨pureState ψ, isDensityMatrix_pureState hψ, by rwa [densityQuadForm_pureState]⟩

/-! ### 2. Uniform quantum polynomial time with quantum advice (`BQPQPoly`) -/
/-- Acceptance linear map of a `UniformVerifierFamily` on input `x`. -/
@[expose] noncomputable def verifierAcceptLinearMap (V : UniformVerifierFamily) (x : List Bool) :
    Qubits (V.witnessLength x.length) →ₗ[ℂ]
      EuclideanSpace ℂ (accepting (V.width x.length)) :=
  restrictOutcomes (accepting (V.width x.length)) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))).toLinearMap ∘ₗ
    (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x)).toLinearMap
@[simp]
theorem norm_verifierAcceptLinearMap_sq (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    ‖verifierAcceptLinearMap V x ψ‖ ^ 2 = V.acceptProb x ψ := by
  simp [verifierAcceptLinearMap, UniformVerifierFamily.acceptProb, norm_restrictOutcomes_sq]
/-- **`BQP/qpoly` (`BQPQPoly`)**: bitstring languages decided with bounded error `(1/3, 2/3)` by a
polynomial-time uniform family of quantum verifiers given one unit quantum advice state per input
length. -/
@[expose]
def BQPQPoly : Set (Set (List Bool)) :=
  {L | ∃ (V : UniformVerifierFamily) (advice : (n : ℕ) → Qubits (V.witnessLength n)),
    (∀ n, ‖advice n‖ = 1) ∧
    ∀ x : List Bool,
      (x ∈ L → 2 / 3 ≤ V.acceptProb x (advice x.length)) ∧
      (x ∉ L → V.acceptProb x (advice x.length) ≤ 1 / 3)}
/-- **`BQP ⊆ BQPQPoly`**, ignoring a 0-qubit advice register. -/
theorem BQP_subset_BQPQPoly : BQP encBits ⊆ BQPQPoly := by
  rintro L ⟨F, hF⟩
  let adv : (n : ℕ) → Qubits ((UniformVerifierFamily.ofCircuitFamily F).witnessLength n) :=
    fun _ ↦ ket (fun _ ↦ false)
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, adv, fun _ ↦ norm_ket _, fun x ↦ ?_⟩
  have hprob := UniformVerifierFamily.acceptProb_ofCircuitFamily F x (adv x.length)
  rw [norm_ket, one_pow, one_mul] at hprob
  rw [hprob]; exact hF x
/-- **Equivalence of pure-state and mixed-state quantum advice for `BQPQPoly`**. Purifying a mixed
advice state `ρ n` on `m` qubits via its spectral decomposition into `2 * m` qubits (ignoring the
second `m` purification qubits) yields a pure unit advice state with identical acceptance
probability on all `2^n` inputs simultaneously. -/
theorem mem_BQPQPoly_iff_densityMatrix {L : Set (List Bool)} :
    L ∈ BQPQPoly ↔
      ∃ (V : UniformVerifierFamily)
        (ρ : (n : ℕ) → Matrix (Fin (V.witnessLength n) → Bool)
          (Fin (V.witnessLength n) → Bool) ℂ),
        (∀ n, IsDensityMatrix (ρ n)) ∧
        ∀ x : List Bool,
          (x ∈ L → 2 / 3 ≤ densityQuadForm (verifierAcceptLinearMap V x) (ρ x.length)) ∧
          (x ∉ L → densityQuadForm (verifierAcceptLinearMap V x) (ρ x.length) ≤ 1 / 3) := by
  constructor
  · rintro ⟨V, ψ, hψ, hL⟩
    refine ⟨V, fun n ↦ pureState (ψ n), fun n ↦ isDensityMatrix_pureState (hψ n), fun x ↦ ?_⟩
    rw [densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq]; exact hL x
  · rintro ⟨V, ρ, hρ, hL⟩
    let shiftWire (n w : ℕ) : ℕ :=
      if w < n + V.witnessLength n then w else w + V.witnessLength n
    let shiftGate (n : ℕ) (g : GateCode) : GateCode :=
      (g.1, shiftWire n g.2.1, g.2.2.map (shiftWire n))
    have hshift_wf (n : ℕ) {g : GateCode} (hg : WellFormed (V.width n) g) :
        WellFormed (V.width n + V.witnessLength n) (shiftGate n g) := by
      have hinj : Function.Injective (shiftWire n) := by
        intro a b hab; dsimp [shiftWire] at hab; split_ifs at hab <;> omega
      obtain ⟨_ | _, t, cs⟩ := g
      · obtain ⟨hlen, hnd, hlt⟩ := hg
        refine ⟨by simpa [shiftGate] using hlen,
          by simpa [shiftGate] using hnd.map hinj, fun i hi ↦ ?_⟩
        simp only [List.mem_cons, List.mem_map] at hi
        rcases hi with rfl | ⟨c, hc, rfl⟩
        · have := hlt t (List.mem_cons_self ..); dsimp [shiftWire]; split_ifs <;> omega
        · have := hlt c (List.mem_cons_of_mem _ hc); dsimp [shiftWire]; split_ifs <;> omega
      · obtain ⟨ht, rfl⟩ := hg
        exact ⟨by dsimp [shiftGate, shiftWire]; split_ifs <;> omega, rfl⟩
    let V' : UniformVerifierFamily :=
      { width := fun n ↦ V.width n + V.witnessLength n
        gates := fun n ↦ (V.gates n).map (shiftGate n)
        computableInPolyTime_width :=
          multiTapePolyTime_add_unary V.computableInPolyTime_width
            V.computableInPolyTime_witnessLength
        computableInPolyTime_gates :=
          computableInPolyTime_shiftGateList V.computableInPolyTime_gates
            (multiTapePolyTime_add_unary (computableInPolyTime_id encUnary)
              V.computableInPolyTime_witnessLength)
            V.computableInPolyTime_witnessLength
        le_width := fun n ↦ (V.le_width n).trans (Nat.le_add_right _ _)
        width_pos := fun n ↦ Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)
        wellFormed := fun n g hg ↦ by
          obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact hshift_wf n (V.wellFormed n g₀ hg₀)
        witnessLength := fun n ↦ V.witnessLength n + V.witnessLength n
        computableInPolyTime_witnessLength :=
          multiTapePolyTime_add_unary V.computableInPolyTime_witnessLength
            V.computableInPolyTime_witnessLength
        add_witnessLength_le := fun n ↦ by have := V.add_witnessLength_le n; omega }
    choose w b hw hsum hρ_eq using fun n ↦ exists_convex_pureState_of_isDensityMatrix (hρ n)
    let embOrig (n : ℕ) : Fin (V.width n) ↪ Fin (V.width n + V.witnessLength n) :=
      ⟨fun q ↦ ⟨shiftWire n q.val, by have := q.isLt; dsimp [shiftWire]; split_ifs <;> omega⟩,
        fun q₁ q₂ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp [shiftWire] at this; split_ifs at this <;> omega)⟩
    let pairWit (n : ℕ) (z₁ z₂ : Fin (V.witnessLength n) → Bool) :
        Fin (V.witnessLength n + V.witnessLength n) → Bool :=
      fun i ↦ if h : i.val < V.witnessLength n then z₁ ⟨i.val, h⟩
        else z₂ ⟨i.val - V.witnessLength n, by omega⟩
    let liftPair (n : ℕ) (φ : Qubits (V.witnessLength n))
        (idx : Fin (V.witnessLength n) → Bool) :
        Qubits (V.witnessLength n + V.witnessLength n) :=
      ∑ z₁ : Fin (V.witnessLength n) → Bool, φ.ofLp z₁ • ket (pairWit n z₁ idx)
    let ψ' (n : ℕ) : Qubits (V.witnessLength n + V.witnessLength n) :=
      ∑ idx : Fin (V.witnessLength n) → Bool,
        ((Real.sqrt (w n idx) : ℝ) : ℂ) • liftPair n (b n idx) idx
    have hpair_inj (n : ℕ) {z₁ z₁' z₂ z₂' : Fin (V.witnessLength n) → Bool}
        (heq : pairWit n z₁ z₂ = pairWit n z₁' z₂') : z₁ = z₁' ∧ z₂ = z₂' := by
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · simpa [pairWit, i.isLt] using congrFun heq ⟨i.val, by omega⟩
      · simpa [pairWit, show ¬ (V.witnessLength n + i.val < V.witnessLength n) by omega] using
          congrFun heq ⟨V.witnessLength n + i.val, by omega⟩
    have hψ'_norm (n : ℕ) : ‖ψ' n‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      have hpoint (u : Fin (V.witnessLength n + V.witnessLength n) → Bool) :
          (ψ' n).ofLp u =
            ((Real.sqrt (w n (fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩)) : ℝ) : ℂ) *
              (b n (fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩)).ofLp
                (fun i ↦ u ⟨i.val, by omega⟩) := by
        let idx₀ : Fin (V.witnessLength n) → Bool :=
          fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩
        let z₀ : Fin (V.witnessLength n) → Bool := fun i ↦ u ⟨i.val, by omega⟩
        have hu : u = pairWit n z₀ idx₀ := by
          funext q; dsimp [pairWit, z₀, idx₀]; split_ifs with h
          · rfl
          · congr 1; ext; dsimp; omega
        simp only [ψ', liftPair, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, ket_apply]
        rw [sum_eq_single idx₀ (fun idx _ hne ↦ ?_) (by simp)]
        · congr 1
          rw [sum_eq_single z₀ (fun z _ hzne ↦ ?_) (by simp)]
          · simp only [← hu, ↓reduceIte, mul_one]; rfl
          · have hne_p : u ≠ pairWit n z idx₀ := fun h ↦ hzne (hpair_inj n (hu.symm.trans h)).1.symm
            simp [hne_p]
        · refine mul_eq_zero_of_right _ (sum_eq_zero fun z _ ↦ ?_)
          have hne_p : u ≠ pairWit n z idx := fun h ↦ hne (hpair_inj n (hu.symm.trans h)).2.symm
          simp [hne_p]
      simp_rw [hpoint, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      let splitWit :
          (Fin (V.witnessLength n + V.witnessLength n) → Bool) ≃
            (Fin (V.witnessLength n) → Bool) × (Fin (V.witnessLength n) → Bool) :=
        { toFun := fun u ↦
            (fun i ↦ u ⟨i.val, by omega⟩, fun i ↦ u ⟨V.witnessLength n + i.val, by omega⟩)
          invFun := fun p ↦ pairWit n p.1 p.2
          left_inv := fun u ↦ by
            funext q; dsimp [pairWit]; split_ifs with h
            · rfl
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨z₁, z₂⟩ ↦ by
            ext i
            · simp [pairWit, i.isLt]
            · simp [pairWit, show ¬ (V.witnessLength n + i.val < V.witnessLength n) by omega] }
      refine (Fintype.sum_equiv splitWit
        (fun x ↦ Real.sqrt (w n fun i ↦ x ⟨V.witnessLength n + i.val, by omega⟩) ^ 2 *
          ‖(b n fun i ↦ x ⟨V.witnessLength n + i.val, by omega⟩).ofLp
            (fun i ↦ x ⟨i.val, by omega⟩)‖ ^ 2)
        (fun p ↦ Real.sqrt (w n p.2) ^ 2 * ‖(b n p.2).ofLp p.1‖ ^ 2)
        (fun _ ↦ rfl)).trans ?_
      rw [Fintype.sum_prod_type_right]
      calc ∑ idx, ∑ z, Real.sqrt (w n idx) ^ 2 * ‖(b n idx).ofLp z‖ ^ 2
          = ∑ idx, w n idx * ‖b n idx‖ ^ 2 := sum_congr rfl fun idx _ ↦ by
            rw [← mul_sum, Real.sq_sqrt (hw n idx), ← EuclideanSpace.norm_sq_eq]
        _ = ∑ idx, w n idx := sum_congr rfl fun idx _ ↦ by
            rw [(b n).orthonormal.1 idx, one_pow, mul_one]
        _ = 1 := hsum n
    have hprob_eq (x : List Bool) :
        V'.acceptProb x (ψ' x.length) =
          densityQuadForm (verifierAcceptLinearMap V x) (ρ x.length) := by
      set n := x.length
      have hmap_codes :
          Circuit.ofCodes (V.width n + V.witnessLength n) ((V.gates n).map (shiftGate n)) =
            (Circuit.ofCodes (V.width n) (V.gates n)).mapWires (embOrig n) := by
        simp only [Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
        refine list_filterMap_congr fun g hg ↦ ?_
        have hwf := V.wellFormed n g hg; have hwf' := hshift_wf n hwf
        have key {ar : ℕ} (U : Gate ar) (A : Fin ar ↪ Fin (V.width n))
            (A' : Fin ar ↪ Fin (V.width n + V.witnessLength n))
            (hA : ∀ i, (A' i : ℕ) = shiftWire n (A i)) :
            (⟨ar, U, A'⟩ : PlacedGate (V.width n + V.witnessLength n)) =
              PlacedGate.mapWires (embOrig n) ⟨ar, U, A⟩ := by
          simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
          exact Function.Embedding.ext fun i ↦ Fin.ext (hA i)
        match g, hwf, hwf' with
        | (true, t, []), hwf, hwf' =>
          simp only [Function.comp_apply, shiftGate, toPlacedGate?, hwf.1, hwf'.1, ↓reduceDIte,
            List.map_nil, Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i; rfl
        | (true, t, _ :: _), hwf, _ => exact absurd hwf.2 (List.cons_ne_nil _ _)
        | (false, t, []), hwf, hwf' =>
          have ht : t < V.width n := hwf.2.2 t (List.mem_cons_self ..)
          have ht' : shiftWire n t < V.width n + V.witnessLength n :=
            hwf'.2.2 _ (List.mem_cons_self ..)
          simp only [Function.comp_apply, shiftGate, toPlacedGate?, ht, ht', ↓reduceDIte,
            List.map_nil, Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i; rfl
        | (false, t, [c]), hwf, hwf' =>
          obtain ⟨-, hnd, hlt⟩ := hwf; obtain ⟨-, hnd', hlt'⟩ := hwf'
          have hcond : c < V.width n ∧ t < V.width n ∧ c ≠ t :=
            ⟨hlt c (by simp), hlt t (by simp), Ne.symm (by simpa using hnd)⟩
          have hcond' : shiftWire n c < V.width n + V.witnessLength n ∧
              shiftWire n t < V.width n + V.witnessLength n ∧ shiftWire n c ≠ shiftWire n t :=
            ⟨hlt' _ (by simp), hlt' _ (by simp), Ne.symm (by simpa using hnd')⟩
          dsimp only [Function.comp_apply, shiftGate, List.map, toPlacedGate?]
          rw [dite_eq_left_of_eq_true (eq_true hcond'), dite_eq_left_of_eq_true (eq_true hcond),
            Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i <;> rfl
        | (false, t, [c₁, c₂]), hwf, hwf' =>
          obtain ⟨-, hnd, hlt⟩ := hwf; obtain ⟨-, hnd', hlt'⟩ := hwf'
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_false_eq_true] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true] at hnd'
          have hcond : c₁ < V.width n ∧ c₂ < V.width n ∧ t < V.width n ∧
              c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
            ⟨hlt c₁ (by simp), hlt c₂ (by simp), hlt t (by simp), hnd.2,
              fun h ↦ hnd.1 (Or.inl h.symm), fun h ↦ hnd.1 (Or.inr h.symm)⟩
          have hcond' : shiftWire n c₁ < V.width n + V.witnessLength n ∧
              shiftWire n c₂ < V.width n + V.witnessLength n ∧
              shiftWire n t < V.width n + V.witnessLength n ∧
              shiftWire n c₁ ≠ shiftWire n c₂ ∧ shiftWire n c₁ ≠ shiftWire n t ∧
              shiftWire n c₂ ≠ shiftWire n t :=
            ⟨hlt' _ (by simp), hlt' _ (by simp), hlt' _ (by simp), hnd'.2,
              fun h ↦ hnd'.1 (Or.inl h.symm), fun h ↦ hnd'.1 (Or.inr h.symm)⟩
          dsimp only [Function.comp_apply, shiftGate, List.map, toPlacedGate?]
          rw [dite_eq_left_of_eq_true (eq_true hcond'), dite_eq_left_of_eq_true (eq_true hcond),
            Option.map_some, Option.some.injEq]
          exact key _ _ _ fun i ↦ by fin_cases i <;> rfl
        | (false, t, _ :: _ :: _ :: _), hwf, _ => exact absurd hwf.1 (by simp)
      let purAux (idx : Fin (V.witnessLength n) → Bool) :
          Fin (V.width n + V.witnessLength n) → Bool :=
        fun q ↦ if h : n + V.witnessLength n ≤ q.val ∧
            q.val < n + V.witnessLength n + V.witnessLength n then
          idx ⟨q.val - (n + V.witnessLength n), by omega⟩ else false
      have hlift_emb (φ : Qubits (V.witnessLength n)) (idx : Fin (V.witnessLength n) → Bool) :
          embedState (V'.witnessQubits n) (inputState (V'.width n) x) (liftPair n φ idx) =
            embedState (embOrig n) (purAux idx)
              (embedState (V.witnessQubits n) (inputState (V.width n) x) φ) := by
        have hket (z₁ : Fin (V.witnessLength n) → Bool) :
            embedState (V'.witnessQubits n) (inputState (V'.width n) x) (ket (pairWit n z₁ idx)) =
              embedState (embOrig n) (purAux idx)
                (embedState (V.witnessQubits n) (inputState (V.width n) x) (ket z₁)) := by
          simp only [embedState_ket]; congr 1; funext q
          have hnm_le := V.add_witnessLength_le n
          have hq_bound : q.val < V.width n + V.witnessLength n := q.isLt
          by_cases hq1 : q.val < n
          · have hsub : q = embOrig n ⟨q.val, by omega⟩ :=
              Fin.ext (by change q.val = shiftWire n q.val; dsimp [shiftWire]
                          simp [show q.val < n + V.witnessLength n by omega])
            rw [(congrArg (glue (embOrig n) _ _) hsub).trans (glue_apply_emb (embOrig n) _ _ _),
              glue_of_not _ _ _ (fun j hj ↦ by
                have := congrArg Fin.val hj; rw [witnessQubits_apply_val] at this; omega),
              glue_of_not _ _ _ (fun j hj ↦ by
                have := congrArg Fin.val hj; rw [witnessQubits_apply_val] at this
                dsimp at this; omega)]
            simp [V', inputState, List.getD_eq_getElem?_getD]
          · by_cases hq2 : q.val < n + V.witnessLength n
            · have hsub1 : q = V'.witnessQubits n ⟨q.val - n, by dsimp [V']; omega⟩ :=
                Fin.ext (by rw [witnessQubits_apply_val]; dsimp; omega)
              have hsub2 : q = embOrig n ⟨q.val, by omega⟩ :=
                Fin.ext (by change q.val = shiftWire n q.val; dsimp [shiftWire]; simp [hq2])
              have hsub3 : (⟨q.val, by omega⟩ : Fin (V.width n)) =
                  V.witnessQubits n ⟨q.val - n, by omega⟩ :=
                Fin.ext (by rw [witnessQubits_apply_val]; dsimp; omega)
              rw [(congrArg (glue (V'.witnessQubits n) _ _) hsub1).trans
                  (glue_apply_emb (V'.witnessQubits n) _ _ _),
                (congrArg (glue (embOrig n) _ _) hsub2).trans (glue_apply_emb (embOrig n) _ _ _),
                (congrArg (glue (V.witnessQubits n) _ _) hsub3).trans
                  (glue_apply_emb (V.witnessQubits n) _ _ _)]
              dsimp [pairWit]
              simp only [show q.val - n < V.witnessLength n by omega, ↓reduceDIte]
            · by_cases hq3 : q.val < n + V.witnessLength n + V.witnessLength n
              · have hsub1 : q = V'.witnessQubits n ⟨q.val - n, by dsimp [V']; omega⟩ :=
                  Fin.ext (by rw [witnessQubits_apply_val]; dsimp; omega)
                have hq_off : ∀ j : Fin (V.width n), embOrig n j ≠ q := fun j hj ↦ by
                  have hval : shiftWire n j.val = q.val := congrArg Fin.val hj
                  dsimp [shiftWire] at hval; split_ifs at hval <;> omega
                rw [(congrArg (glue (V'.witnessQubits n) _ _) hsub1).trans
                    (glue_apply_emb (V'.witnessQubits n) _ _ _),
                  glue_of_not (embOrig n) _ _ hq_off]
                dsimp [pairWit, purAux]
                simp only [show ¬ (q.val - n < V.witnessLength n) by omega,
                  show n + V.witnessLength n ≤ q.val ∧
                    q.val < n + V.witnessLength n + V.witnessLength n from ⟨by omega, hq3⟩,
                  ↓reduceDIte]
                congr 1; ext; dsimp; omega
              · have hsub2 : q = embOrig n ⟨q.val - V.witnessLength n, by omega⟩ :=
                  Fin.ext (by
                    change q.val = shiftWire n (q.val - V.witnessLength n)
                    dsimp [shiftWire]
                    have hn : ¬ (q.val - V.witnessLength n < n + V.witnessLength n) := by omega
                    simp [hn]; omega)
                rw [(congrArg (glue (embOrig n) _ _) hsub2).trans
                    (glue_apply_emb (embOrig n) _ _ _),
                  glue_of_not _ _ _ (fun j hj ↦ by
                    have hjm : j.val < V.witnessLength n + V.witnessLength n := j.isLt
                    have := congrArg Fin.val hj; rw [witnessQubits_apply_val] at this; omega),
                  glue_of_not _ _ _ (fun j hj ↦ by
                    have hjm : j.val < V.witnessLength n := j.isLt
                    have := congrArg Fin.val hj; rw [witnessQubits_apply_val] at this
                    dsimp at this; omega)]
                simp [inputState, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (show x.length ≤ q.val by omega),
                  List.getElem?_eq_none (show x.length ≤ q.val - V.witnessLength n by omega)]
        conv_rhs => rw [← sum_smul_ket φ]
        simp only [liftPair, map_sum, map_smul, hket]
      change measureProb
        (Circuit.eval
          (Circuit.ofCodes (V.width n + V.witnessLength n) ((V.gates n).map (shiftGate n)))
          (embedState (V'.witnessQubits n) (inputState (V'.width n) x) (ψ' n)))
        (accepting (V.width n + V.witnessLength n)) = _
      rw [hmap_codes]
      simp only [ψ', map_sum, map_smul, hlift_emb, Circuit.eval_mapWires_embedState]
      have hdisj {idx₁ idx₂ : Fin (V.witnessLength n) → Bool}
          {Y : Fin (V.width n + V.witnessLength n) → Bool}
          (ha1 : AgreeOff (embOrig n) Y (purAux idx₁))
          (ha2 : AgreeOff (embOrig n) Y (purAux idx₂)) : idx₁ = idx₂ := by
        funext i
        let q : Fin (V.width n + V.witnessLength n) := ⟨n + V.witnessLength n + i.val, by
          have := V.add_witnessLength_le n; omega⟩
        have hq_off : ∀ j : Fin (V.width n), embOrig n j ≠ q := fun j hj ↦ by
          have hval : shiftWire n j.val = q.val := congrArg Fin.val hj
          dsimp [shiftWire, q] at hval; split_ifs at hval <;> omega
        simpa [purAux, q, show n + V.witnessLength n ≤ n + V.witnessLength n + i.val ∧
          n + V.witnessLength n + i.val < n + V.witnessLength n + V.witnessLength n by omega] using
          (ha1 q hq_off).symm.trans (ha2 q hq_off)
      rw [measureProb]; classical
      have hpoint (Y : Fin (V.width n + V.witnessLength n) → Bool) :
          ‖(∑ idx : Fin (V.witnessLength n) → Bool,
              ((Real.sqrt (w n idx) : ℝ) : ℂ) •
                embedState (embOrig n) (purAux idx)
                  (Circuit.eval (Circuit.ofCodes (V.width n) (V.gates n))
                    (embedState (V.witnessQubits n) (inputState (V.width n) x)
                      (b n idx)))).ofLp Y‖ ^ 2 =
            ∑ idx : Fin (V.witnessLength n) → Bool,
              w n idx *
                ‖(embedState (embOrig n) (purAux idx)
                  (Circuit.eval (Circuit.ofCodes (V.width n) (V.gates n))
                    (embedState (V.witnessQubits n) (inputState (V.width n) x)
                      (b n idx)))).ofLp Y‖ ^ 2 := by
        by_cases hex : ∃ idx₀, AgreeOff (embOrig n) Y (purAux idx₀)
        · obtain ⟨idx₀, hidx₀⟩ := hex
          rw [WithLp.ofLp_sum, Finset.sum_apply,
            sum_eq_single idx₀ (fun idx _ hne ↦ by
              rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
              simp [show ¬ AgreeOff (embOrig n) Y (purAux idx) from fun ha ↦ hne (hdisj ha hidx₀)])
              (by simp),
            sum_eq_single idx₀ (fun idx _ hne ↦ by
              rw [embedState_apply]
              simp [show ¬ AgreeOff (embOrig n) Y (purAux idx) from fun ha ↦ hne (hdisj ha hidx₀)])
              (by simp)]
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw n idx₀)]
        · push Not at hex
          rw [WithLp.ofLp_sum, Finset.sum_apply,
            sum_eq_zero (fun idx _ ↦ by
              rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]; simp [hex idx]),
            sum_eq_zero (fun idx _ ↦ by rw [embedState_apply]; simp [hex idx]),
            norm_zero, sq, mul_zero]
      simp_rw [hpoint]; rw [sum_comm, hρ_eq n, densityQuadForm_sum_real]
      refine sum_congr rfl fun idx _ ↦ ?_
      rw [← mul_sum, densityQuadForm_pureState, norm_verifierAcceptLinearMap_sq]; congr 1
      set Φ := Circuit.eval (Circuit.ofCodes (V.width n) (V.gates n))
        (embedState (V.witnessQubits n) (inputState (V.width n) x) (b n idx))
      have hsum_acc :
          (∑ Y ∈ accepting (V.width n + V.witnessLength n),
            ‖(embedState (embOrig n) (purAux idx) Φ).ofLp Y‖ ^ 2) =
          ∑ Y : Fin (V.width n + V.witnessLength n) → Bool,
            if Y ∈ accepting (V.width n + V.witnessLength n) then
              ‖(embedState (embOrig n) (purAux idx) Φ).ofLp Y‖ ^ 2 else 0 := by simp
      rw [hsum_acc]
      have hterm (Y : Fin (V.width n + V.witnessLength n) → Bool) :
          (if Y ∈ accepting (V.width n + V.witnessLength n) then
            ‖(embedState (embOrig n) (purAux idx) Φ).ofLp Y‖ ^ 2 else 0) =
          if AgreeOff (embOrig n) Y (purAux idx) then
            (if (Y ∘ embOrig n) ∈ accepting (V.width n) then ‖Φ.ofLp (Y ∘ embOrig n)‖ ^ 2 else 0)
          else 0 := by
        rw [embedState_apply]
        by_cases ha : AgreeOff (embOrig n) Y (purAux idx)
        · have hacc_iff : Y ∈ accepting (V.width n + V.witnessLength n) ↔
              (Y ∘ embOrig n) ∈ accepting (V.width n) := by
            rw [mem_accepting (Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)),
              mem_accepting (V.width_pos n)]
            have h0eq : (⟨0, Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)⟩ :
                Fin (V.width n + V.witnessLength n)) = embOrig n ⟨0, V.width_pos n⟩ := by
              ext; change 0 = shiftWire n 0; dsimp [shiftWire]; split_ifs <;> omega
            rw [h0eq]; rfl
          simp [ha, hacc_iff]
        · simp [ha]
      simp_rw [hterm]; rw [sum_agreeOff (embOrig n) (purAux idx)]
      simp only [glue_comp, ← sum_filter, filter_mem_eq_inter, univ_inter]; rfl
    refine ⟨V', ψ', hψ'_norm, fun x ↦ ?_⟩; rw [hprob_eq x]; exact hL x
-- Non-vacuity check: `{x | x.headD false = true}` belongs to `BQPQPoly`.
example : ∃ L : Set (List Bool), L.Nonempty ∧ Lᶜ.Nonempty ∧ L ∈ BQPQPoly := by
  let L : Set (List Bool) := {x | x.headD false = true}
  let F : UniformCircuitFamily :=
    { width := fun n ↦ n + 1
      gates := fun _ ↦ []
      computableInPolyTime_width :=
        multiTapePolyTime_add_unary (computableInPolyTime_id encUnary)
          (computableInPolyTime_const encUnary encUnary 1)
      computableInPolyTime_gates := computableInPolyTime_const encUnary encGateList []
      le_width := fun n ↦ Nat.le_succ n
      width_pos := fun n ↦ Nat.succ_pos n
      wellFormed := fun _ _ hg ↦ nomatch hg }
  have hBQP : L ∈ BQP encBits := ⟨F, fun x ↦ by
    simp only [encBits, Function.Embedding.refl_apply]
    have hprob : F.acceptProb x = if x.headD false = true then 1 else 0 := by
      dsimp [UniformCircuitFamily.acceptProb, F]
      rw [DensityQuadForm.acceptProb, Circuit.run, Circuit.ofCodes_nil, Circuit.eval_nil,
        measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos _)]; rcases x with _ | ⟨b, xs⟩ <;> rfl
    rw [hprob]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : x.headD false = true := by simpa [L] using hx
      simp only [hx', ↓reduceIte]; norm_num
    · have hx' : ¬x.headD false = true := by simpa [L] using hx
      simp only [hx']; norm_num⟩
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, BQP_subset_BQPQPoly hBQP⟩

end PaperLib.Computability.Quantum
