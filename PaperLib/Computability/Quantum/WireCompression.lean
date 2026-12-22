/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Computability.Quantum.DensityQuadForm

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Nonuniform Quantum Circuit Size Classes and Advice Wire Compression
This module defines nonuniform Hadamard–Toffoli circuit size classes with and without quantum advice
(`QuantumSIZE`, `QuantumSIZEEventually`, `QuantumAdviceSIZE`, `QuantumAdviceSIZEEventually`) and
proves active-wire and Schmidt purification compression (`exists_compressed_advice_circuit`),
replacing any `S`-gate circuit on an arbitrarily wide register `W ≥ n + m` by an `S`-gate circuit on
`n + 9 * S` qubits and a `6 * S`-qubit unit advice state with identical acceptance probability
across
all `n`-bit inputs. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
## Main definitions
* `PaperLib.Computability.Quantum.QuantumSIZE`,
  `PaperLib.Computability.Quantum.QuantumSIZEEventually`: nonuniform Hadamard–Toffoli circuit size
  classes.
* `PaperLib.Computability.Quantum.QuantumAdviceSIZE`,
  `PaperLib.Computability.Quantum.QuantumAdviceSIZEEventually`: nonuniform Hadamard–Toffoli circuit
  size classes with length-dependent quantum advice.
## Main results
* `PaperLib.Computability.Quantum.QuantumSIZE_subset_QuantumAdviceSIZE`,
  `PaperLib.Computability.Quantum.QuantumSIZEEventually_subset_QuantumAdviceSIZEEventually`:
  inclusion of unassisted circuit classes into quantum-advice circuit classes.
* `PaperLib.Computability.Quantum.exists_compressed_advice_circuit`: active-wire and reduced
  density-matrix purification compression onto `n + 6 * S + 3 * S` qubits.
## References
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, 10th Anniversary Edition, ISBN 978-1-107-00217-3.
## Tags
nonuniform quantum circuits, circuit size, quantum advice, wire compression, purification
-/
public section
namespace PaperLib.Computability.Quantum
open Finset Matrix
open scoped InnerProductSpace ComplexOrder
/-! ### 0. Self-contained quantum circuit and density-matrix model -/
namespace WireCompressionModel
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
@[expose] noncomputable def restrictOutcomes {ι : Type*} [Fintype ι] (S : Finset ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem norm_restrictOutcomes_sq {ι : Type*} [Fintype ι] (S : Finset ι)
    (ψ : EuclideanSpace ℂ ι) : ‖restrictOutcomes S ψ‖ ^ 2 = measureProb ψ S := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  exact Finset.sum_coe_sort S fun a ↦ ‖ψ.ofLp a‖ ^ 2
/-- Agreement of two bitstrings outside the image of a wire embedding `emb`. -/
@[expose] def AgreeOff {k m : ℕ} (emb : Fin k ↪ Fin m) (y bg : Fin m → Bool) : Prop :=
  ∀ j : Fin m, (∀ i : Fin k, emb i ≠ j) → y j = bg j
instance instDecidableAgreeOff {k m : ℕ} (emb : Fin k ↪ Fin m) (y bg : Fin m → Bool) :
    Decidable (AgreeOff emb y bg) :=
  inferInstanceAs (Decidable (∀ j : Fin m, (∀ i : Fin k, emb i ≠ j) → y j = bg j))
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
/-- Contiguous wire-block embedding `i ↦ o + i` of `Fin m` into `Fin W`. -/
@[expose] def blockEmb {W : ℕ} (o : ℕ) {m : ℕ} (ho : o + m ≤ W) : Fin m ↪ Fin W where
  toFun i := ⟨o + i.val, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
@[simp] theorem blockEmb_apply_val {W o m : ℕ} (ho : o + m ≤ W) (i : Fin m) :
    (blockEmb o ho i).val = o + i.val := rfl
/-- Input basis state placing classical bitstring `x` on the first wires and `false` elsewhere. -/
@[expose] def inputState (m : ℕ) (x : List Bool) : Fin m → Bool := fun i ↦ x.getD i.val false
theorem glue_blockEmb_inputState {W m n : ℕ} (x : List Bool) (z : Fin m → Bool)
    (hx : x.length = n) (hm : n + m ≤ W) :
    glue (blockEmb n hm) z (inputState W x) = inputState W (x ++ List.ofFn z) := by
  funext j
  by_cases h1 : j.val < n
  · rw [glue_of_not _ _ _ fun i hi ↦ by
      have h := congrArg Fin.val hi; rw [blockEmb_apply_val] at h; omega]
    simp only [inputState, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show j.val < x.length by omega)]
  · by_cases h2 : j.val < n + m
    · have hi : blockEmb n hm ⟨j.val - n, by omega⟩ = j :=
        Fin.ext (by rw [blockEmb_apply_val]; dsimp only; omega)
      rw [← hi, glue_apply_emb, hi]
      simp only [inputState, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show x.length ≤ j.val by omega), hx, List.getElem?_ofFn,
        show j.val - n < m by omega, ↓reduceDIte, Option.getD_some]
    · rw [glue_of_not _ _ _ fun i hi ↦ by
        have h := congrArg Fin.val hi; rw [blockEmb_apply_val] at h; omega]
      simp only [inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show x.length ≤ j.val by omega),
        List.getElem?_eq_none (show (x ++ List.ofFn z).length ≤ j.val by simp [hx]; omega)]
/-- Elementary unitary gate on `ar` qubits represented as a linear isometry. -/
abbrev Gate (ar : ℕ) : Type := Qubits ar →ₗᵢ[ℂ] Qubits ar
/-- Single-qubit Hadamard gate. -/
@[expose] noncomputable def Gate.hadamard : Gate 1 where
  toFun ψ := WithLp.toLp 2 fun y ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (ψ.ofLp (fun _ ↦ false) + (if y 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true))
  map_add' ψ₁ ψ₂ := by
    ext y
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((ψ₁.ofLp (fun _ ↦ false) + ψ₂.ofLp (fun _ ↦ false)) +
        (if y 0 then (-1 : ℂ) else 1) * (ψ₁.ofLp (fun _ ↦ true) + ψ₂.ofLp (fun _ ↦ true))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ₁.ofLp (fun _ ↦ false) +
        (if y 0 then (-1 : ℂ) else 1) * ψ₁.ofLp (fun _ ↦ true)) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ₂.ofLp (fun _ ↦ false) +
        (if y 0 then (-1 : ℂ) else 1) * ψ₂.ofLp (fun _ ↦ true))
    ring
  map_smul' c ψ := by
    ext y
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((c * ψ.ofLp (fun _ ↦ false)) +
        (if y 0 then (-1 : ℂ) else 1) * (c * ψ.ofLp (fun _ ↦ true))) =
      c * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp (fun _ ↦ false) +
        (if y 0 then (-1 : ℂ) else 1) * ψ.ofLp (fun _ ↦ true)))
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
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) a b
    have hsub : a + -b = a - b := (sub_eq_add_neg a b).symm
    rw [hsub]; nlinarith
/-- Classical permutation gate on `ar` qubits induced by a bijection on basis states. -/
@[expose] noncomputable def Gate.perm {ar : ℕ}
    (σ : (Fin ar → Bool) ≃ (Fin ar → Bool)) : Gate ar where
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
@[expose] def PlacedGate.mapWires {n m : ℕ} (emb : Fin n ↪ Fin m) (g : PlacedGate n) :
    PlacedGate m := ⟨g.arity, g.gate, g.wires.trans emb⟩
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
        rw [glue_apply_emb]; have h' : ∃ i', g.wires i' = g.wires i := ⟨i, rfl⟩
        dsimp [compEquiv]; simp only [h', ↓reduceDIte]
        exact congrArg z (g.wires.injective h'.choose_spec).symm
      · push Not at h; rw [glue_of_not g.wires _ _ h]
        dsimp [compEquiv]; simp [show ¬ ∃ i, g.wires i = j from fun ⟨i, hi⟩ ↦ h i hi]
    change (∑ y : Fin m → Bool,
      ‖(g.gate (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue g.wires z y))).ofLp (y ∘ g.wires)‖ ^ 2) = _
    rw [Fintype.sum_equiv compEquiv _
        (fun p ↦ ‖(g.gate (WithLp.toLp 2 fun z ↦ ψ.ofLp (compEquiv.symm (z, p.2)))).ofLp p.1‖ ^ 2)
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
    simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] using hnorm
theorem PlacedGate.eval_mapWires_embedState {n m : ℕ} (emb : Fin n ↪ Fin m)
    (bg : Fin m → Bool) (g : PlacedGate n) (ψ : Qubits n) :
    (g.mapWires emb).eval (embedState emb bg ψ) = embedState emb bg (g.eval ψ) := by
  classical
  ext y; rw [embedState_apply]
  change (g.gate (WithLp.toLp 2 fun z ↦
      (embedState emb bg ψ).ofLp (glue (g.wires.trans emb) z y))).ofLp (y ∘ (g.wires.trans emb)) = _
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
@[simp] theorem Circuit.ofCodes_nil (m : ℕ) : Circuit.ofCodes m [] = [] := rfl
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
@[simp] theorem Circuit.eval_nil {m : ℕ} (ψ : Qubits m) :
    Circuit.eval ([] : Circuit m) ψ = ψ := rfl
theorem Circuit.eval_append {m : ℕ} (C₁ C₂ : Circuit m) (ψ : Qubits m) :
    Circuit.eval (C₁ ++ C₂) ψ = Circuit.eval C₂ (Circuit.eval C₁ ψ) := by
  induction C₁ generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.eval ψ)
theorem Circuit.eval_mapWires_embedState {n m : ℕ} (emb : Fin n ↪ Fin m)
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
/-- Acceptance probability of a gate-code circuit on classical input `x`. -/
@[expose] noncomputable def codeAcceptProb (W : ℕ) (gs : List GateCode) (x : List Bool) : ℝ :=
  measureProb (Circuit.run (Circuit.ofCodes W gs) (inputState W x)) (accepting W)
private noncomputable def localPureState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  vecMulVec ψ.ofLp (star ψ.ofLp)
private theorem posSemidef_localPureState {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    (localPureState ψ).PosSemidef := posSemidef_vecMulVec_self_star _
private theorem trace_localPureState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (localPureState ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, trace]; push_cast
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, localPureState, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
private theorem posSemidef_sum_local {α ι : Type*} (s : Finset α) {f : α → Matrix ι ι ℂ}
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
private noncomputable def localQuadForm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ρ : Matrix ι ι ℂ) : ℝ :=
  RCLike.re (∑ u : ι, ∑ v : ι, ρ u v * ⟪L (ket v), L (ket u)⟫_ℂ)
private theorem localQuadForm_pureState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ ι) :
    localQuadForm L (localPureState ψ) = ‖L ψ‖ ^ 2 := by
  have hsum : (∑ u : ι, ∑ v : ι, localPureState ψ u v * ⟪L (ket v), L (ket u)⟫_ℂ) = ⟪L ψ, L ψ⟫_ℂ :=
    by
    conv_rhs => rw [← sum_smul_ket ψ]
    rw [map_sum, sum_inner, sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]; refine sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    simp only [localPureState, vecMulVec_apply, Pi.star_apply, Complex.star_def]; ring
  rw [localQuadForm, hsum, inner_self_eq_norm_sq]
private theorem localQuadForm_sum_real {α ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) (s : Finset α)
    (w : α → ℝ) (σ : α → Matrix ι ι ℂ) :
    localQuadForm L (∑ a ∈ s, (w a : ℂ) • σ a) = ∑ a ∈ s, w a * localQuadForm L (σ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localQuadForm]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simp only [localQuadForm, Matrix.add_apply, add_mul, sum_add_distrib, map_add]
    congr 1
    have h : (∑ u : ι, ∑ v : ι, ((w a : ℂ) • σ a) u v * ⟪L (ket v), L (ket u)⟫_ℂ) =
        (w a : ℂ) * ∑ u : ι, ∑ v : ι, σ a u v * ⟪L (ket v), L (ket u)⟫_ℂ := by
      rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by simp [mul_assoc]
    rw [h]; exact Complex.re_ofReal_mul (w a) _
private theorem exists_convex_localPureState {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hpsd : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ (w : ι → ℝ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ρ = ∑ i : ι, (w i : ℂ) • localPureState (b i) := by
  classical
  have hH := hpsd.isHermitian
  have hspec : ρ = ∑ i : ι, (hH.eigenvalues i : ℂ) • localPureState (hH.eigenvectorBasis i) := by
    ext u v
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      hH.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply, localPureState,
      vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    change ((hH.eigenvectorBasis i).ofLp u : ℂ) * (hH.eigenvalues i : ℂ) *
        star ((hH.eigenvectorBasis i).ofLp v) =
      (hH.eigenvalues i : ℂ) *
        (((hH.eigenvectorBasis i).ofLp u : ℂ) * star ((hH.eigenvectorBasis i).ofLp v))
    ring
  refine ⟨hH.eigenvalues, hH.eigenvectorBasis, hpsd.eigenvalues_nonneg, ?_, hspec⟩
  have h1 : (∑ i : ι, (hH.eigenvalues i : ℂ)) = 1 := by
    have := congrArg Matrix.trace hspec
    rw [htr, trace_sum] at this
    simp_rw [trace_smul, trace_localPureState, hH.eigenvectorBasis.orthonormal.1, one_pow,
      Complex.ofReal_one, smul_eq_mul, mul_one] at this
    exact this.symm
  exact_mod_cast h1
end WireCompressionModel
open WireCompressionModel
/-! ### 1. Nonuniform quantum circuit size classes -/
/-- **`QuantumSIZE s`**: bitstring languages decided with bounded error `(1/3, 2/3)` by a
nonuniform family of Hadamard–Toffoli circuits using at most `s n` gates at input length `n`. -/
@[expose]
def QuantumSIZE (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (W : ℕ → ℕ) (gs : ℕ → List GateCode),
    (∀ n, n ≤ W n ∧ 0 < W n ∧ (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool,
      (x ∈ L → 2 / 3 ≤ codeAcceptProb (W x.length) (gs x.length) x) ∧
      (x ∉ L → codeAcceptProb (W x.length) (gs x.length) x ≤ 1 / 3)}
/-- **`QuantumSIZEEventually s`**: asymptotic variant of `QuantumSIZE s` holding for all inputs of
length `≥ N₀`. -/
@[expose]
def QuantumSIZEEventually (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (N₀ : ℕ) (W : ℕ → ℕ) (gs : ℕ → List GateCode),
    (∀ n, N₀ ≤ n → n ≤ W n ∧ 0 < W n ∧ (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool, N₀ ≤ x.length →
      (x ∈ L → 2 / 3 ≤ codeAcceptProb (W x.length) (gs x.length) x) ∧
      (x ∉ L → codeAcceptProb (W x.length) (gs x.length) x ≤ 1 / 3)}
/-- Acceptance probability of a raw `(W, m, gs)` circuit on input `x` (`|x| = n`) and pure witness
state `ψ : Qubits m` (`n + m ≤ W`). -/
noncomputable def rawVerifierAcceptProb (W m : ℕ) {n : ℕ} (hm : n + m ≤ W)
    (gs : List GateCode) (x : List Bool) (ψ : Qubits m) : ℝ :=
  measureProb
    (Circuit.eval (Circuit.ofCodes W gs)
      (embedState (blockEmb n hm) (inputState W x) ψ))
    (accepting W)
/-- With zero witness qubits, `rawVerifierAcceptProb` coincides with `codeAcceptProb`. -/
@[simp]
theorem rawVerifierAcceptProb_zero_qubits (W : ℕ) (x : List Bool) (hm : x.length + 0 ≤ W)
    (gs : List GateCode) :
    rawVerifierAcceptProb W 0 hm gs x (ket fun _ ↦ false) =
      codeAcceptProb W gs x := by
  simp only [rawVerifierAcceptProb, embedState_ket,
    glue_blockEmb_inputState _ _ rfl, List.ofFn_zero, List.append_nil]
  rfl
/-- On a basis witness `ket z`, `rawVerifierAcceptProb` evaluates on the glued basis state. -/
theorem rawVerifierAcceptProb_ket (W m : ℕ) (x : List Bool) (hm : x.length + m ≤ W)
    (gs : List GateCode) (z : Fin m → Bool) :
    rawVerifierAcceptProb W m hm gs x (ket z) =
      measureProb
        (Circuit.eval (Circuit.ofCodes W gs)
          (ket (glue (blockEmb x.length hm) z (inputState W x))))
        (accepting W) := by
  simp [rawVerifierAcceptProb, embedState_ket]
/-- On the empty circuit `[]`, `rawVerifierAcceptProb` measures the embedded initial state. -/
@[simp]
theorem rawVerifierAcceptProb_nil (W m : ℕ) (x : List Bool) (hm : x.length + m ≤ W)
    (ψ : Qubits m) :
    rawVerifierAcceptProb W m hm [] x ψ =
      measureProb (embedState (blockEmb x.length hm) (inputState W x) ψ) (accepting W) := by
  simp [rawVerifierAcceptProb]
/-- Squared norm of `restrictOutcomes (accepting W)` equals `rawVerifierAcceptProb`. -/
theorem norm_restrictOutcomes_sq_eq_rawVerifierAcceptProb (W m : ℕ) (x : List Bool)
    (hm : x.length + m ≤ W) (gs : List GateCode) (ψ : Qubits m) :
    ‖restrictOutcomes (accepting W)
        (Circuit.eval (Circuit.ofCodes W gs)
          (embedState (blockEmb x.length hm) (inputState W x) ψ))‖ ^ 2 =
      rawVerifierAcceptProb W m hm gs x ψ := by
  rw [norm_restrictOutcomes_sq]
  rfl
/-- **`QuantumAdviceSIZE s`**: bitstring languages decided with bounded error `(1/3, 2/3)` by a
nonuniform family of Hadamard–Toffoli circuits of size at most `s n` equipped with one unit quantum
advice state per input length `n`. -/
@[expose]
def QuantumAdviceSIZE (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (W m : ℕ → ℕ) (hW : ∀ n, n + m n ≤ W n) (gs : ℕ → List GateCode)
      (advice : (n : ℕ) → Qubits (m n)),
    (∀ n, 0 < W n ∧ ‖advice n‖ = 1 ∧
      (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool,
      let p := rawVerifierAcceptProb (W x.length) (m x.length) (hW x.length)
        (gs x.length) x (advice x.length)
      (x ∈ L → 2 / 3 ≤ p) ∧ (x ∉ L → p ≤ 1 / 3)}
/-- **`QuantumAdviceSIZEEventually s`**: asymptotic variant of `QuantumAdviceSIZE s` holding for
all inputs of length `≥ N₀`. -/
@[expose]
def QuantumAdviceSIZEEventually (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (N₀ : ℕ) (W m : ℕ → ℕ) (hW : ∀ n, n + m n ≤ W n) (gs : ℕ → List GateCode)
      (advice : (n : ℕ) → Qubits (m n)),
    (∀ n, N₀ ≤ n → 0 < W n ∧ ‖advice n‖ = 1 ∧
      (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool, N₀ ≤ x.length →
      let p := rawVerifierAcceptProb (W x.length) (m x.length) (hW x.length)
        (gs x.length) x (advice x.length)
      (x ∈ L → 2 / 3 ≤ p) ∧ (x ∉ L → p ≤ 1 / 3)}
theorem QuantumSIZE_subset_QuantumSIZEEventually (s : ℕ → ℕ) :
    QuantumSIZE s ⊆ QuantumSIZEEventually s := by
  rintro L ⟨W, gs, hwf, hL⟩
  exact ⟨0, W, gs, fun n _ ↦ hwf n, fun x _ ↦ hL x⟩
theorem QuantumAdviceSIZE_subset_QuantumAdviceSIZEEventually (s : ℕ → ℕ) :
    QuantumAdviceSIZE s ⊆ QuantumAdviceSIZEEventually s := by
  rintro L ⟨W, m, hW, gs, adv, hwf, hL⟩
  exact ⟨0, W, m, hW, gs, adv, fun n _ ↦ hwf n, fun x _ ↦ hL x⟩
theorem QuantumSIZE_subset_QuantumAdviceSIZE (s : ℕ → ℕ) :
    QuantumSIZE s ⊆ QuantumAdviceSIZE s := by
  rintro L ⟨W, gs, hwf, hL⟩
  refine ⟨W, fun _ ↦ 0, fun n ↦ by simpa using (hwf n).1, gs, fun _ ↦ ket default,
    fun n ↦ ⟨(hwf n).2.1, norm_ket _, (hwf n).2.2.1, (hwf n).2.2.2⟩, fun x ↦ ?_⟩
  have hprob : rawVerifierAcceptProb (W x.length) 0 (by simpa using (hwf x.length).1)
      (gs x.length) x (ket default) =
      codeAcceptProb (W x.length) (gs x.length) x := by
    simp only [rawVerifierAcceptProb, embedState_ket,
      glue_blockEmb_inputState _ _ rfl, List.ofFn_zero, List.append_nil]
    rfl
  rw [hprob]
  exact hL x
theorem QuantumSIZEEventually_subset_QuantumAdviceSIZEEventually (s : ℕ → ℕ) :
    QuantumSIZEEventually s ⊆ QuantumAdviceSIZEEventually s := by
  rintro L ⟨N₀, W, gs, hwf, hL⟩
  refine ⟨N₀, fun n ↦ max n (W n), fun _ ↦ 0, fun n ↦ by simp, gs, fun _ ↦ ket default,
    fun n hn ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hwf n hn
    dsimp only
    rw [max_eq_right h1]
    exact ⟨h2, norm_ket _, h3, h4⟩
  · have hmax : max x.length (W x.length) = W x.length := max_eq_right (hwf x.length hx).1
    have hm' : x.length + 0 ≤ max x.length (W x.length) := Nat.le_max_left x.length (W x.length)
    have hprob : rawVerifierAcceptProb (max x.length (W x.length)) 0 hm'
        (gs x.length) x (ket default) =
        codeAcceptProb (W x.length) (gs x.length) x := by
      revert hm'
      rw [hmax]
      intro hm'
      simp only [rawVerifierAcceptProb, embedState_ket,
        glue_blockEmb_inputState _ _ rfl, List.ofFn_zero, List.append_nil]
      rfl
    rw [hprob]
    exact hL x hx
/-! ### 2. Wire compression and Schmidt purification for nonuniform advice circuits -/
private lemma length_flatMap_gateWires_le {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) :
    (gs.flatMap fun g ↦ g.2.1 :: g.2.2).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hcs : g.2.2.length ≤ 2 := by
      obtain ⟨_ | _, t, cs⟩ := g
      · exact hg.1
      · simp [hg.2]
    have hih := ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega
private noncomputable def pullWire {W₀ W : ℕ} (e : Fin W₀ ↪ Fin W) (w : ℕ) : ℕ :=
  if h : ∃ i : Fin W₀, (e i : ℕ) = w then (Classical.choose h).val else 0
/-- Pull back a gate code `g` whose wires lie in the range of an injection `e : Fin W₀ ↪ Fin W`
onto `Fin W₀`. -/
private noncomputable def pullGate {W₀ W : ℕ} (e : Fin W₀ ↪ Fin W) (g : GateCode) : GateCode :=
  (g.1, pullWire e g.2.1, g.2.2.map (pullWire e))
private lemma toPlacedGate?_mapWires_pullGate {W₀ W : ℕ} (e : Fin W₀ ↪ Fin W) {g : GateCode}
    (hg : WellFormed W g)
    (hrange : ∀ w ∈ g.2.1 :: g.2.2, ∃ i : Fin W₀, (e i : ℕ) = w) :
    WellFormed W₀ (pullGate e g) ∧
      toPlacedGate? W g = (toPlacedGate? W₀ (pullGate e g)).map (PlacedGate.mapWires e) := by
  have hinv_lt (w : ℕ) (hw : w ∈ g.2.1 :: g.2.2) : pullWire e w < W₀ := by
    dsimp [pullWire]; rw [dite_eq_left (hrange w hw)]; exact (Classical.choose (hrange w hw)).isLt
  have hinv_eq (w : ℕ) (hw : w ∈ g.2.1 :: g.2.2) :
      (e ⟨pullWire e w, hinv_lt w hw⟩ : ℕ) = w := by
    have h := hrange w hw
    have hc := Classical.choose_spec h
    have : (⟨pullWire e w, hinv_lt w hw⟩ : Fin W₀) = Classical.choose h := by
      ext; dsimp [pullWire]; rw [dite_eq_left h]
    rw [this, hc]
  have hinv_inj {w₁ w₂ : ℕ} (hw₁ : w₁ ∈ g.2.1 :: g.2.2) (hw₂ : w₂ ∈ g.2.1 :: g.2.2)
      (heq : pullWire e w₁ = pullWire e w₂) : w₁ = w₂ := by
    rw [← hinv_eq w₁ hw₁, ← hinv_eq w₂ hw₂]
    congr 2; exact Fin.ext heq
  have key {ar : ℕ} (U : Gate ar) (A' : Fin ar ↪ Fin W) (A : Fin ar ↪ Fin W₀)
      (hA : ∀ i, e (A i) = A' i) :
      (⟨ar, U, A'⟩ : PlacedGate W) = PlacedGate.mapWires e ⟨ar, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i ↦ (hA i).symm
  match g, hg with
  | (true, t, []), hg =>
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    simp only [pullGate, List.map]
    refine ⟨⟨ht₀, rfl⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left hg.1, dite_eq_left ht₀, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact hinv_eq t (by simp))
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W := hg.2.2 t (by simp)
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    simp only [pullGate, List.map]
    refine ⟨⟨by simp, List.nodup_singleton _, by simp [ht₀]⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ht, dite_eq_left ht₀, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact hinv_eq t (by simp))
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc : c < W := hlt c (by simp)
    have hct : c ≠ t := Ne.symm (by simpa using hnd)
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    have hc₀ : pullWire e c < W₀ := hinv_lt c (by simp)
    have hct₀ : pullWire e c ≠ pullWire e t := fun h ↦ hct (hinv_inj (by simp) (by simp) h)
    simp only [pullGate, List.map]
    refine ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [Ne.symm hct₀], List.nodup_singleton _⟩,
      by simp [ht₀, hc₀]⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc, ht, hct⟩, dite_eq_left ⟨hc₀, ht₀, hct₀⟩, Option.map_some,
      Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact hinv_eq c (by simp)
      · exact hinv_eq t (by simp))
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hc12 : c₁ ≠ c₂ := hnd.2
    have hc1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
    have hc2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    have hc₁₀ : pullWire e c₁ < W₀ := hinv_lt c₁ (by simp)
    have hc₂₀ : pullWire e c₂ < W₀ := hinv_lt c₂ (by simp)
    have h12 : pullWire e c₁ ≠ pullWire e c₂ := fun h ↦ hc12 (hinv_inj (by simp) (by simp) h)
    have h1t : pullWire e c₁ ≠ pullWire e t := fun h ↦ hc1t (hinv_inj (by simp) (by simp) h)
    have h2t : pullWire e c₂ ≠ pullWire e t := fun h ↦ hc2t (hinv_inj (by simp) (by simp) h)
    simp only [pullGate, List.map]
    refine ⟨⟨by simp, by simp [Ne.symm h1t, Ne.symm h2t, h12], by simp [ht₀, hc₁₀, hc₂₀]⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc₁, hc₂, ht, hc12, hc1t, hc2t⟩,
      dite_eq_left ⟨hc₁₀, hc₂₀, ht₀, h12, h1t, h2t⟩, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact hinv_eq c₁ (by simp)
      · exact hinv_eq c₂ (by simp)
      · exact hinv_eq t (by simp))
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
private def pushWire {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') (w : ℕ) : ℕ :=
  if h : w < W₀ then (e ⟨w, h⟩ : ℕ) else 0
private lemma pushWire_of_lt {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') {w : ℕ} (hw : w < W₀) :
    pushWire e w = (e ⟨w, hw⟩ : ℕ) := by
  dsimp [pushWire]; rw [dite_eq_left hw]
private def pushGate {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') (g : GateCode) : GateCode :=
  (g.1, pushWire e g.2.1, g.2.2.map (pushWire e))
private lemma toPlacedGate?_pushGate {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') {g : GateCode}
    (hg : WellFormed W₀ g) :
    WellFormed W' (pushGate e g) ∧
      toPlacedGate? W' (pushGate e g) = (toPlacedGate? W₀ g).map (PlacedGate.mapWires e) := by
  have hfwd_lt (w : ℕ) (hw : w < W₀) : pushWire e w < W' := by
    rw [pushWire_of_lt e hw]; exact (e ⟨w, hw⟩).isLt
  have hfwd_inj {w₁ w₂ : ℕ} (hw₁ : w₁ < W₀) (hw₂ : w₂ < W₀) (heq : pushWire e w₁ = pushWire e w₂) :
      w₁ = w₂ := by
    rw [pushWire_of_lt e hw₁, pushWire_of_lt e hw₂] at heq
    exact congrArg Fin.val (e.injective (Fin.ext heq))
  have key {ar : ℕ} (U : Gate ar) (A : Fin ar ↪ Fin W₀) (A' : Fin ar ↪ Fin W')
      (hA : ∀ i, A' i = e (A i)) :
      (⟨ar, U, A'⟩ : PlacedGate W') = PlacedGate.mapWires e ⟨ar, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext hA
  match g, hg with
  | (true, t, []), hg =>
    have ht' := hfwd_lt t hg.1
    simp only [pushGate, List.map]
    refine ⟨⟨ht', rfl⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ht', dite_eq_left hg.1, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact pushWire_of_lt e hg.1)
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W₀ := hg.2.2 t (by simp)
    have ht' := hfwd_lt t ht
    simp only [pushGate, List.map]
    refine ⟨⟨by simp, List.nodup_singleton _, by simp [ht']⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ht', dite_eq_left ht, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact pushWire_of_lt e ht)
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W₀ := hlt t (by simp)
    have hc : c < W₀ := hlt c (by simp)
    have hct : c ≠ t := Ne.symm (by simpa using hnd)
    have ht' := hfwd_lt t ht
    have hc' := hfwd_lt c hc
    have hct' : pushWire e c ≠ pushWire e t := fun h ↦ hct (hfwd_inj hc ht h)
    simp only [pushGate, List.map]
    refine ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [Ne.symm hct'], List.nodup_singleton _⟩,
      by simp [ht', hc']⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc', ht', hct'⟩, dite_eq_left ⟨hc, ht, hct⟩, Option.map_some,
      Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact pushWire_of_lt e hc
      · exact pushWire_of_lt e ht)
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W₀ := hlt t (by simp)
    have hc₁ : c₁ < W₀ := hlt c₁ (by simp)
    have hc₂ : c₂ < W₀ := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hc12 : c₁ ≠ c₂ := hnd.2
    have hc1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
    have hc2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
    have ht' := hfwd_lt t ht
    have hc₁' := hfwd_lt c₁ hc₁
    have hc₂' := hfwd_lt c₂ hc₂
    have h12 : pushWire e c₁ ≠ pushWire e c₂ := fun h ↦ hc12 (hfwd_inj hc₁ hc₂ h)
    have h1t : pushWire e c₁ ≠ pushWire e t := fun h ↦ hc1t (hfwd_inj hc₁ ht h)
    have h2t : pushWire e c₂ ≠ pushWire e t := fun h ↦ hc2t (hfwd_inj hc₂ ht h)
    simp only [pushGate, List.map]
    refine ⟨⟨by simp, by simp [Ne.symm h1t, Ne.symm h2t, h12], by simp [ht', hc₁', hc₂']⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc₁', hc₂', ht', h12, h1t, h2t⟩,
      dite_eq_left ⟨hc₁, hc₂, ht, hc12, hc1t, hc2t⟩, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact pushWire_of_lt e hc₁
      · exact pushWire_of_lt e hc₂
      · exact pushWire_of_lt e ht)
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
private lemma measureProb_mapWires_sum_embedState {W₀ m₀ Ntot : ℕ}
    (hW₀_pos : 0 < W₀) (hN_pos : 0 < Ntot)
    (C₀ : Circuit W₀) (e₀ : Fin m₀ ↪ Fin W₀) (x : List Bool)
    (E : Fin W₀ ↪ Fin Ntot) (hE0 : E ⟨0, hW₀_pos⟩ = ⟨0, hN_pos⟩)
    {σ : Type} [Fintype σ] (aux : σ → Fin Ntot → Bool)
    (hdisj : ∀ {s₁ s₂ : σ} {Y : Fin Ntot → Bool},
      AgreeOff E Y (aux s₁) → AgreeOff E Y (aux s₂) → s₁ = s₂)
    (v : σ → Qubits m₀) :
    let L₀ : Qubits m₀ →ₗ[ℂ] EuclideanSpace ℂ (accepting W₀) :=
      restrictOutcomes (accepting W₀) ∘ₗ
        (Circuit.eval C₀).toLinearMap ∘ₗ
        (embedState e₀ (inputState W₀ x)).toLinearMap
    measureProb
      (Circuit.eval (C₀.mapWires E)
        (∑ s : σ, embedState E (aux s) (embedState e₀ (inputState W₀ x) (v s))))
      (accepting Ntot) =
      ∑ s : σ, ‖L₀ (v s)‖ ^ 2 := by
  intro L₀
  simp only [map_sum, Circuit.eval_mapWires_embedState]
  rw [measureProb]
  have hpoint (Y : Fin Ntot → Bool) :
      ‖(∑ s : σ, embedState E (aux s)
        (Circuit.eval C₀ (embedState e₀ (inputState W₀ x) (v s)))).ofLp Y‖ ^ 2 =
        ∑ s : σ, ‖(embedState E (aux s)
          (Circuit.eval C₀ (embedState e₀ (inputState W₀ x) (v s)))).ofLp Y‖ ^ 2 := by
    by_cases hex : ∃ s₀, AgreeOff E Y (aux s₀)
    · obtain ⟨s₀, hs₀⟩ := hex
      rw [WithLp.ofLp_sum, Finset.sum_apply,
        sum_eq_single s₀ (fun s _ hne ↦ by
          rw [embedState_apply]
          have hna : ¬ AgreeOff E Y (aux s) := fun ha ↦ hne (hdisj ha hs₀)
          simp [hna]) (by simp),
        sum_eq_single s₀ (fun s _ hne ↦ by
          rw [embedState_apply]
          have hna : ¬ AgreeOff E Y (aux s) := fun ha ↦ hne (hdisj ha hs₀)
          simp [hna]) (by simp)]
    · push Not at hex
      rw [WithLp.ofLp_sum, Finset.sum_apply,
        sum_eq_zero (fun s _ ↦ by rw [embedState_apply]; simp [hex s]),
        sum_eq_zero (fun s _ ↦ by rw [embedState_apply]; simp [hex s]),
        norm_zero, sq, mul_zero]
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  set Φ := Circuit.eval C₀ (embedState e₀ (inputState W₀ x) (v s))
  have hsum_acc :
      (∑ Y ∈ accepting Ntot, ‖(embedState E (aux s) Φ).ofLp Y‖ ^ 2) =
        ∑ Y : Fin Ntot → Bool,
          if Y ∈ accepting Ntot then ‖(embedState E (aux s) Φ).ofLp Y‖ ^ 2 else 0 := by
    simp
  rw [hsum_acc]
  have hterm (Y : Fin Ntot → Bool) :
      (if Y ∈ accepting Ntot then ‖(embedState E (aux s) Φ).ofLp Y‖ ^ 2 else 0) =
        if AgreeOff E Y (aux s) then
          (if (Y ∘ E) ∈ accepting W₀ then ‖Φ.ofLp (Y ∘ E)‖ ^ 2 else 0)
        else 0 := by
    rw [embedState_apply]
    by_cases ha : AgreeOff E Y (aux s)
    · have hacc_iff : Y ∈ accepting Ntot ↔ (Y ∘ E) ∈ accepting W₀ := by
        rw [mem_accepting hN_pos, mem_accepting hW₀_pos, ← hE0]; rfl
      simp [ha, hacc_iff]
    · by_cases hY : Y ∈ accepting Ntot <;> simp [hY, ha]
  rw [sum_congr rfl fun Y _ ↦ hterm Y, sum_agreeOff E (aux s)]
  simp only [glue_comp]
  have hfilt : (univ.filter fun u ↦ u ∈ accepting W₀) = accepting W₀ := by ext; simp
  rw [← sum_filter, hfilt, ← measureProb, ← norm_restrictOutcomes_sq]
  rfl
/-- **Wire compression and advice-register compression**: for `n ≥ 1`, any `S`-gate circuit `gs`
well-formed on an arbitrarily wide register `W ≥ n + m` with unit advice state `ψ : Qubits m` can
be replaced by a circuit `gs'` of length `≤ S` on `n + 6 * S + 3 * S` qubits and a unit advice
state `ψ' : Qubits (6 * S)` achieving the exact same acceptance probability on every `n`-bit input
`x`. -/
theorem exists_compressed_advice_circuit {n S W m : ℕ} (hn : 0 < n) (hW : n + m ≤ W)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed W g) (hlen : gs.length ≤ S)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) :
    ∃ (gs' : List GateCode) (ψ' : Qubits (6 * S)),
      gs'.length ≤ S ∧
      (∀ g ∈ gs', WellFormed (n + 6 * S + 3 * S) g) ∧
      ‖ψ'‖ = 1 ∧
      ∀ (x : List Bool) (hx : x.length = n),
        rawVerifierAcceptProb (n + 6 * S + 3 * S) (6 * S)
          (by omega : x.length + 6 * S ≤ n + 6 * S + 3 * S) gs' x ψ' =
          rawVerifierAcceptProb W m (hx ▸ hW) gs x ψ := by
  classical
  -- Step 1: Identify active witness wires (`≤ 3 * S`) and active ancilla wires (`≤ 3 * S`).
  let usedList : List ℕ := gs.flatMap fun g ↦ g.2.1 :: g.2.2
  have hused_len : usedList.length ≤ 3 * S :=
    (length_flatMap_gateWires_le hgs).trans (Nat.mul_le_mul_left 3 hlen)
  let actWit : Finset (Fin m) := univ.filter fun i : Fin m ↦ n + i.val ∈ usedList
  let actAnc : Finset (Fin (W - (n + m))) :=
    univ.filter fun j : Fin (W - (n + m)) ↦ n + m + j.val ∈ usedList
  have hm₀_le : actWit.card ≤ 3 * S := by
    calc
      actWit.card = (actWit.image fun i : Fin m ↦ n + i.val).card :=
        (card_image_of_injective _ fun i₁ i₂ h ↦ Fin.ext (Nat.add_left_cancel h)).symm
      _ ≤ usedList.toFinset.card := card_le_card fun w hw ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
        exact List.mem_toFinset.mpr (mem_filter.mp hi).2
      _ ≤ usedList.length := List.toFinset_card_le _
      _ ≤ 3 * S := hused_len
  have hk₀_le : actAnc.card ≤ 3 * S := by
    calc
      actAnc.card = (actAnc.image fun j : Fin (W - (n + m)) ↦ n + m + j.val).card :=
        (card_image_of_injective _ fun j₁ j₂ h ↦ Fin.ext (Nat.add_left_cancel h)).symm
      _ ≤ usedList.toFinset.card := card_le_card fun w hw ↦ by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
        exact List.mem_toFinset.mpr (mem_filter.mp hj).2
      _ ≤ usedList.length := List.toFinset_card_le _
      _ ≤ 3 * S := hused_len
  set m₀ := actWit.card
  set k₀ := actAnc.card
  let eqWit : Fin m₀ ≃ actWit := actWit.equivFin.symm
  let eqAnc : Fin k₀ ≃ actAnc := actAnc.equivFin.symm
  let W₀ := n + m₀ + k₀
  have hW₀_pos : 0 < W₀ := by omega
  let eWVal (q : Fin W₀) : ℕ :=
    if _ : q.val < n then q.val
    else if h2 : q.val < n + m₀ then n + (eqWit ⟨q.val - n, by omega⟩).val.val
    else n + m + (eqAnc ⟨q.val - (n + m₀), by have := q.isLt; dsimp [W₀] at this; omega⟩).val.val
  have heWVal_lt (q : Fin W₀) : eWVal q < W := by
    have hq := q.isLt; dsimp [W₀] at hq; dsimp only [eWVal]
    split_ifs with h1 h2
    · omega
    · have := (eqWit ⟨q.val - n, by omega⟩).val.isLt; omega
    · have := (eqAnc ⟨q.val - (n + m₀), by omega⟩).val.isLt; omega
  let eW : Fin W₀ ↪ Fin W :=
    ⟨fun q ↦ ⟨eWVal q, heWVal_lt q⟩, fun q₁ q₂ heq ↦ by
      have hv : eWVal q₁ = eWVal q₂ := congrArg Fin.val heq
      have hq1 := q₁.isLt; have hq2 := q₂.isLt; dsimp [W₀] at hq1 hq2
      have hge_n {q : Fin W₀} (h : ¬ q.val < n) : n ≤ eWVal q := by
        dsimp only [eWVal]; split_ifs <;> omega
      have hlt_nm {q : Fin W₀} (h1 : ¬ q.val < n) (h2 : q.val < n + m₀) : eWVal q < n + m := by
        dsimp only [eWVal]; rw [dite_eq_right h1, dite_eq_left h2]
        have := (eqWit ⟨q.val - n, by omega⟩).val.isLt; omega
      have hge_nm {q : Fin W₀} (h1 : ¬ q.val < n) (h2 : ¬ q.val < n + m₀) : n + m ≤ eWVal q := by
        dsimp only [eWVal]; rw [dite_eq_right h1, dite_eq_right h2]; omega
      by_cases h1a : q₁.val < n
      · by_cases h1b : q₂.val < n
        · dsimp only [eWVal] at hv; rw [dite_eq_left h1a, dite_eq_left h1b] at hv; exact Fin.ext hv
        · exfalso
          have hge := hge_n h1b
          have hlt : eWVal q₁ < n := by dsimp only [eWVal]; rw [dite_eq_left h1a]; exact h1a
          omega
      · by_cases h1b : q₂.val < n
        · exfalso
          have hge := hge_n h1a
          have hlt : eWVal q₂ < n := by dsimp only [eWVal]; rw [dite_eq_left h1b]; exact h1b
          omega
        · by_cases h2a : q₁.val < n + m₀
          · by_cases h2b : q₂.val < n + m₀
            · dsimp only [eWVal] at hv
              rw [dite_eq_right h1a, dite_eq_left h2a, dite_eq_right h1b, dite_eq_left h2b] at hv
              have hsub : (eqWit ⟨q₁.val - n, by omega⟩).val =
                  (eqWit ⟨q₂.val - n, by omega⟩).val := Fin.ext (by omega)
              have := congrArg Fin.val (eqWit.injective (Subtype.ext hsub))
              dsimp at this; exact Fin.ext (by omega)
            · exfalso; have := hlt_nm h1a h2a; have := hge_nm h1b h2b; omega
          · by_cases h2b : q₂.val < n + m₀
            · exfalso; have := hge_nm h1a h2a; have := hlt_nm h1b h2b; omega
            · dsimp only [eWVal] at hv
              rw [dite_eq_right h1a, dite_eq_right h2a, dite_eq_right h1b, dite_eq_right h2b] at hv
              have hsub : (eqAnc ⟨q₁.val - (n + m₀), by omega⟩).val =
                  (eqAnc ⟨q₂.val - (n + m₀), by omega⟩).val := Fin.ext (by omega)
              have := congrArg Fin.val (eqAnc.injective (Subtype.ext hsub))
              dsimp at this; exact Fin.ext (by omega)⟩
  have heW_range {g : GateCode} (hg_mem : g ∈ gs) :
      ∀ w ∈ g.2.1 :: g.2.2, ∃ q : Fin W₀, (eW q : ℕ) = w := by
    intro w hw
    have hw_lt : w < W := by
      have hg := hgs g hg_mem
      obtain ⟨_ | _, t, cs⟩ := g
      · exact hg.2.2 w hw
      · rw [hg.2] at hw; rcases List.mem_singleton.mp hw with rfl; exact hg.1
    have hw_used : w ∈ usedList := List.mem_flatMap.mpr ⟨g, hg_mem, hw⟩
    by_cases h1 : w < n
    · refine ⟨⟨w, by dsimp [W₀]; omega⟩, ?_⟩
      change eWVal ⟨w, _⟩ = w
      dsimp only [eWVal]
      rw [dite_eq_left h1]
    · by_cases h2 : w < n + m
      · let i : Fin m := ⟨w - n, by omega⟩
        have hi : i ∈ actWit :=
          mem_filter.mpr ⟨mem_univ i, by simpa [i, show n + (w - n) = w by omega] using hw_used⟩
        let idx := eqWit.symm ⟨i, hi⟩
        refine ⟨⟨n + idx.val, by dsimp [W₀]; omega⟩, ?_⟩
        change eWVal ⟨n + idx.val, _⟩ = w
        dsimp only [eWVal]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [idx, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        dsimp [i]; omega
      · let j : Fin (W - (n + m)) := ⟨w - (n + m), by omega⟩
        have hw_sub : n + m + (w - (n + m)) = w := by omega
        have hj : j ∈ actAnc :=
          mem_filter.mpr ⟨mem_univ j, by simpa [j, hw_sub] using hw_used⟩
        let idx := eqAnc.symm ⟨j, hj⟩
        refine ⟨⟨n + m₀ + idx.val, by dsimp [W₀]; omega⟩, ?_⟩
        change eWVal ⟨n + m₀ + idx.val, _⟩ = w
        dsimp only [eWVal]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp only [idx, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        dsimp [j]; omega
  let gs₀ : List GateCode := gs.map (pullGate eW)
  have hgs₀_wf : ∀ g₀ ∈ gs₀, WellFormed W₀ g₀ := by
    intro g₀ hg₀
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    exact (toPlacedGate?_mapWires_pullGate eW (hgs g hg) (heW_range hg)).1
  have hcodes_W :
      Circuit.ofCodes W gs = (Circuit.ofCodes W₀ gs₀).mapWires eW := by
    simp only [gs₀, Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr rfl fun g hg ↦
      (toPlacedGate?_mapWires_pullGate eW (hgs g hg) (heW_range hg)).2
  -- Step 2: Push `gs₀` onto `W' = n + 6 * S + 3 * S`, placing `m₀` active witness wires in
  -- `n .. n + m₀ - 1`, leaving `n + m₀ .. n + 6 * S - 1` for purification/unused witness wires,
  -- and placing `k₀` active ancillas in `n + 6 * S .. n + 6 * S + k₀ - 1`.
  let W' := n + 6 * S + 3 * S
  let eSimVal (q : Fin W₀) : ℕ :=
    if _ : q.val < n + m₀ then q.val else n + 6 * S + (q.val - (n + m₀))
  have heSimVal_lt (q : Fin W₀) : eSimVal q < W' := by
    have hq := q.isLt; dsimp [W₀, W', eSimVal] at hq ⊢; split_ifs <;> omega
  let eSim : Fin W₀ ↪ Fin W' :=
    ⟨fun q ↦ ⟨eSimVal q, heSimVal_lt q⟩,
     fun q₁ q₂ heq ↦ by
      have hv : eSimVal q₁ = eSimVal q₂ := congrArg Fin.val heq
      have hq1 := q₁.isLt; have hq2 := q₂.isLt; dsimp [W₀, eSimVal] at hq1 hq2 hv
      split_ifs at hv <;> exact Fin.ext (by omega)⟩
  let gs' : List GateCode := gs₀.map (pushGate eSim)
  have hgs'_len : gs'.length ≤ S := by simp [gs', gs₀, hlen]
  have hgs'_wf : ∀ g' ∈ gs', WellFormed W' g' := by
    intro g' hg'
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
    exact (toPlacedGate?_pushGate eSim (hgs₀_wf g₀ hg₀)).1
  have hcodes_W' :
      Circuit.ofCodes W' gs' = (Circuit.ofCodes W₀ gs₀).mapWires eSim := by
    simp only [gs', Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr rfl fun g₀ hg₀ ↦
      (toPlacedGate?_pushGate eSim (hgs₀_wf g₀ hg₀)).2
  -- Step 3: Trace out inactive witness wires `actWitᶜ` of `ψ` to obtain a density matrix `ρ₀` on
  -- `Qubits m₀`, then purify `ρ₀` onto `Qubits (6 * S)`.
  let unactWit := actWitᶜ
  let sliceVec (u : unactWit → Bool) : Qubits m₀ :=
    WithLp.toLp 2 fun z : Fin m₀ → Bool ↦
      ψ.ofLp (fun i : Fin m ↦
        if hi : i ∈ actWit then z (eqWit.symm ⟨i, hi⟩) else u ⟨i, mem_compl.mpr hi⟩)
  let ρ₀ : Matrix (Fin m₀ → Bool) (Fin m₀ → Bool) ℂ :=
    ∑ u : unactWit → Bool, localPureState (sliceVec u)
  let recombEquiv : (Fin m₀ → Bool) × (unactWit → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun p i ↦
        if hi : i ∈ actWit then p.1 (eqWit.symm ⟨i, hi⟩) else p.2 ⟨i, mem_compl.mpr hi⟩
      invFun := fun y ↦ (fun r ↦ y (eqWit r).val, fun s ↦ y s.val)
      left_inv := fun ⟨z, u⟩ ↦ by
        ext r
        · simp
        · obtain ⟨i, hi⟩ := r
          have hnot : i ∉ actWit := mem_compl.mp hi
          simp [hnot]
      right_inv := fun y ↦ by
        funext i
        by_cases hi : i ∈ actWit <;> simp [hi] }
  have hρ₀_psd : ρ₀.PosSemidef := posSemidef_sum_local _ fun u _ ↦ posSemidef_localPureState _
  have hρ₀_tr : ρ₀.trace = 1 := by
    dsimp only [ρ₀]
    rw [trace_sum]
    simp_rw [trace_localPureState, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    rw [← Fintype.sum_prod_type_right (fun p : (Fin m₀ → Bool) × (unactWit → Bool) ↦
      ((‖(sliceVec p.2).ofLp p.1‖ ^ 2 : ℝ) : ℂ))]
    have hbij := Fintype.sum_equiv recombEquiv
      (fun p : (Fin m₀ → Bool) × (unactWit → Bool) ↦
        ((‖(sliceVec p.2).ofLp p.1‖ ^ 2 : ℝ) : ℂ))
      (fun y : Fin m → Bool ↦ ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ))
      (fun p ↦ by rfl)
    rw [hbij, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hψ]
    norm_num
  obtain ⟨w, b, hw, hsum, hρ₀_eq⟩ := exists_convex_localPureState hρ₀_psd hρ₀_tr
  -- Embed `b idx : Qubits m₀` on `0 .. m₀ - 1` and `ket idx` on `3 * S .. 3 * S + m₀ - 1` inside
  -- `Qubits (6 * S)`.
  let pair6S (z idx : Fin m₀ → Bool) : Fin (6 * S) → Bool :=
    fun q ↦
      if h1 : q.val < m₀ then z ⟨q.val, h1⟩
      else if h2 : 3 * S ≤ q.val ∧ q.val < 3 * S + m₀ then idx ⟨q.val - 3 * S, by omega⟩
      else false
  have hpair6S_eq {z₁ z₂ idx₁ idx₂ : Fin m₀ → Bool}
      (heq : pair6S z₁ idx₁ = pair6S z₂ idx₂) : z₁ = z₂ ∧ idx₁ = idx₂ := by
    refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
    · have := congrFun heq ⟨r.val, by omega⟩; simpa [pair6S, r.isLt] using this
    · have := congrFun heq ⟨3 * S + r.val, by omega⟩
      simpa [pair6S, show ¬ (3 * S + r.val < m₀) by omega,
        show 3 * S ≤ 3 * S + r.val ∧ 3 * S + r.val < 3 * S + m₀ by omega] using this
  let ψ' : Qubits (6 * S) :=
    ∑ idx : Fin m₀ → Bool,
      ((Real.sqrt (w idx) : ℝ) : ℂ) •
        ∑ z : Fin m₀ → Bool, (b idx).ofLp z • ket (pair6S z idx)
  have hψ'_norm : ‖ψ'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    -- Restrict support of `ψ'` to strings vanishing outside `[0, m₀) ∪ [3S, 3S + m₀)`.
    let suppPred (y : Fin (6 * S) → Bool) : Prop :=
      ∀ q : Fin (6 * S), ¬ q.val < m₀ → ¬ (3 * S ≤ q.val ∧ q.val < 3 * S + m₀) → y q = false
    have hzero_off (y : Fin (6 * S) → Bool) (hy : ¬ suppPred y) : ψ'.ofLp y = 0 := by
      simp only [ψ', WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      refine sum_eq_zero fun idx _ ↦ mul_eq_zero_of_right _ (sum_eq_zero fun z _ ↦ ?_)
      have hne_y : y ≠ pair6S z idx := fun heq ↦ hy fun q h1 h2 ↦ by rw [heq]; simp [pair6S, h1, h2]
      simp [hne_y]
    have hval_on (z idx : Fin m₀ → Bool) :
        ψ'.ofLp (pair6S z idx) = ((Real.sqrt (w idx) : ℝ) : ℂ) * (b idx).ofLp z := by
      simp only [ψ', WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      rw [sum_eq_single idx (fun idx' _ hne ↦ ?_) (by simp)]
      · congr 1
        rw [sum_eq_single z (fun z' _ hzne ↦ ?_) (by simp)]
        · simp
        · have hne_p : pair6S z idx ≠ pair6S z' idx := fun h ↦ hzne (hpair6S_eq h).1.symm
          simp [hne_p]
      · refine mul_eq_zero_of_right _ (sum_eq_zero fun z' _ ↦ ?_)
        have hne_p : pair6S z idx ≠ pair6S z' idx' := fun h ↦ hne (hpair6S_eq h).2.symm
        simp [hne_p]
    rw [← sum_filter_add_sum_filter_not univ suppPred, add_comm,
      sum_eq_zero (fun y hy ↦ by rw [hzero_off y (mem_filter.mp hy).2, norm_zero, sq, mul_zero]),
      zero_add]
    have hbij_sum :
        (∑ y ∈ univ.filter suppPred, ‖ψ'.ofLp y‖ ^ 2) =
          ∑ p : (Fin m₀ → Bool) × (Fin m₀ → Bool), w p.2 * ‖(b p.2).ofLp p.1‖ ^ 2 := by
      refine sum_bij
        (fun y _ ↦
          ((fun r : Fin m₀ ↦ y ⟨r.val, by omega⟩, fun r : Fin m₀ ↦ y ⟨3 * S + r.val, by omega⟩) :
            (Fin m₀ → Bool) × (Fin m₀ → Bool)))
        (fun _ _ ↦ mem_univ _)
        (fun y₁ hy₁ y₂ hy₂ heq ↦ by
          have hz := congrArg Prod.fst heq
          have hi := congrArg Prod.snd heq
          funext q
          by_cases h1 : q.val < m₀
          · exact congrFun hz ⟨q.val, h1⟩
          · by_cases h2 : 3 * S ≤ q.val ∧ q.val < 3 * S + m₀
            · have hr := congrFun hi ⟨q.val - 3 * S, by omega⟩
              dsimp only at hr
              have hq_eq : (⟨3 * S + (q.val - 3 * S), by omega⟩ : Fin (6 * S)) = q :=
                Fin.ext (by dsimp; omega)
              rwa [hq_eq] at hr
            · exact ((mem_filter.mp hy₁).2 q h1 h2).trans ((mem_filter.mp hy₂).2 q h1 h2).symm)
        (fun ⟨z, idx⟩ _ ↦ ⟨pair6S z idx, mem_filter.mpr ⟨mem_univ _, fun q h1 h2 ↦ by
          simp [pair6S, h1, h2]⟩, by
          ext r
          · dsimp only [pair6S]; rw [dite_eq_left r.isLt]
          · dsimp only [pair6S]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            simp⟩)
        (fun y hy ↦ by
          have hy_eq : y = pair6S (fun r ↦ y ⟨r.val, by omega⟩)
              (fun r ↦ y ⟨3 * S + r.val, by omega⟩) := by
            funext q
            by_cases h1 : q.val < m₀
            · dsimp only [pair6S]; rw [dite_eq_left h1]
            · by_cases h2 : 3 * S ≤ q.val ∧ q.val < 3 * S + m₀
              · dsimp only [pair6S]
                rw [dite_eq_right h1, dite_eq_left h2]
                congr 1; ext; dsimp; omega
              · rw [(mem_filter.mp hy).2 q h1 h2]
                dsimp only [pair6S]; rw [dite_eq_right h1, dite_eq_right h2]
          have hψ'_y :
              ψ'.ofLp y =
                ((Real.sqrt (w (fun r ↦ y ⟨3 * S + r.val, by omega⟩)) : ℝ) : ℂ) *
                  (b (fun r ↦ y ⟨3 * S + r.val, by omega⟩)).ofLp (fun r ↦ y ⟨r.val, by omega⟩) :=
            (congrArg ψ'.ofLp hy_eq).trans
              (hval_on (fun r ↦ y ⟨r.val, by omega⟩) (fun r ↦ y ⟨3 * S + r.val, by omega⟩))
          rw [hψ'_y, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (hw _)])
    rw [hbij_sum, Fintype.sum_prod_type_right]
    calc
      ∑ idx : Fin m₀ → Bool, ∑ z : Fin m₀ → Bool, w idx * ‖(b idx).ofLp z‖ ^ 2
        = ∑ idx : Fin m₀ → Bool, w idx * ‖b idx‖ ^ 2 := by
          refine sum_congr rfl fun idx _ ↦ ?_
          rw [← mul_sum, ← EuclideanSpace.norm_sq_eq]
      _ = ∑ idx : Fin m₀ → Bool, w idx := by
          refine sum_congr rfl fun idx _ ↦ ?_
          rw [b.orthonormal.1 idx, one_pow, mul_one]
      _ = 1 := hsum
  -- Step 4: Verify that for every `x` with `x.length = n`, both sides equal
  -- `densityQuadForm (L₀ x) ρ₀`, where `L₀ x` is the acceptance map on `W₀`.
  refine ⟨gs', ψ', hgs'_len, hgs'_wf, hψ'_norm, fun x hx ↦ ?_⟩
  let e₀ : Fin m₀ ↪ Fin W₀ := blockEmb n (by dsimp [W₀]; omega)
  let L₀ : Qubits m₀ →ₗ[ℂ] EuclideanSpace ℂ (accepting W₀) :=
    restrictOutcomes (accepting W₀) ∘ₗ
      (Circuit.eval (Circuit.ofCodes W₀ gs₀)).toLinearMap ∘ₗ
      (embedState e₀ (inputState W₀ x)).toLinearMap
  have hW_pos : 0 < W := by omega
  have hW'_pos : 0 < W' := by dsimp [W']; omega
  -- Evaluate RHS (`W`, `gs`, `ψ`):
  have hrhs : rawVerifierAcceptProb W m (hx ▸ hW) gs x ψ = localQuadForm L₀ ρ₀ := by
    rw [rawVerifierAcceptProb, hcodes_W]
    let auxW (u : unactWit → Bool) : Fin W → Bool :=
      fun q ↦ if h : n ≤ q.val ∧ q.val < n + m then
        (if hi : (⟨q.val - n, by omega⟩ : Fin m) ∈ actWit then false
         else u ⟨⟨q.val - n, by omega⟩, mem_compl.mpr hi⟩)
      else false
    have hdecomp_ψ :
        embedState (blockEmb x.length (hx ▸ hW)) (inputState W x) ψ =
          ∑ u : unactWit → Bool,
            embedState eW (auxW u) (embedState e₀ (inputState W₀ x) (sliceVec u)) := by
      rw [← sum_smul_ket ψ, map_sum, ← recombEquiv.sum_comp, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun u _ ↦ ?_
      conv_rhs => rw [← sum_smul_ket (sliceVec u)]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      have hsc : ψ.ofLp (recombEquiv (z, u)) = (sliceVec u).ofLp z := rfl
      rw [hsc]
      refine congrArg ((sliceVec u).ofLp z • ket ·) (funext fun q ↦ ?_)
      by_cases hq1 : q.val < n
      · have hsub : q = eW ⟨q.val, by dsimp [W₀]; omega⟩ := by
          ext
          change q.val = eWVal ⟨q.val, _⟩
          dsimp only [eWVal]
          rw [dite_eq_left hq1]
        conv_rhs => rw [hsub, glue_apply_emb]
        rw [glue_of_not _ _ _ (fun i hi ↦ by have := congrArg Fin.val hi; simp at this; omega),
          glue_of_not _ _ _ (fun i hi ↦ by have := congrArg Fin.val hi; simp [e₀] at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + m
        · let i : Fin m := ⟨q.val - n, by omega⟩
          have hsub_lhs : q = blockEmb x.length (hx ▸ hW) i :=
            Fin.ext (by simp [i, hx]; omega)
          conv_lhs => rw [hsub_lhs, glue_apply_emb]
          by_cases hi : i ∈ actWit
          · let idx := eqWit.symm ⟨i, hi⟩
            have hsub_rhs : q = eW ⟨n + idx.val, by dsimp [W₀]; omega⟩ := by
              ext
              change q.val = eWVal ⟨n + idx.val, _⟩
              dsimp only [eWVal]
              rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              simp only [idx, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
              dsimp [i]; omega
            conv_rhs => rw [hsub_rhs, glue_apply_emb]
            have he0 : (⟨n + idx.val, by dsimp [W₀]; omega⟩ : Fin W₀) = e₀ idx :=
              Fin.ext (by simp [e₀])
            rw [he0, glue_apply_emb]
            simp [recombEquiv, hi, idx]
          · rw [glue_of_not eW _ _ (fun r hr ↦ by
              have hv : eWVal r = q.val := congrArg Fin.val hr
              dsimp only [eWVal] at hv
              split_ifs at hv with ha hb
              · omega
              · have h_eq : (eqWit ⟨r.val - n, by omega⟩).val = i :=
                  Fin.ext (by dsimp [i]; omega)
                exact hi (h_eq ▸ (eqWit _).property)
              · omega)]
            change (if hi' : i ∈ actWit then z (eqWit.symm ⟨i, hi'⟩)
              else u ⟨i, mem_compl.mpr hi'⟩) = auxW u q
            dsimp only [auxW]
            rw [dite_eq_right hi, dite_eq_left ⟨by omega, hq2⟩, dite_eq_right hi]
        · rw [glue_of_not _ _ _ (fun i hi ↦ by
            have := congrArg Fin.val hi; simp [hx] at this; have := i.isLt; omega)]
          by_cases hanc : ∃ r : Fin k₀, n + m + (eqAnc r).val.val = q.val
          · obtain ⟨r, hr⟩ := hanc
            have hsub_rhs : q = eW ⟨n + m₀ + r.val, by dsimp [W₀]; omega⟩ := by
              ext
              change q.val = eWVal ⟨n + m₀ + r.val, _⟩
              dsimp only [eWVal]
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              simp [hr]
            conv_rhs => rw [hsub_rhs, glue_apply_emb]
            rw [glue_of_not e₀ _ _ (fun s hs ↦ by
              have := congrArg Fin.val hs; simp [e₀] at this; have := s.isLt; omega)]
            simp [inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega),
              List.getElem?_eq_none (show x.length ≤ n + m₀ + r.val by omega)]
          · rw [glue_of_not eW _ _ (fun s hs ↦ by
              have hv : eWVal s = q.val := congrArg Fin.val hs
              dsimp only [eWVal] at hv
              split_ifs at hv with ha hb
              · omega
              · have := (eqWit ⟨s.val - n, by omega⟩).val.isLt; omega
              · exact hanc ⟨⟨s.val - (n + m₀), by have := s.isLt; dsimp [W₀] at this; omega⟩, hv⟩)]
            simp [auxW, show ¬ (n ≤ q.val ∧ q.val < n + m) by omega, inputState,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega)]
    have heW0 : eW ⟨0, hW₀_pos⟩ = ⟨0, hW_pos⟩ := by
      ext
      change eWVal ⟨0, hW₀_pos⟩ = 0
      dsimp only [eWVal]
      rw [dite_eq_left hn]
    rw [hdecomp_ψ, measureProb_mapWires_sum_embedState hW₀_pos hW_pos
      (Circuit.ofCodes W₀ gs₀) e₀ x eW heW0 auxW
      (fun {u₁ u₂ Y} ha1 ha2 ↦ by
        funext ⟨i, hi⟩
        have hnot : i ∉ actWit := mem_compl.mp hi
        let q : Fin W := ⟨n + i.val, by omega⟩
        have hq_off : ∀ s : Fin W₀, eW s ≠ q := by
          intro s hs; have hv : eWVal s = n + i.val := congrArg Fin.val hs
          dsimp only [eWVal] at hv
          split_ifs at hv with h1 h2
          · omega
          · have h_eq : (eqWit ⟨s.val - n, by omega⟩).val = i := Fin.ext (by omega)
            exact hnot (h_eq ▸ (eqWit _).property)
          · omega
        have heq := (ha1 q hq_off).symm.trans (ha2 q hq_off)
        have hrange : n ≤ q.val ∧ q.val < n + m := by dsimp [q]; omega
        have hi_eq : (⟨q.val - n, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [q]; omega)
        simpa [auxW, hrange, hi_eq, hnot] using heq) sliceVec]
    dsimp only [ρ₀]
    have hsum1 : (∑ u : unactWit → Bool, localPureState (sliceVec u)) =
        ∑ u : unactWit → Bool, ((1 : ℝ) : ℂ) • localPureState (sliceVec u) := by simp
    rw [hsum1, localQuadForm_sum_real]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [localQuadForm_pureState, one_mul]
  -- Evaluate LHS (`W'`, `gs'`, `ψ'`):
  have hW'_x : x.length + 6 * S ≤ W' := by dsimp [W']; omega
  have hlhs : rawVerifierAcceptProb W' (6 * S) hW'_x gs' x ψ' = localQuadForm L₀ ρ₀ := by
    rw [rawVerifierAcceptProb, hcodes_W']
    let auxSim (idx : Fin m₀ → Bool) : Fin W' → Bool :=
      fun q ↦ if h : n + 3 * S ≤ q.val ∧ q.val < n + 3 * S + m₀ then
        idx ⟨q.val - (n + 3 * S), by omega⟩ else false
    have hdecomp_ψ' :
        embedState (blockEmb x.length hW'_x) (inputState W' x) ψ' =
          ∑ idx : Fin m₀ → Bool,
            embedState eSim (auxSim idx)
              (embedState e₀ (inputState W₀ x)
                (((Real.sqrt (w idx) : ℝ) : ℂ) • b idx)) := by
      dsimp only [ψ']
      rw [map_sum]
      refine sum_congr rfl fun idx _ ↦ ?_
      rw [map_smul, map_sum]
      conv_rhs => rw [← sum_smul_ket (b idx)]
      simp only [smul_sum, map_sum, map_smul, smul_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦
        congrArg ((((Real.sqrt (w idx) : ℝ) : ℂ) * (b idx).ofLp z) • ket ·) (funext fun q ↦ ?_)
      by_cases hq1 : q.val < n
      · have hlt_nm0 : q.val < n + m₀ := by omega
        have hsub : q = eSim ⟨q.val, by dsimp [W₀]; omega⟩ := by
          ext
          change q.val = eSimVal ⟨q.val, _⟩
          dsimp only [eSimVal]
          rw [dite_eq_left hlt_nm0]
        have hgl_r :=
          (congrArg (glue eSim (glue e₀ z (inputState W₀ x)) (auxSim idx)) hsub).trans
            (glue_apply_emb eSim _ _ ⟨q.val, by dsimp [W₀]; omega⟩)
        rw [hgl_r]
        rw [glue_of_not _ _ _ (fun r hr ↦ by
            have := congrArg Fin.val hr; simp [hx] at this; omega),
          glue_of_not _ _ _ (fun r hr ↦ by
            have := congrArg Fin.val hr; simp [e₀] at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + m₀
        · have hsub1 : q = blockEmb x.length hW'_x ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp [hx]; omega)
          have hsub2 : q = eSim ⟨q.val, by dsimp [W₀]; omega⟩ := by
            ext
            change q.val = eSimVal ⟨q.val, _⟩
            dsimp only [eSimVal]
            rw [dite_eq_left hq2]
          have hsub3 : (⟨q.val, by dsimp [W₀]; omega⟩ : Fin W₀) = e₀ ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp [e₀]; omega)
          have hgl_l :=
            (congrArg (glue (blockEmb x.length hW'_x) (pair6S z idx) (inputState W' x)) hsub1).trans
              (glue_apply_emb (blockEmb x.length hW'_x) _ _ ⟨q.val - n, by omega⟩)
          have hgl_r1 :=
            (congrArg (glue eSim (glue e₀ z (inputState W₀ x)) (auxSim idx)) hsub2).trans
              (glue_apply_emb eSim _ _ ⟨q.val, by dsimp [W₀]; omega⟩)
          have hgl_r2 :=
            (congrArg (glue e₀ z (inputState W₀ x)) hsub3).trans
              (glue_apply_emb e₀ z _ ⟨q.val - n, by omega⟩)
          rw [hgl_l, hgl_r1, hgl_r2]
          dsimp [pair6S]
          rw [dite_eq_left (show q.val - n < m₀ by omega)]
        · by_cases hq3 : q.val < n + 6 * S
          · have hsub1 : q = blockEmb x.length hW'_x ⟨q.val - n, by omega⟩ :=
              Fin.ext (by simp [hx]; omega)
            have hgl_l :=
              (congrArg (glue (blockEmb x.length hW'_x) (pair6S z idx) (inputState W' x))
                hsub1).trans
                (glue_apply_emb (blockEmb x.length hW'_x) _ _ ⟨q.val - n, by omega⟩)
            rw [hgl_l,
              glue_of_not eSim _ _ (fun s hs ↦ by
                have hv : eSimVal s = q.val := congrArg Fin.val hs
                dsimp only [eSimVal] at hv
                split_ifs at hv <;> omega)]
            dsimp [pair6S, auxSim]
            rw [dite_eq_right (show ¬ (q.val - n < m₀) by omega)]
            by_cases hpur : 3 * S ≤ q.val - n ∧ q.val - n < 3 * S + m₀
            · rw [dite_eq_left hpur, dite_eq_left (by omega)]
              congr 1; ext; dsimp; omega
            · rw [dite_eq_right hpur, dite_eq_right (by omega)]
          · by_cases hq4 : q.val < n + 6 * S + k₀
            · have hsub2 : q = eSim ⟨n + m₀ + (q.val - (n + 6 * S)), by dsimp [W₀]; omega⟩ :=
                Fin.ext (by
                  change q.val = eSimVal ⟨n + m₀ + (q.val - (n + 6 * S)), _⟩
                  dsimp only [eSimVal]
                  rw [dite_eq_right (by omega)]
                  omega)
              have hgl_r :=
                (congrArg (glue eSim (glue e₀ z (inputState W₀ x)) (auxSim idx)) hsub2).trans
                  (glue_apply_emb eSim _ _ ⟨n + m₀ + (q.val - (n + 6 * S)), by dsimp [W₀]; omega⟩)
              rw [hgl_r]
              rw [glue_of_not _ _ _ (fun r hr ↦ by
                  have := congrArg Fin.val hr; simp [hx] at this; have := r.isLt; omega),
                glue_of_not e₀ _ _ (fun r hr ↦ by
                  have := congrArg Fin.val hr; simp [e₀] at this; have := r.isLt; omega)]
              simp [inputState, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (show x.length ≤ q.val by omega),
                List.getElem?_eq_none (show x.length ≤ n + m₀ + (q.val - (n + 6 * S)) by omega)]
            · rw [glue_of_not _ _ _ (fun r hr ↦ by
                  have := congrArg Fin.val hr; simp [hx] at this; have := r.isLt; omega),
                glue_of_not eSim _ _ (fun s hs ↦ by
                  have hlt_s := s.isLt; dsimp [W₀] at hlt_s
                  have hv : eSimVal s = q.val := congrArg Fin.val hs
                  dsimp only [eSimVal] at hv
                  split_ifs at hv <;> omega)]
              simp [auxSim, show ¬ (n + 3 * S ≤ q.val ∧ q.val < n + 3 * S + m₀) by omega,
                inputState, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (show x.length ≤ q.val by omega)]
    have heSim0 : eSim ⟨0, hW₀_pos⟩ = ⟨0, hW'_pos⟩ := by
      ext
      change eSimVal ⟨0, hW₀_pos⟩ = 0
      dsimp only [eSimVal]
      rw [dite_eq_left (by omega)]
    rw [hdecomp_ψ', measureProb_mapWires_sum_embedState hW₀_pos hW'_pos
      (Circuit.ofCodes W₀ gs₀) e₀ x eSim heSim0
      auxSim
      (fun {idx₁ idx₂ Y} ha1 ha2 ↦ by
        funext r
        let q : Fin W' := ⟨n + 3 * S + r.val, by dsimp [W']; omega⟩
        have hq_off : ∀ s : Fin W₀, eSim s ≠ q := by
          intro s hs; have hv : eSimVal s = n + 3 * S + r.val := congrArg Fin.val hs
          dsimp only [eSimVal] at hv
          split_ifs at hv <;> omega
        have heq := (ha1 q hq_off).symm.trans (ha2 q hq_off)
        simpa [auxSim, q, show n + 3 * S ≤ n + 3 * S + r.val ∧
          n + 3 * S + r.val < n + 3 * S + m₀ by omega] using heq)
      (fun idx ↦ ((Real.sqrt (w idx) : ℝ) : ℂ) • b idx)]
    rw [hρ₀_eq, localQuadForm_sum_real]
    refine sum_congr rfl fun idx _ ↦ ?_
    rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hw idx), localQuadForm_pureState]
  rw [hlhs, hrhs]
-- Non-vacuity check: `{x | x.headD false = true}` belongs to `QuantumSIZE (fun _ ↦ 0)` and
-- `QuantumAdviceSIZE (fun _ ↦ 0)`.
example :
    ∃ L : Set (List Bool),
      L.Nonempty ∧ Lᶜ.Nonempty ∧
      L ∈ QuantumSIZE (fun _ ↦ 0) ∧
      L ∈ QuantumAdviceSIZE (fun _ ↦ 0) := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hQS : L ∈ QuantumSIZE (fun _ ↦ 0) := by
    refine ⟨fun n ↦ n + 1, fun _ ↦ [], fun n ↦ ⟨Nat.le_succ n, Nat.succ_pos n, by simp, by simp⟩,
      fun x ↦ ?_⟩
    have hp : codeAcceptProb (x.length + 1) [] x =
        if x.headD false = true then 1 else 0 := by
      rw [codeAcceptProb, Circuit.run, Circuit.ofCodes_nil, Circuit.eval_nil,
        measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos _)]
      rcases x with _ | ⟨b, xs⟩ <;> rfl
    rw [hp]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : x.headD false = true := by simpa [L] using hx
      simp only [hx', ↓reduceIte]; norm_num
    · have hx' : ¬x.headD false = true := by simpa [L] using hx
      simp only [hx']; norm_num
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hQS,
    QuantumSIZE_subset_QuantumAdviceSIZE _ hQS⟩
end PaperLib.Computability.Quantum
