/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Quantum.WireCompression

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Quantum Circuit Bitstring Encodings, EPR Mixed-State Preparation, and Classical Prefix Checks

Reusable polynomial-time quantum-circuit gadgets and linear-algebraic lemmas proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Linear-algebraic & EPR primitives (`norm_apply_sq_le_sum_ket`, `eprPairCodes`,
   `eval_eprPairCodes_zero`, `projOutcomes_eval_ofCodes_comm`,
   `acceptProb_append_hadamard_nonzero`, `norm_sum_embedState_sq`).
2. Fixed-width bitstring circuit decoding (`decodeCircuit`, `exists_code_decodeCircuit`,
   `computableInPolyTime_decodeCircuit`).
3. Input-XOR and prefix-match classical layers (`xorInputCodes`, `matchPrefsCodes`,
   `classicalRun_xorInputCodes_embedState`, `classicalRun_matchPrefsCodes_mem_accepting`).

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, 10th Anniversary Edition, ISBN 978-1-107-00217-3.
* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354,
  doi:10.1109/CCC.2006.32.

## Tags

quantum circuits, EPR pairs, circuit encoding, Hadamard padding, reversible matching
-/

public section

namespace PaperLib.Computability.Quantum

open WireCompressionModel PaperLib.Computability Finset
open _root_.Computability PaperLib.Computability.PolyCombinators
open scoped InnerProductSpace

/-! ### 0. Self-contained classical-gate, projection, and bitstring helpers -/
namespace CircuitEncodingModel

/-- Read bit `w` of `x : Fin m → Bool`, defaulting to `false` when `m ≤ w`. -/
@[expose] def readBit {m : ℕ} (x : Fin m → Bool) (w : ℕ) : Bool :=
  if h : w < m then x ⟨w, h⟩ else false
theorem readBit_of_lt {m : ℕ} (x : Fin m → Bool) {w : ℕ} (hw : w < m) :
    readBit x w = x ⟨w, hw⟩ := by simp [readBit, hw]
theorem readBit_of_le {m : ℕ} (x : Fin m → Bool) {w : ℕ} (hw : m ≤ w) :
    readBit x w = false := by simp [readBit, Nat.not_lt.mpr hw]
theorem readBit_fin {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    readBit x i.val = x i := by simp [readBit, i.isLt]
theorem funext_readBit {m : ℕ} {x y : Fin m → Bool} (h : ∀ w, readBit x w = readBit y w) :
    x = y := funext fun i ↦ by rw [← readBit_fin x i, ← readBit_fin y i, h i.val]
/-- Target wire of a `GateCode`. -/
@[expose] def target (g : GateCode) : ℕ := g.2.1
/-- Control wire list of a `GateCode`. -/
@[expose] def controls (g : GateCode) : List ℕ := g.2.2
@[simp] theorem target_mk (b : Bool) (t : ℕ) (cs : List ℕ) : target (b, t, cs) = t := rfl
@[simp] theorem controls_mk (b : Bool) (t : ℕ) (cs : List ℕ) : controls (b, t, cs) = cs := rfl
/-- Number of Hadamard gates in a gate list. -/
@[expose] def hadamardCount (gs : List GateCode) : ℕ := gs.countP fun g ↦ g.1
theorem hadamardCount_eq_countP (gs : List GateCode) :
    hadamardCount gs = gs.countP fun g ↦ g.1 := rfl
/-- Layer of `m` Hadamard gates on contiguous wires `o .. o + m - 1`. -/
@[expose] def hadamardCodes (o m : ℕ) : List GateCode :=
  (List.range m).map fun i ↦ (true, o + i, [])
theorem wellFormed_hadamardCodes {W o m : ℕ} (ho : o + m ≤ W) :
    ∀ g ∈ hadamardCodes o m, WellFormed W g := by
  intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  exact ⟨by have := List.mem_range.mp hi; omega, rfl⟩
/-- Predicate that every gate in `gs` is a well-formed classical gate (`NOT`/`CNOT`/`Toffoli`). -/
@[expose] def IsClassical (W : ℕ) (gs : List GateCode) : Prop :=
  ∀ g ∈ gs, g.1 = false ∧ WellFormed W g
theorem IsClassical.append {W : ℕ} {gs₁ gs₂ : List GateCode} :
    IsClassical W (gs₁ ++ gs₂) ↔ IsClassical W gs₁ ∧ IsClassical W gs₂ := by
  simp only [IsClassical, List.mem_append]; constructor
  · intro h; exact ⟨fun g hg ↦ h g (Or.inl hg), fun g hg ↦ h g (Or.inr hg)⟩
  · rintro ⟨h1, h2⟩ g (hg | hg); exacts [h1 g hg, h2 g hg]
theorem IsClassical.flatMap {α : Type*} {W : ℕ} {l : List α} {f : α → List GateCode}
    (h : ∀ a ∈ l, IsClassical W (f a)) : IsClassical W (l.flatMap f) := by
  intro g hg; obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hg; exact h a ha g hga
/-- One-step classical permutation of a gate code on `Fin m → Bool`. -/
@[expose] def classicalStep {m : ℕ} (g : GateCode) (x : Fin m → Bool) : Fin m → Bool :=
  if ht : g.2.1 < m then
    Function.update x ⟨g.2.1, ht⟩ (x ⟨g.2.1, ht⟩ ^^ g.2.2.all (readBit x))
  else x
/-- Left-to-right classical execution of a gate list on `Fin m → Bool`. -/
@[expose] def classicalRun {m : ℕ} : List GateCode → (Fin m → Bool) → (Fin m → Bool)
  | [], x => x
  | g :: gs, x => classicalRun gs (classicalStep g x)
@[simp] theorem classicalRun_nil {m : ℕ} (x : Fin m → Bool) : classicalRun [] x = x := rfl
@[simp] theorem classicalRun_cons {m : ℕ} (g : GateCode) (gs : List GateCode) (x : Fin m → Bool) :
    classicalRun (g :: gs) x = classicalRun gs (classicalStep g x) := rfl
theorem classicalRun_append {m : ℕ} (gs₁ gs₂ : List GateCode) (x : Fin m → Bool) :
    classicalRun (gs₁ ++ gs₂) x = classicalRun gs₂ (classicalRun gs₁ x) := by
  induction gs₁ generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (classicalStep g x)
theorem readBit_classicalStep {m : ℕ} (g : GateCode) (x : Fin m → Bool) (c : ℕ) :
    readBit (classicalStep g x) c =
      (readBit x c ^^ (decide (c = target g ∧ target g < m) && (controls g).all (readBit x))) := by
  by_cases ht : g.2.1 < m
  · simp only [classicalStep, ht, ↓reduceDIte, target, controls]
    by_cases hcm : c < m
    · rw [readBit_of_lt _ hcm, readBit_of_lt _ hcm]
      by_cases hct : c = g.2.1
      · subst hct; simp [Function.update_self]
      · simp [hct]
    · rw [readBit_of_le _ (Nat.not_lt.mp hcm), readBit_of_le _ (Nat.not_lt.mp hcm)]
      simp [show c ≠ g.2.1 by omega]
  · simp [classicalStep, ht, target]
theorem readBit_classicalRun_of_forall_ne {m : ℕ} {gs : List GateCode} {c : ℕ}
    (hne : ∀ g ∈ gs, target g ≠ c) (x : Fin m → Bool) :
    readBit (classicalRun gs x) c = readBit x c := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg'),
      readBit_classicalStep]
    have h0 : c ≠ target g := Ne.symm (hne g List.mem_cons_self)
    simp [h0]
private lemma all_readBit_classicalStep {m : ℕ} {g : GateCode} {cs : List ℕ}
    (h : target g ∉ cs) (x : Fin m → Bool) :
    cs.all (readBit (classicalStep g x)) = cs.all (readBit x) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have hb (w : ℕ) (hw : w ∈ cs) : readBit (classicalStep g x) w = readBit x w := by
    rw [readBit_classicalStep]; simp [show w ≠ target g from fun e ↦ h (e ▸ hw)]
  exact ⟨fun H w hw ↦ hb w hw ▸ H w hw, fun H w hw ↦ (hb w hw).symm ▸ H w hw⟩
theorem readBit_classicalRun_of_forall_notMem {m : ℕ} {gs : List GateCode}
    (hcl : IsClassical m gs) (hread : ∀ g ∈ gs, ∀ g' ∈ gs, target g ∉ controls g')
    (x : Fin m → Bool) (c : ℕ) :
    readBit (classicalRun gs x) c =
      gs.foldl (fun b g ↦ b ^^ (decide (c = g.2.1) && g.2.2.all (readBit x))) (readBit x c) := by
  have hgo : ∀ (l : List GateCode) (y : Fin m → Bool),
      (∀ g ∈ l, target g < m) → (∀ g ∈ l, ∀ g' ∈ l, target g ∉ controls g') →
      readBit (classicalRun l y) c =
        l.foldl (fun b g ↦ b ^^ (decide (c = g.2.1) && g.2.2.all (readBit y))) (readBit y c) := by
    intro l; induction l with
    | nil => intro _ _ _; rfl
    | cons g l ih =>
      intro y hlt hr
      rw [classicalRun_cons, ih (classicalStep g y) (fun g' h ↦ hlt g' (.tail _ h))
        (fun a ha b hb ↦ hr a (.tail _ ha) b (.tail _ hb)), List.foldl_cons, readBit_classicalStep]
      rw [show decide (c = target g ∧ target g < m) = decide (c = g.2.1) by
        simp [target, show g.2.1 < m from hlt g List.mem_cons_self]]
      have hfold (b0 : Bool) (l' : List GateCode) (hn : ∀ g' ∈ l', target g ∉ controls g') :
          l'.foldl (fun b g' ↦
            b ^^ (decide (c = g'.2.1) && g'.2.2.all (readBit (classicalStep g y)))) b0 =
          l'.foldl (fun b g' ↦ b ^^ (decide (c = g'.2.1) && g'.2.2.all (readBit y))) b0 := by
        induction l' generalizing b0 with
        | nil => rfl
        | cons g' l' ihl =>
          have hcg' : g'.2.2.all (readBit (classicalStep g y)) = g'.2.2.all (readBit y) :=
            all_readBit_classicalStep (hn g' List.mem_cons_self) y
          simp only [List.foldl_cons, hcg']
          exact ihl _ fun g'' h ↦ hn g'' (.tail _ h)
      exact hfold _ l fun g' h ↦ hr g List.mem_cons_self g' (.tail _ h)
  exact hgo gs x (fun g hg ↦ by
    rcases hcl g hg with ⟨hb, hwf⟩; rcases g with ⟨_ | _, t, cs⟩
    · exact hwf.2.2 t List.mem_cons_self
    · cases hb) hread
theorem readBit_classicalRun_of_mem {m : ℕ} {gs : List GateCode}
    (hlt : ∀ g ∈ gs, target g < m) (hnd : (gs.map target).Nodup)
    (hread : ∀ g ∈ gs, ∀ g' ∈ gs, target g ∉ controls g')
    (x : Fin m → Bool) {g : GateCode} (hg : g ∈ gs) :
    readBit (classicalRun gs x) (target g) =
      (readBit x (target g) ^^ (controls g).all (readBit x)) := by
  induction gs generalizing x with
  | nil => cases hg
  | cons g₀ gs ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [classicalRun_cons]
    rcases List.mem_cons.mp hg with rfl | hmem
    · rw [readBit_classicalRun_of_forall_ne (fun g' hg' e ↦ hnd'.1 (List.mem_map.mpr ⟨g', hg', e⟩)),
        readBit_classicalStep]; simp [hlt g List.mem_cons_self]
    · rw [ih (fun g' h ↦ hlt g' (.tail _ h)) hnd'.2
        (fun a ha b hb ↦ hread a (.tail _ ha) b (.tail _ hb)) (classicalStep g₀ x) hmem,
        readBit_classicalStep]
      have hne : target g ≠ target g₀ := fun e ↦ hnd'.1 (List.mem_map.mpr ⟨g, hmem, e⟩)
      simp [hne, all_readBit_classicalStep (hread g₀ List.mem_cons_self g (.tail _ hmem))]
/-- Orthogonal projection onto basis states satisfying `P`. -/
@[expose] noncomputable def projOutcomes {W : ℕ} (P : (Fin W → Bool) → Prop) [DecidablePred P] :
    Qubits W →ₗ[ℂ] Qubits W where
  toFun ψ := WithLp.toLp 2 fun x ↦ if P x then ψ.ofLp x else 0
  map_add' ψ₁ ψ₂ := by
    ext x
    change (if P x then (ψ₁ + ψ₂).ofLp x else 0) =
      (if P x then ψ₁.ofLp x else 0) + (if P x then ψ₂.ofLp x else 0)
    split_ifs <;> simp
  map_smul' c ψ := by
    ext x; change (if P x then (c • ψ).ofLp x else 0) = c * (if P x then ψ.ofLp x else 0)
    split_ifs <;> simp
theorem projOutcomes_apply {W : ℕ} (P : (Fin W → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits W) (x : Fin W → Bool) :
    (projOutcomes P ψ).ofLp x = if P x then ψ.ofLp x else 0 := rfl
theorem norm_projOutcomes_sq {W : ℕ} (P : (Fin W → Bool) → Prop) [DecidablePred P]
    (ψ : Qubits W) : ‖projOutcomes P ψ‖ ^ 2 = measureProb ψ (univ.filter P) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_; rw [projOutcomes_apply]; split_ifs <;> simp
theorem isSome_toPlacedGate?_iff {W : ℕ} {g : GateCode} :
    (toPlacedGate? W g).isSome ↔ WellFormed W g := by
  rcases g with ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩ <;> simp only [toPlacedGate?, WellFormed]
  · split_ifs with ht <;> simp [ht]
  · split_ifs with h
    · exact ⟨fun _ ↦ ⟨by simp, by simp [Ne.symm h.2.2], by simp [h.1, h.2.1]⟩, fun _ ↦ rfl⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; rintro ⟨-, hnd, hlt⟩
      exact h ⟨hlt c₁ (by simp), hlt t (by simp), Ne.symm (by simpa using hnd)⟩
  · split_ifs with h
    · exact ⟨fun _ ↦ ⟨by simp, by simp [Ne.symm h.2.2.2.2.1, Ne.symm h.2.2.2.2.2, h.2.2.2.1],
        by simp [h.1, h.2.1, h.2.2.1]⟩, fun _ ↦ rfl⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; rintro ⟨-, hnd, hlt⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true] at hnd
      exact h ⟨hlt c₁ (by simp), hlt c₂ (by simp), hlt t (by simp), hnd.2,
        fun h1 ↦ hnd.1 (Or.inl h1.symm), fun h2 ↦ hnd.1 (Or.inr h2.symm)⟩
  · simp
  · split_ifs with ht <;> simp [ht]
  · simp
  · simp
  · simp
@[simp] theorem Circuit.eval_cons {m : ℕ} (g : PlacedGate m) (gs : Circuit m) (ψ : Qubits m) :
    Circuit.eval (g :: gs) ψ = Circuit.eval gs (g.eval ψ) := rfl
private lemma glue_fin1 {W : ℕ} (e : Fin 1 ↪ Fin W) {a : Fin W} (ha : e 0 = a)
    (v : Fin 1 → Bool) (y : Fin W → Bool) :
    glue e v y = Function.update y a (v 0) := funext fun j ↦ by
  subst ha; by_cases hj : j = e 0
  · subst hj; rw [glue_apply_emb, Function.update_self]
  · rw [glue_of_not _ _ _ fun i ↦ by fin_cases i; exact Ne.symm hj, Function.update_of_ne hj]
theorem eval_toPlacedGate_ket {W t : ℕ} {cs : List ℕ} {pg : PlacedGate W}
    (hpg : toPlacedGate? W (false, t, cs) = some pg) (ht : t < W) (z : Fin W → Bool) :
    pg.eval (ket z) = ket (Function.update z ⟨t, ht⟩
      (z ⟨t, ht⟩ ^^ cs.all fun c ↦ (List.ofFn z).getD c false)) := by
  have hget (c : ℕ) : (List.ofFn z).getD c false = readBit z c := by
    by_cases hc : c < W
    · simp [readBit_of_lt z hc, List.getD_eq_getElem?_getD, hc]
    · simp [readBit_of_le z (Nat.not_lt.mp hc), List.getD_eq_getElem?_getD, hc]
  simp_rw [hget]
  have hperm_ket {ar : ℕ} (σ : (Fin ar → Bool) ≃ (Fin ar → Bool)) (emb : Fin ar ↪ Fin W) :
      (⟨ar, Gate.perm σ, emb⟩ : PlacedGate W).eval (ket z) = ket (glue emb (σ (z ∘ emb)) z) := by
    ext y
    change (ket z).ofLp (glue emb (σ.symm (y ∘ emb)) y) = (ket (glue emb (σ (z ∘ emb)) z)).ofLp y
    rw [ket_apply, ket_apply]
    have hiff : glue emb (σ.symm (y ∘ emb)) y = z ↔ y = glue emb (σ (z ∘ emb)) z := by
      constructor
      · intro h
        have hcomp : σ.symm (y ∘ emb) = z ∘ emb := by
          simpa [glue_comp] using congrArg (· ∘ emb) h
        have hy : y ∘ emb = σ (z ∘ emb) := by rw [← hcomp, σ.apply_symm_apply]
        rw [← hy, glue_eq_self_of_agreeOff fun j hj ↦ by rw [← h, glue_of_not _ _ _ hj]]
      · rintro rfl
        rw [glue_comp, σ.symm_apply_apply]; funext j; by_cases h : ∃ i, emb i = j
        · rcases h with ⟨i, rfl⟩; rw [glue_apply_emb]; rfl
        · push Not at h; rw [glue_of_not _ _ _ h, glue_of_not _ _ _ h]
    by_cases h : y = glue emb (σ (z ∘ emb)) z
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩
  · simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hpg; subst hpg
    dsimp only [Gate.not]; rw [hperm_ket, glue_fin1 _ (a := ⟨t, ht⟩) rfl]; congr 1
  · simp only [toPlacedGate?] at hpg; split_ifs at hpg with h
    cases Option.some.inj hpg; dsimp only [Gate.cnot]; rw [hperm_ket]; congr 1; funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj
      exact (glue_apply_emb ⟨![⟨c₁, h.1⟩, ⟨t, h.2.1⟩], _⟩ _ z 1).trans
        (by simp [Function.update_self, readBit_of_lt z h.1]; rfl)
    · by_cases hjc : j = ⟨c₁, h.1⟩
      · subst hjc
        exact (glue_apply_emb ⟨![⟨c₁, h.1⟩, ⟨t, h.2.1⟩], _⟩ _ z 0).trans
          (by rw [Function.update_of_ne hj]; rfl)
      · rw [glue_of_not _ _ _ fun i ↦ by fin_cases i; exacts [Ne.symm hjc, Ne.symm hj],
          Function.update_of_ne hj]
  · simp only [toPlacedGate?] at hpg; split_ifs at hpg with h
    cases Option.some.inj hpg; dsimp only [Gate.toffoli]; rw [hperm_ket]; congr 1; funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj
      exact (glue_apply_emb ⟨![⟨c₁, h.1⟩, ⟨c₂, h.2.1⟩, ⟨t, h.2.2.1⟩], _⟩ _ z 2).trans
        (by simp [Function.update_self, readBit_of_lt z h.1, readBit_of_lt z h.2.1]; rfl)
    · by_cases hj1 : j = ⟨c₁, h.1⟩
      · subst hj1
        exact (glue_apply_emb ⟨![⟨c₁, h.1⟩, ⟨c₂, h.2.1⟩, ⟨t, h.2.2.1⟩], _⟩ _ z 0).trans
          (by rw [Function.update_of_ne hj]; rfl)
      · by_cases hj2 : j = ⟨c₂, h.2.1⟩
        · subst hj2
          exact (glue_apply_emb ⟨![⟨c₁, h.1⟩, ⟨c₂, h.2.1⟩, ⟨t, h.2.2.1⟩], _⟩ _ z 1).trans
            (by rw [Function.update_of_ne hj]; rfl)
        · rw [glue_of_not _ _ _ fun i ↦ by
              fin_cases i; exacts [Ne.symm hj1, Ne.symm hj2, Ne.symm hj],
            Function.update_of_ne hj]
  · simp [toPlacedGate?] at hpg
theorem eval_toPlacedGate_hadamard_ket {W t : ℕ} {pg : PlacedGate W}
    (hpg : toPlacedGate? W (true, t, []) = some pg) (ht : t < W) (z : Fin W → Bool) :
    pg.eval (ket z) = ∑ b : Bool,
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if b && z ⟨t, ht⟩ then -1 else 1) •
        ket (Function.update z ⟨t, ht⟩ b) := by
  simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hpg; subst hpg
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    ((ket z).ofLp (glue ⟨![⟨t, ht⟩], _⟩ (fun _ ↦ false) y) +
      (if y ⟨t, ht⟩ then (-1 : ℂ) else 1) *
        (ket z).ofLp (glue ⟨![⟨t, ht⟩], _⟩ (fun _ ↦ true) y)) = _
  simp only [ket_apply]
  rw [glue_fin1 _ (a := ⟨t, ht⟩) rfl, glue_fin1 _ (a := ⟨t, ht⟩) rfl]
  by_cases hoff : ∀ j : Fin W, j ≠ ⟨t, ht⟩ → y j = z j
  · have h1 (b : Bool) : Function.update y ⟨t, ht⟩ b = z ↔ z ⟨t, ht⟩ = b :=
      ⟨fun h ↦ by simpa using (congrFun h ⟨t, ht⟩).symm, fun h ↦ funext fun j ↦ by
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj, hoff j hj]⟩
    have h2 (b : Bool) : y = Function.update z ⟨t, ht⟩ b ↔ y ⟨t, ht⟩ = b :=
      ⟨fun h ↦ by simpa using congrFun h ⟨t, ht⟩, fun h ↦ funext fun j ↦ by
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj, hoff j hj]⟩
    simp only [h1, h2]
    cases y ⟨t, ht⟩ <;> cases z ⟨t, ht⟩ <;> simp
  · push Not at hoff; obtain ⟨j₀, hj₀, hne⟩ := hoff
    have h1 (b : Bool) : Function.update y ⟨t, ht⟩ b ≠ z := fun h ↦ hne (by
      have := congrFun h j₀; rwa [Function.update_of_ne hj₀] at this)
    have h2 (b : Bool) : y ≠ Function.update z ⟨t, ht⟩ b := fun h ↦ hne (by
      have := congrFun h j₀; rwa [Function.update_of_ne hj₀] at this)
    simp [h1, h2]
theorem Circuit.eval_ofCodes_ket {W : ℕ} {gs : List GateCode} (hcl : IsClassical W gs)
    (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W gs) (ket x) = ket (classicalRun gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rcases hcl g List.mem_cons_self with ⟨hb, hwf⟩
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hwf)
    have hC : Circuit.ofCodes W (g :: gs) = pg :: Circuit.ofCodes W gs := by
      simp [Circuit.ofCodes, hpg]
    rcases g with ⟨_ | _, t, cs⟩
    · have ht : t < W := hwf.2.2 t List.mem_cons_self
      rw [hC, Circuit.eval_cons, classicalRun_cons, eval_toPlacedGate_ket hpg ht]
      have hget (c : ℕ) : (List.ofFn x).getD c false = readBit x c := by
        by_cases hc : c < W
        · simp [readBit_of_lt x hc, List.getD_eq_getElem?_getD, hc]
        · simp [readBit_of_le x (Nat.not_lt.mp hc), List.getD_eq_getElem?_getD, hc]
      have hstep : Function.update x ⟨t, ht⟩
            (x ⟨t, ht⟩ ^^ cs.all fun c ↦ (List.ofFn x).getD c false) =
          classicalStep (false, t, cs) x := by
        simp only [classicalStep, ht, ↓reduceDIte, hget]
      rw [hstep, ih fun g' hg' ↦ hcl g' (List.mem_cons_of_mem _ hg')]
    · cases hb
theorem eval_hadamardCodes_ket {W o m : ℕ} (ho : o + m ≤ W) (x : Fin W → Bool)
    (hx : ∀ i : Fin m, x (blockEmb o ho i) = false) :
    Circuit.eval (Circuit.ofCodes W (hadamardCodes o m)) (ket x) =
      ∑ z : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • ket (glue (blockEmb o ho) z x) := by
  induction m with
  | zero =>
    have hgl (z : Fin 0 → Bool) : glue (blockEmb o ho) z x = x := funext fun _ ↦
      glue_of_not _ _ _ fun i ↦ Fin.elim0 i
    simp [hadamardCodes, hgl]
  | succ m ih =>
    have hm : o + m ≤ W := by omega
    have hlt : o + m < W := by omega
    rw [show hadamardCodes o (m + 1) = hadamardCodes o m ++ [(true, o + m, [])] by
        simp [hadamardCodes, List.range_succ],
      Circuit.ofCodes_append, Circuit.eval_append, ih hm fun i ↦ hx ⟨i.val, by omega⟩, map_sum]
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
      (isSome_toPlacedGate?_iff.mpr (show WellFormed W (true, o + m, []) from ⟨hlt, rfl⟩))
    rw [show Circuit.ofCodes W [(true, o + m, [])] = [pg] by simp [Circuit.ofCodes, hpg]]
    have hstep (z : Fin m → Bool) :
        Circuit.eval [pg] (ket (glue (blockEmb o hm) z x)) =
          ∑ b : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ket (Function.update (glue (blockEmb o hm) z x) ⟨o + m, hlt⟩ b) := by
      rw [Circuit.eval_cons, Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hpg hlt]
      have h0 : glue (blockEmb o hm) z x ⟨o + m, hlt⟩ = false := by
        rw [glue_of_not _ _ _ fun i hi ↦ by
          have h := congrArg Fin.val hi; rw [blockEmb_apply_val] at h
          dsimp only at h; have := i.isLt; omega]
        exact hx ⟨m, Nat.lt_succ_self m⟩
      simp [h0]
    simp_rw [map_smul, hstep, Finset.smul_sum, smul_smul]
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun z ↦ (fun i ↦ z i.castSucc, z (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun z ↦ funext (Fin.lastCases (by simp) fun _ ↦ by simp)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e.symm _ _ fun p ↦ ?_
    have hgl : Function.update (glue (blockEmb o hm) p.1 x) ⟨o + m, hlt⟩ p.2 =
        glue (blockEmb o ho) (Fin.snoc p.1 p.2) x := funext fun j ↦ by
      by_cases hj : j = ⟨o + m, hlt⟩
      · subst hj
        have hi : blockEmb o ho (Fin.last m) = ⟨o + m, hlt⟩ := Fin.ext (by simp)
        rw [Function.update_self]; conv_rhs => rw [← hi]
        rw [glue_apply_emb, Fin.snoc_last]
      · rw [Function.update_of_ne hj]
        by_cases hjm : o ≤ j.val ∧ j.val < o + m
        · have hi1 : blockEmb o hm ⟨j.val - o, by omega⟩ = j := Fin.ext (by simp; omega)
          have hi2 : blockEmb o ho (Fin.castSucc ⟨j.val - o, by omega⟩) = j :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [← hi1]
          conv_rhs => rw [← hi2]
          rw [glue_apply_emb, glue_apply_emb, Fin.snoc_castSucc]
        · rw [glue_of_not _ _ _ fun i hi ↦ by
              have h := congrArg Fin.val hi; rw [blockEmb_apply_val] at h; have := i.isLt; omega,
            glue_of_not _ _ _ fun i hi ↦ by
              have h := congrArg Fin.val hi; rw [blockEmb_apply_val] at h
              rcases (by omega : i.val = m ∨ i.val < m) with him | hlt'
              · exact hj (Fin.ext (by dsimp; omega))
              · omega]
    simp only [e, Equiv.coe_fn_symm_mk, hgl, pow_succ]
/-- Prefix-free binary encoding of `GateCode`. -/
@[expose] def encGateCode : GateCode ↪ List Bool :=
  encPair encBool (encPair encUnary (encList encUnary))
/-- Polynomial-size list of all well-formed `{H, NOT, CNOT, Toffoli}` gates on `W` qubits. -/
@[expose] def validGateTable (W : ℕ) : List GateCode :=
  ((List.range W).map fun t ↦ (true, t, [])) ++
  ((List.range W).map fun t ↦ (false, t, [])) ++
  ((List.range W).flatMap fun t ↦
    (List.range W).flatMap fun c ↦ if c = t then [] else [(false, t, [c])]) ++
  ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c₁ ↦
    (List.range W).flatMap fun c₂ ↦
      if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then [] else [(false, t, [c₁, c₂])])
theorem wellFormed_mem_validGateTable {W : ℕ} {g : GateCode} :
    g ∈ validGateTable W ↔ WellFormed W g := by
  simp only [validGateTable, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  constructor
  · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, c, hc, hif⟩) |
        ⟨t, ht, c₁, hc₁, c₂, hc₂, hif⟩)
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
    match g, hg with
    | (true, t, []), hg => exact Or.inl (Or.inl (Or.inl ⟨t, hg.1, rfl⟩))
    | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
    | (false, t, []), hg => exact Or.inl (Or.inl (Or.inr ⟨t, hg.2.2 t (by simp), rfl⟩))
    | (false, t, [c]), ⟨_, hnd, hlt⟩ =>
      exact Or.inl (Or.inr ⟨t, hlt t (by simp), c, hlt c (by simp),
        by simp [show c ≠ t by simp at hnd; omega]⟩)
    | (false, t, [c₁, c₂]), ⟨_, hnd, hlt⟩ =>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true] at hnd
      exact Or.inr ⟨t, hlt t (by simp), c₁, hlt c₁ (by simp), c₂, hlt c₂ (by simp),
        by simp [show ¬(c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) by omega]⟩
    | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)
theorem length_validGateTable_pos {W : ℕ} (hW : 0 < W) : 0 < (validGateTable W).length :=
  List.length_pos_iff_exists_mem.mpr ⟨(true, 0, []), wellFormed_mem_validGateTable.mpr ⟨hW, rfl⟩⟩
/-- LSB-first natural number decoded from a bit list. -/
@[expose] def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs
/-- `b` low-order LSB-first bits of `n`. -/
@[expose] def lowBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, n => (n % 2 = 1) :: lowBits b (n / 2)
@[simp] theorem length_lowBits (b n : ℕ) : (lowBits b n).length = b := by
  induction b generalizing n with | zero => rfl | succ b ih => simp [lowBits, ih]
theorem ofBits_lowBits {b n : ℕ} (hn : n < 2 ^ b) : ofBits (lowBits b n) = n := by
  induction b generalizing n with
  | zero => simp at hn; simp [lowBits, ofBits, hn]
  | succ b ih =>
    simp only [lowBits, ofBits]; rw [ih (by rw [pow_succ'] at hn; omega)]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h] <;> omega
/-- `s`-th contiguous block of width `b` inside bit list `c`. -/
@[expose] def listRow (b s : ℕ) (c : List Bool) : List Bool := (c.drop (s * b)).take b

end CircuitEncodingModel

open CircuitEncodingModel

/-! ### 1. Linear-algebraic, projection-commutation, and EPR preparation primitives -/

private lemma hadamardCount_append (gs₁ gs₂ : List GateCode) :
    hadamardCount (gs₁ ++ gs₂) = hadamardCount gs₁ + hadamardCount gs₂ := by
  simp [hadamardCount_eq_countP, List.countP_append]

/-- Cauchy–Schwarz trace bound: for any linear map `A : Qubits p →ₗ[ℂ] Qubits W` and unit vector
`ψ : Qubits p`, `‖A ψ‖ ^ 2 ≤ ∑ z, ‖A (ket z)‖ ^ 2`. -/
theorem norm_apply_sq_le_sum_ket {p W : ℕ} (A : Qubits p →ₗ[ℂ] Qubits W)
    {ψ : Qubits p} (hψ : ‖ψ‖ = 1) :
    ‖A ψ‖ ^ 2 ≤ ∑ z : Fin p → Bool, ‖A (ket z)‖ ^ 2 := by
  have htri : ‖A ψ‖ ≤ ∑ z : Fin p → Bool, ‖ψ.ofLp z‖ * ‖A (ket z)‖ :=
    calc ‖A ψ‖ = ‖A (∑ z, ψ.ofLp z • ket z)‖ := by rw [sum_smul_ket]
      _ = ‖∑ z, ψ.ofLp z • A (ket z)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ z, ‖ψ.ofLp z • A (ket z)‖ := norm_sum_le _ _
      _ = ∑ z, ‖ψ.ofLp z‖ * ‖A (ket z)‖ := sum_congr rfl fun _ _ ↦ norm_smul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin p → Bool))
    (fun z ↦ ‖ψ.ofLp z‖) (fun z ↦ ‖A (ket z)‖)
  rw [show ∑ z, ‖ψ.ofLp z‖ ^ 2 = 1 by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow], one_mul] at hcs
  exact ((sq_le_sq₀ (norm_nonneg _)
    (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri).trans hcs

/-- EPR preparation circuit on two disjoint `len`-qubit registers (`baseA` and `baseB`). -/
def eprPairCodes (baseA baseB len : ℕ) : List GateCode :=
  hadamardCodes baseA len ++ (List.range len).map fun i ↦ (false, baseB + i, [baseA + i])
@[simp] theorem hadamardCount_eprPairCodes (baseA baseB len : ℕ) :
    hadamardCount (eprPairCodes baseA baseB len) = len := by
  rw [eprPairCodes, hadamardCount_append]
  simp [hadamardCount_eq_countP, hadamardCodes, List.countP_map, Function.comp_def]
theorem wellFormed_eprPairCodes {W baseA baseB len : ℕ}
    (hA : baseA + len ≤ W) (hB : baseB + len ≤ W)
    (hdisj : baseA + len ≤ baseB ∨ baseB + len ≤ baseA) :
    ∀ g ∈ eprPairCodes baseA baseB len, WellFormed W g := fun g hg ↦ by
  rcases List.mem_append.mp hg with hg | hg
  · exact wellFormed_hadamardCodes hA g hg
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi; exact ⟨by simp, by simp; omega, by simp; omega⟩

private theorem encList_eq_flatMap {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    encList enc xs = xs.flatMap fun x ↦ frameBits (enc x) := by
  induction xs with | nil => simp | cons x xs ih => simp [encList_cons, ih]
private theorem poly_frameTail {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) (tail : List Bool) :
    ComputableInPolyTime ea id (fun a ↦ (f a).flatMap (fun b ↦ [true, b]) ++ tail) := by
  have hblk : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun q : List Bool × ℕ ↦ [true, q.1.getD q.2 false]) :=
    polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst []))
  have hraw : ComputableInPolyTime (id : List Bool → List Bool) id
      (fun w : List Bool ↦ w.flatMap (fun b ↦ [true, b]) ++ tail) :=
    (papp ((plen (computableInPolyTime_id _)).build_flatMap_bool hblk) (pconst tail)).of_eq
      fun w ↦ by
        simp only [id_eq]; congr 1
        induction w with
        | nil => simp
        | cons b bs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
            List.flatMap_cons]
          simpa using congrArg ([true, b] ++ ·) ih
  exact hf.comp hraw
private theorem poly_frameBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun a ↦ frameBits (f a)) := poly_frameTail hf [false]
private theorem poly_encUnaryBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea id (fun a ↦ encUnary (f a)) :=
  (hf.build_flatMap_bool (pconst [true])).of_eq fun a ↦ by
    simp only [encUnary_apply]
    induction f a with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, List.replicate_succ']
private theorem poly_encGate0Raw {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft : α → ℕ}
    (hb : ComputableInPolyTime ea encodeBool fb) (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea id (fun a ↦ encGateCode (fb a, ft a, [])) :=
  (papp (poly_frameBits (polyTime_list_cons hb (pconst [])))
    (poly_frameBits (poly_encUnaryBits ht))).of_eq fun a ↦ by
    simp [encGateCode, encPair_apply, encBool, encList_nil, frameBits]; rfl
private theorem poly_encGate1Raw {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft fc : α → ℕ}
    (hb : ComputableInPolyTime ea encodeBool fb) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hc : ComputableInPolyTime ea unaryUnit fc) :
    ComputableInPolyTime ea id (fun a ↦ encGateCode (fb a, ft a, [fc a])) :=
  (papp (poly_frameBits (polyTime_list_cons hb (pconst [])))
    (papp (poly_frameBits (poly_encUnaryBits ht)) (poly_frameBits (poly_encUnaryBits hc)))).of_eq
    fun a ↦ by simp [encGateCode, encPair_apply, encBool, encList_cons, encList_nil, frameBits]; rfl
private theorem poly_encGate2Raw {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft fc1 fc2 : α → ℕ}
    (hb : ComputableInPolyTime ea encodeBool fb) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hc1 : ComputableInPolyTime ea unaryUnit fc1) (hc2 : ComputableInPolyTime ea unaryUnit fc2) :
    ComputableInPolyTime ea id (fun a ↦ encGateCode (fb a, ft a, [fc1 a, fc2 a])) :=
  (papp (poly_frameBits (polyTime_list_cons hb (pconst [])))
    (papp (poly_frameBits (poly_encUnaryBits ht))
      (papp (poly_frameBits (poly_encUnaryBits hc1))
        (poly_frameBits (poly_encUnaryBits hc2))))).of_eq
    fun a ↦ by simp [encGateCode, encPair_apply, encBool, encList_cons, encList_nil, frameBits]; rfl
private theorem poly_encGate0 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft : α → ℕ}
    (hb : ComputableInPolyTime ea encodeBool fb) (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea id (fun a ↦ frameBits (encGateCode (fb a, ft a, []))) :=
  poly_frameBits (poly_encGate0Raw hb ht)
private theorem poly_encGate1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft fc : α → ℕ}
    (hb : ComputableInPolyTime ea encodeBool fb) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hc : ComputableInPolyTime ea unaryUnit fc) :
    ComputableInPolyTime ea id (fun a ↦ frameBits (encGateCode (fb a, ft a, [fc a]))) :=
  poly_frameBits (poly_encGate1Raw hb ht hc)
private theorem poly_encGate2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb : α → Bool} {ft fc1 fc2 : α → ℕ}
    (hb : ComputableInPolyTime ea encodeBool fb) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hc1 : ComputableInPolyTime ea unaryUnit fc1) (hc2 : ComputableInPolyTime ea unaryUnit fc2) :
    ComputableInPolyTime ea id (fun a ↦ frameBits (encGateCode (fb a, ft a, [fc1 a, fc2 a]))) :=
  poly_frameBits (poly_encGate2Raw hb ht hc1 hc2)

theorem computableInPolyTime_eprPairCodes {γ : Type} {enc : γ ↪ List Bool}
    {baseA baseB len : γ → ℕ}
    (hA : MultiTapePolyTime baseA enc encUnary)
    (hB : MultiTapePolyTime baseB enc encUnary)
    (hlen : MultiTapePolyTime len enc encUnary) :
    MultiTapePolyTime (fun c ↦ eprPairCodes (baseA c) (baseB c) (len c))
      enc (encList encGateCode) := by
  have hAu := hA.comp instHasCslibEncodingUnary.of_cslib
  have hBu := hB.comp instHasCslibEncodingUnary.of_cslib
  have hlu := hlen.comp instHasCslibEncodingUnary.of_cslib
  have h1 := hlu.build_flatMap_bool (poly_encGate0 (pconst true) (padd (pfst.comp hAu) psnd))
  have h2 := hlu.build_flatMap_bool (poly_encGate1 (pconst false)
    (padd (pfst.comp hBu) psnd) (padd (pfst.comp hAu) psnd))
  exact computableInPolyTime_of_encode_eq (papp h1 h2) fun c ↦ by
    simp [eprPairCodes, hadamardCodes, encList_eq_flatMap, List.flatMap_append, List.flatMap_map]

/-- Exact EPR state prepared by `eprPairCodes baseA baseB len` on the all-zero state:
`2 ^ (-len / 2) ∑ z, |z⟩_A |z⟩_B |0⟩_rest`. -/
theorem eval_eprPairCodes_zero {Wsub Wtot baseA baseB len : ℕ}
    (hsub : 0 + Wsub ≤ Wtot) (hA : baseA + len ≤ Wsub)
    (hB_ge : Wsub ≤ baseB) (hB_lt : baseB + len ≤ Wtot) :
    let eSub : Fin Wsub ↪ Fin Wtot := blockEmb 0 hsub
    let eA_sub : Fin len ↪ Fin Wsub := blockEmb baseA hA
    let eB : Fin len ↪ Fin Wtot := blockEmb baseB hB_lt
    Circuit.eval (Circuit.ofCodes Wtot (eprPairCodes baseA baseB len)) (ket fun _ ↦ false) =
      ∑ z : Fin len → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ len •
        embedState eSub (glue eB z fun _ ↦ false)
          (embedState eA_sub (fun _ ↦ false) (ket z)) := by
  intro eSub eA_sub eB
  have hA_tot : baseA + len ≤ Wtot := by omega
  let cnotGs : List GateCode := (List.range len).map fun i ↦ (false, baseB + i, [baseA + i])
  have hcnot_cl : IsClassical Wtot cnotGs := fun g hg ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi; exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  rw [eprPairCodes, Circuit.ofCodes_append, Circuit.eval_append,
    eval_hadamardCodes_ket hA_tot (fun _ ↦ false) (fun _ ↦ rfl), map_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, Circuit.eval_ofCodes_ket hcnot_cl, embedState_ket, embedState_ket]
  congr 2; refine funext_readBit fun c ↦ ?_
  have hlt : ∀ g ∈ cnotGs, target g < Wtot := fun g hg ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi; dsimp; omega
  have hnd : (cnotGs.map target).Nodup := by
    rw [List.map_map]; exact List.nodup_range.map fun _ _ h ↦ by dsimp at h; omega
  have hread : ∀ g ∈ cnotGs, ∀ g' ∈ cnotGs, target g ∉ controls g' := fun g hg g' hg' ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'; have := List.mem_range.mp hj; simp; omega
  by_cases hcB : baseB ≤ c ∧ c < baseB + len
  · have hval := readBit_classicalRun_of_mem hlt hnd hread
      (glue (blockEmb baseA hA_tot) z fun _ ↦ false)
      (List.mem_map.mpr ⟨c - baseB, List.mem_range.mpr (by omega), rfl⟩)
    simp only [target_mk, show baseB + (c - baseB) = c by omega, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true] at hval
    rw [hval, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
    rw [glue_of_not _ _ _ fun i hi ↦ by
      have := i.isLt; have := congrArg Fin.val hi; simp at this; omega]
    rw [show (⟨baseA + (c - baseB), by omega⟩ : Fin Wtot) =
      blockEmb baseA hA_tot ⟨c - baseB, by omega⟩ from Fin.ext (by simp), glue_apply_emb]
    rw [glue_of_not eSub _ _ fun i hi ↦ by
      have := i.isLt; have := congrArg Fin.val hi; simp [eSub] at this; omega]
    rw [show (⟨c, by omega⟩ : Fin Wtot) = eB ⟨c - baseB, by omega⟩ from
      Fin.ext (by simp [eB]; omega), glue_apply_emb, Bool.false_xor]
  · rw [readBit_classicalRun_of_forall_ne (fun g hg h ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi; dsimp at h; omega)]
    by_cases hc_lt : c < Wtot
    · rw [readBit_of_lt _ hc_lt, readBit_of_lt _ hc_lt]
      by_cases hcA : baseA ≤ c ∧ c < baseA + len
      · have h1 : (⟨c, hc_lt⟩ : Fin Wtot) = blockEmb baseA hA_tot ⟨c - baseA, by omega⟩ :=
          Fin.ext (by simp; omega)
        have h2 : (⟨c, hc_lt⟩ : Fin Wtot) = eSub ⟨c, by omega⟩ := Fin.ext (by simp [eSub])
        have h3 : (⟨c, by omega⟩ : Fin Wsub) = eA_sub ⟨c - baseA, by omega⟩ :=
          Fin.ext (by simp [eA_sub]; omega)
        rw [h1, glue_apply_emb, ← h1, h2, glue_apply_emb, h3, glue_apply_emb]
      · rw [glue_of_not _ _ _ fun i hi ↦ by
          have := i.isLt; have := congrArg Fin.val hi; simp at this; omega]
        by_cases hcSub : c < Wsub
        · rw [show (⟨c, hc_lt⟩ : Fin Wtot) = eSub ⟨c, hcSub⟩ from Fin.ext (by simp [eSub]),
            glue_apply_emb, glue_of_not eA_sub _ _ fun i hi ↦ by
              have := i.isLt; have := congrArg Fin.val hi; simp [eA_sub] at this; omega]
        · rw [glue_of_not eSub _ _ fun i hi ↦ by
              have := i.isLt; have := congrArg Fin.val hi; simp [eSub] at this; omega,
            glue_of_not eB _ _ fun i hi ↦ by
              have := i.isLt; have := congrArg Fin.val hi; simp [eB] at this; omega]
    · rw [readBit_of_le _ (not_lt.mp hc_lt), readBit_of_le _ (not_lt.mp hc_lt)]

/-- Applying a circuit whose gates never touch a wire set `S` commutes with projecting onto any
predicate depending only on wires in `S`. -/
theorem projOutcomes_eval_ofCodes_comm {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g)
    {P : (Fin W → Bool) → Prop} [DecidablePred P]
    (hP : ∀ g ∈ gs, ∀ y : Fin W → Bool, ∀ b : Bool,
      (ht : target g < W) → P (Function.update y ⟨target g, ht⟩ b) ↔ P y)
    (Φ : Qubits W) :
    projOutcomes P (Circuit.eval (Circuit.ofCodes W gs) Φ) =
      Circuit.eval (Circuit.ofCodes W gs) (projOutcomes P Φ) := by
  induction gs generalizing Φ with
  | nil => simp
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hP_g := hP g List.mem_cons_self
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hg)
    have hstep (Ψ : Qubits W) : projOutcomes P (pg.eval Ψ) = pg.eval (projOutcomes P Ψ) := by
      have hproj_ket (y : Fin W → Bool) : projOutcomes P (ket y) = if P y then ket y else 0 := by
        ext u; by_cases hy : P y <;>
          (simp [hy, projOutcomes_apply, ket_apply]; by_cases hu : u = y <;> simp [hu, hy])
      have hket (z : Fin W → Bool) :
          projOutcomes P (pg.eval (ket z)) = pg.eval (projOutcomes P (ket z)) := by
        obtain ⟨_ | _, t, cs⟩ := g
        · have ht : t < W := hg.2.2 t List.mem_cons_self
          rw [eval_toPlacedGate_ket hpg ht, hproj_ket, hproj_ket]
          have hiff : P (Function.update z ⟨t, ht⟩
              (z ⟨t, ht⟩ ^^ cs.all fun c ↦ (List.ofFn z).getD c false)) ↔ P z := hP_g z _ ht
          by_cases hz : P z
          · rw [ite_eq_left hz, ite_eq_left (hiff.mpr hz), eval_toPlacedGate_ket hpg ht]
          · rw [ite_eq_right hz, ite_eq_right (mt hiff.mp hz), map_zero]
        · have ht : t < W := hg.1; cases hg.2
          rw [eval_toPlacedGate_hadamard_ket hpg ht, map_sum, hproj_ket]
          by_cases hz : P z
          · simp only [hz, ↓reduceIte, eval_toPlacedGate_hadamard_ket hpg ht]
            refine sum_congr rfl fun b _ ↦ ?_
            have hPb : P (Function.update z ⟨t, ht⟩ b) := (hP_g z b ht).mpr hz
            rw [LinearMap.map_smul, hproj_ket, ite_eq_left hPb]
          · simp only [hz, ↓reduceIte, map_zero]
            refine sum_eq_zero fun b _ ↦ ?_
            have hPb : ¬ P (Function.update z ⟨t, ht⟩ b) := mt (hP_g z b ht).mp hz
            rw [LinearMap.map_smul, hproj_ket, ite_eq_right hPb, smul_zero]
      rw [← sum_smul_ket Ψ]; simp only [map_sum, map_smul, hket]
    rw [show Circuit.ofCodes W (g :: gs) = pg :: Circuit.ofCodes W gs by
        simp [Circuit.ofCodes, hpg],
      Circuit.eval_cons, Circuit.eval_cons,
      ih (fun g' h ↦ hgs g' (.tail _ h)) (fun g' h ↦ hP g' (.tail _ h)), hstep]

/-- Appending Hadamard gates on a nonzero wire `padW` preserves `acceptProb` identically. -/
theorem acceptProb_append_hadamard_nonzero {W padW m : ℕ}
    (hpad0 : 0 < padW) (hpadW : padW < W) {gs : List GateCode} (x : List Bool) :
    codeAcceptProb W (gs ++ List.replicate m (true, padW, [])) x =
      codeAcceptProb W gs x := by
  have hW0 : 0 < W := Nat.lt_trans hpad0 hpadW
  have hcomm := projOutcomes_eval_ofCodes_comm (gs := List.replicate m (true, padW, []))
    (fun g hg ↦ by rcases List.mem_replicate.mp hg with ⟨-, rfl⟩; exact ⟨hpadW, rfl⟩)
    (P := fun y : Fin W → Bool ↦ y ⟨0, hW0⟩ = true)
    (fun g hg y b ht ↦ by
      rcases List.mem_replicate.mp hg with ⟨-, rfl⟩
      have hne : (⟨0, hW0⟩ : Fin W) ≠ ⟨padW, ht⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Function.update_of_ne hne])
  change measureProb (Circuit.eval (Circuit.ofCodes W (gs ++ List.replicate m (true, padW, [])))
      (ket (inputState W x))) (accepting W) =
    measureProb (Circuit.eval (Circuit.ofCodes W gs) (ket (inputState W x))) (accepting W)
  rw [show accepting W = univ.filter (fun y : Fin W → Bool ↦ y ⟨0, hW0⟩ = true) by
      ext y; simp [mem_accepting hW0],
    ← norm_projOutcomes_sq, ← norm_projOutcomes_sq, Circuit.ofCodes_append,
    Circuit.eval_append, hcomm, LinearIsometry.norm_map]

/-- Orthogonal states supported on disjoint values of an external register add in squared norm. -/
theorem norm_sum_embedState_sq {Wsub Wtot : ℕ} {eSub : Fin Wsub ↪ Fin Wtot}
    {ι : Type*} [Fintype ι] (aux : ι → Fin Wtot → Bool)
    (hdisj : ∀ {i j : ι}, i ≠ j →
      ∃ q : Fin Wtot, (∀ s : Fin Wsub, eSub s ≠ q) ∧ aux i q ≠ aux j q)
    (v : ι → Qubits Wsub) :
    ‖∑ i : ι, embedState eSub (aux i) (v i)‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  have horth (i j : ι) (hij : i ≠ j) :
      @inner ℂ (Qubits Wtot) _ (embedState eSub (aux i) (v i)) (embedState eSub (aux j) (v j)) =
        0 := by
    obtain ⟨q, hq_off, hq_ne⟩ := hdisj hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine sum_eq_zero fun y _ ↦ ?_
    simp only [Pi.star_apply, embedState_apply]
    by_cases h1 : AgreeOff eSub y (aux j)
    · by_cases h2 : AgreeOff eSub y (aux i)
      · exact False.elim (hq_ne ((h2 q hq_off).symm.trans (h1 q hq_off)))
      · simp [h2]
    · simp [h1]
  rw [← Complex.ofReal_inj]
  have hnorm_sq (w : Qubits Wtot) : ((‖w‖ ^ 2 : ℝ) : ℂ) = @inner ℂ (Qubits Wtot) _ w w := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [hnorm_sq, sum_inner]; simp_rw [inner_sum]; push_cast
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i (fun j _ hji ↦ horth i j hji.symm) (by simp),
    ← hnorm_sq, LinearIsometry.norm_map, Complex.ofReal_pow]

/-! ### 2. Fixed-width bitstring circuit decoding -/

/-- Decode a bitstring `c` into up to `S` well-formed gates on `W` qubits by splitting `c` into
`S` blocks of `b` bits and mapping each block value `idx < (validGateTable W).length` to
`(validGateTable W)[idx]` (and `idx ≥ (validGateTable W).length` to no gate). -/
def decodeCircuit (W S b : ℕ) (c : List Bool) : List GateCode :=
  (List.range S).flatMap fun s ↦
    let idx := ofBits (listRow b s c)
    if idx < (validGateTable W).length then [(validGateTable W).getD idx (false, 0, [])] else []

theorem length_decodeCircuit_le (W S b : ℕ) (c : List Bool) :
    (decodeCircuit W S b c).length ≤ S := by
  unfold decodeCircuit
  have : ∀ m, ((List.range m).flatMap fun s ↦
      if ofBits (listRow b s c) < (validGateTable W).length then
        [(validGateTable W).getD (ofBits (listRow b s c)) (false, 0, [])] else []).length ≤ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
  exact this S

theorem wellFormed_decodeCircuit {W S b : ℕ} {c : List Bool} :
    ∀ g ∈ decodeCircuit W S b c, WellFormed W g := fun g hg ↦ by
  simp only [decodeCircuit, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨s, -, hg⟩ := hg; split_ifs at hg with hlt
  · rw [List.mem_singleton] at hg; subst hg
    exact wellFormed_mem_validGateTable.mp (by simp [List.getD_eq_getElem?_getD, hlt])
  · cases hg

theorem exists_code_decodeCircuit {W S : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (hlen : gs.length ≤ S) :
    let b := ((validGateTable W).length + 1).size
    ∃ c : Fin (S * b) → Bool, decodeCircuit W S b (List.ofFn c) = gs := by
  intro b
  have hG_lt : (validGateTable W).length < 2 ^ b :=
    Nat.lt_of_succ_le (Nat.lt_size_self ((validGateTable W).length + 1)).le
  have hex_idx (s : ℕ) :
      ∃ idx : ℕ, idx < 2 ^ b ∧ (if h : s < gs.length then
        idx < (validGateTable W).length ∧ (validGateTable W).getD idx (false, 0, []) = gs[s]
        else idx = (validGateTable W).length) := by
    by_cases hs : s < gs.length
    · obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem
        (wellFormed_mem_validGateTable.mpr (hgs _ (List.getElem_mem hs)))
      exact ⟨idx, hlt.trans hG_lt, by simp [hs, hlt, List.getD_eq_getElem?_getD, heq]⟩
    · exact ⟨(validGateTable W).length, hG_lt, by simp [hs]⟩
  choose idx hidx_lt hidx_spec using hex_idx
  let bitsList : List Bool := (List.range S).flatMap fun s ↦ lowBits b (idx s)
  have hlen_m (m : ℕ) : ((List.range m).flatMap fun s ↦ lowBits b (idx s)).length = m * b := by
    rw [length_flatMap_const (m := b) fun _ ↦ length_lowBits b _, List.length_range]
  have hbits_len : bitsList.length = S * b := hlen_m S
  let c : Fin (S * b) → Bool := fun i ↦ bitsList[i.val]'(by omega)
  have hc_ofFn : List.ofFn c = bitsList :=
    List.ext_getElem (by simp [hbits_len]) fun i _ _ ↦ by simp [c]
  have hrow (s : ℕ) (hs : s < S) : listRow b s bitsList = lowBits b (idx s) := by
    have hr : List.range S =
        List.range s ++ [s] ++ (List.range (S - (s + 1))).map (s + 1 + ·) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
      rw [List.getElem_range]
      by_cases h1 : i < s
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases h2 : i = s
        · subst h2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]; omega
    have hpref : bitsList = ((List.range s).flatMap fun j ↦ lowBits b (idx j)) ++
        lowBits b (idx s) ++ ((List.range (S - (s + 1))).map (s + 1 + ·)).flatMap
          (fun j ↦ lowBits b (idx j)) := by
      dsimp [bitsList]; rw [hr, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    rw [listRow, hpref, List.append_assoc, List.drop_left' (hlen_m s),
      List.take_left' (length_lowBits b (idx s))]
  refine ⟨c, ?_⟩
  rw [hc_ofFn, decodeCircuit]
  rw [List.flatMap_congr (g := fun s ↦ if h : s < gs.length then [gs[s]] else []) fun s hs ↦ by
    rw [hrow s (List.mem_range.mp hs), ofBits_lowBits (hidx_lt s)]
    have hsp := hidx_spec s
    by_cases h : s < gs.length
    · simp only [h, ↓reduceDIte] at hsp ⊢; simp only [hsp.1, ↓reduceIte, hsp.2]
    · simp only [h, ↓reduceDIte] at hsp ⊢; simp [hsp]]
  have htake : ∀ m, ((List.range m).flatMap fun s ↦ if h : s < gs.length then [gs[s]] else []) =
      gs.take m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases hm : m < gs.length
      · rw [dite_eq_left hm, List.take_succ_eq_append_getElem hm]
      · rw [dite_eq_right hm, List.append_nil, List.take_of_length_le (by omega),
          List.take_of_length_le (by omega)]
  rw [htake S, List.take_of_length_le hlen]

private def evenFrame (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false, false]
private def evenFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) : List Bool :=
  xs.flatMap fun x ↦ evenFrame (enc x)
private def efSepCnt (bs : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).flatMap fun t ↦ if bs.getD (2 * t) false then [] else [true]).length
private def efElem (bs : List Bool) (idx : ℕ) : List Bool :=
  (List.range (bs.length / 2)).flatMap fun k ↦
    if bs.getD (2 * k) false && decide (efSepCnt bs k = idx) then [bs.getD (2 * k + 1) false]
    else []
private lemma length_evenFrame (w : List Bool) : (evenFrame w).length = 2 * (w.length + 1) := by
  simp [evenFrame, length_flatMap_const (f := fun b ↦ [true, b]) (m := 2) fun _ ↦ rfl]; omega
private lemma even_length_evenFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    2 ∣ (evenFramed enc xs).length := by
  induction xs with
  | nil => simp [evenFramed]
  | cons x xs ih =>
    rw [evenFramed, List.flatMap_cons, List.length_append, length_evenFrame]
    exact dvd_add ⟨_, rfl⟩ ih
private lemma efSepCnt_evenFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    efSepCnt (evenFramed enc xs) ((evenFramed enc xs).length / 2) = xs.length ∧
    ∀ idx, efElem (evenFramed enc xs) idx =
      if h : idx < xs.length then enc (xs[idx]'h) else [] := by
  have h2 : ∀ b : Bool, ([true, b] : List Bool).length = 2 := fun _ ↦ rfl
  induction xs with
  | nil => simp [evenFramed, efSepCnt, efElem]
  | cons x xs ih =>
    set w := enc x
    set b := evenFrame w ++ evenFramed enc xs
    have hlen_ef : (evenFrame w).length = 2 * (w.length + 1) := length_evenFrame w
    rcases even_length_evenFramed enc xs with ⟨m, hm⟩
    have hblen : b.length / 2 = w.length + 1 + m := by
      simp only [b, List.length_append, hlen_ef, hm]; omega
    have hpre (t j : ℕ) (ht : t < w.length) (hj : j < 2) :
        b.getD (2 * t + j) false = ([true, w[t]'ht] : List Bool).getD j false := by
      have hlt : 2 * t + j < (w.flatMap fun b ↦ [true, b]).length := by
        rw [length_flatMap_const h2]; omega
      dsimp only [b, evenFrame]
      rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      simpa [Nat.mul_comm] using getD_flatMap_const h2 w false ht hj
    have hpre0 (t : ℕ) (ht : t < w.length) : b.getD (2 * t) false = true := by
      simpa using hpre t 0 ht (by omega)
    have hpre1 (t : ℕ) (ht : t < w.length) : b.getD (2 * t + 1) false = w[t]'ht := by
      simpa using hpre t 1 ht (by omega)
    have hsep : b.getD (2 * w.length) false = false := by
      have hlen1 : (w.flatMap fun b ↦ [true, b]).length = 2 * w.length := by
        rw [length_flatMap_const h2]; omega
      dsimp only [b, evenFrame]
      rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
    have hsuf (t : ℕ) :
        b.getD (2 * (w.length + 1) + t) false = (evenFramed enc xs).getD t false := by
      dsimp only [b]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_ef,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    have hfpre (k : ℕ) (hk : k ≤ w.length) : efSepCnt b k = 0 := by
      rw [efSepCnt, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
      intro t ht; rw [hpre0 t (lt_of_lt_of_le (List.mem_range.mp ht) hk)]; rfl
    have hfsuf (k : ℕ) : efSepCnt b (w.length + 1 + k) = 1 + efSepCnt (evenFramed enc xs) k := by
      simp only [efSepCnt]
      rw [List.range_add, List.flatMap_append, List.length_append,
        List.range_add, List.flatMap_append, List.length_append,
        show ((List.range w.length).flatMap fun t ↦
          if b.getD (2 * t) false then [] else [true]).length = 0 from hfpre w.length le_rfl]
      simp only [zero_add, List.range_one, List.map_cons, List.map_nil, add_zero,
        List.flatMap_cons, List.flatMap_nil, hsep, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.length_singleton, List.flatMap_map]
      congr 2; exact List.flatMap_congr fun t _ ↦ by
        rw [show 2 * (w.length + 1 + t) = 2 * (w.length + 1) + 2 * t by omega, hsuf]
    change efSepCnt b (b.length / 2) = (x :: xs).length ∧
      ∀ idx, efElem b idx = if h : idx < (x :: xs).length then enc (x :: xs)[idx] else []
    rw [hblen]
    refine ⟨by rw [hfsuf, show m = (evenFramed enc xs).length / 2 by omega, ih.1,
      List.length_cons]; omega, fun idx ↦ ?_⟩
    rw [efElem, hblen, List.range_add, List.flatMap_append, List.range_add, List.flatMap_append]
    have hp1 : ((List.range w.length).flatMap fun k ↦
        if b.getD (2 * k) false && decide (efSepCnt b k = idx) then [b.getD (2 * k + 1) false]
        else []) = if idx = 0 then w else [] := by
      by_cases h0 : idx = 0
      · subst h0
        rw [List.flatMap_congr (g := fun k ↦ [b.getD (2 * k + 1) false]) fun k hk ↦ by
          have hkw := List.mem_range.mp hk; rw [hpre0 k hkw, hfpre k hkw.le]; rfl, ite_eq_left rfl]
        refine List.ext_getElem (by
          rw [length_flatMap_const (m := 1) (fun _ ↦ rfl), List.length_range, mul_one])
          fun j hj₁ hj₂ ↦ ?_
        have h1 := getD_flatMap_const (f := fun k ↦ [b.getD (2 * k + 1) false]) (m := 1)
          (fun _ ↦ rfl) (List.range w.length) false (k := j) (j := 0) (by simp [hj₂]) (by omega)
        simp only [mul_one, add_zero, List.getElem_range, List.getD_cons_zero] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁, Option.getD_some] at h1
        rw [h1, hpre1 j hj₂]
      · rw [ite_eq_right h0, List.flatMap_eq_nil_iff]
        intro k hk; have hkw := List.mem_range.mp hk
        rw [hpre0 k hkw, hfpre k hkw.le]; simp [Ne.symm h0]
    have hp2 : (((List.range 1).map (w.length + ·)).flatMap fun k ↦
        if b.getD (2 * k) false && decide (efSepCnt b k = idx) then [b.getD (2 * k + 1) false]
        else []) = [] := by
      simp only [List.range_one, List.map_cons, List.map_nil, add_zero, List.flatMap_cons,
        List.flatMap_nil, hsep, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hp3 : (((List.range m).map (w.length + 1 + ·)).flatMap fun k ↦
        if b.getD (2 * k) false && decide (efSepCnt b k = idx) then [b.getD (2 * k + 1) false]
        else []) = if idx = 0 then [] else efElem (evenFramed enc xs) (idx - 1) := by
      rw [List.flatMap_map]
      cases idx with
      | zero =>
        rw [ite_eq_left rfl, List.flatMap_eq_nil_iff]
        intro k _; rw [hfsuf]; simp
      | succ idx' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, efElem,
          show (evenFramed enc xs).length / 2 = m by omega]
        refine List.flatMap_congr fun k _ ↦ ?_
        rw [hfsuf, show 2 * (w.length + 1 + k) = 2 * (w.length + 1) + 2 * k by omega,
          Nat.add_assoc (2 * (w.length + 1)) (2 * k) 1, hsuf, hsuf]
        simp only [Nat.add_comm 1 _, Nat.add_right_cancel_iff]
    rw [hp1, hp2, hp3]
    cases idx with
    | zero => simp [w]
    | succ idx' => simp [ih.2 idx']
private def clampedOfBits (cap : ℕ) (bs : List Bool) : ℕ :=
  bs.foldr (fun bit acc ↦ min cap (2 * acc + if bit then 1 else 0)) 0
private lemma clampedOfBits_eq_min (cap : ℕ) (bs : List Bool) :
    clampedOfBits cap bs = min cap (ofBits bs) := by
  induction bs with
  | nil => simp [clampedOfBits, ofBits]
  | cons b bs ih =>
    simp only [clampedOfBits, List.foldr_cons, ofBits] at ih ⊢
    rw [ih]; cases b <;> simp <;> omega
private theorem poly_evenFrame {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun a ↦ evenFrame (f a)) := poly_frameTail hf [false, false]
private theorem poly_evenFramed_validGateTable {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} (hW : ComputableInPolyTime enc unaryUnit W) :
    ComputableInPolyTime enc id (fun a ↦ evenFramed encGateCode (validGateTable (W a))) := by
  have h1 := hW.build_flatMap_bool (poly_evenFrame (poly_encGate0Raw (pconst true) psnd))
  have h2 := hW.build_flatMap_bool (poly_evenFrame (poly_encGate0Raw (pconst false) psnd))
  have h3 := hW.build_flatMap_bool ((pfst.comp hW).build_flatMap_bool
    (ComputableInPolyTime.ite (peq psnd (pfst.comp psnd)) (pconst [])
      (poly_evenFrame (poly_encGate1Raw (pconst false) (pfst.comp psnd) psnd))))
  have h4 := hW.build_flatMap_bool ((pfst.comp hW).build_flatMap_bool
    (((pfst.comp pfst).comp hW).build_flatMap_bool
      (ComputableInPolyTime.ite
        (((peq (pfst.comp psnd) psnd).or (peq (pfst.comp psnd) ((pfst.comp pfst).comp psnd))).or
          (peq psnd ((pfst.comp pfst).comp psnd)))
        (pconst [])
        (poly_evenFrame (poly_encGate2Raw (pconst false)
          ((pfst.comp pfst).comp psnd) (pfst.comp psnd) psnd)))))
  exact (papp (papp (papp h1 h2) h3) h4).of_eq fun a ↦ by
    simp only [evenFramed, validGateTable, List.flatMap_append, List.flatMap_map,
      List.flatMap_assoc, Bool.or_eq_true, decide_eq_true_eq]
    congr 1
    · congr 1; refine List.flatMap_congr fun t _ ↦ List.flatMap_congr fun c _ ↦ ?_
      by_cases h : c = t <;> simp [h]
    · refine List.flatMap_congr fun t _ ↦ List.flatMap_congr fun c₁ _ ↦
        List.flatMap_congr fun c₂ _ ↦ ?_
      by_cases h1 : c₁ = c₂ <;> by_cases h2 : c₁ = t <;> by_cases h3 : c₂ = t <;> simp [h1, h2, h3]

theorem computableInPolyTime_decodeCircuit {γ : Type} {enc : γ ↪ List Bool}
    {W S b : γ → ℕ} {c : γ → List Bool}
    (hW : MultiTapePolyTime W enc encUnary)
    (hS : MultiTapePolyTime S enc encUnary)
    (hb : MultiTapePolyTime b enc encUnary)
    (hc : MultiTapePolyTime c enc encBits) :
    MultiTapePolyTime (fun a ↦ decodeCircuit (W a) (S a) (b a) (c a))
      enc (encList encGateCode) := by
  have hWu := hW.comp instHasCslibEncodingUnary.of_cslib
  have hSu := hS.comp instHasCslibEncodingUnary.of_cslib
  have hbu := hb.comp instHasCslibEncodingUnary.of_cslib
  have hcr : ComputableInPolyTime enc id c := hc.comp (computableInPolyTime_id _)
  have hef := poly_evenFramed_validGateTable hWu
  have hSepCnt : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      unaryUnit (fun q : List Bool × ℕ ↦ efSepCnt q.1 q.2) :=
    plen (psnd.build_flatMap_bool
      (ComputableInPolyTime.ite (pget_d (pfst.comp pfst) (pmul (pconst 2) psnd))
        (pconst []) (pconst [true])))
  have hCap : ComputableInPolyTime enc unaryUnit (fun a ↦ (validGateTable (W a)).length) :=
    ((hef.prodMk (pdiv (plen hef) (pconst 2))).comp hSepCnt).of_eq fun a ↦
      (efSepCnt_evenFramed encGateCode (validGateTable (W a))).1
  have hEfElem : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun q : List Bool × ℕ ↦ efElem q.1 q.2) :=
    (pdiv (plen pfst) (pconst 2)).build_flatMap_bool
      (ComputableInPolyTime.ite
        ((pget_d (pfst.comp pfst) (pmul (pconst 2) psnd)).and
          (peq (((pfst.comp pfst).prodMk psnd).comp hSepCnt) (pfst.comp psnd)))
        (polyTime_list_cons (pget_d (pfst.comp pfst) (padd (pmul (pconst 2) psnd) (pconst 1)))
          (pconst []))
        (pconst []))
  let e1 := encodeProdList enc unaryUnit
  have hrow : ComputableInPolyTime e1 id (fun p : γ × ℕ ↦ listRow (b p.1) p.2 (c p.1)) := by
    have hdrop := polyTime_list_drop (pfst.comp hcr) (pmul psnd (pfst.comp hbu))
    have hmin := (ComputableInPolyTime.ite (ple (pfst.comp hbu) (plen hdrop))
      (pfst.comp hbu) (plen hdrop)).of_eq
      (g := fun p ↦ min (b p.1) ((c p.1).drop (p.2 * b p.1)).length) fun p ↦ by
        simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
        split_ifs with h
        · exact (min_eq_left h).symm
        · exact (min_eq_right (Nat.le_of_not_le h)).symm
    exact (hmin.build_flatMap_bool
      (polyTime_list_cons (pget_d (pfst.comp hdrop) psnd) (pconst []))).of_eq fun p ↦ by
        dsimp only [listRow, Function.comp_apply, id_eq]
        refine List.ext_getElem (by
          rw [length_flatMap_const (m := 1) (fun _ ↦ rfl), List.length_range, mul_one,
            List.length_take]) fun j hj₁ hj₂ ↦ ?_
        have hjlt : j < min (b p.1) ((c p.1).drop (p.2 * b p.1)).length := by
          rwa [List.length_take] at hj₂
        have h1 := getD_flatMap_const (f := fun k ↦ [((c p.1).drop (p.2 * b p.1)).getD k false])
          (m := 1) (fun _ ↦ rfl) (List.range (min (b p.1) ((c p.1).drop (p.2 * b p.1)).length))
          false (k := j) (j := 0) (by simpa using hjlt) (by omega)
        simp only [mul_one, add_zero, List.getElem_range, List.getD_cons_zero] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁, Option.getD_some] at h1
        rw [h1, List.getElem_take, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (lt_of_lt_of_le hjlt (Nat.min_le_right _ _)), Option.getD_some]
  have hclamp : ComputableInPolyTime e1 unaryUnit (fun p : γ × ℕ ↦
      min (validGateTable (W p.1)).length (ofBits (listRow (b p.1) p.2 (c p.1)))) := by
    let eS := encodeProdList (encodeProdList e1 unaryUnit) (id : List Bool → List Bool)
    have hCapS : ComputableInPolyTime eS unaryUnit (fun r ↦ (validGateTable (W r.1.1.1)).length) :=
      ((pfst.comp pfst).comp pfst).comp hCap
    have hRowS : ComputableInPolyTime eS id (fun r ↦ listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)) :=
      (pfst.comp pfst).comp hrow
    have hbit := pget_d hRowS (psub (psub (plen hRowS) (pconst 1)) (pfst.comp psnd))
    have hv := padd (pmul (pconst 2) (plen psnd))
      (ComputableInPolyTime.ite hbit (pconst 1) (pconst 0))
    have hnextVal : ComputableInPolyTime eS unaryUnit (fun r ↦
        min (validGateTable (W r.1.1.1)).length
          (2 * r.2.length + if (listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)).getD
            ((listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)).length - 1 - r.1.2) false
            then 1 else 0)) :=
      (ComputableInPolyTime.ite (ple hCapS hv) hCapS hv).of_eq fun r ↦ by
        simp only [Function.comp_apply, decide_eq_true_eq]
        by_cases hle : (validGateTable (W r.1.1.1)).length ≤
            2 * r.2.length + if (listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)).getD
              ((listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)).length - 1 - r.1.2) false then 1 else 0
        · rw [ite_eq_left hle, min_eq_left hle]
        · rw [ite_eq_right hle, min_eq_right (Nat.le_of_not_le hle)]
    let stepFn := fun r : ((γ × ℕ) × ℕ) × List Bool ↦
      encUnary (min (validGateTable (W r.1.1.1)).length
        (2 * r.2.length + if (listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)).getD
          ((listRow (b r.1.1.1) r.1.1.2 (c r.1.1.1)).length - 1 - r.1.2) false then 1 else 0))
    have hinv : ∀ (p : γ × ℕ) (k : ℕ), k ≤ (listRow (b p.1) p.2 (c p.1)).length →
        (iterUnary stepFn (fun _ ↦ []) p k).length =
          clampedOfBits (validGateTable (W p.1)).length
            ((listRow (b p.1) p.2 (c p.1)).drop ((listRow (b p.1) p.2 (c p.1)).length - k)) := by
      intro p k hk; set row := listRow (b p.1) p.2 (c p.1)
      induction k with
      | zero => simp [iterUnary_zero, clampedOfBits]
      | succ k ih =>
        rw [iterUnary_succ]
        have hlen_step : (stepFn ((p, k), iterUnary stepFn (fun _ ↦ []) p k)).length =
            min (validGateTable (W p.1)).length
              (2 * (iterUnary stepFn (fun _ ↦ []) p k).length +
                if row.getD (row.length - 1 - k) false then 1 else 0) := by
          simp [stepFn, row, encUnary_apply]
        rw [hlen_step, ih (by omega)]
        have hidx : row.length - (k + 1) < row.length := by omega
        have hdrop_eq : row.drop (row.length - (k + 1)) =
            row[row.length - (k + 1)]'hidx :: row.drop (row.length - k) := by
          rw [List.drop_eq_getElem_cons hidx,
            show row.length - (k + 1) + 1 = row.length - k by omega]
        have hget : row.getD (row.length - 1 - k) false = row[row.length - (k + 1)]'hidx := by
          rw [show row.length - 1 - k = row.length - (k + 1) by omega,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        rw [hdrop_eq, hget]; simp only [clampedOfBits, List.foldr_cons]
    have hCap1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ (validGateTable (W p.1)).length) :=
      pfst.comp hCap
    obtain ⟨P, hP⟩ := hCap1.exists_output_length_poly
    have hiter := (plen hrow).iterate_unary (pconst [])
      (poly_encUnaryBits hnextVal : ComputableInPolyTime eS id stepFn) P fun p j _ ↦ by
      cases j with
      | zero => simp [iterUnary_zero]
      | succ j =>
        rw [iterUnary_succ]
        have hle : (stepFn ((p, j), iterUnary stepFn (fun _ ↦ []) p j)).length ≤
            (validGateTable (W p.1)).length := by simp [stepFn, encUnary_apply]
        have hPp := hP p; rw [unaryUnit_def, List.length_replicate] at hPp
        exact hle.trans hPp
    exact (plen hiter).of_eq fun p ↦ by
      rw [hinv p _ le_rfl, Nat.sub_self, List.drop_zero, clampedOfBits_eq_min]
  have hstep := ComputableInPolyTime.ite (plt hclamp (pfst.comp hCap))
    (poly_frameBits (((pfst.comp hef).prodMk hclamp).comp hEfElem)) (pconst [])
  exact computableInPolyTime_of_encode_eq (hSu.build_flatMap_bool hstep) fun a ↦ by
    rw [decodeCircuit, encList_eq_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun s _ ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    by_cases h : ofBits (listRow (b a) s (c a)) < (validGateTable (W a)).length
    · have hm : min (validGateTable (W a)).length (ofBits (listRow (b a) s (c a))) =
          ofBits (listRow (b a) s (c a)) := min_eq_right h.le
      simp only [h, ↓reduceIte, List.flatMap_singleton, hm, decide_true]
      rw [(efSepCnt_evenFramed encGateCode (validGateTable (W a))).2, dite_eq_left h,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    · have hm : ¬ min (validGateTable (W a)).length (ofBits (listRow (b a) s (c a))) <
          (validGateTable (W a)).length := by omega
      simp [h, hm]

/-! ### 3. Input-XOR and prefix-match classical layers -/

/-- Classical NOT-gate layer XORing bitstring `x` onto wires `0 .. x.length - 1`. -/
def xorInputCodes (x : List Bool) : List GateCode :=
  (List.range x.length).flatMap fun i ↦ if x.getD i false then [(false, i, [])] else []
theorem isClassical_xorInputCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W) :
    IsClassical W (xorInputCodes x) := IsClassical.flatMap fun i hi ↦ by
  have := List.mem_range.mp hi; split_ifs
  · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
    exact ⟨by simp, by simp, by simp; omega⟩
  · intro _ h; cases h
@[simp] theorem hadamardCount_xorInputCodes (x : List Bool) :
    hadamardCount (xorInputCodes x) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]; intro g hg
  simp only [xorInputCodes, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨i, -, hg⟩ := hg; split_ifs at hg
  · rw [List.mem_singleton] at hg; subst hg; simp
  · cases hg
theorem computableInPolyTime_xorInputCodes {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → List Bool} (hx : MultiTapePolyTime x enc encBits) :
    MultiTapePolyTime (fun a ↦ xorInputCodes (x a)) enc (encList encGateCode) := by
  have hxr : ComputableInPolyTime enc id x := hx.comp (computableInPolyTime_id _)
  have hbuild := (plen hxr).build_flatMap_bool
    (ComputableInPolyTime.ite (pget_d (pfst.comp hxr) psnd)
      (poly_encGate0 (pconst false) psnd) (pconst []))
  exact computableInPolyTime_of_encode_eq hbuild fun a ↦ by
    rw [xorInputCodes, encList_eq_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun i _ ↦ ?_
    dsimp only [Function.comp_apply]; split_ifs <;> simp

/-- Bitwise semantics of `xorInputCodes x` on an arbitrary basis string `z : Fin W → Bool`. -/
theorem readBit_classicalRun_xorInputCodes {W : ℕ} {x : List Bool} (hx : x.length ≤ W)
    (z : Fin W → Bool) (c : ℕ) :
    readBit (classicalRun (xorInputCodes x) z) c =
      (readBit z c ^^ (if c < x.length then x.getD c false else false)) := by
  have hread : ∀ g ∈ xorInputCodes x, ∀ g' ∈ xorInputCodes x, target g ∉ controls g' := by
    intro _ _ g' hg'
    simp only [xorInputCodes, List.mem_flatMap, List.mem_range] at hg'
    obtain ⟨j, -, hg'⟩ := hg'; split_ifs at hg'
    · rw [List.mem_singleton] at hg'; subst hg'; simp
    · cases hg'
  rw [readBit_classicalRun_of_forall_notMem (isClassical_xorInputCodes hx) hread,
    xorInputCodes, List.foldl_flatMap]
  have hfold : ∀ m ≤ x.length, (List.range m).foldl
      (fun acc i ↦ (if x.getD i false then [((false, i, []) : GateCode)] else []).foldl
        (fun b g ↦ b ^^ (decide (c = g.2.1) && g.2.2.all (readBit z))) acc) (readBit z c) =
      (readBit z c ^^ (if c < m then x.getD c false else false)) := fun m _ ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hcm : c = m
      · subst hcm; cases hxm : x.getD c false <;> simp
      · have hiff : c < m + 1 ↔ c < m := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        cases hxm : x.getD m false <;> simp [hcm, hiff]
  exact hfold x.length le_rfl

theorem classicalRun_xorInputCodes_embedState {W n p : ℕ}
    (hnp : n + p ≤ W) {x : List Bool} (hx : x.length = n) (z : Fin p → Bool) :
    classicalRun (xorInputCodes x) (glue (blockEmb n hnp) z (inputState W [])) =
      glue (blockEmb n hnp) z (inputState W x) := by
  refine funext_readBit fun c ↦ ?_
  rw [readBit_classicalRun_xorInputCodes (by omega)]
  by_cases hcn : c < n
  · have hnot : ∀ i : Fin p, blockEmb n hnp i ≠ ⟨c, by omega⟩ := fun i hi ↦ by
      have := congrArg Fin.val hi; simp at this; omega
    rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
      glue_of_not _ _ _ hnot, glue_of_not _ _ _ hnot]
    simp [inputState, hx, hcn]
  · simp only [show ¬ c < x.length by omega, ↓reduceIte, Bool.xor_false]
    by_cases hcW : c < W
    · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
      by_cases hcp : n ≤ c ∧ c < n + p
      · have he : (⟨c, hcW⟩ : Fin W) = blockEmb n hnp ⟨c - n, by omega⟩ := Fin.ext (by simp; omega)
        rw [he, glue_apply_emb, glue_apply_emb]
      · have hnot : ∀ i : Fin p, blockEmb n hnp i ≠ ⟨c, hcW⟩ := fun i hi ↦ by
          have := i.isLt; have := congrArg Fin.val hi; simp at this; omega
        rw [glue_of_not _ _ _ hnot, glue_of_not _ _ _ hnot]
        simp [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show x.length ≤ c by omega)]
    · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]

/-- Classical circuit checking whether wires `recBase .. recBase + prefs.length - 1` match `prefs`,
writing the conjunction into `accW` (using clean scratch `andBase .. andBase + prefs.length - 1`)
and swapping `0` with `accW`. -/
def matchPrefsCodes (recBase andBase accW : ℕ) (prefs : List Bool) : List GateCode :=
  (match prefs.length with
  | 0 => [(false, accW, [])]
  | k + 1 =>
    ((List.range (k + 1)).flatMap fun t ↦
      if prefs.getD t false then [] else [(false, recBase + t, [])]) ++
    [(false, andBase, [recBase])] ++
    ((List.range k).map fun t ↦ (false, andBase + t + 1, [andBase + t, recBase + t + 1])) ++
    [(false, accW, [andBase + k])]) ++
  [(false, 0, [accW]), (false, accW, [0]), (false, 0, [accW])]
@[simp] theorem hadamardCount_matchPrefsCodes (recBase andBase accW : ℕ) (prefs : List Bool) :
    hadamardCount (matchPrefsCodes recBase andBase accW prefs) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]
  intro g hg; unfold matchPrefsCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · cases hlen : prefs.length with
    | zero => simp only [hlen, List.mem_singleton] at hg; subst hg; simp
    | succ k =>
      simp only [hlen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton,
        List.mem_map] at hg
      rcases hg with (((⟨t, -, hg⟩ | rfl) | ⟨t, -, rfl⟩) | rfl)
      · split_ifs at hg
        · cases hg
        · rw [List.mem_singleton] at hg; subst hg; simp
      · simp
      · simp
      · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
theorem isClassical_matchPrefsCodes {W recBase andBase accW : ℕ} {prefs : List Bool}
    (hrec0 : 0 < recBase) (hrec_and : recBase + prefs.length ≤ andBase)
    (hand_acc : andBase + prefs.length ≤ accW) (haccW : accW < W) :
    IsClassical W (matchPrefsCodes recBase andBase accW prefs) := by
  unfold matchPrefsCodes; rw [IsClassical.append]; refine ⟨?_, ?_⟩
  · cases hlen : prefs.length with
    | zero =>
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp, by simp; omega⟩
    | succ k =>
      rw [IsClassical.append, IsClassical.append, IsClassical.append]
      refine ⟨⟨⟨IsClassical.flatMap fun t ht ↦ ?_, ?_⟩, ?_⟩, ?_⟩
      · have := List.mem_range.mp ht; split_ifs
        · intro _ h; cases h
        · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
          exact ⟨by simp, by simp, by simp; omega⟩
      · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp; omega, by simp; omega⟩
      · intro g hg; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp ht; exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
      · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp; omega, by simp; omega⟩
  · simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, true_and]
    exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
      ⟨by simp, by simp; omega, by simp; omega⟩, ⟨by simp, by simp; omega, by simp; omega⟩⟩

theorem computableInPolyTime_matchPrefsCodes {γ : Type} {enc : γ ↪ List Bool}
    {recBase andBase accW : γ → ℕ} {prefs : γ → List Bool}
    (hrec : MultiTapePolyTime recBase enc encUnary)
    (hand : MultiTapePolyTime andBase enc encUnary)
    (hacc : MultiTapePolyTime accW enc encUnary)
    (hprefs : MultiTapePolyTime prefs enc encBits) :
    MultiTapePolyTime (fun a ↦ matchPrefsCodes (recBase a) (andBase a) (accW a) (prefs a))
      enc (encList encGateCode) := by
  have hrecu := hrec.comp instHasCslibEncodingUnary.of_cslib
  have handu := hand.comp instHasCslibEncodingUnary.of_cslib
  have haccu := hacc.comp instHasCslibEncodingUnary.of_cslib
  have hpr : ComputableInPolyTime enc id prefs := hprefs.comp (computableInPolyTime_id _)
  have hzero := poly_encGate0 (pconst false) haccu
  have hneg := (plen hpr).build_flatMap_bool
    (ComputableInPolyTime.ite (pget_d (pfst.comp hpr) psnd) (pconst [])
      (poly_encGate0 (pconst false) (padd (pfst.comp hrecu) psnd)))
  have hfirst := poly_encGate1 (pconst false) handu hrecu
  have hchain := (psub (plen hpr) (pconst 1)).build_flatMap_bool
    (poly_encGate2 (pconst false) (padd (padd (pfst.comp handu) psnd) (pconst 1))
      (padd (pfst.comp handu) psnd) (padd (padd (pfst.comp hrecu) psnd) (pconst 1)))
  have hlast := poly_encGate1 (pconst false) haccu (padd handu (psub (plen hpr) (pconst 1)))
  have hswap := papp (papp (poly_encGate1 (pconst false) (pconst 0) haccu)
    (poly_encGate1 (pconst false) haccu (pconst 0)))
    (poly_encGate1 (pconst false) (pconst 0) haccu)
  have hbody := ComputableInPolyTime.ite (peq (plen hpr) (pconst 0)) hzero
    (papp (papp (papp hneg hfirst) hchain) hlast)
  exact computableInPolyTime_of_encode_eq (papp hbody hswap) fun a ↦ by
    unfold matchPrefsCodes
    rw [encList_eq_flatMap, List.flatMap_append]
    dsimp only [Function.comp_apply, id_eq]
    congr 1
    · cases hlen : (prefs a).length with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel, List.flatMap_append, List.flatMap_assoc, List.flatMap_map,
          List.flatMap_singleton]
        congr 1; congr 1; congr 1
        refine List.flatMap_congr fun t _ ↦ ?_
        split_ifs <;> simp
    · simp [List.flatMap_cons, List.append_assoc]

/-- Exact acceptance condition of `matchPrefsCodes`: on any basis string `Y` with zero scratch
wires `andBase .. accW`, `classicalRun (matchPrefsCodes ...) Y ∈ accepting W` iff
`∀ t < prefs.length, readBit Y (recBase + t) = prefs.getD t false`. -/
theorem classicalRun_matchPrefsCodes_mem_accepting {W recBase andBase accW : ℕ}
    {prefs : List Bool} (hrec0 : 0 < recBase) (hrec_and : recBase + prefs.length ≤ andBase)
    (hand_acc : andBase + prefs.length ≤ accW) (haccW : accW < W)
    {Y : Fin W → Bool} (hscr : ∀ w, andBase ≤ w → w ≤ accW → readBit Y w = false) :
    classicalRun (matchPrefsCodes recBase andBase accW prefs) Y ∈ accepting W ↔
      ∀ t < prefs.length, readBit Y (recBase + t) = prefs.getD t false := by
  have hW0 : 0 < W := by omega
  rw [mem_accepting hW0,
    ← readBit_fin (classicalRun (matchPrefsCodes recBase andBase accW prefs) Y) ⟨0, hW0⟩]
  change readBit (classicalRun (matchPrefsCodes recBase andBase accW prefs) Y) 0 = true ↔ _
  unfold matchPrefsCodes; rw [classicalRun_append]
  have hswap (Z : Fin W → Bool) :
      readBit (classicalRun [(false, 0, [accW]), (false, accW, [0]), (false, 0, [accW])] Z) 0 =
        readBit Z accW := by
    rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
    simp only [readBit_classicalStep, target_mk, controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, hW0, haccW, and_self, decide_true, Bool.true_and,
      show 0 ≠ accW by omega, show accW ≠ 0 by omega]
    cases readBit Z 0 <;> cases readBit Z accW <;> rfl
  rw [hswap]
  cases hlen : prefs.length with
  | zero =>
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp [haccW, hscr accW (by omega) le_rfl]
  | succ k =>
    let negGs := (List.range (k + 1)).flatMap fun t ↦
      if prefs.getD t false then ([] : List GateCode) else [(false, recBase + t, [])]
    let Y₀ := classicalRun negGs Y
    have hcl_neg : IsClassical W negGs := IsClassical.flatMap fun t ht ↦ by
      have := List.mem_range.mp ht; split_ifs
      · intro _ h; cases h
      · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
        exact ⟨by simp, by simp, by simp; omega⟩
    have hread_neg : ∀ g ∈ negGs, ∀ g' ∈ negGs, target g ∉ controls g' := fun _ _ g' hg' ↦ by
      simp only [negGs, List.mem_flatMap, List.mem_range] at hg'
      obtain ⟨j, -, hg'⟩ := hg'; split_ifs at hg'
      · cases hg'
      · rw [List.mem_singleton] at hg'; subst hg'; simp
    have hY₀_rec (t : ℕ) (ht : t < k + 1) :
        readBit Y₀ (recBase + t) = (readBit Y (recBase + t) == prefs.getD t false) := by
      dsimp only [Y₀, negGs]
      rw [readBit_classicalRun_of_forall_notMem hcl_neg hread_neg, List.foldl_flatMap]
      have hfold : ∀ m ≤ k + 1, (List.range m).foldl
          (fun acc j ↦ (if prefs.getD j false then ([] : List GateCode)
            else [(false, recBase + j, [])]).foldl
            (fun b g ↦ b ^^ (decide (recBase + t = g.2.1) && g.2.2.all (readBit Y))) acc)
          (readBit Y (recBase + t)) =
          if t < m then (readBit Y (recBase + t) == prefs.getD t false)
          else readBit Y (recBase + t) := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          by_cases htm : t = m
          · subst htm; cases prefs.getD t false <;> cases readBit Y (recBase + t) <;> simp
          · rw [if_congr (show t < m + 1 ↔ t < m by omega) rfl rfl]
            cases prefs.getD m false <;> simp [htm]
      simpa [ht] using hfold (k + 1) le_rfl
    have hY₀_scr (w : ℕ) (hw1 : andBase ≤ w) (hw2 : w ≤ accW) : readBit Y₀ w = false := by
      dsimp only [Y₀]; rw [readBit_classicalRun_of_forall_ne (fun g hg ↦ by
        simp only [negGs, List.mem_flatMap, List.mem_range] at hg
        obtain ⟨j, hj, hg⟩ := hg; split_ifs at hg
        · cases hg
        · rw [List.mem_singleton] at hg; subst hg; dsimp; omega), hscr w hw1 hw2]
    let Y₁ := classicalStep (false, andBase, [recBase]) Y₀
    have hchain : ∀ s ≤ k,
        let Z := classicalRun ((List.range s).map fun t ↦
          ((false, andBase + t + 1, [andBase + t, recBase + t + 1]) : GateCode)) Y₁
        readBit Z (andBase + s) =
          decide (∀ t < s + 1, readBit Y (recBase + t) = prefs.getD t false) ∧
        (∀ t < k + 1, readBit Z (recBase + t) = (readBit Y (recBase + t) == prefs.getD t false)) ∧
        (∀ w, andBase + s < w → w ≤ accW → readBit Z w = false) := fun s hs ↦ by
      induction s with
      | zero =>
        refine ⟨?_, fun t ht ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero, readBit_classicalStep]
          simp only [target_mk, show andBase < W by omega, and_self, decide_true, Bool.true_and,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            hY₀_scr andBase le_rfl (by omega), Bool.false_xor]
          have h0 := hY₀_rec 0 (by omega); rw [Nat.add_zero] at h0
          rw [h0, Bool.beq_eq_decide_eq]
          exact decide_eq_decide.mpr
            ⟨fun h t ht ↦ (by obtain rfl : t = 0 := (by omega); simpa using h),
             fun h ↦ by simpa using h 0 (by omega)⟩
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
          simp [show recBase + t ≠ andBase by omega, hY₀_rec t ht]
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
          simp [show w ≠ andBase by omega, hY₀_scr w (by omega) hw2]
      | succ s ih =>
        obtain ⟨ih_and, ih_rec, ih_scr⟩ := ih (by omega); dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton, classicalRun_append,
          classicalRun_cons, classicalRun_nil]
        set Z := classicalRun ((List.range s).map fun t ↦
          ((false, andBase + t + 1, [andBase + t, recBase + t + 1]) : GateCode)) Y₁
        refine ⟨?_, fun t ht ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
        · rw [readBit_classicalStep]
          simp only [target_mk, show andBase + s + 1 = andBase + (s + 1) by omega,
            show recBase + s + 1 = recBase + (s + 1) by omega,
            show andBase + (s + 1) < W by omega, and_self, decide_true, Bool.true_and,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            ih_scr (andBase + (s + 1)) (by omega) (by omega), Bool.false_xor, ih_and,
            ih_rec (s + 1) (by omega), Bool.beq_eq_decide_eq]
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ t ht ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht)).elim (h1 t)
              fun e ↦ e ▸ h2,
            fun h ↦ ⟨fun t ht ↦ h t (by omega), h (s + 1) (by omega)⟩⟩
        · rw [readBit_classicalStep]
          simp [show recBase + t ≠ andBase + s + 1 by omega, ih_rec t ht]
        · rw [readBit_classicalStep]
          simp [show w ≠ andBase + s + 1 by omega, ih_scr w (by omega) hw2]
    obtain ⟨hfinal_and, -, hfinal_scr⟩ := hchain k le_rfl
    rw [classicalRun_append, classicalRun_append, classicalRun_append, classicalRun_cons,
      classicalRun_nil]
    have hY₁_eq : classicalRun [(false, andBase, [recBase])] Y₀ = Y₁ := by
      rw [classicalRun_cons, classicalRun_nil]
    change readBit (classicalStep (false, accW, [andBase + k])
      (classicalRun ((List.range k).map fun t ↦
        ((false, andBase + t + 1, [andBase + t, recBase + t + 1]) : GateCode))
        (classicalRun [(false, andBase, [recBase])] Y₀))) accW = true ↔ _
    rw [hY₁_eq, readBit_classicalStep]
    simp only [target_mk, haccW, and_self, decide_true, Bool.true_and, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true]
    rw [hfinal_scr accW (by omega) le_rfl, Bool.false_xor, hfinal_and, decide_eq_true_iff]

-- Non-vacuity check: `eprPairCodes` has `len` Hadamards and `xorInputCodes` is classical.
example :
    hadamardCount (eprPairCodes 0 2 2) = 2 ∧
    IsClassical 3 (xorInputCodes [true, false, true]) :=
  ⟨hadamardCount_eprPairCodes 0 2 2, isClassical_xorInputCodes le_rfl⟩

end PaperLib.Computability.Quantum
