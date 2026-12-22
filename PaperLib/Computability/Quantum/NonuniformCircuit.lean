/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Quantum.DensityQuadForm
public import PaperLib.Computability.Quantum.WireCompression

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import PaperLib.Computability.Quantum.CatalystGate
import PaperLib.Computability.Quantum.CircuitEncoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Simulation of Polynomial-Size Quantum Advice Circuits in `BQP/qpoly`

This module combines active-wire and Schmidt purification compression (`WireCompression`) with
single-qubit Hadamard-catalyst controlled gate simulation (`CatalystGate`) to prove that every
language decided by fixed-degree polynomial-size nonuniform Hadamard–Toffoli circuits with
length-dependent quantum advice belongs to uniform `BQPQPoly`
(`QuantumAdviceSIZEEventually_pow_subset_BQPQPoly`). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Computability.Quantum.QuantumAdviceSIZEEventually_pow_subset_BQPQPoly`: for every fixed
  `k : ℕ`, `QuantumAdviceSIZEEventually (fun n ↦ n ^ k) ⊆ BQPQPoly`.
* `PaperLib.Computability.Quantum.QuantumAdviceSIZE_pow_subset_BQPQPoly`: for every fixed `k : ℕ`,
  `QuantumAdviceSIZE (fun n ↦ n ^ k) ⊆ BQPQPoly`.

## References

* S. Aaronson, *QMA/qpoly ⊆ PSPACE/poly: De-Merlinizing Quantum Protocols* (2006), Proceedings of
  the 21st Annual IEEE Conference on Computational Complexity (CCC 2006), 340–354,
  doi:10.1109/CCC.2006.32.
* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation* (2002), Graduate
  Studies in Mathematics 47, American Mathematical Society, Section 8.3, ISBN 978-0-8218-3229-5.

## Tags

quantum advice, BQP/qpoly, nonuniform quantum circuits, universal simulation
-/

public section

namespace PaperLib.Computability.Quantum

open WireCompressionModel CircuitEncodingModel PaperLib.Computability Finset
open _root_.Computability PaperLib.Computability.PolyCombinators
open scoped InnerProductSpace

/-! ### 0. Model bridges, classical-run helpers, and `encGateList` grid compilation -/

private lemma glue_D_eq_W {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : DensityQuadForm.glue emb x bg = glue emb x bg := by
  funext j; by_cases h : ∃ i, emb i = j
  · rcases h with ⟨i, rfl⟩; rw [DensityQuadForm.glue_apply_emb, glue_apply_emb]
  · push Not at h; rw [DensityQuadForm.glue_of_not _ _ _ h, glue_of_not _ _ _ h]
private lemma glue_C_eq_W {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : CatalystGateModel.glue emb x bg = glue emb x bg := by
  funext j; by_cases h : ∃ i, emb i = j
  · rcases h with ⟨i, rfl⟩; rw [CatalystGateModel.glue_apply_emb, glue_apply_emb]
  · push Not at h; rw [CatalystGateModel.glue_of_not _ _ _ h, glue_of_not _ _ _ h]
private lemma embedState_D_eq_W {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) : DensityQuadForm.embedState emb bg ψ = embedState emb bg ψ := by
  classical ext y; rw [DensityQuadForm.embedState_apply, embedState_apply]
  by_cases h : AgreeOff emb y bg
  · rw [ite_eq_left (show DensityQuadForm.AgreeOff emb y bg from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ DensityQuadForm.AgreeOff emb y bg from h), ite_eq_right h]
private lemma embedState_C_eq_W {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) : CatalystGateModel.embedState emb bg ψ = embedState emb bg ψ := by
  classical ext y; rw [CatalystGateModel.embedState_apply, embedState_apply]
  by_cases h : AgreeOff emb y bg
  · rw [ite_eq_left (show CatalystGateModel.AgreeOff emb y bg from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ CatalystGateModel.AgreeOff emb y bg from h), ite_eq_right h]
private lemma wellFormed_D_iff_W {m : ℕ} {g : GateCode} :
    DensityQuadForm.WellFormed m g ↔ WellFormed m g := by rcases g with ⟨_ | _, t, cs⟩ <;> rfl
private lemma wellFormed_C_iff_W {m : ℕ} {g : GateCode} :
    CatalystGateModel.WellFormed m g ↔ WellFormed m g := by rcases g with ⟨_ | _, t, cs⟩ <;> rfl
private lemma placedGate_eval_D_eq_W {m ar : ℕ} (gD : DensityQuadForm.Gate ar) (gW : Gate ar)
    (hg : gD = gW) (e : Fin ar ↪ Fin m) (ψ : Qubits m) :
    DensityQuadForm.PlacedGate.eval ⟨ar, gD, e⟩ ψ = PlacedGate.eval ⟨ar, gW, e⟩ ψ := by
  subst hg; ext y
  change (gD (WithLp.toLp 2 fun z ↦ ψ.ofLp (DensityQuadForm.glue e z y))).ofLp (y ∘ e) =
    (gD (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue e z y))).ofLp (y ∘ e)
  simp_rw [glue_D_eq_W]
private lemma placedGate_eval_C_eq_W {m ar : ℕ} (gC : CatalystGateModel.Gate ar) (gW : Gate ar)
    (hg : gC = gW) (e : Fin ar ↪ Fin m) (ψ : Qubits m) :
    CatalystGateModel.PlacedGate.eval ⟨ar, gC, e⟩ ψ = PlacedGate.eval ⟨ar, gW, e⟩ ψ := by
  subst hg; ext y
  change (gC (WithLp.toLp 2 fun z ↦ ψ.ofLp (CatalystGateModel.glue e z y))).ofLp (y ∘ e) =
    (gC (WithLp.toLp 2 fun z ↦ ψ.ofLp (glue e z y))).ofLp (y ∘ e)
  simp_rw [glue_C_eq_W]
private lemma eval_ofCodes_D_eq_W {m : ℕ} (gs : List GateCode) (ψ : Qubits m) :
    DensityQuadForm.Circuit.eval (DensityQuadForm.Circuit.ofCodes m gs) ψ =
      Circuit.eval (Circuit.ofCodes m gs) ψ := by
  have hH : DensityQuadForm.Gate.hadamard = Gate.hadamard := by ext φ y; rfl
  have hN : DensityQuadForm.Gate.not = Gate.not := by ext φ y; rfl
  have hX : DensityQuadForm.Gate.cnot = Gate.cnot := by ext φ y; rfl
  have hT : DensityQuadForm.Gate.toffoli = Gate.toffoli := by ext φ y; rfl
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
      simp only [DensityQuadForm.Circuit.ofCodes, Circuit.ofCodes, List.filterMap_cons,
        DensityQuadForm.toPlacedGate?, toPlacedGate?]
    all_goals try exact ih ψ
    all_goals split_ifs
    all_goals try exact ih ψ
    all_goals simp only [DensityQuadForm.Circuit.eval, Circuit.eval, LinearIsometry.coe_comp,
      Function.comp_apply]
    · rw [placedGate_eval_D_eq_W _ _ hN]; exact ih _
    · rw [placedGate_eval_D_eq_W _ _ hX]; exact ih _
    · rw [placedGate_eval_D_eq_W _ _ hT]; exact ih _
    · rw [placedGate_eval_D_eq_W _ _ hH]; exact ih _
private lemma eval_ofCodes_C_eq_W {m : ℕ} (gs : List GateCode) (ψ : Qubits m) :
    CatalystGateModel.Circuit.eval (CatalystGateModel.Circuit.ofCodes m gs) ψ =
      Circuit.eval (Circuit.ofCodes m gs) ψ := by
  have hH : CatalystGateModel.Gate.hadamard = Gate.hadamard := by ext φ y; rfl
  have hN : CatalystGateModel.Gate.not = Gate.not := by ext φ y; rfl
  have hX : CatalystGateModel.Gate.cnot = Gate.cnot := by ext φ y; rfl
  have hT : CatalystGateModel.Gate.toffoli = Gate.toffoli := by ext φ y; rfl
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
      simp only [CatalystGateModel.Circuit.ofCodes, Circuit.ofCodes, List.filterMap_cons,
        CatalystGateModel.toPlacedGate?, toPlacedGate?]
    all_goals try exact ih ψ
    all_goals split_ifs
    all_goals try exact ih ψ
    all_goals simp only [CatalystGateModel.Circuit.eval, Circuit.eval, LinearIsometry.coe_comp,
      Function.comp_apply]
    · rw [placedGate_eval_C_eq_W _ _ hN]; exact ih _
    · rw [placedGate_eval_C_eq_W _ _ hX]; exact ih _
    · rw [placedGate_eval_C_eq_W _ _ hT]; exact ih _
    · rw [placedGate_eval_C_eq_W _ _ hH]; exact ih _
private lemma verifierAcceptProb_eq_W (V : DensityQuadForm.UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptProb x ψ =
      measureProb
        (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
          (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
        (accepting (V.width x.length)) := by
  dsimp only [DensityQuadForm.UniformVerifierFamily.acceptProb]
  rw [embedState_D_eq_W, eval_ofCodes_D_eq_W]; rfl
private lemma eval_controlledGateCodes_W {W Wtot ctrl andWire catWire : ℕ}
    (hW : W ≤ ctrl) (hctrl : ctrl < andWire) (hand : andWire < catWire) (hcat : catWire < Wtot)
    {g : GateCode} (hg : WellFormed W g) (aux : Fin Wtot → Bool)
    (hand_zero : aux ⟨andWire, by omega⟩ = false) (ψ : Qubits W) :
    let eSim : Fin W ↪ Fin Wtot := blockEmb 0 (by omega)
    let eCat : Fin 1 ↪ Fin Wtot := ⟨![⟨catWire, hcat⟩], fun i j _ ↦ Subsingleton.elim i j⟩
    let lift (φ : Qubits W) : Qubits Wtot :=
      ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • embedState eSim (glue eCat b aux) φ
    Circuit.eval (Circuit.ofCodes Wtot (controlledGateCodes ctrl andWire catWire g)) (lift ψ) =
      if aux ⟨ctrl, by omega⟩ then lift (Circuit.eval (Circuit.ofCodes W [g]) ψ) else lift ψ := by
  have h := eval_controlledGateCodes hW hctrl hand hcat (wellFormed_C_iff_W.mpr hg) aux hand_zero ψ
  dsimp only at h ⊢
  simp_rw [eval_ofCodes_C_eq_W, embedState_C_eq_W, glue_C_eq_W] at h
  exact h
private lemma isClassical_cons {W : ℕ} {g : GateCode} {gs : List GateCode} :
    IsClassical W (g :: gs) ↔ (g.1 = false ∧ WellFormed W g) ∧ IsClassical W gs :=
  ⟨fun h ↦ ⟨h g List.mem_cons_self, fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')⟩,
    fun ⟨h1, h2⟩ g' hg' ↦ by rcases List.mem_cons.mp hg' with rfl | h'; exacts [h1, h2 g' h']⟩
private lemma isClassical_reverse {W : ℕ} {gs : List GateCode} (h : IsClassical W gs) :
    IsClassical W gs.reverse := fun g hg ↦ h g (List.mem_reverse.mp hg)
private lemma list_all_eq_of_forall {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
private lemma readBit_inputState_of_le {m : ℕ} {x : List Bool} {q : ℕ} (hq : x.length ≤ q) :
    readBit (inputState m x) q = false := by
  by_cases hqm : q < m
  · rw [readBit_of_lt _ hqm]
    simp [inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]
  · exact readBit_of_le _ (not_lt.mp hqm)
private lemma classicalRun_glue {k m : ℕ} (emb : Fin k ↪ Fin m) {z : Fin k → Bool}
    {gs : List GateCode} (htgt : ∀ g ∈ gs, ∀ i : Fin k, (emb i).val ≠ g.2.1)
    (hctrl : ∀ g ∈ gs, ∀ i : Fin k, (emb i).val ∉ g.2.2) (bg : Fin m → Bool) :
    classicalRun gs (glue emb z bg) = glue emb z (classicalRun gs bg) := by
  induction gs generalizing bg with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons,
      ← ih (fun g' hg' ↦ htgt g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' ↦ hctrl g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    have hall : g.2.2.all (readBit (glue emb z bg)) = g.2.2.all (readBit bg) := by
      refine list_all_eq_of_forall fun q hq ↦ ?_
      by_cases hqm : q < m
      · rw [readBit_of_lt _ hqm, readBit_of_lt _ hqm,
          glue_of_not _ _ _ fun i hi ↦ hctrl g List.mem_cons_self i (congrArg Fin.val hi ▸ hq)]
      · rw [readBit_of_le _ (not_lt.mp hqm), readBit_of_le _ (not_lt.mp hqm)]
    funext q
    by_cases ht : g.2.1 < m
    · simp only [classicalStep, ht, ↓reduceDIte, hall]
      by_cases hq : ∃ i, emb i = q
      · rcases hq with ⟨i, rfl⟩
        have hne : emb i ≠ ⟨g.2.1, ht⟩ := fun h ↦ htgt g List.mem_cons_self i (congrArg Fin.val h)
        rw [Function.update_of_ne hne, glue_apply_emb, glue_apply_emb]
      · push Not at hq; rw [glue_of_not _ _ _ hq]
        by_cases hqt : q = ⟨g.2.1, ht⟩
        · subst hqt; rw [Function.update_self, Function.update_self, glue_of_not _ _ _ hq]
        · rw [Function.update_of_ne hqt, Function.update_of_ne hqt, glue_of_not _ _ _ hq]
    · simp only [classicalStep, ht, ↓reduceDIte]
private lemma classicalRun_reverse_classicalRun {m : ℕ} {gs : List GateCode}
    (h : IsClassical m gs) (x : Fin m → Bool) :
    classicalRun gs.reverse (classicalRun gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨hb, hwf⟩, hgs⟩ := isClassical_cons.mp h
    rw [classicalRun_cons, List.reverse_cons, classicalRun_append, ih hgs,
      classicalRun_cons, classicalRun_nil]
    have hnot : g.2.1 ∉ g.2.2 := by
      rcases g with ⟨_ | _, t, cs⟩
      · exact (List.nodup_cons.mp hwf.2.1).1
      · cases hb
    funext q
    by_cases ht : g.2.1 < m
    · have hall : g.2.2.all (readBit (classicalStep g x)) = g.2.2.all (readBit x) := by
        refine list_all_eq_of_forall fun c hc ↦ ?_
        rw [readBit_classicalStep]; simp [target, show c ≠ g.2.1 from fun h ↦ hnot (h ▸ hc)]
      change classicalStep g (classicalStep g x) q = x q
      conv_lhs => rw [classicalStep, dite_eq_left ht, hall]
      simp only [classicalStep, ht, ↓reduceDIte]
      by_cases hqt : q = ⟨g.2.1, ht⟩
      · subst hqt; simp
      · simp [Function.update_of_ne hqt]
    · simp [classicalStep, ht]
private def gridSize (W : ℕ) : ℕ := 2 * W + W * W + W * W * W
private def gateIdx (W : ℕ) : GateCode → ℕ
  | (true, t, _) => t
  | (false, t, []) => W + t
  | (false, t, [c]) => 2 * W + t * W + c
  | (false, t, [c₁, c₂]) => 2 * W + W * W + t * W * W + c₁ * W + c₂
  | (false, _, _) => 0
private def gridGates (W : ℕ) : List (GateCode × ℕ) :=
  ((List.range W).map fun t ↦ ((true, t, []), t)) ++
  ((List.range W).map fun t ↦ ((false, t, []), W + t)) ++
  ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c ↦
    if c = t then [] else [((false, t, [c]), 2 * W + t * W + c)]) ++
  ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c₁ ↦ (List.range W).flatMap fun c₂ ↦
    if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then []
    else [((false, t, [c₁, c₂]), 2 * W + W * W + t * W * W + c₁ * W + c₂)])
private lemma mem_gridGates_spec {W : ℕ} {p : GateCode × ℕ} (hp : p ∈ gridGates W) :
    WellFormed W p.1 ∧ p.2 < gridSize W ∧ p.2 = gateIdx W p.1 := by
  simp only [gridGates, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hp
  rcases hp with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, c, hc, h⟩) | ⟨t, ht, c₁, hc₁, c₂, hc₂, h⟩
  · exact ⟨⟨ht, rfl⟩, by dsimp [gridSize]; omega, rfl⟩
  · exact ⟨⟨by simp, by simp, by simp [ht]⟩, by dsimp [gridSize]; omega, rfl⟩
  · split_ifs at h with hct
    · cases h
    · rw [List.mem_singleton] at h; subst h
      exact ⟨⟨by simp, by simp [Ne.symm hct], by simp [ht, hc]⟩,
        by dsimp [gridSize]; nlinarith, rfl⟩
  · split_ifs at h with hbad
    · cases h
    · rw [List.mem_singleton] at h; subst h
      push Not at hbad; obtain ⟨h12, h1t, h2t⟩ := hbad
      refine ⟨⟨by simp, by simp [Ne.symm h1t, Ne.symm h2t, h12], by simp [ht, hc₁, hc₂]⟩, ?_, rfl⟩
      have h1 : c₁ * W + c₂ < W * W := by nlinarith
      have h2 : (t + 1) * (W * W) ≤ W * (W * W) := Nat.mul_le_mul_right _ ht
      dsimp [gridSize]; nlinarith
private lemma gateIdx_mem_gridGates {W : ℕ} {g : GateCode} (hg : WellFormed W g) :
    (g, gateIdx W g) ∈ gridGates W := by
  rcases g with ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩
  · simp only [gridGates, gateIdx, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨t, hg.2.2 t (by simp), rfl⟩))
  · simp only [gridGates, gateIdx, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨t, hg.2.2 t (by simp), c₁, hg.2.2 c₁ (by simp),
      by simp [Ne.symm (by simpa using hg.2.1)]⟩)
  · have hnd := hg.2.1; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at hnd
    simp only [gridGates, gateIdx, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨t, hg.2.2 t (by simp), c₁, hg.2.2 c₁ (by simp), c₂, hg.2.2 c₂ (by simp),
      by simp [hnd.2, Ne.symm hnd.1.1, Ne.symm hnd.1.2]⟩
  · exact absurd hg.1 (by simp)
  · simp only [gridGates, gateIdx, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl ⟨t, hg.1, rfl⟩))
  · exact absurd hg.2 (by simp)
  · exact absurd hg.2 (by simp)
  · exact absurd hg.2 (by simp)
private lemma nodup_map_snd_gridGates (W : ℕ) : ((gridGates W).map Prod.snd).Nodup := by
  have hdisj_ite {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ}
      (hinj : ∀ a < W, ∀ b < W, f a = f b → a = b) :
      ((List.range W).flatMap fun a ↦ if P a then [] else [f a]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ by split_ifs <;> simp, List.nodup_range.imp_of_mem fun ha hb hab x hx hy ↦ ?_⟩
    dsimp only at hx hy; split_ifs at hx hy
    all_goals simp only [List.not_mem_nil, List.mem_singleton] at hx hy
    exact hab (hinj _ (List.mem_range.mp ha) _ (List.mem_range.mp hb) (hx.symm.trans hy))
  have hmap_ite (p : Prop) [Decidable p] (a : GateCode × ℕ) :
      (if p then ([] : List (GateCode × ℕ)) else [a]).map Prod.snd = if p then [] else [a.2] := by
    split_ifs <;> rfl
  have h3 : ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c ↦
      if c = t then [] else [2 * W + t * W + c]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ hdisj_ite (fun _ _ _ _ h ↦ by omega),
      List.nodup_range.imp_of_mem fun ha hb hab x hx hy ↦ ?_⟩
    simp only [List.mem_flatMap, List.mem_range] at hx hy
    obtain ⟨c₁, hc₁, hx⟩ := hx; obtain ⟨c₂, hc₂, hy⟩ := hy
    split_ifs at hx hy <;> simp only [List.not_mem_nil, List.mem_singleton] at hx hy
    have heq : _ = _ := hx.symm.trans hy
    rcases lt_or_gt_of_ne hab with hlt | hgt <;> nlinarith
  have h4 : ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c₁ ↦
      (List.range W).flatMap fun c₂ ↦
        if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then []
        else [2 * W + W * W + t * W * W + c₁ * W + c₂]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ ?_, List.nodup_range.imp_of_mem fun ha hb hab x hx hy ↦ ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun c₁ _ ↦ hdisj_ite (fun _ _ _ _ h ↦ by omega),
        List.nodup_range.imp_of_mem fun ha hb hab x hx hy ↦ ?_⟩
      simp only [List.mem_flatMap, List.mem_range] at hx hy
      obtain ⟨c₂, hc₂, hx⟩ := hx; obtain ⟨d₂, hd₂, hy⟩ := hy
      split_ifs at hx hy <;> simp only [List.not_mem_nil, List.mem_singleton] at hx hy
      have heq : _ = _ := hx.symm.trans hy
      rcases lt_or_gt_of_ne hab with hlt | hgt <;> nlinarith
    · simp only [List.mem_flatMap, List.mem_range] at hx hy
      obtain ⟨c₁, hc₁, c₂, hc₂, hx⟩ := hx; obtain ⟨d₁, hd₁, d₂, hd₂, hy⟩ := hy
      split_ifs at hx hy <;> simp only [List.not_mem_nil, List.mem_singleton] at hx hy
      have heq : _ = _ := hx.symm.trans hy
      have hb1 : c₁ * W + c₂ < W * W := by nlinarith
      have hb2 : d₁ * W + d₂ < W * W := by nlinarith
      rcases lt_or_gt_of_ne hab with hlt | hgt <;> nlinarith
  simp only [gridGates, List.map_append, List.map_map, List.map_flatMap, Function.comp_def]
  simp_rw [hmap_ite]
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨List.nodup_range.map fun _ _ h ↦ h, List.nodup_range.map fun _ _ h ↦ by omega,
    fun a ha b hb hab ↦ ?_⟩, h3, fun a ha b hb hab ↦ ?_⟩, h4, fun a ha b hb hab ↦ ?_⟩
  · simp only [List.mem_map, List.mem_range] at ha hb
    obtain ⟨t, ht, rfl⟩ := ha; obtain ⟨s, hs, rfl⟩ := hb; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha hb
    obtain ⟨t, ht, c, hc, hb⟩ := hb; split_ifs at hb
    · cases hb
    · rw [List.mem_singleton] at hb; subst hb
      rcases ha with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;> omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha hb
    obtain ⟨t, ht, c₁, hc₁, c₂, hc₂, hb⟩ := hb; split_ifs at hb
    · cases hb
    · rw [List.mem_singleton] at hb; subst hb
      rcases ha with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, c, hc, ha⟩
      · omega
      · omega
      · split_ifs at ha
        · cases ha
        · rw [List.mem_singleton] at ha; subst ha; nlinarith
private def wireBits (w : ℕ) : List Bool := List.replicate (2 * w) true ++ [true, false]
private lemma pairBits_wireBlock (w : ℕ) :
    DensityQuadForm.pairBits (List.replicate w (true, true) ++ [(true, false)]) = wireBits w := by
  rw [DensityQuadForm.pairBits_append]
  change DensityQuadForm.pairBits (List.replicate w (true, true)) ++ [true, false] =
    List.replicate (2 * w) true ++ [true, false]
  congr 1; induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_succ, DensityQuadForm.pairBits, List.flatMap_cons,
      ← DensityQuadForm.pairBits, ih, show 2 * (w + 1) = (2 * w + 1) + 1 by omega,
      List.replicate_succ, List.replicate_succ]; rfl
private lemma encGateList_append (gs₁ gs₂ : List GateCode) :
    DensityQuadForm.encGateList (gs₁ ++ gs₂) =
      DensityQuadForm.encGateList gs₁ ++ DensityQuadForm.encGateList gs₂ := by
  change DensityQuadForm.pairBits ((gs₁ ++ gs₂).flatMap DensityQuadForm.gatePairs) =
    DensityQuadForm.pairBits (gs₁.flatMap DensityQuadForm.gatePairs) ++
      DensityQuadForm.pairBits (gs₂.flatMap DensityQuadForm.gatePairs)
  rw [List.flatMap_append, DensityQuadForm.pairBits_append]
private lemma encGateList_flatMap {α : Type*} (l : List α) (f : α → List GateCode) :
    DensityQuadForm.encGateList (l.flatMap f) =
      l.flatMap fun a ↦ DensityQuadForm.encGateList (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, encGateList_append, ih]
private lemma encGateList_sing0 (b : Bool) (t : ℕ) :
    DensityQuadForm.encGateList [(b, t, [])] = [false, b] ++ wireBits t := by
  change DensityQuadForm.pairBits ([(b, t, [])].flatMap DensityQuadForm.gatePairs) = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, DensityQuadForm.gatePairs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.singleton_append,
    DensityQuadForm.pairBits_append, pairBits_wireBlock]; rfl
private lemma encGateList_sing1 (b : Bool) (t c : ℕ) :
    DensityQuadForm.encGateList [(b, t, [c])] = [false, b] ++ wireBits t ++ wireBits c := by
  change DensityQuadForm.pairBits ([(b, t, [c])].flatMap DensityQuadForm.gatePairs) = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, DensityQuadForm.gatePairs,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← List.singleton_append, DensityQuadForm.pairBits_append, DensityQuadForm.pairBits_append,
    pairBits_wireBlock, pairBits_wireBlock, List.append_assoc]; rfl
private lemma encGateList_sing2 (b : Bool) (t c₁ c₂ : ℕ) :
    DensityQuadForm.encGateList [(b, t, [c₁, c₂])] =
      [false, b] ++ wireBits t ++ wireBits c₁ ++ wireBits c₂ := by
  change DensityQuadForm.pairBits ([(b, t, [c₁, c₂])].flatMap DensityQuadForm.gatePairs) = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, DensityQuadForm.gatePairs,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← List.singleton_append, DensityQuadForm.pairBits_append, DensityQuadForm.pairBits_append,
    pairBits_wireBlock, DensityQuadForm.pairBits_append, pairBits_wireBlock, pairBits_wireBlock,
    List.append_assoc, List.append_assoc]; rfl
private lemma poly_wireBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fw : α → ℕ}
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea id (fun x ↦ wireBits (fw x)) :=
  papp (polyTime_list_replicate (pmul (pconst 2) hw) (pconst true)) (pconst [true, false])
private lemma multiTapePolyTime_simGates {S : ℕ → ℕ}
    (hS : ComputableInPolyTime unaryUnit unaryUnit S) :
    let W_sim (n : ℕ) := n + 6 * S n + 3 * S n
    let G (n : ℕ) := gridSize (W_sim n)
    let ctrlWire (n s j : ℕ) := W_sim n + s * G n + j
    let andW (n : ℕ) := W_sim n + S n * G n
    let catW (n : ℕ) := W_sim n + S n * G n + 1
    MultiTapePolyTime
      (fun n ↦ if n = 0 then []
        else (List.range (S n)).flatMap fun s ↦
          (gridGates (W_sim n)).flatMap fun p ↦
            controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1)
      encUnary DensityQuadForm.encGateList := by
  dsimp only
  have hId : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ n) :=
    computableInPolyTime_id unaryUnit
  have hW : ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n + 6 * S n + 3 * S n) :=
    padd (padd hId (pmul (pconst 6) hS)) (pmul (pconst 3) hS)
  have hG : ComputableInPolyTime unaryUnit unaryUnit
      (fun n ↦ gridSize (n + 6 * S n + 3 * S n)) :=
    padd (padd (pmul (pconst 2) hW) (pmul hW hW)) (pmul (pmul hW hW) hW)
  have hAW := padd hW (pmul hS hG); have hCW := padd hAW (pconst 1)
  let e1 := encodeProdList unaryUnit unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  let e4 := encodeProdList e3 unaryUnit
  have h1n : ComputableInPolyTime e1 unaryUnit Prod.fst := pfst
  have h1s : ComputableInPolyTime e1 unaryUnit Prod.snd := psnd
  have h1W := h1n.comp hW; have h1base := padd h1W (pmul h1s (h1n.comp hG))
  have h2p : ComputableInPolyTime e2 e1 Prod.fst := pfst
  have h2t : ComputableInPolyTime e2 unaryUnit Prod.snd := psnd
  have h2W := h2p.comp h1W; have h2base := h2p.comp h1base
  have h2cw := h2p.comp (h1n.comp hCW); have h2aw := h2p.comp (h1n.comp hAW)
  have h2fr := papp (papp (papp (papp (pconst [false, false]) (poly_wireBits h2t))
      (poly_wireBits h2cw))
    (papp (papp (papp (pconst [false, false]) (poly_wireBits h2cw))
      (poly_wireBits (padd h2base h2t))) (poly_wireBits h2t)))
    (papp (papp (pconst [false, false]) (poly_wireBits h2t)) (poly_wireBits h2cw))
  have hB1 := h1W.build_flatMap_bool
    (papp (papp h2fr (papp (pconst [false, true]) (poly_wireBits h2cw))) h2fr)
  have hB2 := h1W.build_flatMap_bool
    (papp (papp (pconst [false, false]) (poly_wireBits h2t))
      (poly_wireBits (padd h2base (padd h2W h2t))))
  have h3p : ComputableInPolyTime e3 e2 Prod.fst := pfst
  have h3c : ComputableInPolyTime e3 unaryUnit Prod.snd := psnd
  have h3t := h3p.comp h2t; have h3W := h3p.comp h2W; have h3base := h3p.comp h2base
  have h3ctrl := padd h3base (padd (padd (pmul (pconst 2) h3W) (pmul h3t h3W)) h3c)
  have hB3 := h1W.build_flatMap_bool (h2W.build_flatMap_bool
    ((ComputableInPolyTime.ite (peq h3c h3t) (pconst [])
      (papp (papp (papp (pconst [false, false]) (poly_wireBits h3t))
        (poly_wireBits h3ctrl)) (poly_wireBits h3c))).of_eq
      (g := fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ if q.2 = q.1.2 then []
        else let W := q.1.1.1 + 6 * S q.1.1.1 + 3 * S q.1.1.1
          [false, false] ++ wireBits q.1.2 ++
            wireBits (W + q.1.1.2 * gridSize W + (2 * W + q.1.2 * W + q.2)) ++ wireBits q.2)
      fun _ ↦ by simp))
  have h4p : ComputableInPolyTime e4 e3 Prod.fst := pfst
  have h4c2 : ComputableInPolyTime e4 unaryUnit Prod.snd := psnd
  have h4c1 := h4p.comp h3c; have h4t := h4p.comp h3t; have h4W := h4p.comp h3W
  have h4base := h4p.comp h3base; have h4aw := h4p.comp (h3p.comp h2aw)
  have h4ctrl := padd h4base (padd (padd (padd (padd (pmul (pconst 2) h4W) (pmul h4W h4W))
    (pmul (pmul h4t h4W) h4W)) (pmul h4c1 h4W)) h4c2)
  have h4t1 := papp (papp (papp (pconst [false, false]) (poly_wireBits h4aw))
    (poly_wireBits h4c1)) (poly_wireBits h4c2)
  have h4t2 := papp (papp (papp (pconst [false, false]) (poly_wireBits h4t))
    (poly_wireBits h4ctrl)) (poly_wireBits h4aw)
  have hB4 := h1W.build_flatMap_bool (h2W.build_flatMap_bool ((h3p.comp h2W).build_flatMap_bool
    ((ComputableInPolyTime.ite ((peq h4c1 h4c2).or ((peq h4c1 h4t).or (peq h4c2 h4t))) (pconst [])
      (papp (papp h4t1 h4t2) h4t1)).of_eq
      (g := fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        if q.1.2 = q.2 ∨ q.1.2 = q.1.1.2 ∨ q.2 = q.1.1.2 then []
        else let W := q.1.1.1.1 + 6 * S q.1.1.1.1 + 3 * S q.1.1.1.1
          let aw := W + S q.1.1.1.1 * gridSize W
          let ctrl := W + q.1.1.1.2 * gridSize W +
            (2 * W + W * W + q.1.1.2 * W * W + q.1.2 * W + q.2)
          ([false, false] ++ wireBits aw ++ wireBits q.1.2 ++ wireBits q.2) ++
          ([false, false] ++ wireBits q.1.1.2 ++ wireBits ctrl ++ wireBits aw) ++
          ([false, false] ++ wireBits aw ++ wireBits q.1.2 ++ wireBits q.2))
      fun _ ↦ by simp)))
  have hAll := (ComputableInPolyTime.ite (peq hId (pconst 0)) (pconst [])
    (hS.build_flatMap_bool (papp (papp (papp hB1 hB2) hB3) hB4))).of_eq
    (g := fun n ↦ if n = 0 then [] else (List.range (S n)).flatMap fun s ↦
      let W := n + 6 * S n + 3 * S n
      let base := W + s * gridSize W; let aw := W + S n * gridSize W; let cw := aw + 1
      ((List.range W).flatMap fun t ↦
        let fr := ([false, false] ++ wireBits t ++ wireBits cw) ++
          ([false, false] ++ wireBits cw ++ wireBits (base + t) ++ wireBits t) ++
          ([false, false] ++ wireBits t ++ wireBits cw)
        fr ++ ([false, true] ++ wireBits cw) ++ fr) ++
      ((List.range W).flatMap fun t ↦ [false, false] ++ wireBits t ++ wireBits (base + (W + t))) ++
      ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c ↦ if c = t then []
        else [false, false] ++ wireBits t ++ wireBits (base + (2 * W + t * W + c)) ++ wireBits c) ++
      ((List.range W).flatMap fun t ↦ (List.range W).flatMap fun c₁ ↦
        (List.range W).flatMap fun c₂ ↦
        if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then []
        else ([false, false] ++ wireBits aw ++ wireBits c₁ ++ wireBits c₂) ++
          ([false, false] ++ wireBits t ++
            wireBits (base + (2 * W + W * W + t * W * W + c₁ * W + c₂)) ++ wireBits aw) ++
          ([false, false] ++ wireBits aw ++ wireBits c₁ ++ wireBits c₂)))
    fun n ↦ by simp
  refine computableInPolyTime_of_encode_eq (instHasCslibEncodingUnary.of_cslib.comp hAll) fun n ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  by_cases hn0 : n = 0
  · simp [hn0, DensityQuadForm.encGateList, DensityQuadForm.pairBits]
  · simp only [hn0, ↓reduceIte, encGateList_flatMap]
    refine List.flatMap_congr fun s _ ↦ ?_
    have hfm_ite (p : Prop) [Decidable p] (a : GateCode × ℕ) (f : GateCode × ℕ → List Bool) :
        (if p then ([] : List (GateCode × ℕ)) else [a]).flatMap f = if p then [] else f a := by
      split_ifs <;> simp
    simp only [gridGates, List.flatMap_append, List.flatMap_map, List.flatMap_assoc, hfm_ite,
      controlledGateCodes, fredkinCodes,
      show ∀ c t w, [(false, t, [w]), (false, w, [c, t]), (false, t, [w])] =
        [(false, t, [w])] ++ [(false, w, [c, t])] ++ [(false, t, [w])] from fun _ _ _ ↦ rfl,
      show ∀ a t c c₁ c₂, [(false, a, [c₁, c₂]), (false, t, [c, a]), (false, a, [c₁, c₂])] =
        [(false, a, [c₁, c₂])] ++ [(false, t, [c, a])] ++ [(false, a, [c₁, c₂])]
        from fun _ _ _ _ _ ↦ rfl,
      encGateList_append, encGateList_sing0, encGateList_sing1, encGateList_sing2]
private lemma eq_of_nodup_map_snd {L : List (GateCode × ℕ)} (hnd : (L.map Prod.snd).Nodup)
    {a b : GateCode × ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a.2 = b.2) : a = b := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hx (hab.symm ▸ List.mem_map_of_mem (f := Prod.snd) hb')).elim
    · exact (hx (hab ▸ List.mem_map_of_mem (f := Prod.snd) ha')).elim
    · exact ih hxs ha' hb'

/-- **Universal simulation of fixed-polynomial quantum advice circuits in `BQP/qpoly`**: for every
fixed degree `k : ℕ`, `QuantumAdviceSIZEEventually (fun n ↦ n ^ k) ⊆ BQPQPoly`. -/
theorem QuantumAdviceSIZEEventually_pow_subset_BQPQPoly (k : ℕ) :
    QuantumAdviceSIZEEventually (fun n ↦ n ^ k) ⊆ BQPQPoly := by
  rintro L ⟨N₀, W_raw, m_raw, hW_raw, gs_raw, adv_raw, hwf_raw, hL_raw⟩
  classical
  let C_small (n : ℕ) : ℕ := (4 * n + 4) * 2 ^ N₀ + 3
  let S (n : ℕ) : ℕ := C_small n + n ^ k
  have hS_poly : ComputableInPolyTime unaryUnit unaryUnit S := by
    have hId : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ n) :=
      computableInPolyTime_id unaryUnit
    have hpow : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ n ^ k) := by
      clear * - hId
      induction k with
      | zero => simpa using (pconst 1 : ComputableInPolyTime unaryUnit unaryUnit (fun _ : ℕ ↦ 1))
      | succ k ih => simpa [pow_succ] using pmul ih hId
    exact padd (padd (pmul (padd (pmul (pconst 4) hId) (pconst 4)) (pconst (2 ^ N₀))) (pconst 3))
      hpow
  -- First show that for EVERY `n ≥ 1`, there exist `gs_comp` of length `≤ S n` on
  -- `W_sim n := n + 6 * S n + 3 * S n` and unit `ψ_comp : Qubits (6 * S n)` deciding `L` on `{0,
  -- 1}^n`.
  let W_sim (n : ℕ) : ℕ := n + 6 * S n + 3 * S n
  have hex_all_pos (n : ℕ) (hn : 0 < n) :
      ∃ (gs' : List GateCode) (ψ' : Qubits (6 * S n)),
        gs'.length ≤ S n ∧
        (∀ g ∈ gs', WellFormed (W_sim n) g) ∧
        ‖ψ'‖ = 1 ∧
        ∀ (x : List Bool) (hx : x.length = n),
          let p := rawVerifierAcceptProb (W_sim n) (6 * S n)
            (by dsimp [W_sim]; omega : x.length + 6 * S n ≤ W_sim n) gs' x ψ'
          (x ∈ L → 2 / 3 ≤ p) ∧ (x ∉ L → p ≤ 1 / 3) := by
    by_cases hge : N₀ ≤ n
    · obtain ⟨hpos, hnorm, hwf, hlen⟩ := hwf_raw n hge
      have hlen' : (gs_raw n).length ≤ S n := hlen.trans (Nat.le_add_left _ _)
      obtain ⟨gs', ψ', h1, h2, h3, h4⟩ :=
        exists_compressed_advice_circuit (S := S n) hn (hW_raw n) hwf hlen' hnorm
      refine ⟨gs', ψ', h1, h2, h3, fun x hx ↦ ?_⟩
      dsimp only
      rw [h4 x hx]
      cases hx
      exact hL_raw x hge
    · -- Finite prefix `1 ≤ n < N₀`: build a classical reversible lookup circuit on `W_sim n`
      -- flipping a fresh target wire `outW = n + 6 * S n + (n + 1)` whenever the input matches any
      -- `w : Fin n → Bool` with `List.ofFn w ∈ L`, then swapping `0` and `outW`.
      have hn_lt : n < N₀ := not_le.mp hge
      have h2n_le : 2 ^ n ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by norm_num) hn_lt.le
      have h3S : n + 2 ≤ 3 * S n := by
        dsimp [S, C_small]
        have h1 : 4 * n + 4 ≤ (4 * n + 4) * 2 ^ N₀ :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N₀)
        omega
      let scrBase := n + 6 * S n
      let outW := scrBase + n
      -- Match pattern `pat : Fin n → Bool`: negate input wires `i` where `pat i = false`, chain
      -- AND into `scrBase .. scrBase + n - 1`, CNOT `scrBase + (n - 1)` into `outW`, uncompute!
      let matchPrep (pat : Fin n → Bool) : List GateCode :=
        ((List.range n).flatMap fun i ↦
          if h : i < n then (if pat ⟨i, h⟩ then [] else [(false, i, [])]) else []) ++
        ((false, scrBase, [0]) ::
          (List.range (n - 1)).map fun i ↦ (false, scrBase + i + 1, [scrBase + i, i + 1]))
      let matchOne (pat : Fin n → Bool) : List GateCode :=
        if List.ofFn pat ∈ L then
          matchPrep pat ++ [(false, outW, [scrBase + (n - 1)])] ++ (matchPrep pat).reverse
        else []
      let allPats : List (Fin n → Bool) := (univ : Finset (Fin n → Bool)).toList
      let swap0Out : List GateCode :=
        [(false, 0, [outW]), (false, outW, [0]), (false, 0, [outW])]
      let gs_lut : List GateCode := (allPats.flatMap matchOne) ++ swap0Out
      have hprep_len (pat : Fin n → Bool) : (matchPrep pat).length ≤ 2 * n := by
        have h1 : (((List.range n).flatMap fun i ↦
            if h : i < n then (if pat ⟨i, h⟩ then ([] : List GateCode) else [(false, i, [])])
            else [])).length ≤ n := by
          have : ∀ m, (((List.range m).flatMap fun i ↦
              if h : i < n then (if pat ⟨i, h⟩ then ([] : List GateCode) else [(false, i, [])])
              else [])).length ≤ m := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
              split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
          exact this n
        simp only [matchPrep, List.length_append, List.length_cons, List.length_map,
          List.length_range]
        omega
      have hone_len (pat : Fin n → Bool) : (matchOne pat).length ≤ 4 * n + 1 := by
        dsimp [matchOne]
        split_ifs
        · simp only [List.length_append, List.length_singleton, List.length_reverse]
          have := hprep_len pat; omega
        · simp
      have hlut_len : gs_lut.length ≤ S n := by
        have hflat : (allPats.flatMap matchOne).length ≤ allPats.length * (4 * n + 1) := by
          have : ∀ l : List (Fin n →
            Bool), (l.flatMap matchOne).length ≤ l.length * (4 * n + 1) := by
            intro l; induction l with
            | nil => simp
            | cons p l ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons]
              have := hone_len p; nlinarith
          exact this allPats
        have hpats_card : allPats.length = 2 ^ n := by
          simp [allPats, length_toList]
        simp only [gs_lut, swap0Out, List.length_append, List.length_cons, List.length_nil]
        dsimp [S, C_small]
        rw [hpats_card] at hflat
        have hbound : 2 ^ n * (4 * n + 1) ≤ (4 * n + 4) * 2 ^ N₀ := by
          calc 2 ^ n * (4 * n + 1)
            _ ≤ 2 ^ N₀ * (4 * n + 4) := Nat.mul_le_mul h2n_le (by omega)
            _ = (4 * n + 4) * 2 ^ N₀ := Nat.mul_comm _ _
        exact (Nat.add_le_add_right (hflat.trans hbound) 3).trans (Nat.le_add_right _ _)
      have hprep_cl (pat : Fin n → Bool) : IsClassical (W_sim n) (matchPrep pat) := by
        dsimp only [matchPrep]
        rw [IsClassical.append]
        refine ⟨IsClassical.flatMap fun i hi ↦ ?_, isClassical_cons.mpr ⟨?_, fun g hg ↦ ?_⟩⟩
        · split_ifs <;> simp [IsClassical, WellFormed]; dsimp [W_sim]; omega
        · exact ⟨rfl, by simp, by simp; dsimp [scrBase]; omega,
            by simp; dsimp [W_sim, scrBase]; omega⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hi
          have hi_lt : i + 1 < n := Nat.add_lt_of_lt_sub this
          refine ⟨rfl, by simp, ?_, ?_⟩
          · simp; dsimp [scrBase]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq]
            dsimp [W_sim, scrBase]; exact ⟨by omega, by omega, by omega⟩
      have hlut_cl : IsClassical (W_sim n) gs_lut := by
        dsimp only [gs_lut]
        rw [IsClassical.append]
        refine ⟨IsClassical.flatMap fun pat _ ↦ ?_, ?_⟩
        · dsimp [matchOne]
          split_ifs
          · rw [IsClassical.append, IsClassical.append]
            refine ⟨⟨hprep_cl pat, ?_⟩, isClassical_reverse (hprep_cl pat)⟩
            simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
            exact ⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩
          · intro _ h; cases h
        · simp only [swap0Out, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, true_and]
          exact ⟨⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩,
            ⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩,
            ⟨by simp, by simp; dsimp [outW, scrBase]; omega,
              by simp; dsimp [W_sim, outW, scrBase]; omega⟩⟩
      -- Evaluate `matchOne pat` on any `X` with `X (scrBase + i) = false` (`i < n`).
      have hrun_one (pat : Fin n → Bool) (X : Fin (W_sim n) → Bool)
          (hscr : ∀ i < n, readBit X (scrBase + i) = false) :
          classicalRun (matchOne pat) X =
            if List.ofFn pat ∈ L ∧ (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) then
              Function.update X ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩
                (!X ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩)
            else X := by
        by_cases hpatL : List.ofFn pat ∈ L
        · conv_lhs =>
            dsimp only [matchOne]
            simp only [hpatL, ↓reduceIte]
          -- Similar to `classicalRun_ancillaZeroCheckCodes`: `matchPrep pat` leaves `outW`
          -- untouched and computes `decide (∀ i, X i = pat i)` into `scrBase + (n - 1)`.
          let negPart := (List.range n).flatMap fun i ↦
            if h : i < n then (if pat ⟨i, h⟩ then ([] : List GateCode) else [(false, i, [])])
            else []
          let Y₀ := classicalRun negPart X
          have hY₀_in (i : ℕ) (hi : i < n) :
              readBit Y₀ i = (X ⟨i, by dsimp [W_sim]; omega⟩ == pat ⟨i, hi⟩) := by
            have hcl_neg : IsClassical (W_sim n) negPart := by
              have := hprep_cl pat
              dsimp only [matchPrep] at this
              rw [IsClassical.append] at this
              exact this.1
            have hread : ∀ g ∈ negPart, ∀ g' ∈ negPart, g.2.1 ∉ g'.2.2 := by
              intro _ _ g' hg'
              simp only [negPart, List.mem_flatMap, List.mem_range] at hg'
              obtain ⟨j, hj, hg'⟩ := hg'
              split_ifs at hg'
              · cases hg'
              · rw [List.mem_singleton] at hg'; subst hg'; simp
            dsimp only [Y₀, negPart]
            rw [readBit_classicalRun_of_forall_notMem hcl_neg hread,
              readBit_of_lt _ (by dsimp [W_sim]; omega), List.foldl_flatMap]
            -- Fold over `List.range n`: only `j = i` can touch wire `i`.
            have hfold : ∀ m ≤ n,
                (List.range m).foldl
                  (fun b j ↦ ((if h : j < n then
                    if pat ⟨j, h⟩ then ([] : List GateCode) else [(false, j, [])]
                  else []).foldl
                    (fun acc g ↦ acc ^^ (decide (i = g.2.1) && g.2.2.all (readBit X))) b))
                  (X ⟨i, by dsimp [W_sim]; omega⟩) =
                if i < m then (X ⟨i, by dsimp [W_sim]; omega⟩ == pat ⟨i, hi⟩)
                else X ⟨i, by dsimp [W_sim]; omega⟩ := by
              intro m hm; induction m with
              | zero => simp
              | succ m ih =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  ih (by omega), dite_eq_left (show m < n by omega)]
                by_cases him : i = m
                · subst him
                  simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
                  cases pat ⟨i, hi⟩ <;> cases X ⟨i, by dsimp [W_sim]; omega⟩ <;> simp
                · have hiff : i < m + 1 ↔ i < m := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
                  rw [if_congr hiff rfl rfl]
                  cases pat ⟨m, hm⟩ <;> simp [him]
            simpa [hi] using hfold n le_rfl
          have hY₀_scr (i : ℕ) (hi : i < n) : readBit Y₀ (scrBase + i) = false := by
            dsimp only [Y₀]
            rw [readBit_classicalRun_of_forall_ne (fun g hg ↦ by
              simp only [negPart, List.mem_flatMap, List.mem_range] at hg
              obtain ⟨j, hj, hg⟩ := hg
              split_ifs at hg
              · cases hg
              · rw [List.mem_singleton] at hg; subst hg; dsimp [scrBase]; omega),
              hscr i hi]
          let Y₁ := classicalStep (false, scrBase, [0]) Y₀
          have hchain : ∀ s ≤ n - 1,
              let Z := classicalRun ((List.range s).map fun i ↦
                ((false, scrBase + i + 1, [scrBase + i, i + 1]) : GateCode)) Y₁
              readBit Z (scrBase + s) =
                decide (∀ i : Fin n, i.val < s + 1 → X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) ∧
              (∀ i : ℕ, (hi : i < n) →
                readBit Z i = (X ⟨i, by dsimp [W_sim]; omega⟩ == pat ⟨i, hi⟩)) ∧
              (∀ i, s < i → i < n → readBit Z (scrBase + i) = false) := by
            intro s hs; induction s with
            | zero =>
              refine ⟨?_, fun i hi ↦ ?_, fun i hi0 hi ↦ ?_⟩
              · have hscr0 : readBit Y₀ scrBase = false := by simpa using hY₀_scr 0 hn
                dsimp only [Y₁]
                rw [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero,
                  readBit_classicalStep]
                simp only [target_mk, show scrBase < W_sim n by dsimp [W_sim, scrBase]; omega,
                  and_self, decide_true, Bool.true_and, controls_mk, List.all_cons, List.all_nil,
                  Bool.and_true, hscr0, Bool.false_xor, hY₀_in 0 hn]
                rw [Bool.beq_eq_decide_eq]
                refine decide_eq_decide.mpr ⟨fun h0 i hi ↦ ?_,
                  fun hall ↦ hall ⟨0, hn⟩ (by simp)⟩
                have : i = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
                subst this; exact h0
              · dsimp only [Y₁]
                rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
                simp [show i ≠ scrBase by dsimp [scrBase]; omega, hY₀_in i hi]
              · dsimp only [Y₁]
                rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
                simp [Nat.ne_of_gt hi0, hY₀_scr i hi]
            | succ s ih =>
              have hs_lt : s + 1 < n := (Nat.le_sub_one_iff_lt hn).mp hs
              obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
              rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
                classicalRun_append, classicalRun_cons, classicalRun_nil]
              set Z := classicalRun ((List.range s).map fun i ↦
                ((false, scrBase + i + 1, [scrBase + i, i + 1]) : GateCode)) Y₁
              refine ⟨?_, fun i hi ↦ ?_, fun i his hi ↦ ?_⟩
              · rw [readBit_classicalStep]
                have hsame : scrBase + (s + 1) = scrBase + s + 1 := by omega
                rw [hsame]
                simp only [target_mk, show scrBase + s +
                  1 < W_sim n by dsimp [W_sim, scrBase]; omega,
                  and_self, decide_true, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
                  show readBit Z (scrBase + s + 1) =
                    false by rw [← hsame]; exact ih3 (s + 1) (by omega) hs_lt,
                  Bool.false_xor, ih1, ih2 (s + 1) hs_lt]
                rw [Bool.true_and, Bool.beq_eq_decide_eq, ← Bool.decide_and]
                refine decide_eq_decide.mpr ⟨fun ⟨ha, hb⟩ i hi ↦ ?_,
                  fun hall ↦ ⟨fun i hi ↦ hall i (by omega), hall ⟨s + 1, hs_lt⟩ (by dsimp; omega)⟩⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
                · have : i = ⟨s + 1, hs_lt⟩ := Fin.ext heq
                  subst this; exact hb
                · exact ha i hlt
              · rw [readBit_classicalStep]
                simp [show i ≠ scrBase + s + 1 by dsimp [scrBase]; omega, ih2 i hi]
              · rw [readBit_classicalStep]
                simp [show scrBase + i ≠ scrBase + s + 1 by omega, ih3 i (by omega) hi]
          have hlast : readBit (classicalRun (matchPrep pat) X) (scrBase + (n - 1)) =
              decide (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) := by
            obtain ⟨h1, -, -⟩ := hchain (n - 1) le_rfl
            dsimp only [matchPrep]
            rw [classicalRun_append, classicalRun_cons]
            refine h1.trans (decide_eq_decide.mpr ⟨fun h i ↦ h i (by omega), fun h i _ ↦ h i⟩)
          have hprep_not_out : ∀ g ∈ matchPrep pat, outW ∉ g.2.1 :: g.2.2 := by
            intro g hg
            simp only [matchPrep, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons, List.mem_map] at hg
            rcases hg with ⟨i, hi, hg⟩ | rfl | ⟨i, hi, rfl⟩
            · split_ifs at hg
              · cases hg
              · rw [List.mem_singleton] at hg; subst hg; simp; dsimp [outW, scrBase]; omega
            · simp; dsimp [outW, scrBase]; omega
            · simp; dsimp [outW, scrBase]; omega
          let hout_lt : outW < W_sim n := by dsimp [W_sim, outW, scrBase]; omega
          let singleOut : Fin 1 ↪ Fin (W_sim n) :=
            ⟨![⟨outW, hout_lt⟩], fun i j _ ↦ Subsingleton.elim i j⟩
          let Yp := classicalRun (matchPrep pat) X
          have hlast_Yp : readBit Yp (scrBase + (n - 1)) =
              decide (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) := hlast
          have hYp_out : Yp ⟨outW, hout_lt⟩ = X ⟨outW, hout_lt⟩ := by
            rw [← readBit_fin Yp ⟨outW, hout_lt⟩, ← readBit_fin X ⟨outW, hout_lt⟩]
            exact readBit_classicalRun_of_forall_ne
              (fun g hg h ↦ by
                apply hprep_not_out g hg
                have heq : g.2.1 = outW := h
                rw [heq]; exact List.mem_cons_self ..) X
          let newBit := X ⟨outW, hout_lt⟩ ^^
            decide (∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i)
          have hmid : classicalStep (false, outW, [scrBase + (n - 1)]) Yp =
              glue singleOut (fun _ ↦ newBit) Yp := by
            funext q
            by_cases hq : q = ⟨outW, hout_lt⟩
            · subst hq
              have h1 := readBit_classicalStep (m := W_sim n)
                (false, outW, [scrBase + (n - 1)]) Yp outW
              rw [readBit_of_lt _ hout_lt, readBit_of_lt _ hout_lt] at h1
              simp only [target_mk, hout_lt, and_self, decide_true, Bool.true_and, controls_mk,
                List.all_cons, List.all_nil, Bool.and_true, hYp_out, hlast_Yp] at h1
              exact h1.trans (glue_apply_emb singleOut (fun _ ↦ newBit) Yp 0).symm
            · have h1 : classicalStep (false, outW, [scrBase + (n - 1)]) Yp q = Yp q := by
                simp [classicalStep, hout_lt, Function.update_of_ne hq]
              exact h1.trans (glue_of_not singleOut _ Yp fun i hi ↦
                hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)).symm
          rw [classicalRun_append, classicalRun_append, classicalRun_cons, classicalRun_nil]
          change classicalRun (matchPrep pat).reverse
            (classicalStep (false, outW, [scrBase + (n - 1)]) Yp) = _
          rw [hmid, classicalRun_glue singleOut
            (fun g hg i h ↦ by
              rw [Subsingleton.elim i 0] at h
              apply hprep_not_out g (List.mem_reverse.mp hg)
              dsimp [singleOut] at h
              rw [← h]; exact List.mem_cons_self ..)
            (fun g hg i hm ↦ by
              rw [Subsingleton.elim i 0] at hm
              exact hprep_not_out g (List.mem_reverse.mp hg) (List.mem_cons_of_mem _ hm))]
          have hun : classicalRun (matchPrep pat).reverse Yp = X :=
            classicalRun_reverse_classicalRun (hprep_cl pat) X
          rw [hun]
          by_cases hmatch : ∀ i : Fin n, X ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i
          · conv_rhs => simp only [hpatL, hmatch, implies_true, and_self, ↓reduceIte]
            funext q
            by_cases hq : q = ⟨outW, hout_lt⟩
            · subst hq
              rw [Function.update_self]
              exact (glue_apply_emb singleOut (fun _ ↦ newBit) X 0).trans
                (by simp [newBit, hmatch])
            · rw [glue_of_not singleOut _ X (fun i hi ↦
                hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)),
                Function.update_of_ne hq]
          · conv_rhs => simp only [hpatL, hmatch, and_false, ↓reduceIte]
            funext q
            by_cases hq : q = ⟨outW, hout_lt⟩
            · subst hq
              exact (glue_apply_emb singleOut (fun _ ↦ newBit) X 0).trans
                (by simp [newBit, hmatch])
            · exact glue_of_not singleOut _ X fun i hi ↦
                hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)
        · simp [matchOne, hpatL]
      -- Now fold `matchOne` across `allPats` (nodup containing all `Fin n → Bool`):
      refine ⟨gs_lut, ket default, hlut_len, fun g hg ↦ (hlut_cl g hg).2, norm_ket _,
        fun x hx ↦ ?_⟩
      dsimp only
      have hWsim_x : x.length + 6 * S n ≤ W_sim n := by dsimp [W_sim]; omega
      have hglue_init :
          glue (blockEmb x.length hWsim_x)
            (default : Fin (6 * S n) → Bool) (inputState (W_sim n) x) =
          inputState (W_sim n) x := by
        funext q
        by_cases hq : x.length ≤ q.val ∧ q.val < x.length + 6 * S n
        · have hsub : q = blockEmb x.length hWsim_x ⟨q.val - x.length, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hsub, glue_apply_emb]
          change false = inputState (W_sim n) x _
          simp [inputState, List.getD_eq_getElem?_getD]
        · exact glue_of_not _ _ _ fun i hi ↦ hq (by
            have := congrArg Fin.val hi; simp at this; have := i.isLt; omega)
      -- Evaluate `classicalRun gs_lut (inputState (W_sim n) x)` at bit `0`:
      let patX : Fin n → Bool := fun i ↦ x.getD i.val false
      have hx_ofFn : List.ofFn patX = x := by
        apply List.ext_getElem (by simp [hx])
        intro i h1 h2; simp [patX, List.getD_eq_getElem?_getD, h2]
      have hfold_pats : ∀ (l : List (Fin n → Bool)), l.Nodup →
          let Z := classicalRun (l.flatMap matchOne) (inputState (W_sim n) x)
          (∀ i < n, readBit Z (scrBase + i) = false) ∧
          (∀ i : Fin n, Z ⟨i.val, by dsimp [W_sim]; omega⟩ = patX i) ∧
          Z ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩ =
            decide (patX ∈ l ∧ x ∈ L) := by
        intro l hnd
        induction l using List.reverseRecOn with
        | nil =>
          refine ⟨fun i hi ↦ ?_, fun i ↦ rfl, ?_⟩
          · simp [classicalRun_nil, readBit_inputState_of_le (show x.length ≤ scrBase + i by
              dsimp [scrBase]; omega)]
          · simp [classicalRun_nil, inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ outW by dsimp [outW, scrBase]; omega)]
        | append_singleton l pat ih =>
          rw [List.nodup_append] at hnd
          obtain ⟨hnd_l, -, hdisj⟩ := hnd
          obtain ⟨ih_scr, ih_in, ih_out⟩ := ih hnd_l
          rw [List.flatMap_append, List.flatMap_singleton, classicalRun_append,
            hrun_one pat _ ih_scr]
          have hmatch_iff :
              (∀ i : Fin n,
                (classicalRun (l.flatMap matchOne) (inputState (W_sim n) x))
                  ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) ↔ pat = patX := by
            simp_rw [ih_in]
            exact ⟨fun h ↦ (funext h).symm, fun h i ↦ by rw [h]⟩
          by_cases hcond : List.ofFn pat ∈ L ∧ pat = patX
          · have hcond' : List.ofFn pat ∈ L ∧
                (∀ i : Fin n, (classicalRun (l.flatMap matchOne) (inputState (W_sim n) x))
                  ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i) :=
              ⟨hcond.1, hmatch_iff.mpr hcond.2⟩
            dsimp only
            simp only [hcond'.1, hcond'.2, implies_true, and_self, ↓reduceIte]
            rcases hcond with ⟨hpat_in, rfl⟩
            have hnot_l : patX ∉ l :=
              fun hm ↦ hdisj patX hm patX (List.mem_singleton_self patX) rfl
            refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, ?_⟩
            · have hscr_lt : scrBase + i < W_sim n := by dsimp [W_sim, scrBase]; omega
              rw [readBit_of_lt _ hscr_lt,
                Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [outW]; omega))]
              exact (readBit_of_lt _ hscr_lt).symm.trans (ih_scr i hi)
            · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [outW, scrBase]; omega)),
                ih_in i]
            · rw [Function.update_self, ih_out]
              simp [hnot_l, hx_ofFn ▸ hpat_in]
          · have hncond' : ¬ (List.ofFn pat ∈ L ∧
                (∀ i : Fin n, (classicalRun (l.flatMap matchOne) (inputState (W_sim n) x))
                  ⟨i.val, by dsimp [W_sim]; omega⟩ = pat i)) :=
              fun ⟨h1, h2⟩ ↦ hcond ⟨h1, hmatch_iff.mp h2⟩
            dsimp only
            simp only [hncond', ↓reduceIte]
            refine ⟨ih_scr, ih_in, ih_out.trans ?_⟩
            by_cases heq : patX = pat
            · subst heq
              have hx_not_L : x ∉ L := fun hxL ↦ hcond ⟨hx_ofFn.symm ▸ hxL, rfl⟩
              simp [hx_not_L]
            · simp [heq]
      obtain ⟨-, -, hout_val⟩ := hfold_pats allPats (nodup_toList _)
      have hpatX_mem : patX ∈ allPats := mem_toList.mpr (mem_univ patX)
      rw [rawVerifierAcceptProb_ket, hglue_init, Circuit.eval_ofCodes_ket hlut_cl]
      dsimp only [gs_lut]
      rw [classicalRun_append, measureProb_ket]
      -- Evaluate 3-CNOT swap `swap0Out` at wire `0`:
      set Zf := classicalRun (allPats.flatMap matchOne) (inputState (W_sim n) x)
      have hswap0 :
          (classicalRun swap0Out Zf) ⟨0, by dsimp [W_sim]; omega⟩ =
            Zf ⟨outW, by dsimp [W_sim, outW, scrBase]; omega⟩ := by
        rw [← readBit_fin (classicalRun swap0Out Zf) ⟨0, by dsimp [W_sim]; omega⟩]
        have hout_pos : 0 < outW := by dsimp [outW, scrBase]; omega
        have hout_lt : outW < W_sim n := by dsimp [W_sim, outW, scrBase]; omega
        have h0_lt : 0 < W_sim n := by dsimp [W_sim]; omega
        change readBit (classicalRun swap0Out Zf) 0 = _
        dsimp only [swap0Out]
        rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
        simp only [readBit_classicalStep, target_mk, h0_lt, hout_lt, and_self, decide_true,
          show 0 ≠ outW by omega, show outW ≠ 0 by omega, Bool.true_and, controls_mk,
          List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt Zf h0_lt,
          readBit_of_lt Zf hout_lt]
        cases Zf ⟨0, h0_lt⟩ <;> cases Zf ⟨outW, hout_lt⟩ <;> rfl
      have hacc_eq :
          (if classicalRun swap0Out Zf ∈ accepting (W_sim n) then (1 : ℝ) else 0) =
            if x ∈ L then 1 else 0 := by
        refine if_congr ?_ rfl rfl
        rw [mem_accepting (by dsimp [W_sim]; omega), hswap0, hout_val]
        simp [hpatX_mem]
      rw [hacc_eq]
      exact ⟨fun hxL ↦ by simp [hxL]; norm_num, fun hxL ↦ by simp [hxL]⟩
  -- Step 6: Build the single uniform verifier `V : DensityQuadForm.UniformVerifierFamily`
  -- simulating `(W_sim n, S n)` via `gridGates (W_sim n)` and `catalystQubit`.
  let G (n : ℕ) : ℕ := gridSize (W_sim n)
  let witLen (n : ℕ) : ℕ :=
    if n = 0 then 1 else 9 * S n + S n * G n + 2
  let totWidth (n : ℕ) : ℕ := n + witLen n
  let ctrlWire (n s j : ℕ) : ℕ := W_sim n + s * G n + j
  let andW (n : ℕ) : ℕ := W_sim n + S n * G n
  let catW (n : ℕ) : ℕ := W_sim n + S n * G n + 1
  let simGates (n : ℕ) : List GateCode :=
    if n = 0 then []
    else
      (List.range (S n)).flatMap fun s ↦
        (gridGates (W_sim n)).flatMap fun p ↦
          controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1
  have hId_poly : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ n) :=
    computableInPolyTime_id unaryUnit
  have hWsim_poly : ComputableInPolyTime unaryUnit unaryUnit W_sim :=
    padd (padd hId_poly (pmul (pconst 6) hS_poly)) (pmul (pconst 3) hS_poly)
  have hG_poly : ComputableInPolyTime unaryUnit unaryUnit G :=
    padd (padd (pmul (pconst 2) hWsim_poly) (pmul hWsim_poly hWsim_poly))
      (pmul (pmul hWsim_poly hWsim_poly) hWsim_poly)
  have hwitLen_u : ComputableInPolyTime unaryUnit unaryUnit witLen :=
    (ComputableInPolyTime.ite (peq hId_poly (pconst 0)) (pconst 1)
      (padd (padd (pmul (pconst 9) hS_poly) (pmul hS_poly hG_poly)) (pconst 2))).of_eq fun n ↦ by
      dsimp [witLen]; simp
  have hwitLen_poly : MultiTapePolyTime witLen encUnary encUnary :=
    (instHasCslibEncodingUnary.of_cslib.comp hwitLen_u).comp instHasCslibEncodingUnary.to_cslib
  have htotWidth_poly : MultiTapePolyTime totWidth encUnary encUnary :=
    (instHasCslibEncodingUnary.of_cslib.comp (padd hId_poly hwitLen_u)).comp
      instHasCslibEncodingUnary.to_cslib
  have hsimGates_poly : MultiTapePolyTime simGates encUnary DensityQuadForm.encGateList :=
    multiTapePolyTime_simGates hS_poly
  have hsimGates_wf (n : ℕ) : ∀ g ∈ simGates n, WellFormed (totWidth n) g := by
    by_cases hn0 : n = 0
    · simp [simGates, hn0]
    · intro c hc
      simp only [simGates, hn0, ↓reduceIte, List.mem_flatMap, List.mem_range] at hc
      obtain ⟨s, hs, ⟨g, j⟩, hgj, hc⟩ := hc
      obtain ⟨hg_wf, hj_lt, -⟩ := mem_gridGates_spec hgj
      have hctrl_ge : W_sim n ≤ ctrlWire n s j := by dsimp [ctrlWire]; omega
      have hctrl_lt : ctrlWire n s j < andW n := by
        dsimp [ctrlWire, andW, G] at *
        have : s * gridSize (W_sim n) + j < S n * gridSize (W_sim n) := by
          calc
            s * gridSize (W_sim n) + j
              < s * gridSize (W_sim n) + gridSize (W_sim n) := by omega
            _ = (s + 1) * gridSize (W_sim n) := by ring
            _ ≤ S n * gridSize (W_sim n) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
        omega
      have hand_lt : andW n < catW n := by dsimp [andW, catW]; omega
      have hcat_lt : catW n < totWidth n := by
        dsimp [catW, totWidth, witLen, W_sim]; simp [hn0]; omega
      exact wellFormed_C_iff_W.mp (wellFormed_controlledGateCodes hctrl_ge hctrl_lt hand_lt hcat_lt
        (wellFormed_C_iff_W.mpr hg_wf) c hc)
  let V : DensityQuadForm.UniformVerifierFamily :=
    { width := totWidth, gates := simGates, computableInPolyTime_width := htotWidth_poly,
      computableInPolyTime_gates := hsimGates_poly, le_width := fun n ↦ Nat.le_add_right n _,
      width_pos := fun n ↦ by dsimp [totWidth, witLen]; split_ifs <;> omega,
      wellFormed := fun n g hg ↦ wellFormed_D_iff_W.mpr (hsimGates_wf n g hg),
      witnessLength := witLen, computableInPolyTime_witnessLength := hwitLen_poly,
      add_witnessLength_le := fun _ ↦ le_rfl }
  let adviceV (n : ℕ) : Qubits (witLen n) :=
    if hn0 : n = 0 then ket (fun _ ↦ decide ([] ∈ L))
    else
      let hpos : 0 < n := Nat.pos_of_ne_zero hn0
      let gs' := Classical.choose (hex_all_pos n hpos)
      let ψ' := Classical.choose (Classical.choose_spec (hex_all_pos n hpos))
      let ctrlBit (s j : ℕ) : Bool :=
        if hs : s < gs'.length then decide (gateIdx (W_sim n) gs'[s] = j) else false
      let witStr (z : Fin (6 * S n) → Bool) (bCat : Fin 1 → Bool) : Fin (witLen n) → Bool :=
        fun q ↦ if h1 : q.val < 6 * S n then z ⟨q.val, h1⟩
          else if q.val < 9 * S n then false
          else if q.val < 9 * S n + S n * G n then
            ctrlBit ((q.val - 9 * S n) / G n) ((q.val - 9 * S n) % G n)
          else if q.val = 9 * S n + S n * G n then false else bCat 0
      ∑ bCat : Fin 1 → Bool, catalystQubit.ofLp bCat •
        ∑ z : Fin (6 * S n) → Bool, ψ'.ofLp z • ket (witStr z bCat)
  have hadviceV_norm (n : ℕ) : ‖adviceV n‖ = 1 := by
    dsimp [adviceV]; split_ifs with hn0
    · exact norm_ket _
    · set hpos : 0 < n := Nat.pos_of_ne_zero hn0
      set gs' := Classical.choose (hex_all_pos n hpos)
      set ψ' := Classical.choose (Classical.choose_spec (hex_all_pos n hpos))
      have hψ'_norm : ‖ψ'‖ = 1 :=
        (Classical.choose_spec (Classical.choose_spec (hex_all_pos n hpos))).2.2.1
      have hwit_len_eq : witLen n = 9 * S n + S n * G n + 2 := by simp [witLen, hn0]
      let ctrlBit (s j : ℕ) : Bool :=
        if hs : s < gs'.length then decide (gateIdx (W_sim n) gs'[s] = j) else false
      let witStr (z : Fin (6 * S n) → Bool) (bCat : Fin 1 → Bool) : Fin (witLen n) → Bool :=
        fun q ↦ if h1 : q.val < 6 * S n then z ⟨q.val, h1⟩
          else if q.val < 9 * S n then false
          else if q.val < 9 * S n + S n * G n then
            ctrlBit ((q.val - 9 * S n) / G n) ((q.val - 9 * S n) % G n)
          else if q.val = 9 * S n + S n * G n then false else bCat 0
      have hwitStr_inj {z₁ z₂ : Fin (6 * S n) → Bool} {b₁ b₂ : Fin 1 → Bool}
          (heq : witStr z₁ b₁ = witStr z₂ b₂) : z₁ = z₂ ∧ b₁ = b₂ := by
        refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
        · have := congrFun heq ⟨i.val, by omega⟩; simpa [witStr, i.isLt] using this
        · fin_cases i; have := congrFun heq ⟨9 * S n + S n * G n + 1, by omega⟩
          simpa [witStr, show ¬ (9 * S n + S n * G n + 1 < 6 * S n) by omega,
            show ¬ (9 * S n + S n * G n + 1 < 9 * S n) by omega,
            show ¬ (9 * S n + S n * G n + 1 < 9 * S n + S n * G n) by omega] using this
      let flatVec := ∑ p : (Fin (6 * S n) → Bool) × (Fin 1 → Bool),
        (catalystQubit.ofLp p.2 * ψ'.ofLp p.1) • ket (witStr p.1 p.2)
      have heq_flat : (∑ bCat : Fin 1 → Bool, catalystQubit.ofLp bCat •
            ∑ z : Fin (6 * S n) → Bool, ψ'.ofLp z • ket (witStr z bCat)) = flatVec := by
        dsimp [flatVec]; rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun bCat _ ↦ ?_
        rw [smul_sum]; exact sum_congr rfl fun z _ ↦ smul_smul _ _ _
      rw [heq_flat, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        ← @inner_self_eq_norm_sq ℂ]
      have horth : Orthonormal ℂ (fun p : (Fin (6 * S n) → Bool) × (Fin 1 → Bool) ↦
          ket (witStr p.1 p.2)) := by
        refine ⟨fun p ↦ norm_ket _, fun p₁ p₂ hne ↦ ?_⟩
        dsimp only; rw [PiLp.inner_apply]; refine sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y = witStr p₁.1 p₁.2
        · subst hy
          have hne_str : witStr p₁.1 p₁.2 ≠ witStr p₂.1 p₂.2 := fun h ↦
            hne (Prod.ext (hwitStr_inj h).1 (hwitStr_inj h).2)
          simp [ket_apply, hne_str]
        · simp [ket_apply, hy]
      dsimp only [flatVec]; rw [Orthonormal.inner_sum horth]
      have hre (c : ℂ) : RCLike.re ((starRingEnd ℂ) c * c) = ‖c‖ ^ 2 := by
        rw [RCLike.conj_mul]; norm_cast
      simp only [map_sum, hre]; rw [Fintype.sum_prod_type_right]
      calc ∑ bCat : Fin 1 → Bool, ∑ z : Fin (6 * S n) → Bool,
            ‖catalystQubit.ofLp bCat * ψ'.ofLp z‖ ^ 2
          = (∑ bCat : Fin 1 → Bool, ‖catalystQubit.ofLp bCat‖ ^ 2) *
              (∑ z : Fin (6 * S n) → Bool, ‖ψ'.ofLp z‖ ^ 2) := by
            rw [sum_mul]; refine sum_congr rfl fun bCat _ ↦ ?_
            rw [mul_sum]; exact sum_congr rfl fun z _ ↦ by rw [norm_mul, mul_pow]
        _ = ‖catalystQubit‖ ^ 2 * ‖ψ'‖ ^ 2 := by
            rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
        _ = 1 := by rw [norm_catalystQubit, hψ'_norm]; norm_num
  refine ⟨V, adviceV, hadviceV_norm, fun x ↦ ?_⟩
  by_cases hx0 : x.length = 0
  · obtain rfl : x = [] := List.length_eq_zero_iff.mp hx0
    have hprob0 : V.acceptProb [] (adviceV 0) = if [] ∈ L then 1 else 0 := by
      rw [verifierAcceptProb_eq_W]
      change measureProb (Circuit.eval (Circuit.ofCodes 1 [])
        (embedState (V.witnessQubits 0) (inputState 1 []) (ket (fun _ ↦ decide ([] ∈ L)))))
        (accepting 1) = _
      rw [Circuit.ofCodes_nil, Circuit.eval_nil, embedState_ket, measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (by omega)]
      have h0 : (⟨0, by omega⟩ : Fin 1) = (V.witnessQubits 0) 0 := Fin.ext rfl
      rw [h0, glue_apply_emb]; simp
    dsimp only [List.length_nil]
    rw [hprob0]
    exact ⟨fun h ↦ by simp [h]; norm_num, fun h ↦ by simp [h]⟩
  · -- Main case `n = x.length ≥ 1`:
    set n := x.length
    have hpos : 0 < n := Nat.pos_of_ne_zero hx0
    set gs' := Classical.choose (hex_all_pos n hpos)
    set ψ' := Classical.choose (Classical.choose_spec (hex_all_pos n hpos))
    obtain ⟨hgs'_len, hgs'_wf, hψ'_norm, hgs'_bounds⟩ :=
      Classical.choose_spec (Classical.choose_spec (hex_all_pos n hpos))
    -- Show `V.acceptProb x (adviceV n) = rawVerifierAcceptProb (W_sim n) (6 * S n) _ gs' x ψ'`.
    suffices hsim_eq :
        V.acceptProb x (adviceV n) =
          rawVerifierAcceptProb (W_sim n) (6 * S n)
            (Nat.le_add_right (n + 6 * S n) (3 * S n)) gs' x ψ' by
      rw [hsim_eq]
      exact hgs'_bounds x rfl
    have hwit_eq : witLen n = 9 * S n + S n * G n + 2 := by simp [witLen, hx0]
    have htot_eq : totWidth n = W_sim n + S n * G n + 2 := by
      dsimp [totWidth, W_sim]; rw [hwit_eq]; ring
    let ctrlBit (s j : ℕ) : Bool :=
      if hs : s < gs'.length then decide (gateIdx (W_sim n) gs'[s] = j) else false
    let auxBase : Fin (totWidth n) → Bool :=
      fun q ↦
        if q.val < W_sim n then false
        else if q.val < W_sim n + S n * G n then
          let off := q.val - W_sim n
          ctrlBit (off / G n) (off % G n)
        else false
    have hcat_lt : catW n < totWidth n := by rw [htot_eq]; dsimp [catW]; omega
    let eSim : Fin (W_sim n) ↪ Fin (totWidth n) := blockEmb 0 (by rw [htot_eq]; omega)
    let eCat : Fin 1 ↪ Fin (totWidth n) := ⟨![⟨catW n, hcat_lt⟩], fun i j _ ↦ Subsingleton.elim i j⟩
    let lift (φ : Qubits (W_sim n)) : Qubits (totWidth n) :=
      ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • embedState eSim (glue eCat b auxBase) φ
    let initSim : Qubits (W_sim n) :=
      embedState (blockEmb n (Nat.le_add_right (n + 6 * S n) (3 * S n))) (inputState (W_sim n) x) ψ'
    -- Verify initial state equals `lift initSim`!
    have hinit_lift :
        embedState (V.witnessQubits n) (inputState (totWidth n) x) (adviceV n) = lift initSim := by
      dsimp [adviceV]
      rw [dite_eq_right hx0]
      dsimp [lift, initSim]
      rw [map_sum]
      refine sum_congr rfl fun bCat _ ↦ ?_
      rw [map_smul]
      congr 1
      conv_rhs => rw [← sum_smul_ket ψ']
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      congr 2; funext q
      by_cases hq1 : q.val < n
      · have hsub : q = eSim ⟨q.val, by dsimp [W_sim]; omega⟩ := Fin.ext (by simp [eSim])
        conv_rhs => rw [hsub, glue_apply_emb]
        rw [glue_of_not _ _ _ (fun j hj ↦ by
            have := congrArg Fin.val hj
            rw [DensityQuadForm.witnessQubits_apply_val] at this; omega),
          glue_of_not _ _ _ (fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + 6 * S n
        · have hsub1 : q = V.witnessQubits n ⟨q.val - n, by dsimp [V]; rw [hwit_eq]; omega⟩ :=
            Fin.ext (by rw [DensityQuadForm.witnessQubits_apply_val]; dsimp only; omega)
          have hsub2 : q = eSim ⟨q.val, by dsimp [W_sim]; omega⟩ := Fin.ext (by simp [eSim])
          have hsub3 : (⟨q.val, by dsimp [W_sim]; omega⟩ : Fin (W_sim n)) =
              blockEmb n (Nat.le_add_right (n + 6 * S n) (3 * S n)) ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp; omega)
          conv_lhs => rw [hsub1, glue_apply_emb]
          conv_rhs => rw [hsub2, glue_apply_emb, hsub3, glue_apply_emb]
          simp [show q.val - n < 6 * S n by omega]
        · by_cases hq3 : q.val < W_sim n
          · have hsub1 : q = V.witnessQubits n
                ⟨q.val - n, by dsimp [V]; dsimp [W_sim] at hq3; rw [hwit_eq]; omega⟩ :=
              Fin.ext (by rw [DensityQuadForm.witnessQubits_apply_val]; dsimp only; omega)
            have hsub2 : q = eSim ⟨q.val, hq3⟩ := Fin.ext (by simp [eSim])
            conv_lhs => rw [hsub1, glue_apply_emb]
            conv_rhs => rw [hsub2, glue_apply_emb]
            rw [glue_of_not _ _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp at this; have := j.isLt; omega)]
            simp [show ¬ (q.val - n < 6 * S n) by omega,
              show q.val - n < 9 * S n by dsimp [W_sim] at hq3; omega,
              inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega)]
          · rw [glue_of_not eSim _ _ (fun j hj ↦ by
              have := congrArg Fin.val hj; simp [eSim] at this; have := j.isLt; omega)]
            have hsub1 : q = V.witnessQubits n ⟨q.val - n, by
                have := q.isLt; dsimp [V, totWidth] at this ⊢; omega⟩ :=
              Fin.ext (by rw [DensityQuadForm.witnessQubits_apply_val]; dsimp only; omega)
            conv_lhs => rw [hsub1, glue_apply_emb]
            by_cases hq_cat : q = ⟨catW n, hcat_lt⟩
            · have hq_val : q.val = catW n := congrArg Fin.val hq_cat
              conv_rhs =>
                rw [show (q : Fin (totWidth n)) = eCat 0 from hq_cat, glue_apply_emb]
              simp only [hq_val]
              dsimp [catW, W_sim]
              simp [show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n < 6 * S n) by omega,
                show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n < 9 * S n) by omega,
                show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n < 9 * S n + S n * G n) by omega,
                show ¬ (n + 6 * S n + 3 * S n + S n * G n + 1 - n = 9 * S n + S n * G n) by omega]
            · rw [glue_of_not eCat _ _ (fun j hj ↦ by
                rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
              dsimp only [auxBase]
              simp only [show ¬ ((q : Fin (totWidth n)).val < W_sim n) from hq3, ↓reduceIte]
              by_cases hq4 : q.val < W_sim n + S n * G n
              · simp [ctrlBit, gs',
                  show (q : Fin (totWidth n)).val < W_sim n + S n * G n from hq4,
                  show ¬ (q.val - n < 6 * S n) by omega,
                  show ¬ (q.val - n < 9 * S n) by dsimp [W_sim] at hq3; omega,
                  show q.val - n < 9 * S n + S n * G n by dsimp [W_sim] at hq4; omega,
                  show q.val - n - 9 * S n = q.val - W_sim n by dsimp [W_sim]; omega]
              · simp only [show ¬ ((q : Fin (totWidth n)).val < W_sim n + S n * G n) from hq4,
                  ↓reduceIte]
                have hq_and : q.val - n = 9 * S n + S n * G n := by
                  have hlt_tot : q.val < totWidth n := q.isLt
                  rw [htot_eq] at hlt_tot
                  have hne_cat : q.val ≠ catW n := fun h ↦ hq_cat (Fin.ext h)
                  dsimp [catW, W_sim] at hne_cat hlt_tot hq4
                  omega
                simp [hq_and,
                  show ¬ (9 * S n + S n * G n < 6 * S n) by omega,
                  show ¬ (9 * S n + S n * G n < 9 * S n) by omega]
    -- Induct slot-by-slot using `eval_controlledGateCodes`!
    have hand_zero : auxBase ⟨andW n, by rw [htot_eq]; dsimp [andW]; omega⟩ = false := by
      dsimp [auxBase, andW]
      simp [show ¬ (W_sim n + S n * G n < W_sim n) by omega]
    have hG_pos : 0 < G n := by dsimp [G, gridSize, W_sim]; omega
    have hctrl_aux (s j : ℕ) (hs : s < S n) (hj : j < G n) :
        auxBase ⟨ctrlWire n s j, by
          rw [htot_eq]; dsimp [ctrlWire]
          have : s * G n + j < S n * G n := by
            calc s * G n + j < s * G n + G n := by omega
              _ = (s + 1) * G n := by ring
              _ ≤ S n * G n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
          omega⟩ = ctrlBit s j := by
      have hlt_prod : s * G n + j < S n * G n := by
        calc s * G n + j < s * G n + G n := by omega
          _ = (s + 1) * G n := by ring
          _ ≤ S n * G n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
      dsimp [auxBase, ctrlWire]
      simp only [show ¬ (W_sim n + s * G n + j < W_sim n) by omega,
        show W_sim n + s * G n + j < W_sim n + S n * G n by omega, ↓reduceIte]
      have hsub : W_sim n + s * G n + j - W_sim n = s * G n + j := by omega
      rw [hsub]
      have hdiv : (s * G n + j) / G n = s := by
        rw [mul_comm s (G n), Nat.mul_add_div hG_pos, Nat.div_eq_zero_iff.mpr (Or.inr hj), add_zero]
      have hmod : (s * G n + j) % G n = j := by
        rw [mul_comm s (G n), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod]
    have hslot_eval (s : ℕ) (hs : s < S n) (φ : Qubits (W_sim n)) :
        Circuit.eval
          (Circuit.ofCodes (totWidth n)
            ((gridGates (W_sim n)).flatMap fun p ↦
              controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
          (lift φ) =
        if hs_gs : s < gs'.length then
          lift (Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ)
        else lift φ := by
      have hfold : ∀ (L : List (GateCode × ℕ)) (φ' : Qubits (W_sim n)),
          (∀ p ∈ L, WellFormed (W_sim n) p.1 ∧ p.2 < G n) →
          (L.map Prod.snd).Nodup →
          (∀ (hs_gs : s < gs'.length), ∀ p ∈ L, p.2 = gateIdx (W_sim n) gs'[s] → p.1 = gs'[s]) →
          Circuit.eval (Circuit.ofCodes (totWidth n)
              (L.flatMap fun p ↦ controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
            (lift φ') =
          if hs_gs : s < gs'.length then
            if (gs'[s], gateIdx (W_sim n) gs'[s]) ∈ L then
              lift (Circuit.eval (Circuit.ofCodes (W_sim n) [gs'[s]]) φ')
            else lift φ'
          else lift φ' := by
        intro L; induction L with
        | nil => intro φ' _ _ _; simp [Circuit.ofCodes_nil, Circuit.eval_nil]
        | cons p rest ih =>
          intro φ' hspec hnd huniq
          obtain ⟨hg_wf, hj_lt⟩ := hspec p List.mem_cons_self
          have hrest_spec : ∀ q ∈ rest, WellFormed (W_sim n) q.1 ∧ q.2 < G n :=
            fun q hq ↦ hspec q (List.mem_cons_of_mem _ hq)
          obtain ⟨hnot_in, hrest_nd⟩ := List.nodup_cons.mp hnd
          have hrest_uniq : ∀ (hs_gs : s < gs'.length), ∀ q ∈ rest,
              q.2 = gateIdx (W_sim n) gs'[s] → q.1 = gs'[s] :=
            fun hs_gs q hq ↦ huniq hs_gs q (List.mem_cons_of_mem _ hq)
          have hctrl_ge : W_sim n ≤ ctrlWire n s p.2 := by dsimp [ctrlWire]; omega
          have hctrl_lt : ctrlWire n s p.2 < andW n := by
            dsimp [ctrlWire, andW]
            have : s * G n + p.2 < S n * G n := by
              calc s * G n + p.2 < s * G n + G n := by omega
                _ = (s + 1) * G n := by ring
                _ ≤ S n * G n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
            omega
          have hand_lt : andW n < catW n := by dsimp [andW, catW]; omega
          rw [List.flatMap_cons, Circuit.ofCodes_append, Circuit.eval_append,
            eval_controlledGateCodes_W hctrl_ge hctrl_lt hand_lt hcat_lt hg_wf auxBase hand_zero,
            hctrl_aux s p.2 hs hj_lt]
          by_cases hs_gs : s < gs'.length
          · have hcb : ctrlBit s p.2 = decide (gateIdx (W_sim n) gs'[s] = p.2) :=
              dite_eq_left hs_gs
            rw [hcb, dite_eq_left hs_gs]
            by_cases hidx : gateIdx (W_sim n) gs'[s] = p.2
            · have hp1 : p.1 = gs'[s] := huniq hs_gs p List.mem_cons_self hidx.symm
              have hpeq : (gs'[s], gateIdx (W_sim n) gs'[s]) = p := Prod.ext hp1.symm hidx
              have hnot_rest : (gs'[s], gateIdx (W_sim n) gs'[s]) ∉ rest := fun hm ↦
                hnot_in (hidx ▸ List.mem_map_of_mem (f := Prod.snd) hm)
              simp only [hidx, decide_true, ↓reduceIte, hp1]
              rw [ih _ hrest_spec hrest_nd hrest_uniq, dite_eq_left hs_gs, ite_eq_right hnot_rest,
                ite_eq_left (hpeq ▸ List.mem_cons_self)]
            · simp only [hidx, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [ih _ hrest_spec hrest_nd hrest_uniq, dite_eq_left hs_gs]
              have hne_p : (gs'[s], gateIdx (W_sim n) gs'[s]) ≠ p := fun h ↦
                hidx (congrArg Prod.snd h)
              simp [hne_p]
          · have hcb : ctrlBit s p.2 = false := dite_eq_right hs_gs
            rw [hcb, dite_eq_right hs_gs]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih _ hrest_spec hrest_nd hrest_uniq, dite_eq_right hs_gs]
      have huniq_grid : ∀ (hs_gs : s < gs'.length), ∀ p ∈ gridGates (W_sim n),
          p.2 = gateIdx (W_sim n) gs'[s] → p.1 = gs'[s] := fun hs_gs p hp heq ↦
        congrArg Prod.fst (eq_of_nodup_map_snd (nodup_map_snd_gridGates (W_sim n)) hp
          (gateIdx_mem_gridGates (hgs'_wf _ (List.getElem_mem hs_gs))) heq)
      rw [hfold (gridGates (W_sim n)) φ
        (fun p hp ↦ ⟨(mem_gridGates_spec hp).1, (mem_gridGates_spec hp).2.1⟩)
        (nodup_map_snd_gridGates (W_sim n)) huniq_grid]
      by_cases hs_gs : s < gs'.length
      · rw [dite_eq_left hs_gs, dite_eq_left hs_gs,
          ite_eq_left (gateIdx_mem_gridGates (hgs'_wf _ (List.getElem_mem hs_gs)))]
      · rw [dite_eq_right hs_gs, dite_eq_right hs_gs]
    have hall_slots : ∀ (r : ℕ) (hr : r ≤ S n),
        Circuit.eval
          (Circuit.ofCodes (totWidth n)
            ((List.range r).flatMap fun s ↦
              (gridGates (W_sim n)).flatMap fun p ↦
                controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1))
          (lift initSim) =
        lift (Circuit.eval (Circuit.ofCodes (W_sim n) (gs'.take r)) initSim) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Circuit.ofCodes_append, Circuit.eval_append, ih (Nat.le_of_succ_le hr),
          hslot_eval r (Nat.lt_of_succ_le hr)]
        by_cases hr_gs : r < gs'.length
        · rw [dite_eq_left hr_gs, List.take_add_one, List.getElem?_eq_getElem hr_gs,
            Option.toList_some, Circuit.ofCodes_append, Circuit.eval_append]
        · rw [dite_eq_right hr_gs, List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)]
    have hx_ne0 : x.length ≠ 0 := hx0
    rw [verifierAcceptProb_eq_W]; dsimp only [V]; rw [hinit_lift]; dsimp [simGates]
    simp only [hx_ne0, ↓reduceIte]
    change measureProb (Circuit.eval (Circuit.ofCodes (totWidth n) ((List.range (S n)).flatMap
      fun s ↦ (gridGates (W_sim n)).flatMap fun p ↦
        controlledGateCodes (ctrlWire n s p.2) (andW n) (catW n) p.1)) (lift initSim))
      (accepting (totWidth n)) = _
    rw [hall_slots (S n) le_rfl, List.take_of_length_le hgs'_len]
    set Φ := Circuit.eval (Circuit.ofCodes (W_sim n) gs') initSim; dsimp [lift]
    have hdisj_cat {b₁ b₂ : Fin 1 → Bool} {Y : Fin (totWidth n) → Bool}
        (ha1 : AgreeOff eSim Y (glue eCat b₁ auxBase))
        (ha2 : AgreeOff eSim Y (glue eCat b₂ auxBase)) : b₁ = b₂ := by
      funext i; fin_cases i
      have hcat_off : ∀ j : Fin (W_sim n), eSim j ≠ ⟨catW n, hcat_lt⟩ := fun j hj ↦ by
        have := congrArg Fin.val hj; simp [eSim, catW] at this; have := j.isLt; omega
      have heq := (ha1 ⟨catW n, hcat_lt⟩ hcat_off).symm.trans (ha2 ⟨catW n, hcat_lt⟩ hcat_off)
      rw [show (⟨catW n, hcat_lt⟩ : Fin (totWidth n)) = eCat 0 from rfl,
        glue_apply_emb, glue_apply_emb] at heq; exact heq
    rw [measureProb]
    have hpoint (Y : Fin (totWidth n) → Bool) :
        ‖(∑ b : Fin 1 → Bool,
            catalystQubit.ofLp b • embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 =
          ∑ b : Fin 1 → Bool, ‖catalystQubit.ofLp b‖ ^ 2 *
            ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 := by
      by_cases hex : ∃ b₀, AgreeOff eSim Y (glue eCat b₀ auxBase)
      · obtain ⟨b₀, hb₀⟩ := hex
        rw [WithLp.ofLp_sum, Finset.sum_apply,
          sum_eq_single b₀ (fun b _ hne ↦ by
            rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
            simp [show ¬ AgreeOff eSim Y (glue eCat b auxBase) from fun ha ↦
              hne (hdisj_cat ha hb₀)]) (by simp),
          sum_eq_single b₀ (fun b _ hne ↦ by
            rw [embedState_apply]
            simp [show ¬ AgreeOff eSim Y (glue eCat b auxBase) from fun ha ↦
              hne (hdisj_cat ha hb₀)]) (by simp),
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      · push Not at hex
        rw [WithLp.ofLp_sum, Finset.sum_apply,
          sum_eq_zero (fun b _ ↦ by
            rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]; simp [hex b]),
          sum_eq_zero (fun b _ ↦ by rw [embedState_apply]; simp [hex b]), norm_zero, sq, mul_zero]
    simp_rw [hpoint]; rw [sum_comm]
    have hinner (b : Fin 1 → Bool) :
        (∑ Y ∈ accepting (totWidth n), ‖catalystQubit.ofLp b‖ ^ 2 *
          ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2) =
          ‖catalystQubit.ofLp b‖ ^ 2 * measureProb Φ (accepting (W_sim n)) := by
      rw [← mul_sum]; congr 1
      have hsum_acc : (∑ Y ∈ accepting (totWidth n),
          ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2) =
          ∑ Y : Fin (totWidth n) → Bool, if Y ∈ accepting (totWidth n) then
            ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 else 0 := by simp
      rw [hsum_acc]
      have hterm (Y : Fin (totWidth n) → Bool) :
          (if Y ∈ accepting (totWidth n) then
            ‖(embedState eSim (glue eCat b auxBase) Φ).ofLp Y‖ ^ 2 else 0) =
          if AgreeOff eSim Y (glue eCat b auxBase) then
            (if (Y ∘ eSim) ∈ accepting (W_sim n) then ‖Φ.ofLp (Y ∘ eSim)‖ ^ 2 else 0) else 0 := by
        rw [embedState_apply]
        by_cases ha : AgreeOff eSim Y (glue eCat b auxBase)
        · have hacc_iff : Y ∈ accepting (totWidth n) ↔ (Y ∘ eSim) ∈ accepting (W_sim n) := by
            rw [mem_accepting (by rw [htot_eq]; dsimp [W_sim]; omega),
              mem_accepting (by dsimp [W_sim]; omega)]; rfl
          simp [ha, hacc_iff]
        · by_cases hY : Y ∈ accepting (totWidth n) <;> simp [hY, ha]
      simp_rw [hterm]; rw [sum_agreeOff eSim (glue eCat b auxBase)]; simp [glue_comp, measureProb]
    simp_rw [hinner, ← sum_mul, ← EuclideanSpace.norm_sq_eq, norm_catalystQubit, one_pow, one_mul]
    rw [← norm_restrictOutcomes_sq, norm_restrictOutcomes_sq_eq_rawVerifierAcceptProb]

/-- Fixed-polynomial quantum circuits with quantum advice belong to `BQPQPoly`. -/
theorem QuantumAdviceSIZE_pow_subset_BQPQPoly (k : ℕ) :
    QuantumAdviceSIZE (fun n ↦ n ^ k) ⊆ BQPQPoly :=
  (QuantumAdviceSIZE_subset_QuantumAdviceSIZEEventually _).trans
    (QuantumAdviceSIZEEventually_pow_subset_BQPQPoly k)

-- Non-vacuity check: `{x | x.headD false = true}` belongs to `QuantumSIZE (fun _ ↦ 0) ∩ BQPQPoly`.
example : ∃ L : Set (List Bool),
    L.Nonempty ∧ Lᶜ.Nonempty ∧ L ∈ QuantumSIZE (fun _ ↦ 0) ∧ L ∈ BQPQPoly := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hQS : L ∈ QuantumSIZE (fun _ ↦ 0) := by
    refine ⟨fun n ↦ n + 1, fun _ ↦ [], fun n ↦ ⟨Nat.le_succ n, Nat.succ_pos n, by simp, by simp⟩,
      fun x ↦ ?_⟩
    have hp : codeAcceptProb (x.length + 1) [] x = if x.headD false = true then 1 else 0 := by
      rw [codeAcceptProb, Circuit.run, Circuit.ofCodes_nil, Circuit.eval_nil, measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos _)]; rcases x with _ | ⟨b, xs⟩ <;> rfl
    rw [hp]
    exact ⟨fun hx ↦ by simp [L] at hx; simp [hx]; norm_num, fun hx ↦ by simp [L] at hx; simp [hx]⟩
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hQS,
    QuantumAdviceSIZE_pow_subset_BQPQPoly 0 (QuantumSIZE_subset_QuantumAdviceSIZE _ (by
      obtain ⟨W, gs, hwf, hL⟩ := hQS
      exact ⟨W, gs, fun n ↦ ⟨(hwf n).1, (hwf n).2.1, (hwf n).2.2.1,
        (hwf n).2.2.2.trans (by simp)⟩, hL⟩))⟩

end PaperLib.Computability.Quantum
