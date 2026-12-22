/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Data.Multiset.DershowitzManna

import PaperLib.Logic.Intuitionistic.Disjunction

/-!
# Dyckhoff's Contraction-Free Sequent Calculus `G4ip`

Dyckhoff's contraction-free sequent calculus `IntFormula.G4ip` for intuitionistic propositional
logic over multiset contexts `Γ : Multiset (IntFormula P)`, together with Dyckhoff's formula weight
`IntFormula.g4Weight`, the Dershowitz–Manna well-founded ordering `IntFormula.G4OptionLT` on
`(Γ, Option C)` pairs, left-reducibility classification (`IntFormula.LeftRedex`,
`IntFormula.IsG4Irreducible`, `IntFormula.classifyG4Context`), Hilbert soundness
(`IntFormula.G4ip.intProvable`), Kripke countermodel construction for unprovable sequents via
`Order.AczelCone`, equivalence with `IntProvable` (`IntFormula.g4ip_iff_intProvable`), finite list
conjunctions/disjunctions, and multiset-context cut rules.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `IntFormula.g4Weight`: Dyckhoff's formula weight (`w ≥ 2`, `w (A ∧ B) = w A + w B + 2`,
  `w (A ∨ B) = w (A → B) = w A + w B + 1`).
* `IntFormula.g4OptionMeasure`, `IntFormula.G4OptionLT`: Dershowitz–Manna multiset measure and
  strict ordering on `(Γ, Option C)` pairs.
* `IntFormula.G4ip`: Dyckhoff's contraction-free intuitionistic sequent calculus.
* `IntFormula.multisetTheory`: underlying formula set `{φ | φ ∈ Γ}` of a multiset context `Γ`.
* `IntFormula.LeftRedex`, `IntFormula.IsG4Irreducible`, `IntFormula.classifyG4Context`:
  invertible left-redex witnesses and left-irreducibility classification of multiset contexts.
* `IntFormula.conjList`, `IntFormula.disjList`: finite conjunction and disjunction of formula
  lists.

## Main results

* `IntFormula.two_le_g4Weight`, `IntFormula.g4OptionLT_wf`: lower bound on Dyckhoff's weight and
  well-foundedness of `IntFormula.G4OptionLT`.
* `IntFormula.G4ip.intProvable`, `IntFormula.G4ip.of_intProvable`,
  `IntFormula.g4ip_iff_intProvable`, `IntFormula.G4ip.transfer`: soundness, Kripke completeness,
  equivalence with `IntProvable`, and admissible context cut for `G4ip`.
* `IntFormula.isG4Irreducible_of_classifyG4Context_eq_none`: irreducibility characterization from
  `IntFormula.classifyG4Context`.

## References

* R. Dyckhoff, *Contraction-free sequent calculi for intuitionistic logic*, J. Symbolic Logic 57
  (1992), 795–807, `doi:10.2307/2275431`.
* J. Hudelmaier, *Bounds for cut elimination in intuitionistic propositional logic*, Arch. Math.
  Logic 31 (1992), 331–353, `doi:10.1007/bf01627506`.
* R. Dyckhoff and S. Negri, *Proof analysis in intermediate logics*, Arch. Math. Logic 51 (2012),
  71–92, `doi:10.1007/s00153-011-0254-7`.
* Hugo Férée and Sam van Gool, *Formalizing and Computing Propositional Quantifiers*, CPP 2023,
  doi:10.1145/3573105.3575668 (Rocq mechanization: https://github.com/hferee/rocq-pil).
* Hugo Férée, Iris van der Giessen, Sam van Gool, and Ian Shillito, *Mechanised Uniform
  Interpolation for Modal Logics K, GL, and iSL*, arXiv:2402.11894 (2024).
* Mojtaba Mojtahedi, Konstantinos Papafilippou, *Projectivity meets Uniform Post-Interpolant:
  Classical and Intuitionistic Logic*, arXiv:2403.19525 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u

namespace IntFormula

/-! ### Dyckhoff's Formula Weight and Dershowitz–Manna Ordering -/

section G4ipWeight
variable {P : Type u}

/-- Dyckhoff's formula weight assigning weight `2` to atoms and `⊥`, `w A + w B + 2` to
conjunctions `A ∧ B`, and `w A + w B + 1` to disjunctions `A ∨ B` and implications `A → B`, so
that every rule of `IntFormula.G4ip` strictly decreases the multiset weight in
`Multiset.IsDershowitzMannaLT`. -/
@[expose] def g4Weight : IntFormula P → ℕ
  | var _ => 2
  | bot => 2
  | and A B => g4Weight A + g4Weight B + 2
  | or A B => g4Weight A + g4Weight B + 1
  | imp A B => g4Weight A + g4Weight B + 1

@[simp, grind =] lemma g4Weight_var (p : P) : (var p).g4Weight = 2 := rfl

@[simp, grind =] lemma g4Weight_bot : (bot : IntFormula P).g4Weight = 2 := rfl

@[simp, grind =] lemma g4Weight_and (A B : IntFormula P) :
    (A.and B).g4Weight = A.g4Weight + B.g4Weight + 2 := rfl

@[simp, grind =] lemma g4Weight_or (A B : IntFormula P) :
    (A.or B).g4Weight = A.g4Weight + B.g4Weight + 1 := rfl

@[simp, grind =] lemma g4Weight_imp (A B : IntFormula P) :
    (A.imp B).g4Weight = A.g4Weight + B.g4Weight + 1 := rfl

/-- Every formula has `g4Weight` at least `2`. -/
theorem two_le_g4Weight (φ : IntFormula P) : 2 ≤ φ.g4Weight := by
  induction φ with
  | var _ | bot => exact le_rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp only [g4Weight]; omega

/-- Prepending an element preserves `Multiset.IsDershowitzMannaLT`. -/
theorem dm_cons_g4 {M N : Multiset ℕ} (k : ℕ) (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (k ::ₘ M) (k ::ₘ N) := by
  rcases h with ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
  exact ⟨k ::ₘ X, Y, Z, hZ, by rw [Multiset.cons_add], by rw [Multiset.cons_add], hYZ⟩

/-- Dropping an element strictly decreases a multiset in `Multiset.IsDershowitzMannaLT`. -/
theorem dm_head_drop_g4 (k : ℕ) (M : Multiset ℕ) :
    Multiset.IsDershowitzMannaLT M (k ::ₘ M) :=
  ⟨M, 0, {k}, Multiset.singleton_ne_zero k, (add_zero M).symm,
    by rw [add_comm, Multiset.singleton_add], fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩

/-- Replacing `φ ∈ Γ` by a multiset `Y` of strictly lighter formulas strictly decreases
`Γ.map g4Weight` in `Multiset.IsDershowitzMannaLT`. -/
theorem dm_replace_mem_g4 [DecidableEq P] {Γ Y : Multiset (IntFormula P)} {φ : IntFormula P}
    (hφ : φ ∈ Γ) (hY : ∀ y ∈ Y, y.g4Weight < φ.g4Weight) :
    Multiset.IsDershowitzMannaLT ((Y + Γ.erase φ).map g4Weight) (Γ.map g4Weight) := by
  refine ⟨(Γ.erase φ).map g4Weight, Y.map g4Weight, {φ.g4Weight},
    Multiset.singleton_ne_zero _, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, add_comm]
  · conv_lhs => rw [← Multiset.cons_erase hφ, Multiset.map_cons, ← Multiset.singleton_add,
      add_comm]
  · intro n hn
    rcases Multiset.mem_map.mp hn with ⟨y, hy, rfl⟩
    exact ⟨φ.g4Weight, Multiset.mem_singleton_self _, hY y hy⟩

/-- Replacing the head formula `C` of `C ::ₘ Γ` by a multiset `Y` of strictly lighter formulas
strictly decreases `(C ::ₘ Γ).map g4Weight` in `Multiset.IsDershowitzMannaLT`. -/
theorem dm_replace_head_g4 {Γ Y : Multiset (IntFormula P)} {C : IntFormula P}
    (hY : ∀ y ∈ Y, y.g4Weight < C.g4Weight) :
    Multiset.IsDershowitzMannaLT ((Y + Γ).map g4Weight) ((C ::ₘ Γ).map g4Weight) := by
  refine ⟨Γ.map g4Weight, Y.map g4Weight, {C.g4Weight}, Multiset.singleton_ne_zero _, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, add_comm]
  · rw [Multiset.map_cons, ← Multiset.singleton_add, add_comm]
  · intro n hn
    rcases Multiset.mem_map.mp hn with ⟨y, hy, rfl⟩
    exact ⟨C.g4Weight, Multiset.mem_singleton_self _, hY y hy⟩

/-- Dershowitz–Manna multiset weight for `(Γ, Option C)` pairs (`none` weights `Γ`; `some C`
weights `C ::ₘ Γ`). -/
@[expose] def g4OptionMeasure : Multiset (IntFormula P) × Option (IntFormula P) → Multiset ℕ
  | (Γ, none) => Γ.map g4Weight
  | (Γ, some C) => (C ::ₘ Γ).map g4Weight

@[simp, grind =] lemma g4OptionMeasure_none (Γ : Multiset (IntFormula P)) :
    g4OptionMeasure (Γ, none) = Γ.map g4Weight := rfl

@[simp, grind =] lemma g4OptionMeasure_some (Γ : Multiset (IntFormula P)) (C : IntFormula P) :
    g4OptionMeasure (Γ, some C) = (C ::ₘ Γ).map g4Weight := rfl

/-- Strict Dershowitz–Manna ordering on `(Γ, Option C)` pairs via `IntFormula.g4OptionMeasure`. -/
@[expose] def G4OptionLT (x y : Multiset (IntFormula P) × Option (IntFormula P)) : Prop :=
  Multiset.IsDershowitzMannaLT (g4OptionMeasure x) (g4OptionMeasure y)

/-- Definitional unfolding of `IntFormula.G4OptionLT`. -/
lemma g4OptionLT_def (x y : Multiset (IntFormula P) × Option (IntFormula P)) :
    G4OptionLT x y = Multiset.IsDershowitzMannaLT (g4OptionMeasure x) (g4OptionMeasure y) := rfl

@[simp, grind =] lemma g4OptionLT_iff {x y : Multiset (IntFormula P) × Option (IntFormula P)} :
    G4OptionLT x y ↔ Multiset.IsDershowitzMannaLT (g4OptionMeasure x) (g4OptionMeasure y) := Iff.rfl

/-- Well-foundedness of `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_wf : WellFounded (G4OptionLT (P := P)) :=
  InvImage.wf g4OptionMeasure Multiset.wellFounded_isDershowitzMannaLT

/-- `(Γ, none)` is strictly lighter than `(Γ, some C)` in `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_none_some (Γ : Multiset (IntFormula P)) (C : IntFormula P) :
    G4OptionLT (Γ, none) (Γ, some C) := by
  rw [g4OptionLT_iff, g4OptionMeasure_none, g4OptionMeasure_some, Multiset.map_cons]
  exact dm_head_drop_g4 C.g4Weight (Γ.map g4Weight)

/-- Replacing the succedent `C` in `(Γ, some C)` by strictly lighter formulas decreases
`IntFormula.G4OptionLT`. -/
theorem g4OptionLT_replace_head {Γ Y : Multiset (IntFormula P)} {C C' : IntFormula P}
    {Γ' : Multiset (IntFormula P)} (hY : ∀ y ∈ Y, y.g4Weight < C.g4Weight)
    (heq : Y + Γ = C' ::ₘ Γ') : G4OptionLT (Γ', some C') (Γ, some C) := by
  rw [g4OptionLT_iff, g4OptionMeasure_some, g4OptionMeasure_some, ← heq]
  exact dm_replace_head_g4 hY

/-- Right-conjunction first premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_and_left (Γ : Multiset (IntFormula P)) (C₁ C₂ : IntFormula P) :
    G4OptionLT (Γ, some C₁) (Γ, some (C₁.and C₂)) :=
  g4OptionLT_replace_head (Y := {C₁})
    (fun y hy ↦ by rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_and]; omega)
    (Multiset.singleton_add C₁ Γ)

/-- Right-conjunction second premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_and_right (Γ : Multiset (IntFormula P)) (C₁ C₂ : IntFormula P) :
    G4OptionLT (Γ, some C₂) (Γ, some (C₁.and C₂)) :=
  g4OptionLT_replace_head (Y := {C₂})
    (fun y hy ↦ by rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_and]; omega)
    (Multiset.singleton_add C₂ Γ)

/-- Right-disjunction first premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_or_left (Γ : Multiset (IntFormula P)) (C₁ C₂ : IntFormula P) :
    G4OptionLT (Γ, some C₁) (Γ, some (C₁.or C₂)) :=
  g4OptionLT_replace_head (Y := {C₁})
    (fun y hy ↦ by rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_or]; omega)
    (Multiset.singleton_add C₁ Γ)

/-- Right-disjunction second premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_or_right (Γ : Multiset (IntFormula P)) (C₁ C₂ : IntFormula P) :
    G4OptionLT (Γ, some C₂) (Γ, some (C₁.or C₂)) :=
  g4OptionLT_replace_head (Y := {C₂})
    (fun y hy ↦ by rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_or]; omega)
    (Multiset.singleton_add C₂ Γ)

/-- Right-implication premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_impR (Γ : Multiset (IntFormula P)) (C₁ C₂ : IntFormula P) :
    G4OptionLT (C₁ ::ₘ Γ, some C₂) (Γ, some (C₁.imp C₂)) :=
  g4OptionLT_replace_head (Y := {C₂, C₁})
    (fun y hy ↦ by
      have hy' : y = C₂ ∨ y = C₁ := by simpa using hy
      rcases hy' with rfl | rfl <;> simp only [g4Weight_imp] <;> omega)
    (by simp [Multiset.insert_eq_cons])

end G4ipWeight

section G4OptionContextOrdering
variable {P : Type u} [DecidableEq P]

/-- Replacing a context formula `φ ∈ Γ` by strictly lighter formulas decreases
`IntFormula.G4OptionLT`. -/
theorem g4OptionLT_replace_ctx {Γ Y : Multiset (IntFormula P)} {φ : IntFormula P}
    (o : Option (IntFormula P)) (hφ : φ ∈ Γ) (hY : ∀ y ∈ Y, y.g4Weight < φ.g4Weight) :
    G4OptionLT (Y + Γ.erase φ, o) (Γ, o) := by
  cases o with
  | none => exact dm_replace_mem_g4 hφ hY
  | some C =>
    rw [g4OptionLT_iff, g4OptionMeasure_some, g4OptionMeasure_some, Multiset.map_cons,
      Multiset.map_cons]
    exact dm_cons_g4 C.g4Weight (dm_replace_mem_g4 hφ hY)

/-- Left-conjunction context reduction decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_and {Γ : Multiset (IntFormula P)} {A B : IntFormula P}
    (o : Option (IntFormula P)) (hab : A.and B ∈ Γ) :
    G4OptionLT (A ::ₘ B ::ₘ Γ.erase (A.and B), o) (Γ, o) := by
  simpa [Multiset.insert_eq_cons] using g4OptionLT_replace_ctx o hab (Y := {A, B}) fun y hy ↦ by
    have hy' : y = A ∨ y = B := by simpa using hy
    rcases hy' with rfl | rfl <;> simp only [g4Weight_and] <;> omega

/-- Left-disjunction first branch decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_or_left {Γ : Multiset (IntFormula P)} {A B : IntFormula P}
    (o : Option (IntFormula P)) (hab : A.or B ∈ Γ) :
    G4OptionLT (A ::ₘ Γ.erase (A.or B), o) (Γ, o) := by
  simpa using g4OptionLT_replace_ctx o hab (Y := {A}) fun y hy ↦ by
    rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_or]; omega

/-- Left-disjunction second branch decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_or_right {Γ : Multiset (IntFormula P)} {A B : IntFormula P}
    (o : Option (IntFormula P)) (hab : A.or B ∈ Γ) :
    G4OptionLT (B ::ₘ Γ.erase (A.or B), o) (Γ, o) := by
  simpa using g4OptionLT_replace_ctx o hab (Y := {B}) fun y hy ↦ by
    rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_or]; omega

/-- Left `⊥ → D` elimination decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_impBot {Γ : Multiset (IntFormula P)} {D : IntFormula P}
    (o : Option (IntFormula P)) (hd : bot.imp D ∈ Γ) :
    G4OptionLT (Γ.erase (bot.imp D), o) (Γ, o) := by
  simpa using g4OptionLT_replace_ctx o hd (Y := 0) (fun _ h ↦ (Multiset.notMem_zero _ h).elim)

/-- Left atomic implication reduction decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_impVar {Γ : Multiset (IntFormula P)} {p : P} {D : IntFormula P}
    (o : Option (IntFormula P)) (hi : (var p).imp D ∈ Γ) :
    G4OptionLT (D ::ₘ Γ.erase ((var p).imp D), o) (Γ, o) := by
  simpa using g4OptionLT_replace_ctx o hi (Y := {D}) fun y hy ↦ by
    rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_imp, g4Weight_var]; omega

/-- Left conjunctive implication reduction decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_impAnd {Γ : Multiset (IntFormula P)} {A B D : IntFormula P}
    (o : Option (IntFormula P)) (hd : (A.and B).imp D ∈ Γ) :
    G4OptionLT ((A.imp (B.imp D)) ::ₘ Γ.erase ((A.and B).imp D), o) (Γ, o) := by
  simpa using g4OptionLT_replace_ctx o hd (Y := {A.imp (B.imp D)}) fun y hy ↦ by
    rcases Multiset.mem_singleton.mp hy with rfl; simp only [g4Weight_imp, g4Weight_and]; omega

/-- Left disjunctive implication reduction decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_ctx_impOr {Γ : Multiset (IntFormula P)} {A B D : IntFormula P}
    (o : Option (IntFormula P)) (hd : (A.or B).imp D ∈ Γ) :
    G4OptionLT ((A.imp D) ::ₘ (B.imp D) ::ₘ Γ.erase ((A.or B).imp D), o) (Γ, o) := by
  simpa [Multiset.insert_eq_cons] using
    g4OptionLT_replace_ctx o hd (Y := {A.imp D, B.imp D}) fun y hy ↦ by
      have hy' : y = A.imp D ∨ y = B.imp D := by simpa using hy
      have hA := two_le_g4Weight A; have hB := two_le_g4Weight B
      rcases hy' with rfl | rfl <;> simp only [g4Weight_imp, g4Weight_or] <;> omega

/-- Left nested implication first premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_impLImp_left {Γ : Multiset (IntFormula P)} {X Y D : IntFormula P}
    (o : Option (IntFormula P)) (hφ : ((X.imp Y).imp D) ∈ Γ) :
    G4OptionLT (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D), some Y) (Γ, o) := by
  have h1 : Multiset.IsDershowitzMannaLT
      ((Y ::ₘ X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D)).map g4Weight) (Γ.map g4Weight) := by
    simpa [Multiset.insert_eq_cons] using
      dm_replace_mem_g4 hφ (Y := {Y, X, Y.imp D}) fun y hy ↦ by
        have hy' : y = Y ∨ y = X ∨ y = Y.imp D := by simpa using hy
        have hX := two_le_g4Weight X; have hY := two_le_g4Weight Y; have hD := two_le_g4Weight D
        rcases hy' with rfl | rfl | rfl <;> simp only [g4Weight_imp] <;> omega
  cases o with
  | none => exact h1
  | some C => exact h1.trans (g4OptionLT_none_some Γ C)

/-- Left nested implication second premise decreases `IntFormula.G4OptionLT`. -/
theorem g4OptionLT_impLImp_right {Γ : Multiset (IntFormula P)} {X Y D : IntFormula P}
    (o : Option (IntFormula P)) (hφ : ((X.imp Y).imp D) ∈ Γ) :
    G4OptionLT (D ::ₘ Γ.erase ((X.imp Y).imp D), o) (Γ, o) := by
  simpa using g4OptionLT_replace_ctx o hφ (Y := {D}) fun y hy ↦ by
    rcases Multiset.mem_singleton.mp hy with rfl
    have hX := two_le_g4Weight X; have hY := two_le_g4Weight Y; simp only [g4Weight_imp]; omega

end G4OptionContextOrdering

/-! ### The Contraction-Free Sequent Calculus `G4ip` -/

section G4ipSystem
variable {P : Type u}

/-- Dyckhoff's contraction-free intuitionistic sequent calculus `G4ip Γ C` (`Γ ⇒ C`) over a
multiset context `Γ : Multiset (IntFormula P)` and succedent `C : IntFormula P`. -/
inductive G4ip : Multiset (IntFormula P) → IntFormula P → Prop where
  /-- Atomic axiom: `var p, Γ ⇒ var p`. -/
  | ax (p : P) (Γ : Multiset (IntFormula P)) : G4ip (var p ::ₘ Γ) (var p)
  /-- Left falsum rule: `⊥, Γ ⇒ C`. -/
  | botL (Γ : Multiset (IntFormula P)) (C : IntFormula P) : G4ip (bot ::ₘ Γ) C
  /-- Left conjunction rule: from `A, B, Γ ⇒ C`, infer `A ∧ B, Γ ⇒ C`. -/
  | andL {Γ : Multiset (IntFormula P)} {A B C : IntFormula P} :
      G4ip (A ::ₘ B ::ₘ Γ) C → G4ip (A.and B ::ₘ Γ) C
  /-- Right conjunction rule: from `Γ ⇒ A` and `Γ ⇒ B`, infer `Γ ⇒ A ∧ B`. -/
  | andR {Γ : Multiset (IntFormula P)} {A B : IntFormula P} :
      G4ip Γ A → G4ip Γ B → G4ip Γ (A.and B)
  /-- Left disjunction rule: from `A, Γ ⇒ C` and `B, Γ ⇒ C`, infer `A ∨ B, Γ ⇒ C`. -/
  | orL {Γ : Multiset (IntFormula P)} {A B C : IntFormula P} :
      G4ip (A ::ₘ Γ) C → G4ip (B ::ₘ Γ) C → G4ip (A.or B ::ₘ Γ) C
  /-- First right disjunction rule: from `Γ ⇒ A`, infer `Γ ⇒ A ∨ B`. -/
  | orR1 {Γ : Multiset (IntFormula P)} {A B : IntFormula P} : G4ip Γ A → G4ip Γ (A.or B)
  /-- Second right disjunction rule: from `Γ ⇒ B`, infer `Γ ⇒ A ∨ B`. -/
  | orR2 {Γ : Multiset (IntFormula P)} {A B : IntFormula P} : G4ip Γ B → G4ip Γ (A.or B)
  /-- Right implication rule: from `A, Γ ⇒ B`, infer `Γ ⇒ A → B`. -/
  | impR {Γ : Multiset (IntFormula P)} {A B : IntFormula P} :
      G4ip (A ::ₘ Γ) B → G4ip Γ (A.imp B)
  /-- Left `⊥ → D` rule: from `Γ ⇒ C`, infer `⊥ → D, Γ ⇒ C`. -/
  | impLBot {Γ : Multiset (IntFormula P)} {D C : IntFormula P} :
      G4ip Γ C → G4ip (bot.imp D ::ₘ Γ) C
  /-- Left atomic implication rule: from `var p, D, Γ ⇒ C`, infer `var p, var p → D, Γ ⇒ C`. -/
  | impLVar {Γ : Multiset (IntFormula P)} {p : P} {D C : IntFormula P} :
      G4ip (var p ::ₘ D ::ₘ Γ) C → G4ip (var p ::ₘ (var p).imp D ::ₘ Γ) C
  /-- Left conjunctive implication rule: from `A → (B → D), Γ ⇒ C`, infer `(A ∧ B) → D, Γ ⇒ C`. -/
  | impLAnd {Γ : Multiset (IntFormula P)} {A B D C : IntFormula P} :
      G4ip ((A.imp (B.imp D)) ::ₘ Γ) C → G4ip (((A.and B).imp D) ::ₘ Γ) C
  /-- Left disjunctive implication rule: from `A → D, B → D, Γ ⇒ C`, infer `(A ∨ B) → D, Γ ⇒ C`. -/
  | impLOr {Γ : Multiset (IntFormula P)} {A B D C : IntFormula P} :
      G4ip ((A.imp D) ::ₘ (B.imp D) ::ₘ Γ) C → G4ip (((A.or B).imp D) ::ₘ Γ) C
  /-- Dyckhoff's left nested implication rule: from `A, B → D, Γ ⇒ B` and `D, Γ ⇒ C`, infer
  `((A → B) → D), Γ ⇒ C`. -/
  | impLImp {Γ : Multiset (IntFormula P)} {A B D C : IntFormula P} :
      G4ip (A ::ₘ (B.imp D) ::ₘ Γ) B → G4ip (D ::ₘ Γ) C → G4ip (((A.imp B).imp D) ::ₘ Γ) C

/-- Underlying formula set `{φ | φ ∈ Γ}` of a multiset context `Γ`. -/
@[expose] def multisetTheory (Γ : Multiset (IntFormula P)) : Set (IntFormula P) :=
  {φ | φ ∈ Γ}

@[simp, grind =] lemma mem_multisetTheory_iff {Γ : Multiset (IntFormula P)} {φ : IntFormula P} :
    φ ∈ multisetTheory Γ ↔ φ ∈ Γ := Iff.rfl

@[simp] lemma multisetTheory_zero : multisetTheory (0 : Multiset (IntFormula P)) = ∅ := by
  ext θ; simp

@[simp] lemma multisetTheory_cons (φ : IntFormula P) (Γ : Multiset (IntFormula P)) :
    multisetTheory (φ ::ₘ Γ) = insert φ (multisetTheory Γ) := by
  ext θ; simp

/-- Soundness of `IntFormula.G4ip` with respect to `IntProvable`. -/
theorem G4ip.intProvable {Γ : Multiset (IntFormula P)} {C : IntFormula P} (h : G4ip Γ C) :
    IntProvable (multisetTheory Γ) C := by
  induction h with
  | ax p Γ => exact .hyp (Multiset.mem_cons_self _ _)
  | botL Γ C => exact .mp (.axEFQ C) (.hyp (Multiset.mem_cons_self _ _))
  | @andL Γ A B C _ ih =>
    have hAB : IntProvable (multisetTheory (A.and B ::ₘ Γ)) (A.and B) :=
      .hyp (Multiset.mem_cons_self _ _)
    refine ih.of_forall_provable fun θ hθ ↦ ?_
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hΓ
    · exact IntProvable.and_elim_left hAB
    · exact IntProvable.and_elim_right hAB
    · exact .hyp (Multiset.mem_cons_of_mem hΓ)
  | andR _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | @orL Γ A B C _ _ ih₁ ih₂ =>
    rw [multisetTheory_cons, IntProvable.insert_iff] at ih₁ ih₂
    exact IntProvable.or_elim (ih₁.mono fun _ h ↦ Multiset.mem_cons_of_mem h)
      (ih₂.mono fun _ h ↦ Multiset.mem_cons_of_mem h) (.hyp (Multiset.mem_cons_self _ _))
  | orR1 _ ih => exact .mp (.axD1 _ _) ih
  | orR2 _ ih => exact .mp (.axD2 _ _) ih
  | @impR Γ A B _ ih =>
    rw [multisetTheory_cons, IntProvable.insert_iff] at ih; exact ih
  | impLBot _ ih => exact ih.mono fun _ h ↦ Multiset.mem_cons_of_mem h
  | @impLVar Γ p D C _ ih =>
    have hp : IntProvable (multisetTheory (var p ::ₘ (var p).imp D ::ₘ Γ)) (var p) :=
      .hyp (Multiset.mem_cons_self _ _)
    have hi : IntProvable (multisetTheory (var p ::ₘ (var p).imp D ::ₘ Γ)) ((var p).imp D) :=
      .hyp (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    refine ih.of_forall_provable fun θ hθ ↦ ?_
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hΓ
    · exact hp
    · exact .mp hi hp
    · exact .hyp (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hΓ))
  | @impLAnd Γ A B D C _ ih =>
    have hd : IntProvable (multisetTheory (((A.and B).imp D) ::ₘ Γ)) ((A.and B).imp D) :=
      .hyp (Multiset.mem_cons_self _ _)
    refine ih.of_forall_provable fun θ hθ ↦ ?_
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hΓ
    · exact IntProvable.and_imp_iff.mp hd
    · exact .hyp (Multiset.mem_cons_of_mem hΓ)
  | @impLOr Γ A B D C _ ih =>
    have hd : IntProvable (multisetTheory (((A.or B).imp D) ::ₘ Γ)) ((A.or B).imp D) :=
      .hyp (Multiset.mem_cons_self _ _)
    refine ih.of_forall_provable fun θ hθ ↦ ?_
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hΓ
    · exact (IntProvable.or_imp_iff.mp hd).1
    · exact (IntProvable.or_imp_iff.mp hd).2
    · exact .hyp (Multiset.mem_cons_of_mem hΓ)
  | @impLImp Γ A B D C _ _ ih₁ ih₂ =>
    have hd : IntProvable (multisetTheory (((A.imp B).imp D) ::ₘ Γ)) ((A.imp B).imp D) :=
      .hyp (Multiset.mem_cons_self _ _)
    have hBD : IntProvable (multisetTheory (((A.imp B).imp D) ::ₘ Γ)) (B.imp D) := by
      rw [← IntProvable.insert_iff]
      exact .mp (hd.mono (Set.subset_insert _ _)) (.mp (.axI1 B A) (.hyp (Set.mem_insert _ _)))
    have hAB : IntProvable (multisetTheory (((A.imp B).imp D) ::ₘ Γ)) (A.imp B) := by
      rw [← IntProvable.insert_iff]
      refine ih₁.of_forall_provable fun θ hθ ↦ ?_
      simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
      rcases hθ with rfl | rfl | hΓ
      · exact .hyp (Set.mem_insert _ _)
      · exact hBD.mono (Set.subset_insert _ _)
      · exact .hyp (Set.mem_insert_of_mem _ (Multiset.mem_cons_of_mem hΓ))
    have hD : IntProvable (multisetTheory (((A.imp B).imp D) ::ₘ Γ)) D := .mp hd hAB
    refine ih₂.of_forall_provable fun θ hθ ↦ ?_
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hΓ
    · exact hD
    · exact .hyp (Multiset.mem_cons_of_mem hΓ)

/-- Witness of an invertible left-reducible formula in a `G4ip` multiset context `Γ`. -/
inductive LeftRedex (Γ : Multiset (IntFormula P)) : Type u where
  /-- `⊥ ∈ Γ`. -/
  | bot (h : IntFormula.bot ∈ Γ)
  /-- `A ∧ B ∈ Γ`. -/
  | and (A B : IntFormula P) (h : A.and B ∈ Γ)
  /-- `A ∨ B ∈ Γ`. -/
  | or (A B : IntFormula P) (h : A.or B ∈ Γ)
  /-- `(⊥ → D) ∈ Γ`. -/
  | impBot (D : IntFormula P) (h : IntFormula.bot.imp D ∈ Γ)
  /-- Both `var p ∈ Γ` and `(var p → D) ∈ Γ`. -/
  | impVar (p : P) (D : IntFormula P) (hp : IntFormula.var p ∈ Γ)
      (hi : (IntFormula.var p).imp D ∈ Γ)
  /-- `((A ∧ B) → D) ∈ Γ`. -/
  | impAnd (A B D : IntFormula P) (h : (A.and B).imp D ∈ Γ)
  /-- `((A ∨ B) → D) ∈ Γ`. -/
  | impOr (A B D : IntFormula P) (h : (A.or B).imp D ∈ Γ)

/-- A multiset context `Γ` is `G4ip`-left-irreducible when `LeftRedex Γ` is empty: every member
of `Γ` is either an atom `var p`, an implication `var p → D` with `var p ∉ Γ`, or a nested
implication `(A → B) → D`. -/
@[expose] def IsG4Irreducible (Γ : Multiset (IntFormula P)) : Prop :=
  IsEmpty (LeftRedex Γ)

/-- Classical classifier returning `some r` if `Γ` contains a `LeftRedex`, or `none` if `Γ` is
`IsG4Irreducible`. -/
@[expose] noncomputable def classifyG4Context (Γ : Multiset (IntFormula P)) :
    Option (LeftRedex Γ) := by
  classical
  exact
    if h1 : bot ∈ Γ then some (.bot h1)
    else if h2 : ∃ A B, A.and B ∈ Γ then
      some (.and h2.choose h2.choose_spec.choose h2.choose_spec.choose_spec)
    else if h3 : ∃ A B, A.or B ∈ Γ then
      some (.or h3.choose h3.choose_spec.choose h3.choose_spec.choose_spec)
    else if h4 : ∃ D, bot.imp D ∈ Γ then
      some (.impBot h4.choose h4.choose_spec)
    else if h5 : ∃ p D, var p ∈ Γ ∧ (var p).imp D ∈ Γ then
      some (.impVar h5.choose h5.choose_spec.choose
        h5.choose_spec.choose_spec.1 h5.choose_spec.choose_spec.2)
    else if h6 : ∃ A B D, (A.and B).imp D ∈ Γ then
      some (.impAnd h6.choose h6.choose_spec.choose h6.choose_spec.choose_spec.choose
        h6.choose_spec.choose_spec.choose_spec)
    else if h7 : ∃ A B D, (A.or B).imp D ∈ Γ then
      some (.impOr h7.choose h7.choose_spec.choose h7.choose_spec.choose_spec.choose
        h7.choose_spec.choose_spec.choose_spec)
    else none

/-- Whenever `classifyG4Context Γ = none`, the context `Γ` is `IsG4Irreducible`. -/
theorem isG4Irreducible_of_classifyG4Context_eq_none {Γ : Multiset (IntFormula P)}
    (h : classifyG4Context Γ = none) : IsG4Irreducible Γ := by
  classical
  refine ⟨fun r ↦ ?_⟩
  simp only [classifyG4Context] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  cases r with
  | bot hb => exact h1 hb
  | and A B hab => exact h2 ⟨A, B, hab⟩
  | or A B hab => exact h3 ⟨A, B, hab⟩
  | impBot D hd => exact h4 ⟨D, hd⟩
  | impVar p D hp hi => exact h5 ⟨p, D, hp, hi⟩
  | impAnd A B D hd => exact h6 ⟨A, B, D, hd⟩
  | impOr A B D hd => exact h7 ⟨A, B, D, hd⟩

/-! ### Kripke Countermodel Construction and Completeness -/

private lemma mem_isG4Irreducible_cases {Γ : Multiset (IntFormula P)} (hirr : IsG4Irreducible Γ)
    {φ : IntFormula P} (hφ : φ ∈ Γ) :
    (∃ p : P, φ = var p) ∨
      (∃ (p : P) (D : IntFormula P), φ = (var p).imp D ∧ var p ∉ Γ) ∨
      (∃ A B D : IntFormula P, φ = (A.imp B).imp D) := by
  cases φ with
  | var p => exact Or.inl ⟨p, rfl⟩
  | bot => exact (hirr.false (.bot hφ)).elim
  | and A B => exact (hirr.false (.and A B hφ)).elim
  | or A B => exact (hirr.false (.or A B hφ)).elim
  | imp X D =>
    cases X with
    | var p =>
      exact Or.inr (Or.inl ⟨p, D, rfl, fun hp ↦ hirr.false (.impVar p D hp hφ)⟩)
    | bot => exact (hirr.false (.impBot D hφ)).elim
    | and A B => exact (hirr.false (.impAnd A B D hφ)).elim
    | or A B => exact (hirr.false (.impOr A B D hφ)).elim
    | imp A B => exact Or.inr (Or.inr ⟨A, B, D, rfl⟩)

private abbrev restrictIciVal {W : Type} [PartialOrder W] (V : P → UpperSet W) (w₀ : W) :
    P → UpperSet (Set.Ici w₀) :=
  fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)

private def g4ConeVal {I : Type} {W : I → Type} [∀ i, PartialOrder (W i)]
    (Γ : Multiset (IntFormula P)) (V : ∀ i, P → UpperSet (W i))
    (hΓ : ∀ i (w : W i) φ, φ ∈ Γ → Forces (V i) w φ) (p : P) :
    UpperSet (Order.AczelCone W) where
  carrier := {x | match x with
    | ⊥ => var p ∈ Γ
    | (⟨i, w⟩ : Sigma W) => w ∈ V i p}
  upper' a b hab ha := by
    induction a using WithBot.recBotCoe with
    | bot =>
      induction b using WithBot.recBotCoe with
      | bot => exact ha
      | coe b => exact hΓ b.1 b.2 (var p) ha
    | coe a =>
      rcases a with ⟨i, w⟩
      induction b using WithBot.recBotCoe with
      | bot => exact (Order.AczelCone.not_inl_le_root i w hab).elim
      | coe b =>
        rcases b with ⟨j, u⟩
        rcases Order.AczelCone.inl_le_inl_iff_exists.mp hab with ⟨rfl, hwu⟩
        exact (V i p).upper hwu ha

private lemma forces_g4ConeVal_inl_iff {I : Type} {W : I → Type} [∀ i, PartialOrder (W i)]
    (Γ : Multiset (IntFormula P)) (V : ∀ i, P → UpperSet (W i))
    (hΓ : ∀ i (w : W i) φ, φ ∈ Γ → Forces (V i) w φ)
    (i : I) (w : W i) (φ : IntFormula P) :
    Forces (g4ConeVal Γ V hΓ) (Order.AczelCone.inl i w) φ ↔ Forces (V i) w φ := by
  have hcomap : (fun p ↦ UpperSet.comap
      (OrderHom.ofClass (Order.AczelCone.inlPseudoEpimorphism (W := W) i))
      (g4ConeVal Γ V hΓ p)) = V i := funext fun p ↦ by ext u; rfl
  have h := forces_comap_iff (Order.AczelCone.inlPseudoEpimorphism (W := W) i)
    (g4ConeVal Γ V hΓ) w φ
  simpa only [hcomap, Order.AczelCone.inlPseudoEpimorphism_apply] using h.symm

private lemma forces_g4ConeVal_root_of_mem {I : Type} {W : I → Type} [∀ i, PartialOrder (W i)]
    {Γ : Multiset (IntFormula P)} (hirr : IsG4Irreducible Γ) (V : ∀ i, P → UpperSet (W i))
    (hΓ : ∀ i (w : W i) φ, φ ∈ Γ → Forces (V i) w φ)
    (himp : ∀ A B D : IntFormula P, (A.imp B).imp D ∈ Γ →
      ∃ (i : I) (w : W i), Forces (V i) w A ∧ ¬ Forces (V i) w B)
    {φ : IntFormula P} (hφ : φ ∈ Γ) :
    Forces (g4ConeVal Γ V hΓ) Order.AczelCone.root φ := by
  rcases mem_isG4Irreducible_cases hirr hφ with ⟨p, rfl⟩ | ⟨p, D, rfl, hp⟩ | ⟨A, B, D, rfl⟩
  · exact hφ
  · intro x _ hx
    induction x using WithBot.recBotCoe with
    | bot => exact (hp hx).elim
    | coe a =>
      rcases a with ⟨i, w⟩
      have hwp : Forces (V i) w (var p) :=
        (forces_g4ConeVal_inl_iff Γ V hΓ i w (var p)).mp hx
      exact (forces_g4ConeVal_inl_iff Γ V hΓ i w D).mpr (hΓ i w _ hφ le_rfl hwp)
  · intro x _ hx
    induction x using WithBot.recBotCoe with
    | bot =>
      obtain ⟨i, w, hwA, hnwB⟩ := himp A B D hφ
      have hA : Forces (g4ConeVal Γ V hΓ) (Order.AczelCone.inl i w) A :=
        (forces_g4ConeVal_inl_iff Γ V hΓ i w A).mpr hwA
      have hB : Forces (g4ConeVal Γ V hΓ) (Order.AczelCone.inl i w) B :=
        hx (Order.AczelCone.root_le _) hA
      exact (hnwB ((forces_g4ConeVal_inl_iff Γ V hΓ i w B).mp hB)).elim
    | coe a =>
      rcases a with ⟨i, w⟩
      have hwAB : Forces (V i) w (A.imp B) :=
        (forces_g4ConeVal_inl_iff Γ V hΓ i w (A.imp B)).mp hx
      exact (forces_g4ConeVal_inl_iff Γ V hΓ i w D).mpr (hΓ i w _ hφ le_rfl hwAB)

private structure KripkeCountermodel (Γ : Multiset (IntFormula P)) (C : IntFormula P) : Prop where
  exists_model : ∃ (W : Type) (_ : PartialOrder W) (V : P → UpperSet W) (w₀ : W),
    (∀ A ∈ Γ, Forces V w₀ A) ∧ ¬ Forces V w₀ C

private lemma KripkeCountermodel.of_erase [DecidableEq P]
    {Γ : Multiset (IntFormula P)} {φ C : IntFormula P}
    (hcm : KripkeCountermodel (Γ.erase φ) C)
    (hφ : ∀ {W : Type} [PartialOrder W] {V : P → UpperSet W} {w₀ : W}, Forces V w₀ φ) :
    KripkeCountermodel Γ C := by
  obtain ⟨W, inst, V, w₀, hΓ', hC⟩ := hcm.exists_model
  refine ⟨⟨W, inst, V, w₀, fun θ hθ ↦ ?_, hC⟩⟩
  by_cases hθeq : θ = φ
  · subst hθeq; exact hφ
  · exact hΓ' θ ((Multiset.mem_erase_of_ne hθeq).mpr hθ)

private lemma KripkeCountermodel.of_erase_cons [DecidableEq P]
    {Γ : Multiset (IntFormula P)} {A φ C : IntFormula P}
    (hcm : KripkeCountermodel (A ::ₘ Γ.erase φ) C)
    (hφ : ∀ {W : Type} [PartialOrder W] {V : P → UpperSet W} {w₀ : W},
      Forces V w₀ A → Forces V w₀ φ) :
    KripkeCountermodel Γ C := by
  obtain ⟨W, inst, V, w₀, hΓ', hC⟩ := hcm.exists_model
  refine ⟨⟨W, inst, V, w₀, fun θ hθ ↦ ?_, hC⟩⟩
  by_cases hθeq : θ = φ
  · subst hθeq; exact hφ (hΓ' A (Multiset.mem_cons_self _ _))
  · exact hΓ' θ (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hθeq).mpr hθ))

private lemma KripkeCountermodel.of_erase_cons₂ [DecidableEq P]
    {Γ : Multiset (IntFormula P)} {A B φ C : IntFormula P}
    (hcm : KripkeCountermodel (A ::ₘ B ::ₘ Γ.erase φ) C)
    (hφ : ∀ {W : Type} [PartialOrder W] {V : P → UpperSet W} {w₀ : W},
      Forces V w₀ A → Forces V w₀ B → Forces V w₀ φ) :
    KripkeCountermodel Γ C := by
  obtain ⟨W, inst, V, w₀, hΓ', hC⟩ := hcm.exists_model
  refine ⟨⟨W, inst, V, w₀, fun θ hθ ↦ ?_, hC⟩⟩
  by_cases hθeq : θ = φ
  · subst hθeq
    exact hφ (hΓ' A (Multiset.mem_cons_self _ _))
      (hΓ' B (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  · exact hΓ' θ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      ((Multiset.mem_erase_of_ne hθeq).mpr hθ)))

private lemma g4ip_irreducible_countermodel
    {Γ : Multiset (IntFormula P)} {C : IntFormula P} (hirr : IsG4Irreducible Γ)
    (hnot : ¬ G4ip Γ C)
    (ih : ∀ y : Multiset (IntFormula P) × IntFormula P,
      G4OptionLT (y.1, some y.2) (Γ, some C) → ¬ G4ip y.1 y.2 → KripkeCountermodel y.1 y.2)
    (hC_atom_bot_or : (∃ r : P, C = var r) ∨ C = bot ∨ ∃ C₁ C₂ : IntFormula P, C = C₁.or C₂) :
    KripkeCountermodel Γ C := by
  classical
  -- Step 1: If some nested implication has an unprovable right premise, lift its countermodel.
  by_cases hexD : ∃ A B D : IntFormula P, ((A.imp B).imp D) ∈ Γ ∧
      ¬ G4ip (D ::ₘ Γ.erase ((A.imp B).imp D)) C
  · rcases hexD with ⟨A, B, D, hmem, hnotD⟩
    exact KripkeCountermodel.of_erase_cons
      (ih (D ::ₘ Γ.erase ((A.imp B).imp D), C) (g4OptionLT_impLImp_right (some C) hmem) hnotD)
      fun hD _ hle _ ↦ hD.mono hle
  -- Step 2: Otherwise every nested implication's left premise is unprovable and yields a rooted
  -- child Kripke model forcing `Γ` everywhere while forcing `A` and refuting `B` at its root.
  · push Not at hexD
    let impList : List (IntFormula P × IntFormula P × IntFormula P) :=
      Γ.toList.filterMap fun φ ↦ match φ with
        | imp (imp A B) D => some (A, B, D)
        | _ => none
    have himpList_mem : ∀ i : Fin impList.length,
        let ⟨A, B, D⟩ := impList[i]
        ((A.imp B).imp D) ∈ Γ := fun i ↦ by
      have hmem : impList[i] ∈ impList := List.getElem_mem i.isLt
      obtain ⟨φ, hφ, hcase⟩ := List.mem_filterMap.mp hmem
      cases φ with
      | imp X D' =>
        cases X with
        | imp A' B' =>
          simp only [Option.some.injEq] at hcase
          rw [← hcase]; exact Multiset.mem_toList.mp hφ
        | _ => simp at hcase
      | _ => simp at hcase
    have himp_child : ∀ i : Fin impList.length,
        let ⟨A, B, _⟩ := impList[i]
        ∃ (W : Type) (_ : PartialOrder W) (V : P → UpperSet W) (r₀ : W),
          (∀ θ ∈ Γ, ∀ w : W, Forces V w θ) ∧
            Forces V r₀ A ∧ ¬ Forces V r₀ B := fun i ↦ by
      rcases htri : impList[i] with ⟨A, B, D⟩
      have hmem : ((A.imp B).imp D) ∈ Γ := by
        have := himpList_mem i; simpa [htri] using this
      have hD : G4ip (D ::ₘ Γ.erase ((A.imp B).imp D)) C := hexD A B D hmem
      have hnotL : ¬ G4ip (A ::ₘ (B.imp D) ::ₘ Γ.erase ((A.imp B).imp D)) B := fun hL ↦
        hnot (Multiset.cons_erase hmem ▸ G4ip.impLImp hL hD)
      obtain ⟨W, inst, V, w₀, hΓ', hB⟩ :=
        (ih (A ::ₘ (B.imp D) ::ₘ Γ.erase ((A.imp B).imp D), B)
          (g4OptionLT_impLImp_left (some C) hmem) hnotL).exists_model
      have hwA : Forces V w₀ A := hΓ' A (Multiset.mem_cons_self _ _)
      have hwBD : Forces V w₀ (B.imp D) :=
        hΓ' (B.imp D) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      refine ⟨Set.Ici w₀, inferInstance, restrictIciVal V w₀, ⟨w₀, le_rfl⟩, fun θ hθ u ↦ ?_,
        (forces_subtype_Ici_iff V w₀ ⟨w₀, le_rfl⟩ A).mpr hwA,
        fun h ↦ hB ((forces_subtype_Ici_iff V w₀ ⟨w₀, le_rfl⟩ B).mp h)⟩
      rw [forces_subtype_Ici_iff]
      by_cases hθeq : θ = (A.imp B).imp D
      · subst hθeq
        intro v huv hvAB
        exact hwBD (u.property.trans huv) (hvAB le_rfl (hwA.mono (u.property.trans huv)))
      · exact (hΓ' θ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          ((Multiset.mem_erase_of_ne hθeq).mpr hθ)))).mono u.property
    have hmem_impList : ∀ A B D : IntFormula P, ((A.imp B).imp D) ∈ Γ →
        ∃ i : Fin impList.length, impList[i] = (A, B, D) := fun A B D hmem ↦ by
      have h1 : (A, B, D) ∈ impList := by
        simp only [impList, List.mem_filterMap]
        exact ⟨(A.imp B).imp D, Multiset.mem_toList.mpr hmem, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h1
      exact ⟨⟨k, hk⟩, hget⟩
    let Wi : Fin impList.length → Type := fun i ↦ (himp_child i).choose
    let instWi : ∀ i, PartialOrder (Wi i) := fun i ↦ (himp_child i).choose_spec.choose
    let Vi : ∀ i, P → UpperSet (Wi i) :=
      fun i ↦ (himp_child i).choose_spec.choose_spec.choose
    let ri : ∀ i, Wi i :=
      fun i ↦ (himp_child i).choose_spec.choose_spec.choose_spec.choose
    have hspeci : ∀ i, (∀ θ ∈ Γ, ∀ w : Wi i, Forces (Vi i) w θ) ∧
        Forces (Vi i) (ri i) (impList[i]).1 ∧
        ¬ Forces (Vi i) (ri i) (impList[i]).2.1 := fun i ↦
      (himp_child i).choose_spec.choose_spec.choose_spec.choose_spec
    have himp_witness : ∀ A B D : IntFormula P, ((A.imp B).imp D) ∈ Γ →
        ∃ i : Fin impList.length, Forces (Vi i) (ri i) A ∧ ¬ Forces (Vi i) (ri i) B := by
      intro A B D hmem
      obtain ⟨i, hi⟩ := hmem_impList A B D hmem
      have hsi := hspeci i; rw [hi] at hsi
      exact ⟨i, hsi.2.1, hsi.2.2⟩
    -- Step 3: Glue the child models (plus two branch countermodels if `C = C₁ ∨ C₂`) into an
    -- Aczel cone with fresh root forcing `Γ` and refuting `C`.
    rcases hC_atom_bot_or with ⟨r, rfl⟩ | rfl | ⟨C₁, C₂, rfl⟩
    · refine ⟨⟨Order.AczelCone Wi, inferInstance,
        g4ConeVal Γ Vi (fun i w θ hθ ↦ (hspeci i).1 θ hθ w), Order.AczelCone.root,
        fun θ hθ ↦ forces_g4ConeVal_root_of_mem hirr Vi _ (fun A B D hmem ↦ by
          obtain ⟨i, hA, hB⟩ := himp_witness A B D hmem
          exact ⟨i, ri i, hA, hB⟩) hθ,
        fun hroot ↦ hnot (Multiset.cons_erase hroot ▸ G4ip.ax r _)⟩⟩
    · refine ⟨⟨Order.AczelCone Wi, inferInstance,
        g4ConeVal Γ Vi (fun i w θ hθ ↦ (hspeci i).1 θ hθ w), Order.AczelCone.root,
        fun θ hθ ↦ forces_g4ConeVal_root_of_mem hirr Vi _ (fun A B D hmem ↦ by
          obtain ⟨i, hA, hB⟩ := himp_witness A B D hmem
          exact ⟨i, ri i, hA, hB⟩) hθ, id⟩⟩
    · obtain ⟨W₁, inst₁, V₁, w₁, hΓ₁, hnC₁⟩ :=
        (ih (Γ, C₁) (g4OptionLT_or_left Γ C₁ C₂) (fun h ↦ hnot (G4ip.orR1 h))).exists_model
      obtain ⟨W₂, inst₂, V₂, w₂, hΓ₂, hnC₂⟩ :=
        (ih (Γ, C₂) (g4OptionLT_or_right Γ C₁ C₂) (fun h ↦ hnot (G4ip.orR2 h))).exists_model
      let Wsum : Fin impList.length ⊕ Bool → Type
        | .inl i => Wi i
        | .inr false => Set.Ici w₁
        | .inr true => Set.Ici w₂
      let instSum : ∀ j, PartialOrder (Wsum j)
        | .inl i => instWi i
        | .inr false => inferInstance
        | .inr true => inferInstance
      let Vsum : ∀ j, P → UpperSet (Wsum j)
        | .inl i => Vi i
        | .inr false => restrictIciVal V₁ w₁
        | .inr true => restrictIciVal V₂ w₂
      have hΓsum : ∀ j (w : Wsum j) θ, θ ∈ Γ → Forces (Vsum j) w θ := by
        intro j w θ hθ
        cases j with
        | inl i => exact (hspeci i).1 θ hθ w
        | inr b =>
          cases b
          · exact (forces_subtype_Ici_iff V₁ w₁ w θ).mpr ((hΓ₁ θ hθ).mono w.property)
          · exact (forces_subtype_Ici_iff V₂ w₂ w θ).mpr ((hΓ₂ θ hθ).mono w.property)
      refine ⟨⟨Order.AczelCone Wsum, inferInstance, g4ConeVal Γ Vsum hΓsum,
        Order.AczelCone.root,
        fun θ hθ ↦ forces_g4ConeVal_root_of_mem hirr Vsum hΓsum (fun A B D hmem ↦ by
          obtain ⟨i, hA, hB⟩ := himp_witness A B D hmem
          exact ⟨Sum.inl i, ri i, hA, hB⟩) hθ,
        fun hor ↦ ?_⟩⟩
      rcases hor with hC₁ | hC₂
      · have h1 := hC₁.mono (Order.AczelCone.root_le
          (Order.AczelCone.inl (W := Wsum) (Sum.inr false) ⟨w₁, le_rfl⟩))
        exact hnC₁ ((forces_subtype_Ici_iff V₁ w₁ ⟨w₁, le_rfl⟩ C₁).mp
          ((forces_g4ConeVal_inl_iff Γ Vsum hΓsum (Sum.inr false) ⟨w₁, le_rfl⟩ C₁).mp h1))
      · have h2 := hC₂.mono (Order.AczelCone.root_le
          (Order.AczelCone.inl (W := Wsum) (Sum.inr true) ⟨w₂, le_rfl⟩))
        exact hnC₂ ((forces_subtype_Ici_iff V₂ w₂ ⟨w₂, le_rfl⟩ C₂).mp
          ((forces_g4ConeVal_inl_iff Γ Vsum hΓsum (Sum.inr true) ⟨w₂, le_rfl⟩ C₂).mp h2))

private lemma g4ip_complete_countermodel (s : Multiset (IntFormula P) × IntFormula P) :
    ¬ G4ip s.1 s.2 → KripkeCountermodel s.1 s.2 := by
  classical
  have hwf : WellFounded (InvImage G4OptionLT
      (fun p : Multiset (IntFormula P) × IntFormula P ↦ (p.1, some p.2))) :=
    InvImage.wf _ g4OptionLT_wf
  refine hwf.induction (C := fun p ↦ ¬ G4ip p.1 p.2 → KripkeCountermodel p.1 p.2) s ?_
  rintro ⟨Γ, C⟩ ih hnot
  cases hcls : classifyG4Context Γ with
  | some r =>
    -- Case 1: `Γ` has an invertible left redex; invert and lift the inductive countermodel.
    cases r with
    | bot hb =>
      exact (hnot (Multiset.cons_erase hb ▸ G4ip.botL (Γ.erase bot) C)).elim
    | and A B hab =>
      have hnot' : ¬ G4ip (A ::ₘ B ::ₘ Γ.erase (A.and B)) C := fun h ↦
        hnot (Multiset.cons_erase hab ▸ G4ip.andL h)
      exact KripkeCountermodel.of_erase_cons₂
        (ih (A ::ₘ B ::ₘ Γ.erase (A.and B), C) (g4OptionLT_ctx_and (some C) hab) hnot')
        fun hA hB ↦ ⟨hA, hB⟩
    | or A B hab =>
      by_cases hA : G4ip (A ::ₘ Γ.erase (A.or B)) C
      · have hnotB : ¬ G4ip (B ::ₘ Γ.erase (A.or B)) C := fun hB ↦
          hnot (Multiset.cons_erase hab ▸ G4ip.orL hA hB)
        exact KripkeCountermodel.of_erase_cons
          (ih (B ::ₘ Γ.erase (A.or B), C) (g4OptionLT_ctx_or_right (some C) hab) hnotB)
          Or.inr
      · exact KripkeCountermodel.of_erase_cons
          (ih (A ::ₘ Γ.erase (A.or B), C) (g4OptionLT_ctx_or_left (some C) hab) hA)
          Or.inl
    | impBot D hd =>
      have hnot' : ¬ G4ip (Γ.erase (bot.imp D)) C := fun h ↦
        hnot (Multiset.cons_erase hd ▸ G4ip.impLBot h)
      exact KripkeCountermodel.of_erase
        (ih (Γ.erase (bot.imp D), C) (g4OptionLT_ctx_impBot (some C) hd) hnot')
        fun _ hbot ↦ False.elim hbot
    | impVar p D hp hi =>
      have hne : (var p : IntFormula P) ≠ (var p).imp D := nofun
      have hp' : var p ∈ Γ.erase ((var p).imp D) := (Multiset.mem_erase_of_ne hne).mpr hp
      have hnot' : ¬ G4ip (D ::ₘ Γ.erase ((var p).imp D)) C := fun h ↦ by
        have h1 : G4ip (var p ::ₘ D ::ₘ (Γ.erase ((var p).imp D)).erase (var p)) C := by
          have heq : D ::ₘ Γ.erase ((var p).imp D) =
              var p ::ₘ D ::ₘ (Γ.erase ((var p).imp D)).erase (var p) := by
            rw [Multiset.cons_swap, Multiset.cons_erase hp']
          exact heq ▸ h
        have h2 := G4ip.impLVar h1
        have heq2 : var p ::ₘ (var p).imp D ::ₘ
            (Γ.erase ((var p).imp D)).erase (var p) = Γ := by
          rw [Multiset.cons_swap, Multiset.cons_erase hp', Multiset.cons_erase hi]
        exact hnot (heq2 ▸ h2)
      exact KripkeCountermodel.of_erase_cons
        (ih (D ::ₘ Γ.erase ((var p).imp D), C) (g4OptionLT_ctx_impVar (some C) hi) hnot')
        fun hD _ hle _ ↦ hD.mono hle
    | impAnd A B D hd =>
      have hnot' : ¬ G4ip ((A.imp (B.imp D)) ::ₘ Γ.erase ((A.and B).imp D)) C := fun h ↦
        hnot (Multiset.cons_erase hd ▸ G4ip.impLAnd h)
      exact KripkeCountermodel.of_erase_cons
        (ih ((A.imp (B.imp D)) ::ₘ Γ.erase ((A.and B).imp D), C)
          (g4OptionLT_ctx_impAnd (some C) hd) hnot')
        fun hABD _ hle ⟨huA, huB⟩ ↦ hABD hle huA le_rfl huB
    | impOr A B D hd =>
      have hnot' : ¬ G4ip ((A.imp D) ::ₘ (B.imp D) ::ₘ Γ.erase ((A.or B).imp D)) C := fun h ↦
        hnot (Multiset.cons_erase hd ▸ G4ip.impLOr h)
      exact KripkeCountermodel.of_erase_cons₂
        (ih ((A.imp D) ::ₘ (B.imp D) ::ₘ Γ.erase ((A.or B).imp D), C)
          (g4OptionLT_ctx_impOr (some C) hd) hnot')
        fun hAD hBD _ hle hu ↦ hu.elim (hAD hle) (hBD hle)
  | none =>
    -- Case 2: `Γ` is left-irreducible; invert `∧`/`→` on the right or build the Aczel cone.
    have hirr : IsG4Irreducible Γ := isG4Irreducible_of_classifyG4Context_eq_none hcls
    cases C with
    | and C₁ C₂ =>
      by_cases h1 : G4ip Γ C₁
      · have hnot₂ : ¬ G4ip Γ C₂ := fun h2 ↦ hnot (G4ip.andR h1 h2)
        obtain ⟨W, inst, V, w₀, hΓ, hC₂⟩ :=
          (ih (Γ, C₂) (g4OptionLT_and_right Γ C₁ C₂) hnot₂).exists_model
        exact ⟨⟨W, inst, V, w₀, hΓ, fun h ↦ hC₂ h.2⟩⟩
      · obtain ⟨W, inst, V, w₀, hΓ, hC₁⟩ :=
          (ih (Γ, C₁) (g4OptionLT_and_left Γ C₁ C₂) h1).exists_model
        exact ⟨⟨W, inst, V, w₀, hΓ, fun h ↦ hC₁ h.1⟩⟩
    | imp C₁ C₂ =>
      have hnot' : ¬ G4ip (C₁ ::ₘ Γ) C₂ := fun h ↦ hnot (G4ip.impR h)
      obtain ⟨W, inst, V, w₀, hΓ', hC₂⟩ :=
        (ih (C₁ ::ₘ Γ, C₂) (g4OptionLT_impR Γ C₁ C₂) hnot').exists_model
      refine ⟨⟨W, inst, V, w₀, fun θ hθ ↦ hΓ' θ (Multiset.mem_cons_of_mem hθ), fun h ↦ ?_⟩⟩
      exact hC₂ (h le_rfl (hΓ' C₁ (Multiset.mem_cons_self _ _)))
    | var r =>
      exact g4ip_irreducible_countermodel hirr hnot ih (Or.inl ⟨r, rfl⟩)
    | bot =>
      exact g4ip_irreducible_countermodel hirr hnot ih (Or.inr (Or.inl rfl))
    | or C₁ C₂ =>
      exact g4ip_irreducible_countermodel hirr hnot ih (Or.inr (Or.inr ⟨C₁, C₂, rfl⟩))

/-- Completeness of `IntFormula.G4ip` with respect to `IntProvable`. -/
theorem G4ip.of_intProvable {Γ : Multiset (IntFormula P)} {C : IntFormula P}
    (hprov : IntProvable (multisetTheory Γ) C) : G4ip Γ C := by
  by_contra hnot
  obtain ⟨W, _, V, w₀, hΓ, hC⟩ := (g4ip_complete_countermodel (Γ, C) hnot).exists_model
  exact hC (hprov.forces_of_forall_forces hΓ)

/-- Equivalence between Dyckhoff's contraction-free calculus `IntFormula.G4ip Γ C` and Hilbert
provability `IntProvable (multisetTheory Γ) C`. -/
theorem g4ip_iff_intProvable (Γ : Multiset (IntFormula P)) (C : IntFormula P) :
    G4ip Γ C ↔ IntProvable (multisetTheory Γ) C :=
  ⟨G4ip.intProvable, G4ip.of_intProvable⟩

/-- Admissibility of context replacement (cut) in `IntFormula.G4ip`. -/
theorem G4ip.transfer {Γ Γ' Δ : Multiset (IntFormula P)} {D : IntFormula P}
    (h : G4ip (Γ + Δ) D)
    (hcut : ∀ θ ∈ Γ, IntProvable (multisetTheory (Γ' + Δ)) θ) : G4ip (Γ' + Δ) D := by
  rw [g4ip_iff_intProvable] at h ⊢
  refine h.of_forall_provable fun θ hθ ↦ ?_
  rcases Multiset.mem_add.mp hθ with hΓ | hΔ
  · exact hcut θ hΓ
  · exact .hyp (Multiset.mem_add.mpr (Or.inr hΔ))

end G4ipSystem

/-! ### Finite List Conjunctions/Disjunctions and Multiset Cut Helpers -/

section ListConnectives
variable {P : Type u}

/-- Finite conjunction of a list of formulas (empty list maps to `IntFormula.top`). -/
@[expose] def conjList : List (IntFormula P) → IntFormula P
  | [] => top
  | a :: l => a.and (conjList l)

@[simp, grind =] lemma conjList_nil : (conjList ([] : List (IntFormula P))) = top := rfl

@[simp, grind =] lemma conjList_cons (a : IntFormula P) (l : List (IntFormula P)) :
    conjList (a :: l) = a.and (conjList l) := rfl

/-- Finite disjunction of a list of formulas (empty list maps to `IntFormula.bot`). -/
@[expose] def disjList : List (IntFormula P) → IntFormula P
  | [] => bot
  | a :: l => a.or (disjList l)

@[simp, grind =] lemma disjList_nil : (disjList ([] : List (IntFormula P))) = bot := rfl

@[simp, grind =] lemma disjList_cons (a : IntFormula P) (l : List (IntFormula P)) :
    disjList (a :: l) = a.or (disjList l) := rfl

/-- Variable set bound for `IntFormula.conjList`. -/
theorem varSet_conjList_subset {l : List (IntFormula P)} {T : Set P}
    (h : ∀ φ ∈ l, φ.varSet ⊆ T) : (conjList l).varSet ⊆ T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact Set.union_subset (h a List.mem_cons_self) (ih fun φ hφ ↦ h φ (List.mem_cons_of_mem a hφ))

/-- Variable set bound for `IntFormula.disjList`. -/
theorem varSet_disjList_subset {l : List (IntFormula P)} {T : Set P}
    (h : ∀ φ ∈ l, φ.varSet ⊆ T) : (disjList l).varSet ⊆ T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact Set.union_subset (h a List.mem_cons_self) (ih fun φ hφ ↦ h φ (List.mem_cons_of_mem a hφ))

/-- Provability introduction for `IntFormula.conjList`. -/
theorem intProvable_conjList {Δ : Set (IntFormula P)} {l : List (IntFormula P)}
    (h : ∀ φ ∈ l, IntProvable Δ φ) : IntProvable Δ (conjList l) := by
  induction l with
  | nil => exact IntProvable.top
  | cons a l ih =>
    exact IntProvable.and_intro (h a List.mem_cons_self)
      (ih fun φ hφ ↦ h φ (List.mem_cons_of_mem a hφ))

/-- Projection from `IntFormula.conjList` to any member formula. -/
theorem intProvable_conjList_imp_of_mem {Δ : Set (IntFormula P)} {l : List (IntFormula P)}
    {φ : IntFormula P} (hφ : φ ∈ l) : IntProvable Δ ((conjList l).imp φ) := by
  induction l with
  | nil => cases hφ
  | cons a l ih =>
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact IntProvable.axC1 _ (conjList l)
    · exact (IntProvable.axC2 a (conjList l)).imp_trans (ih hφ')

/-- Injection of any member formula into `IntFormula.disjList`. -/
theorem intProvable_imp_disjList_of_mem {Δ : Set (IntFormula P)} {l : List (IntFormula P)}
    {φ : IntFormula P} (hφ : φ ∈ l) : IntProvable Δ (φ.imp (disjList l)) := by
  induction l with
  | nil => cases hφ
  | cons a l ih =>
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact IntProvable.axD1 _ (disjList l)
    · exact (ih hφ').imp_trans (IntProvable.axD2 a (disjList l))

/-- Case elimination from `IntFormula.disjList`. -/
theorem intProvable_disjList_imp {Δ : Set (IntFormula P)} {l : List (IntFormula P)}
    {C : IntFormula P} (h : ∀ φ ∈ l, IntProvable Δ (φ.imp C)) :
    IntProvable Δ ((disjList l).imp C) := by
  induction l with
  | nil => exact IntProvable.axEFQ C
  | cons a l ih =>
    exact IntProvable.or_imp_iff.mpr
      ⟨h a List.mem_cons_self, ih fun φ hφ ↦ h φ (List.mem_cons_of_mem a hφ)⟩

/-- Helper: cut `insert ψ Δ ⊢_IPC E → C` with `insert E Δ ⊢_IPC ψ` to obtain `Δ ⊢_IPC E → C`. -/
theorem imp_of_insert_provable {Δ : Set (IntFormula P)} {E ψ C : IntFormula P}
    (hψ : IntProvable (insert E Δ) ψ) (hC : IntProvable (insert ψ Δ) (E.imp C)) :
    IntProvable Δ (E.imp C) := by
  rw [← IntProvable.insert_iff]
  have h1 : IntProvable (insert E Δ) (ψ.imp (E.imp C)) :=
    (IntProvable.insert_iff.mp hC).mono (Set.subset_insert E Δ)
  exact .mp (.mp h1 hψ) (.hyp (Set.mem_insert E Δ))

end ListConnectives

section MultisetCutHelpers
variable {P : Type u} [DecidableEq P]

/-- Splitting a cons equality `x ::ₘ Ω = Γ + Δ` between the two multiset summands. -/
theorem multiset_cons_eq_add_cases {x : IntFormula P} {Ω Γ Δ : Multiset (IntFormula P)}
    (h : x ::ₘ Ω = Γ + Δ) :
    (x ∈ Γ ∧ Ω = Γ.erase x + Δ) ∨ (x ∈ Δ ∧ Ω = Γ + Δ.erase x) := by
  have hx : x ∈ Γ + Δ := h ▸ Multiset.mem_cons_self x Ω
  rcases Multiset.mem_add.mp hx with hxΓ | hxΔ
  · refine Or.inl ⟨hxΓ, (Multiset.cons_inj_right x).mp ?_⟩
    rw [h, ← Multiset.cons_add, Multiset.cons_erase hxΓ]
  · refine Or.inr ⟨hxΔ, (Multiset.cons_inj_right x).mp ?_⟩
    rw [h, ← Multiset.add_cons, Multiset.cons_erase hxΔ]

/-- Multiset left-conjunction elimination helper for `IntProvable`. -/
theorem provable_of_multiset_andL {Δ : Multiset (IntFormula P)} {A B ψ : IntFormula P}
    (hmem : A.and B ∈ Δ)
    (h : IntProvable (multisetTheory (A ::ₘ B ::ₘ Δ.erase (A.and B))) ψ) :
    IntProvable (multisetTheory Δ) ψ :=
  h.of_forall_provable fun θ hθ ↦ by
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hE
    · exact IntProvable.and_elim_left (.hyp hmem)
    · exact IntProvable.and_elim_right (.hyp hmem)
    · exact .hyp (Multiset.mem_of_mem_erase hE)

/-- Multiset left-disjunction elimination helper for `IntProvable`. -/
theorem provable_of_multiset_orL {Δ : Multiset (IntFormula P)} {A B ψ : IntFormula P}
    (hmem : A.or B ∈ Δ)
    (h₁ : IntProvable (multisetTheory (A ::ₘ Δ.erase (A.or B))) ψ)
    (h₂ : IntProvable (multisetTheory (B ::ₘ Δ.erase (A.or B))) ψ) :
    IntProvable (multisetTheory Δ) ψ := by
  have hcut : ∀ X, IntProvable (multisetTheory (X ::ₘ Δ.erase (A.or B))) ψ →
      IntProvable (multisetTheory Δ) (X.imp ψ) := fun X hX ↦ by
    rw [← IntProvable.insert_iff]
    refine hX.mono fun θ hθ ↦ ?_
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hE
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Multiset.mem_of_mem_erase hE)
  exact IntProvable.or_elim (hcut A h₁) (hcut B h₂) (.hyp hmem)

/-- Multiset left atomic-implication elimination helper for `IntProvable`. -/
theorem provable_of_multiset_impLVar {Δ : Multiset (IntFormula P)} {p : P} {X ψ : IntFormula P}
    (hp : var p ∈ Δ) (hi : (var p).imp X ∈ Δ)
    (h : IntProvable (multisetTheory (var p ::ₘ X ::ₘ (Δ.erase (var p)).erase ((var p).imp X))) ψ) :
    IntProvable (multisetTheory Δ) ψ :=
  h.of_forall_provable fun θ hθ ↦ by
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hE
    · exact .hyp hp
    · exact .mp (.hyp hi) (.hyp hp)
    · exact .hyp (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hE))

/-- Multiset left conjunctive-implication elimination helper for `IntProvable`. -/
theorem provable_of_multiset_impLAnd {Δ : Multiset (IntFormula P)} {A B D ψ : IntFormula P}
    (hmem : (A.and B).imp D ∈ Δ)
    (h : IntProvable (multisetTheory ((A.imp (B.imp D)) ::ₘ Δ.erase ((A.and B).imp D))) ψ) :
    IntProvable (multisetTheory Δ) ψ :=
  h.of_forall_provable fun θ hθ ↦ by
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hE
    · exact IntProvable.and_imp_iff.mp (.hyp hmem)
    · exact .hyp (Multiset.mem_of_mem_erase hE)

/-- Multiset left disjunctive-implication elimination helper for `IntProvable`. -/
theorem provable_of_multiset_impLOr {Δ : Multiset (IntFormula P)} {A B D ψ : IntFormula P}
    (hmem : (A.or B).imp D ∈ Δ)
    (h : IntProvable (multisetTheory ((A.imp D) ::ₘ (B.imp D) ::ₘ Δ.erase ((A.or B).imp D))) ψ) :
    IntProvable (multisetTheory Δ) ψ :=
  h.of_forall_provable fun θ hθ ↦ by
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hE
    · exact (IntProvable.or_imp_iff.mp (.hyp hmem)).1
    · exact (IntProvable.or_imp_iff.mp (.hyp hmem)).2
    · exact .hyp (Multiset.mem_of_mem_erase hE)

/-- Multiset left nested-implication consequent derivation helper for `IntProvable`. -/
theorem provable_D_of_multiset_impLImp {Γ : Multiset (IntFormula P)}
    {X Y D α : IntFormula P} (hmem : ((X.imp Y).imp D) ∈ Γ)
    (hY : IntProvable (multisetTheory (X ::ₘ (Y.imp D) ::ₘ Γ.erase ((X.imp Y).imp D))) (α.imp Y)) :
    IntProvable (insert α (multisetTheory Γ)) D := by
  have hYD : IntProvable (insert α (multisetTheory Γ)) (Y.imp D) := by
    rw [← IntProvable.insert_iff]
    refine .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hmem))) ?_
    exact .mp (.axI1 Y X) (.hyp (Set.mem_insert _ _))
  have hXY : IntProvable (insert α (multisetTheory Γ)) (X.imp Y) := by
    rw [← IntProvable.insert_iff]
    refine .mp (hY.of_forall_provable fun θ hθ ↦ ?_)
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
    rcases hθ with rfl | rfl | hE
    · exact .hyp (Set.mem_insert _ _)
    · exact hYD.mono (Set.subset_insert _ _)
    · exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Multiset.mem_of_mem_erase hE)))
  exact .mp (.hyp (Set.mem_insert_of_mem _ hmem)) hXY

/-- Multiset left nested-implication cut helper for `IntProvable`. -/
theorem imp_of_multiset_impLImp {Δ : Multiset (IntFormula P)}
    {X Y Z E D : IntFormula P} (hmem : ((X.imp Y).imp Z) ∈ Δ)
    (h1 : IntProvable (multisetTheory (X ::ₘ (Y.imp Z) ::ₘ Δ.erase ((X.imp Y).imp Z))) (E.imp Y))
    (h2 : IntProvable (multisetTheory (Z ::ₘ Δ.erase ((X.imp Y).imp Z))) (E.imp D)) :
    IntProvable (multisetTheory Δ) (E.imp D) := by
  have hZ : IntProvable (insert E (multisetTheory Δ)) Z :=
    provable_D_of_multiset_impLImp hmem h1
  refine imp_of_insert_provable hZ (h2.mono fun θ hθ ↦ ?_)
  simp only [mem_multisetTheory_iff, Multiset.mem_cons] at hθ
  rcases hθ with rfl | hE
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Multiset.mem_of_mem_erase hE)

end MultisetCutHelpers
end IntFormula
