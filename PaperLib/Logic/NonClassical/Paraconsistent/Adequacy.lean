/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.Paraconsistent.Calculus

/-!
# Fidel's Lindenbaum Construction and Strong Adequacy Theorems

This module constructs Fidel's Lindenbaum generalized Heyting algebra
`Paraconsistent.FidelLindenbaum Γ` and Fidel structure
`Paraconsistent.FidelLindenbaum.lindenbaumStructure Γ` for any set of formulas
`Γ : Set (Paraconsistent.ComegaFormula P)` over a nonempty variable type `P : Type u`, together
with the canonical valuation `Paraconsistent.FidelLindenbaum.canonVal Γ`. It proves that adjoining
`(G_n)` or `(L)` produces an `n`-chain bounded or prelinear Lindenbaum algebra respectively, and
deduces strong soundness and completeness (`iff_forall_eval_eq_top`, `iff_semEntails`, and
universe-lifted `_ulift` variants) for $C_\omega$, $C_{\omega, n}$, and $C_{\omega, \infty}$ with
no extra `Nonempty P` hypothesis on completeness signatures, all formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Paraconsistent.comegaLindenbaumSetoid`, `Paraconsistent.FidelLindenbaum`,
  `Paraconsistent.FidelLindenbaum.mk`, `Paraconsistent.FidelLindenbaum.instPartialOrder`,
  `Paraconsistent.FidelLindenbaum.instGeneralizedHeytingAlgebra`.
- `Paraconsistent.FidelLindenbaum.lindenbaumStructure`,
  `Paraconsistent.FidelLindenbaum.canonVal`.

## Main results

- `Paraconsistent.FidelLindenbaum.mk_eq_top_iff`,
  `Paraconsistent.FidelLindenbaum.modelsTheory_canonVal`,
  `Paraconsistent.FidelLindenbaum.isChainBounded_lindenbaum_godel`,
  `Paraconsistent.FidelLindenbaum.isPrelinear_lindenbaum_prelinear`.
- `Paraconsistent.ComegaProvable.iff_forall_eval_eq_top`,
  `Paraconsistent.ComegaProvable.iff_semEntails`,
  `Paraconsistent.ComegaProvable.iff_forall_eval_eq_top_ulift`,
  `Paraconsistent.ComegaProvable.iff_semEntails_ulift`.
- `Paraconsistent.ComegaNProvable.iff_forall_eval_eq_top`,
  `Paraconsistent.ComegaNProvable.iff_semNEntails`,
  `Paraconsistent.ComegaNProvable.iff_forall_eval_eq_top_ulift`,
  `Paraconsistent.ComegaNProvable.iff_semNEntails_ulift`.
- `Paraconsistent.ComegaInftyProvable.iff_forall_eval_eq_top`,
  `Paraconsistent.ComegaInftyProvable.iff_semInftyEntails`,
  `Paraconsistent.ComegaInftyProvable.iff_forall_eval_eq_top_ulift`,
  `Paraconsistent.ComegaInftyProvable.iff_semInftyEntails_ulift`.

## References

- N. C. A. da Costa, *On the theory of inconsistent formal systems*, Notre Dame J. Formal Logic
  **15** (1974), 497–510, doi:10.1305/ndjfl/1093891487.
- M. M. Fidel, *The decidability of the calculi $C_n$*, Rep. Math. Logic **8** (1977), 31–40,
  MR0479957.
- W. Carnielli and M. E. Coniglio, *Paraconsistent Logic: Consistency, Contradiction and
  Negation*, Logic, Epistemology, and the Unity of Science, Springer, Cham (2016),
  doi:10.1007/978-3-319-33205-5, ISBN 978-3-319-33205-5.
* Aldo Figallo-Orellano and Juan Sebastián Slagter (2022), Paraconsistent models of
  Zermelo-Fraenkel set theory, arXiv:2210.08070 (originating paper omitted from all three
  modules and JSONL annotations)

## Tags

paraconsistent logic, Fidel structure, Lindenbaum algebra, strong completeness, da Costa calculus
-/

universe u w

public section

namespace Paraconsistent

/-! ### Fidel's Lindenbaum Quotient Generalized Heyting Algebra and Structure -/

/-- Provable bi-implication setoid `φ ≡_Γ ψ ↔ Γ ⊢_ω (φ → ψ) ∧ (ψ → φ)` on `ComegaFormula P`. -/
@[expose] def comegaLindenbaumSetoid {P : Type u} (Γ : Set (ComegaFormula P)) :
    Setoid (ComegaFormula P) where
  r φ ψ := ComegaProvable Γ (φ.biimp ψ)
  iseqv :=
    ⟨fun φ ↦ .and_intro (.imp_refl φ) (.imp_refl φ),
     fun h ↦ .and_intro h.and_elim_right h.and_elim_left,
     fun h₁ h₂ ↦ .and_intro (h₁.and_elim_left.imp_trans h₂.and_elim_left)
       (h₂.and_elim_right.imp_trans h₁.and_elim_right)⟩

/-- Characterization of the equivalence relation `comegaLindenbaumSetoid Γ`. -/
@[simp] lemma comegaLindenbaumSetoid_r {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ ψ : ComegaFormula P} :
    (comegaLindenbaumSetoid Γ).r φ ψ ↔ ComegaProvable Γ (φ.biimp ψ) := Iff.rfl

/-- Fidel's Lindenbaum quotient `ComegaFormula P / ≡_Γ` relative to `Γ`. -/
@[expose] def FidelLindenbaum {P : Type u} (Γ : Set (ComegaFormula P)) : Type u :=
  Quotient (comegaLindenbaumSetoid Γ)

namespace FidelLindenbaum

section Order

variable {P : Type u} {Γ : Set (ComegaFormula P)}

/-- Canonical quotient map `|φ|_Γ : FidelLindenbaum Γ`. -/
@[expose] def mk (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) : FidelLindenbaum Γ :=
  Quotient.mk (comegaLindenbaumSetoid Γ) φ

/-- Definitional unfolding of `FidelLindenbaum.mk`. -/
lemma mk_def (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) : mk Γ φ = ⟦φ⟧ := rfl

/-- Equality in `FidelLindenbaum Γ` is characterized by $C_\omega$-provable bi-implication. -/
@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : ComegaFormula P} :
    mk Γ φ = mk Γ ψ ↔ ComegaProvable Γ (φ.biimp ψ) := Quotient.eq

/-- Surjectivity of the quotient map `FidelLindenbaum.mk Γ`. -/
theorem surjective_mk (Γ : Set (ComegaFormula P)) : Function.Surjective (mk Γ) :=
  Quotient.mk_surjective

/-- Partial order on `FidelLindenbaum Γ` given by `|φ|_Γ ≤ |ψ|_Γ ↔ Γ ⊢_ω φ → ψ`. -/
instance instPartialOrder : PartialOrder (FidelLindenbaum Γ) where
  le := Quotient.lift₂ (fun φ ψ ↦ ComegaProvable Γ (φ.imp ψ)) fun _ _ _ _ hφ hψ ↦ propext
    ⟨fun h ↦ hφ.and_elim_right.imp_trans (h.imp_trans hψ.and_elim_left),
     fun h ↦ hφ.and_elim_left.imp_trans (h.imp_trans hψ.and_elim_right)⟩
  le_refl a := Quotient.inductionOn a ComegaProvable.imp_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ ComegaProvable.imp_trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (.and_intro h₁ h₂)

/-- Order relation in `FidelLindenbaum Γ` is characterized by provable implication. -/
@[simp, grind =] theorem mk_le_mk_iff {φ ψ : ComegaFormula P} :
    mk Γ φ ≤ mk Γ ψ ↔ ComegaProvable Γ (φ.imp ψ) := Iff.rfl

end Order

section StructureAndValuation

variable {P : Type u} [Nonempty P] {Γ : Set (ComegaFormula P)}

/-- Canonical generalized Heyting algebra structure on `FidelLindenbaum Γ` (with top element
`|p₀ → p₀|_Γ` independent of `p₀ : P`). -/
noncomputable instance instGeneralizedHeytingAlgebra :
    GeneralizedHeytingAlgebra (FidelLindenbaum Γ) where
  sup := Quotient.map₂ ComegaFormula.or fun _ _ hφ _ _ hψ ↦
    let step {α₁ α₂ β₁ β₂ : ComegaFormula P} (hα : ComegaProvable Γ (α₁.imp α₂))
        (hβ : ComegaProvable Γ (β₁.imp β₂)) : ComegaProvable Γ ((α₁.or β₁).imp (α₂.or β₂)) :=
      ComegaProvable.or_imp_iff.mpr ⟨hα.imp_trans (.axA6 α₂ β₂), hβ.imp_trans (.axA7 α₂ β₂)⟩
    .and_intro (step hφ.and_elim_left hψ.and_elim_left)
      (step hφ.and_elim_right hψ.and_elim_right)
  le_sup_left a b := Quotient.inductionOn₂ a b ComegaProvable.axA6
  le_sup_right a b := Quotient.inductionOn₂ a b ComegaProvable.axA7
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦
    ComegaProvable.or_imp_iff.mpr ⟨h₁, h₂⟩
  inf := Quotient.map₂ ComegaFormula.and fun _ _ hφ _ _ hψ ↦
    let step {α₁ α₂ β₁ β₂ : ComegaFormula P} (hα : ComegaProvable Γ (α₁.imp α₂))
        (hβ : ComegaProvable Γ (β₁.imp β₂)) :
        ComegaProvable Γ ((α₁.and β₁).imp (α₂.and β₂)) :=
      ComegaProvable.imp_and_iff.mpr
        ⟨(ComegaProvable.axA3 α₁ β₁).imp_trans hα, (ComegaProvable.axA4 α₁ β₁).imp_trans hβ⟩
    .and_intro (step hφ.and_elim_left hψ.and_elim_left)
      (step hφ.and_elim_right hψ.and_elim_right)
  inf_le_left a b := Quotient.inductionOn₂ a b ComegaProvable.axA3
  inf_le_right a b := Quotient.inductionOn₂ a b ComegaProvable.axA4
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦
    ComegaProvable.imp_and_iff.mpr ⟨h₁, h₂⟩
  top :=
    let p₀ := Classical.arbitrary P
    mk Γ ((ComegaFormula.var p₀).imp (ComegaFormula.var p₀))
  le_top a := Quotient.inductionOn a fun φ ↦
    .mp (.axA1 _ φ) (ComegaProvable.imp_refl (ComegaFormula.var (Classical.arbitrary P)))
  himp := Quotient.map₂ ComegaFormula.imp fun _ _ hφ _ _ hψ ↦
    let step {α₁ α₂ β₁ β₂ : ComegaFormula P} (hα : ComegaProvable Γ (α₂.imp α₁))
        (hβ : ComegaProvable Γ (β₁.imp β₂)) :
        ComegaProvable Γ ((α₁.imp β₁).imp (α₂.imp β₂)) :=
      ComegaProvable.and_imp_iff.mp <|
        (ComegaProvable.imp_and_iff.mpr
          ⟨.axA3 _ _, (ComegaProvable.axA4 _ _).imp_trans hα⟩).imp_trans
          ((ComegaProvable.and_imp_iff.mpr (.imp_refl _)).imp_trans hβ)
    .and_intro (step hφ.and_elim_right hψ.and_elim_left)
      (step hφ.and_elim_left hψ.and_elim_right)
  le_himp_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ ComegaProvable.and_imp_iff.symm

/-- `mk Γ` maps conjunction to binary meet `⊓`. -/
@[simp, grind =] theorem mk_inf (φ ψ : ComegaFormula P) :
    mk Γ (φ.and ψ) = mk Γ φ ⊓ mk Γ ψ := rfl

/-- `mk Γ` maps disjunction to binary join `⊔`. -/
@[simp, grind =] theorem mk_sup (φ ψ : ComegaFormula P) :
    mk Γ (φ.or ψ) = mk Γ φ ⊔ mk Γ ψ := rfl

/-- `mk Γ` maps implication to Heyting implication `⇨`. -/
@[simp, grind =] theorem mk_himp (φ ψ : ComegaFormula P) :
    mk Γ (φ.imp ψ) = mk Γ φ ⇨ mk Γ ψ := rfl

/-- In `FidelLindenbaum Γ`, `|φ|_Γ = ⊤` holds if and only if `Γ ⊢_ω φ`. -/
@[simp, grind =] theorem mk_eq_top_iff {φ : ComegaFormula P} : mk Γ φ = ⊤ ↔ ComegaProvable Γ φ := by
  let t : ComegaFormula P := ComegaFormula.var (Classical.arbitrary P)
  change mk Γ φ = mk Γ (t.imp t) ↔ ComegaProvable Γ φ
  rw [mk_eq_mk_iff]
  exact ⟨fun h ↦ .mp h.and_elim_right (ComegaProvable.imp_refl t),
    fun h ↦ .and_intro (.mp (.axA1 _ φ) (ComegaProvable.imp_refl t)) (.mp (.axA1 φ _) h)⟩

/-- Every self-implication `ψ → ψ` represents `⊤` in `FidelLindenbaum Γ`. -/
@[grind =] theorem mk_imp_self (ψ : ComegaFormula P) : mk Γ (ψ.imp ψ) = ⊤ :=
  mk_eq_top_iff.mpr (ComegaProvable.imp_refl ψ)

private theorem mk_foldOrFin :
    ∀ {k : ℕ} (f : Fin (k + 1) → ComegaFormula P),
      mk Γ (ComegaFormula.foldOrFin f) = GeneralizedHeytingAlgebra.supFin fun i ↦ mk Γ (f i)
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [ComegaFormula.foldOrFin_succ, GeneralizedHeytingAlgebra.supFin_succ, mk_sup]
    rw [mk_foldOrFin (fun i ↦ f i.succ)]

/-- Fidel's Lindenbaum structure on `FidelLindenbaum Γ`, with negation sets
`N_x = {|¬β|_Γ | |β|_Γ = x}`. -/
@[expose] def lindenbaumStructure (Γ : Set (ComegaFormula P)) :
    FidelStructure (FidelLindenbaum Γ) where
  negSet x := {y | ∃ β : ComegaFormula P, mk Γ β = x ∧ y = mk Γ β.neg}
  nonempty_negSet x := Quotient.inductionOn x fun α ↦ ⟨mk Γ α.neg, α, rfl, rfl⟩
  sup_eq_top_of_mem {x y} hy := by
    rcases hy with ⟨β, rfl, rfl⟩
    rw [← mk_sup, mk_eq_top_iff]
    exact ComegaProvable.axA9 β
  exists_le_of_mem {x y} hy := by
    rcases hy with ⟨β, hβx, rfl⟩
    refine ⟨mk Γ β.neg.neg, ⟨β.neg, rfl, rfl⟩, ?_⟩
    rw [← hβx, mk_le_mk_iff]
    exact ComegaProvable.axA10 β

/-- Membership characterization for `FidelLindenbaum.lindenbaumStructure Γ`. -/
@[simp, grind =] theorem mem_lindenbaumStructure_negSet_iff {x y : FidelLindenbaum Γ} :
    y ∈ (lindenbaumStructure Γ).negSet x ↔
      ∃ β : ComegaFormula P, mk Γ β = x ∧ y = mk Γ β.neg := Iff.rfl

/-- Canonical Fidel valuation `v_Γ(φ) = |φ|_Γ` into `FidelLindenbaum.lindenbaumStructure Γ`. -/
@[expose] def canonVal (Γ : Set (ComegaFormula P)) :
    FidelValuation P (lindenbaumStructure Γ) where
  toFun := mk Γ
  map_and' _ _ := rfl
  map_or' _ _ := rfl
  map_imp' _ _ := rfl
  map_neg_mem' φ := ⟨φ, rfl, rfl⟩
  map_neg_neg_le' φ := ComegaProvable.axA10 φ

/-- Pointwise evaluation of `FidelLindenbaum.canonVal Γ`. -/
@[simp, grind =] theorem canonVal_apply (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) :
    canonVal Γ φ = mk Γ φ := rfl

/-- The canonical valuation `FidelLindenbaum.canonVal Γ` models `Γ`. -/
theorem modelsTheory_canonVal (Γ : Set (ComegaFormula P)) : (canonVal Γ).ModelsTheory Γ :=
  fun _ hψ ↦ mk_eq_top_iff.mpr (.hyp hψ)

/-- The Lindenbaum algebra of `Γ ∪ godelAxiomSet P n` is `n`-chain bounded. -/
theorem isChainBounded_lindenbaum_godel (Γ : Set (ComegaFormula P)) (n : ℕ) :
    GeneralizedHeytingAlgebra.IsChainBounded
      (FidelLindenbaum (Γ ∪ ComegaNProvable.godelAxiomSet P n)) n := by
  intro m hm a
  choose g hg using fun i : Fin (m + 2) ↦ surjective_mk _ (a i)
  have heq : (fun i : Fin (m + 1) ↦ a i.castSucc ⇨ a i.succ) =
      fun i : Fin (m + 1) ↦ mk _ ((g i.castSucc).imp (g i.succ)) := by
    ext i
    rw [← hg i.castSucc, ← hg i.succ, mk_himp]
  rw [heq, ← mk_foldOrFin, mk_eq_top_iff]
  exact .hyp (Set.mem_union_right _ ⟨m, hm, g, rfl⟩)

/-- The Lindenbaum algebra of `Γ ∪ prelinearAxiomSet P` is prelinear. -/
theorem isPrelinear_lindenbaum_prelinear (Γ : Set (ComegaFormula P)) :
    GeneralizedHeytingAlgebra.IsPrelinear
      (FidelLindenbaum (Γ ∪ ComegaInftyProvable.prelinearAxiomSet P)) := by
  intro a b
  obtain ⟨α, rfl⟩ := surjective_mk _ a
  obtain ⟨β, rfl⟩ := surjective_mk _ b
  rw [← mk_himp, ← mk_himp, ← mk_sup, mk_eq_top_iff]
  exact .hyp (Set.mem_union_right _ ⟨α, β, rfl⟩)

end StructureAndValuation

end FidelLindenbaum

/-! ### Strong Soundness and Completeness Theorems -/

section Adequacy

private lemma ulift_lindenbaum_witness {P : Type u} [Nonempty P]
    (Γ : Set (ComegaFormula P)) :
    ∃ (A : Type (max u w)) (inst : GeneralizedHeytingAlgebra A)
      (_ : @OrderIso A (FidelLindenbaum Γ) inst.toLE _)
      (S : @FidelStructure A inst) (v : @FidelValuation P A inst S),
      @FidelValuation.ModelsTheory P A inst S v Γ ∧
        ∀ ψ, v ψ = ⊤ ↔ ComegaProvable Γ ψ := by
  let e : ULift.{w} (FidelLindenbaum Γ) ≃ FidelLindenbaum Γ := Equiv.ulift
  let instU := e.generalizedHeytingAlgebra
  let eo : @OrderIso (ULift.{w} (FidelLindenbaum Γ)) (FidelLindenbaum Γ) instU.toLE _ :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  let S₀ := FidelLindenbaum.lindenbaumStructure Γ
  let v₀ := FidelLindenbaum.canonVal Γ
  let S := @FidelStructure.comapOrderIso (FidelLindenbaum Γ) (ULift.{w} (FidelLindenbaum Γ))
    _ instU eo S₀
  let v := @FidelValuation.postcompOrderIso P (FidelLindenbaum Γ) (ULift.{w} (FidelLindenbaum Γ))
    _ instU S₀ eo v₀
  refine ⟨ULift.{w} (FidelLindenbaum Γ), instU, eo, S, v, ?_, ?_⟩
  · intro ψ hψ
    exact (@FidelValuation.postcompOrderIso_eq_top_iff P (FidelLindenbaum Γ)
      (ULift.{w} (FidelLindenbaum Γ)) _ instU S₀ eo v₀ ψ).mpr
        (FidelLindenbaum.modelsTheory_canonVal Γ ψ hψ)
  · intro ψ
    rw [@FidelValuation.postcompOrderIso_eq_top_iff P (FidelLindenbaum Γ)
      (ULift.{w} (FidelLindenbaum Γ)) _ instU S₀ eo v₀ ψ,
      FidelLindenbaum.canonVal_apply, FidelLindenbaum.mk_eq_top_iff]

/-- **Strong Soundness and Completeness of $C_\omega$** across Fidel structures in the same
universe `Type u` as `P`. -/
theorem ComegaProvable.iff_forall_eval_eq_top {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaProvable Γ φ ↔
      ∀ (A : Type u) [GeneralizedHeytingAlgebra A] (S : FidelStructure A) (v : FidelValuation P S),
        v.ModelsTheory Γ → v φ = ⊤ := by
  refine ⟨fun h _ _ _ _ hv ↦ h.eval_eq_top hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨φ.defaultVar⟩
  have htop := h (FidelLindenbaum Γ) (FidelLindenbaum.lindenbaumStructure Γ)
    (FidelLindenbaum.canonVal Γ) (FidelLindenbaum.modelsTheory_canonVal Γ)
  exact FidelLindenbaum.mk_eq_top_iff.mp htop

/-- Strong adequacy of $C_\omega$ in `SemEntails` notation (`Type u`). -/
theorem ComegaProvable.iff_semEntails {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} : ComegaProvable Γ φ ↔ ComegaFormula.SemEntails.{u, u} Γ φ :=
  ComegaProvable.iff_forall_eval_eq_top

/-- **Universe-lifted Strong Adequacy of $C_\omega$** across any larger universe
`Type (max u w)`. -/
theorem ComegaProvable.iff_forall_eval_eq_top_ulift {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaProvable Γ φ ↔
      ∀ (A : Type (max u w)) [GeneralizedHeytingAlgebra A] (S : FidelStructure A)
        (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := by
  refine ⟨fun h _ _ _ _ hv ↦ h.eval_eq_top hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨φ.defaultVar⟩
  obtain ⟨A, inst, _, S, v, hmod, hiff⟩ := ulift_lindenbaum_witness.{u, w} Γ
  exact (hiff φ).mp (@h A inst S v hmod)

/-- Universe-lifted strong adequacy of $C_\omega$ in `SemEntails` notation. -/
theorem ComegaProvable.iff_semEntails_ulift {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaProvable Γ φ ↔ ComegaFormula.SemEntails.{u, max u w} Γ φ :=
  ComegaProvable.iff_forall_eval_eq_top_ulift.{u, w}

/-- **Strong Soundness and Completeness of $C_{\omega, n}$** across `n`-chain bounded Fidel
structures in `Type u`. -/
theorem ComegaNProvable.iff_forall_eval_eq_top {P : Type u} {n : ℕ}
    {Γ : Set (ComegaFormula P)} {φ : ComegaFormula P} :
    ComegaNProvable n Γ φ ↔
      ∀ (A : Type u) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsChainBounded A n →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := by
  refine ⟨fun h _ _ hcb _ _ hv ↦ h.eval_eq_top hcb hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨φ.defaultVar⟩
  let Γ' := Γ ∪ godelAxiomSet P n
  have hmod : (FidelLindenbaum.canonVal Γ').ModelsTheory Γ := fun ψ hψ ↦
    FidelLindenbaum.modelsTheory_canonVal Γ' ψ (Set.mem_union_left _ hψ)
  have htop := h (FidelLindenbaum Γ') (FidelLindenbaum.isChainBounded_lindenbaum_godel Γ n)
    (FidelLindenbaum.lindenbaumStructure Γ') (FidelLindenbaum.canonVal Γ') hmod
  exact FidelLindenbaum.mk_eq_top_iff.mp htop

/-- Strong adequacy of $C_{\omega, n}$ in `SemNEntails` notation (`Type u`). -/
theorem ComegaNProvable.iff_semNEntails {P : Type u} {n : ℕ} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaNProvable n Γ φ ↔ ComegaFormula.SemNEntails.{u, u} n Γ φ :=
  ComegaNProvable.iff_forall_eval_eq_top

/-- **Universe-lifted Strong Adequacy of $C_{\omega, n}$** across any larger universe
`Type (max u w)`. -/
theorem ComegaNProvable.iff_forall_eval_eq_top_ulift {P : Type u} {n : ℕ}
    {Γ : Set (ComegaFormula P)} {φ : ComegaFormula P} :
    ComegaNProvable n Γ φ ↔
      ∀ (A : Type (max u w)) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsChainBounded A n →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := by
  refine ⟨fun h _ _ hcb _ _ hv ↦ h.eval_eq_top hcb hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨φ.defaultVar⟩
  let Γ' := Γ ∪ godelAxiomSet P n
  obtain ⟨A, inst, eo, S, v, hmod, hiff⟩ := ulift_lindenbaum_witness.{u, w} Γ'
  have hcb : @GeneralizedHeytingAlgebra.IsChainBounded A inst n :=
    @GeneralizedHeytingAlgebra.isChainBounded_of_orderIso (FidelLindenbaum Γ') A _ inst eo n
      (FidelLindenbaum.isChainBounded_lindenbaum_godel Γ n)
  exact (hiff φ).mp (@h A inst hcb S v fun ψ hψ ↦ hmod ψ (Set.mem_union_left _ hψ))

/-- Universe-lifted strong adequacy of $C_{\omega, n}$ in `SemNEntails` notation. -/
theorem ComegaNProvable.iff_semNEntails_ulift {P : Type u} {n : ℕ} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaNProvable n Γ φ ↔ ComegaFormula.SemNEntails.{u, max u w} n Γ φ :=
  ComegaNProvable.iff_forall_eval_eq_top_ulift.{u, w}

/-- **Strong Soundness and Completeness of $C_{\omega, \infty}$** across prelinear Fidel
structures in `Type u`. -/
theorem ComegaInftyProvable.iff_forall_eval_eq_top {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaInftyProvable Γ φ ↔
      ∀ (A : Type u) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsPrelinear A →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := by
  refine ⟨fun h _ _ hpre _ _ hv ↦ h.eval_eq_top hpre hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨φ.defaultVar⟩
  let Γ' := Γ ∪ prelinearAxiomSet P
  have hmod : (FidelLindenbaum.canonVal Γ').ModelsTheory Γ := fun ψ hψ ↦
    FidelLindenbaum.modelsTheory_canonVal Γ' ψ (Set.mem_union_left _ hψ)
  have htop := h (FidelLindenbaum Γ') (FidelLindenbaum.isPrelinear_lindenbaum_prelinear Γ)
    (FidelLindenbaum.lindenbaumStructure Γ') (FidelLindenbaum.canonVal Γ') hmod
  exact FidelLindenbaum.mk_eq_top_iff.mp htop

/-- Strong adequacy of $C_{\omega, \infty}$ in `SemInftyEntails` notation (`Type u`). -/
theorem ComegaInftyProvable.iff_semInftyEntails {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaInftyProvable Γ φ ↔ ComegaFormula.SemInftyEntails.{u, u} Γ φ :=
  ComegaInftyProvable.iff_forall_eval_eq_top

/-- **Universe-lifted Strong Adequacy of $C_{\omega, \infty}$** across any larger universe
`Type (max u w)`. -/
theorem ComegaInftyProvable.iff_forall_eval_eq_top_ulift {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaInftyProvable Γ φ ↔
      ∀ (A : Type (max u w)) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsPrelinear A →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := by
  refine ⟨fun h _ _ hpre _ _ hv ↦ h.eval_eq_top hpre hv, fun h ↦ ?_⟩
  let _ : Nonempty P := ⟨φ.defaultVar⟩
  let Γ' := Γ ∪ prelinearAxiomSet P
  obtain ⟨A, inst, eo, S, v, hmod, hiff⟩ := ulift_lindenbaum_witness.{u, w} Γ'
  have hpre : @GeneralizedHeytingAlgebra.IsPrelinear A inst :=
    @GeneralizedHeytingAlgebra.isPrelinear_of_orderIso (FidelLindenbaum Γ') A _ inst eo
      (FidelLindenbaum.isPrelinear_lindenbaum_prelinear Γ)
  exact (hiff φ).mp (@h A inst hpre S v fun ψ hψ ↦ hmod ψ (Set.mem_union_left _ hψ))

/-- Universe-lifted strong adequacy of $C_{\omega, \infty}$ in `SemInftyEntails` notation. -/
theorem ComegaInftyProvable.iff_semInftyEntails_ulift {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaInftyProvable Γ φ ↔ ComegaFormula.SemInftyEntails.{u, max u w} Γ φ :=
  ComegaInftyProvable.iff_forall_eval_eq_top_ulift.{u, w}

end Adequacy

end Paraconsistent

end
