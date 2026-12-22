module

public import PaperLib.Logic.Substructural.BunchedLogic.BaseExtension
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Heyting.Basic

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Embedding.Set

/-!
# Completeness of Base-Extension Semantics for Bunched Implications

This module proves the completeness (and full soundness-completeness equivalence) of the `LBI`
sequent calculus (`PaperLib.BunchedLogic.BIDeriv`) with respect to Base-extension Semantics
(`PaperLib.BunchedLogic.Bunch.BaseEntails`) for the Logic of Bunched Implications (`BI`) over any
infinite atomic proposition carrier `α : Type u`, under standard Lean axioms. It also develops
collapsed Heyting-algebra valuations for `BI` to establish unconditional syntactic consistency over
arbitrary carriers, sharpness of the cardinality hypothesis when the atom type is empty (`Fin 0`),
and non-derivability of Jankov's weak excluded middle over arbitrary atom carriers (and in
Base-extension Semantics over any `[Infinite α]`).

## Main declarations

- `PaperLib.BunchedLogic.Bunch.BaseEntails.biDeriv`: completeness of `LBI` with respect to
  Base-extension Semantics over any `[Infinite α]`.
- `PaperLib.BunchedLogic.biDeriv_iff_baseEntails`: soundness and completeness equivalence
  `BIDeriv Γ φ ↔ Γ.BaseEntails φ` over any `[Infinite α]`.
- `PaperLib.BunchedLogic.BIFormula.evalHeyting`, `PaperLib.BunchedLogic.Bunch.evalHeyting`,
  `PaperLib.BunchedLogic.BIDeriv.evalHeyting_le`: collapsed Heyting-algebra evaluation of formulas
  and bunches, and soundness of `BIDeriv` in arbitrary Heyting algebras.
- `PaperLib.BunchedLogic.not_biDeriv_addUnit_bot_univ`: unconditional syntactic consistency
  `¬ BIDeriv .addUnit .bot` over arbitrary (possibly empty) atom types `α : Type u`.
- `PaperLib.BunchedLogic.baseEntails_addUnit_bot_of_isEmpty`,
  `PaperLib.BunchedLogic.baseEntails_addUnit_bot_fin0`,
  `PaperLib.BunchedLogic.not_biDeriv_addUnit_bot_fin0`: vacuous semantic validity of `.bot` on
  empty atom carriers versus syntactic unprovability, showing completeness fails without
  `[Infinite α]`.
- `PaperLib.BunchedLogic.not_biDeriv_addUnit_jankov`,
  `PaperLib.BunchedLogic.not_baseEntails_addUnit_jankov`,
  `PaperLib.BunchedLogic.not_biDeriv_addUnit_jankov_fin1`,
  `PaperLib.BunchedLogic.not_baseEntails_addUnit_jankov_nat`: refutation of Jankov's weak excluded
  middle `¬ p ∨ ¬¬ p` in the five-element Heyting algebra (for any `p : α`) and in Base-extension
  Semantics (for any `[Infinite α]` and `p : α`), together with specializations to `Fin 1` and `ℕ`.

## References

- O'Hearn and Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. 5(2):215–244, 1999.
- Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series
  26, Springer, 2002.
- Gheorghiu, Gu, and Pym, *Proof-theoretic Semantics for the Logic of Bunched Implications*,
  Studia Logica, 2025, DOI `10.1007/s11225-025-10202-z`.
* Alexander V. Gheorghiu, Tao Gu, David J. Pym, *Inferentialist Resource Semantics*,
  arXiv:2402.09217 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.BunchedLogic

/-! ### Simulating Atomic Base and Completeness Proof -/

section SimulatingBase

private def encodeBIFormula {α : Type*} (idx : α → ℕ) : BIFormula α → ℕ
  | .var p => Nat.pair 0 (idx p)
  | .top => Nat.pair 1 0
  | .bot => Nat.pair 2 0
  | .mtop => Nat.pair 3 0
  | .and φ ψ => Nat.pair 4 (Nat.pair (encodeBIFormula idx φ) (encodeBIFormula idx ψ))
  | .or φ ψ => Nat.pair 5 (Nat.pair (encodeBIFormula idx φ) (encodeBIFormula idx ψ))
  | .imp φ ψ => Nat.pair 6 (Nat.pair (encodeBIFormula idx φ) (encodeBIFormula idx ψ))
  | .mand φ ψ => Nat.pair 7 (Nat.pair (encodeBIFormula idx φ) (encodeBIFormula idx ψ))
  | .wand φ ψ => Nat.pair 8 (Nat.pair (encodeBIFormula idx φ) (encodeBIFormula idx ψ))

private lemma encodeBIFormula_bin_inj {α : Type*} {idx : α → ℕ} {t : ℕ}
    {φ₁ φ₂ ψ₁ ψ₂ : BIFormula α}
    (h : Nat.pair t (Nat.pair (encodeBIFormula idx φ₁) (encodeBIFormula idx φ₂)) =
         Nat.pair t (Nat.pair (encodeBIFormula idx ψ₁) (encodeBIFormula idx ψ₂))) :
    encodeBIFormula idx φ₁ = encodeBIFormula idx ψ₁ ∧
      encodeBIFormula idx φ₂ = encodeBIFormula idx ψ₂ :=
  Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2

private lemma encodeBIFormula_injective {α : Type*} {idx : α → ℕ}
    (hidx : Function.Injective idx) : Function.Injective (encodeBIFormula idx) := by
  intro φ
  induction φ with
  | var p =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case var q => exact congrArg BIFormula.var (hidx (Nat.pair_eq_pair.mp h).2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | top =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case top => rfl
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | bot =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case bot => rfl
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | mtop =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case mtop => rfl
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | and _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case and _ _ =>
        have h' := encodeBIFormula_bin_inj h
        exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | or _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case or _ _ =>
        have h' := encodeBIFormula_bin_inj h
        exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | imp _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case imp _ _ =>
        have h' := encodeBIFormula_bin_inj h
        exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | mand _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case mand _ _ =>
        have h' := encodeBIFormula_bin_inj h
        exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)
  | wand _ _ ih₁ ih₂ =>
      intro ψ h; cases ψ <;> simp only [encodeBIFormula] at h
      case wand _ _ =>
        have h' := encodeBIFormula_bin_inj h
        exact congrArg₂ _ (ih₁ h'.1) (ih₂ h'.2)
      all_goals exact absurd (Nat.pair_eq_pair.mp h).1 (by decide)

private lemma exists_map_subtype_of_varFinset_subset {α : Type u} [DecidableEq α]
    (V₀ : Finset α) (φ : BIFormula α) (h : φ.varFinset ⊆ V₀) :
    ∃ φ₀ : BIFormula V₀, φ₀.map Subtype.val = φ := by
  induction φ with
  | var p => exact ⟨.var ⟨p, h (Finset.mem_singleton_self p)⟩, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | bot => exact ⟨.bot, rfl⟩
  | mtop => exact ⟨.mtop, rfl⟩
  | and _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.and a b, rfl⟩
  | or _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.or a b, rfl⟩
  | imp _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.imp a b, rfl⟩
  | mand _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.mand a b, rfl⟩
  | wand _ _ ih₁ ih₂ =>
      obtain ⟨a, rfl⟩ := ih₁ (Finset.Subset.trans Finset.subset_union_left h)
      obtain ⟨b, rfl⟩ := ih₂ (Finset.Subset.trans Finset.subset_union_right h)
      exact ⟨.wand a b, rfl⟩

private lemma exists_bunch_map_subtype {α : Type u} [DecidableEq α]
    (V₀ : Finset α) (Γ : Bunch (BIFormula α))
    (h : ∀ ψ ∈ Γ.leafFinset, ψ.varFinset ⊆ V₀) :
    ∃ Γ₀ : Bunch (BIFormula V₀), Γ₀.map (BIFormula.map Subtype.val) = Γ := by
  induction Γ with
  | leaf ψ =>
      obtain ⟨ψ₀, rfl⟩ := exists_map_subtype_of_varFinset_subset V₀ ψ
        (h ψ (by simp [Bunch.leafFinset_leaf]))
      exact ⟨.leaf ψ₀, rfl⟩
  | addUnit => exact ⟨.addUnit, rfl⟩
  | mulUnit => exact ⟨.mulUnit, rfl⟩
  | add Δ₁ Δ₂ ih₁ ih₂ =>
      obtain ⟨Δ₁₀, rfl⟩ := ih₁ (fun ψ hψ ↦ h ψ (by simp [Bunch.leafFinset_add, hψ]))
      obtain ⟨Δ₂₀, rfl⟩ := ih₂ (fun ψ hψ ↦ h ψ (by simp [Bunch.leafFinset_add, hψ]))
      exact ⟨.add Δ₁₀ Δ₂₀, rfl⟩
  | mul Δ₁ Δ₂ ih₁ ih₂ =>
      obtain ⟨Δ₁₀, rfl⟩ := ih₁ (fun ψ hψ ↦ h ψ (by simp [Bunch.leafFinset_mul, hψ]))
      obtain ⟨Δ₂₀, rfl⟩ := ih₂ (fun ψ hψ ↦ h ψ (by simp [Bunch.leafFinset_mul, hψ]))
      exact ⟨.mul Δ₁₀ Δ₂₀, rfl⟩

private lemma fresh_ne_coe {α : Type u} {V₀ : Finset α}
    (fresh : ℕ ↪ ↑((Set.univ : Set α) \ (V₀ : Set α))) (v : V₀) (n : ℕ) :
    v.val ≠ (fresh n).val := by
  intro hEq
  have hv : (fresh n).val ∈ (V₀ : Set α) := hEq ▸ v.property
  exact (fresh n).property.2 hv

private inductive SimRuleCode (α : Type u) (V₀ : Type*) where
  | topR
  | topL (U : BunchContext α) (p : α)
  | mtopR
  | mtopL (U : BunchContext α) (p : α)
  | botL (U : BunchContext α) (p : α)
  | andR (S₁ S₂ : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | andL (U : BunchContext α) (ψ₁ ψ₂ : BIFormula V₀) (p : α)
  | mandR (S₁ S₂ : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | mandL (U : BunchContext α) (ψ₁ ψ₂ : BIFormula V₀) (p : α)
  | orR₁ (S : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | orR₂ (S : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | orL (U : BunchContext α) (ψ₁ ψ₂ : BIFormula V₀) (p : α)
  | impR (S : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | impE (S U : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | wandR (S : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)
  | wandE (S U : Bunch α) (ψ₁ ψ₂ : BIFormula V₀)

private def SimRuleCode.toRule {α : Type u} {V₀ : Type*} (atomOf : BIFormula V₀ → α) :
    SimRuleCode α V₀ → BunchAtomicRule α
  | .topR => BunchAtomicRule.axiomRule .addUnit (atomOf .top)
  | .topL U p =>
      BunchAtomicRule.rule (U.fill (.leaf (atomOf .top))) p [(U.fill .addUnit, p)]
  | .mtopR => BunchAtomicRule.axiomRule .mulUnit (atomOf .mtop)
  | .mtopL U p =>
      BunchAtomicRule.rule (U.fill (.leaf (atomOf .mtop))) p [(U.fill .mulUnit, p)]
  | .botL U p => BunchAtomicRule.axiomRule (U.fill (.leaf (atomOf .bot))) p
  | .andR S₁ S₂ ψ₁ ψ₂ =>
      BunchAtomicRule.rule (.add S₁ S₂) (atomOf (.and ψ₁ ψ₂))
        [(S₁, atomOf ψ₁), (S₂, atomOf ψ₂)]
  | .andL U ψ₁ ψ₂ p =>
      BunchAtomicRule.rule (U.fill (.leaf (atomOf (.and ψ₁ ψ₂)))) p
        [(U.fill (.add (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂))), p)]
  | .mandR S₁ S₂ ψ₁ ψ₂ =>
      BunchAtomicRule.rule (.mul S₁ S₂) (atomOf (.mand ψ₁ ψ₂))
        [(S₁, atomOf ψ₁), (S₂, atomOf ψ₂)]
  | .mandL U ψ₁ ψ₂ p =>
      BunchAtomicRule.rule (U.fill (.leaf (atomOf (.mand ψ₁ ψ₂)))) p
        [(U.fill (.mul (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂))), p)]
  | .orR₁ S ψ₁ ψ₂ =>
      BunchAtomicRule.rule S (atomOf (.or ψ₁ ψ₂)) [(S, atomOf ψ₁)]
  | .orR₂ S ψ₁ ψ₂ =>
      BunchAtomicRule.rule S (atomOf (.or ψ₁ ψ₂)) [(S, atomOf ψ₂)]
  | .orL U ψ₁ ψ₂ p =>
      BunchAtomicRule.rule (U.fill (.leaf (atomOf (.or ψ₁ ψ₂)))) p
        [(U.fill (.leaf (atomOf ψ₁)), p), (U.fill (.leaf (atomOf ψ₂)), p)]
  | .impR S ψ₁ ψ₂ =>
      BunchAtomicRule.rule S (atomOf (.imp ψ₁ ψ₂)) [(.add S (.leaf (atomOf ψ₁)), atomOf ψ₂)]
  | .impE S U ψ₁ ψ₂ =>
      BunchAtomicRule.rule (.add S U) (atomOf ψ₂)
        [(S, atomOf (.imp ψ₁ ψ₂)), (U, atomOf ψ₁)]
  | .wandR S ψ₁ ψ₂ =>
      BunchAtomicRule.rule S (atomOf (.wand ψ₁ ψ₂)) [(.mul S (.leaf (atomOf ψ₁)), atomOf ψ₂)]
  | .wandE S U ψ₁ ψ₂ =>
      BunchAtomicRule.rule (.mul S U) (atomOf ψ₂)
        [(S, atomOf (.wand ψ₁ ψ₂)), (U, atomOf ψ₁)]

private lemma sim_iff {α : Type u} {V₀ : Finset α}
    (atomOf : BIFormula V₀ → α) (hatomVar : ∀ v : V₀, atomOf (.var v) = v.val)
    (ψ : BIFormula V₀) :
    ∀ {X : BunchAtomicBase α}, Set.range (SimRuleCode.toRule atomOf) ⊆ X →
      ∀ S : Bunch α,
        (ψ.map Subtype.val).BaseSupports X S ↔ BunchBaseDerives X S (atomOf ψ) := by
  induction ψ with
  | var v =>
      intro X _ S
      simp [hatomVar v]
  | top =>
      intro X hX S
      rw [BIFormula.map_top, BIFormula.baseSupports_top]
      constructor
      · intro h
        have htop : BunchBaseDerives X .addUnit (atomOf .top) :=
          BunchBaseDerives.initial (hX ⟨.topR, rfl⟩)
        simpa [BunchContext.fill_hole] using
          h X Set.Subset.rfl .hole (atomOf .top) (by simpa [BunchContext.fill_hole] using htop)
      · intro hS X' hXX' U p hU
        have hrule : BunchBaseDerives X' (U.fill (.leaf (atomOf .top))) p :=
          BunchBaseDerives.rule (hX.trans hXX' ⟨.topL U p, rfl⟩) (by simpa using hU)
        exact BunchBaseDerives.cut U S (hS.mono_base hXX') hrule
  | mtop =>
      intro X hX S
      rw [BIFormula.map_mtop, BIFormula.baseSupports_mtop]
      constructor
      · intro h
        have hmtop : BunchBaseDerives X .mulUnit (atomOf .mtop) :=
          BunchBaseDerives.initial (hX ⟨.mtopR, rfl⟩)
        simpa [BunchContext.fill_hole] using
          h X Set.Subset.rfl .hole (atomOf .mtop) (by simpa [BunchContext.fill_hole] using hmtop)
      · intro hS X' hXX' U p hU
        have hrule : BunchBaseDerives X' (U.fill (.leaf (atomOf .mtop))) p :=
          BunchBaseDerives.rule (hX.trans hXX' ⟨.mtopL U p, rfl⟩) (by simpa using hU)
        exact BunchBaseDerives.cut U S (hS.mono_base hXX') hrule
  | bot =>
      intro X hX S
      rw [BIFormula.map_bot, BIFormula.baseSupports_bot]
      constructor
      · intro h
        simpa [BunchContext.fill_hole] using h .hole (atomOf .bot)
      · intro hS U p
        have hbot : BunchBaseDerives X (U.fill (.leaf (atomOf .bot))) p :=
          BunchBaseDerives.initial (hX ⟨.botL U p, rfl⟩)
        exact BunchBaseDerives.cut U S hS hbot
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro X hX S
      rw [BIFormula.map_and, BIFormula.baseSupports_and]
      constructor
      · intro h
        have hmain := h X Set.Subset.rfl .hole (atomOf (.and ψ₁ ψ₂))
        simp only [BunchContext.fill_hole] at hmain
        apply hmain
        intro Y hXY V ⟨Q₁, Q₂, hVQ₁, hVQ₂, hQ₁, hQ₂⟩
        have hY : Set.range (SimRuleCode.toRule atomOf) ⊆ Y := hX.trans hXY
        have h₁ : BunchBaseDerives Y Q₁ (atomOf ψ₁) := (ih₁ hY Q₁).mp hQ₁
        have h₂ : BunchBaseDerives Y Q₂ (atomOf ψ₂) := (ih₂ hY Q₂).mp hQ₂
        have hand : BunchBaseDerives Y (.add Q₁ Q₂) (atomOf (.and ψ₁ ψ₂)) :=
          BunchBaseDerives.rule (hY ⟨.andR Q₁ Q₂ ψ₁ ψ₂, rfl⟩) (by
            intro pr hpr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
            rcases hpr with rfl | rfl
            · exact h₁
            · exact h₂)
        have hVV : BunchBaseDerives Y (.add V V) (atomOf (.and ψ₁ ψ₂)) :=
          hand.of_bunchExt (BunchExt.add_mono hVQ₁ hVQ₂)
        simpa [BunchContext.fill_hole] using BunchBaseDerives.cont .hole V hVV
      · intro hS X' hXX' U p hprem
        have hX' : Set.range (SimRuleCode.toRule atomOf) ⊆ X' := hX.trans hXX'
        have h₁ : (ψ₁.map Subtype.val).BaseSupports X' (.leaf (atomOf ψ₁)) :=
          (ih₁ hX' (.leaf (atomOf ψ₁))).mpr (BunchBaseDerives.taut (atomOf ψ₁))
        have h₂ : (ψ₂.map Subtype.val).BaseSupports X' (.leaf (atomOf ψ₂)) :=
          (ih₂ hX' (.leaf (atomOf ψ₂))).mpr (BunchBaseDerives.taut (atomOf ψ₂))
        have hU : BunchBaseDerives X' (U.fill (.add (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂)))) p :=
          hprem X' Set.Subset.rfl (.add (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂)))
            ⟨.leaf (atomOf ψ₁), .leaf (atomOf ψ₂),
              BunchExt.add_left _ _, BunchExt.add_right _ _, h₁, h₂⟩
        have hrule : BunchBaseDerives X' (U.fill (.leaf (atomOf (.and ψ₁ ψ₂)))) p :=
          BunchBaseDerives.rule (hX' ⟨.andL U ψ₁ ψ₂ p, rfl⟩) (by simpa using hU)
        exact BunchBaseDerives.cut U S (hS.mono_base hXX') hrule
  | mand ψ₁ ψ₂ ih₁ ih₂ =>
      intro X hX S
      rw [BIFormula.map_mand, BIFormula.baseSupports_mand]
      constructor
      · intro h
        have hmain := h X Set.Subset.rfl .hole (atomOf (.mand ψ₁ ψ₂))
        simp only [BunchContext.fill_hole] at hmain
        apply hmain
        intro Y hXY V ⟨Q₁, Q₂, hV, hQ₁, hQ₂⟩
        have hY : Set.range (SimRuleCode.toRule atomOf) ⊆ Y := hX.trans hXY
        have h₁ : BunchBaseDerives Y Q₁ (atomOf ψ₁) := (ih₁ hY Q₁).mp hQ₁
        have h₂ : BunchBaseDerives Y Q₂ (atomOf ψ₂) := (ih₂ hY Q₂).mp hQ₂
        have hmand : BunchBaseDerives Y (.mul Q₁ Q₂) (atomOf (.mand ψ₁ ψ₂)) :=
          BunchBaseDerives.rule (hY ⟨.mandR Q₁ Q₂ ψ₁ ψ₂, rfl⟩) (by
            intro pr hpr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
            rcases hpr with rfl | rfl
            · exact h₁
            · exact h₂)
        exact hmand.of_bunchExt hV
      · intro hS X' hXX' U p hprem
        have hX' : Set.range (SimRuleCode.toRule atomOf) ⊆ X' := hX.trans hXX'
        have h₁ : (ψ₁.map Subtype.val).BaseSupports X' (.leaf (atomOf ψ₁)) :=
          (ih₁ hX' (.leaf (atomOf ψ₁))).mpr (BunchBaseDerives.taut (atomOf ψ₁))
        have h₂ : (ψ₂.map Subtype.val).BaseSupports X' (.leaf (atomOf ψ₂)) :=
          (ih₂ hX' (.leaf (atomOf ψ₂))).mpr (BunchBaseDerives.taut (atomOf ψ₂))
        have hU : BunchBaseDerives X' (U.fill (.mul (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂)))) p :=
          hprem X' Set.Subset.rfl (.mul (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂)))
            ⟨.leaf (atomOf ψ₁), .leaf (atomOf ψ₂), BunchExt.refl _, h₁, h₂⟩
        have hrule : BunchBaseDerives X' (U.fill (.leaf (atomOf (.mand ψ₁ ψ₂)))) p :=
          BunchBaseDerives.rule (hX' ⟨.mandL U ψ₁ ψ₂ p, rfl⟩) (by simpa using hU)
        exact BunchBaseDerives.cut U S (hS.mono_base hXX') hrule
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro X hX S
      rw [BIFormula.map_or, BIFormula.baseSupports_or]
      constructor
      · intro h
        have hmain := h X Set.Subset.rfl .hole (atomOf (.or ψ₁ ψ₂))
        simp only [BunchContext.fill_hole] at hmain
        apply hmain
        · intro Y hXY V hV
          have hY : Set.range (SimRuleCode.toRule atomOf) ⊆ Y := hX.trans hXY
          exact BunchBaseDerives.rule (hY ⟨.orR₁ V ψ₁ ψ₂, rfl⟩)
            (by simpa using (ih₁ hY V).mp hV)
        · intro Y hXY V hV
          have hY : Set.range (SimRuleCode.toRule atomOf) ⊆ Y := hX.trans hXY
          exact BunchBaseDerives.rule (hY ⟨.orR₂ V ψ₁ ψ₂, rfl⟩)
            (by simpa using (ih₂ hY V).mp hV)
      · intro hS X' hXX' U p h₁ h₂
        have hX' : Set.range (SimRuleCode.toRule atomOf) ⊆ X' := hX.trans hXX'
        have hsup₁ : (ψ₁.map Subtype.val).BaseSupports X' (.leaf (atomOf ψ₁)) :=
          (ih₁ hX' (.leaf (atomOf ψ₁))).mpr (BunchBaseDerives.taut (atomOf ψ₁))
        have hsup₂ : (ψ₂.map Subtype.val).BaseSupports X' (.leaf (atomOf ψ₂)) :=
          (ih₂ hX' (.leaf (atomOf ψ₂))).mpr (BunchBaseDerives.taut (atomOf ψ₂))
        have hU₁ : BunchBaseDerives X' (U.fill (.leaf (atomOf ψ₁))) p :=
          h₁ X' Set.Subset.rfl (.leaf (atomOf ψ₁)) hsup₁
        have hU₂ : BunchBaseDerives X' (U.fill (.leaf (atomOf ψ₂))) p :=
          h₂ X' Set.Subset.rfl (.leaf (atomOf ψ₂)) hsup₂
        have hrule : BunchBaseDerives X' (U.fill (.leaf (atomOf (.or ψ₁ ψ₂)))) p :=
          BunchBaseDerives.rule (hX' ⟨.orL U ψ₁ ψ₂ p, rfl⟩) (by
            intro pr hpr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
            rcases hpr with rfl | rfl
            · exact hU₁
            · exact hU₂)
        exact BunchBaseDerives.cut U S (hS.mono_base hXX') hrule
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro X hX S
      rw [BIFormula.map_imp, BIFormula.baseSupports_imp]
      constructor
      · intro h
        have h₁ : (ψ₁.map Subtype.val).BaseSupports X (.leaf (atomOf ψ₁)) :=
          (ih₁ hX (.leaf (atomOf ψ₁))).mpr (BunchBaseDerives.taut (atomOf ψ₁))
        have h₂ : BunchBaseDerives X (.add S (.leaf (atomOf ψ₁))) (atomOf ψ₂) :=
          (ih₂ hX (.add S (.leaf (atomOf ψ₁)))).mp
            (h X Set.Subset.rfl (.leaf (atomOf ψ₁)) h₁)
        exact BunchBaseDerives.rule (hX ⟨.impR S ψ₁ ψ₂, rfl⟩) (by simpa using h₂)
      · intro hS X' hXX' U hU
        have hX' : Set.range (SimRuleCode.toRule atomOf) ⊆ X' := hX.trans hXX'
        have hU' : BunchBaseDerives X' U (atomOf ψ₁) := (ih₁ hX' U).mp hU
        have hder : BunchBaseDerives X' (.add S U) (atomOf ψ₂) :=
          BunchBaseDerives.rule (hX' ⟨.impE S U ψ₁ ψ₂, rfl⟩) (by
            intro pr hpr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
            rcases hpr with rfl | rfl
            · exact hS.mono_base hXX'
            · exact hU')
        exact (ih₂ hX' (.add S U)).mpr hder
  | wand ψ₁ ψ₂ ih₁ ih₂ =>
      intro X hX S
      rw [BIFormula.map_wand, BIFormula.baseSupports_wand]
      constructor
      · intro h
        have h₁ : (ψ₁.map Subtype.val).BaseSupports X (.leaf (atomOf ψ₁)) :=
          (ih₁ hX (.leaf (atomOf ψ₁))).mpr (BunchBaseDerives.taut (atomOf ψ₁))
        have h₂ : BunchBaseDerives X (.mul S (.leaf (atomOf ψ₁))) (atomOf ψ₂) :=
          (ih₂ hX (.mul S (.leaf (atomOf ψ₁)))).mp
            (h X Set.Subset.rfl (.leaf (atomOf ψ₁)) h₁)
        exact BunchBaseDerives.rule (hX ⟨.wandR S ψ₁ ψ₂, rfl⟩) (by simpa using h₂)
      · intro hS X' hXX' U hU
        have hX' : Set.range (SimRuleCode.toRule atomOf) ⊆ X' := hX.trans hXX'
        have hU' : BunchBaseDerives X' U (atomOf ψ₁) := (ih₁ hX' U).mp hU
        have hder : BunchBaseDerives X' (.mul S U) (atomOf ψ₂) :=
          BunchBaseDerives.rule (hX' ⟨.wandE S U ψ₁ ψ₂, rfl⟩) (by
            intro pr hpr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
            rcases hpr with rfl | rfl
            · exact hS.mono_base hXX'
            · exact hU')
        exact (ih₂ hX' (.mul S U)).mpr hder

private lemma bunch_simBase_supports {α : Type u} {V₀ : Finset α}
    (atomOf : BIFormula V₀ → α) (hatomVar : ∀ v : V₀, atomOf (.var v) = v.val)
    (Γ₀ : Bunch (BIFormula V₀)) :
    (Γ₀.map (BIFormula.map Subtype.val)).BaseSupports
      (Set.range (SimRuleCode.toRule atomOf)) (Γ₀.map atomOf) := by
  induction Γ₀ with
  | leaf ψ =>
      simp only [Bunch.map_leaf, Bunch.baseSupports_leaf]
      exact (sim_iff atomOf hatomVar ψ Set.Subset.rfl (.leaf (atomOf ψ))).mpr
        (BunchBaseDerives.taut (atomOf ψ))
  | addUnit =>
      simp [Bunch.baseSupports_addUnit]
  | mulUnit =>
      simp only [Bunch.map_mulUnit, Bunch.baseSupports_mulUnit]
      exact BunchExt.refl .mulUnit
  | add Δ₁ Δ₂ ih₁ ih₂ =>
      simp only [Bunch.map_add, Bunch.baseSupports_add]
      exact ⟨Δ₁.map atomOf, Δ₂.map atomOf,
        BunchExt.add_left _ _, BunchExt.add_right _ _, ih₁, ih₂⟩
  | mul Δ₁ Δ₂ ih₁ ih₂ =>
      simp only [Bunch.map_mul, Bunch.baseSupports_mul]
      exact ⟨Δ₁.map atomOf, Δ₂.map atomOf, BunchExt.refl _, ih₁, ih₂⟩

private lemma simRuleCode_sound {α : Type u} {V₀ : Finset α}
    (atomOf : BIFormula V₀ → α) (d : α → BIFormula α)
    (hd : ∀ ψ : BIFormula V₀, d (atomOf ψ) = ψ.map Subtype.val)
    (c : SimRuleCode α V₀)
    (hpre : ∀ pr ∈ (c.toRule atomOf).premises, BIDeriv (pr.1.map d) (d pr.2)) :
    BIDeriv ((c.toRule atomOf).ant.map d) (d (c.toRule atomOf).concl) := by
  cases c with
  | topR =>
      simp only [SimRuleCode.toRule, BunchAtomicRule.axiomRule_ant,
        BunchAtomicRule.axiomRule_concl, Bunch.map_addUnit, hd .top, BIFormula.map_top]
      exact BIDeriv.topR
  | topL U p =>
      have h₁ := hpre (U.fill .addUnit, p) (by simp [SimRuleCode.toRule])
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        ← BunchContext.map_fill, Bunch.map_leaf, hd .top, BIFormula.map_top]
      rw [← BunchContext.map_fill, Bunch.map_addUnit] at h₁
      exact BIDeriv.topL (U.map d) h₁
  | mtopR =>
      simp only [SimRuleCode.toRule, BunchAtomicRule.axiomRule_ant,
        BunchAtomicRule.axiomRule_concl, Bunch.map_mulUnit, hd .mtop, BIFormula.map_mtop]
      exact BIDeriv.mtopR
  | mtopL U p =>
      have h₁ := hpre (U.fill .mulUnit, p) (by simp [SimRuleCode.toRule])
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        ← BunchContext.map_fill, Bunch.map_leaf, hd .mtop, BIFormula.map_mtop]
      rw [← BunchContext.map_fill, Bunch.map_mulUnit] at h₁
      exact BIDeriv.mtopL (U.map d) h₁
  | botL U p =>
      simp only [SimRuleCode.toRule, BunchAtomicRule.axiomRule_ant,
        BunchAtomicRule.axiomRule_concl, ← BunchContext.map_fill, Bunch.map_leaf, hd .bot,
        BIFormula.map_bot]
      exact BIDeriv.botL (U.map d) (d p)
  | andR S₁ S₂ ψ₁ ψ₂ =>
      have h₁ := hpre (S₁, atomOf ψ₁) (by simp [SimRuleCode.toRule])
      have h₂ := hpre (S₂, atomOf ψ₂) (by simp [SimRuleCode.toRule])
      rw [hd ψ₁] at h₁
      rw [hd ψ₂] at h₂
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        Bunch.map_add, hd (.and ψ₁ ψ₂), BIFormula.map_and]
      exact BIDeriv.andR h₁ h₂
  | andL U ψ₁ ψ₂ p =>
      have h₁ := hpre (U.fill (.add (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂))), p)
        (by simp [SimRuleCode.toRule])
      rw [← BunchContext.map_fill, Bunch.map_add, Bunch.map_leaf, Bunch.map_leaf,
        hd ψ₁, hd ψ₂] at h₁
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        ← BunchContext.map_fill, Bunch.map_leaf, hd (.and ψ₁ ψ₂), BIFormula.map_and]
      exact BIDeriv.andL (U.map d) (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₁
  | mandR S₁ S₂ ψ₁ ψ₂ =>
      have h₁ := hpre (S₁, atomOf ψ₁) (by simp [SimRuleCode.toRule])
      have h₂ := hpre (S₂, atomOf ψ₂) (by simp [SimRuleCode.toRule])
      rw [hd ψ₁] at h₁
      rw [hd ψ₂] at h₂
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        Bunch.map_mul, hd (.mand ψ₁ ψ₂), BIFormula.map_mand]
      exact BIDeriv.mandR h₁ h₂
  | mandL U ψ₁ ψ₂ p =>
      have h₁ := hpre (U.fill (.mul (.leaf (atomOf ψ₁)) (.leaf (atomOf ψ₂))), p)
        (by simp [SimRuleCode.toRule])
      rw [← BunchContext.map_fill, Bunch.map_mul, Bunch.map_leaf, Bunch.map_leaf,
        hd ψ₁, hd ψ₂] at h₁
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        ← BunchContext.map_fill, Bunch.map_leaf, hd (.mand ψ₁ ψ₂), BIFormula.map_mand]
      exact BIDeriv.mandL (U.map d) (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₁
  | orR₁ S ψ₁ ψ₂ =>
      have h₁ := hpre (S, atomOf ψ₁) (by simp [SimRuleCode.toRule])
      rw [hd ψ₁] at h₁
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        hd (.or ψ₁ ψ₂), BIFormula.map_or]
      exact BIDeriv.orR₁ (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₁
  | orR₂ S ψ₁ ψ₂ =>
      have h₂ := hpre (S, atomOf ψ₂) (by simp [SimRuleCode.toRule])
      rw [hd ψ₂] at h₂
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        hd (.or ψ₁ ψ₂), BIFormula.map_or]
      exact BIDeriv.orR₂ (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₂
  | orL U ψ₁ ψ₂ p =>
      have h₁ := hpre (U.fill (.leaf (atomOf ψ₁)), p) (by simp [SimRuleCode.toRule])
      have h₂ := hpre (U.fill (.leaf (atomOf ψ₂)), p) (by simp [SimRuleCode.toRule])
      rw [← BunchContext.map_fill, Bunch.map_leaf, hd ψ₁] at h₁
      rw [← BunchContext.map_fill, Bunch.map_leaf, hd ψ₂] at h₂
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        ← BunchContext.map_fill, Bunch.map_leaf, hd (.or ψ₁ ψ₂), BIFormula.map_or]
      exact BIDeriv.orL (U.map d) (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₁ h₂
  | impR S ψ₁ ψ₂ =>
      have h₁ := hpre (.add S (.leaf (atomOf ψ₁)), atomOf ψ₂) (by simp [SimRuleCode.toRule])
      rw [Bunch.map_add, Bunch.map_leaf, hd ψ₁, hd ψ₂] at h₁
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        hd (.imp ψ₁ ψ₂), BIFormula.map_imp]
      exact BIDeriv.impR (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₁
  | impE S U ψ₁ ψ₂ =>
      have h₁ := hpre (S, atomOf (.imp ψ₁ ψ₂)) (by simp [SimRuleCode.toRule])
      have h₂ := hpre (U, atomOf ψ₁) (by simp [SimRuleCode.toRule])
      rw [hd (.imp ψ₁ ψ₂), BIFormula.map_imp] at h₁
      rw [hd ψ₁] at h₂
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        Bunch.map_add, hd ψ₂]
      have himpL : BIDeriv (.add (U.map d)
          (.leaf (.imp (ψ₁.map Subtype.val) (ψ₂.map Subtype.val))))
          (ψ₂.map Subtype.val) :=
        BIDeriv.impL .hole (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₂
          (BIDeriv.id (ψ₂.map Subtype.val))
      have hcut : BIDeriv (.add (U.map d) (S.map d)) (ψ₂.map Subtype.val) :=
        BIDeriv.cut (.addRight (U.map d) .hole) (S.map d) h₁ himpL
      exact hcut.of_equiv (BunchEquiv.add_comm _ _)
  | wandR S ψ₁ ψ₂ =>
      have h₁ := hpre (.mul S (.leaf (atomOf ψ₁)), atomOf ψ₂) (by simp [SimRuleCode.toRule])
      rw [Bunch.map_mul, Bunch.map_leaf, hd ψ₁, hd ψ₂] at h₁
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        hd (.wand ψ₁ ψ₂), BIFormula.map_wand]
      exact BIDeriv.wandR (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₁
  | wandE S U ψ₁ ψ₂ =>
      have h₁ := hpre (S, atomOf (.wand ψ₁ ψ₂)) (by simp [SimRuleCode.toRule])
      have h₂ := hpre (U, atomOf ψ₁) (by simp [SimRuleCode.toRule])
      rw [hd (.wand ψ₁ ψ₂), BIFormula.map_wand] at h₁
      rw [hd ψ₁] at h₂
      simp only [SimRuleCode.toRule, BunchAtomicRule.rule_ant, BunchAtomicRule.rule_concl,
        Bunch.map_mul, hd ψ₂]
      have hwandL : BIDeriv (.mul (U.map d)
          (.leaf (.wand (ψ₁.map Subtype.val) (ψ₂.map Subtype.val))))
          (ψ₂.map Subtype.val) :=
        BIDeriv.wandL .hole (ψ₁.map Subtype.val) (ψ₂.map Subtype.val) h₂
          (BIDeriv.id (ψ₂.map Subtype.val))
      have hcut : BIDeriv (.mul (U.map d) (S.map d)) (ψ₂.map Subtype.val) :=
        BIDeriv.cut (.mulRight (U.map d) .hole) (S.map d) h₁ hwandL
      exact hcut.of_equiv (BunchEquiv.mul_comm _ _)

private lemma simBase_derives_biDeriv {α : Type u} {V₀ : Finset α}
    (atomOf : BIFormula V₀ → α) (d : α → BIFormula α)
    (hd : ∀ ψ : BIFormula V₀, d (atomOf ψ) = ψ.map Subtype.val)
    {P : Bunch α} {p : α}
    (h : BunchBaseDerives (Set.range (SimRuleCode.toRule atomOf)) P p) :
    BIDeriv (P.map d) (d p) := by
  induction h with
  | taut q =>
      exact BIDeriv.id (d q)
  | @initial Q q hmem =>
      rcases hmem with ⟨c, hc⟩
      have hsound := simRuleCode_sound atomOf d hd c (by
        intro pr hpr
        rw [hc] at hpr
        cases hpr)
      simpa [hc] using hsound
  | @rule Q q premises hmem _ ih =>
      rcases hmem with ⟨c, hc⟩
      have hsound := simRuleCode_sound atomOf d hd c (by
        intro pr hpr
        rw [hc] at hpr
        exact ih pr hpr)
      simpa [hc] using hsound
  | weak C Q Q' _ ih =>
      rw [← BunchContext.map_fill, Bunch.map_add]
      rw [← BunchContext.map_fill] at ih
      exact BIDeriv.weak (C.map d) (Q.map d) (Q'.map d) ih
  | cont C Q _ ih =>
      rw [← BunchContext.map_fill]
      rw [← BunchContext.map_fill, Bunch.map_add] at ih
      exact BIDeriv.cont (C.map d) (Q.map d) ih
  | exch C _ heq ih =>
      rw [← BunchContext.map_fill]
      rw [← BunchContext.map_fill] at ih
      exact BIDeriv.exch (C.map d) ih (BunchEquiv.map heq)
  | cut C T _ _ ih₁ ih₂ =>
      rw [← BunchContext.map_fill]
      rw [← BunchContext.map_fill, Bunch.map_leaf] at ih₂
      exact BIDeriv.cut (C.map d) (T.map d) ih₁ ih₂

end SimulatingBase

/-- Completeness of the `LBI` sequent calculus with respect to Base-extension Semantics over any
infinite atomic proposition type `α`: every semantically valid bunched sequent `Γ ⊩ φ` is
syntactically derivable (`BIDeriv Γ φ`). -/
theorem Bunch.BaseEntails.biDeriv {α : Type u} [Infinite α]
    {Γ : Bunch (BIFormula α)} {φ : BIFormula α} (h : Γ.BaseEntails φ) : BIDeriv Γ φ := by
  classical
  let V₀ : Finset α := Γ.leafFinset.biUnion BIFormula.varFinset ∪ φ.varFinset
  have hΓV : ∀ ψ ∈ Γ.leafFinset, ψ.varFinset ⊆ V₀ := fun ψ hψ a ha ↦
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ψ, hψ, ha⟩)
  rcases exists_bunch_map_subtype V₀ Γ hΓV with ⟨Γ₀, hΓ₀⟩
  rcases exists_map_subtype_of_varFinset_subset V₀ φ Finset.subset_union_right with ⟨φ₀, hφ₀⟩
  let eV := Fintype.equivFin V₀
  let idx : V₀ → ℕ := fun v ↦ (eV v).val
  have hidx : Function.Injective idx := fun v₁ v₂ hEq ↦ eV.injective (Fin.ext hEq)
  let fresh : ℕ ↪ ↑((Set.univ : Set α) \ (V₀ : Set α)) :=
    (Set.infinite_univ.sdiff V₀.finite_toSet).natEmbedding
  let atomOf : BIFormula V₀ → α
    | .var v => v.val
    | ψ => (fresh (encodeBIFormula idx ψ)).val
  have hatomVar : ∀ v : V₀, atomOf (.var v) = v.val := fun _ ↦ rfl
  have hatom : Function.Injective atomOf := by
    intro ψ₁ ψ₂ hEq
    cases ψ₁ with
    | var v₁ =>
        cases ψ₂ with
        | var v₂ => exact congrArg BIFormula.var (Subtype.ext hEq)
        | _ => exact absurd hEq (fresh_ne_coe fresh v₁ _)
    | _ =>
        cases ψ₂ with
        | var v₂ => exact absurd hEq.symm (fresh_ne_coe fresh v₂ _)
        | _ => exact encodeBIFormula_injective hidx (fresh.injective (Subtype.ext hEq))
  let simBase : BunchAtomicBase α := Set.range (SimRuleCode.toRule atomOf)
  have hΓSup : Γ.BaseSupports simBase (Γ₀.map atomOf) := by
    rw [← hΓ₀]
    exact bunch_simBase_supports atomOf hatomVar Γ₀
  have hφSup : (φ₀.map Subtype.val).BaseSupports simBase (Γ₀.map atomOf) := by
    rw [hφ₀]
    exact (Bunch.baseEntails_iff Γ φ).mp h simBase (Γ₀.map atomOf) hΓSup
  have hDer : BunchBaseDerives simBase (Γ₀.map atomOf) (atomOf φ₀) :=
    (sim_iff atomOf hatomVar φ₀ Set.Subset.rfl (Γ₀.map atomOf)).mp hφSup
  let decodeAtom : α → BIFormula α := fun a ↦
    if ha : ∃ ψ : BIFormula V₀, atomOf ψ = a then
      (Classical.choose ha).map Subtype.val
    else
      .var a
  have hdecode : ∀ ψ : BIFormula V₀, decodeAtom (atomOf ψ) = ψ.map Subtype.val := by
    intro ψ
    dsimp only [decodeAtom]
    split_ifs with ha
    · exact congrArg (BIFormula.map Subtype.val) (hatom (Classical.choose_spec ha))
    · exact absurd ⟨ψ, rfl⟩ ha
  have hBI : BIDeriv ((Γ₀.map atomOf).map decodeAtom) (decodeAtom (atomOf φ₀)) :=
    simBase_derives_biDeriv atomOf decodeAtom hdecode hDer
  have hcomp : decodeAtom ∘ atomOf = BIFormula.map Subtype.val := funext hdecode
  rw [Bunch.map_map, hcomp, hΓ₀, hdecode φ₀, hφ₀] at hBI
  exact hBI

/-- Soundness and completeness equivalence for the Logic of Bunched Implications (`LBI`) with
respect to Base-extension Semantics over any infinite atomic proposition type `α`. -/
theorem biDeriv_iff_baseEntails {α : Type u} [Infinite α]
    (Γ : Bunch (BIFormula α)) (φ : BIFormula α) :
    BIDeriv Γ φ ↔ Γ.BaseEntails φ :=
  ⟨BIDeriv.baseEntails, Bunch.BaseEntails.biDeriv⟩

/-! ### Collapsed Heyting-Algebra Evaluation and Sharpness Results -/

namespace BIFormula
section HeytingEval
variable {α : Type u} {H : Type v} [HeytingAlgebra H]

/-- Collapsed Heyting-algebra evaluation of `BIFormula α` into a Heyting algebra `H`, interpreting
both additive and multiplicative conjunctions as `⊓`, units as `⊤`, and implications as `⇨`. -/
@[expose] def evalHeyting (v : α → H) : BIFormula α → H
  | .var p => v p
  | .top => ⊤
  | .bot => ⊥
  | .mtop => ⊤
  | .and φ ψ => φ.evalHeyting v ⊓ ψ.evalHeyting v
  | .or φ ψ => φ.evalHeyting v ⊔ ψ.evalHeyting v
  | .imp φ ψ => φ.evalHeyting v ⇨ ψ.evalHeyting v
  | .mand φ ψ => φ.evalHeyting v ⊓ ψ.evalHeyting v
  | .wand φ ψ => φ.evalHeyting v ⇨ ψ.evalHeyting v

@[simp] theorem evalHeyting_var (v : α → H) (p : α) :
    (var p).evalHeyting v = v p := by rfl

@[simp] theorem evalHeyting_top (v : α → H) :
    (top : BIFormula α).evalHeyting v = ⊤ := by rfl

@[simp] theorem evalHeyting_bot (v : α → H) :
    (bot : BIFormula α).evalHeyting v = ⊥ := by rfl

@[simp] theorem evalHeyting_mtop (v : α → H) :
    (mtop : BIFormula α).evalHeyting v = ⊤ := by rfl

@[simp] theorem evalHeyting_and (v : α → H) (φ ψ : BIFormula α) :
    (and φ ψ).evalHeyting v = φ.evalHeyting v ⊓ ψ.evalHeyting v := by rfl

@[simp] theorem evalHeyting_or (v : α → H) (φ ψ : BIFormula α) :
    (or φ ψ).evalHeyting v = φ.evalHeyting v ⊔ ψ.evalHeyting v := by rfl

@[simp] theorem evalHeyting_imp (v : α → H) (φ ψ : BIFormula α) :
    (imp φ ψ).evalHeyting v = φ.evalHeyting v ⇨ ψ.evalHeyting v := by rfl

@[simp] theorem evalHeyting_mand (v : α → H) (φ ψ : BIFormula α) :
    (mand φ ψ).evalHeyting v = φ.evalHeyting v ⊓ ψ.evalHeyting v := by rfl

@[simp] theorem evalHeyting_wand (v : α → H) (φ ψ : BIFormula α) :
    (wand φ ψ).evalHeyting v = φ.evalHeyting v ⇨ ψ.evalHeyting v := by rfl

/-- Collapsed Heyting evaluation maps syntactic negation `φ.neg` to Heyting complement `ᶜ`. -/
theorem evalHeyting_neg (v : α → H) (φ : BIFormula α) :
    φ.neg.evalHeyting v = (φ.evalHeyting v)ᶜ := by
  simp [neg_def, himp_bot]

end HeytingEval
end BIFormula

namespace Bunch
section HeytingEval
variable {α : Type u} {H : Type v} [HeytingAlgebra H]

/-- Collapsed Heyting-algebra evaluation of formula bunches `Bunch (BIFormula α)` into `H`,
interpreting both bunching constructors as `⊓` and both empty-context units as `⊤`. -/
@[expose] def evalHeyting (v : α → H) : Bunch (BIFormula α) → H
  | .leaf φ => φ.evalHeyting v
  | .addUnit => ⊤
  | .mulUnit => ⊤
  | .add Γ Δ => Γ.evalHeyting v ⊓ Δ.evalHeyting v
  | .mul Γ Δ => Γ.evalHeyting v ⊓ Δ.evalHeyting v

@[simp] theorem evalHeyting_leaf (v : α → H) (φ : BIFormula α) :
    (leaf φ).evalHeyting v = φ.evalHeyting v := by rfl

@[simp] theorem evalHeyting_addUnit (v : α → H) :
    (addUnit : Bunch (BIFormula α)).evalHeyting v = ⊤ := by rfl

@[simp] theorem evalHeyting_mulUnit (v : α → H) :
    (mulUnit : Bunch (BIFormula α)).evalHeyting v = ⊤ := by rfl

@[simp] theorem evalHeyting_add (v : α → H) (Γ Δ : Bunch (BIFormula α)) :
    (add Γ Δ).evalHeyting v = Γ.evalHeyting v ⊓ Δ.evalHeyting v := by rfl

@[simp] theorem evalHeyting_mul (v : α → H) (Γ Δ : Bunch (BIFormula α)) :
    (mul Γ Δ).evalHeyting v = Γ.evalHeyting v ⊓ Δ.evalHeyting v := by rfl

end HeytingEval
end Bunch

section HeytingSoundness
variable {α : Type u} {H : Type v} [HeytingAlgebra H]

private lemma evalHeyting_fill_mono (v : α → H) (C : BunchContext (BIFormula α))
    {Δ₁ Δ₂ : Bunch (BIFormula α)} (hle : Δ₁.evalHeyting v ≤ Δ₂.evalHeyting v) :
    (C.fill Δ₁).evalHeyting v ≤ (C.fill Δ₂).evalHeyting v := by
  induction C with
  | hole => exact hle
  | addLeft C' Θ ih | mulLeft C' Θ ih => exact inf_le_inf_right _ ih
  | addRight Θ C' ih | mulRight Θ C' ih => exact inf_le_inf_left _ ih

private lemma evalHeyting_of_equiv (v : α → H) {Γ Δ : Bunch (BIFormula α)}
    (heq : Γ ≡ Δ) : Γ.evalHeyting v = Δ.evalHeyting v := by
  induction heq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm | mul_comm => exact inf_comm _ _
  | add_assoc | mul_assoc => exact inf_assoc _ _ _
  | add_unit_left | mul_unit_left => exact top_inf_eq _
  | add_congr _ _ ih₁ ih₂ | mul_congr _ _ ih₁ ih₂ =>
      simp [ih₁, ih₂]

private lemma evalHeyting_fill_bot (v : α → H) (C : BunchContext (BIFormula α)) :
    (C.fill (.leaf .bot)).evalHeyting v = ⊥ := by
  induction C with
  | hole => simp
  | addLeft C' Θ ih | mulLeft C' Θ ih => simp [ih]
  | addRight Θ C' ih | mulRight Θ C' ih => simp [ih]

private lemma evalHeyting_fill_or (v : α → H) (C : BunchContext (BIFormula α))
    (φ ψ : BIFormula α) :
    (C.fill (.leaf (.or φ ψ))).evalHeyting v =
      (C.fill (.leaf φ)).evalHeyting v ⊔ (C.fill (.leaf ψ)).evalHeyting v := by
  induction C with
  | hole => simp
  | addLeft C' Θ ih | mulLeft C' Θ ih =>
      simp [ih, inf_sup_right]
  | addRight Θ C' ih | mulRight Θ C' ih =>
      simp [ih, inf_sup_left]

/-- Soundness of `LBI` derivations with respect to collapsed Heyting-algebra evaluations over any
(possibly empty or finite) atom type `α : Type u`. -/
theorem BIDeriv.evalHeyting_le (v : α → H) {Γ : Bunch (BIFormula α)} {φ : BIFormula α}
    (h : BIDeriv Γ φ) : Γ.evalHeyting v ≤ φ.evalHeyting v := by
  induction h with
  | id => exact le_rfl
  | weak C Δ Δ' _ ih =>
      exact (evalHeyting_fill_mono v C inf_le_left).trans ih
  | cont C Δ _ ih =>
      exact (evalHeyting_fill_mono v C (le_inf le_rfl le_rfl)).trans ih
  | exch C _ heq ih =>
      rwa [← evalHeyting_of_equiv v (BunchEquiv.fill_congr heq)]
  | cut C Δ _ _ ih₁ ih₂ =>
      exact (evalHeyting_fill_mono v C ih₁).trans ih₂
  | topR | mtopR => simp
  | topL C _ ih =>
      refine (evalHeyting_fill_mono v C ?_).trans ih
      simp
  | mtopL C _ ih =>
      refine (evalHeyting_fill_mono v C ?_).trans ih
      simp
  | botL C χ =>
      rw [evalHeyting_fill_bot]
      exact bot_le
  | andR _ _ ih₁ ih₂ | mandR _ _ ih₁ ih₂ =>
      exact inf_le_inf ih₁ ih₂
  | andL C φ ψ _ ih =>
      refine (evalHeyting_fill_mono v C ?_).trans ih
      simp
  | mandL C φ ψ _ ih =>
      refine (evalHeyting_fill_mono v C ?_).trans ih
      simp
  | orR₁ _ _ _ ih => exact ih.trans le_sup_left
  | orR₂ _ _ _ ih => exact ih.trans le_sup_right
  | orL C φ ψ _ _ ih₁ ih₂ =>
      rw [evalHeyting_fill_or]
      exact sup_le ih₁ ih₂
  | impR _ _ _ ih | wandR _ _ _ ih =>
      exact le_himp_iff.mpr ih
  | @impL C Δ φ ψ _ _ _ ih₁ ih₂ =>
      have hstep : (Bunch.add Δ (.leaf (.imp φ ψ))).evalHeyting v ≤
          (Bunch.leaf ψ).evalHeyting v := by
        simp only [Bunch.evalHeyting_add, Bunch.evalHeyting_leaf, BIFormula.evalHeyting_imp]
        exact (inf_le_inf_right _ ih₁).trans inf_himp_le
      exact (evalHeyting_fill_mono v C hstep).trans ih₂
  | @wandL C Δ φ ψ _ _ _ ih₁ ih₂ =>
      have hstep : (Bunch.mul Δ (.leaf (.wand φ ψ))).evalHeyting v ≤
          (Bunch.leaf ψ).evalHeyting v := by
        simp only [Bunch.evalHeyting_mul, Bunch.evalHeyting_leaf, BIFormula.evalHeyting_wand]
        exact (inf_le_inf_right _ ih₁).trans inf_himp_le
      exact (evalHeyting_fill_mono v C hstep).trans ih₂

end HeytingSoundness

/-- Unconditional syntactic consistency of `LBI` over any atom carrier `α : Type u` (including
empty types): `∅₊ ▷ ⊥` is never derivable. -/
theorem not_biDeriv_addUnit_bot_univ {α : Type u} :
    ¬ BIDeriv (.addUnit : Bunch (BIFormula α)) .bot := by
  intro h
  have hle := h.evalHeyting_le (fun _ : α ↦ (⊤ : Bool))
  simp only [Bunch.evalHeyting_addUnit, BIFormula.evalHeyting_bot, top_le_iff] at hle
  exact bot_ne_top hle

/-- Over any empty atom carrier `[IsEmpty α]`, the empty additive context semantically entails
falsum (`.addUnit ⊩ .bot`) because atomic consequent quantification is vacuous. -/
theorem baseEntails_addUnit_bot_of_isEmpty {α : Type u} [IsEmpty α] :
    Bunch.BaseEntails (.addUnit : Bunch (BIFormula α)) .bot := by
  rw [Bunch.baseEntails_iff]
  intro B U _ W p
  exact IsEmpty.elim ‹IsEmpty α› p

/-- Syntactic unprovability of `∅₊ ▷ ⊥` over the finite empty atom carrier `Fin 0`. -/
theorem not_biDeriv_addUnit_bot_fin0 :
    ¬ BIDeriv (.addUnit : Bunch (BIFormula (Fin 0))) .bot :=
  not_biDeriv_addUnit_bot_univ

/-- Semantic validity of `∅₊ ⊩ ⊥` in Base-extension Semantics over `Fin 0`, demonstrating that the
`[Infinite α]` cardinality hypothesis in `Bunch.BaseEntails.biDeriv` cannot be omitted. -/
theorem baseEntails_addUnit_bot_fin0 :
    Bunch.BaseEntails (.addUnit : Bunch (BIFormula (Fin 0))) .bot :=
  baseEntails_addUnit_bot_of_isEmpty

section FiveHeytingCounterexample

private def IsFiveHeyting (x : ℕ × ℕ) : Prop :=
  (x.1 ≤ 1 ∧ x.2 ≤ 1) ∨ (x.1 = 2 ∧ x.2 = 1)

private abbrev FiveHeyting : Type :=
  {x : ℕ × ℕ // IsFiveHeyting x}

private def fiveHImpAux (x1 x2 y1 y2 : ℕ) : ℕ × ℕ :=
  if x1 ≤ y1 then if x2 ≤ y2 then (2, 1) else (1, 0)
  else if x2 ≤ y2 then (y1, 1) else (y1, 0)

private lemma isFiveHeyting_fiveHImpAux {x1 x2 y1 y2 : ℕ}
    (hx : IsFiveHeyting (x1, x2)) (hy : IsFiveHeyting (y1, y2)) :
    IsFiveHeyting (fiveHImpAux x1 x2 y1 y2) := by
  dsimp only [IsFiveHeyting, fiveHImpAux] at hx hy ⊢
  rcases hx with ⟨_hx1, _hx2⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨_hy1, _hy2⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs <;> dsimp only <;> omega

private lemma fiveHImpAux_le {z1 z2 x1 x2 y1 y2 : ℕ}
    (hz : IsFiveHeyting (z1, z2)) (hx : IsFiveHeyting (x1, x2))
    (hy : IsFiveHeyting (y1, y2)) :
    (z1 ≤ (fiveHImpAux x1 x2 y1 y2).1 ∧ z2 ≤ (fiveHImpAux x1 x2 y1 y2).2) ↔
      (min z1 x1 ≤ y1 ∧ min z2 x2 ≤ y2) := by
  dsimp only [IsFiveHeyting, fiveHImpAux] at hz hx hy ⊢
  rcases hz with ⟨_hz1, _hz2⟩ | ⟨rfl, rfl⟩ <;>
    rcases hx with ⟨_hx1, _hx2⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨_hy1, _hy2⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs <;> dsimp only <;> omega

private instance instLatticeFiveHeyting : Lattice FiveHeyting where
  sup x y := ⟨(max x.val.1 y.val.1, max x.val.2 y.val.2), by
    rcases x with ⟨⟨x1, x2⟩, hx⟩; rcases y with ⟨⟨y1, y2⟩, hy⟩
    dsimp only [IsFiveHeyting] at hx hy ⊢
    rcases hx with ⟨_hx1, _hx2⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy with ⟨_hy1, _hy2⟩ | ⟨rfl, rfl⟩ <;> omega⟩
  le_sup_left _ _ := Subtype.coe_le_coe.mp le_sup_left
  le_sup_right _ _ := Subtype.coe_le_coe.mp le_sup_right
  sup_le _ _ _ hxz hyz := Subtype.coe_le_coe.mp (sup_le hxz hyz)
  inf x y := ⟨(min x.val.1 y.val.1, min x.val.2 y.val.2), by
    rcases x with ⟨⟨x1, x2⟩, hx⟩; rcases y with ⟨⟨y1, y2⟩, hy⟩
    dsimp only [IsFiveHeyting] at hx hy ⊢
    rcases hx with ⟨_hx1, _hx2⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy with ⟨_hy1, _hy2⟩ | ⟨rfl, rfl⟩ <;> omega⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ hzx hzy := Subtype.coe_le_coe.mp (le_inf hzx hzy)

private instance instBoundedOrderFiveHeyting : BoundedOrder FiveHeyting where
  top := ⟨(2, 1), by simp [IsFiveHeyting]⟩
  le_top x := by
    rcases x with ⟨⟨x1, x2⟩, hx⟩
    dsimp only [IsFiveHeyting] at hx
    change x1 ≤ 2 ∧ x2 ≤ 1
    omega
  bot := ⟨(0, 0), by simp [IsFiveHeyting]⟩
  bot_le x := by
    rcases x with ⟨⟨x1, x2⟩, hx⟩
    change 0 ≤ x1 ∧ 0 ≤ x2
    omega

private instance instHeytingAlgebraFiveHeyting : HeytingAlgebra FiveHeyting where
  himp x y := ⟨fiveHImpAux x.val.1 x.val.2 y.val.1 y.val.2, isFiveHeyting_fiveHImpAux x.property
      y.property⟩
  le_himp_iff z x y := fiveHImpAux_le z.property x.property y.property
  compl x := ⟨fiveHImpAux x.val.1 x.val.2 0 0,
    isFiveHeyting_fiveHImpAux x.property (by simp [IsFiveHeyting])⟩
  himp_bot _ := rfl

/-- Jankov's weak excluded middle `¬ p ∨ ¬¬ p` is not derivable in `LBI` from the empty additive
bunch `∅₊` for any atom `p : α` over any atom carrier `α : Type u`. -/
theorem not_biDeriv_addUnit_jankov {α : Type u} (p : α) :
    ¬ BIDeriv (.addUnit : Bunch (BIFormula α))
      (.or (.neg (.var p)) (.neg (.neg (.var p)))) := by
  intro h
  let a : FiveHeyting := ⟨(1, 0), by simp [IsFiveHeyting]⟩
  have hle := h.evalHeyting_le (fun _ : α ↦ a)
  simp only [Bunch.evalHeyting_addUnit, BIFormula.evalHeyting_or,
    BIFormula.evalHeyting_neg, BIFormula.evalHeyting_var, top_le_iff] at hle
  have hcompl : aᶜ = ⟨(0, 1), by simp [IsFiveHeyting]⟩ := rfl
  have hcompl2 : (⟨(0, 1), by simp [IsFiveHeyting]⟩ : FiveHeyting)ᶜ =
      ⟨(1, 0), by simp [IsFiveHeyting]⟩ := rfl
  rw [hcompl, hcompl2] at hle
  have h1 := congrArg (fun x : FiveHeyting ↦ x.val.1) hle
  exact absurd h1 (by decide)

/-- Over any infinite atom carrier `[Infinite α]`, Jankov's weak excluded middle `¬ p ∨ ¬¬ p` is
not semantically entailed by `∅₊` in Base-extension Semantics for any atom `p : α`. -/
theorem not_baseEntails_addUnit_jankov {α : Type u} [Infinite α] (p : α) :
    ¬ Bunch.BaseEntails (.addUnit : Bunch (BIFormula α))
      (.or (.neg (.var p)) (.neg (.neg (.var p)))) := by
  rw [← biDeriv_iff_baseEntails]
  exact not_biDeriv_addUnit_jankov p

/-- Jankov's weak excluded middle `¬ p₀ ∨ ¬¬ p₀` over `Fin 1` is not derivable in `LBI` from the
empty additive bunch `∅₊`. -/
theorem not_biDeriv_addUnit_jankov_fin1 :
    ¬ BIDeriv (.addUnit : Bunch (BIFormula (Fin 1)))
      (.or (.neg (.var 0)) (.neg (.neg (.var 0)))) :=
  not_biDeriv_addUnit_jankov (0 : Fin 1)

/-- Over the countably infinite atom carrier `ℕ`, Jankov's weak excluded middle `¬ p₀ ∨ ¬¬ p₀` is
not semantically entailed by `∅₊` in Base-extension Semantics. -/
theorem not_baseEntails_addUnit_jankov_nat :
    ¬ Bunch.BaseEntails (.addUnit : Bunch (BIFormula ℕ))
      (.or (.neg (.var 0)) (.neg (.neg (.var 0)))) :=
  not_baseEntails_addUnit_jankov (0 : ℕ)

end FiveHeytingCounterexample

end PaperLib.BunchedLogic
