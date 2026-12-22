/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.AlgebraicLogic.Equational
public import PaperLib.Logic.AlgebraicLogic.Reduction

import Mathlib.Order.PrimeSeparator

/-!
# Leibniz Definability, Czelakowski's Finite-Matrix Theorem, and the Boolean Variety

Continuation of the Blok–Pigozzi and Czelakowski algebraizability theory over arbitrary first-order
languages `L` and infinite variable supplies `Var`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- explicit formula-definability of the Leibniz congruence `leibnizCong` on deductive filters via
  the binary equivalence formulas `ρ`, order monotonicity of `leibnizCong` on deductive filters,
  and collapse of the Suszko congruence `suszkoCong` onto `leibnizCong` on filters (equating
  Suszko-reduced and Leibniz-reduced matrix models);
- inclusion `K ⊆ Λ.algClass` for any equivalent algebraic semantics `K`;
- Czelakowski's Finite-Matrix Algebraizability Theorem characterizing the designated filter, the
  algebraic counterpart `Λ.algClass = classISP {Bundled.of M}`, and algebraizability with respect
  to `Λ.algClass` for any finite reduced characteristic matrix `M`;
- the classical propositional logic benchmark identifying
  `(boolClassicalMatrix.logic Var).algClass`, `classISP {Bundled.of Bool}`, and the equational
  Boolean variety `booleanPropVariety` via Stone prime-ideal separation together with uniqueness
  of `ISP`-closed equivalent algebraic semantics.

## Main definitions

- `FirstOrder.Language.booleanPropVariety`: equational variety of Boolean algebras over
  `classicalPropLang` in carrier universe `w`, cut out by three-variable identities valid in `Bool`.

## Main results

- `VarSententialLogic.IsAlgebraizableWith.leibnizCong_eq_rhoCongruence`,
  `VarSententialLogic.IsAlgebraizableWith.leibnizCong_rel_iff`: formula-definability of the
  Leibniz congruence on any `Λ`-filter `G` via equivalence formulas `ρ`.
- `VarSententialLogic.IsAlgebraizableWith.leibnizCong_mono_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizable.leibnizCong_mono_of_isLogicFilter`,
  `VarSententialLogic.IsAlgebraizableWith.suszkoCong_eq_leibnizCong`,
  `VarSententialLogic.IsAlgebraizable.suszkoCong_eq_leibnizCong`,
  `VarSententialLogic.IsAlgebraizableWith.isReducedModelOf_iff_isLeibnizReduced`,
  `VarSententialLogic.IsAlgebraizable.isReducedModelOf_iff_isLeibnizReduced`: filter monotonicity
  of `leibnizCong`, collapse `suszkoCong Λ B G = leibnizCong L B G`, and equivalence of
  `IsReducedModelOf` with `IsModelOf ∧ IsLeibnizReduced`.
- `VarSententialLogic.IsAlgebraizableWith.subset_algClass`,
  `VarSententialLogic.IsAlgebraizable.subset_algClass`: every algebraizing class `K` of an
  algebraizable logic `Λ` is contained in `Λ.algClass`.
- `VarSententialLogic.IsAlgebraizableWith.mem_designated_iff_of_isReducedModelOf`,
  `VarSententialLogic.IsAlgebraizableWith.designated_eq_of_isReducedModelOf`,
  `VarSententialLogic.IsAlgebraizableWith.mem_designated_iff_of_isCharacteristicFor`,
  `VarSententialLogic.IsAlgebraizableWith.designated_eq_of_isCharacteristicFor`: equational
  definability of `M.designated` via `τ` in reduced and characteristic reduced models.
- `VarSententialLogic.IsAlgebraizableWith.classISP_singleton_subset_algClass`,
  `VarSententialLogic.IsAlgebraizableWith.algClass_eq_classISP`,
  `VarSententialLogic.IsAlgebraizable.algClass_eq_classISP`,
  `VarSententialLogic.IsAlgebraizableWith.isAlgebraizableWith_singleton_of_isCharacteristicFor`,
  `VarSententialLogic.IsAlgebraizableWith.of_algClass`,
  `VarSententialLogic.IsAlgebraizable.of_algClass`: Czelakowski's Finite-Matrix Algebraizability
  Theorem.
- `FirstOrder.Language.algClass_boolClassicalLogic_eq_classISP`,
  `FirstOrder.Language.isAlgebraizableWith_boolClassicalLogic_algClass`,
  `FirstOrder.Language.isAlgebraizable_boolClassicalLogic_algClass`,
  `FirstOrder.Language.classISP_bool_eq_booleanPropVariety`,
  `FirstOrder.Language.algClass_boolClassicalLogic_eq_booleanPropVariety`,
  `FirstOrder.Language.isAlgebraizable_boolClassicalLogic_booleanPropVariety`,
  `FirstOrder.Language.eq_classISP_bool_of_isAlgebraizableWith_boolClassicalLogic`,
  `FirstOrder.Language.eq_classISP_bool_of_isAlgebraizable_boolClassicalLogic`,
  `FirstOrder.Language.eq_booleanPropVariety_of_isAlgebraizable_boolClassicalLogic`: Boolean variety
  identification `Alg(CL) = ISP({Bool}) = BA` and uniqueness of `ISP`-closed equivalent algebraic
  semantics for classical propositional logic.

## References

- J. Czelakowski, *Protoalgebraic Logics* (2001), Trends in Logic, Vol. 10, Kluwer Academic
  Publishers, Dordrecht, Ch. 1–2.
- W. J. Blok and D. Pigozzi, *Algebraizable Logics* (1989), Memoirs of the American Mathematical
  Society 77(396), Ch. 2–5, doi:10.1090/memo/0396.
- J. M. Font, *Abstract Algebraic Logic: An Introductory Textbook* (2016), Studies in Logic,
  Vol. 60, College Publications, London, Ch. 3–4.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra* (1981), Graduate Texts in
  Mathematics, Vol. 78, Springer-Verlag, Ch. II & Ch. IV.
* Blok, W. J. & Jónsson, B. (2006), Equivalence of consequence operations, Studia Logica
  83(1-3), 91-110 — missing bibliographic citation for cross-language deductive equivalence
  (DeductivelyEquivWith)
* Massimiliano Carrara, Michele Pra Baldi, *The external version of a subclassical logic*,
  arXiv:2502.08257 (2025) (source licensed under CC BY 4.0).

## Tags

algebraic logic, Leibniz congruence, Suszko congruence, Czelakowski theorem, Boolean variety
-/

public section

universe u v uV w w'

open FirstOrder
open CategoryTheory (Bundled)

namespace FirstOrder.Language

private lemma fin1_eq_vec {α : Type*} (xs : Fin 1 → α) : xs = ![xs 0] :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl

private lemma fin2_eq_vec {α : Type*} (xs : Fin 2 → α) : xs = ![xs 0, xs 1] :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i

private lemma fin_cons_singleton {α : Type*} (a b : α) : Fin.cons a ![b] = ![a, b] :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i

private lemma comp_vec2 {α β : Type*} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i

/-! ### Leibniz Definability, Filter Monotonicity, and Suszko–Leibniz Collapse -/

namespace VarSententialLogic

section LeibnizDefinability

variable {L : Language.{u, v}} {Var : Type uV} [Infinite Var]
  {Λ : L.VarSententialLogic.{u, v, uV} Var}
  {K : Set (Bundled.{w} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
  {ρ : Set (L.Term (Fin 2))}
  {B : Type w'} [L.Structure B]

/-- **Leibniz Definability Theorem**: when `Λ` is algebraizable with respect to `K` via `(τ, ρ)`
over an infinite variable type `Var`, the Leibniz congruence `leibnizCong L B G` of any `Λ`-filter
`G` on `B` coincides with `hAlg.rhoCongruence hG`. -/
theorem IsAlgebraizableWith.leibnizCong_eq_rhoCongruence
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) {G : Set B} (hG : Λ.IsLogicFilter G) :
    leibnizCong L B G = hAlg.rhoCongruence hG := by
  refine le_antisymm (fun a b hab ↦ ?_) ?_
  · rw [hAlg.rhoCongruence_rel hG]
    intro α hα
    have hrefl : α.realize ![b, b] ∈ G := hAlg.rho_self_mem_of_isLogicFilter hG b α hα
    have hpol := leibnizCong_rel.mp hab 1 α ![b]
    rw [fin_cons_singleton, fin_cons_singleton] at hpol
    exact hpol.mpr hrefl
  · exact le_leibnizCong_iff.mpr (Congruence.isCompatibleWith_iff.mpr fun _ _ hab ↦
      hAlg.rhoCongruence_mem_iff hG hab)

/-- Explicit relation characterization of `leibnizCong L B G` on any `Λ`-filter `G` via the binary
equivalence formulas `ρ`. -/
theorem IsAlgebraizableWith.leibnizCong_rel_iff
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) {G : Set B} (hG : Λ.IsLogicFilter G) {a b : B} :
    leibnizCong L B G a b ↔ ∀ α ∈ ρ, α.realize ![a, b] ∈ G := by
  rw [hAlg.leibnizCong_eq_rhoCongruence hG, hAlg.rhoCongruence_rel hG]

/-- **Filter Monotonicity of the Leibniz Operator**: for an algebraizable logic `Λ`, `leibnizCong`
is monotone with respect to inclusion on `Λ`-filters (`G₁ ⊆ G₂ → Ω^B G₁ ≤ Ω^B G₂`). -/
theorem IsAlgebraizableWith.leibnizCong_mono_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) {G₁ G₂ : Set B}
    (hG₁ : Λ.IsLogicFilter G₁) (hG₂ : Λ.IsLogicFilter G₂) (hsub : G₁ ⊆ G₂) :
    leibnizCong L B G₁ ≤ leibnizCong L B G₂ := by
  intro a b hab
  rw [hAlg.leibnizCong_rel_iff hG₂]
  exact fun α hα ↦ hsub ((hAlg.leibnizCong_rel_iff hG₁).mp hab α hα)

/-- **Filter Monotonicity of the Leibniz Operator** for algebraizable logics. -/
theorem IsAlgebraizable.leibnizCong_mono_of_isLogicFilter
    (hAlg : Λ.IsAlgebraizable K) {G₁ G₂ : Set B}
    (hG₁ : Λ.IsLogicFilter G₁) (hG₂ : Λ.IsLogicFilter G₂) (hsub : G₁ ⊆ G₂) :
    leibnizCong L B G₁ ≤ leibnizCong L B G₂ := by
  rcases isAlgebraizable_iff.mp hAlg with ⟨_, _, hAlgW⟩
  exact hAlgW.leibnizCong_mono_of_isLogicFilter hG₁ hG₂ hsub

/-- **Suszko–Leibniz Collapse on Filters**: for an algebraizable logic `Λ`, the Suszko congruence
`suszkoCong Λ B G` coincides with `leibnizCong L B G` on every `Λ`-filter `G`. -/
theorem IsAlgebraizableWith.suszkoCong_eq_leibnizCong
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) {G : Set B} (hG : Λ.IsLogicFilter G) :
    suszkoCong Λ B G = leibnizCong L B G :=
  le_antisymm (suszkoCong_le_leibnizCong hG) fun _ _ hab ↦
    suszkoCong_rel_iff_leibnizCong.mpr fun _ hH hGH ↦
      hAlg.leibnizCong_mono_of_isLogicFilter hG hH hGH hab

/-- **Suszko–Leibniz Collapse on Filters** for algebraizable logics. -/
theorem IsAlgebraizable.suszkoCong_eq_leibnizCong
    (hAlg : Λ.IsAlgebraizable K) {G : Set B} (hG : Λ.IsLogicFilter G) :
    suszkoCong Λ B G = leibnizCong L B G := by
  rcases isAlgebraizable_iff.mp hAlg with ⟨_, _, hAlgW⟩
  exact hAlgW.suszkoCong_eq_leibnizCong hG

private lemma isLogicFilter_designated {L : Language.{u, v}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} {M : L.LogicalMatrix.{u, v, w'}} (hM : M.IsModelOf Λ) :
    Λ.IsLogicFilter M.designated :=
  isLogicFilter_iff.mpr fun _ _ h ↦
    LogicalMatrix.entails_iff.mp (LogicalMatrix.isModelOf_iff.mp hM h)

/-- For an algebraizable logic `Λ`, a logical matrix `M` is a Suszko-reduced model of `Λ` if and
only if `M` is a Leibniz-reduced model of `Λ`. -/
theorem IsAlgebraizableWith.isReducedModelOf_iff_isLeibnizReduced
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (M : L.LogicalMatrix.{u, v, w'}) :
    M.IsReducedModelOf Λ ↔ M.IsModelOf Λ ∧ M.IsLeibnizReduced := by
  rw [LogicalMatrix.isReducedModelOf_iff, LogicalMatrix.isLeibnizReduced_iff]
  exact and_congr_right fun hM ↦ by
    rw [hAlg.suszkoCong_eq_leibnizCong (isLogicFilter_designated hM)]

/-- Equivalence of Suszko-reduced and Leibniz-reduced matrix models for algebraizable logics. -/
theorem IsAlgebraizable.isReducedModelOf_iff_isLeibnizReduced
    (hAlg : Λ.IsAlgebraizable K) (M : L.LogicalMatrix.{u, v, w'}) :
    M.IsReducedModelOf Λ ↔ M.IsModelOf Λ ∧ M.IsLeibnizReduced := by
  rcases isAlgebraizable_iff.mp hAlg with ⟨_, _, hAlgW⟩
  exact hAlgW.isReducedModelOf_iff_isLeibnizReduced M

end LeibnizDefinability

section SubsetAlgClass

variable {L : Language.{u, v}} {Var : Type uV} [Infinite Var]
  {Λ : L.VarSententialLogic.{u, v, uV} Var}
  {K : Set (Bundled.{w} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
  {ρ : Set (L.Term (Fin 2))}

/-- Every algebraizing class `K` of an algebraizable logic `Λ` is contained in `Λ.algClass`: on each
`A ∈ K`, the solution set of `τ` forms a `Λ`-filter with trivial Leibniz congruence. -/
theorem IsAlgebraizableWith.subset_algClass (hAlg : Λ.IsAlgebraizableWith K τ ρ) :
    K ⊆ Λ.algClass.{u, v, uV, w} := by
  intro A hA
  -- Step 1: show that the `τ`-solution set `G` forms a `Λ`-filter and matrix model on `A`.
  let G : Set A := {a : A | ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a]}
  have hG : Λ.IsLogicFilter G := isLogicFilter_iff.mpr fun Γ φ hΓφ v hv ↦
    (forall_realize_tauSubst_iff τ φ v).mp fun e he ↦
      _root_.FirstOrder.Language.equationalEntails_iff.mp
        (_root_.FirstOrder.Language.equationalEntailsSet_iff.mp ((hAlg.alg1 Γ φ).mp hΓφ) e he)
        A hA v ((forall_realize_tauSubstSet_iff τ Γ v).mpr hv)
  have hG_mod : (LogicalMatrix.of L A G).IsModelOf Λ :=
    LogicalMatrix.isModelOf_iff.mpr fun _ _ h ↦
      LogicalMatrix.entails_iff.mpr (isLogicFilter_iff.mp hG h)
  -- Step 2: deduce `leibnizCong L A G = ⊥` from Leibniz definability and `(Alg2)`.
  have hbot : leibnizCong L A G = ⊥ := by
    refine eq_bot_iff.mpr fun a₁ a₂ hab ↦ Congruence.bot_rel.mpr ?_
    classical
    let emb := Infinite.natEmbedding Var
    let v : Var → A := fun z ↦ if z = emb 0 then a₁ else a₂
    have hv₀ : v (emb 0) = a₁ := by simp [v]
    have hv₁ : v (emb 1) = a₂ := by simp [v, emb.injective.eq_iff]
    have hρG : ∀ α ∈ ρ, α.realize ![a₁, a₂] ∈ G := (hAlg.leibnizCong_rel_iff hG).mp hab
    have hτ_prem : ∀ e ∈ tauSubstSet τ (rhoSubst ρ (Term.var (emb 0), Term.var (emb 1))),
        e.1.realize v = e.2.realize v := by
      rw [forall_realize_tauSubstSet_iff]; intro χ hχ
      rcases mem_rhoSubst.mp hχ with ⟨α, hα, rfl⟩
      change (substPair α (Term.var (emb 0)) (Term.var (emb 1))).realize v ∈ G
      rw [realize_substPair, Term.realize_var, Term.realize_var, hv₀, hv₁]
      exact hρG α hα
    have heq := _root_.FirstOrder.Language.equationalEntails_iff.mp
      (_root_.FirstOrder.Language.equationalEntailsSet_iff.mp
        (equationalEquiv_iff.mp (hAlg.alg2 (Term.var (emb 0)) (Term.var (emb 1)))).2
        (Term.var (emb 0), Term.var (emb 1)) (Set.mem_singleton _)) A hA v hτ_prem
    simpa only [Term.realize_var, hv₀, hv₁] using heq
  refine mem_algClass_iff.mpr ⟨G, (hAlg.isReducedModelOf_iff_isLeibnizReduced _).mpr ⟨hG_mod, ?_⟩⟩
  rw [LogicalMatrix.isLeibnizReduced_iff, LogicalMatrix.designated_of]; exact hbot

/-- Every algebraizing class `K` of an algebraizable logic `Λ` is contained in `Λ.algClass`. -/
theorem IsAlgebraizable.subset_algClass (hAlg : Λ.IsAlgebraizable K) :
    K ⊆ Λ.algClass.{u, v, uV, w} := by
  rcases isAlgebraizable_iff.mp hAlg with ⟨_, _, hAlgW⟩
  exact hAlgW.subset_algClass

end SubsetAlgClass

/-! ### Czelakowski's Finite-Matrix Algebraizability Theorem -/

section CzelakowskiFiniteMatrix

section DesignatedDefinability

variable {L : Language.{u, v}} {Var : Type uV} [Infinite Var]
  {Λ : L.VarSententialLogic.{u, v, uV} Var}
  {K : Set (Bundled.{w'} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
  {ρ : Set (L.Term (Fin 2))}
  {M : L.LogicalMatrix.{u, v, w}}

/-- In any reduced matrix model `M` of an algebraizable logic `Λ`, an element `a : M` is designated
if and only if `a` satisfies all defining equations `p ∈ τ`. -/
theorem IsAlgebraizableWith.mem_designated_iff_of_isReducedModelOf
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hred : M.IsReducedModelOf Λ) {a : M} :
    a ∈ M.designated ↔ ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a] := by
  have hF : Λ.IsLogicFilter M.designated := isLogicFilter_designated hred.isModelOf
  have hbot : leibnizCong L M M.designated = ⊥ :=
    LogicalMatrix.isLeibnizReduced_iff.mp ((hAlg.isReducedModelOf_iff_isLeibnizReduced M).mp hred).2
  rw [hAlg.mem_of_isLogicFilter_iff_tau_rho hF a]
  exact forall₂_congr fun _ _ ↦ by rw [← hAlg.leibnizCong_rel_iff hF, hbot, Congruence.bot_rel]

/-- In any reduced matrix model `M` of an algebraizable logic `Λ`, the designated set `M.designated`
equals `{a : M | ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a]}`. -/
theorem IsAlgebraizableWith.designated_eq_of_isReducedModelOf
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hred : M.IsReducedModelOf Λ) :
    M.designated = {a : M | ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a]} :=
  Set.ext fun _ ↦ hAlg.mem_designated_iff_of_isReducedModelOf hred

/-- **Czelakowski's Finite-Matrix Theorem (Part 2a, pointwise)**: in a reduced characteristic matrix
`M` for an algebraizable logic `Λ`, `a ∈ M.designated` iff `p.1.realize ![a] = p.2.realize ![a]`
for all `p ∈ τ`. -/
theorem IsAlgebraizableWith.mem_designated_iff_of_isCharacteristicFor
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) {a : M} :
    a ∈ M.designated ↔ ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a] :=
  have _ := hchar
  hAlg.mem_designated_iff_of_isReducedModelOf hred

/-- **Czelakowski's Finite-Matrix Theorem (Part 2a)**: in a reduced characteristic matrix `M` for an
algebraizable logic `Λ`, `M.designated = {a : M | ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a]}`. -/
theorem IsAlgebraizableWith.designated_eq_of_isCharacteristicFor
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) :
    M.designated = {a : M | ∀ p ∈ τ, p.1.realize ![a] = p.2.realize ![a]} :=
  have _ := hchar
  hAlg.designated_eq_of_isReducedModelOf hred

/-- **Czelakowski's Finite-Matrix Theorem (Part 2c, singleton matrix carrier)**: if `M` is a reduced
characteristic matrix for a logic `Λ` algebraizable with respect to `K` via `(τ, ρ)`, then `Λ` is
algebraizable with respect to `{Bundled.of M}` via the same transformers `(τ, ρ)`. -/
theorem IsAlgebraizableWith.isAlgebraizableWith_singleton_of_isCharacteristicFor
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) :
    Λ.IsAlgebraizableWith {Bundled.of (c := L.Structure) M} τ ρ := by
  -- Step 1: relate `τ`-satisfaction and `τ(ρ(·,·))`-satisfaction in `M` to `M.designated` and `=`.
  let A_M : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) M
  have hF : Λ.IsLogicFilter M.designated := isLogicFilter_designated hchar.isModelOf
  have hbot : leibnizCong L M M.designated = ⊥ :=
    LogicalMatrix.isLeibnizReduced_iff.mp ((hAlg.isReducedModelOf_iff_isLeibnizReduced M).mp hred).2
  have hτ_single : ∀ (χ : L.Term Var) (v : Var → M),
      (∀ e ∈ tauSubst τ χ, e.1.realize v = e.2.realize v) ↔ χ.realize v ∈ M.designated :=
    fun χ v ↦ (forall_realize_tauSubst_iff τ χ v).trans
      (hAlg.mem_designated_iff_of_isReducedModelOf hred).symm
  have hτ_set : ∀ (Γ : Set (L.Term Var)) (v : Var → M),
      (∀ e ∈ tauSubstSet τ Γ, e.1.realize v = e.2.realize v) ↔
        ∀ γ ∈ Γ, γ.realize v ∈ M.designated := fun Γ v ↦
    (forall_realize_tauSubstSet_iff τ Γ v).trans
      (forall₂_congr fun _ _ ↦ (hAlg.mem_designated_iff_of_isReducedModelOf hred).symm)
  have hρ_eq : ∀ (φ ψ : L.Term Var) (v : Var → M),
      (∀ e ∈ tauSubstSet τ (rhoSubst ρ (φ, ψ)), e.1.realize v = e.2.realize v) ↔
        φ.realize v = ψ.realize v := fun φ ψ v ↦ by
    rw [hτ_set, forall_realize_mem_rhoSubst_iff, ← hAlg.leibnizCong_rel_iff hF, hbot,
      Congruence.bot_rel]
  -- Step 2: verify `(Alg1)` and `(Alg2)` over `{Bundled.of M}`.
  rw [isAlgebraizableWith_iff]
  refine ⟨fun Γ φ ↦ ?_, fun φ ψ ↦ equationalEquiv_iff.mpr ⟨?_, ?_⟩⟩
  · rw [LogicalMatrix.isCharacteristicFor_iff.mp hchar Γ φ, LogicalMatrix.entails_iff,
      _root_.FirstOrder.Language.equationalEntailsSet_iff]
    refine ⟨fun h e he A hA v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hA with rfl
      exact (hτ_single φ v).mpr (h v ((hτ_set Γ v).mp hv)) e he
    · exact (hτ_single φ v).mp fun e he ↦
        _root_.FirstOrder.Language.equationalEntails_iff.mp (h e he) A_M
          (Set.mem_singleton A_M) v ((hτ_set Γ v).mpr hv)
  · rw [_root_.FirstOrder.Language.equationalEntailsSet_iff]
    intro e he A hA v hv; rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hρ_eq φ ψ v).mpr (hv (φ, ψ) (Set.mem_singleton _)) e he
  · rw [equationalEntailsSet_singleton, _root_.FirstOrder.Language.equationalEntails_iff]
    intro A hA v hv; rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hρ_eq φ ψ v).mp hv

end DesignatedDefinability

section AlgClassISP

variable {L : Language.{u, v}} [L.IsAlgebraic] {Var : Type uV} [Infinite Var]
  {Λ : L.VarSententialLogic.{u, v, uV} Var}
  {K : Set (Bundled.{w'} L.Structure)}
  {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
  {ρ : Set (L.Term (Fin 2))}
  {M : L.LogicalMatrix.{u, v, w}}

/-- Over an algebraic language `L`, for any reduced matrix model `M` of an algebraizable logic `Λ`,
`classISP {Bundled.of M}` is contained in `Λ.algClass`. -/
theorem IsAlgebraizableWith.classISP_singleton_subset_algClass
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hred : M.IsReducedModelOf Λ) :
    classISP {Bundled.of (c := L.Structure) M} ⊆ Λ.algClass.{u, v, uV, w} := by
  intro B hB
  rcases mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot.mp hB with ⟨I, h, hker⟩
  have hF : Λ.IsLogicFilter M.designated := isLogicFilter_designated hred.isModelOf
  have hM_bot : leibnizCong L M M.designated = ⊥ :=
    LogicalMatrix.isLeibnizReduced_iff.mp ((hAlg.isReducedModelOf_iff_isLeibnizReduced M).mp hred).2
  let G : Set B := ⋂ i, h i ⁻¹' M.designated
  have hG : Λ.IsLogicFilter G := isLogicFilter_iInter fun i ↦ hF.preimage_hom (h i)
  have hG_mod : (LogicalMatrix.of L B G).IsModelOf Λ :=
    LogicalMatrix.isModelOf_iff.mpr fun _ _ hent ↦
      LogicalMatrix.entails_iff.mpr (isLogicFilter_iff.mp hG hent)
  refine mem_algClass_iff.mpr ⟨G, (hAlg.isReducedModelOf_iff_isLeibnizReduced _).mpr ⟨hG_mod, ?_⟩⟩
  rw [LogicalMatrix.isLeibnizReduced_iff]
  change leibnizCong L B G = ⊥
  refine eq_bot_iff.mpr fun b₁ b₂ hb ↦ ?_
  have hmem_ker : (⨅ i, Congruence.ker (h i)) b₁ b₂ := by
    refine Congruence.iInf_rel.mpr fun i ↦ (Congruence.ker_rel (h i)).mpr ?_
    rw [← Congruence.bot_rel (L := L), ← hM_bot, hAlg.leibnizCong_rel_iff hF]
    intro α hα
    have hbG : α.realize ![b₁, b₂] ∈ G := (hAlg.leibnizCong_rel_iff hG).mp hb α hα
    have hhi : h i (α.realize ![b₁, b₂]) ∈ M.designated := Set.mem_iInter.mp hbG i
    have hreal : α.realize ![h i b₁, h i b₂] = h i (α.realize ![b₁, b₂]) := by
      rw [← comp_vec2 (h i), ← HomClass.realize_term (h i)]
    rwa [hreal]
  rwa [hker] at hmem_ker

/-- **Czelakowski's Finite-Matrix Theorem (Part 2b)**: over an algebraic language `L`, if `M` is a
finite reduced characteristic matrix for an algebraizable logic `Λ`, then
`Λ.algClass = classISP {Bundled.of M}`. -/
theorem IsAlgebraizableWith.algClass_eq_classISP [Finite M]
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) :
    Λ.algClass.{u, v, uV, w} = classISP {Bundled.of (c := L.Structure) M} := by
  -- Step 1: reduce inclusion `Λ.algClass ⊆ classISP {M}` to preservation of quasi-identities.
  let A_M : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) M
  have hfinA : Finite A_M := ‹Finite M›
  refine Set.Subset.antisymm (fun B hB ↦ ?_) (hAlg.classISP_singleton_subset_algClass hred)
  rcases mem_algClass_iff.mp hB with ⟨G, hBG⟩
  have hG : Λ.IsLogicFilter G := isLogicFilter_designated hBG.isModelOf
  have hB_bot : leibnizCong L B G = ⊥ := by
    have hL := ((hAlg.isReducedModelOf_iff_isLeibnizReduced _).mp hBG).2
    rwa [LogicalMatrix.isLeibnizReduced_iff, LogicalMatrix.designated_of] at hL
  have hF : Λ.IsLogicFilter M.designated := isLogicFilter_designated hred.isModelOf
  have hM_bot : leibnizCong L M M.designated = ⊥ :=
    LogicalMatrix.isLeibnizReduced_iff.mp ((hAlg.isReducedModelOf_iff_isLeibnizReduced M).mp hred).2
  refine mem_classISP_singleton_iff_forall_quasiIdentity.mpr fun q hqM ↦ ?_
  rw [QuasiIdentity.holds_iff]
  intro wB hwB
  -- Step 2: translate any quasi-identity `q` valid in `M` into `Λ`-entailments over `ρ(E₀)`.
  let emb := Infinite.natEmbedding Var
  let f : Fin q.arity → Var := fun j ↦ emb j.val
  have hf : Function.Injective f := fun i j hij ↦ Fin.ext (emb.injective hij)
  let E₀ : Set (L.Term Var × L.Term Var) :=
    (fun p : L.Term (Fin q.arity) × L.Term (Fin q.arity) ↦ (p.1.relabel f, p.2.relabel f)) ''
      {p | p ∈ q.premises}
  let e₀ : L.Term Var × L.Term Var := (q.lhs.relabel f, q.rhs.relabel f)
  have hΛ_ent : ∀ α ∈ ρ, Λ.Entails (rhoSubstSet ρ E₀) (substPair α e₀.1 e₀.2) := by
    intro α hα
    refine (LogicalMatrix.isCharacteristicFor_iff.mp hchar _ _).mpr
      (LogicalMatrix.entails_iff.mpr fun v hv ↦ ?_)
    have hv_prem : ∀ p ∈ q.premises, p.1.realize (v ∘ f) = p.2.realize (v ∘ f) := by
      intro p hp
      rw [← Congruence.bot_rel (L := L), ← hM_bot, hAlg.leibnizCong_rel_iff hF]
      intro β hβ
      have hmem : substPair β (p.1.relabel f) (p.2.relabel f) ∈ rhoSubstSet ρ E₀ :=
        mem_rhoSubstSet.mpr ⟨(p.1.relabel f, p.2.relabel f), ⟨p, hp, rfl⟩,
          mem_rhoSubst.mpr ⟨β, hβ, rfl⟩⟩
      simpa only [realize_substPair, Term.realize_relabel] using hv _ hmem
    have hv_concl : q.lhs.realize (v ∘ f) = q.rhs.realize (v ∘ f) :=
      (QuasiIdentity.holds_iff q M).mp hqM (v ∘ f) hv_prem
    rw [realize_substPair]
    change α.realize ![(q.lhs.relabel f).realize v, (q.rhs.relabel f).realize v] ∈ M.designated
    rw [Term.realize_relabel, Term.realize_relabel, hv_concl]
    exact hAlg.rho_self_mem_of_isLogicFilter hF _ α hα
  -- Step 3: pull `hΛ_ent` back to `B` via the `G`-compatible model `(B, G)`.
  classical
  let uB : Var → B := fun z ↦
    if hz : ∃ j : Fin q.arity, f j = z then wB hz.choose else q.lhs.realize wB
  have huB_comp : uB ∘ f = wB := funext fun j ↦ by
    dsimp only [Function.comp_apply, uB]
    split_ifs with hz
    · exact congrArg wB (hf hz.choose_spec)
    · exact False.elim (hz ⟨j, rfl⟩)
  have huB_prem : ∀ γ ∈ rhoSubstSet ρ E₀, γ.realize uB ∈ G := by
    intro γ hγ
    rcases mem_rhoSubstSet.mp hγ with ⟨_, ⟨p, hp, rfl⟩, hβ_mem⟩
    rcases mem_rhoSubst.mp hβ_mem with ⟨β, hβ, rfl⟩
    rw [realize_substPair, Term.realize_relabel, Term.realize_relabel, huB_comp, hwB p hp]
    exact hAlg.rho_self_mem_of_isLogicFilter hG _ β hβ
  rw [← Congruence.bot_rel (L := L), ← hB_bot, hAlg.leibnizCong_rel_iff hG]
  intro α hα
  have hconcl := isLogicFilter_iff.mp hG (hΛ_ent α hα) uB huB_prem
  simpa only [realize_substPair, e₀, Term.realize_relabel, huB_comp] using hconcl

/-- **Czelakowski's Finite-Matrix Theorem (Part 2b, `IsAlgebraizable` form)**: if `M` is a
finite reduced characteristic matrix for an algebraizable logic `Λ`, then
`Λ.algClass = classISP {Bundled.of M}`. -/
theorem IsAlgebraizable.algClass_eq_classISP [Finite M]
    (hAlg : Λ.IsAlgebraizable K) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) :
    Λ.algClass.{u, v, uV, w} = classISP {Bundled.of (c := L.Structure) M} := by
  rcases isAlgebraizable_iff.mp hAlg with ⟨_, _, hAlgW⟩
  exact hAlgW.algClass_eq_classISP hchar hred

/-- **Czelakowski's Finite-Matrix Theorem (Part 2c)**: over an algebraic language `L`, if `M` is a
finite reduced characteristic matrix for a logic `Λ` algebraizable with respect to `K` via `(τ, ρ)`,
then `Λ` is algebraizable with respect to `Λ.algClass` via `(τ, ρ)`. -/
theorem IsAlgebraizableWith.of_algClass [Finite M]
    (hAlg : Λ.IsAlgebraizableWith K τ ρ) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) :
    Λ.IsAlgebraizableWith (Λ.algClass.{u, v, uV, w}) τ ρ := by
  rw [hAlg.algClass_eq_classISP hchar hred, classISP_eq_classS_classP,
    isAlgebraizableWith_classS_classP_iff]
  exact hAlg.isAlgebraizableWith_singleton_of_isCharacteristicFor hchar hred

/-- **Czelakowski's Finite-Matrix Theorem (Part 2c, `IsAlgebraizable` form)**: if `M` is a
finite reduced characteristic matrix for an algebraizable logic `Λ`, then `Λ` is algebraizable
with respect to `Λ.algClass`. -/
theorem IsAlgebraizable.of_algClass [Finite M]
    (hAlg : Λ.IsAlgebraizable K) (hchar : M.IsCharacteristicFor Λ)
    (hred : M.IsReducedModelOf Λ) :
    Λ.IsAlgebraizable (Λ.algClass.{u, v, uV, w}) := by
  rcases isAlgebraizable_iff.mp hAlg with ⟨τ, ρ, hAlgW⟩
  exact isAlgebraizable_iff.mpr ⟨τ, ρ, hAlgW.of_algClass hchar hred⟩

end AlgClassISP

end CzelakowskiFiniteMatrix

end VarSententialLogic

/-! ### Classical Propositional Logic and the Equational Boolean Variety -/

section ClassicalBooleanVariety

/-- For any infinite variable type `Var`, the algebraic counterpart `Alg(CL)` of classical
propositional logic `boolClassicalMatrix.logic Var` at universe `0` equals
`classISP {Bundled.of Bool}`. -/
theorem algClass_boolClassicalLogic_eq_classISP (Var : Type uV) [Infinite Var] :
    (boolClassicalMatrix.logic Var).algClass.{0, 0, uV, 0} =
      classISP {Bundled.of (c := classicalPropLang.Structure) Bool} :=
  (isAlgebraizableWith_boolClassicalLogic Var).algClass_eq_classISP
    (boolClassicalMatrix.isCharacteristicFor_logic Var)
    (boolClassicalMatrix_isReducedModelOf_logic Var)

/-- Specialization of `algClass_boolClassicalLogic_eq_classISP` to `Var = ℕ`. -/
theorem algClass_boolClassicalLogic_nat_eq_classISP :
    (boolClassicalMatrix.logic ℕ).algClass.{0, 0, 0, 0} =
      classISP {Bundled.of (c := classicalPropLang.Structure) Bool} :=
  algClass_boolClassicalLogic_eq_classISP ℕ

/-- Classical propositional logic `boolClassicalMatrix.logic Var` over an infinite variable type
`Var` is algebraizable with respect to its algebraic counterpart `algClass` via
`τ = {(x₀, x₀ ∨ ¬x₀)}` and `ρ = {x₀ → x₁, x₁ → x₀}`. -/
theorem isAlgebraizableWith_boolClassicalLogic_algClass (Var : Type uV) [Infinite Var] :
    (boolClassicalMatrix.logic Var).IsAlgebraizableWith
      ((boolClassicalMatrix.logic Var).algClass.{0, 0, uV, 0})
      {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))}
      {classicalImp (Term.var 0) (Term.var 1), classicalImp (Term.var 1) (Term.var 0)} :=
  (isAlgebraizableWith_boolClassicalLogic Var).of_algClass
    (boolClassicalMatrix.isCharacteristicFor_logic Var)
    (boolClassicalMatrix_isReducedModelOf_logic Var)

/-- Classical propositional logic `boolClassicalMatrix.logic Var` over an infinite variable type
`Var` is algebraizable with respect to `(boolClassicalMatrix.logic Var).algClass`. -/
theorem isAlgebraizable_boolClassicalLogic_algClass (Var : Type uV) [Infinite Var] :
    (boolClassicalMatrix.logic Var).IsAlgebraizable
      ((boolClassicalMatrix.logic Var).algClass.{0, 0, uV, 0}) :=
  (isAlgebraizable_boolClassicalLogic Var).of_algClass
    (boolClassicalMatrix.isCharacteristicFor_logic Var)
    (boolClassicalMatrix_isReducedModelOf_logic Var)

/-- Classical propositional logic `boolClassicalMatrix.logic ℕ` is algebraizable with respect to
`(boolClassicalMatrix.logic ℕ).algClass`. -/
theorem isAlgebraizable_boolClassicalLogic_algClass_nat :
    (boolClassicalMatrix.logic ℕ).IsAlgebraizable
      ((boolClassicalMatrix.logic ℕ).algClass.{0, 0, 0, 0}) :=
  isAlgebraizable_boolClassicalLogic_algClass ℕ

/-- The equational variety `booleanPropVariety` of Boolean algebras over `classicalPropLang` in
carrier universe `w`, cut out by all three-variable identities valid in `Bool`. -/
@[expose]
def booleanPropVariety : Set (Bundled.{w} classicalPropLang.Structure) :=
  {B : Bundled.{w} classicalPropLang.Structure |
    ∀ e : classicalPropLang.Term (Fin 3) × classicalPropLang.Term (Fin 3),
      EquationalEntails {Bundled.of (c := classicalPropLang.Structure) Bool} ∅ e →
        EquationalEntails {B} ∅ e}

/-- Definitional equality for `booleanPropVariety`. -/
theorem booleanPropVariety_def :
    booleanPropVariety.{w} =
      {B : Bundled.{w} classicalPropLang.Structure |
        ∀ e : classicalPropLang.Term (Fin 3) × classicalPropLang.Term (Fin 3),
          EquationalEntails {Bundled.of (c := classicalPropLang.Structure) Bool} ∅ e →
            EquationalEntails {B} ∅ e} := rfl

/-- Membership characterization for `booleanPropVariety`. -/
theorem mem_booleanPropVariety_iff
    {B : Bundled.{w} classicalPropLang.Structure} :
    B ∈ booleanPropVariety.{w} ↔
      ∀ e : classicalPropLang.Term (Fin 3) × classicalPropLang.Term (Fin 3),
        EquationalEntails {Bundled.of (c := classicalPropLang.Structure) Bool} ∅ e →
          EquationalEntails {B} ∅ e := Iff.rfl

/-- Characterization of `booleanPropVariety` via cross-universe `SatisfiesEquation` over `Fin 3`. -/
theorem mem_booleanPropVariety_iff_satisfiesEquation
    {B : Bundled.{w} classicalPropLang.Structure} :
    B ∈ booleanPropVariety.{w} ↔
      ∀ t₁ t₂ : classicalPropLang.Term (Fin 3),
        SatisfiesEquation Bool t₁ t₂ → SatisfiesEquation B t₁ t₂ := by
  rw [mem_booleanPropVariety_iff]
  refine ⟨fun h t₁ t₂ ht ↦ ?_, fun h ⟨t₁, t₂⟩ ht ↦ ?_⟩
  · have hBool : EquationalEntails
        {Bundled.of (c := classicalPropLang.Structure) Bool} ∅ (t₁, t₂) := by
      rwa [equationalEntails_empty_iff, equationalCongruence_rel, Set.forall_mem_singleton]
    have hB_ent := h (t₁, t₂) hBool
    rwa [equationalEntails_empty_iff, equationalCongruence_rel, Set.forall_mem_singleton] at hB_ent
  · rw [equationalEntails_empty_iff, equationalCongruence_rel, Set.forall_mem_singleton] at ht ⊢
    exact h t₁ t₂ ht

/-- The two-element Boolean structure `Bool` belongs to `booleanPropVariety`. -/
theorem bool_mem_booleanPropVariety :
    Bundled.of (c := classicalPropLang.Structure) Bool ∈ booleanPropVariety.{0} :=
  fun _ h ↦ h

/-- `booleanPropVariety` is an equational variety (`IsEquationalVariety`) in every universe `w`. -/
theorem isEquationalVariety_booleanPropVariety : IsEquationalVariety booleanPropVariety.{w} := by
  let E : Set classicalPropLang.FinEquation :=
    (fun e : classicalPropLang.Term (Fin 3) × classicalPropLang.Term (Fin 3) ↦
      (⟨3, e⟩ : classicalPropLang.FinEquation)) ''
      {e | SatisfiesEquation Bool e.1 e.2}
  refine ⟨E, Set.ext fun B ↦ ?_⟩
  rw [mem_booleanPropVariety_iff_satisfiesEquation, mem_modelsFinEquations_iff]
  refine ⟨fun h e he ↦ ?_, fun h t₁ t₂ ht ↦ h ⟨3, (t₁, t₂)⟩ ⟨(t₁, t₂), ht, rfl⟩⟩
  rcases he with ⟨⟨t₁, t₂⟩, ht, rfl⟩
  exact h t₁ t₂ ht

/-- `booleanPropVariety` is closed under `classHSP`. -/
@[simp] theorem classHSP_booleanPropVariety :
    classHSP booleanPropVariety.{w} = booleanPropVariety.{w} :=
  (isEquationalVariety_iff_eq_classHSP.mp isEquationalVariety_booleanPropVariety).symm

/-! #### Internal Boolean Algebra Reconstruction and Stone Prime-Ideal Separation -/

private def bAnd {B : Type w} [classicalPropLang.Structure B] (x y : B) : B :=
  @Structure.funMap classicalPropLang B _ 2 ClassicalPropFunc.andSym ![x, y]

private def bOr {B : Type w} [classicalPropLang.Structure B] (x y : B) : B :=
  @Structure.funMap classicalPropLang B _ 2 ClassicalPropFunc.orSym ![x, y]

private def bNeg {B : Type w} [classicalPropLang.Structure B] (x : B) : B :=
  @Structure.funMap classicalPropLang B _ 1 ClassicalPropFunc.negSym ![x]

private lemma realize_classicalAnd_eq_bAnd {B : Type w} [classicalPropLang.Structure B]
    {α : Type*} (φ ψ : classicalPropLang.Term α) (v : α → B) :
    (classicalAnd φ ψ).realize v = bAnd (φ.realize v) (ψ.realize v) := by
  rw [classicalAnd_def, Term.realize_functions_apply₂]; rfl

private lemma realize_classicalOr_eq_bOr {B : Type w} [classicalPropLang.Structure B]
    {α : Type*} (φ ψ : classicalPropLang.Term α) (v : α → B) :
    (classicalOr φ ψ).realize v = bOr (φ.realize v) (ψ.realize v) := by
  rw [classicalOr_def, Term.realize_functions_apply₂]; rfl

private lemma realize_classicalNeg_eq_bNeg {B : Type w} [classicalPropLang.Structure B]
    {α : Type*} (φ : classicalPropLang.Term α) (v : α → B) :
    (classicalNeg φ).realize v = bNeg (φ.realize v) := by
  rw [classicalNeg_def, Term.realize_functions_apply₁]; rfl

private lemma realize_eq_of_bool_eq3 {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w})
    (t₁ t₂ : classicalPropLang.Term (Fin 3))
    (hbool : ∀ a b c : Bool, t₁.realize ![a, b, c] = t₂.realize ![a, b, c])
    (x y z : B) :
    t₁.realize ![x, y, z] = t₂.realize ![x, y, z] := by
  have hsat : SatisfiesEquation Bool t₁ t₂ :=
    satisfiesEquation_iff.mpr fun v ↦ by
      have hv : v = ![v 0, v 1, v 2] := funext fun i ↦ by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      rw [hv]; exact hbool (v 0) (v 1) (v 2)
  exact satisfiesEquation_iff.mp
    ((mem_booleanPropVariety_iff_satisfiesEquation.mp hB) t₁ t₂ hsat) ![x, y, z]

private lemma bOr_comm {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) : bOr x y = bOr y x := by
  have h := realize_eq_of_bool_eq3 hB (classicalOr (Term.var 0) (Term.var 1))
    (classicalOr (Term.var 1) (Term.var 0))
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x y z
  simp only [realize_classicalOr_eq_bOr, Term.realize_var] at h
  exact h

private lemma bOr_assoc {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) :
    bOr (bOr x y) z = bOr x (bOr y z) := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalOr (classicalOr (Term.var 0) (Term.var 1)) (Term.var 2))
    (classicalOr (Term.var 0) (classicalOr (Term.var 1) (Term.var 2)))
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl) x y z
  simp only [realize_classicalOr_eq_bOr, Term.realize_var] at h
  exact h

private lemma bAnd_comm {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) : bAnd x y = bAnd y x := by
  have h := realize_eq_of_bool_eq3 hB (classicalAnd (Term.var 0) (Term.var 1))
    (classicalAnd (Term.var 1) (Term.var 0))
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x y z
  simp only [realize_classicalAnd_eq_bAnd, Term.realize_var] at h
  exact h

private lemma bAnd_assoc {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) :
    bAnd (bAnd x y) z = bAnd x (bAnd y z) := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalAnd (classicalAnd (Term.var 0) (Term.var 1)) (Term.var 2))
    (classicalAnd (Term.var 0) (classicalAnd (Term.var 1) (Term.var 2)))
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl) x y z
  simp only [realize_classicalAnd_eq_bAnd, Term.realize_var] at h
  exact h

private lemma bOr_bAnd_self {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) : bOr x (bAnd x y) = x := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalOr (Term.var 0) (classicalAnd (Term.var 0) (Term.var 1))) (Term.var 0)
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x y z
  simp only [realize_classicalOr_eq_bOr, realize_classicalAnd_eq_bAnd, Term.realize_var] at h
  exact h

private lemma bAnd_bOr_self {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) : bAnd x (bOr x y) = x := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalAnd (Term.var 0) (classicalOr (Term.var 0) (Term.var 1))) (Term.var 0)
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x y z
  simp only [realize_classicalOr_eq_bOr, realize_classicalAnd_eq_bAnd, Term.realize_var] at h
  exact h

private lemma bAnd_bOr_distrib {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x y z : B) :
    bAnd (bOr x y) (bOr x z) = bOr x (bAnd y z) := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalAnd (classicalOr (Term.var 0) (Term.var 1))
      (classicalOr (Term.var 0) (Term.var 2)))
    (classicalOr (Term.var 0) (classicalAnd (Term.var 1) (Term.var 2)))
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl) x y z
  simp only [realize_classicalOr_eq_bOr, realize_classicalAnd_eq_bAnd, Term.realize_var] at h
  exact h

private lemma bAnd_bNeg_const {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x e₀ : B) :
    bAnd x (bNeg x) = bAnd e₀ (bNeg e₀) := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalAnd (Term.var 0) (classicalNeg (Term.var 0)))
    (classicalAnd (Term.var 1) (classicalNeg (Term.var 1)))
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x e₀ e₀
  simp only [realize_classicalAnd_eq_bAnd, realize_classicalNeg_eq_bNeg, Term.realize_var] at h
  exact h

private lemma bOr_bNeg_const {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x e₀ : B) :
    bOr e₀ (bNeg e₀) = bOr x (bNeg x) := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalOr (Term.var 1) (classicalNeg (Term.var 1)))
    (classicalOr (Term.var 0) (classicalNeg (Term.var 0)))
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x e₀ e₀
  simp only [realize_classicalOr_eq_bOr, realize_classicalNeg_eq_bNeg, Term.realize_var] at h
  exact h

private lemma bOr_self_bOr_bNeg {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x e₀ : B) :
    bOr x (bOr e₀ (bNeg e₀)) = bOr e₀ (bNeg e₀) := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalOr (Term.var 0) (classicalOr (Term.var 1) (classicalNeg (Term.var 1))))
    (classicalOr (Term.var 1) (classicalNeg (Term.var 1)))
    (fun a b _ ↦ by cases a <;> cases b <;> rfl) x e₀ e₀
  simp only [realize_classicalOr_eq_bOr, realize_classicalNeg_eq_bNeg, Term.realize_var] at h
  exact h

private lemma bOr_bAnd_bNeg_self {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (x e₀ : B) :
    bOr (bAnd e₀ (bNeg e₀)) x = x := by
  have h := realize_eq_of_bool_eq3 hB
    (classicalOr (classicalAnd (Term.var 1) (classicalNeg (Term.var 1))) (Term.var 0))
    (Term.var 0) (fun a b _ ↦ by cases a <;> cases b <;> rfl) x e₀ e₀
  simp only [realize_classicalOr_eq_bOr, realize_classicalAnd_eq_bAnd,
    realize_classicalNeg_eq_bNeg, Term.realize_var] at h
  exact h

@[ext]
private structure BoolAlgWrapper (B : Type w) : Type w where
  ofVal ::
  val : B

@[instance_reducible]
private def mkLatticeWrapper {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (e₀ : B) : Lattice (BoolAlgWrapper B) :=
  @Lattice.mk' (BoolAlgWrapper B) ⟨fun x y ↦ ⟨bOr x.val y.val⟩⟩ ⟨fun x y ↦ ⟨bAnd x.val y.val⟩⟩
    (fun x y ↦ BoolAlgWrapper.ext (bOr_comm hB x.val y.val e₀))
    (fun x y z ↦ BoolAlgWrapper.ext (bOr_assoc hB x.val y.val z.val))
    (fun x y ↦ BoolAlgWrapper.ext (bAnd_comm hB x.val y.val e₀))
    (fun x y z ↦ BoolAlgWrapper.ext (bAnd_assoc hB x.val y.val z.val))
    (fun x y ↦ BoolAlgWrapper.ext (bOr_bAnd_self hB x.val y.val e₀))
    (fun x y ↦ BoolAlgWrapper.ext (bAnd_bOr_self hB x.val y.val e₀))

@[instance_reducible]
private def mkBooleanAlgebraWrapper {B : Bundled.{w} classicalPropLang.Structure}
    (hB : B ∈ booleanPropVariety.{w}) (e₀ : B) : BooleanAlgebra (BoolAlgWrapper B) :=
  let instLat := mkLatticeWrapper hB e₀
  { instLat with
    le_sup_inf := fun x y z ↦ by
      have h : (⟨bAnd (bOr x.val y.val) (bOr x.val z.val)⟩ : BoolAlgWrapper B) =
          ⟨bOr x.val (bAnd y.val z.val)⟩ :=
        BoolAlgWrapper.ext (bAnd_bOr_distrib hB x.val y.val z.val)
      change @LE.le _ instLat.toLE ⟨bAnd (bOr x.val y.val) (bOr x.val z.val)⟩
        ⟨bOr x.val (bAnd y.val z.val)⟩
      rw [h]
    compl := fun x ↦ ⟨bNeg x.val⟩
    top := ⟨bOr e₀ (bNeg e₀)⟩
    bot := ⟨bAnd e₀ (bNeg e₀)⟩
    sdiff := fun x y ↦ ⟨bAnd x.val (bNeg y.val)⟩
    himp := fun x y ↦ ⟨bOr y.val (bNeg x.val)⟩
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun _ _ ↦ rfl
    inf_compl_le_bot := fun x ↦ by
      have h : (⟨bAnd x.val (bNeg x.val)⟩ : BoolAlgWrapper B) = ⟨bAnd e₀ (bNeg e₀)⟩ :=
        BoolAlgWrapper.ext (bAnd_bNeg_const hB x.val e₀)
      change @LE.le _ instLat.toLE ⟨bAnd x.val (bNeg x.val)⟩ ⟨bAnd e₀ (bNeg e₀)⟩
      rw [h]
    top_le_sup_compl := fun x ↦ by
      have h : (⟨bOr e₀ (bNeg e₀)⟩ : BoolAlgWrapper B) = ⟨bOr x.val (bNeg x.val)⟩ :=
        BoolAlgWrapper.ext (bOr_bNeg_const hB x.val e₀)
      change @LE.le _ instLat.toLE ⟨bOr e₀ (bNeg e₀)⟩ ⟨bOr x.val (bNeg x.val)⟩
      rw [h]
    le_top := fun x ↦ by
      rw [← @sup_eq_right _ instLat.toSemilatticeSup]
      exact BoolAlgWrapper.ext (bOr_self_bOr_bNeg hB x.val e₀)
    bot_le := fun x ↦ by
      rw [← @sup_eq_right _ instLat.toSemilatticeSup]
      exact BoolAlgWrapper.ext (bOr_bAnd_bNeg_self hB x.val e₀) }

private lemma exists_hom_bool_of_mem_booleanPropVariety
    {B : Bundled.{w} classicalPropLang.Structure} (hB : B ∈ booleanPropVariety.{w})
    {a b : B} (hab : a ≠ b) :
    ∃ h : B →[classicalPropLang] Bool, h a ≠ h b := by
  -- Step 1: equip `BoolAlgWrapper B` with a Boolean algebra and separate `d = (a \ b) ⊔ (b \ a)`.
  let instBA : BooleanAlgebra (BoolAlgWrapper B) := mkBooleanAlgebraWrapper hB a
  let wa : BoolAlgWrapper B := ⟨a⟩
  let wb : BoolAlgWrapper B := ⟨b⟩
  have hwab : wa ≠ wb := fun heq ↦ hab (congrArg BoolAlgWrapper.val heq)
  let d : BoolAlgWrapper B := (wa ⊓ wbᶜ) ⊔ (waᶜ ⊓ wb)
  have hd_ne_bot : d ≠ ⊥ := fun hd ↦ hwab <| le_antisymm
    (disjoint_compl_right_iff.mp (disjoint_iff.mpr (le_bot_iff.mp (le_sup_left.trans_eq hd))))
    (disjoint_compl_left_iff.mp (disjoint_iff.mpr (le_bot_iff.mp (le_sup_right.trans_eq hd))))
  let F : Order.PFilter (BoolAlgWrapper B) := Order.PFilter.principal d
  let I : Order.Ideal (BoolAlgWrapper B) := Order.Ideal.principal ⊥
  have hdisj : Disjoint (F : Set (BoolAlgWrapper B)) (I : Set (BoolAlgWrapper B)) :=
    Set.disjoint_left.mpr fun _ hxF hxI ↦
      hd_ne_bot (le_bot_iff.mp ((Order.PFilter.mem_principal.mp hxF).trans
        (Order.Ideal.mem_principal.mp hxI)))
  obtain ⟨J, hJ_prime, _, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  -- Step 2: build a homomorphism `B →[classicalPropLang] Bool` from the prime ideal `J`.
  have hd_not_mem : d ∉ J := Set.disjoint_left.mp hFJ (Order.PFilter.mem_principal.mpr le_rfl)
  have htop_not_mem : (⊤ : BoolAlgWrapper B) ∉ J := fun htop ↦ hd_not_mem (J.lower le_top htop)
  classical
  let χ : B → Bool := fun x ↦ decide (BoolAlgWrapper.ofVal x ∉ J)
  have hχ_and : ∀ x y : B, χ (bAnd x y) = (χ x && χ y) := fun x y ↦ by
    change decide ((BoolAlgWrapper.ofVal x ⊓ BoolAlgWrapper.ofVal y) ∉ J) =
      (decide (BoolAlgWrapper.ofVal x ∉ J) && decide (BoolAlgWrapper.ofVal y ∉ J))
    rw [← Bool.decide_and]; refine decide_eq_decide.mpr ?_
    exact ⟨fun hxy ↦
        ⟨fun hx ↦ hxy (J.lower inf_le_left hx), fun hy ↦ hxy (J.lower inf_le_right hy)⟩,
      fun ⟨hx, hy⟩ hxy ↦ (hJ_prime.mem_or_mem hxy).elim hx hy⟩
  have hχ_or : ∀ x y : B, χ (bOr x y) = (χ x || χ y) := fun x y ↦ by
    change decide ((BoolAlgWrapper.ofVal x ⊔ BoolAlgWrapper.ofVal y) ∉ J) =
      (decide (BoolAlgWrapper.ofVal x ∉ J) || decide (BoolAlgWrapper.ofVal y ∉ J))
    rw [← Bool.decide_or]; refine decide_eq_decide.mpr ⟨fun hxy ↦ ?_, fun hxy hmem ↦
      hxy.elim (fun hx ↦ hx (J.lower le_sup_left hmem)) (fun hy ↦ hy (J.lower le_sup_right hmem))⟩
    by_contra hno; push Not at hno; exact hxy (J.sup_mem hno.1 hno.2)
  have hχ_neg : ∀ x : B, χ (bNeg x) = !(χ x) := fun x ↦ by
    change decide ((BoolAlgWrapper.ofVal x)ᶜ ∉ J) = !decide (BoolAlgWrapper.ofVal x ∉ J)
    by_cases hx : BoolAlgWrapper.ofVal x ∈ J
    · have hxc : (BoolAlgWrapper.ofVal x)ᶜ ∉ J := fun hxc ↦
        htop_not_mem (sup_compl_eq_top (x := BoolAlgWrapper.ofVal x) ▸ J.sup_mem hx hxc)
      simp [hx, hxc]
    · simp [hx, hJ_prime.compl_mem_of_notMem hx]
  let hom : B →[classicalPropLang] Bool :=
    { toFun := χ
      map_fun' := fun {_} f xs ↦ by
        cases f with
        | andSym => exact (congrArg χ (congrArg _ (fin2_eq_vec xs))).trans (hχ_and (xs 0) (xs 1))
        | orSym => exact (congrArg χ (congrArg _ (fin2_eq_vec xs))).trans (hχ_or (xs 0) (xs 1))
        | negSym => exact (congrArg χ (congrArg _ (fin1_eq_vec xs))).trans (hχ_neg (xs 0))
      map_rel' := fun {_} r ↦ r.elim }
  -- Step 3: conclude `hom a ≠ hom b` from `χ d.val = true`.
  refine ⟨hom, fun heq ↦ ?_⟩
  have hd_val : χ d.val = true := decide_eq_true hd_not_mem
  have hd_calc : χ d.val = ((hom a && !(hom b)) || (!(hom a) && hom b)) := by
    change χ (bOr (bAnd a (bNeg b)) (bAnd (bNeg a) b)) = _
    rw [hχ_or, hχ_and, hχ_and, hχ_neg, hχ_neg]; rfl
  rw [hd_calc, heq] at hd_val
  cases hom b <;> simp at hd_val

/-- **Boolean Quasivariety–Variety Coincidence**: at carrier universe `0`,
`classISP {Bundled.of Bool}` coincides with the equational Boolean variety `booleanPropVariety`. -/
theorem classISP_bool_eq_booleanPropVariety :
    classISP {Bundled.of (c := classicalPropLang.Structure) Bool} = booleanPropVariety.{0} := by
  refine Set.Subset.antisymm (fun B hB ↦ ?_) (fun B hB ↦ ?_)
  · rw [mem_booleanPropVariety_iff]; intro e he
    have hISP : EquationalEntails
        (classISP {Bundled.of (c := classicalPropLang.Structure) Bool}) ∅ e := by
      rwa [classISP_eq_classS_classP, equationalEntails_classS_classP_iff]
    exact equationalEntails_anti (Set.singleton_subset_iff.mpr hB) hISP
  · rw [mem_classISP_singleton_iff_forall_ne_exists_hom]
    exact fun _ _ hab ↦ exists_hom_bool_of_mem_booleanPropVariety hB hab

/-- For any infinite variable type `Var`, the algebraic counterpart `Alg(CL)` of classical
propositional logic `boolClassicalMatrix.logic Var` at universe `0` equals `booleanPropVariety`. -/
theorem algClass_boolClassicalLogic_eq_booleanPropVariety (Var : Type uV) [Infinite Var] :
    (boolClassicalMatrix.logic Var).algClass.{0, 0, uV, 0} = booleanPropVariety.{0} :=
  (algClass_boolClassicalLogic_eq_classISP Var).trans classISP_bool_eq_booleanPropVariety

/-- Specialization of `algClass_boolClassicalLogic_eq_booleanPropVariety` to `Var = ℕ`. -/
theorem algClass_boolClassicalLogic_nat_eq_booleanPropVariety :
    (boolClassicalMatrix.logic ℕ).algClass.{0, 0, 0, 0} = booleanPropVariety.{0} :=
  algClass_boolClassicalLogic_eq_booleanPropVariety ℕ

/-- Classical propositional logic `boolClassicalMatrix.logic Var` over an infinite variable type
`Var` is algebraizable with respect to `booleanPropVariety.{0}`. -/
theorem isAlgebraizable_boolClassicalLogic_booleanPropVariety (Var : Type uV) [Infinite Var] :
    (boolClassicalMatrix.logic Var).IsAlgebraizable booleanPropVariety.{0} := by
  rw [← algClass_boolClassicalLogic_eq_booleanPropVariety Var]
  exact isAlgebraizable_boolClassicalLogic_algClass Var

private lemma nonempty_bool_embedding_of_nontrivial_booleanPropVariety
    {B : Bundled.{0} classicalPropLang.Structure} (hB : B ∈ booleanPropVariety.{0})
    [Nontrivial B] : Nonempty (Bool ↪[classicalPropLang] B) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne B
  let instBA : BooleanAlgebra (BoolAlgWrapper B) := mkBooleanAlgebraWrapper hB x
  have hntW : Nontrivial (BoolAlgWrapper B) :=
    ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg BoolAlgWrapper.val h)⟩⟩
  have hbot_ne_top : (⊥ : BoolAlgWrapper B).val ≠ (⊤ : BoolAlgWrapper B).val :=
    fun h ↦ bot_ne_top (BoolAlgWrapper.ext h)
  let g : Bool → BoolAlgWrapper B := fun b ↦ if b then ⊤ else ⊥
  let f : Bool → B := fun b ↦ (g b).val
  have hinj : Function.Injective f := fun b₁ b₂ hf ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hbot_ne_top hf)
    · exact False.elim (hbot_ne_top hf.symm)
    · rfl
  have h_and : ∀ b₁ b₂ : Bool, f (b₁ && b₂) = bAnd (f b₁) (f b₂) := fun b₁ b₂ ↦
    congrArg BoolAlgWrapper.val <| show g (b₁ && b₂) = g b₁ ⊓ g b₂ by
      cases b₁ <;> cases b₂ <;> simp [g]
  have h_or : ∀ b₁ b₂ : Bool, f (b₁ || b₂) = bOr (f b₁) (f b₂) := fun b₁ b₂ ↦
    congrArg BoolAlgWrapper.val <| show g (b₁ || b₂) = g b₁ ⊔ g b₂ by
      cases b₁ <;> cases b₂ <;> simp [g]
  have h_neg : ∀ b : Bool, f (!b) = bNeg (f b) := fun b ↦
    congrArg BoolAlgWrapper.val <| show g (!b) = (g b)ᶜ by
      cases b <;> simp [g]
  exact ⟨{ toEmbedding := ⟨f, hinj⟩
           map_fun' := fun {_} sym xs ↦ by
             cases sym with
             | andSym => exact (h_and (xs 0) (xs 1)).trans (congrArg _ (fin2_eq_vec (f ∘ xs))).symm
             | orSym => exact (h_or (xs 0) (xs 1)).trans (congrArg _ (fin2_eq_vec (f ∘ xs))).symm
             | negSym => exact (h_neg (xs 0)).trans (congrArg _ (fin1_eq_vec (f ∘ xs))).symm
           map_rel' := fun {_} r ↦ r.elim }⟩

/-- **Uniqueness of Equivalent Quasivariety Semantics for Classical Propositional Logic**: over any
infinite variable type `Var`, if `K'` is an `ISP`-closed class of bundled `classicalPropLang`
structures at universe `0` such that `boolClassicalMatrix.logic Var` is algebraizable with respect
to `K'` via `(τ, ρ)`, then `K' = classISP {Bundled.of Bool}`. -/
theorem eq_classISP_bool_of_isAlgebraizableWith_boolClassicalLogic
    {Var : Type uV} [Infinite Var]
    {K' : Set (Bundled.{0} classicalPropLang.Structure)}
    {τ : Set (classicalPropLang.Term (Fin 1) × classicalPropLang.Term (Fin 1))}
    {ρ : Set (classicalPropLang.Term (Fin 2))}
    (hISP : classISP K' = K')
    (hAlg : (boolClassicalMatrix.logic Var).IsAlgebraizableWith K' τ ρ) :
    K' = classISP {Bundled.of (c := classicalPropLang.Structure) Bool} := by
  have hsub : K' ⊆ classISP {Bundled.of (c := classicalPropLang.Structure) Bool} :=
    hAlg.subset_algClass.trans_eq (algClass_boolClassicalLogic_eq_classISP Var)
  refine Set.Subset.antisymm hsub ?_
  obtain ⟨B, hBK', hntB⟩ := hAlg.exists_nontrivial_of_isNontrivial isNontrivial_boolClassicalLogic
  have hB_var : B ∈ booleanPropVariety.{0} :=
    (classISP_bool_eq_booleanPropVariety ▸ hsub) hBK'
  obtain ⟨emb⟩ := @nonempty_bool_embedding_of_nontrivial_booleanPropVariety B hB_var hntB
  have hBool_mem : Bundled.of (c := classicalPropLang.Structure) Bool ∈ K' := by
    rw [← hISP, classISP_eq_classS_classP]
    exact mem_classS_iff.mpr ⟨B, subset_classP K' hBK', ⟨emb⟩⟩
  calc
    classISP {Bundled.of (c := classicalPropLang.Structure) Bool}
      ⊆ classISP K' := classISP_mono (Set.singleton_subset_iff.mpr hBool_mem)
    _ = K' := hISP

/-- **Uniqueness of Equivalent Quasivariety Semantics for Classical Propositional Logic**
(`IsAlgebraizable` form): any `ISP`-closed equivalent algebraic semantics `K'` of
`boolClassicalMatrix.logic Var` at universe `0` equals `classISP {Bundled.of Bool}`. -/
theorem eq_classISP_bool_of_isAlgebraizable_boolClassicalLogic
    {Var : Type uV} [Infinite Var]
    {K' : Set (Bundled.{0} classicalPropLang.Structure)}
    (hISP : classISP K' = K')
    (hAlg : (boolClassicalMatrix.logic Var).IsAlgebraizable K') :
    K' = classISP {Bundled.of (c := classicalPropLang.Structure) Bool} := by
  rcases VarSententialLogic.isAlgebraizable_iff.mp hAlg with ⟨_, _, hAlgW⟩
  exact eq_classISP_bool_of_isAlgebraizableWith_boolClassicalLogic hISP hAlgW

/-- Any `ISP`-closed equivalent algebraic semantics `K'` of `boolClassicalMatrix.logic Var` at
universe `0` coincides with the equational Boolean variety `booleanPropVariety.{0}`. -/
theorem eq_booleanPropVariety_of_isAlgebraizable_boolClassicalLogic
    {Var : Type uV} [Infinite Var]
    {K' : Set (Bundled.{0} classicalPropLang.Structure)}
    (hISP : classISP K' = K')
    (hAlg : (boolClassicalMatrix.logic Var).IsAlgebraizable K') :
    K' = booleanPropVariety.{0} :=
  (eq_classISP_bool_of_isAlgebraizable_boolClassicalLogic hISP hAlg).trans
    classISP_bool_eq_booleanPropVariety

end ClassicalBooleanVariety

end FirstOrder.Language
