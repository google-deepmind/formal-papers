/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import PaperLib.Logic.Arithmetic.ProofEnumeration
public import PaperLib.Logic.Arithmetic.Representability

/-!
# Diagonal Lemma, Tarski Undefinability, Gödel Incompleteness, and Löb's Theorem

This module proves the Carnap–Gödel syntactic diagonal lemma in arbitrary extensions
`T ⊇ robinsonQ`, Tarski's undefinability of arithmetic truth, non-`REPred`-ness of standard-model
truth, Gödel's first incompleteness theorem (both semantic-completeness form for arbitrary
consistent `RE` theories and explicit Gödel fixed-point form), Löb's theorem (`HBLConditions`),
pointwise and object-quantified uniform Löb theorems (`UniformHBLConditions`), and constructs an
explicit sound, consistent, computably axiomatized extension `(reflexiveQ, reflexiveQProv)` of
`robinsonQ` whose `Σ₁` provability predicate defines `Provable reflexiveQ` in `ℕ` and satisfies
`UniformHBLConditions`.

## Main definitions

- `PaperLib.Logic.Arithmetic.HBLConditions`: Hilbert–Bernays–Löb derivability conditions `D1`–`D3`.
- `PaperLib.Logic.Arithmetic.provInstFormula`: arithmetic formula representing
  `x ↦ Prov_T(⌈θ(x̄)⌉)`.
- `PaperLib.Logic.Arithmetic.UniformHBLConditions`: `HBLConditions` plus uniform `∀`-distribution
  `T ⊢ Prov_T(⌈∀ x, θ(x)⌉) → ∀ x, Prov_T(⌈θ(x)⌉)`.
- `PaperLib.Logic.Arithmetic.reflexiveQ`, `PaperLib.Logic.Arithmetic.reflexiveQProv`: sound,
  consistent, decidably axiomatized extension of `robinsonQ` with its exact `Σ₁` provability
  predicate satisfying `UniformHBLConditions`.

## Main results

- `PaperLib.Logic.Arithmetic.diagonal_lemma`: Carnap–Gödel syntactic fixed-point lemma in `T ⊇ Q`.
- `PaperLib.Logic.Arithmetic.tarski_undefinability`,
  `PaperLib.Logic.Arithmetic.not_rePred_trueInNat`: Tarski's undefinability of truth and
  non-`RE`-ness of `ArithSentence.TrueInNat`.
- `PaperLib.Logic.Arithmetic.godel_first_incompleteness`,
  `PaperLib.Logic.Arithmetic.godel_sentence_unprovable`: Gödel's first incompleteness theorem.
- `PaperLib.Logic.Arithmetic.lob_theorem`, `PaperLib.Logic.Arithmetic.lob_pointwise`,
  `PaperLib.Logic.Arithmetic.lob_uniform`: Löb's theorem and its pointwise and uniform forms.
- `PaperLib.Logic.Arithmetic.robinsonQ_subset_reflexiveQ`,
  `PaperLib.Logic.Arithmetic.computablePred_reflexiveQ`,
  `PaperLib.Logic.Arithmetic.reflexiveQ_trueInNat`,
  `PaperLib.Logic.Arithmetic.consistent_reflexiveQ`,
  `PaperLib.Logic.Arithmetic.isSigma1_reflexiveQProv`,
  `PaperLib.Logic.Arithmetic.reflexiveQProv_trueInNat`,
  `PaperLib.Logic.Arithmetic.uniformHBL_reflexiveQ`: full verification of `(reflexiveQ,
  reflexiveQProv)`.

## References

- K. Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I,"
  *Monatshefte für Mathematik und Physik* **38** (1931), 173–198, doi:10.1007/BF01700692.
- A. Tarski, "Der Wahrheitsbegriff in den formalisierten Sprachen," *Studia Philosophica* **1**
  (1936), 261–405.
- M. H. Löb, "Solution of a problem of Leon Henkin," *Journal of Symbolic Logic* **20** (1955),
  115–118, doi:10.2307/2266895.
- G. Boolos, *The Logic of Provability*, Cambridge University Press, Cambridge, 1993,
  ISBN 978-0-521-48325-4.

## Tags

diagonal lemma, Tarski undefinability, Gödel incompleteness, Löb's theorem, provability logic
-/

public section

namespace PaperLib.Logic.Arithmetic

/-! ### 1. Syntactic Helpers and Carnap–Gödel Diagonal Lemma -/

private lemma derivable_inst_provable_all1 {T : Set ArithSentence} {χ : ArithFormula 1}
    (h : Provable T (.all χ)) {n : ℕ} (Δ : List (ArithFormula n)) (t : ArithTerm n) :
    Derivable T Δ (χ.subst (fun _ ↦ t)) := by
  have hlift : Derivable T Δ (ArithFormula.ofSentence (.all χ)) :=
    Derivable.ofSentence_provable h Δ
  rw [ArithFormula.ofSentence_eq_subst, ArithFormula.subst_all] at hlift
  have helim := Derivable.allElim _ t hlift
  have hrew : (χ.subst (ArithTerm.liftSubst Fin.elim0)).subst0 t = χ.subst (fun _ ↦ t) := by
    rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
    congr 1
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rwa [hrew] at helim

/-- **Carnap–Gödel Syntactic Diagonal Lemma**: for every extension `T ⊇ robinsonQ` and every unary
formula `ψ : ArithFormula 1`, there exists a sentence `γ : ArithSentence` such that
`T ⊢ γ ↔ ψ(⌈γ⌉)`. -/
theorem diagonal_lemma {T : Set ArithSentence} (hQ : robinsonQ ⊆ T) (ψ : ArithFormula 1) :
    ∃ γ : ArithSentence, Provable T (γ.iff (ψ.inst1 (godelCode γ))) := by
  obtain ⟨Φ, hΦ_all⟩ := computable_funcRepresentable primrec_diagCodeFn.to_comp
  have hΦ := hΦ_all hQ
  let θ : ArithFormula 1 :=
    .all ((Φ.subst (Fin.cases (.var (Fin.succ 0)) (fun _ ↦ .var 0))).imp
      (ψ.subst (fun _ ↦ .var 0)))
  let e : ℕ := encodeFormula θ
  let γ : ArithSentence := θ.inst1 e
  have hdiag : diagCodeFn e = godelCode γ := diagCodeFn_encodeFormula θ
  have hγ_eq : γ = .all ((Φ.instParam e).imp ψ) := by
    have hΦ_sub :
        (Φ.subst (Fin.cases (.var (Fin.succ 0))
          (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 2)))).subst
          (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral e : ArithTerm 0))) =
        Φ.instParam e := by
      rw [ArithFormula.instParam_eq_subst, ArithFormula.subst_comp]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
      rw [Fin.cases_zero, Fin.cases_zero, ArithTerm.subst_var, ArithTerm.liftSubst_succ,
        ArithTerm.weaken_numeral]
    have hψ_sub : (ψ.subst (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 2))).subst
        (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral e : ArithTerm 0))) = ψ := by
      rw [ArithFormula.subst_comp]
      have hid : (fun i : Fin 1 ↦
          ((fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 2)) i).subst
            (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral e : ArithTerm 0)))) =
          ArithTerm.var :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [hid, ArithFormula.subst_id]
    change ArithFormula.all (((Φ.subst
      (Fin.cases (.var (Fin.succ 0)) (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 2)))).subst
        (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral e : ArithTerm 0)))).imp
      ((ψ.subst (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 2))).subst
        (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral e : ArithTerm 0))))) = _
    rw [hΦ_sub, hψ_sub]
  refine ⟨γ, Derivable.iffIntro ?_ ?_⟩
  · let c := godelCode γ
    have hγ_hyp : Derivable T [γ] (.all ((Φ.instParam e).imp ψ)) :=
      hγ_eq ▸ .hyp List.mem_cons_self
    have helim := Derivable.allElim _ (.numeral c) hγ_hyp
    have hrew1 : (((Φ.instParam e).imp ψ).subst0 (.numeral c)) =
        ((Φ.instParam e).subst0 (.numeral c)).imp (ψ.inst1 c) := by
      simp only [ArithFormula.subst0_eq_subst, ArithFormula.inst1_eq_subst, ArithFormula.subst_imp]
      congr 1
      congr 1
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    rw [hrew1] at helim
    have hΦ_inst := derivable_inst_provable_all1 (hΦ.2 e) [γ] (.numeral c)
    have hrew2 : (((Φ.instParam e).iff (.eq (.var 0) (.numeral (diagCodeFn e)))).subst
        (fun _ ↦ .numeral c)) =
        ((Φ.instParam e).subst0 (.numeral c)).iff (.eq (.numeral c) (.numeral c)) := by
      rw [hdiag]
      simp only [ArithFormula.subst0_eq_subst, ArithFormula.subst_iff, ArithFormula.subst_eq,
        ArithTerm.subst_var, ArithTerm.subst_numeral]
      have hsub : (Φ.instParam e).subst (Fin.cases (.numeral c) ArithTerm.var) =
          (Φ.instParam e).subst (fun _ ↦ .numeral c) := by
        congr 1; funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [hsub]
    rw [hrew2] at hΦ_inst
    have hΦ_c := Derivable.impElim (Derivable.iffElimRight hΦ_inst) (.eqRefl _ (.numeral c))
    exact .impElim helim hΦ_c
  · let c := godelCode γ
    have hc_eq : c = godelCode ((Φ.instParam e).imp ψ).all := congrArg godelCode hγ_eq
    rw [hγ_eq]
    refine .allIntro (.impIntro ?_)
    rw [← hc_eq]
    let Δ : List (ArithFormula 1) := [Φ.instParam e, (ψ.inst1 c).weaken]
    have hΦ_x := derivable_inst_provable_all1 (hΦ.2 e) Δ (.var 0)
    have hrew_x : (((Φ.instParam e).iff (.eq (.var 0) (.numeral (diagCodeFn e)))).subst
        (fun _ ↦ .var 0)) =
        (Φ.instParam e).iff (.eq (.var 0) (.numeral c)) := by
      rw [hdiag]
      have hid : (fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 1)) = ArithTerm.var :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [hid, ArithFormula.subst_id]
    rw [hrew_x] at hΦ_x
    have heq_cx : Derivable T Δ (.eq (.numeral c) (.var 0)) :=
      Derivable.eqSymm (.impElim (Derivable.iffElimLeft hΦ_x) (.hyp List.mem_cons_self))
    let ψ_lift : ArithFormula 2 := ψ.subst (fun _ ↦ .var 0)
    have hψ_c : ψ_lift.subst0 (.numeral c) = (ψ.inst1 c).weaken := by
      dsimp only [ψ_lift]
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp, ArithFormula.weaken_eq_subst,
        ArithFormula.inst1_eq_subst, ArithFormula.subst_comp]
      congr 1; funext i; refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
      simp
    have hψ_0 : ψ_lift.subst0 (.var 0) = ψ := by
      dsimp only [ψ_lift]
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
      have hid : (fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 2).subst
          (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [hid, ArithFormula.subst_id]
    have hmain : Derivable T Δ (ψ_lift.subst0 (.var 0)) :=
      .eqSubst ψ_lift (.numeral c) (.var 0) heq_cx
        (hψ_c.symm ▸ .hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [hψ_0] at hmain

/-! ### 2. Tarski's Undefinability of Truth and Non-`REPred` Truth -/

/-- **Tarski's Undefinability Theorem**: no unary arithmetic formula defines `TrueInNat` over
Gödel codes of closed sentences in the standard model `ℕ`. -/
theorem tarski_undefinability :
    ¬∃ τ : ArithFormula 1, ∀ φ : ArithSentence,
      (τ.inst1 (godelCode φ)).TrueInNat ↔ φ.TrueInNat := by
  rintro ⟨τ, hτ⟩
  obtain ⟨γ, hγ⟩ := diagonal_lemma (Set.Subset.refl robinsonQ) τ.neg
  have hsound := Provable.sound robinsonQ_trueInNat hγ
  rw [ArithSentence.trueInNat_iff_holds, ArithFormula.holds_iff,
    ← ArithSentence.trueInNat_iff_holds] at hsound
  have hneg : ((τ.neg).inst1 (godelCode γ)).Holds Fin.elim0 ↔
      ¬(τ.inst1 (godelCode γ)).TrueInNat := by
    simp [ArithSentence.trueInNat_iff_holds, ArithFormula.inst1_eq_subst]
  rw [hneg, hτ γ] at hsound
  exact iff_not_self hsound

/-- Standard-model arithmetic truth `ArithSentence.TrueInNat` is not recursively enumerable. -/
theorem not_rePred_trueInNat : ¬REPred ArithSentence.TrueInNat := by
  intro hre
  have hp : REPred (fun k : ℕ ↦ ArithSentence.TrueInNat (ofNatFormula 0 k)) :=
    hre.comp (primrec_ofNatFormula 0).to_comp
  obtain ⟨τ, _, hτ, _⟩ := rePred_sigma1_representable hp
  exact tarski_undefinability
    ⟨τ, fun φ ↦ (hτ (godelCode φ)).trans (by simp [godelCode_eq_encodeFormula])⟩

/-! ### 3. Gödel's First Incompleteness Theorem -/

/-- **Gödel's First Incompleteness Theorem (Semantic Form)**: for every consistent, recursively
enumerable theory `T : Set ArithSentence`, there exists a sentence `γ` that is true in the standard
model `ℕ` (`γ.TrueInNat`) and unprovable in `T` (`¬Provable T γ`). -/
theorem godel_first_incompleteness {T : Set ArithSentence}
    (hcons : Consistent T) (hre : REPred (· ∈ T)) :
    ∃ γ : ArithSentence, γ.TrueInNat ∧ ¬Provable T γ := by
  by_contra hno
  push Not at hno
  have heq : ∀ φ : ArithSentence, Provable T φ ↔ φ.TrueInNat := by
    intro φ
    refine ⟨fun hp ↦ ?_, hno φ⟩
    by_contra hnt
    have hneg_true : ArithSentence.TrueInNat φ.neg := by
      rwa [ArithSentence.trueInNat_iff_holds, ArithFormula.holds_neg,
        ← ArithSentence.trueInNat_iff_holds]
    have hneg_prov : Provable T φ.neg := hno φ.neg hneg_true
    exact hcons (.impElim hneg_prov hp)
  exact not_rePred_trueInNat ((rePred_provable hre).of_eq heq)

/-- **Gödel's First Incompleteness Theorem (Explicit Diagonal Sentence)**: for every sound
extension `T ⊇ robinsonQ` and every formula `prov : ArithFormula 1` defining `Provable T` in `ℕ`,
the diagonal sentence `γ` satisfying `T ⊢ γ ↔ ¬prov(⌈γ⌉)` is true in `ℕ` and unprovable in `T`. -/
theorem godel_sentence_unprovable {T : Set ArithSentence}
    (hQ : robinsonQ ⊆ T) (hSound : ∀ χ ∈ T, χ.TrueInNat) (prov : ArithFormula 1)
    (hprov : ∀ φ : ArithSentence, (prov.inst1 (godelCode φ)).TrueInNat ↔ Provable T φ) :
    ∃ γ : ArithSentence,
      Provable T (γ.iff (prov.inst1 (godelCode γ)).neg) ∧ γ.TrueInNat ∧ ¬Provable T γ := by
  obtain ⟨γ, hγ⟩ := diagonal_lemma hQ prov.neg
  have hneg_eq : (prov.neg).inst1 (godelCode γ) = (prov.inst1 (godelCode γ)).neg := by
    simp [ArithFormula.inst1_eq_subst]
  rw [hneg_eq] at hγ
  have hiff_nat : γ.TrueInNat ↔ ¬Provable T γ := by
    have hs := Provable.sound hSound hγ
    rw [ArithSentence.trueInNat_iff_holds, ArithFormula.holds_iff, ArithFormula.holds_neg,
      ← ArithSentence.trueInNat_iff_holds, ← ArithSentence.trueInNat_iff_holds] at hs
    exact hs.trans (hprov γ).not
  have hunprov : ¬Provable T γ := by
    intro hp
    have htrue : γ.TrueInNat := Provable.sound hSound hp
    exact (hiff_nat.mp htrue) hp
  exact ⟨γ, hγ, hiff_nat.mpr hunprov, hunprov⟩

/-! ### 4. Löb's Theorem (Standard, Pointwise, and Uniform Quantified Forms) -/

/-- Hilbert–Bernays–Löb derivability conditions `D1`–`D3` for `(T, prov)`. -/
structure HBLConditions (T : Set ArithSentence) (prov : ArithFormula 1) : Prop where
  /-- Necessitation (`D1`): `T ⊢ φ → T ⊢ prov(⌈φ⌉)`. -/
  d1 : ∀ {φ : ArithSentence}, Provable T φ → Provable T (prov.inst1 (godelCode φ))
  /-- Internal modus ponens (`D2`): `T ⊢ prov(⌈φ → ψ⌉) → prov(⌈φ⌉) → prov(⌈ψ⌉)`. -/
  d2 : ∀ φ ψ : ArithSentence,
    Provable T ((prov.inst1 (godelCode (φ.imp ψ))).imp
      ((prov.inst1 (godelCode φ)).imp (prov.inst1 (godelCode ψ))))
  /-- Internal `Σ₁`-completeness (`D3`): `T ⊢ prov(⌈φ⌉) → prov(⌈prov(⌈φ⌉)⌉)`. -/
  d3 : ∀ φ : ArithSentence,
    Provable T ((prov.inst1 (godelCode φ)).imp
      (prov.inst1 (godelCode (prov.inst1 (godelCode φ)))))

private lemma provable_imp_trans {T : Set ArithSentence} {α β γ : ArithSentence}
    (h₁ : Provable T (α.imp β)) (h₂ : Provable T (β.imp γ)) :
    Provable T (α.imp γ) :=
  .impIntro (.impElim (.weakenCtx h₂ (fun _ hm ↦ nomatch hm))
    (.impElim (.weakenCtx h₁ (fun _ hm ↦ nomatch hm)) (.hyp List.mem_cons_self)))

/-- **Löb's Theorem**: in any extension `T ⊇ robinsonQ` with provability predicate `prov` satisfying
`HBLConditions T prov`, `T ⊢ prov(⌈φ⌉) → φ` implies `T ⊢ φ`. -/
theorem lob_theorem {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {prov : ArithFormula 1} (hHBL : HBLConditions T prov) {φ : ArithSentence}
    (h : Provable T ((prov.inst1 (godelCode φ)).imp φ)) :
    Provable T φ := by
  let ψ : ArithFormula 1 := prov.imp (ArithFormula.ofSentence φ)
  obtain ⟨γ, hγ⟩ := diagonal_lemma hQ ψ
  have hψ_inst : ψ.inst1 (godelCode γ) = (prov.inst1 (godelCode γ)).imp φ := by
    simp only [ψ, ArithFormula.inst1_eq_subst, ArithFormula.ofSentence_eq_subst,
      ArithFormula.subst_imp, ArithFormula.subst_comp]
    congr 1
    have h0 :
        (fun i : Fin 0 ↦ (Fin.elim0 i : ArithTerm 1).subst (fun _ ↦ .numeral (godelCode γ))) =
        ArithTerm.var := funext fun i ↦ Fin.elim0 i
    rw [h0, ArithFormula.subst_id]
  rw [hψ_inst] at hγ
  let pγ := prov.inst1 (godelCode γ)
  let pφ := prov.inst1 (godelCode φ)
  have hlr : Provable T (γ.imp (pγ.imp φ)) := Derivable.iffElimLeft hγ
  have hrl : Provable T ((pγ.imp φ).imp γ) := Derivable.iffElimRight hγ
  have h1 : Provable T (pγ.imp (prov.inst1 (godelCode (pγ.imp φ)))) :=
    .impElim (hHBL.d2 γ (pγ.imp φ)) (hHBL.d1 hlr)
  have h2 : Provable T (pγ.imp ((prov.inst1 (godelCode pγ)).imp pφ)) :=
    provable_imp_trans h1 (hHBL.d2 pγ φ)
  have h3 : Provable T (pγ.imp pφ) := by
    refine .impIntro ?_
    have hpγ : Derivable T [pγ] pγ := .hyp List.mem_cons_self
    have hd3_γ : Derivable T [pγ] (prov.inst1 (godelCode pγ)) :=
      .impElim (.weakenCtx (hHBL.d3 γ) (fun _ hm ↦ nomatch hm)) hpγ
    have h2_γ : Derivable T [pγ] ((prov.inst1 (godelCode pγ)).imp pφ) :=
      .impElim (.weakenCtx h2 (fun _ hm ↦ nomatch hm)) hpγ
    exact .impElim h2_γ hd3_γ
  have h4 : Provable T (pγ.imp φ) := provable_imp_trans h3 h
  have hγ_prov : Provable T γ := .impElim hrl h4
  exact .impElim h4 (hHBL.d1 hγ_prov)

/-- **Pointwise Parameterized Löb's Theorem**: if `T ⊢ prov(⌈θ(ī)⌉) → θ(ī)` for all `i : ℕ`, then
`T ⊢ θ(ī)` for all `i : ℕ`. -/
theorem lob_pointwise {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {prov : ArithFormula 1} (hHBL : HBLConditions T prov) {θ : ArithFormula 1}
    (h : ∀ i : ℕ, Provable T ((prov.inst1 (godelCode (θ.inst1 i))).imp (θ.inst1 i))) :
    ∀ i : ℕ, Provable T (θ.inst1 i) :=
  fun i ↦ lob_theorem hQ hHBL (h i)

private def applyInst1Unpaired (u : ℕ) : ℕ :=
  applyInst1Code u.unpair.1 u.unpair.2

private lemma primrec_applyInst1Unpaired : Primrec applyInst1Unpaired :=
  primrec₂_applyInst1Code.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

private noncomputable def applyInst1GraphFormula : ArithFormula 2 :=
  Classical.choose (computable_funcRepresentable primrec_applyInst1Unpaired.to_comp)

private lemma applyInst1GraphFormula_spec {T : Set ArithSentence} (hQ : robinsonQ ⊆ T) :
    FuncRepresents T applyInst1Unpaired applyInst1GraphFormula :=
  Classical.choose_spec (computable_funcRepresentable primrec_applyInst1Unpaired.to_comp) hQ

/-- Arithmetic formula `provInstFormula prov θ : ArithFormula 1` representing
`x ↦ prov(⌈θ(x̄)⌉)` with internal free variable `x`. -/
noncomputable def provInstFormula (prov θ : ArithFormula 1) : ArithFormula 1 :=
  let te : ArithTerm 3 := .numeral (encodeFormula θ)
  let tx : ArithTerm 3 := .var (Fin.succ (Fin.succ 0))
  let ty : ArithTerm 3 := .var (Fin.succ 0)
  let tu : ArithTerm 3 := .var 0
  let hgraph : ArithFormula 3 := applyInst1GraphFormula.subst (Fin.cases tu (fun _ ↦ ty))
  .all (.all ((pairEqFormula te tx tu).imp (hgraph.imp (prov.subst (fun _ ↦ ty)))))

/-- `provInstFormula` is primitive recursive in `(prov, θ)`. -/
theorem primrec₂_provInstFormula : Primrec₂ provInstFormula := by
  let P := ArithFormula 1 × ArithFormula 1
  have hte : Primrec (fun p : P ↦ (ArithTerm.numeral (encodeFormula p.2) : ArithTerm 3)) :=
    (primrec_numeralTerm 3).comp (Primrec.encode.comp Primrec.snd)
  have htx : Primrec (fun _ : P ↦ (ArithTerm.var (Fin.succ (Fin.succ 0)) : ArithTerm 3)) :=
    Primrec.const _
  have htu : Primrec (fun _ : P ↦ (ArithTerm.var 0 : ArithTerm 3)) := Primrec.const _
  have hneg3 : Primrec (ArithFormula.neg (n := 3)) :=
    (primrec_impFormula 3).comp Primrec.id (Primrec.const (ArithFormula.bot : ArithFormula 3))
  have hdisj3 : Primrec₂ (ArithFormula.disj (n := 3)) :=
    Primrec.to₂ ((primrec_impFormula 3).comp (hneg3.comp Primrec.fst) Primrec.snd)
  have hconj3 : Primrec₂ (ArithFormula.conj (n := 3)) :=
    Primrec.to₂ (hneg3.comp ((primrec_impFormula 3).comp Primrec.fst (hneg3.comp Primrec.snd)))
  have hsucc_te : Primrec (fun p : P ↦ (ArithTerm.numeral (encodeFormula p.2 + 1) : ArithTerm 3)) :=
    (primrec_numeralTerm 3).comp (Primrec.succ.comp (Primrec.encode.comp Primrec.snd))
  have hlt_etx : Primrec (fun p : P ↦
      ArithFormula.lt (ArithTerm.numeral (encodeFormula p.2) : ArithTerm 3)
        (.var (Fin.succ (Fin.succ 0)))) :=
    ((primrec_leFormula 3).comp hsucc_te htx).of_eq fun _ ↦ rfl
  have hpair : Primrec (fun p : P ↦
      pairEqFormula (ArithTerm.numeral (encodeFormula p.2) : ArithTerm 3)
        (.var (Fin.succ (Fin.succ 0))) (.var 0)) :=
    hdisj3.comp
      (hconj3.comp hlt_etx
        ((primrec_eqFormula 3).comp
          ((primrec_addTerm 3).comp ((primrec_mulTerm 3).comp htx htx) hte) htu))
      (hconj3.comp ((primrec_leFormula 3).comp htx hte)
        ((primrec_eqFormula 3).comp
          ((primrec_addTerm 3).comp
            ((primrec_addTerm 3).comp ((primrec_mulTerm 3).comp hte hte) hte) htx) htu))
  have hhgraph : Primrec (fun _ : P ↦
      applyInst1GraphFormula.subst
        (Fin.cases (.var 0) (fun _ ↦ (.var (Fin.succ 0) : ArithTerm 3)))) :=
    Primrec.const _
  have hprov : Primrec (fun p : P ↦
      p.1.subst (fun _ ↦ (.var (Fin.succ 0) : ArithTerm 3))) :=
    (primrec_substConstFormula 1 3 (Fin.succ 0)).comp Primrec.fst
  have hbody : Primrec (fun p : P ↦ provInstFormula p.1 p.2) :=
    (primrec_allFormula 1).comp
      ((primrec_allFormula 2).comp
        ((primrec_impFormula 3).comp hpair ((primrec_impFormula 3).comp hhgraph hprov)))
  exact hbody.to₂

/-- Standard-model characterization of `provInstFormula`: `(provInstFormula prov θ)(a)` holds in
`ℕ` iff `prov(⌈θ(ā)⌉)` is true in `ℕ`. -/
@[simp]
theorem holds_provInstFormula (prov θ : ArithFormula 1) (a : ℕ) :
    (provInstFormula prov θ).Holds (fun _ ↦ a) ↔
      (prov.inst1 (godelCode (θ.inst1 a))).TrueInNat := by
  have hΦ := (applyInst1GraphFormula_spec (Set.Subset.refl robinsonQ)).1
  unfold provInstFormula
  simp only [ArithFormula.holds_all, ArithFormula.holds_imp, holds_pairEqFormula,
    ArithFormula.holds_subst, ArithTerm.eval_var, ArithTerm.eval_numeral,
    Fin.cases_zero, Fin.cases_succ]
  have hgraph_iff : ∀ u y : ℕ,
      applyInst1GraphFormula.Holds
        (fun i : Fin 2 ↦ ((Fin.cases (.var 0) (fun _ ↦ (.var (Fin.succ 0) : ArithTerm 3)) :
          Fin 2 → ArithTerm 3) i).eval (Fin.cases u (Fin.cases y (fun _ ↦ a)))) ↔
        y = applyInst1Unpaired u := by
    intro u y
    have hfun :
        (fun i : Fin 2 ↦ ((Fin.cases (.var 0) (fun _ ↦ (.var (Fin.succ 0) : ArithTerm 3)) :
          Fin 2 → ArithTerm 3) i).eval (Fin.cases u (Fin.cases y (fun _ ↦ a)))) =
        Fin.cases u (fun _ ↦ y) := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hfun, ← ArithFormula.trueInNat_inst2]
    exact hΦ u y
  simp only [hgraph_iff]
  have hcode : applyInst1Unpaired (Nat.pair (encodeFormula θ) a) = godelCode (θ.inst1 a) := by
    simp [applyInst1Unpaired]
  rw [ArithFormula.trueInNat_inst1]
  constructor
  · intro hall
    exact hall (godelCode (θ.inst1 a)) (Nat.pair (encodeFormula θ) a) rfl hcode.symm
  · rintro hp y u rfl rfl
    rwa [hcode]

/-- Standard-model truth of `(provInstFormula prov θ).inst1 a`. -/
theorem trueInNat_provInstFormula_inst1 (prov θ : ArithFormula 1) (a : ℕ) :
    ((provInstFormula prov θ).inst1 a).TrueInNat ↔
      (prov.inst1 (godelCode (θ.inst1 a))).TrueInNat := by
  rw [ArithFormula.trueInNat_inst1, holds_provInstFormula]

/-- `UniformHBLConditions` extends `HBLConditions` with internal uniform `∀`-distribution:
`T ⊢ prov(⌈∀ x, θ(x)⌉) → ∀ x, provInstFormula(prov, θ)(x)`. -/
structure UniformHBLConditions (T : Set ArithSentence) (prov : ArithFormula 1) : Prop
    extends HBLConditions T prov where
  /-- Uniform quantification distribution (`D∀`). -/
  dAll : ∀ θ : ArithFormula 1,
    Provable T ((prov.inst1 (godelCode (.all θ))).imp (.all (provInstFormula prov θ)))

/-- **Uniform Quantified Löb's Theorem**: in any extension `T ⊇ robinsonQ` satisfying
`UniformHBLConditions T prov`, if `T ⊢ ∀ x, provInstFormula(prov, θ)(x) → θ(x)`, then
`T ⊢ ∀ x, θ(x)`. -/
theorem lob_uniform {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {prov : ArithFormula 1} (hUHBL : UniformHBLConditions T prov) {θ : ArithFormula 1}
    (h : Provable T (.all ((provInstFormula prov θ).imp θ))) :
    Provable T (.all θ) := by
  refine lob_theorem hQ hUHBL.toHBLConditions (.impIntro ?_)
  let pAll : ArithSentence := prov.inst1 (godelCode (.all θ))
  have hall_prov : Derivable T [pAll] (.all (provInstFormula prov θ)) :=
    .impElim (.weakenCtx (hUHBL.dAll θ) (fun _ hm ↦ nomatch hm)) (.hyp List.mem_cons_self)
  refine .allIntro ?_
  let Δ : List (ArithFormula 1) := [pAll.weaken]
  have hw : Derivable T Δ (ArithFormula.all
      ((provInstFormula prov θ).subst
        (ArithTerm.liftSubst (fun i : Fin 0 ↦ .var i.succ)))) :=
    .weakenVar hall_prov
  have helim := Derivable.allElim _ (.var 0) hw
  have hrew : ((provInstFormula prov θ).subst
      (ArithTerm.liftSubst (fun i : Fin 0 ↦ .var i.succ))).subst0 (.var 0) =
      provInstFormula prov θ := by
    rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
    have hid : (fun i : Fin 1 ↦
        (ArithTerm.liftSubst (fun j : Fin 0 ↦ (ArithTerm.var j.succ : ArithTerm 1)) i).subst
          (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var :=
      funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    rw [hid, ArithFormula.subst_id]
  rw [hrew] at helim
  have himp := derivable_inst_provable_all1 h Δ (.var 0)
  have hid : (fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 1)) = ArithTerm.var :=
    funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hid, ArithFormula.subst_id] at himp
  exact .impElim himp helim

/-! ### 5. Sound, Computably Axiomatized Witness `(reflexiveQ, reflexiveQProv)` -/

private noncomputable def d2Axiom (π : ArithFormula 1) (φ ψ : ArithSentence) : ArithSentence :=
  ((φ.imp ψ).imp (φ.imp ψ)).imp
    ((π.inst1 (godelCode (φ.imp ψ))).imp
      ((π.inst1 (godelCode φ)).imp (π.inst1 (godelCode ψ))))

private noncomputable def d3Axiom (π : ArithFormula 1) (φ : ArithSentence) : ArithSentence :=
  (φ.imp φ).imp
    ((π.inst1 (godelCode φ)).imp
      (π.inst1 (godelCode (π.inst1 (godelCode φ)))))

private noncomputable def dAllAxiom (π θ : ArithFormula 1) : ArithSentence :=
  ((ArithFormula.all θ).imp (ArithFormula.all θ)).imp
    ((π.inst1 (godelCode (.all θ))).imp (.all (provInstFormula π θ)))

private lemma encodeFormula_lt_imp_left {n : ℕ} (α β : ArithFormula n) :
    encodeFormula α < encodeFormula (α.imp β) :=
  lt_of_le_of_lt (Nat.left_le_pair _ _) (lt_pair_of_pos_left (tag := 3) (by decide))

private lemma encodeFormula_lt_imp_right {n : ℕ} (α β : ArithFormula n) :
    encodeFormula β < encodeFormula (α.imp β) :=
  lt_of_le_of_lt (Nat.right_le_pair _ _) (lt_pair_of_pos_left (tag := 3) (by decide))

private lemma encodeFormula_lt_all {n : ℕ} (θ : ArithFormula (n + 1)) :
    encodeFormula θ < encodeFormula (ArithFormula.all θ) :=
  lt_pair_of_pos_left (tag := 4) (by decide)

private noncomputable def reflexiveExtBool (π : ArithFormula 1) (χ : ArithSentence) : Bool :=
  let B := godelCode χ
  decide (χ ∈ robinsonQList) ||
    ((List.range B).any fun i ↦
      (List.range B).any fun j ↦
        χ == d2Axiom π (ofNatFormula 0 i) (ofNatFormula 0 j)) ||
    ((List.range B).any fun i ↦ χ == d3Axiom π (ofNatFormula 0 i)) ||
    ((List.range B).any fun i ↦ χ == dAllAxiom π (ofNatFormula 1 i))

private lemma primrec₂_reflexiveExtBool : Primrec₂ reflexiveExtBool := by
  have hd2 : Primrec (fun q : (ArithFormula 1 × ArithSentence) × (ℕ × ℕ) ↦
      d2Axiom q.1.1 (ofNatFormula 0 q.2.1) (ofNatFormula 0 q.2.2)) := by
    let Q := (ArithFormula 1 × ArithSentence) × (ℕ × ℕ)
    have hπ : Primrec (fun q : Q ↦ q.1.1) := Primrec.fst.comp Primrec.fst
    have hφ : Primrec (fun q : Q ↦ ofNatFormula 0 q.2.1) :=
      (primrec_ofNatFormula 0).comp (Primrec.fst.comp Primrec.snd)
    have hψ : Primrec (fun q : Q ↦ ofNatFormula 0 q.2.2) :=
      (primrec_ofNatFormula 0).comp (Primrec.snd.comp Primrec.snd)
    have hφψ : Primrec (fun q : Q ↦ (ofNatFormula 0 q.2.1).imp (ofNatFormula 0 q.2.2)) :=
      (primrec_impFormula 0).comp hφ hψ
    have hp_φψ := primrec_inst1.comp hπ (Primrec.encode.comp hφψ)
    have hp_φ := primrec_inst1.comp hπ (Primrec.encode.comp hφ)
    have hp_ψ := primrec_inst1.comp hπ (Primrec.encode.comp hψ)
    exact (primrec_impFormula 0).comp ((primrec_impFormula 0).comp hφψ hφψ)
      ((primrec_impFormula 0).comp hp_φψ ((primrec_impFormula 0).comp hp_φ hp_ψ))
  have hd3 : Primrec (fun q : (ArithFormula 1 × ArithSentence) × ℕ ↦
      d3Axiom q.1.1 (ofNatFormula 0 q.2)) := by
    let Q := (ArithFormula 1 × ArithSentence) × ℕ
    have hπ : Primrec (fun q : Q ↦ q.1.1) := Primrec.fst.comp Primrec.fst
    have hφ : Primrec (fun q : Q ↦ ofNatFormula 0 q.2) :=
      (primrec_ofNatFormula 0).comp Primrec.snd
    have hp_φ := primrec_inst1.comp hπ (Primrec.encode.comp hφ)
    have hp_pφ := primrec_inst1.comp hπ (Primrec.encode.comp hp_φ)
    exact (primrec_impFormula 0).comp ((primrec_impFormula 0).comp hφ hφ)
      ((primrec_impFormula 0).comp hp_φ hp_pφ)
  have hdAll : Primrec (fun q : (ArithFormula 1 × ArithSentence) × ℕ ↦
      dAllAxiom q.1.1 (ofNatFormula 1 q.2)) := by
    let Q := (ArithFormula 1 × ArithSentence) × ℕ
    have hπ : Primrec (fun q : Q ↦ q.1.1) := Primrec.fst.comp Primrec.fst
    have hθ : Primrec (fun q : Q ↦ ofNatFormula 1 q.2) :=
      (primrec_ofNatFormula 1).comp Primrec.snd
    have hallθ := (primrec_allFormula 0).comp hθ
    have hp_allθ := primrec_inst1.comp hπ (Primrec.encode.comp hallθ)
    have hinst := (primrec_allFormula 0).comp (primrec₂_provInstFormula.comp hπ hθ)
    exact (primrec_impFormula 0).comp ((primrec_impFormula 0).comp hallθ hallθ)
      ((primrec_impFormula 0).comp hp_allθ hinst)
  let P := ArithFormula 1 × ArithSentence
  have hrange : Primrec (fun p : P ↦ List.range (godelCode p.2)) :=
    Primrec.list_range.comp (Primrec.encode.comp Primrec.snd)
  have hQ_mem : Primrec (fun p : P ↦ decide (p.2 ∈ robinsonQList)) :=
    (Primrec.list_any (Primrec.const robinsonQList)
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq fun ⟨_, χ⟩ ↦ by
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨b, hb, hEq⟩ ↦ (beq_iff_eq.mp hEq) ▸ hb,
          fun h ↦ ⟨χ, h, beq_self_eq_true χ⟩⟩
  have hany_inner : Primrec (fun q : P × ℕ ↦
      (List.range (godelCode q.1.2)).any fun j ↦
        q.1.2 == d2Axiom q.1.1 (ofNatFormula 0 q.2) (ofNatFormula 0 j)) :=
    Primrec.list_any (hrange.comp Primrec.fst)
      (Primrec.beq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (hd2.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))).to₂
  have hany2 : Primrec (fun p : P ↦
      (List.range (godelCode p.2)).any fun i ↦
        (List.range (godelCode p.2)).any fun j ↦
          p.2 == d2Axiom p.1 (ofNatFormula 0 i) (ofNatFormula 0 j)) :=
    Primrec.list_any hrange hany_inner.to₂
  have hany3 : Primrec (fun p : P ↦
      (List.range (godelCode p.2)).any fun i ↦ p.2 == d3Axiom p.1 (ofNatFormula 0 i)) :=
    Primrec.list_any hrange
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) hd3).to₂
  have hanyAll : Primrec (fun p : P ↦
      (List.range (godelCode p.2)).any fun i ↦ p.2 == dAllAxiom p.1 (ofNatFormula 1 i)) :=
    Primrec.list_any hrange
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) hdAll).to₂
  exact (Primrec.or.comp
    (Primrec.or.comp (Primrec.or.comp hQ_mem hany2) hany3) hanyAll).to₂

private noncomputable def reflexiveExt (π : ArithFormula 1) : Set ArithSentence :=
  {χ | reflexiveExtBool π χ = true}

private lemma robinsonQ_subset_reflexiveExt (π : ArithFormula 1) :
    robinsonQ ⊆ reflexiveExt π := by
  intro χ hχ
  change reflexiveExtBool π χ = true
  unfold reflexiveExtBool
  have hm : χ ∈ robinsonQList := mem_robinsonQList_iff_mem_robinsonQ.mpr hχ
  simp [hm]

private lemma d2Axiom_mem_reflexiveExt (π : ArithFormula 1) (φ ψ : ArithSentence) :
    d2Axiom π φ ψ ∈ reflexiveExt π := by
  change reflexiveExtBool π (d2Axiom π φ ψ) = true
  unfold reflexiveExtBool
  have hφ : encodeFormula φ < godelCode (d2Axiom π φ ψ) :=
    lt_trans (encodeFormula_lt_imp_left φ ψ)
      (lt_trans (encodeFormula_lt_imp_left (φ.imp ψ) (φ.imp ψ))
        (encodeFormula_lt_imp_left _ _))
  have hψ : encodeFormula ψ < godelCode (d2Axiom π φ ψ) :=
    lt_trans (encodeFormula_lt_imp_right φ ψ)
      (lt_trans (encodeFormula_lt_imp_left (φ.imp ψ) (φ.imp ψ))
        (encodeFormula_lt_imp_left _ _))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact Or.inl (Or.inl (Or.inr
    ⟨encodeFormula φ, hφ, encodeFormula ψ, hψ, by simp⟩))

private lemma d3Axiom_mem_reflexiveExt (π : ArithFormula 1) (φ : ArithSentence) :
    d3Axiom π φ ∈ reflexiveExt π := by
  change reflexiveExtBool π (d3Axiom π φ) = true
  unfold reflexiveExtBool
  have hφ : encodeFormula φ < godelCode (d3Axiom π φ) :=
    lt_trans (encodeFormula_lt_imp_left φ φ) (encodeFormula_lt_imp_left (φ.imp φ) _)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact Or.inl (Or.inr ⟨encodeFormula φ, hφ, by simp⟩)

private lemma dAllAxiom_mem_reflexiveExt (π θ : ArithFormula 1) :
    dAllAxiom π θ ∈ reflexiveExt π := by
  change reflexiveExtBool π (dAllAxiom π θ) = true
  unfold reflexiveExtBool
  have hθ : encodeFormula θ < godelCode (dAllAxiom π θ) :=
    lt_trans (encodeFormula_lt_all θ)
      (lt_trans (encodeFormula_lt_imp_left (.all θ) (.all θ))
        (encodeFormula_lt_imp_left _ _))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact Or.inr ⟨encodeFormula θ, hθ, by simp⟩

private def selfParam (k : ℕ) : ArithFormula 1 :=
  (ofNatFormula 2 k).instParam k

private lemma primrec_selfParam : Primrec selfParam :=
  primrec_instParam.comp (primrec_ofNatFormula 2) Primrec.id

private lemma rePred_provable_selfParam :
    REPred (Function.uncurry fun k m : ℕ ↦
      Provable (reflexiveExt (selfParam k)) (ofNatFormula 0 m)) :=
  rePred_provable_boolFamily
    (primrec₂_reflexiveExtBool.comp (primrec_selfParam.comp Primrec.fst) Primrec.snd).to₂

private noncomputable def univReflProvFormula : ArithFormula 2 :=
  Classical.choose (rePred2_sigma1_representable rePred_provable_selfParam)

private lemma univReflProvFormula_spec :
    IsSigma1 univReflProvFormula ∧
      (∀ k m : ℕ, (univReflProvFormula.inst2 k m).TrueInNat ↔
        Provable (reflexiveExt (selfParam k)) (ofNatFormula 0 m)) ∧
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → ∀ k m : ℕ,
        Provable (reflexiveExt (selfParam k)) (ofNatFormula 0 m) →
          Provable T (univReflProvFormula.inst2 k m) :=
  Classical.choose_spec (rePred2_sigma1_representable rePred_provable_selfParam)

/-- Canonical `Σ₁` provability predicate `reflexiveQProv : ArithFormula 1` of `reflexiveQ`. -/
noncomputable def reflexiveQProv : ArithFormula 1 :=
  selfParam (encodeFormula univReflProvFormula)

/-- Sound, consistent, decidably axiomatized extension `reflexiveQ ⊇ robinsonQ` closed under
internal modus ponens, internal `Σ₁`-completeness, and uniform `∀`-distribution for
`reflexiveQProv`. -/
noncomputable def reflexiveQ : Set ArithSentence :=
  reflexiveExt reflexiveQProv

/-- `reflexiveQ` extends Robinson arithmetic `robinsonQ`. -/
theorem robinsonQ_subset_reflexiveQ : robinsonQ ⊆ reflexiveQ :=
  robinsonQ_subset_reflexiveExt reflexiveQProv

/-- Membership in `reflexiveQ` is decidable (`ComputablePred`). -/
theorem computablePred_reflexiveQ : ComputablePred (· ∈ reflexiveQ) :=
  (Primrec.eq.comp
    (primrec₂_reflexiveExtBool.comp (Primrec.const reflexiveQProv) Primrec.id)
    (Primrec.const true)).computablePred

/-- `reflexiveQProv` is a `Σ₁` formula. -/
theorem isSigma1_reflexiveQProv : IsSigma1 reflexiveQProv := by
  have heq : reflexiveQProv =
      univReflProvFormula.instParam (encodeFormula univReflProvFormula) := by
    simp [reflexiveQProv, selfParam]
  rw [heq, ArithFormula.instParam_eq_subst]
  exact univReflProvFormula_spec.1.subst _

/-- `reflexiveQProv` defines `Provable reflexiveQ` in the standard model `ℕ`. -/
theorem reflexiveQProv_trueInNat (φ : ArithSentence) :
    (reflexiveQProv.inst1 (godelCode φ)).TrueInNat ↔ Provable reflexiveQ φ := by
  let k₀ := encodeFormula univReflProvFormula
  have h1 : reflexiveQProv.inst1 (godelCode φ) =
      univReflProvFormula.inst2 k₀ (godelCode φ) := by
    simp [reflexiveQProv, selfParam, k₀]
  rw [h1, univReflProvFormula_spec.2.1 k₀ (godelCode φ)]
  simp [reflexiveQ, reflexiveQProv, k₀, godelCode_eq_encodeFormula]

/-- Every axiom of `reflexiveQ` is true in the standard model `ℕ`. -/
theorem reflexiveQ_trueInNat : ∀ {χ : ArithSentence}, χ ∈ reflexiveQ → χ.TrueInNat := by
  intro χ hχ
  change reflexiveExtBool reflexiveQProv χ = true at hχ
  unfold reflexiveExtBool at hχ
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hχ
  rcases hχ with ((hQ | ⟨i, _, j, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · exact robinsonQ_trueInNat χ (mem_robinsonQList_iff_mem_robinsonQ.mp hQ)
  · rw [d2Axiom, ArithSentence.trueInNat_iff_holds]
    simp only [ArithFormula.holds_imp, ← ArithSentence.trueInNat_iff_holds]
    intro _ h1 h2
    have hp1 := (reflexiveQProv_trueInNat _).mp h1
    have hp2 := (reflexiveQProv_trueInNat _).mp h2
    exact (reflexiveQProv_trueInNat _).mpr (.impElim hp1 hp2)
  · rw [d3Axiom, ArithSentence.trueInNat_iff_holds]
    simp only [ArithFormula.holds_imp, ← ArithSentence.trueInNat_iff_holds]
    intro _ h1
    have hholds : reflexiveQProv.Holds (fun _ ↦ godelCode (ofNatFormula 0 i)) :=
      (ArithFormula.trueInNat_inst1 reflexiveQProv _).mp h1
    have hprov : Provable reflexiveQ
        (reflexiveQProv.inst1 (godelCode (ofNatFormula 0 i))) :=
      sigma1_complete robinsonQ_subset_reflexiveQ isSigma1_reflexiveQProv _ hholds
    exact (reflexiveQProv_trueInNat _).mpr hprov
  · rw [dAllAxiom, ArithSentence.trueInNat_iff_holds]
    simp only [ArithFormula.holds_imp, ArithFormula.holds_all]
    intro _ h1 a
    rw [← ArithSentence.trueInNat_iff_holds] at h1
    have hp_all := (reflexiveQProv_trueInNat _).mp h1
    have helim := Derivable.allElim (ofNatFormula 1 i) (.numeral a) hp_all
    have hrew : (ofNatFormula 1 i).subst0 (.numeral a) = (ofNatFormula 1 i).inst1 a := by
      rw [ArithFormula.subst0_eq_subst, ArithFormula.inst1_eq_subst]
      congr 1; funext r; exact Fin.cases rfl (fun s ↦ Fin.elim0 s) r
    rw [hrew] at helim
    have ha_env : (Fin.cases a Fin.elim0 : Fin 1 → ℕ) = (fun _ ↦ a) :=
      funext fun r ↦ Fin.cases rfl (fun s ↦ Fin.elim0 s) r
    rw [ha_env, holds_provInstFormula]
    exact (reflexiveQProv_trueInNat _).mpr helim

/-- `reflexiveQ` is consistent. -/
theorem consistent_reflexiveQ : Consistent reflexiveQ :=
  consistent_of_trueInNat fun _ hχ ↦ reflexiveQ_trueInNat hχ

/-- `(reflexiveQ, reflexiveQProv)` satisfies `UniformHBLConditions` (and hence `HBLConditions`). -/
theorem uniformHBL_reflexiveQ : UniformHBLConditions reflexiveQ reflexiveQProv where
  d1 := fun {φ} hφ ↦ by
    have htrue := (reflexiveQProv_trueInNat φ).mpr hφ
    have hholds := (ArithFormula.trueInNat_inst1 reflexiveQProv (godelCode φ)).mp htrue
    exact sigma1_complete robinsonQ_subset_reflexiveQ isSigma1_reflexiveQProv _ hholds
  d2 := fun φ ψ ↦
    .impElim (.ax (d2Axiom_mem_reflexiveExt reflexiveQProv φ ψ))
      (.impIntro (.hyp List.mem_cons_self))
  d3 := fun φ ↦
    .impElim (.ax (d3Axiom_mem_reflexiveExt reflexiveQProv φ))
      (.impIntro (.hyp List.mem_cons_self))
  dAll := fun θ ↦
    .impElim (.ax (dAllAxiom_mem_reflexiveExt reflexiveQProv θ))
      (.impIntro (.hyp List.mem_cons_self))

end PaperLib.Logic.Arithmetic
