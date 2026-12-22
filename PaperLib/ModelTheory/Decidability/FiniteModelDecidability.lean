module

public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import PaperLib.ModelTheory.Interpretation.PiecewiseInterpretation

import Mathlib.Computability.Halting
import Mathlib.ModelTheory.Order
import TauCeti.Computability.RE

/-!
# Decidability of Complete Theories of Finite Structures and Obstructions to Undecidability

This module proves that the complete theory `L.completeTheory M` of any finite nonempty structure
`M` over a finite computable first-order language `L` is decidable (by constructing a finite
characteristic diagram sentence `finDiagSentence L M` characterizing `M` up to `L`-isomorphism
and applying Post's theorem), and derives four finite-model obstructions:

1. No theory admitting a finite nonempty model can piecewise-interpret `theoryR`
   (`Theory.not_piecewiseInterprets_theoryR_of_finite_model`), nor interpret `theoryR`
   one-dimensionally (`Theory.not_interprets_of_finite_model`).
2. No finitely axiomatizable essentially undecidable theory over any computable language (even an
   infinite one) can admit a finite nonempty model
   (`Theory.not_isEssentiallyUndecidable_of_finite_model`), proved by collapsing unused symbols
   outside a finite subsignature into a finite computable language `LPlus`.
3. No theory admitting a finite nonempty model can piecewise-interpret an essentially undecidable
   theory over a finite computable language (`Theory.not_piecewiseInterprets_of_finite_model`).
4. Concrete nontrivial positive and negative witnesses on `Bool` equipped with
   `Language.orderStructure Bool`.

## Main declarations

- `FirstOrder.Language.Theory.isDecidable_completeTheory_of_finite`: every finite nonempty
  structure over a finite computable language has a decidable complete theory.
- `FirstOrder.Language.Theory.not_piecewiseInterprets_theoryR_of_finite_model`,
  `FirstOrder.Language.Theory.not_interprets_of_finite_model`: no theory with a finite nonempty
  model can piecewise-interpret or interpret `theoryR`.
- `FirstOrder.Language.Theory.not_isEssentiallyUndecidable_of_finite_model`: no finitely
  axiomatizable essentially undecidable theory over a computable language admits a finite nonempty
  model.
- `FirstOrder.Language.Theory.not_piecewiseInterprets_of_finite_model`: no theory with a finite
  nonempty model can piecewise-interpret an essentially undecidable theory over a finite computable
  language.
- `FirstOrder.Language.Theory.isDecidable_completeTheory_bool_order`,
  `FirstOrder.Language.Theory.not_isEssentiallyUndecidable_completeTheory_bool_order`,
  `FirstOrder.Language.Theory.not_interprets_completeTheory_bool_order_theoryR`,
  `FirstOrder.Language.Theory.not_piecewiseInterprets_completeTheory_bool_order_theoryR`:
  concrete nontrivial witnesses on `Bool` with `Language.orderStructure Bool`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language.Theory

open FirstOrder

/-! ### 1. Complete Theories of Finite Structures -/

section CompleteTheoryDecidable

private noncomputable def finDiagList (L : Language.{0, 0})
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (M : Type*) [L.Structure M] [Finite M] :
    List (L.BoundedFormula Empty (@Fintype.card M (Fintype.ofFinite M))) := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite (Σ n, L.Functions n)
  let _ := Fintype.ofFinite (Σ n, L.Relations n)
  let kM := Fintype.card M
  let eM := (Fintype.equivFin M).symm
  let distinct : List (L.BoundedFormula Empty kM) :=
    (List.finRange kM).flatMap fun i ↦ (List.finRange kM).filterMap fun j ↦
      if i ≠ j then some (∼((&i : L.Term _) =' &j)) else none
  let surj : L.BoundedFormula Empty kM :=
    ∀' (BoundedFormula.listSup (List.ofFn fun i : Fin kM ↦
      (&(Fin.castSucc i) : L.Term (Empty ⊕ Fin (kM + 1))) =' &(Fin.last kM)))
  let funAtoms : List (L.BoundedFormula Empty kM) :=
    (Finset.univ : Finset (Σ m, L.Functions m)).toList.flatMap fun ⟨_, f⟩ ↦
      (Finset.univ : Finset (Fin _ → Fin kM)).toList.map fun xs ↦
        Term.func f (fun i ↦ &(xs i)) =' &(eM.symm (Structure.funMap f (fun i ↦ eM (xs i))))
  let relAtoms : List (L.BoundedFormula Empty kM) :=
    (Finset.univ : Finset (Σ m, L.Relations m)).toList.flatMap fun ⟨_, R⟩ ↦
      (Finset.univ : Finset (Fin _ → Fin kM)).toList.map fun xs ↦
        if Structure.RelMap R (fun i ↦ eM (xs i)) then BoundedFormula.rel R (fun i ↦ &(xs i))
        else ∼(BoundedFormula.rel R (fun i ↦ &(xs i)))
  exact distinct ++ [surj] ++ funAtoms ++ relAtoms

private noncomputable def finDiagSentence (L : Language.{0, 0})
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (M : Type*) [L.Structure M] [Finite M] : L.Sentence :=
  ((finDiagList L M).foldr (· ⊓ ·) ⊤).exs

private lemma models_finDiagSentence {L : Language.{0, 0}}
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (M : Type*) [L.Structure M] [Finite M] :
    M ⊨ finDiagSentence L M := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite (Σ n, L.Functions n)
  let _ := Fintype.ofFinite (Σ n, L.Relations n)
  let eM := (Fintype.equivFin M).symm
  rw [finDiagSentence, Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim]
  rw [BoundedFormula.realize_exs]
  refine ⟨eM, ?_⟩
  rw [BoundedFormula.realize_foldr_inf]
  intro φ hφ
  simp only [finDiagList, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Finset.mem_toList, Finset.mem_univ, List.mem_map, Sigma.exists] at hφ
  rcases hφ with (((⟨_, _, hne, rfl⟩ | rfl) | ⟨m, f, xs, rfl⟩) | ⟨m, R, xs, rfl⟩)
  · simp [hne, eM.injective.ne]
  · simp only [BoundedFormula.realize_all, BoundedFormula.realize_listSup, List.mem_ofFn]
    intro y; obtain ⟨i, hi⟩ := eM.surjective y
    exact ⟨_, ⟨i, rfl⟩, by simp [hi]⟩
  · simp [BoundedFormula.realize_bdEqual, eM]
  · split_ifs with hr
    · change Structure.RelMap R _
      exact hr
    · change ¬ Structure.RelMap R _
      exact hr

private lemma equiv_of_models_finDiagSentence {L : Language.{0, 0}}
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (M N : Type*) [L.Structure M] [L.Structure N] [Finite M]
    (hN : N ⊨ finDiagSentence L M) : Nonempty (M ≃[L] N) := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite (Σ n, L.Functions n)
  let _ := Fintype.ofFinite (Σ n, L.Relations n)
  let kM := Fintype.card M
  let eM := (Fintype.equivFin M).symm
  rw [finDiagSentence, Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim] at hN
  change Formula.Realize _ Empty.elim at hN
  rw [BoundedFormula.realize_exs] at hN
  obtain ⟨w, hw⟩ := hN
  rw [BoundedFormula.realize_foldr_inf] at hw
  have hinj : Function.Injective w := fun i j hij ↦ by
    by_contra hne
    have hmem : ∼((&i : L.Term _) =' &j) ∈ finDiagList L M := by
      simp only [finDiagList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
      exact .inl (.inl (.inl ⟨i, j, hne, rfl⟩))
    have hneq := hw _ hmem
    simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual] at hneq
    exact hneq hij
  have hsurj : Function.Surjective w := fun y ↦ by
    have hmem : (∀' (BoundedFormula.listSup (List.ofFn fun i : Fin kM ↦
        (&(Fin.castSucc i) : L.Term (Empty ⊕ Fin (kM + 1))) =' &(Fin.last kM)))) ∈
        finDiagList L M := by
      simp [finDiagList, kM]
    have hsur := hw _ hmem
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_listSup, List.mem_ofFn] at hsur
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hsur y
    simp only [BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc_castSucc] at hi
    rw [Fin.snoc_last] at hi
    exact ⟨i, hi⟩
  let φ : M ≃ N := (eM.symm).trans (Equiv.ofBijective w ⟨hinj, hsurj⟩)
  refine ⟨{ φ with map_fun' := fun {m} f as ↦ ?_, map_rel' := fun {m} R as ↦ ?_ }⟩
  · let xs : Fin m → Fin kM := fun i ↦ eM.symm (as i)
    have hmem : (Term.func f (fun i ↦ &(xs i)) ='
        &(eM.symm (Structure.funMap f (fun i ↦ eM (xs i))))) ∈ finDiagList L M := by
      simp only [finDiagList, List.mem_append, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, List.mem_map, Sigma.exists, true_and]
      exact .inl (.inr ⟨m, f, xs, rfl⟩)
    have hfun := hw _ hmem
    simp only [BoundedFormula.realize_bdEqual, Term.realize_func, Function.comp_apply,
      Term.realize_var, Sum.elim_inr] at hfun
    have hxs : (fun i ↦ eM (xs i)) = as := funext fun i ↦ eM.apply_symm_apply (as i)
    have hwa : (fun i ↦ w (xs i)) = φ ∘ as := rfl
    have hret : φ (Structure.funMap f as) = w (eM.symm (Structure.funMap f as)) := rfl
    rw [hxs, hwa] at hfun
    change φ (Structure.funMap f as) = Structure.funMap f (φ ∘ as)
    rw [hret, hfun]
  · let xs : Fin m → Fin kM := fun i ↦ eM.symm (as i)
    have hmem : (if Structure.RelMap R (fun i ↦ eM (xs i)) then
        BoundedFormula.rel R (fun i ↦ &(xs i))
        else ∼(BoundedFormula.rel R (fun i ↦ &(xs i)))) ∈ finDiagList L M := by
      simp only [finDiagList, List.mem_append, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, List.mem_map, Sigma.exists, true_and]
      exact .inr ⟨m, R, xs, rfl⟩
    have hrel := hw _ hmem
    have hxs : (fun i ↦ eM (xs i)) = as := funext fun i ↦ eM.apply_symm_apply (as i)
    split_ifs at hrel with hr
    · rw [hxs] at hr
      change Structure.RelMap R (φ ∘ as) at hrel
      exact ⟨fun _ ↦ hr, fun _ ↦ hrel⟩
    · rw [hxs] at hr
      change ¬ Structure.RelMap R (φ ∘ as) at hrel
      exact ⟨fun h ↦ False.elim (hrel h), fun h ↦ False.elim (hr h)⟩

/-- The complete theory `L.completeTheory M` of any finite nonempty structure `M` over a finite
computable language `L` is decidable. -/
theorem isDecidable_completeTheory_of_finite {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (M : Type*) [L.Structure M] [Finite M] [Nonempty M] :
    (L.completeTheory M).IsDecidable := by
  let D : L.Theory := {finDiagSentence L M}
  have _ : M ⊨ D := (model_singleton_iff ..).mpr (models_finDiagSentence M)
  have heq : ∀ σ : L.Sentence, D ⊨ᵇ σ ↔ M ⊨ σ := fun σ ↦ by
    refine ⟨fun h ↦ h.realize_sentence M, fun hM ↦ models_sentence_iff.mpr fun N ↦ ?_⟩
    obtain ⟨e⟩ := equiv_of_models_finDiagSentence M N ((model_singleton_iff ..).mp N.is_model)
    exact (StrongHomClass.realize_sentence e σ).mp hM
  have hcomp : D.IsComplete := ⟨Model.isSatisfiable M, fun σ ↦ by
    by_cases hσ : M ⊨ σ
    · exact .inl ((heq σ).mpr hσ)
    · exact .inr ((heq ∼σ).mpr hσ)⟩
  have hDdec : D.IsDecidable :=
    isDecidable_of_isComplete_of_isRE hcomp (IsRE.of_finite (Set.finite_singleton _))
  exact (isDecidable_congr fun σ ↦ by
    rw [heq σ, (completeTheory_isDeductivelyClosed M).models_iff_mem,
      Language.mem_completeTheory]).mpr hDdec

end CompleteTheoryDecidable

/-! ### 2. Finite-Model Obstructions to Interpretations and Essential Undecidability -/

section FiniteModelObstructions

/-- No theory admitting a finite nonempty model can piecewise-interpret
`FirstOrder.Arithmetic.theoryR`. -/
theorem not_piecewiseInterprets_theoryR_of_finite_model {L : Language.{0, 0}} {T : L.Theory}
    (M : Type*) [L.Structure M] [Finite M] [Nonempty M] [M ⊨ T] :
    ¬ T.PiecewiseInterprets FirstOrder.Arithmetic.theoryR := by
  intro h
  obtain ⟨N, _, _, _, _⟩ :=
    h.exists_finite_model ⟨M, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact not_injective_infinite_finite (FirstOrder.Arithmetic.evalNumeral N)
    FirstOrder.Arithmetic.evalNumeral_injective

/-- No theory that admits a finite nonempty model can interpret `FirstOrder.Arithmetic.theoryR`. -/
theorem not_interprets_of_finite_model {L : Language.{0, 0}} {T : L.Theory}
    (M : Type*) [L.Structure M] [Finite M] [Nonempty M] [M ⊨ T] :
    ¬ T.Interprets FirstOrder.Arithmetic.theoryR := fun h ↦
  not_piecewiseInterprets_theoryR_of_finite_model M h.piecewise

private def termFuncs {L : Language} [DecidableEq (Σ n, L.Functions n)] {α : Type*} :
    L.Term α → Finset (Σ n, L.Functions n)
  | .var _ => ∅
  | .func f ts => insert ⟨_, f⟩ (Finset.univ.biUnion fun i ↦ termFuncs (ts i))

private def formulaFuncs {L : Language} [DecidableEq (Σ n, L.Functions n)] {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → Finset (Σ n, L.Functions n)
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => termFuncs t₁ ∪ termFuncs t₂
  | _, .rel _ ts => Finset.univ.biUnion fun i ↦ termFuncs (ts i)
  | _, .imp φ₁ φ₂ => formulaFuncs φ₁ ∪ formulaFuncs φ₂
  | _, .all φ => formulaFuncs φ

private def formulaRels {L : Language} [DecidableEq (Σ n, L.Relations n)] {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → Finset (Σ n, L.Relations n)
  | _, .falsum => ∅
  | _, .equal _ _ => ∅
  | _, .rel R _ => {⟨_, R⟩}
  | _, .imp φ₁ φ₂ => formulaRels φ₁ ∪ formulaRels φ₂
  | _, .all φ => formulaRels φ

private abbrev LFin {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) : Language.{0, 0} where
  Functions n := { f : L.Functions n // ⟨n, f⟩ ∈ SF }
  Relations n := { R : L.Relations n // ⟨n, R⟩ ∈ SR }

private instance instFiniteLFinFuncs {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) : Finite (Σ n, (LFin SF SR).Functions n) := by
  classical
  refine Finite.of_injective (fun ⟨n, f⟩ ↦ (⟨⟨n, f.val⟩, f.property⟩ : SF)) ?_
  rintro ⟨n₁, f₁, h₁⟩ ⟨n₂, f₂, h₂⟩ h; cases h; rfl

private instance instFiniteLFinRels {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) : Finite (Σ n, (LFin SF SR).Relations n) := by
  classical
  refine Finite.of_injective (fun ⟨n, R⟩ ↦ (⟨⟨n, R.val⟩, R.property⟩ : SR)) ?_
  rintro ⟨n₁, R₁, h₁⟩ ⟨n₂, R₂, h₂⟩ h; cases h; rfl

private instance instFiniteLPlusFuncs {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) :
    Finite (Σ n, ((LFin SF SR).withConstants PUnit.{1}).Functions n) := by
  let _ : Finite (Σ n, (Language.constantsOn PUnit.{1}).Functions n) :=
    Finite.of_equiv PUnit.{1}
      { toFun := fun u ↦ ⟨0, u⟩, invFun := fun | ⟨0, u⟩ => u
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨0, _⟩ => rfl }
  exact Finite.of_equiv ((Σ n, (LFin SF SR).Functions n) ⊕
      (Σ n, (Language.constantsOn PUnit.{1}).Functions n))
    { toFun := Sum.elim (fun ⟨n, f⟩ ↦ ⟨n, .inl f⟩) (fun ⟨n, c⟩ ↦ ⟨n, .inr c⟩)
      invFun := fun | ⟨n, .inl f⟩ => .inl ⟨n, f⟩ | ⟨n, .inr c⟩ => .inr ⟨n, c⟩
      left_inv := fun | .inl ⟨_, _⟩ | .inr ⟨_, _⟩ => rfl
      right_inv := fun | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => rfl }

private instance instFiniteLPlusRels {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) :
    Finite (Σ n, ((LFin SF SR).withConstants PUnit.{1}).Relations n) :=
  Finite.of_equiv (Σ n, (LFin SF SR).Relations n)
    { toFun := fun ⟨n, R⟩ ↦ ⟨n, .inl R⟩
      invFun := fun | ⟨n, .inl R⟩ => ⟨n, R⟩ | ⟨_, .inr r⟩ => r.elim
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun | ⟨_, .inl _⟩ => rfl | ⟨_, .inr r⟩ => r.elim }

private abbrev LPlus {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) : Language.{0, 0} :=
  (LFin SF SR).withConstants PUnit.{1}

private def inlFun {L : Language.{0, 0}} {SF : Finset (Σ n, L.Functions n)}
    {SR : Finset (Σ n, L.Relations n)} {n : ℕ} (f : (LFin SF SR).Functions n) :
    (LPlus SF SR).Functions n :=
  Sum.inl f

private def cUnit {L : Language.{0, 0}} (SF : Finset (Σ n, L.Functions n))
    (SR : Finset (Σ n, L.Relations n)) : (LPlus SF SR).Functions 0 :=
  (Sum.inr PUnit.unit : (LFin SF SR).Functions 0 ⊕ (Language.constantsOn PUnit.{1}).Functions 0)

private def inlRel {L : Language.{0, 0}} {SF : Finset (Σ n, L.Functions n)}
    {SR : Finset (Σ n, L.Relations n)} {n : ℕ} (R : (LFin SF SR).Relations n) :
    (LPlus SF SR).Relations n :=
  Sum.inl R

private noncomputable def collapseTerm {L : Language.{0, 0}}
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n)) {α : Type*} :
    L.Term α → (LPlus SF SR).Term α
  | .var a => .var a
  | .func f ts =>
    let _ := Classical.propDecidable (⟨_, f⟩ ∈ SF)
    if h : ⟨_, f⟩ ∈ SF then Term.func (inlFun ⟨f, h⟩) fun i ↦ collapseTerm SF SR (ts i)
    else Term.func (cUnit SF SR) finZeroElim

private noncomputable def collapseFormula {L : Language.{0, 0}}
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n)) {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → (LPlus SF SR).BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (collapseTerm SF SR t₁) (collapseTerm SF SR t₂)
  | _, .rel R ts =>
    let _ := Classical.propDecidable (⟨_, R⟩ ∈ SR)
    if h : ⟨_, R⟩ ∈ SR then BoundedFormula.rel (inlRel ⟨R, h⟩) fun i ↦ collapseTerm SF SR (ts i)
    else .falsum
  | _, .imp φ₁ φ₂ => (collapseFormula SF SR φ₁).imp (collapseFormula SF SR φ₂)
  | _, .all φ => (collapseFormula SF SR φ).all

@[instance_reducible]
private noncomputable def trimStruct {L : Language.{0, 0}} (M : Type*) [L.Structure M] [Nonempty M]
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n)) : L.Structure M where
  funMap {n} f xs :=
    let _ := Classical.propDecidable (⟨n, f⟩ ∈ SF)
    if ⟨n, f⟩ ∈ SF then Structure.funMap f xs else Classical.arbitrary M
  RelMap {n} R xs :=
    let _ := Classical.propDecidable (⟨n, R⟩ ∈ SR)
    ⟨n, R⟩ ∈ SR ∧ Structure.RelMap R xs

@[instance_reducible]
private noncomputable def plusStruct {L : Language.{0, 0}} (M : Type*) [L.Structure M] [Nonempty M]
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n)) :
    (LPlus SF SR).Structure M where
  funMap {_} f xs := match f with
    | .inl f₀ => Structure.funMap f₀.val xs
    | .inr _ => Classical.arbitrary M
  RelMap {_} R xs := match R with
    | .inl R₀ => Structure.RelMap R₀.val xs
    | .inr r => r.elim

private lemma trimStruct_funMap_pos {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    [Nonempty M] (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {n : ℕ} {f : L.Functions n} (hf : ⟨n, f⟩ ∈ SF) (xs : Fin n → M) :
    @Structure.funMap L M (trimStruct M SF SR) n f xs = Structure.funMap f xs := by
  change (let _ := Classical.propDecidable (⟨n, f⟩ ∈ SF)
    if ⟨n, f⟩ ∈ SF then Structure.funMap f xs else Classical.arbitrary M) = _
  simp [hf]

private lemma trimStruct_funMap_neg {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    [Nonempty M] (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {n : ℕ} {f : L.Functions n} (hf : ⟨n, f⟩ ∉ SF) (xs : Fin n → M) :
    @Structure.funMap L M (trimStruct M SF SR) n f xs = Classical.arbitrary M := by
  change (let _ := Classical.propDecidable (⟨n, f⟩ ∈ SF)
    if ⟨n, f⟩ ∈ SF then Structure.funMap f xs else Classical.arbitrary M) = _
  simp [hf]

private lemma trimStruct_relMap {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    [Nonempty M] (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    @Structure.RelMap L M (trimStruct M SF SR) n R xs ↔
      ⟨n, R⟩ ∈ SR ∧ Structure.RelMap R xs :=
  Iff.rfl

private lemma plusStruct_funMap_inl {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    [Nonempty M] (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {n : ℕ} (f : (LFin SF SR).Functions n) (xs : Fin n → M) :
    @Structure.funMap _ M (plusStruct M SF SR) n (inlFun f) xs = Structure.funMap f.val xs :=
  rfl

private lemma plusStruct_funMap_inr {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    [Nonempty M] (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    (xs : Fin 0 → M) :
    @Structure.funMap _ M (plusStruct M SF SR) 0 (cUnit SF SR) xs = Classical.arbitrary M :=
  rfl

private lemma plusStruct_relMap_inl {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    [Nonempty M] (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {n : ℕ} (R : (LFin SF SR).Relations n) (xs : Fin n → M) :
    @Structure.RelMap _ M (plusStruct M SF SR) n (inlRel R) xs ↔ Structure.RelMap R.val xs :=
  Iff.rfl

private lemma collapseTerm_realize {L : Language.{0, 0}}
    (M : Type*) [L.Structure M] [Nonempty M]
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {α : Type*} (t : L.Term α) (v : α → M) :
    @Term.realize L M (trimStruct M SF SR) α v t =
      @Term.realize _ M (plusStruct M SF SR) α v (collapseTerm SF SR t) := by
  classical
  induction t with
  | var a => rfl
  | @func m f ts ih =>
    rw [@Term.realize_func L M (trimStruct M SF SR) α v m f ts, collapseTerm]
    split_ifs with h
    · rw [@Term.realize_func _ M (plusStruct M SF SR), trimStruct_funMap_pos M SF SR h,
        plusStruct_funMap_inl]
      exact congrArg (Structure.funMap f) (funext fun i ↦ ih i)
    · rw [@Term.realize_func _ M (plusStruct M SF SR), trimStruct_funMap_neg M SF SR h,
        plusStruct_funMap_inr]

private lemma collapseFormula_realize_iff {L : Language.{0, 0}}
    (M : Type*) [L.Structure M] [Nonempty M]
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {k : ℕ} (φ : L.BoundedFormula Empty k) (xs : Fin k → M) :
    @BoundedFormula.Realize L M (trimStruct M SF SR) Empty k φ Empty.elim xs ↔
      @BoundedFormula.Realize _ M (plusStruct M SF SR) Empty k (collapseFormula SF SR φ)
        Empty.elim xs := by
  classical
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change @Term.realize L M (trimStruct M SF SR) _ _ t₁ =
        @Term.realize L M (trimStruct M SF SR) _ _ t₂ ↔
      @Term.realize _ M (plusStruct M SF SR) _ _ (collapseTerm SF SR t₁) =
        @Term.realize _ M (plusStruct M SF SR) _ _ (collapseTerm SF SR t₂)
    rw [collapseTerm_realize, collapseTerm_realize]
  | @rel _ m R ts =>
    change @Structure.RelMap L M (trimStruct M SF SR) m R _ ↔ _
    rw [collapseFormula]
    split_ifs with h
    · change @Structure.RelMap L M (trimStruct M SF SR) m R _ ↔
        @Structure.RelMap _ M (plusStruct M SF SR) m (inlRel ⟨R, h⟩) _
      rw [trimStruct_relMap, plusStruct_relMap_inl, and_iff_right h]
      exact iff_of_eq (congrArg (Structure.RelMap R)
        (funext fun i ↦ collapseTerm_realize M SF SR (ts i) _))
    · rw [trimStruct_relMap]; exact ⟨fun ⟨hr, _⟩ ↦ h hr, False.elim⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [@BoundedFormula.realize_imp L M (trimStruct M SF SR),
      collapseFormula, @BoundedFormula.realize_imp _ M (plusStruct M SF SR), ih₁, ih₂]
  | all φ ih =>
    rw [@BoundedFormula.realize_all L M (trimStruct M SF SR),
      collapseFormula, @BoundedFormula.realize_all _ M (plusStruct M SF SR)]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

private lemma trimStruct_realize_term {L : Language.{0, 0}} [DecidableEq (Σ n, L.Functions n)]
    (M : Type*) [instM : L.Structure M] [Nonempty M]
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {α : Type*} (t : L.Term α) (v : α → M) (hSF : termFuncs t ⊆ SF) :
    @Term.realize L M (trimStruct M SF SR) α v t = @Term.realize L M instM α v t := by
  classical
  induction t with
  | var a => rfl
  | @func m f ts ih =>
    have hf : (⟨m, f⟩ : Σ n, L.Functions n) ∈ SF :=
      hSF (Finset.mem_insert_self (⟨m, f⟩ : Σ n, L.Functions n) _)
    have hts : ∀ i, termFuncs (ts i) ⊆ SF := fun i _ hi ↦
      hSF (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩))
    rw [@Term.realize_func L M (trimStruct M SF SR), @Term.realize_func L M instM,
      trimStruct_funMap_pos M SF SR hf]
    exact congrArg (Structure.funMap f) (funext fun i ↦ ih i (hts i))

private lemma trimStruct_realize_of_mem {L : Language.{0, 0}} [DecidableEq (Σ n, L.Functions n)]
    [DecidableEq (Σ n, L.Relations n)] (M : Type*) [instM : L.Structure M] [Nonempty M]
    (SF : Finset (Σ n, L.Functions n)) (SR : Finset (Σ n, L.Relations n))
    {k : ℕ} (φ : L.BoundedFormula Empty k) (xs : Fin k → M)
    (hSF : formulaFuncs φ ⊆ SF) (hSR : formulaRels φ ⊆ SR) :
    @BoundedFormula.Realize L M (trimStruct M SF SR) Empty k φ Empty.elim xs ↔
      @BoundedFormula.Realize L M instM Empty k φ Empty.elim xs := by
  classical
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change @Term.realize L M (trimStruct M SF SR) _ _ t₁ =
        @Term.realize L M (trimStruct M SF SR) _ _ t₂ ↔
      @Term.realize L M instM _ _ t₁ = @Term.realize L M instM _ _ t₂
    rw [trimStruct_realize_term M SF SR t₁ _ (fun _ h ↦ hSF (Finset.mem_union_left _ h)),
      trimStruct_realize_term M SF SR t₂ _ (fun _ h ↦ hSF (Finset.mem_union_right _ h))]
  | @rel _ m R ts =>
    have hR : (⟨m, R⟩ : Σ n, L.Relations n) ∈ SR :=
      hSR (Finset.mem_singleton_self (⟨m, R⟩ : Σ n, L.Relations n))
    have hts : ∀ i, termFuncs (ts i) ⊆ SF := fun i _ hi ↦
      hSF (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    change @Structure.RelMap L M (trimStruct M SF SR) m R _ ↔ @Structure.RelMap L M instM m R _
    rw [trimStruct_relMap, and_iff_right hR]
    exact iff_of_eq (congrArg (Structure.RelMap R)
      (funext fun i ↦ trimStruct_realize_term M SF SR (ts i) _ (hts i)))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [@BoundedFormula.realize_imp L M (trimStruct M SF SR),
      @BoundedFormula.realize_imp L M instM,
      ih₁ xs (fun _ h ↦ hSF (Finset.mem_union_left _ h))
        (fun _ h ↦ hSR (Finset.mem_union_left _ h)),
      ih₂ xs (fun _ h ↦ hSF (Finset.mem_union_right _ h))
        (fun _ h ↦ hSR (Finset.mem_union_right _ h))]
  | all φ ih =>
    rw [@BoundedFormula.realize_all L M (trimStruct M SF SR),
      @BoundedFormula.realize_all L M instM]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a) hSF hSR

private lemma list_map_range_getD (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]

private def mapTermCode {α : Type*} (fv : α → ℕ → ℕ)
    (ff : α → ℕ → ℕ → Option (ℕ × ℕ)) (c₀ : α → ℕ) (a : α) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => fv a body
  | 1 =>
    let n := body.unpair.1; let fc := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    match ff a n fc with
    | some p => funcCode p.1 p.2 (Encodable.encode (l.map fun x ↦
        if _ : x < c then mapTermCode fv ff c₀ a x else 0))
    | none => c₀ a
  | _ => c
termination_by c

private lemma primrec₂_mapTermCode {α : Type*} [Primcodable α]
    {fv : α → ℕ → ℕ} {ff : α → ℕ → ℕ → Option (ℕ × ℕ)} {c₀ : α → ℕ}
    (hfv : Primrec₂ fv) (hff : Primrec fun p : (α × ℕ) × ℕ ↦ ff p.1.1 p.1.2 p.2)
    (hc₀ : Primrec c₀) : Primrec₂ (mapTermCode fv ff c₀) := by
  have hlen : Primrec fun p : α × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hfc := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap := Primrec.list_map hl
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfuncBranch := Primrec.option_casesOn (hff.comp ((Primrec.fst.pair hn).pair hfc))
    (hc₀.comp Primrec.fst)
    (primrec_funcCode.comp (Primrec.snd.pair (Primrec.encode.comp (hmap.comp Primrec.fst)))).to₂
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (hfv.comp Primrec.fst hbody)
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncBranch hlen))
  refine Primrec.nat_strong_rec (mapTermCode fv ff c₀) hstep.to₂ fun a c ↦ ?_
  conv_rhs => rw [mapTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    cases hff : ff a c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 with
    | none => simp
    | some p =>
      simp only; congr 2; apply List.map_congr_left; intro x _
      exact list_map_range_getD (mapTermCode fv ff c₀ a) c x
  · simp

private def mapFormulaCode {α : Type*} (ft : α → ℕ → ℕ)
    (fr : α → ℕ → ℕ → Option (ℕ × ℕ)) (a : α) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (ft a body.unpair.1) (ft a body.unpair.2)
  | 2 =>
    let n := body.unpair.1; let rc := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    match fr a n rc with
    | some p => relCode p.1 p.2 (Encodable.encode (l.map (ft a)))
    | none => falsumCode
  | 3 => impCode (if _ : body.unpair.1 < c then mapFormulaCode ft fr a body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then mapFormulaCode ft fr a body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then mapFormulaCode ft fr a body else 0)
  | _ => c
termination_by c

private lemma primrec₂_mapFormulaCode {α : Type*} [Primcodable α]
    {ft : α → ℕ → ℕ} {fr : α → ℕ → ℕ → Option (ℕ × ℕ)}
    (hft : Primrec₂ ft) (hfr : Primrec fun p : (α × ℕ) × ℕ ↦ fr p.1.1 p.1.2 p.2) :
    Primrec₂ (mapFormulaCode ft fr) := by
  have hlen : Primrec fun p : α × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hr := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have heqBranch := primrec₂_equalCode.comp (hft.comp Primrec.fst hb1) (hft.comp Primrec.fst hb2)
  have hmap := Primrec.list_map hl (hft.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hrelBranch := Primrec.option_casesOn (hfr.comp ((Primrec.fst.pair hb1).pair hr))
    (Primrec.const falsumCode)
    (primrec_relCode.comp (Primrec.snd.pair (Primrec.encode.comp (hmap.comp Primrec.fst)))).to₂
  have himpBranch := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.snd hb1) ((Primrec.list_getD 0).comp Primrec.snd hb2)
  have hallBranch := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelBranch
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBranch
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBranch hlen))))
  refine Primrec.nat_strong_rec (mapFormulaCode ft fr) hstep.to₂ fun a c ↦ ?_
  conv_rhs => rw [mapFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · cases hfr : fr a c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 <;> simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, list_map_range_getD]; rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte, list_map_range_getD]; rfl
  · simp

private def assocFind : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | a :: t, k => if a.1 = k then some a.2 else assocFind t k

private lemma primrec_assocFind (m : List ((ℕ × ℕ) × (ℕ × ℕ))) : Primrec (assocFind m) := by
  induction m with
  | nil => exact Primrec.const none
  | cons a t ih =>
    exact Primrec.ite (Primrec.eq.comp (Primrec.const (α := ℕ × ℕ) a.1) Primrec.id)
      (Primrec.const (some a.2)) ih

private lemma assocFind_eq_some {m : List ((ℕ × ℕ) × (ℕ × ℕ))} {k v : ℕ × ℕ}
    (huniq : ∀ e ∈ m, e.1 = k → e.2 = v) (hex : ∃ e ∈ m, e.1 = k) :
    assocFind m k = some v := by
  induction m with
  | nil => obtain ⟨_, hm, _⟩ := hex; cases hm
  | cons a t ih =>
    dsimp [assocFind]; split_ifs with ha
    · exact congrArg some (huniq a (List.mem_cons_self ..) ha)
    · rcases hex with ⟨w, hw, hwk⟩
      rcases List.mem_cons.mp hw with rfl | ht
      · exact (ha hwk).elim
      · exact ih (fun e he ↦ huniq e (List.mem_cons_of_mem _ he)) ⟨w, ht, hwk⟩

private lemma assocFind_eq_none {m : List ((ℕ × ℕ) × (ℕ × ℕ))} {k : ℕ × ℕ}
    (hnone : ∀ e ∈ m, e.1 ≠ k) : assocFind m k = none := by
  induction m with
  | nil => rfl
  | cons a t ih =>
    dsimp [assocFind]; split_ifs with ha
    · exact (hnone a (List.mem_cons_self ..) ha).elim
    · exact ih fun e he ↦ hnone e (List.mem_cons_of_mem _ he)

private lemma assocFind_of_finset {α : Type*} (s : Finset α) (k v : α → ℕ × ℕ)
    (hk : Function.Injective k) [DecidablePred (· ∈ s)] (a : α) :
    assocFind (s.toList.map fun x ↦ (k x, v x)) (k a) = if a ∈ s then some (v a) else none := by
  split_ifs with h
  · refine assocFind_eq_some ?_ ?_
    · intro e he hke; simp only [List.mem_map, Finset.mem_toList] at he
      rcases he with ⟨x, _, rfl⟩; exact congrArg v (hk hke)
    · exact ⟨_, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr h, rfl⟩, rfl⟩
  · refine assocFind_eq_none ?_
    intro e he hke; simp only [List.mem_map, Finset.mem_toList] at he
    rcases he with ⟨x, hx, rfl⟩; exact h (hk hke ▸ hx)

/-- No finitely axiomatizable essentially undecidable theory over a computable language can admit
a finite nonempty model. -/
theorem not_isEssentiallyUndecidable_of_finite_model
    {L : Language.{0, 0}} [ComputableLanguage L] {T : L.Theory} (hfin : T.Finite)
    (M : Type*) [instM : L.Structure M] [Finite M] [Nonempty M] [hM : M ⊨ T] :
    ¬ T.IsEssentiallyUndecidable := by
  classical
  let _ := Fintype.ofFinite M
  let kM := Fintype.card M
  let eM : Fin kM ≃ M := (Fintype.equivFin M).symm
  let _ : Nonempty (Fin kM) := ⟨eM.symm (Classical.arbitrary M)⟩
  let SF : Finset (Σ n, L.Functions n) := hfin.toFinset.biUnion formulaFuncs
  let SR : Finset (Σ n, L.Relations n) := hfin.toFinset.biUnion formulaRels
  let instPlus : ComputableLanguage (LPlus SF SR) := ComputableLanguage.ofFinite (LPlus SF SR)
  let _ : (LPlus SF SR).Structure M := plusStruct M SF SR
  let M' : L.Structure M := trimStruct M SF SR
  have hM'T : @Theory.Model L M M' T := (Theory.model_iff T).mpr fun σ hσ ↦ by
    have hmem : σ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hσ
    have hσ' : @Sentence.Realize L M instM σ :=
      @Theory.realize_sentence_of_mem L M instM T hM σ hσ
    change @BoundedFormula.Realize L M instM Empty 0 σ default default at hσ'
    rw [Subsingleton.elim (default : Empty → M) Empty.elim] at hσ'
    change @BoundedFormula.Realize L M M' Empty 0 σ default default
    rw [Subsingleton.elim (default : Empty → M) Empty.elim]
    exact (@trimStruct_realize_of_mem L _ _ M instM _ SF SR 0 σ default
      (Finset.subset_biUnion_of_mem _ hmem) (Finset.subset_biUnion_of_mem _ hmem)).mpr hσ'
  let M₀ : L.Structure (Fin kM) :=
    { funMap := fun f xs ↦ eM.symm (@Structure.funMap L M M' _ f (fun i ↦ eM (xs i)))
      RelMap := fun R xs ↦ @Structure.RelMap L M M' _ R (fun i ↦ eM (xs i)) }
  let isoM : @Language.Equiv L (Fin kM) M M₀ M' :=
    { eM with map_fun' := fun f xs ↦ by simp [M₀], map_rel' := fun R xs ↦ Iff.rfl }
  have hM₀T : @Theory.Model L (Fin kM) M₀ (@Language.completeTheory L M M') :=
    @Theory.model_iff L (Fin kM) M₀ (@Language.completeTheory L M M') |>.mpr fun σ hσ ↦
      (@StrongHomClass.realize_sentence L (Fin kM) M M₀ M' (L.Equiv (Fin kM) M) _ _ isoM σ).mpr
        (@Language.mem_completeTheory L M M' σ |>.mp hσ)
  have hTsub : T ⊆ @Language.completeTheory L M M' := fun σ hσ ↦
    @Language.mem_completeTheory L M M' σ |>.mpr
      (@Theory.realize_sentence_of_mem L M M' T hM'T σ hσ)
  let c₀ : ℕ :=
    encodeTerm (L := LPlus SF SR) (α := Empty ⊕ Fin 0) (Term.func (cUnit SF SR) finZeroElim)
  let kf : (Σ n, L.Functions n) → ℕ × ℕ := fun ⟨n, f⟩ ↦ (n, ComputableLanguage.encodeFunc f)
  let vf : (Σ n, L.Functions n) → ℕ × ℕ := fun ⟨n, f⟩ ↦
    (n, if h : ⟨n, f⟩ ∈ SF then
      ComputableLanguage.encodeFunc (L := LPlus SF SR) (inlFun ⟨f, h⟩) else 0)
  let kr : (Σ n, L.Relations n) → ℕ × ℕ := fun ⟨n, R⟩ ↦ (n, ComputableLanguage.encodeRel R)
  let vr : (Σ n, L.Relations n) → ℕ × ℕ := fun ⟨n, R⟩ ↦
    (n, if h : ⟨n, R⟩ ∈ SR then
      ComputableLanguage.encodeRel (L := LPlus SF SR) (inlRel ⟨R, h⟩) else 0)
  have hkf_inj : Function.Injective kf := fun ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h ↦ by
    obtain ⟨rfl, hf⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk _) (ComputableLanguage.encodeFunc_injective hf)
  have hkr_inj : Function.Injective kr := fun ⟨n₁, R₁⟩ ⟨n₂, R₂⟩ h ↦ by
    obtain ⟨rfl, hR⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk _) (ComputableLanguage.encodeRel_injective hR)
  let fMap := SF.toList.map fun x ↦ (kf x, vf x)
  let rMap := SR.toList.map fun x ↦ (kr x, vr x)
  let ff (_ : ℕ) (n fc : ℕ) : Option (ℕ × ℕ) := assocFind fMap (n, fc)
  let fr (_ : ℕ) (n rc : ℕ) : Option (ℕ × ℕ) := assocFind rMap (n, rc)
  let ct' := mapTermCode (fun _ b ↦ varCode b) ff (fun _ ↦ c₀)
  let cf := mapFormulaCode ct' fr 0
  have hff_mem : ∀ {n} (f : L.Functions n), ff 0 n (ComputableLanguage.encodeFunc f) =
      if h : ⟨n, f⟩ ∈ SF then
        some (n, ComputableLanguage.encodeFunc (L := LPlus SF SR) (inlFun ⟨f, h⟩)) else none := by
    intro n f
    dsimp [ff, fMap]
    rw [assocFind_of_finset SF kf vf hkf_inj ⟨n, f⟩]
    split_ifs with h <;> simp [vf, h]
  have hfr_mem : ∀ {n} (R : L.Relations n), fr 0 n (ComputableLanguage.encodeRel R) =
      if h : ⟨n, R⟩ ∈ SR then
        some (n, ComputableLanguage.encodeRel (L := LPlus SF SR) (inlRel ⟨R, h⟩)) else none := by
    intro n R
    dsimp [fr, rMap]
    rw [assocFind_of_finset SR kr vr hkr_inj ⟨n, R⟩]
    split_ifs with h <;> simp [vr, h]
  have hct_spec : ∀ {k : ℕ} (t : L.Term (Empty ⊕ Fin k)),
      ct' 0 (encodeTerm t) = encodeTerm (L := LPlus SF SR) (collapseTerm SF SR t) := by
    intro k t; induction t with
    | var x =>
      rcases x with e | i; · exact e.elim
      · change mapTermCode (fun _ b ↦ varCode b) ff (fun _ ↦ c₀) 0 (encodeTerm (Term.var _)) =
          encodeTerm (L := LPlus SF SR) (Term.var (Sum.inr i))
        rw [encodeTerm_var, varCode_def, mapTermCode, Nat.unpair_pair, encodeTerm_var]
        rfl
    | @func m f ts ih =>
      change mapTermCode (fun _ b ↦ varCode b) ff (fun _ ↦ c₀) 0
          (encodeTerm (Term.func f ts)) = _
      rw [encodeTerm_func, funcCode_def, mapTermCode]
      simp only [Nat.unpair_pair]
      rw [Denumerable.ofNat_encode, hff_mem]
      split_ifs with h
      · dsimp only [collapseTerm]
        simp only [h, ↓reduceDIte, encodeTerm_func, List.map_ofFn]
        refine congrArg (funcCode _ _)
          (congrArg Encodable.encode (congrArg List.ofFn (funext fun i ↦ ?_)))
        have hlt := lt_funcCode_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩) (n := m)
          (f := ComputableLanguage.encodeFunc f) (l := List.ofFn fun j ↦ encodeTerm (ts j))
        simp only [funcCode_def] at hlt
        simp only [Function.comp_apply, hlt, ↓reduceDIte]
        exact ih i
      · dsimp only [collapseTerm]
        simp only [h, ↓reduceDIte]
        rfl
  have hcf_spec : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      cf (encodeBoundedFormula φ) =
        encodeBoundedFormula (L := LPlus SF SR) (collapseFormula SF SR φ) := by
    intro k φ; induction φ with
    | falsum =>
      change mapFormulaCode ct' fr 0 (encodeBoundedFormula BoundedFormula.falsum) =
        encodeBoundedFormula (L := LPlus SF SR) BoundedFormula.falsum
      rw [encodeBoundedFormula_falsum, falsumCode_def, mapFormulaCode]
      simp only [Nat.unpair_pair]
      rfl
    | equal t₁ t₂ =>
      change mapFormulaCode ct' fr 0 (encodeBoundedFormula (BoundedFormula.equal t₁ t₂)) =
        encodeBoundedFormula (L := LPlus SF SR)
          (BoundedFormula.equal (collapseTerm SF SR t₁) (collapseTerm SF SR t₂))
      rw [encodeBoundedFormula_equal, equalCode_def, mapFormulaCode]
      simp only [Nat.unpair_pair]
      rw [encodeBoundedFormula_equal, hct_spec, hct_spec]
    | @rel _ m R ts =>
      change mapFormulaCode ct' fr 0 (encodeBoundedFormula (BoundedFormula.rel R ts)) =
        encodeBoundedFormula (L := LPlus SF SR) (collapseFormula SF SR (BoundedFormula.rel R ts))
      rw [encodeBoundedFormula_rel, relCode_def, mapFormulaCode]
      simp only [Nat.unpair_pair]
      rw [Denumerable.ofNat_encode, hfr_mem, collapseFormula]
      split_ifs with h
      · rw [encodeBoundedFormula_rel, List.map_ofFn]
        refine congrArg (relCode _ _)
          (congrArg Encodable.encode (congrArg List.ofFn (funext fun i ↦ hct_spec (ts i))))
      · rfl
    | imp φ₁ φ₂ ih₁ ih₂ =>
      change mapFormulaCode ct' fr 0 (encodeBoundedFormula (φ₁.imp φ₂)) =
        encodeBoundedFormula (L := LPlus SF SR)
          ((collapseFormula SF SR φ₁).imp (collapseFormula SF SR φ₂))
      rw [encodeBoundedFormula_imp, impCode_def, mapFormulaCode]
      simp only [Nat.unpair_pair]
      have h1 := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
      have h2 := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
      simp only [impCode_def] at h1 h2
      simp only [h1, h2, ↓reduceDIte]
      change impCode (cf (encodeBoundedFormula φ₁)) (cf (encodeBoundedFormula φ₂)) = _
      rw [encodeBoundedFormula_imp, ih₁, ih₂]
    | all φ ih =>
      change mapFormulaCode ct' fr 0 (encodeBoundedFormula φ.all) =
        encodeBoundedFormula (L := LPlus SF SR) (collapseFormula SF SR φ).all
      rw [encodeBoundedFormula_all, allCode_def, mapFormulaCode]
      simp only [Nat.unpair_pair]
      have h1 := lt_allCode (encodeBoundedFormula φ)
      simp only [allCode_def] at h1
      simp only [h1, ↓reduceDIte]
      change allCode (cf (encodeBoundedFormula φ)) = _
      rw [encodeBoundedFormula_all, ih]
  have hct_prim : Primrec₂ ct' :=
    primrec₂_mapTermCode (primrec_varCode.comp Primrec.snd).to₂
      ((primrec_assocFind fMap).comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
      (Primrec.const c₀)
  have hcf_prim : Primrec cf :=
    (primrec₂_mapFormulaCode (fr := fr) hct_prim
      ((primrec_assocFind rMap).comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).comp
      (Primrec.const 0) Primrec.id
  let SPlus : (LPlus SF SR).Structure M := @plusStruct L M instM _ SF SR
  have hdecPlus :
      @Theory.IsDecidable (LPlus SF SR) instPlus
        (@Language.completeTheory (LPlus SF SR) M SPlus) :=
    @isDecidable_completeTheory_of_finite (LPlus SF SR) instPlus _ _ M SPlus _ _
  have hdec' : (@Language.completeTheory L M M').IsDecidable :=
    @isDecidable_of_computable_reduction L (LPlus SF SR) _ instPlus
      (@Language.completeTheory L M M') (@Language.completeTheory (LPlus SF SR) M SPlus)
      (collapseFormula SF SR) ⟨cf, hcf_prim.to_comp, fun σ ↦ hcf_spec σ⟩
      (fun σ ↦ by
        rw [@Theory.IsDeductivelyClosed.models_iff_mem L (@Language.completeTheory L M M')
            (@completeTheory_isDeductivelyClosed L M _ M') σ,
          @Theory.IsDeductivelyClosed.models_iff_mem (LPlus SF SR)
            (@Language.completeTheory (LPlus SF SR) M SPlus)
            (@completeTheory_isDeductivelyClosed (LPlus SF SR) M _ SPlus)
            (collapseFormula SF SR σ),
          @Language.mem_completeTheory L M M' σ,
          @Language.mem_completeTheory (LPlus SF SR) M SPlus (collapseFormula SF SR σ)]
        simpa [M', SPlus, Sentence.Realize, Formula.Realize,
          Subsingleton.elim (default : Empty → M) Empty.elim] using
          @collapseFormula_realize_iff L M instM _ SF SR 0 σ default) hdecPlus
  exact fun hess ↦ hess.2 _ hTsub
    ⟨@Theory.ModelType.mk L (@Language.completeTheory L M M') (Fin kM) M₀ hM₀T inferInstance⟩ hdec'

/-- No theory admitting a finite nonempty model can piecewise-interpret an essentially
undecidable theory over a finite computable language. -/
theorem not_piecewiseInterprets_of_finite_model
    {L L' : Language.{0, 0}} [ComputableLanguage L']
    [Finite (Σ n, L'.Functions n)] [Finite (Σ n, L'.Relations n)]
    {T : L.Theory} {S : L'.Theory} (hS : S.IsEssentiallyUndecidable)
    (M : Type*) [L.Structure M] [Finite M] [Nonempty M] [M ⊨ T] :
    ¬ T.PiecewiseInterprets S := by
  intro h
  obtain ⟨N, _, _, _, hNS⟩ :=
    h.exists_finite_model ⟨M, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hdec : (L'.completeTheory N).IsDecidable := isDecidable_completeTheory_of_finite N
  have hsub : S ⊆ L'.completeTheory N := fun σ hσ ↦
    Language.mem_completeTheory.mpr (hNS.realize_of_mem σ hσ)
  exact hS.2 _ hsub (Model.isSatisfiable N) hdec

end FiniteModelObstructions

/-! ### 3. Concrete Finite-Structure Witnesses -/

section ConcreteWitnesses

private instance instFiniteOrderFuncs : Finite (Σ n, Language.order.Functions n) :=
  Finite.of_equiv Empty
    { toFun := Empty.elim, invFun := fun ⟨_, f⟩ ↦ f.elim
      left_inv := fun e ↦ e.elim, right_inv := fun ⟨_, f⟩ ↦ f.elim }

private instance instFiniteOrderRels : Finite (Σ n, Language.order.Relations n) :=
  Finite.of_equiv Unit
    { toFun := fun _ ↦ ⟨2, .le⟩, invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, r⟩ ↦ by cases r; rfl }

/-- Concrete nontrivial decidability witness: `Language.order.completeTheory Bool` (with
`Language.orderStructure Bool`) is decidable. -/
theorem isDecidable_completeTheory_bool_order :
    (@Language.completeTheory Language.order Bool (Language.orderStructure Bool)).IsDecidable :=
  let _ : Language.order.Structure Bool := Language.orderStructure Bool
  isDecidable_completeTheory_of_finite Bool

/-- Concrete negative witness: `Language.order.completeTheory Bool` is not essentially
undecidable. -/
theorem not_isEssentiallyUndecidable_completeTheory_bool_order :
    ¬ (@Language.completeTheory Language.order Bool
      (Language.orderStructure Bool)).IsEssentiallyUndecidable := fun hess ↦
  let _ : Language.order.Structure Bool := Language.orderStructure Bool
  hess.isUndecidable isDecidable_completeTheory_bool_order

/-- Concrete negative witness: `Language.order.completeTheory Bool` cannot interpret
`FirstOrder.Arithmetic.theoryR`. -/
theorem not_interprets_completeTheory_bool_order_theoryR :
    ¬ (@Language.completeTheory Language.order Bool (Language.orderStructure Bool)).Interprets
      FirstOrder.Arithmetic.theoryR :=
  let _ : Language.order.Structure Bool := Language.orderStructure Bool
  not_interprets_of_finite_model Bool

/-- Concrete negative witness: `Language.order.completeTheory Bool` cannot piecewise-interpret
`FirstOrder.Arithmetic.theoryR`. -/
theorem not_piecewiseInterprets_completeTheory_bool_order_theoryR :
    ¬ (@Language.completeTheory Language.order Bool
      (Language.orderStructure Bool)).PiecewiseInterprets FirstOrder.Arithmetic.theoryR :=
  let _ : Language.order.Structure Bool := Language.orderStructure Bool
  not_piecewiseInterprets_theoryR_of_finite_model Bool

end ConcreteWitnesses

end FirstOrder.Language.Theory
