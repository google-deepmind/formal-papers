module

public import PaperLib.ModelTheory.ManySorted.Unification.Recovery
public import Mathlib.ModelTheory.Satisfiability

/-!
# Single-Sorted Unification of Sorts: Finite-Sort Axiomatizability and Witnesses

This module formalizes the first-order axiomatization of sort-typing in `L.unifySorts` over a finite
sort type `[Fintype S]`, proves single-sorted equisatisfiability between a multi-sorted theory `T`
(with nonempty total carrier) and `L.sortTypingTheory ∪ T.unifySorts`, and provides positive and
negative nontrivial witnesses for `IsSortTyped`.

## Main declarations

- `FirstOrder.MSLanguage.sortDisjointSentence`, `FirstOrder.MSLanguage.sortExhaustiveSentence`,
  `FirstOrder.MSLanguage.relTypingSentence`, `FirstOrder.MSLanguage.funGraphTypingSentence`,
  `FirstOrder.MSLanguage.funGraphTotalUniqueSentence`, `FirstOrder.MSLanguage.sortTypingTheory`,
  `FirstOrder.MSLanguage.isSortTyped_iff_realize_sortTypingTheory`,
  `FirstOrder.MSLanguage.MSTheory.exists_nonempty_sigma_models_iff_isSatisfiable_unifySorts`:
  finite-sort first-order axiomatizability of sort-typing and single-sorted equisatisfiability.
- `FirstOrder.MSLanguage.exists_nontrivial_isSortTyped`,
  `FirstOrder.MSLanguage.exists_nontrivial_not_isSortTyped`: positive and negative witnesses on
  nontrivial sort and structure carriers.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder FirstOrder.MSLanguage

variable {S : Type w}

/-- Sentence `∀ x, ¬(U_s(x) ∧ U_{s'}(x))` asserting disjointness of distinct sort predicates. -/
def sortDisjointSentence (L : MSLanguage.{u, v, w} S) (s s' : S) : L.unifySorts.Sentence :=
  ∀' ∼(FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) s) &0 ⊓
    FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) s') &0)

/-- Satisfaction characterization of `sortDisjointSentence`. -/
@[grind =] lemma realize_sortDisjointSentence_iff {L : MSLanguage.{u, v, w} S}
    {W : Type w₁} [L.unifySorts.Structure W] (s s' : S) :
    W ⊨ L.sortDisjointSentence s s' ↔
      ∀ w : W,
        ¬(FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w] ∧
          FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s') ![w]) := by
  simp only [sortDisjointSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_rel₁]
  refine forall_congr' fun w ↦ ?_
  have h0 : Fin.snoc (α := fun _ ↦ W) (default : Fin 0 → W) w 0 = w := rfl
  simp [h0]

/-- Sentence `∀ x, ⋁_{s : S} U_s(x)` asserting that the finitely many sort predicates exhaust the
carrier. -/
noncomputable def sortExhaustiveSentence [Fintype S] (L : MSLanguage.{u, v, w} S) :
    L.unifySorts.Sentence :=
  ∀' FirstOrder.Language.BoundedFormula.iSup fun s : S ↦
    FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) s) &0

/-- Satisfaction characterization of `sortExhaustiveSentence`. -/
@[grind =] lemma realize_sortExhaustiveSentence_iff [Fintype S]
    {L : MSLanguage.{u, v, w} S} {W : Type w₁} [L.unifySorts.Structure W] :
    W ⊨ L.sortExhaustiveSentence ↔
      ∀ w : W, ∃ s : S, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w] := by
  simp only [sortExhaustiveSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iSup,
    FirstOrder.Language.BoundedFormula.realize_rel₁]
  refine forall_congr' fun w ↦ exists_congr fun s ↦ ?_
  have h0 : Fin.snoc (α := fun _ ↦ W) (default : Fin 0 → W) w 0 = w := rfl
  simp [h0]

/-- Sentence `∀ x₀ … x_{k-1}, R(x) → ⋀_{i < k} U_{σ i}(x_i)` typing an original relation symbol
`R : L.Relations k σ`. -/
noncomputable def relTypingSentence {L : MSLanguage.{u, v, w} S} {k : ℕ} {σ : Fin k → S}
    (R : L.Relations k σ) : L.unifySorts.Sentence :=
  (FirstOrder.Language.Relations.boundedFormula (unifiedRel R) (fun i ↦ &i) ⟹
    FirstOrder.Language.BoundedFormula.iInf fun i : Fin k ↦
      FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) (σ i)) &i).alls

/-- Satisfaction characterization of `relTypingSentence`. -/
@[grind =] lemma realize_relTypingSentence_iff {L : MSLanguage.{u, v, w} S}
    {W : Type w₁} [L.unifySorts.Structure W] {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ) :
    W ⊨ relTypingSentence R ↔
      ∀ x : Fin k → W, FirstOrder.Language.Structure.RelMap (unifiedRel R) x →
        ∀ i : Fin k, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i] := by
  simp [relTypingSentence, FirstOrder.Language.Sentence.Realize]

/-- Sentence `∀ x₀ … x_{n-1} y, F_f(x, y) → (⋀_{i < n} U_{σ i}(x_i)) ∧ U_s(y)` typing a
function-graph relation symbol `f : L.Functions n σ s`. -/
noncomputable def funGraphTypingSentence {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S}
    {s : S} (f : L.Functions n σ s) : L.unifySorts.Sentence :=
  (FirstOrder.Language.Relations.boundedFormula (unifiedFunGraph f) (fun j ↦ &j) ⟹
    ((FirstOrder.Language.BoundedFormula.iInf fun i : Fin n ↦
        FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) (σ i)) &(i.castSucc)) ⊓
      FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) s)
        &(Fin.last n))).alls

/-- Satisfaction characterization of `funGraphTypingSentence`. -/
@[grind =] lemma realize_funGraphTypingSentence_iff {L : MSLanguage.{u, v, w} S}
    {W : Type w₁} [L.unifySorts.Structure W] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) :
    W ⊨ funGraphTypingSentence f ↔
      ∀ x : Fin (n + 1) → W, FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) x →
        (∀ i : Fin n,
          FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i.castSucc]) ∧
        FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![x (Fin.last n)] := by
  simp [funGraphTypingSentence, FirstOrder.Language.Sentence.Realize]

/-- Sentence `∀ x₀ … x_{n-1}, (⋀_{i < n} U_{σ i}(x_i)) → ∃ y, F_f(x, y) ∧ ∀ y', F_f(x, y') → y' = y`
asserting totality and single-valuedness of `f : L.Functions n σ s` on sort-typed inputs. -/
noncomputable def funGraphTotalUniqueSentence {L : MSLanguage.{u, v, w} S} {n : ℕ}
    {σ : Fin n → S} {s : S} (f : L.Functions n σ s) : L.unifySorts.Sentence :=
  let hyp : L.unifySorts.BoundedFormula Empty n :=
    FirstOrder.Language.BoundedFormula.iInf fun i : Fin n ↦
      FirstOrder.Language.Relations.boundedFormula₁ (sortPredRel (L := L) (σ i)) &i
  let tupY : Fin (n + 1) → L.unifySorts.Term (Empty ⊕ Fin (n + 1)) :=
    Fin.lastCases &(Fin.last n) (fun i ↦ &(i.castSucc))
  let tupY' : Fin (n + 1) → L.unifySorts.Term (Empty ⊕ Fin (n + 2)) :=
    Fin.lastCases &(Fin.last (n + 1)) (fun i ↦ &(i.castSucc.castSucc))
  let uniqY : L.unifySorts.BoundedFormula Empty (n + 1) :=
    ∀' (FirstOrder.Language.Relations.boundedFormula (unifiedFunGraph f) tupY' ⟹
      FirstOrder.Language.Term.bdEqual &(Fin.last (n + 1)) &((Fin.last n).castSucc))
  (hyp ⟹ ∃' (FirstOrder.Language.Relations.boundedFormula (unifiedFunGraph f) tupY ⊓ uniqY)).alls

/-- Satisfaction characterization of `funGraphTotalUniqueSentence`. -/
@[grind =] lemma realize_funGraphTotalUniqueSentence_iff {L : MSLanguage.{u, v, w} S}
    {W : Type w₁} [L.unifySorts.Structure W] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) :
    W ⊨ funGraphTotalUniqueSentence f ↔
      ∀ x : Fin n → W,
        (∀ i : Fin n, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) (σ i)) ![x i]) →
          ∃! y : W, FirstOrder.Language.Structure.RelMap (unifiedFunGraph f) (Fin.snoc x y) := by
  simp only [funGraphTotalUniqueSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.BoundedFormula.realize_alls,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_iInf,
    FirstOrder.Language.BoundedFormula.realize_rel₁,
    FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_rel,
    FirstOrder.Language.BoundedFormula.realize_bdEqual]
  refine forall_congr' fun x ↦ imp_congr (by simp) ?_
  refine exists_congr fun y ↦ ?_
  have htupY : (fun j : Fin (n + 1) ↦
      FirstOrder.Language.Term.realize (L := L.unifySorts)
        (Sum.elim (default : Empty → W) (Fin.snoc x y))
        (Fin.lastCases &(Fin.last n) (fun i : Fin n ↦ &(i.castSucc)) j)) = Fin.snoc x y := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  have htupY' : ∀ y' : W, (fun j : Fin (n + 1) ↦
      FirstOrder.Language.Term.realize (L := L.unifySorts)
        (Sum.elim (default : Empty → W) (Fin.snoc (Fin.snoc x y) y'))
        (Fin.lastCases &(Fin.last (n + 1)) (fun i : Fin n ↦ &(i.castSucc.castSucc)) j)) =
      Fin.snoc x y' := by
    intro y'; funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  rw [htupY]
  exact and_congr_right fun _ ↦ forall_congr' fun y' ↦ by
    rw [htupY' y']
    simp

/-- First-order sort-typing theory `L.sortTypingTheory` in `L.unifySorts` over a finite sort type
`S`, axiomatizing sort partition, relation typing, function-graph typing, and function-graph
totality and uniqueness. -/
def sortTypingTheory [Fintype S] (L : MSLanguage.{u, v, w} S) : L.unifySorts.Theory :=
  { τ | (∃ s s' : S, s ≠ s' ∧ τ = L.sortDisjointSentence s s') ∨
        τ = L.sortExhaustiveSentence ∨
        (∃ (k : ℕ) (σ : Fin k → S) (R : L.Relations k σ), τ = relTypingSentence R) ∨
        (∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s),
          τ = funGraphTypingSentence f ∨ τ = funGraphTotalUniqueSentence f) }

/-- Definitional unfolding of `sortTypingTheory`. -/
lemma sortTypingTheory_def [Fintype S] (L : MSLanguage.{u, v, w} S) :
    L.sortTypingTheory =
      { τ | (∃ s s' : S, s ≠ s' ∧ τ = L.sortDisjointSentence s s') ∨
            τ = L.sortExhaustiveSentence ∨
            (∃ (k : ℕ) (σ : Fin k → S) (R : L.Relations k σ), τ = relTypingSentence R) ∨
            (∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s),
              τ = funGraphTypingSentence f ∨ τ = funGraphTotalUniqueSentence f) } := rfl

/-- Membership characterization for `L.sortTypingTheory`. -/
@[grind =] lemma mem_sortTypingTheory_iff [Fintype S] {L : MSLanguage.{u, v, w} S}
    {τ : L.unifySorts.Sentence} :
    τ ∈ L.sortTypingTheory ↔
      (∃ s s' : S, s ≠ s' ∧ τ = L.sortDisjointSentence s s') ∨
      τ = L.sortExhaustiveSentence ∨
      (∃ (k : ℕ) (σ : Fin k → S) (R : L.Relations k σ), τ = relTypingSentence R) ∨
      (∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s),
        τ = funGraphTypingSentence f ∨ τ = funGraphTotalUniqueSentence f) := Iff.rfl

/-- Every disjointness axiom for distinct sorts belongs to `L.sortTypingTheory`. -/
@[simp] lemma sortDisjointSentence_mem_sortTypingTheory [Fintype S] {L : MSLanguage.{u, v, w} S}
    {s s' : S} (hne : s ≠ s') : L.sortDisjointSentence s s' ∈ L.sortTypingTheory :=
  Or.inl ⟨s, s', hne, rfl⟩

/-- The sort-exhaustiveness axiom belongs to `L.sortTypingTheory`. -/
@[simp] lemma sortExhaustiveSentence_mem_sortTypingTheory [Fintype S]
    (L : MSLanguage.{u, v, w} S) : L.sortExhaustiveSentence ∈ L.sortTypingTheory :=
  Or.inr (Or.inl rfl)

/-- Every relation-typing axiom belongs to `L.sortTypingTheory`. -/
@[simp] lemma relTypingSentence_mem_sortTypingTheory [Fintype S] {L : MSLanguage.{u, v, w} S}
    {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ) : relTypingSentence R ∈ L.sortTypingTheory :=
  Or.inr (Or.inr (Or.inl ⟨k, σ, R, rfl⟩))

/-- Every function-graph typing axiom belongs to `L.sortTypingTheory`. -/
@[simp] lemma funGraphTypingSentence_mem_sortTypingTheory [Fintype S] {L : MSLanguage.{u, v, w} S}
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) :
    funGraphTypingSentence f ∈ L.sortTypingTheory :=
  Or.inr (Or.inr (Or.inr ⟨n, σ, s, f, Or.inl rfl⟩))

/-- Every function-graph totality-and-uniqueness axiom belongs to `L.sortTypingTheory`. -/
@[simp] lemma funGraphTotalUniqueSentence_mem_sortTypingTheory [Fintype S]
    {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) :
    funGraphTotalUniqueSentence f ∈ L.sortTypingTheory :=
  Or.inr (Or.inr (Or.inr ⟨n, σ, s, f, Or.inr rfl⟩))

/-- First-order axiomatizability of sort-typing over a finite sort set `S`: an arbitrary
`L.unifySorts`-structure `W` (including the empty carrier `W`) is sort-typed if and only if `W`
satisfies every sentence in `L.sortTypingTheory`. -/
theorem isSortTyped_iff_realize_sortTypingTheory [Fintype S] {L : MSLanguage.{u, v, w} S}
    (W : Type w₁) [L.unifySorts.Structure W] :
    IsSortTyped L W ↔ ∀ τ ∈ L.sortTypingTheory, W ⊨ τ := by
  refine ⟨fun hW τ hτ ↦ ?_, fun hmod ↦ ?_⟩
  · rcases hτ with ⟨s, s', hne, rfl⟩ | rfl | ⟨k, σ, R, rfl⟩ | ⟨n, σ, s, f, rfl | rfl⟩
    · rw [realize_sortDisjointSentence_iff]
      rintro w ⟨hs, hs'⟩
      exact hne ((hW.1 w).unique hs hs')
    · rw [realize_sortExhaustiveSentence_iff]
      exact fun w ↦ (hW.1 w).exists
    · rw [realize_relTypingSentence_iff]
      exact hW.2.1 R
    · rw [realize_funGraphTypingSentence_iff]
      exact (hW.2.2 f).1
    · rw [realize_funGraphTotalUniqueSentence_iff]
      exact (hW.2.2 f).2
  · refine ⟨fun w ↦ ?_, fun {k σ} R ↦ ?_, fun {n σ s} f ↦ ⟨?_, ?_⟩⟩
    · have hex : ∃ s : S, FirstOrder.Language.Structure.RelMap (sortPredRel (L := L) s) ![w] :=
        (realize_sortExhaustiveSentence_iff (L := L) (W := W)).mp
          (hmod L.sortExhaustiveSentence (sortExhaustiveSentence_mem_sortTypingTheory L)) w
      rcases hex with ⟨s, hs⟩
      refine ⟨s, hs, fun s' hs' ↦ by_contra fun hne ↦ ?_⟩
      exact (realize_sortDisjointSentence_iff (L := L) (W := W) s' s).mp
        (hmod (L.sortDisjointSentence s' s) (sortDisjointSentence_mem_sortTypingTheory hne))
        w ⟨hs', hs⟩
    · exact (realize_relTypingSentence_iff (W := W) R).mp
        (hmod (relTypingSentence R) (relTypingSentence_mem_sortTypingTheory R))
    · exact (realize_funGraphTypingSentence_iff (W := W) f).mp
        (hmod (funGraphTypingSentence f) (funGraphTypingSentence_mem_sortTypingTheory f))
    · exact (realize_funGraphTotalUniqueSentence_iff (W := W) f).mp
        (hmod (funGraphTotalUniqueSentence f) (funGraphTotalUniqueSentence_mem_sortTypingTheory f))

/-- Finite-sort equisatisfiability between many-sorted theories and their single-sorted
unifications: over `[Fintype S]`, a multi-sorted theory `T : L.MSTheory` admits a model `M` with
nonempty total carrier `Σ s, M s` if and only if `L.sortTypingTheory ∪ T.unifySorts` is satisfiable
in the single-sorted sense (`FirstOrder.Language.Theory.IsSatisfiable`). -/
theorem MSTheory.exists_nonempty_sigma_models_iff_isSatisfiable_unifySorts [Fintype S]
    {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    (∃ (M : S → Type (max u v w)) (instM : L.MSStructure M),
      Nonempty (Σ s, M s) ∧ @MSTheory.Models S L M instM T) ↔
      (L.sortTypingTheory ∪ T.unifySorts).IsSatisfiable := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, instM, hne, hMT⟩
    let _ : L.MSStructure M := instM
    have hsort : ∀ τ ∈ L.sortTypingTheory, (Σ s, M s) ⊨ τ :=
      (isSortTyped_iff_realize_sortTypingTheory (Σ s, M s)).mp (isSortTyped_unifySorts L M)
    have hunif : ∀ τ ∈ T.unifySorts, (Σ s, M s) ⊨ τ :=
      (MSTheory.models_unifySorts_iff T).mp hMT
    have hmod : (Σ s, M s) ⊨ (L.sortTypingTheory ∪ T.unifySorts) :=
      ⟨fun τ hτ ↦ hτ.elim (hsort τ) (hunif τ)⟩
    exact FirstOrder.Language.Theory.Model.isSatisfiable (Σ s, M s)
  · rintro ⟨W⟩
    have hmod := W.is_model.realize_of_mem
    have hW : IsSortTyped L W :=
      (isSortTyped_iff_realize_sortTypingTheory W).mpr fun τ hτ ↦ hmod τ (Or.inl hτ)
    let _ : L.MSStructure (RecoverSort L W) := hW.recoverMSStructure
    have hne : Nonempty (Σ s, RecoverSort L W s) :=
      W.nonempty'.map fun w ↦ ⟨hW.sortOf w, ⟨w, hW.sortOf_spec w⟩⟩
    refine ⟨RecoverSort L W, hW.recoverMSStructure, hne, fun σ hσ ↦ ?_⟩
    exact (hW.realize_recover_iff σ).mpr (hmod σ.unifySorts (Or.inr ⟨σ, hσ, rfl⟩))

/-- Positive non-vacuity witness: over the nontrivial finite sort set `ULift Bool` and a non-empty
language `unaryFuncLang`, there exists a nontrivial single-sorted carrier `ULift Bool` carrying a
sort-typed `L.unifySorts`-structure. -/
theorem exists_nontrivial_isSortTyped :
    ∃ S : Type w, Nontrivial S ∧ Finite S ∧ ∃ (L : MSLanguage.{u, v, w} S)
      (W : Type (max u v w)), Nontrivial W ∧ ∃ inst : L.unifySorts.Structure W,
      @IsSortTyped S L W inst := by
  let S₀ := ULift.{w} Bool
  let L₀ := unaryFuncLang.{u, v, w} S₀
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ PUnit.{max u v w + 1}
  let instM₀ : L₀.MSStructure M₀ :=
    { funMap := fun _ _ ↦ PUnit.unit
      relMap := fun r ↦ r.elim }
  let eW : (Σ s : S₀, M₀ s) ≃ ULift.{max u v w} Bool :=
    { toFun := fun p ↦ ULift.up p.1.down
      invFun := fun b ↦ ⟨ULift.up b.down, PUnit.unit⟩
      left_inv := fun ⟨⟨_⟩, ⟨⟩⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }
  let instUnif : L₀.unifySorts.Structure (Σ s : S₀, M₀ s) :=
    @MSStructure.unifySorts S₀ L₀ M₀ instM₀
  let instW : L₀.unifySorts.Structure (ULift.{max u v w} Bool) :=
    @_root_.Equiv.inducedStructure L₀.unifySorts (Σ s : S₀, M₀ s) (ULift.{max u v w} Bool)
      instUnif eW
  have hEquiv : @FirstOrder.Language.Equiv L₀.unifySorts (Σ s : S₀, M₀ s)
      (ULift.{max u v w} Bool) instUnif instW :=
    @_root_.Equiv.inducedStructureEquiv L₀.unifySorts (Σ s : S₀, M₀ s) (ULift.{max u v w} Bool)
      instUnif eW
  have hSortUnif : @IsSortTyped S₀ L₀ (Σ s : S₀, M₀ s) instUnif :=
    @isSortTyped_unifySorts S₀ L₀ M₀ instM₀
  let hft : Fintype S₀ := Fintype.ofEquiv Bool _root_.Equiv.ulift.symm
  have hSortW : @IsSortTyped S₀ L₀ (ULift.{max u v w} Bool) instW := by
    let _ := instUnif
    let _ := instW
    rw [@isSortTyped_iff_realize_sortTypingTheory S₀ hft L₀ (ULift.{max u v w} Bool) instW]
    intro τ hτ
    exact (FirstOrder.Language.StrongHomClass.realize_sentence hEquiv τ).mp
      ((@isSortTyped_iff_realize_sortTypingTheory S₀ hft L₀ (Σ s : S₀, M₀ s) instUnif).mp
        hSortUnif τ hτ)
  exact ⟨S₀, nontrivial_ulift_bool, @Finite.of_fintype S₀ hft, L₀,
    ULift.{max u v w} Bool, nontrivial_ulift_bool, instW, hSortW⟩

/-- Negative non-tautology witness: over the nontrivial finite sort set `ULift Bool`, interpreting
all relations (including sort predicates) as empty on `ULift Bool` violates `IsSortTyped`. -/
theorem exists_nontrivial_not_isSortTyped :
    ∃ S : Type w, Nontrivial S ∧ Finite S ∧ ∃ (L : MSLanguage.{u, v, w} S)
      (W : Type (max u v w)), Nontrivial W ∧ ∃ inst : L.unifySorts.Structure W,
      ¬ @IsSortTyped S L W inst := by
  let S₀ := ULift.{w} Bool
  let L₀ := unaryFuncLang.{u, v, w} S₀
  let W₀ := ULift.{max u v w} Bool
  let instEmpty : L₀.unifySorts.Structure W₀ :=
    { funMap := fun e _ ↦ PEmpty.elim e
      RelMap := fun _ _ ↦ False }
  refine ⟨S₀, nontrivial_ulift_bool,
    @Finite.of_fintype S₀ (Fintype.ofEquiv Bool _root_.Equiv.ulift.symm), L₀, W₀,
    nontrivial_ulift_bool, instEmpty, fun hW ↦ ?_⟩
  obtain ⟨s, hs, _⟩ := hW.1 (ULift.up false)
  exact hs

end FirstOrder.MSLanguage
