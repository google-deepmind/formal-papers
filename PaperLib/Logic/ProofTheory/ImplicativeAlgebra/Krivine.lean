/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ProofTheory.ImplicativeAlgebra.ImplicativeTripos

/-!
# Abstract Krivine Structures and Equivalence with Classical Implicative Algebras

Formalizes Miquel's theory of abstract Krivine structures, Krivine triposes, and their
categorical equivalence with classical implicative algebras (Miquel, 2020), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- universe-polymorphic abstract Krivine structures (`Krivine.AbstractKrivineStructure`)
  packaging terms, stacks, stack push, term application, combinators `K`, `S`, `cc`, continuations,
  quasi-proofs, and pole evaluation saturation;
- the complete lattice of falsity values (`Krivine.AbstractKrivineStructure.FalsityVal`) ordered by
  reverse stack-set inclusion, orthogonals, realizability implication, the induced classical
  implicative algebra structure, and the `HeytAlg`- and `BoolAlg`-valued Krivine triposes;
- Miquel's converse realization (`ImplicativeAlgebra.toAbstractKrivineStructure`) turning any
  classical implicative algebra `(A, S)` into an abstract Krivine structure whose fiber quotients
  and `Set`-based triposes are canonically naturally isomorphic to those of `(A, S)`, together
  with a concrete nontriviality witness over `Bool`.

## Main definitions

- `Krivine.AbstractKrivineStructure`, `Krivine.AbstractKrivineStructure.FalsityVal`,
  `Krivine.AbstractKrivineStructure.FalsityVal.instCompleteLattice`: abstract Krivine structures
  and the complete lattice of falsity values under reverse inclusion.
- `Krivine.AbstractKrivineStructure.orth`, `Krivine.AbstractKrivineStructure.impVal`,
  `Krivine.AbstractKrivineStructure.separator`: orthogonals (truth values), realizability
  implication, and the induced separator of an abstract Krivine structure.
- `Krivine.AbstractKrivineStructure.instImplicativeStructure`,
  `Krivine.AbstractKrivineStructure.instIsSeparator`,
  `Krivine.AbstractKrivineStructure.instIsClassicalSeparator`: classical implicative algebra
  structure induced on `K.FalsityVal`.
- `Krivine.AbstractKrivineStructure.triposFunctor`,
  `Krivine.AbstractKrivineStructure.boolTriposFunctor`: `HeytAlg`- and `BoolAlg`-valued Krivine
  tripos functors.
- `ImplicativeAlgebra.toAbstractKrivineStructure`, `ImplicativeAlgebra.krivineFiberOrderIso`,
  `ImplicativeAlgebra.triposIsoKrivineTripos`,
  `ImplicativeAlgebra.boolTriposIsoKrivineBoolTripos`: Miquel's realization of a classical
  implicative algebra as an abstract Krivine structure and its fiber and tripos isomorphisms.
- `Krivine.AbstractKrivineStructure.boolModel`: concrete abstract Krivine structure over `Bool`.

## Main results

- `Krivine.AbstractKrivineStructure.FalsityVal.le_iff`, `raw_top`, `raw_bot`, `raw_sup`,
  `raw_inf`, `raw_sSup`, `raw_sInf`, `raw_iSup`, `raw_iInf`, `orth_mono`, `orth_top`,
  `pushStack_mem_raw_impVal`: lattice characterizations, orthogonal covariance, and implication
  membership rules.
- `Krivine.AbstractKrivineStructure.impVal_anti_left`, `impVal_mono_right`, `impVal_sInf`,
  `kTerm_mem_orth_kComb`, `sTerm_mem_orth_sComb`, `ccTerm_mem_orth_ccComb`,
  `entails_separator_iff`, `instIsSetTriposTriposFunctor`,
  `instIsClassicalSetTriposTriposFunctor`, `boolTriposFunctor_comp_forget`,
  `instIsSetTriposBoolTriposFunctorCompForget`: realization of combinators, operational entailment,
  and Krivine tripos properties.
- `ImplicativeAlgebra.mem_orth_toAbstractKrivineStructure_iff`,
  `ImplicativeAlgebra.mem_separator_toAbstractKrivineStructure_iff`,
  `ImplicativeAlgebra.sInf_raw_impVal_toAbstractKrivineStructure`,
  `ImplicativeAlgebra.entails_toAbstractKrivineStructure_iff`,
  `ImplicativeAlgebra.entails_ici_toAbstractKrivineStructure_iff`,
  `ImplicativeAlgebra.krivineFiberOrderIso_reindexHom`,
  `ImplicativeAlgebra.krivineFiberOrderIso_symm_reindexHom`: equivalence between `(A, S)` and
  `toAbstractKrivineStructure A S`.
- `Krivine.AbstractKrivineStructure.instNontrivialBoolModelTriposFunctorPUnit`,
  `Krivine.AbstractKrivineStructure.boolModel_nontrivial_triposFunctor_punit`: concrete
  nontriviality of `boolModel.triposFunctor` over `PUnit`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 2 & Ch. 4–5, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 1 & Ch. 2,
  ISBN 048680903X.
* A. Miquel (2020), *Implicative algebras: a new foundation for realizability and forcing*,
  *Mathematical Structures in Computer Science* **30**(5), 458–510.
* J. M. E. Hyland, P. T. Johnstone, and A. M. Pitts (1980), *Tripos theory*, *Math. Proc.
  Cambridge Philos. Soc.* **88**, 205–232.
* Alexandre Miquel, *Implicative algebras II: completeness w.r.t. Set-based triposes*,
  arXiv:2011.09085 (2020) (source licensed under CC BY 4.0).

## Tags

abstract Krivine structure, classical realizability, implicative algebra, tripos, falsity value
-/

public section

universe u v

open CategoryTheory Opposite

/-! ### Abstract Krivine Structures and Falsity Values -/

namespace Krivine

open ImplicativeAlgebra

/-- An abstract Krivine structure packages a type of terms, a type of stacks, stack push, formal
term application, the combinators `K`, `S`, and `cc`, continuation terms, a subset of
quasi-proofs closed under application and containing `K`, `S`, and `cc`, and a pole relation
saturated under backward Krivine machine evaluation steps. -/
structure AbstractKrivineStructure : Type (max u v + 1) where
  /-- Underlying type of realizability terms. -/
  Term : Type u
  /-- Underlying type of evaluation stacks. -/
  Stack : Type v
  /-- Push a term onto the top of a stack. -/
  pushStack : Term → Stack → Stack
  /-- Formal application of two terms. -/
  appTerm : Term → Term → Term
  /-- Distinguished combinator term `K`. -/
  kTerm : Term
  /-- Distinguished combinator term `S`. -/
  sTerm : Term
  /-- Distinguished call-with-current-continuation combinator term `cc`. -/
  ccTerm : Term
  /-- Continuation term associated with a stack. -/
  contTerm : Stack → Term
  /-- Subset of terms designated as quasi-proofs. -/
  quasiProofs : Set Term
  /-- Pole relation `pole : Set (Term × Stack)` between terms and stacks. -/
  pole : Set (Term × Stack)
  /-- The combinator `kTerm` is a quasi-proof. -/
  kTerm_mem : kTerm ∈ quasiProofs
  /-- The combinator `sTerm` is a quasi-proof. -/
  sTerm_mem : sTerm ∈ quasiProofs
  /-- The combinator `ccTerm` is a quasi-proof. -/
  ccTerm_mem : ccTerm ∈ quasiProofs
  /-- Quasi-proofs are closed under formal application `appTerm`. -/
  appTerm_mem : ∀ {t u : Term}, t ∈ quasiProofs → u ∈ quasiProofs → appTerm t u ∈ quasiProofs
  /-- Pole saturation under `appTerm` evaluation (`t ⋆ (u · π) ∈ ⊥ → appTerm t u ⋆ π ∈ ⊥`). -/
  pole_appTerm : ∀ {t u : Term} {π : Stack},
    (t, pushStack u π) ∈ pole → (appTerm t u, π) ∈ pole
  /-- Pole saturation under `kTerm` evaluation (`t ⋆ π ∈ ⊥ → K ⋆ (t · u · π) ∈ ⊥`). -/
  pole_kTerm : ∀ {t u : Term} {π : Stack},
    (t, π) ∈ pole → (kTerm, pushStack t (pushStack u π)) ∈ pole
  /-- Pole saturation under `sTerm` evaluation. -/
  pole_sTerm : ∀ {t u v : Term} {π : Stack},
    (appTerm (appTerm t v) (appTerm u v), π) ∈ pole →
      (sTerm, pushStack t (pushStack u (pushStack v π))) ∈ pole
  /-- Pole saturation under `ccTerm` evaluation (`t ⋆ (k_π · π) ∈ ⊥ → cc ⋆ (t · π) ∈ ⊥`). -/
  pole_ccTerm : ∀ {t : Term} {π : Stack},
    (t, pushStack (contTerm π) π) ∈ pole → (ccTerm, pushStack t π) ∈ pole
  /-- Pole saturation under continuation restoration (`t ⋆ π ∈ ⊥ → k_π ⋆ (t · ρ) ∈ ⊥`). -/
  pole_contTerm : ∀ {t : Term} {π ρ : Stack},
    (t, π) ∈ pole → (contTerm π, pushStack t ρ) ∈ pole

namespace AbstractKrivineStructure

/-- A falsity value of an abstract Krivine structure `K`, represented by a set of stacks
`raw : Set K.Stack` and ordered by reverse inclusion (`A ≤ B ↔ B.raw ⊆ A.raw`). -/
@[ext]
structure FalsityVal (K : AbstractKrivineStructure.{u, v}) : Type v where
  /-- Underlying set of stacks of a falsity value. -/
  raw : Set K.Stack

namespace FalsityVal

variable {K : AbstractKrivineStructure.{u, v}}

/-- The falsity values of `K` form a complete lattice under reverse inclusion, with `⊤ = ⟨∅⟩`,
`⊥ = ⟨Set.univ⟩`, binary join `⟨A.raw ∩ B.raw⟩`, binary meet `⟨A.raw ∪ B.raw⟩`, arbitrary
suprema `⟨⋂ A ∈ S, A.raw⟩`, and arbitrary infima `⟨⋃ A ∈ S, A.raw⟩`. -/
instance instCompleteLattice (K : AbstractKrivineStructure.{u, v}) :
    CompleteLattice K.FalsityVal where
  le A B := B.raw ⊆ A.raw
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := FalsityVal.ext (Set.Subset.antisymm h₂ h₁)
  sup A B := ⟨A.raw ∩ B.raw⟩
  le_sup_left _ _ := Set.inter_subset_left
  le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  inf A B := ⟨A.raw ∪ B.raw⟩
  inf_le_left _ _ := Set.subset_union_left
  inf_le_right _ _ := Set.subset_union_right
  le_inf _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  sSup S := ⟨⋂ A ∈ S, A.raw⟩
  isLUB_sSup _ :=
    ⟨fun _ hA ↦ Set.biInter_subset_of_mem hA, fun _ hC ↦ Set.subset_iInter₂ fun _ hA ↦ hC hA⟩
  sInf S := ⟨⋃ A ∈ S, A.raw⟩
  isGLB_sInf _ :=
    ⟨fun _ hA ↦ Set.subset_biUnion_of_mem hA, fun _ hC ↦ Set.iUnion₂_subset fun _ hA ↦ hC hA⟩
  top := ⟨∅⟩
  le_top _ := Set.empty_subset _
  bot := ⟨Set.univ⟩
  bot_le _ := Set.subset_univ _

/-- Ordering on `K.FalsityVal` is reverse inclusion on underlying stack sets. -/
@[simp, grind =]
theorem le_iff (A B : K.FalsityVal) : A ≤ B ↔ B.raw ⊆ A.raw := by rfl

/-- Underlying stack set of `⊤ : K.FalsityVal`. -/
@[simp, grind =]
theorem raw_top : (⊤ : K.FalsityVal).raw = ∅ := rfl

/-- Underlying stack set of `⊥ : K.FalsityVal`. -/
@[simp, grind =]
theorem raw_bot : (⊥ : K.FalsityVal).raw = Set.univ := rfl

/-- Underlying stack set of `A ⊔ B` in `K.FalsityVal`. -/
@[simp, grind =]
theorem raw_sup (A B : K.FalsityVal) : (A ⊔ B).raw = A.raw ∩ B.raw := rfl

/-- Underlying stack set of `A ⊓ B` in `K.FalsityVal`. -/
@[simp, grind =]
theorem raw_inf (A B : K.FalsityVal) : (A ⊓ B).raw = A.raw ∪ B.raw := rfl

/-- Underlying stack set of `sSup S` in `K.FalsityVal`. -/
@[simp, grind =]
theorem raw_sSup (S : Set K.FalsityVal) : (sSup S).raw = ⋂ A ∈ S, A.raw := rfl

/-- Underlying stack set of `sInf S` in `K.FalsityVal`. -/
@[simp, grind =]
theorem raw_sInf (S : Set K.FalsityVal) : (sInf S).raw = ⋃ A ∈ S, A.raw := rfl

/-- Underlying stack set of an indexed supremum `⨆ i, f i` in `K.FalsityVal`. -/
@[simp, grind =]
theorem raw_iSup {ι : Sort*} (f : ι → K.FalsityVal) : (⨆ i, f i).raw = ⋂ i, (f i).raw := by
  simp [iSup]

/-- Underlying stack set of an indexed infimum `⨅ i, f i` in `K.FalsityVal`. -/
@[simp, grind =]
theorem raw_iInf {ι : Sort*} (f : ι → K.FalsityVal) : (⨅ i, f i).raw = ⋃ i, (f i).raw := by
  simp [iInf]

end FalsityVal

/-- The orthogonal (truth value) `A^⊥ = {t : K.Term | ∀ π ∈ A.raw, (t, π) ∈ K.pole}` of a
falsity value `A : K.FalsityVal`. -/
def orth (K : AbstractKrivineStructure.{u, v}) (A : K.FalsityVal) : Set K.Term :=
  {t : K.Term | ∀ π ∈ A.raw, (t, π) ∈ K.pole}

/-- Definitional unfolding of `AbstractKrivineStructure.orth`. -/
theorem orth_def (K : AbstractKrivineStructure.{u, v}) (A : K.FalsityVal) :
    K.orth A = {t : K.Term | ∀ π ∈ A.raw, (t, π) ∈ K.pole} := by rfl

/-- Membership in `K.orth A`. -/
theorem mem_orth_iff (K : AbstractKrivineStructure.{u, v}) {A : K.FalsityVal} {t : K.Term} :
    t ∈ K.orth A ↔ ∀ π ∈ A.raw, (t, π) ∈ K.pole := by rfl

/-- Covariance of `K.orth` with respect to the reverse-inclusion order on `K.FalsityVal`. -/
theorem orth_mono (K : AbstractKrivineStructure.{u, v}) {A B : K.FalsityVal} (h : A ≤ B) :
    K.orth A ⊆ K.orth B :=
  fun _ ht π hπ ↦ ht π (h hπ)

/-- Orthogonal of the top falsity value `⊤ = ⟨∅⟩`. -/
@[simp, grind =]
theorem orth_top (K : AbstractKrivineStructure.{u, v}) : K.orth ⊤ = Set.univ := by
  ext; simp [mem_orth_iff]

/-- Realizability implication `A →_K B := ⟨{π' | ∃ t ∈ K.orth A, ∃ π ∈ B.raw, t · π = π'}⟩` on
falsity values. -/
def impVal (K : AbstractKrivineStructure.{u, v}) (A B : K.FalsityVal) : K.FalsityVal :=
  ⟨{π' : K.Stack | ∃ t ∈ K.orth A, ∃ π ∈ B.raw, K.pushStack t π = π'}⟩

/-- Definitional unfolding of `AbstractKrivineStructure.impVal`. -/
theorem impVal_def (K : AbstractKrivineStructure.{u, v}) (A B : K.FalsityVal) :
    K.impVal A B = ⟨{π' : K.Stack | ∃ t ∈ K.orth A, ∃ π ∈ B.raw, K.pushStack t π = π'}⟩ := by rfl

/-- Membership in the underlying stack set of `K.impVal A B`. -/
theorem mem_raw_impVal_iff (K : AbstractKrivineStructure.{u, v}) {A B : K.FalsityVal}
    {π' : K.Stack} :
    π' ∈ (K.impVal A B).raw ↔ ∃ t ∈ K.orth A, ∃ π ∈ B.raw, K.pushStack t π = π' := by rfl

/-- Pushing `t ∈ K.orth A` onto `π ∈ B.raw` produces a stack in `(K.impVal A B).raw`. -/
theorem pushStack_mem_raw_impVal (K : AbstractKrivineStructure.{u, v}) {A B : K.FalsityVal}
    {t : K.Term} {π : K.Stack} (ht : t ∈ K.orth A) (hπ : π ∈ B.raw) :
    K.pushStack t π ∈ (K.impVal A B).raw :=
  ⟨t, ht, π, hπ, rfl⟩

/-- The induced separator `{A : K.FalsityVal | ∃ t ∈ K.quasiProofs, t ∈ K.orth A}` of `K`. -/
def separator (K : AbstractKrivineStructure.{u, v}) : Set K.FalsityVal :=
  {A : K.FalsityVal | ∃ t ∈ K.quasiProofs, t ∈ K.orth A}

/-- Definitional unfolding of `AbstractKrivineStructure.separator`. -/
theorem separator_def (K : AbstractKrivineStructure.{u, v}) :
    K.separator = {A : K.FalsityVal | ∃ t ∈ K.quasiProofs, t ∈ K.orth A} := by rfl

/-- Membership in `K.separator`. -/
theorem mem_separator_iff (K : AbstractKrivineStructure.{u, v}) {A : K.FalsityVal} :
    A ∈ K.separator ↔ ∃ t ∈ K.quasiProofs, t ∈ K.orth A := by rfl

/-! ### Classical Implicative Algebra and Krivine Tripos Induced by `K` -/

/-- Antitonicity of `K.impVal` in its first argument. -/
theorem impVal_anti_left (K : AbstractKrivineStructure.{u, v}) {A A' : K.FalsityVal}
    (h : A' ≤ A) (B : K.FalsityVal) : K.impVal A B ≤ K.impVal A' B := by
  rintro _ ⟨t, ht, π, hπ, rfl⟩
  exact ⟨t, K.orth_mono h ht, π, hπ, rfl⟩

/-- Monotonicity of `K.impVal` in its second argument. -/
theorem impVal_mono_right (K : AbstractKrivineStructure.{u, v}) (A : K.FalsityVal)
    {B B' : K.FalsityVal} (h : B ≤ B') : K.impVal A B ≤ K.impVal A B' := by
  rintro _ ⟨t, ht, π, hπ, rfl⟩
  exact ⟨t, ht, π, h hπ, rfl⟩

/-- Preservation of arbitrary infima in the second argument of `K.impVal`. -/
theorem impVal_sInf (K : AbstractKrivineStructure.{u, v}) (A : K.FalsityVal)
    (ℬ : Set K.FalsityVal) : K.impVal A (sInf ℬ) = sInf (K.impVal A '' ℬ) := by
  ext π'
  simp only [mem_raw_impVal_iff, FalsityVal.raw_sInf, Set.mem_iUnion, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨t, ht, π, ⟨B, hB, hπ⟩, rfl⟩
    exact ⟨K.impVal A B, ⟨B, hB, rfl⟩, t, ht, π, hπ, rfl⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, t, ht, π, hπ, rfl⟩
    exact ⟨t, ht, π, ⟨B, hB, hπ⟩, rfl⟩

/-- Every abstract Krivine structure `K` induces an implicative structure on `K.FalsityVal`
with implication `K.impVal`. -/
instance instImplicativeStructure (K : AbstractKrivineStructure.{u, v}) :
    ImplicativeStructure K.FalsityVal where
  imp := K.impVal
  imp_anti_left h B := K.impVal_anti_left h B
  imp_mono_right A _ _ h := K.impVal_mono_right A h
  imp_sInf := K.impVal_sInf

/-- Implication in `K.FalsityVal` coincides with `K.impVal`. -/
theorem imp_eq_impVal (K : AbstractKrivineStructure.{u, v}) :
    (ImplicativeStructure.imp : K.FalsityVal → K.FalsityVal → K.FalsityVal) = K.impVal := rfl

/-- Evaluation of `ImplicativeStructure.imp` on `K.FalsityVal`. -/
@[simp, grind =]
theorem imp_apply (K : AbstractKrivineStructure.{u, v}) (A B : K.FalsityVal) :
    ImplicativeStructure.imp A B = K.impVal A B := rfl

/-- The combinator term `K.kTerm` realizes `ImplicativeStructure.kComb K.FalsityVal`. -/
theorem kTerm_mem_orth_kComb (K : AbstractKrivineStructure.{u, v}) :
    K.kTerm ∈ K.orth (ImplicativeStructure.kComb K.FalsityVal) := by
  rw [ImplicativeStructure.kComb_def, mem_orth_iff]
  intro π' hπ'
  simp only [FalsityVal.raw_iInf, Set.mem_iUnion, imp_apply, mem_raw_impVal_iff] at hπ'
  rcases hπ' with ⟨A, B, t, ht, _, ⟨u, _, ρ, hρ, rfl⟩, rfl⟩
  exact K.pole_kTerm (ht ρ hρ)

/-- The combinator term `K.sTerm` realizes `ImplicativeStructure.sComb K.FalsityVal`. -/
theorem sTerm_mem_orth_sComb (K : AbstractKrivineStructure.{u, v}) :
    K.sTerm ∈ K.orth (ImplicativeStructure.sComb K.FalsityVal) := by
  rw [ImplicativeStructure.sComb_def, mem_orth_iff]
  intro π' hπ'
  simp only [FalsityVal.raw_iInf, Set.mem_iUnion, imp_apply, mem_raw_impVal_iff] at hπ'
  rcases hπ' with ⟨A, B, C, t, ht, _, ⟨u, hu, _, ⟨v, hv, ρ, hρ, rfl⟩, rfl⟩, rfl⟩
  have huv : K.appTerm u v ∈ K.orth B := fun ρ' hρ' ↦
    K.pole_appTerm (hu (K.pushStack v ρ') (K.pushStack_mem_raw_impVal hv hρ'))
  have htv : (t, K.pushStack v (K.pushStack (K.appTerm u v) ρ)) ∈ K.pole :=
    ht _ (K.pushStack_mem_raw_impVal hv (K.pushStack_mem_raw_impVal huv hρ))
  exact K.pole_sTerm (K.pole_appTerm (K.pole_appTerm htv))

/-- The combinator term `K.ccTerm` realizes `ImplicativeStructure.ccComb K.FalsityVal`. -/
theorem ccTerm_mem_orth_ccComb (K : AbstractKrivineStructure.{u, v}) :
    K.ccTerm ∈ K.orth (ImplicativeStructure.ccComb K.FalsityVal) := by
  rw [ImplicativeStructure.ccComb_def, mem_orth_iff]
  intro π' hπ'
  simp only [FalsityVal.raw_iInf, Set.mem_iUnion, imp_apply, mem_raw_impVal_iff] at hπ'
  rcases hπ' with ⟨A, B, t, ht, ρ, hρ, rfl⟩
  have hkρ : K.contTerm ρ ∈ K.orth (K.impVal A B) := by
    rintro _ ⟨u, hu, σ, _, rfl⟩
    exact K.pole_contTerm (hu ρ hρ)
  exact K.pole_ccTerm (ht _ (K.pushStack_mem_raw_impVal hkρ hρ))

/-- `K.separator` is a separator in the implicative structure `K.FalsityVal`. -/
instance instIsSeparator (K : AbstractKrivineStructure.{u, v}) :
    ImplicativeAlgebra.IsSeparator K.FalsityVal K.separator where
  upper := fun _ _ hAB ⟨t, htQ, htA⟩ ↦ ⟨t, htQ, K.orth_mono hAB htA⟩
  kComb_mem := ⟨K.kTerm, K.kTerm_mem, K.kTerm_mem_orth_kComb⟩
  sComb_mem := ⟨K.sTerm, K.sTerm_mem, K.sTerm_mem_orth_sComb⟩
  modus_ponens := by
    rintro A B ⟨t, htQ, htAB⟩ ⟨u, huQ, huA⟩
    exact ⟨K.appTerm t u, K.appTerm_mem htQ huQ, fun π hπ ↦
      K.pole_appTerm (htAB _ (K.pushStack_mem_raw_impVal huA hπ))⟩

/-- `K.separator` is a classical separator in `K.FalsityVal`. -/
instance instIsClassicalSeparator (K : AbstractKrivineStructure.{u, v}) :
    ImplicativeAlgebra.IsClassicalSeparator K.FalsityVal K.separator where
  ccComb_mem := ⟨K.ccTerm, K.ccTerm_mem, K.ccTerm_mem_orth_ccComb⟩

/-- Explicit operational characterization of indexed entailment `Entails K.separator A B` in
terms of uniform quasi-proof realizers. -/
theorem entails_separator_iff (K : AbstractKrivineStructure.{u, v}) {X : Type*}
    (A B : X → K.FalsityVal) :
    ImplicativeAlgebra.Entails K.separator A B ↔
      ∃ t ∈ K.quasiProofs, ∀ x : X, ∀ u ∈ K.orth (A x), ∀ π ∈ (B x).raw,
        (t, K.pushStack u π) ∈ K.pole := by
  simp only [ImplicativeAlgebra.entails_def, mem_separator_iff, mem_orth_iff,
    FalsityVal.raw_iInf, Set.mem_iUnion, imp_apply, mem_raw_impVal_iff]
  constructor
  · rintro ⟨t, htQ, ht⟩
    exact ⟨t, htQ, fun x u hu π hπ ↦ ht _ ⟨x, u, hu, π, hπ, rfl⟩⟩
  · rintro ⟨t, htQ, ht⟩
    refine ⟨t, htQ, ?_⟩
    rintro _ ⟨x, u, hu, π, hπ, rfl⟩
    exact ht x u hu π hπ

/-- `HeytAlg`-valued Krivine tripos functor induced by `K : AbstractKrivineStructure.{u, u}`. -/
@[expose]
def triposFunctor (K : AbstractKrivineStructure.{u, u}) : (Type u)ᵒᵖ ⥤ HeytAlg.{u} :=
  ImplicativeAlgebra.triposFunctor K.FalsityVal K.separator

/-- Definitional unfolding of `AbstractKrivineStructure.triposFunctor`. -/
theorem triposFunctor_def (K : AbstractKrivineStructure.{u, u}) :
    K.triposFunctor = ImplicativeAlgebra.triposFunctor K.FalsityVal K.separator := rfl

/-- Every Krivine tripos `K.triposFunctor` is a `Set`-based tripos. -/
instance instIsSetTriposTriposFunctor (K : AbstractKrivineStructure.{u, u}) :
    IsSetTripos K.triposFunctor :=
  ImplicativeAlgebra.instIsSetTriposTriposFunctor K.FalsityVal K.separator

/-- Every Krivine tripos `K.triposFunctor` is a classical `Set`-based tripos. -/
instance instIsClassicalSetTriposTriposFunctor (K : AbstractKrivineStructure.{u, u}) :
    IsClassicalSetTripos K.triposFunctor :=
  ImplicativeAlgebra.instIsClassicalSetTriposTriposFunctor K.FalsityVal K.separator

/-- Reindexing in `K.triposFunctor` agrees with `FiberQuot.reindexHom K.separator f`. -/
@[simp, grind =]
theorem reindex_triposFunctor (K : AbstractKrivineStructure.{u, u}) {X Y : Type u}
    (f : X → Y) (q : ImplicativeAlgebra.FiberQuot K.separator Y) :
    SetTripos.reindex K.triposFunctor f q =
      ImplicativeAlgebra.FiberQuot.reindexHom K.separator f q := rfl

/-- `BoolAlg`-valued Krivine tripos functor induced by `K : AbstractKrivineStructure.{u, u}`. -/
@[expose]
def boolTriposFunctor (K : AbstractKrivineStructure.{u, u}) : (Type u)ᵒᵖ ⥤ BoolAlg.{u} :=
  ImplicativeAlgebra.boolTriposFunctor K.FalsityVal K.separator

/-- Definitional unfolding of `AbstractKrivineStructure.boolTriposFunctor`. -/
theorem boolTriposFunctor_def (K : AbstractKrivineStructure.{u, u}) :
    K.boolTriposFunctor = ImplicativeAlgebra.boolTriposFunctor K.FalsityVal K.separator := rfl

/-- Post-composing `K.boolTriposFunctor` with `forget₂ BoolAlg HeytAlg` recovers
`K.triposFunctor`. -/
@[simp, grind =]
theorem boolTriposFunctor_comp_forget (K : AbstractKrivineStructure.{u, u}) :
    K.boolTriposFunctor ⋙ forget₂ BoolAlg HeytAlg = K.triposFunctor := rfl

/-- `K.boolTriposFunctor ⋙ forget₂ BoolAlg HeytAlg` is a `Set`-based tripos. -/
instance instIsSetTriposBoolTriposFunctorCompForget (K : AbstractKrivineStructure.{u, u}) :
    IsSetTripos (K.boolTriposFunctor ⋙ forget₂ BoolAlg HeytAlg) :=
  ImplicativeAlgebra.instIsSetTriposBoolTriposFunctorCompForget K.FalsityVal K.separator

end AbstractKrivineStructure

end Krivine

/-! ### Realization of Classical Implicative Algebras as Abstract Krivine Structures -/

namespace ImplicativeAlgebra

open ImplicativeStructure Krivine

section Realization

variable (A : Type u) [ImplicativeStructure A] (S : Set A) [IsClassicalSeparator A S]

private theorem sInf_iUnion_eq {ι : Sort*} (f : ι → Set A) :
    sInf (⋃ i, f i) = ⨅ i, sInf (f i) :=
  le_antisymm (le_iInf fun i ↦ sInf_le_sInf (Set.subset_iUnion f i))
    (le_sInf fun _ h ↦ by
      rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
      exact (iInf_le (fun j ↦ sInf (f j)) i).trans (sInf_le hi))

/-- Miquel's canonical abstract Krivine structure associated with a classical implicative
algebra `(A, S)`, with `Term = Stack = A`, `pushStack = imp`, `appTerm = app`,
`contTerm π = imp π ⊥`, `quasiProofs = S`, and `pole = {p | p.1 ≤ p.2}`. -/
@[expose, instance_reducible]
def toAbstractKrivineStructure : AbstractKrivineStructure.{u, u} where
  Term := A
  Stack := A
  pushStack := imp
  appTerm := app
  kTerm := kComb A
  sTerm := sComb A
  ccTerm := ccComb A
  contTerm π := imp π ⊥
  quasiProofs := S
  pole := {p : A × A | p.1 ≤ p.2}
  kTerm_mem := IsSeparator.kComb_mem
  sTerm_mem := IsSeparator.sComb_mem
  ccTerm_mem := IsClassicalSeparator.ccComb_mem
  appTerm_mem ht hu := IsSeparator.app_mem ht hu
  pole_appTerm h := app_le_iff.mpr h
  pole_kTerm {a b _} h := (kComb_le a b).trans (imp_mono_right a (imp_mono_right b h))
  pole_sTerm {_ b c π} h :=
    (sComb_le c (app b c) π).trans
      (imp_mono (app_le_iff.mp (app_le_iff.mp h)) (imp_anti_left (le_imp_app b c) _))
  pole_ccTerm {_ π} h := (ccComb_le π ⊥).trans (imp_anti_left h π)
  pole_contTerm h := imp_mono h bot_le

/-- Stack push in `toAbstractKrivineStructure A S` evaluates to `ImplicativeStructure.imp`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_pushStack_apply (a b : A) :
    (toAbstractKrivineStructure A S).pushStack a b = imp a b := rfl

/-- Application in `toAbstractKrivineStructure A S` evaluates to `ImplicativeStructure.app`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_appTerm_apply (a b : A) :
    (toAbstractKrivineStructure A S).appTerm a b = app a b := rfl

/-- The `K` combinator of `toAbstractKrivineStructure A S` is `kComb A`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_kTerm :
    (toAbstractKrivineStructure A S).kTerm = kComb A := rfl

/-- The `S` combinator of `toAbstractKrivineStructure A S` is `sComb A`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_sTerm :
    (toAbstractKrivineStructure A S).sTerm = sComb A := rfl

/-- The `cc` combinator of `toAbstractKrivineStructure A S` is `ccComb A`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_ccTerm :
    (toAbstractKrivineStructure A S).ccTerm = ccComb A := rfl

/-- Continuation terms in `toAbstractKrivineStructure A S` evaluate to `imp π ⊥`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_contTerm_apply (π : A) :
    (toAbstractKrivineStructure A S).contTerm π = imp π ⊥ := rfl

/-- Quasi-proofs of `toAbstractKrivineStructure A S` coincide with `S`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_quasiProofs :
    (toAbstractKrivineStructure A S).quasiProofs = S := rfl

/-- Pole relation of `toAbstractKrivineStructure A S` coincides with `≤` on `A`. -/
@[simp, grind =] theorem toAbstractKrivineStructure_pole_iff (a b : A) :
    (a, b) ∈ (toAbstractKrivineStructure A S).pole ↔ a ≤ b := Iff.rfl

/-- Orthogonal membership in `toAbstractKrivineStructure A S` is `t ≤ sInf B.raw`. -/
theorem mem_orth_toAbstractKrivineStructure_iff
    {B : (toAbstractKrivineStructure A S).FalsityVal} {t : A} :
    t ∈ (toAbstractKrivineStructure A S).orth B ↔ t ≤ sInf B.raw :=
  le_sInf_iff.symm

/-- Separator membership in `toAbstractKrivineStructure A S` is membership of `sInf B.raw` in
`S`. -/
theorem mem_separator_toAbstractKrivineStructure_iff
    {B : (toAbstractKrivineStructure A S).FalsityVal} :
    B ∈ (toAbstractKrivineStructure A S).separator ↔ sInf B.raw ∈ S := by
  rw [AbstractKrivineStructure.mem_separator_iff]
  exact ⟨fun ⟨t, htS, htB⟩ ↦
    IsSeparator.mem_of_le htS ((mem_orth_toAbstractKrivineStructure_iff A S).mp htB),
    fun h ↦ ⟨sInf B.raw, h, (mem_orth_toAbstractKrivineStructure_iff A S).mpr le_rfl⟩⟩

/-- Taking `sInf` on stacks intertwines realizability implication `impVal` in
`toAbstractKrivineStructure A S` with `ImplicativeStructure.imp` in `A`. -/
@[simp, grind =]
theorem sInf_raw_impVal_toAbstractKrivineStructure
    (B C : (toAbstractKrivineStructure A S).FalsityVal) :
    sInf ((toAbstractKrivineStructure A S).impVal B C).raw = imp (sInf B.raw) (sInf C.raw) := by
  rw [imp_sInf]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨c, hc, rfl⟩
    exact sInf_le ⟨sInf B.raw, (mem_orth_toAbstractKrivineStructure_iff A S).mpr le_rfl,
      c, hc, rfl⟩
  · rintro _ ⟨t, ht, c, hc, rfl⟩
    exact (sInf_le (Set.mem_image_of_mem _ hc)).trans
      (imp_anti_left ((mem_orth_toAbstractKrivineStructure_iff A S).mp ht) c)

/-- Entailment in `(toAbstractKrivineStructure A S).separator` is equivalent to entailment in `S`
after applying `sInf` pointwise to underlying stack sets. -/
theorem entails_toAbstractKrivineStructure_iff {X : Type*}
    (B C : X → (toAbstractKrivineStructure A S).FalsityVal) :
    Entails (toAbstractKrivineStructure A S).separator B C ↔
      Entails S (fun x ↦ sInf (B x).raw) (fun x ↦ sInf (C x).raw) := by
  rw [entails_def, entails_def, mem_separator_toAbstractKrivineStructure_iff A S,
    AbstractKrivineStructure.FalsityVal.raw_iInf, sInf_iUnion_eq]
  simp only [AbstractKrivineStructure.imp_apply, sInf_raw_impVal_toAbstractKrivineStructure]

/-- Pointwise principal upper sets `Set.Ici` reflect and preserve indexed entailment between `S`
and `(toAbstractKrivineStructure A S).separator`. -/
theorem entails_ici_toAbstractKrivineStructure_iff {X : Type*} (a b : X → A) :
    Entails (toAbstractKrivineStructure A S).separator
        (fun x ↦ ⟨Set.Ici (a x)⟩) (fun x ↦ ⟨Set.Ici (b x)⟩) ↔
      Entails S a b := by
  rw [entails_toAbstractKrivineStructure_iff A S]
  simp only [csInf_Ici]

/-- Fiberwise order isomorphism `FiberQuot S X ≃o FiberQuot K.separator X` between the fiber
quotient of a classical implicative algebra `(A, S)` and that of its induced abstract Krivine
structure `K := toAbstractKrivineStructure A S`. -/
def krivineFiberOrderIso (X : Type*) :
    FiberQuot S X ≃o FiberQuot (toAbstractKrivineStructure A S).separator X where
  toFun := FiberQuot.lift S
    (fun a ↦ FiberQuot.mk (toAbstractKrivineStructure A S).separator (fun x ↦ ⟨Set.Ici (a x)⟩))
    fun a b ⟨h₁, h₂⟩ ↦ FiberQuot.mk_eq_mk_iff.mpr
      ⟨(entails_ici_toAbstractKrivineStructure_iff A S a b).mpr h₁,
        (entails_ici_toAbstractKrivineStructure_iff A S b a).mpr h₂⟩
  invFun := FiberQuot.lift (toAbstractKrivineStructure A S).separator
    (fun B ↦ FiberQuot.mk S (fun x ↦ sInf (B x).raw))
    fun B C ⟨h₁, h₂⟩ ↦ FiberQuot.mk_eq_mk_iff.mpr
      ⟨(entails_toAbstractKrivineStructure_iff A S B C).mp h₁,
        (entails_toAbstractKrivineStructure_iff A S C B).mp h₂⟩
  left_inv q := by
    obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S q
    simp only [FiberQuot.lift_mk, csInf_Ici]
  right_inv q := by
    obtain ⟨B, rfl⟩ := FiberQuot.mk_surjective (toAbstractKrivineStructure A S).separator q
    simp only [FiberQuot.lift_mk, FiberQuot.mk_eq_mk_iff,
      entails_toAbstractKrivineStructure_iff A S, csInf_Ici]
    exact ⟨Entails.refl _, Entails.refl _⟩
  map_rel_iff' {p q} := by
    obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S p
    obtain ⟨b, rfl⟩ := FiberQuot.mk_surjective S q
    simp only [Equiv.coe_fn_mk, FiberQuot.lift_mk, FiberQuot.mk_le_mk_iff,
      entails_ici_toAbstractKrivineStructure_iff A S]

/-- Forward action of `krivineFiberOrderIso` on a representative `FiberQuot.mk S a`. -/
@[simp, grind =]
theorem krivineFiberOrderIso_apply_mk {X : Type*} (a : X → A) :
    krivineFiberOrderIso A S X (FiberQuot.mk S a) =
      FiberQuot.mk (toAbstractKrivineStructure A S).separator (fun x ↦ ⟨Set.Ici (a x)⟩) := by
  change FiberQuot.lift S _ _ (FiberQuot.mk S a) = _
  rw [FiberQuot.lift_mk]

/-- Inverse action of `krivineFiberOrderIso` on a representative `FiberQuot.mk _ B`. -/
@[simp, grind =]
theorem krivineFiberOrderIso_symm_apply_mk {X : Type*}
    (B : X → (toAbstractKrivineStructure A S).FalsityVal) :
    (krivineFiberOrderIso A S X).symm
        (FiberQuot.mk (toAbstractKrivineStructure A S).separator B) =
      FiberQuot.mk S (fun x ↦ sInf (B x).raw) := by
  change FiberQuot.lift (toAbstractKrivineStructure A S).separator _ _ (FiberQuot.mk _ B) = _
  rw [FiberQuot.lift_mk]

/-- `krivineFiberOrderIso` commutes with reindexing homomorphisms along any `f : X → Y`. -/
theorem krivineFiberOrderIso_reindexHom {X Y : Type*} (f : X → Y) (q : FiberQuot S Y) :
    krivineFiberOrderIso A S X (FiberQuot.reindexHom S f q) =
      FiberQuot.reindexHom (toAbstractKrivineStructure A S).separator f
        (krivineFiberOrderIso A S Y q) := by
  obtain ⟨b, rfl⟩ := FiberQuot.mk_surjective S q
  simp only [FiberQuot.reindexHom_mk, krivineFiberOrderIso_apply_mk]
  rfl

/-- Inverse `krivineFiberOrderIso` commutes with reindexing homomorphisms along `f : X → Y`. -/
theorem krivineFiberOrderIso_symm_reindexHom {X Y : Type*} (f : X → Y)
    (q : FiberQuot (toAbstractKrivineStructure A S).separator Y) :
    (krivineFiberOrderIso A S X).symm
        (FiberQuot.reindexHom (toAbstractKrivineStructure A S).separator f q) =
      FiberQuot.reindexHom S f ((krivineFiberOrderIso A S Y).symm q) := by
  obtain ⟨B, rfl⟩ := FiberQuot.mk_surjective (toAbstractKrivineStructure A S).separator q
  simp only [FiberQuot.reindexHom_mk, krivineFiberOrderIso_symm_apply_mk]
  rfl

/-- Natural isomorphism of `HeytAlg`-valued `Set`-based triposes between the implicative tripos
`triposFunctor A S` of a classical implicative algebra and the Krivine tripos of
`toAbstractKrivineStructure A S`. -/
def triposIsoKrivineTripos :
    triposFunctor A S ≅ (toAbstractKrivineStructure A S).triposFunctor :=
  SetTripos.natIsoOfOrderIso (P := triposFunctor A S)
    (P' := (toAbstractKrivineStructure A S).triposFunctor)
    (fun X ↦ krivineFiberOrderIso A S X)
    (fun f q ↦ krivineFiberOrderIso_reindexHom A S f q)

/-- Forward component action of `triposIsoKrivineTripos`. -/
@[simp, grind =]
theorem triposIsoKrivineTripos_hom_app_apply (X : Type u) (p : FiberQuot S X) :
    (triposIsoKrivineTripos A S).hom.app (op X) p = krivineFiberOrderIso A S X p :=
  SetTripos.natIsoOfOrderIso_hom_app_apply (P := triposFunctor A S)
    (P' := (toAbstractKrivineStructure A S).triposFunctor)
    (fun Y ↦ krivineFiberOrderIso A S Y)
    (fun f q ↦ krivineFiberOrderIso_reindexHom A S f q) X p

/-- Inverse component action of `triposIsoKrivineTripos`. -/
@[simp, grind =]
theorem triposIsoKrivineTripos_inv_app_apply (X : Type u)
    (p : FiberQuot (toAbstractKrivineStructure A S).separator X) :
    (triposIsoKrivineTripos A S).inv.app (op X) p = (krivineFiberOrderIso A S X).symm p :=
  SetTripos.natIsoOfOrderIso_inv_app_apply (P := triposFunctor A S)
    (P' := (toAbstractKrivineStructure A S).triposFunctor)
    (fun Y ↦ krivineFiberOrderIso A S Y)
    (fun f q ↦ krivineFiberOrderIso_reindexHom A S f q) X p

/-- Natural isomorphism of `BoolAlg`-valued triposes between `boolTriposFunctor A S` and
`(toAbstractKrivineStructure A S).boolTriposFunctor`. -/
def boolTriposIsoKrivineBoolTripos :
    boolTriposFunctor A S ≅ (toAbstractKrivineStructure A S).boolTriposFunctor :=
  SetTripos.boolNatIsoOfHeytIso (P_B := boolTriposFunctor A S)
    (P_B' := (toAbstractKrivineStructure A S).boolTriposFunctor)
    (triposIsoKrivineTripos A S)

/-- Forward component action of `boolTriposIsoKrivineBoolTripos`. -/
@[simp, grind =]
theorem boolTriposIsoKrivineBoolTripos_hom_app_apply (X : Type u) (p : FiberQuot S X) :
    (boolTriposIsoKrivineBoolTripos A S).hom.app (op X) p = krivineFiberOrderIso A S X p :=
  (SetTripos.boolNatIsoOfHeytIso_hom_app_apply (P_B := boolTriposFunctor A S)
    (P_B' := (toAbstractKrivineStructure A S).boolTriposFunctor)
    (triposIsoKrivineTripos A S) (op X) p).trans (triposIsoKrivineTripos_hom_app_apply A S X p)

/-- Inverse component action of `boolTriposIsoKrivineBoolTripos`. -/
@[simp, grind =]
theorem boolTriposIsoKrivineBoolTripos_inv_app_apply (X : Type u)
    (p : FiberQuot (toAbstractKrivineStructure A S).separator X) :
    (boolTriposIsoKrivineBoolTripos A S).inv.app (op X) p =
      (krivineFiberOrderIso A S X).symm p :=
  (SetTripos.boolNatIsoOfHeytIso_inv_app_apply (P_B := boolTriposFunctor A S)
    (P_B' := (toAbstractKrivineStructure A S).boolTriposFunctor)
    (triposIsoKrivineTripos A S) (op X) p).trans (triposIsoKrivineTripos_inv_app_apply A S X p)

end Realization

end ImplicativeAlgebra

/-! ### Concrete Non-Vacuity Benchmark over `Bool` -/

namespace Krivine

namespace AbstractKrivineStructure

section BoolModel

attribute [local instance] Order.Frame.toImplicativeStructure
  Order.Frame.bool_isClassicalSeparator_singleton_top

/-- Canonical two-element abstract Krivine structure induced by the classical implicative algebra
`(Bool, {⊤})`. -/
noncomputable def boolModel : AbstractKrivineStructure.{0, 0} :=
  ImplicativeAlgebra.toAbstractKrivineStructure Bool {(⊤ : Bool)}

/-- The Krivine tripos fiber of `boolModel` over `PUnit` is nontrivial. -/
instance instNontrivialBoolModelTriposFunctorPUnit :
    Nontrivial (boolModel.triposFunctor.obj (op PUnit)) := by
  have hnt : Nontrivial (ImplicativeAlgebra.FiberQuot {(⊤ : Bool)} PUnit) :=
    Order.Frame.bool_nontrivial_fiberQuot_unit
  exact (ImplicativeAlgebra.krivineFiberOrderIso Bool {(⊤ : Bool)} PUnit).toEquiv.symm.nontrivial

/-- Nontriviality of the Krivine tripos fiber of `boolModel` over `PUnit`. -/
theorem boolModel_nontrivial_triposFunctor_punit :
    Nontrivial (boolModel.triposFunctor.obj (op PUnit)) :=
  inferInstance

end BoolModel

end AbstractKrivineStructure

end Krivine
