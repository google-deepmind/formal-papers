module

public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.Algebra.Group.Basic

import Mathlib.Tactic.FinCases

/-!
# Frayne's Theorem, Existentially Closed Substructures, and Group Ultrapowers

This module formalizes Frayne's ultrapower embedding theorem for elementarily equivalent
first-order structures, develops single-sorted existentially closed substructures and embeddings,
equips group ultrapowers with their canonical group structure and direct-product isomorphism, and
develops existentially closed subgroups in the first-order language of groups together with
nontrivial positive and negative witnesses.

## Main declarations

- `FirstOrder.Language.ElementarilyEquivalent.exists_ultrapower_elementaryEmbedding`,
  `FirstOrder.Language.elementarilyEquivalent_iff_exists_ultrapower_elementaryEmbedding`:
  Frayne's theorem characterizing $M \equiv_L N$ via $M \hookrightarrow_{\equiv} N^{\mathcal{U}}$.
- `FirstOrder.Language.BoundedFormula.IsExistential.isExistential_exs`,
  `FirstOrder.Language.BoundedFormula.IsExistential.exists_isQF_exs`,
  `FirstOrder.Language.BoundedFormula.isExistential_iff_exists_isQF_exs`: quantifier-free matrix
  normal form for existential formulas.
- `FirstOrder.Language.Substructure.IsExistentiallyClosed` (with `_def`, `_iff`, `_iff_exists_qf`,
  `_iff_sentence`, `realize_formula_iff`, `_top`, `_iff_subtype`),
  `FirstOrder.Language.ElementarySubstructure.isExistentiallyClosed`,
  `FirstOrder.Language.Embedding.IsExistentiallyClosed` (with `_def`, `_iff`, `_iff_exists_qf`,
  `_iff_range`, `comp`, `of_comp`), `FirstOrder.Language.ElementaryEmbedding.elemRange`,
  `FirstOrder.Language.ElementaryEmbedding.isExistentiallyClosed`,
  `FirstOrder.Language.ElementaryEmbedding.isExistentiallyClosed_range`: existentially closed
  substructures and embeddings.
- `TauCeti.Group.instGroupUltrapower`, `TauCeti.Group.ultraproduct_structure_eq_structureOfGroup`,
  `TauCeti.Group.ultrapowerElementaryEmbedding`, `TauCeti.Group.ultrapowerProdMulEquiv`: group
  ultrapowers and $(G \times H)^{\mathcal{U}} \simeq G^{\mathcal{U}} \times H^{\mathcal{U}}$.
- `TauCeti.Group.substructureOfSubgroup`, `TauCeti.Group.substructureOfSubgroupEquiv`,
  `TauCeti.Group.subgroupOfSubstructure`, `TauCeti.Group.monoidHomOfGroupLanguageHom`,
  `Subgroup.IsExistentiallyClosed` (with `_def`, `_iff`, `_iff_exists_qf`, `_top`,
  `_of_elementaryEmbedding`), `TauCeti.Group.isExistentiallyClosed_of_elementaryEmbedding`,
  `TauCeti.Group.isExistentiallyClosed_range_of_elementaryEmbedding`: existentially closed
  subgroups and group-language elementary embeddings.
- `TauCeti.Group.isExistentiallyClosed_top_multiplicative_int`,
  `TauCeti.Group.isExistentiallyClosed_range_ultrapower_multiplicative_int`,
  `TauCeti.Group.isExistentiallyClosed_ultrapower_elementaryRange_multiplicative_int`,
  `TauCeti.Group.not_isExistentiallyClosed_evenSubgroup_multiplicative_int`,
  `TauCeti.Group.exists_nontrivial_isExistentiallyClosed_subgroup`,
  `TauCeti.Group.exists_nontrivial_not_isExistentiallyClosed_subgroup`,
  `FirstOrder.Language.Substructure.exists_nontrivial_isExistentiallyClosed`,
  `FirstOrder.Language.Substructure.exists_nontrivial_not_isExistentiallyClosed`: nontrivial
  positive and negative witnesses on `Multiplicative ℤ` and its ultrapowers.

## References

* Isaac Goldbring, *A non-uniformly inner amenable group*, arXiv:2311.15409 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language

section FrayneTheorem

namespace FirstOrder.Language

universe u v w₁ w₂

/-- **Frayne's Theorem**: If two $L$-structures $M$ and $N$ are elementarily equivalent, then
there exist an index type $I : \mathrm{Type}\,(\max\,u\,v\,w_1)$ and an ultrafilter $\mathcal{U}$
on $I$ such that $M$ embeds elementarily into the ultrapower $N^{\mathcal{U}}$. -/
theorem ElementarilyEquivalent.exists_ultrapower_elementaryEmbedding
    {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (hMN : M ≅[L] N) :
    ∃ (I : Type (max u v w₁)) (U : Ultrafilter I), Nonempty (M ↪ₑ[L] Ultrapower U N) := by
  classical
  rcases isEmpty_or_nonempty M with hE | hNE
  · let U₀ : Ultrafilter PUnit.{max u v w₁ + 1} := pure PUnit.unit
    refine ⟨PUnit.{max u v w₁ + 1}, U₀, ⟨{
      toFun := isEmptyElim
      map_formula' := fun {n} φ x ↦ ?_ }⟩⟩
    cases n with
    | zero =>
      let σ : L.Sentence := φ.relabel fun i : Fin 0 ↦ i.elim0
      have hU : φ.Realize ((isEmptyElim : M → Ultrapower U₀ N) ∘ x) ↔ Ultrapower U₀ N ⊨ σ := by
        rw [Sentence.Realize, Formula.realize_relabel]
        exact Iff.of_eq (congrArg φ.Realize (Subsingleton.elim _ _))
      have hM : φ.Realize x ↔ M ⊨ σ := by
        rw [Sentence.Realize, Formula.realize_relabel]
        exact Iff.of_eq (congrArg φ.Realize (Subsingleton.elim _ _))
      rw [hU, hM, Ultrapower.sentence_realize_iff, hMN.realize_sentence]
    | succ k => exact isEmptyElim (x 0)
  · have hNE_N : Nonempty N := hMN.nonempty
    let I : Type (max u v w₁) := {Φ : Finset (L[[M]].Sentence) // ∀ φ ∈ Φ, M ⊨ φ}
    have hN : ∀ Φ : I, ∃ v : M → N, ∀ φ ∈ Φ.val, (Formula.equivSentence.symm φ).Realize v := by
      intro Φ
      let ψ : L.Formula M := Formula.iInf fun φ : Φ.val ↦ Formula.equivSentence.symm φ.val
      have hψM : ψ.Realize (id : M → M) := by
        rw [Formula.realize_iInf]
        exact fun ⟨φ, hφ⟩ ↦ (Formula.realize_equivSentence_symm M φ id).mpr (Φ.property φ hφ)
      have hExM : ψ.exClosure.Realize M :=
        (Formula.exists_realize_equivSentence_iff_realize_exClosure (M := M) (φ := ψ)).mp
          ⟨id, (Formula.realize_equivSentence_symm M (Formula.equivSentence ψ) id).mp
            (by simpa using hψM)⟩
      obtain ⟨v, hv⟩ :=
        (Formula.exists_realize_equivSentence_iff_realize_exClosure (M := N) (φ := ψ)).mpr
          ((hMN.realize_sentence ψ.exClosure).mp hExM)
      have hψN : ψ.Realize v := by
        simpa using (Formula.realize_equivSentence_symm N (Formula.equivSentence ψ) v).mpr hv
      rw [Formula.realize_iInf] at hψN
      exact ⟨v, fun φ hφ ↦ hψN ⟨φ, hφ⟩⟩
    let c : I → M → N := fun Φ ↦ Classical.choose (hN Φ)
    have hc : ∀ (Φ : I) (φ : L[[M]].Sentence), φ ∈ Φ.val →
        (Formula.equivSentence.symm φ).Realize (c Φ) :=
      fun Φ ↦ Classical.choose_spec (hN Φ)
    let T : Type (max u v w₁) := {σ : L[[M]].Sentence // M ⊨ σ}
    let B : T → Set I := fun σ ↦ {Φ : I | σ.val ∈ Φ.val}
    have hFIP : Ultrafilter.HasFiniteIntersectionProperty (Set.range B) := by
      refine Ultrafilter.hasFiniteIntersectionProperty_range fun s ↦ ?_
      refine ⟨⟨s.image Subtype.val, fun φ hφ ↦ ?_⟩, ?_⟩
      · obtain ⟨⟨_, hσ⟩, _, rfl⟩ := Finset.mem_image.mp hφ
        exact hσ
      · simp only [Set.mem_iInter, B, Set.mem_ofPred_eq]
        exact fun σ hσ ↦ Finset.mem_image_of_mem Subtype.val hσ
    obtain ⟨U, hU⟩ := hFIP.exists_ultrafilter
    have hmemU : ∀ σ : L[[M]].Sentence, M ⊨ σ → {Φ : I | σ ∈ Φ.val} ∈ U := fun σ hσ ↦
      hU _ ⟨⟨σ, hσ⟩, rfl⟩
    refine ⟨I, U, ⟨{
      toFun := fun m ↦ (fun Φ : I ↦ c Φ m : Ultrapower U N)
      map_formula' := fun {n} φ x ↦ ?_ }⟩⟩
    change φ.Realize (fun i : Fin n ↦ (fun Φ : I ↦ c Φ (x i) : Ultrapower U N)) ↔ φ.Realize x
    rw [Ultraproduct.realize_formula_cast φ (fun i Φ ↦ c Φ (x i))]
    let σ : L[[M]].Sentence := Formula.equivSentence (φ.relabel x)
    have hσM : M ⊨ σ ↔ φ.Realize x := by
      rw [← Formula.realize_equivSentence_symm M σ id]
      simp [σ]
    have hσN : ∀ Φ : I, (Formula.equivSentence.symm σ).Realize (c Φ) ↔
        φ.Realize (fun i ↦ c Φ (x i)) := fun Φ ↦ by simp [σ, Function.comp_def]
    constructor
    · intro hEv
      by_contra hx
      have hnotM : M ⊨ σ.not := (Sentence.realize_not (M := M) (φ := σ)).mpr (mt hσM.mp hx)
      have hEvNot : ∀ᶠ Φ : I in U, ¬ φ.Realize (fun i ↦ c Φ (x i)) := by
        filter_upwards [hmemU σ.not hnotM] with Φ hΦ
        have h1 := hc Φ σ.not hΦ
        rw [show Formula.equivSentence.symm σ.not = (Formula.equivSentence.symm σ).not from rfl,
          Formula.realize_not, hσN Φ] at h1
        exact h1
      exact (U.eventually_not.mp hEvNot) hEv
    · intro hx
      filter_upwards [hmemU σ (hσM.mpr hx)] with Φ hΦ
      exact (hσN Φ).mp (hc Φ σ hΦ)

/-- **Frayne's Theorem (Equivalence Form)**: Two $L$-structures $M$ and $N$ are elementarily
equivalent if and only if $M$ embeds elementarily into some ultrapower $N^{\mathcal{U}}$ over an
index type $I : \mathrm{Type}\,(\max\,u\,v\,w_1)$. -/
theorem elementarilyEquivalent_iff_exists_ultrapower_elementaryEmbedding
    {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] :
    (M ≅[L] N) ↔
      ∃ (I : Type (max u v w₁)) (U : Ultrafilter I), Nonempty (M ↪ₑ[L] Ultrapower U N) := by
  refine ⟨ElementarilyEquivalent.exists_ultrapower_elementaryEmbedding, ?_⟩
  rintro ⟨_, U, ⟨f⟩⟩
  exact f.elementarilyEquivalent.trans (Ultrapower.elementarilyEquivalent L N U).symm

end FirstOrder.Language

end FrayneTheorem

section ExistentiallyClosedSubstructures

namespace FirstOrder.Language

variable {L : Language}

namespace BoundedFormula

private lemma isAtomic_mapTermRel {L' : Language} {α β : Type*} {n : ℕ}
    {ft : ∀ m, L.Term (α ⊕ Fin m) → L'.Term (β ⊕ Fin m)}
    {fr : ∀ m, L.Relations m → L'.Relations m} {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    (φ.mapTermRel ft fr fun _ ↦ id).IsAtomic := by
  cases h <;> constructor

private lemma isQF_mapTermRel {L' : Language} {α β : Type*} {n : ℕ}
    {ft : ∀ m, L.Term (α ⊕ Fin m) → L'.Term (β ⊕ Fin m)}
    {fr : ∀ m, L.Relations m → L'.Relations m} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    (φ.mapTermRel ft fr fun _ ↦ id).IsQF := by
  induction h with
  | falsum => exact IsQF.falsum
  | of_isAtomic hA => exact (isAtomic_mapTermRel hA).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isAtomic_restrictFreeVar {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsAtomic) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsAtomic := by
  cases h <;> constructor

private lemma isQF_restrictFreeVar {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact IsQF.falsum
  | of_isAtomic hA => exact (isAtomic_restrictFreeVar hA f).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

/-- Existentially quantifying over all bound variables of an existential bounded formula yields an
existential formula. -/
theorem IsExistential.isExistential_exs {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsExistential → φ.exs.IsExistential
  | 0, _, h => h
  | n + 1, _, h => IsExistential.isExistential_exs (n := n) h.ex

/-- Closing all bound variables of an existential bounded formula with existential quantifiers
yields `ψ.exs` for some quantifier-free bounded formula `ψ`. -/
theorem IsExistential.exists_isQF_exs {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsExistential) :
    ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧ φ.exs = ψ.exs := by
  induction h with
  | of_isQF hqf => exact ⟨_, _, hqf, rfl⟩
  | ex _ ih => exact ih

/-- A bounded formula with zero bound-variable slots is existential if and only if it equals
`ψ.exs` for some quantifier-free bounded formula `ψ` in finitely many bound variables. -/
theorem isExistential_iff_exists_isQF_exs {α : Type*} {φ : L.BoundedFormula α 0} :
    φ.IsExistential ↔ ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧ φ = ψ.exs := by
  refine ⟨fun h ↦ h.exists_isQF_exs, ?_⟩
  rintro ⟨_, _, hψ, rfl⟩
  exact hψ.isExistential.isExistential_exs

end BoundedFormula

variable {M N P : Type*} [L.Structure M] [L.Structure N] [L.Structure P]

namespace Substructure

/-- A substructure `S` of an $L$-structure `M` is *existentially closed* in `M` if every
existential $L$-formula with parameters from `S` that holds in `M` already holds in `S`. -/
def IsExistentiallyClosed (S : L.Substructure M) : Prop :=
  ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0), φ.IsExistential →
    ∀ (v : Fin k → S), φ.Realize (S.subtype ∘ v) default → φ.Realize v default

/-- Definitional unfolding of `FirstOrder.Language.Substructure.IsExistentiallyClosed`. -/
theorem isExistentiallyClosed_def (S : L.Substructure M) :
    S.IsExistentiallyClosed ↔
      ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0), φ.IsExistential →
        ∀ (v : Fin k → S), φ.Realize (S.subtype ∘ v) default → φ.Realize v default :=
  Iff.rfl

/-- A substructure `S` is existentially closed in `M` if and only if every existential formula with
parameters in `S` holds in `M` iff it holds in `S`. -/
theorem isExistentiallyClosed_iff (S : L.Substructure M) :
    S.IsExistentiallyClosed ↔
      ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0), φ.IsExistential →
        ∀ (v : Fin k → S), φ.Realize (S.subtype ∘ v) default ↔ φ.Realize v default := by
  refine ⟨fun hS k φ hφ v ↦ ⟨hS φ hφ v, fun hv ↦ ?_⟩, fun h k φ hφ v hv ↦ (h φ hφ v).mp hv⟩
  have hfwd := hφ.realize_embedding S.subtype (v := v) (xs := default) hv
  rwa [Unique.eq_default (S.subtype ∘ default)] at hfwd

/-- A substructure `S` is existentially closed in `M` if and only if every quantifier-free
bounded formula with parameters in `S` that has a witness tuple in `M` already has a witness tuple
in `S`. -/
theorem isExistentiallyClosed_iff_exists_qf (S : L.Substructure M) :
    S.IsExistentiallyClosed ↔
      ∀ {k m : ℕ} (ψ : L.BoundedFormula (Fin k) m), ψ.IsQF →
        ∀ (v : Fin k → S), (∃ xs : Fin m → M, ψ.Realize (S.subtype ∘ v) xs) →
          ∃ xs : Fin m → S, ψ.Realize v xs := by
  constructor
  · intro hS k m ψ hψ v hM
    have h1 : BoundedFormula.Realize ψ.exs (S.subtype ∘ v) default :=
      BoundedFormula.realize_exs.mpr hM
    exact BoundedFormula.realize_exs.mp (hS ψ.exs hψ.isExistential.isExistential_exs v h1)
  · intro h k φ hφ v hM
    obtain ⟨_, ψ, hψ, rfl⟩ := BoundedFormula.isExistential_iff_exists_isQF_exs.mp hφ
    exact BoundedFormula.realize_exs.mpr (h ψ hψ v (BoundedFormula.realize_exs.mp hM))

private lemma realize_constantsVarsEquiv_relabel {S : L.Substructure M} {A : Type*}
    [L.Structure A] [L[[(S : Set M)]].Structure A]
    [(L.lhomWithConstants (S : Set M)).IsExpansionOn A]
    {m : ℕ} (ψ : L[[(S : Set M)]].BoundedFormula Empty m) (xs : Fin m → A) :
    ψ.Realize default xs ↔
      (BoundedFormula.relabelEquiv (_root_.Equiv.sumEmpty (S : Set M) Empty)
        (BoundedFormula.constantsVarsEquiv ψ)).Realize
        (fun a : (S : Set M) ↦ (L.con a : A)) xs := by
  rw [← BoundedFormula.realize_constantsVarsEquiv (α := (S : Set M)) (M := A),
    BoundedFormula.realize_relabelEquiv]
  refine Iff.of_eq (congrArg (fun f ↦ (BoundedFormula.constantsVarsEquiv ψ).Realize f xs) ?_)
  funext x
  rcases x with a | a
  · rfl
  · exact a.elim

private lemma realize_constantsVarsEquiv_symm_relabel {S : L.Substructure M} {A : Type*}
    [L.Structure A] [L[[(S : Set M)]].Structure A]
    [(L.lhomWithConstants (S : Set M)).IsExpansionOn A]
    {k m : ℕ} (ψ : L.BoundedFormula (Fin k) m) (v : Fin k → S) (ys : Fin m → A) :
    (BoundedFormula.constantsVarsEquiv.symm
        ((BoundedFormula.relabel (n := 0) (fun i ↦ Sum.inl (Sum.inl (v i))) ψ).castLE
          (Nat.zero_add m).le)).Realize (default : Empty → A) ys ↔
      ψ.Realize (fun i ↦ (L.con (v i : (S : Set M)) : A)) ys := by
  rw [← BoundedFormula.realize_constantsVarsEquiv (α := (S : Set M)) (M := A),
    _root_.Equiv.apply_symm_apply, BoundedFormula.realize_castLE_of_eq (Nat.zero_add m),
    BoundedFormula.realize_relabel]
  refine Iff.of_eq (congr (congrArg ψ.Realize (funext fun _ ↦ rfl)) (funext fun _ ↦ by simp))

/-- A substructure `S` is existentially closed in `M` if and only if every existential
`L[[S]]`-sentence (with constants interpreted by the inclusion `S ↪ M`) satisfied by `M` is
satisfied by `S`. -/
theorem isExistentiallyClosed_iff_sentence (S : L.Substructure M) :
    S.IsExistentiallyClosed ↔
      ∀ (σ : L[[(S : Set M)]].Sentence), σ.IsExistential → (M ⊨ σ) → (S ⊨ σ) := by
  rw [isExistentiallyClosed_iff_exists_qf]
  constructor
  · intro hS σ hσ hM
    classical
    obtain ⟨m, ψ, hψ, rfl⟩ := BoundedFormula.isExistential_iff_exists_isQF_exs.mp hσ
    let ψ₁ : L.BoundedFormula (S : Set M) m :=
      BoundedFormula.relabelEquiv (_root_.Equiv.sumEmpty (S : Set M) Empty)
        (BoundedFormula.constantsVarsEquiv ψ)
    have hψ₁_qf : ψ₁.IsQF := BoundedFormula.isQF_mapTermRel (BoundedFormula.isQF_mapTermRel hψ)
    let e := Fintype.equivFin ψ₁.freeVarFinset
    let ψ₂ := ψ₁.restrictFreeVar e
    let v : Fin (Fintype.card ψ₁.freeVarFinset) → S := fun i ↦ (e.symm i).val
    rw [Sentence.Realize, BoundedFormula.realize_exs] at hM ⊢
    obtain ⟨xs, hxs⟩ := hM
    have hxs' : ψ₂.Realize (S.subtype ∘ v) xs :=
      (BoundedFormula.realize_restrictFreeVar (v := S.subtype ∘ v) (v' := S.subtype)
        (fun a ↦ by simp [v])).mpr ((realize_constantsVarsEquiv_relabel ψ xs).mp hxs)
    obtain ⟨ys, hys⟩ := hS ψ₂ (BoundedFormula.isQF_restrictFreeVar hψ₁_qf e) v ⟨xs, hxs'⟩
    exact ⟨ys, (realize_constantsVarsEquiv_relabel ψ ys).mpr
      ((BoundedFormula.realize_restrictFreeVar (v := v) (v' := id)
        (fun a ↦ by simp [v])).mp hys)⟩
  · intro hS k m ψ hψ v ⟨xs, hxs⟩
    let ψ₂ : L[[(S : Set M)]].BoundedFormula Empty m :=
      BoundedFormula.constantsVarsEquiv.symm
        ((BoundedFormula.relabel (n := 0) (fun i ↦ Sum.inl (Sum.inl (v i))) ψ).castLE
          (Nat.zero_add m).le)
    have hψ₂_qf : ψ₂.IsQF := BoundedFormula.isQF_mapTermRel ((hψ.relabel _).castLE)
    have hM_sent : M ⊨ ψ₂.exs := by
      rw [Sentence.Realize, BoundedFormula.realize_exs]
      exact ⟨xs, (realize_constantsVarsEquiv_symm_relabel ψ v xs).mpr hxs⟩
    have hS_sent : S ⊨ ψ₂.exs := hS ψ₂.exs hψ₂_qf.isExistential.isExistential_exs hM_sent
    rw [Sentence.Realize, BoundedFormula.realize_exs] at hS_sent
    obtain ⟨ys, hys⟩ := hS_sent
    exact ⟨ys, (realize_constantsVarsEquiv_symm_relabel ψ v ys).mp hys⟩

/-- In an existentially closed substructure `S`, every existential formula with arbitrary free
variable type `α` and parameters `v : α → S` holds in `M` if and only if it holds in `S`. -/
theorem IsExistentiallyClosed.realize_formula_iff {S : L.Substructure M}
    (hS : S.IsExistentiallyClosed) {α : Type*} {φ : L.Formula α} (hφ : φ.IsExistential)
    (v : α → S) :
    φ.Realize (S.subtype ∘ v) ↔ φ.Realize v := by
  constructor
  · intro hM
    obtain ⟨m, ψ, hψ, rfl⟩ := BoundedFormula.isExistential_iff_exists_isQF_exs.mp hφ
    obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp hM
    classical
    let e := Fintype.equivFin ψ.freeVarFinset
    let ψ' := ψ.restrictFreeVar e
    let v' : Fin (Fintype.card ψ.freeVarFinset) → S := fun i ↦ v (e.symm i).val
    have hxs' : ψ'.Realize (S.subtype ∘ v') xs :=
      (BoundedFormula.realize_restrictFreeVar (v := S.subtype ∘ v') (v' := S.subtype ∘ v)
        (fun a ↦ by simp [v'])).mpr hxs
    obtain ⟨ys, hys⟩ := (isExistentiallyClosed_iff_exists_qf S).mp hS ψ'
      (BoundedFormula.isQF_restrictFreeVar hψ e) v' ⟨xs, hxs'⟩
    exact BoundedFormula.realize_exs.mpr ⟨ys,
      (BoundedFormula.realize_restrictFreeVar (v := v') (v' := v)
        (fun a ↦ by simp [v'])).mp hys⟩
  · intro hS_real
    have hfwd := hφ.realize_embedding S.subtype (v := v) (xs := default) hS_real
    rwa [Unique.eq_default (S.subtype ∘ default)] at hfwd

/-- The top substructure `⊤ : L.Substructure M` is existentially closed in `M`. -/
@[simp]
theorem isExistentiallyClosed_top : (⊤ : L.Substructure M).IsExistentiallyClosed :=
  fun _ _ _ hM ↦ Substructure.realize_formula_top.mpr hM

end Substructure

namespace ElementarySubstructure

/-- Every elementary substructure is existentially closed. -/
theorem isExistentiallyClosed (S : L.ElementarySubstructure M) :
    S.toSubstructure.IsExistentiallyClosed :=
  fun φ _ v hM ↦ (S.isElementary φ v).mp hM

end ElementarySubstructure

namespace Embedding

/-- A first-order embedding `f : M ↪[L] N` is *existentially closed* if every existential formula
with parameters from `M` that holds along `f` in `N` already holds in `M`. -/
def IsExistentiallyClosed (f : M ↪[L] N) : Prop :=
  ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0), φ.IsExistential →
    ∀ (v : Fin k → M), φ.Realize (f ∘ v) default → φ.Realize v default

/-- Definitional unfolding of `FirstOrder.Language.Embedding.IsExistentiallyClosed`. -/
theorem isExistentiallyClosed_def (f : M ↪[L] N) :
    f.IsExistentiallyClosed ↔
      ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0), φ.IsExistential →
        ∀ (v : Fin k → M), φ.Realize (f ∘ v) default → φ.Realize v default :=
  Iff.rfl

/-- An embedding `f : M ↪[L] N` is existentially closed if and only if it preserves and reflects
all existential formulas with parameters in `M`. -/
theorem isExistentiallyClosed_iff (f : M ↪[L] N) :
    f.IsExistentiallyClosed ↔
      ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0), φ.IsExistential →
        ∀ (v : Fin k → M), φ.Realize (f ∘ v) default ↔ φ.Realize v default := by
  refine ⟨fun hf k φ hφ v ↦ ⟨hf φ hφ v, fun hv ↦ ?_⟩, fun h k φ hφ v hv ↦ (h φ hφ v).mp hv⟩
  have hfwd := hφ.realize_embedding f (v := v) (xs := default) hv
  rwa [Unique.eq_default (f ∘ default)] at hfwd

/-- An embedding `f : M ↪[L] N` is existentially closed if and only if every quantifier-free
bounded formula with parameters from `M` that is witnessed in `N` along `f` is already witnessed
in `M`. -/
theorem isExistentiallyClosed_iff_exists_qf (f : M ↪[L] N) :
    f.IsExistentiallyClosed ↔
      ∀ {k m : ℕ} (ψ : L.BoundedFormula (Fin k) m), ψ.IsQF →
        ∀ (v : Fin k → M), (∃ xs : Fin m → N, ψ.Realize (f ∘ v) xs) →
          ∃ xs : Fin m → M, ψ.Realize v xs := by
  constructor
  · intro hf k m ψ hψ v hN
    exact BoundedFormula.realize_exs.mp
      (hf ψ.exs hψ.isExistential.isExistential_exs v (BoundedFormula.realize_exs.mpr hN))
  · intro h k φ hφ v hN
    obtain ⟨_, ψ, hψ, rfl⟩ := BoundedFormula.isExistential_iff_exists_isQF_exs.mp hφ
    exact BoundedFormula.realize_exs.mpr (h ψ hψ v (BoundedFormula.realize_exs.mp hN))

/-- An embedding `f : M ↪[L] N` is existentially closed if and only if its range substructure
`f.toHom.range` is existentially closed in `N`. -/
theorem isExistentiallyClosed_iff_range (f : M ↪[L] N) :
    f.IsExistentiallyClosed ↔ f.toHom.range.IsExistentiallyClosed := by
  constructor
  · intro hf k φ hφ v hN
    let e := f.equivRange
    have hcomp : f ∘ (e.symm ∘ v) = f.toHom.range.subtype ∘ v := by
      funext i
      change f (e.symm (v i)) = (v i : N)
      rw [← Embedding.equivRange_apply f (e.symm (v i)), e.apply_symm_apply]
    have hR := (StrongHomClass.realize_formula e φ (v := e.symm ∘ v)).mpr
      (hf φ hφ (e.symm ∘ v) (hcomp.symm ▸ hN))
    simpa [Formula.Realize, Function.comp_def, e.apply_symm_apply] using hR
  · intro hR k φ hφ v hN
    let e := f.equivRange
    have hcomp : f.toHom.range.subtype ∘ (e ∘ v) = f ∘ v :=
      funext fun i ↦ Embedding.equivRange_apply f (v i)
    exact (StrongHomClass.realize_formula e φ (v := v)).mp (hR φ hφ (e ∘ v) (hcomp ▸ hN))

/-- The composition of existentially closed embeddings is existentially closed. -/
theorem IsExistentiallyClosed.comp {g : N ↪[L] P} {f : M ↪[L] N}
    (hg : g.IsExistentiallyClosed) (hf : f.IsExistentiallyClosed) :
    (g.comp f).IsExistentiallyClosed :=
  fun φ hφ v hP ↦ hf φ hφ v (hg φ hφ (f ∘ v) (by simpa [Function.comp_def] using hP))

/-- Left cancellation: if `g.comp f` is existentially closed, then `f` is existentially closed. -/
theorem IsExistentiallyClosed.of_comp {g : N ↪[L] P} {f : M ↪[L] N}
    (hgf : (g.comp f).IsExistentiallyClosed) :
    f.IsExistentiallyClosed := by
  intro k φ hφ v hN
  have hP := hφ.realize_embedding g (v := f ∘ v) (xs := default) hN
  rw [Unique.eq_default (g ∘ default)] at hP
  exact hgf φ hφ v (by simpa [Function.comp_def] using hP)

end Embedding

namespace Substructure

/-- A substructure `S` is existentially closed in `M` if and only if its canonical inclusion
embedding `S.subtype` is existentially closed. -/
theorem isExistentiallyClosed_iff_subtype (S : L.Substructure M) :
    S.IsExistentiallyClosed ↔ S.subtype.IsExistentiallyClosed :=
  Iff.rfl

end Substructure

namespace ElementaryEmbedding

/-- The range of an elementary embedding `f : M ↪ₑ[L] N` as an elementary substructure of `N`. -/
noncomputable def elemRange (f : M ↪ₑ[L] N) : L.ElementarySubstructure N where
  toSubstructure := f.toHom.range
  isElementary' {n} φ v := by
    let e : M ≃[L] f.toHom.range := f.toEmbedding.equivRange
    have hcomp : f ∘ (e.symm ∘ v) = ((↑) : f.toHom.range → N) ∘ v := by
      funext i
      change f.toEmbedding (e.symm (v i)) = (v i : N)
      rw [← Embedding.equivRange_apply f.toEmbedding (e.symm (v i))]
      exact congrArg Subtype.val (e.apply_symm_apply (v i))
    rw [← hcomp, f.map_formula φ (e.symm ∘ v), ← StrongHomClass.realize_formula e φ]
    refine Iff.of_eq (congrArg φ.Realize (funext fun i ↦ ?_))
    exact e.apply_symm_apply (v i)

@[simp]
theorem toSubstructure_range (f : M ↪ₑ[L] N) : f.elemRange.toSubstructure = f.toHom.range := rfl

/-- Every elementary embedding is existentially closed. -/
theorem isExistentiallyClosed (f : M ↪ₑ[L] N) :
    f.toEmbedding.IsExistentiallyClosed :=
  fun φ _ v hN ↦ (f.map_formula φ v).mp hN

/-- The range substructure of every elementary embedding is existentially closed. -/
theorem isExistentiallyClosed_range (f : M ↪ₑ[L] N) :
    f.toHom.range.IsExistentiallyClosed :=
  f.elemRange.isExistentiallyClosed

end ElementaryEmbedding

end FirstOrder.Language

end ExistentiallyClosedSubstructures

section GroupUltrapowersAndSubgroups

namespace TauCeti.Group

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section GroupUltrapower

variable {I : Type*} (U : Ultrafilter I) (G H : Type*) [Group G] [Group H]

/-- Canonical coordinatewise group structure on the ultrapower `Ultrapower U G`, inherited from
its definitional identification with the filter-germ space `Filter.Germ (U : Filter I) G`. -/
instance instGroupUltrapower : Group (Ultrapower U G) :=
  inferInstanceAs (Group (Filter.Germ (U : Filter I) G))

variable {U G H}

@[simp]
theorem ultrapower_one_eq_const : (1 : Ultrapower U G) = Ultrapower.const U (1 : G) := rfl

@[simp]
theorem ultrapower_germEquiv_mul (x y : Ultrapower U G) :
    Ultrapower.germEquiv G U (x * y) = Ultrapower.germEquiv G U x * Ultrapower.germEquiv G U y :=
  rfl

@[simp]
theorem ultrapower_germEquiv_inv (x : Ultrapower U G) :
    Ultrapower.germEquiv G U x⁻¹ = (Ultrapower.germEquiv G U x)⁻¹ := rfl

@[simp]
theorem ultrapower_const_mul (x y : G) :
    Ultrapower.const U x * Ultrapower.const U y = Ultrapower.const U (x * y) := rfl

@[simp]
theorem ultrapower_const_inv (x : G) : (Ultrapower.const U x)⁻¹ = Ultrapower.const U x⁻¹ := rfl

variable (U G H)

/-- The ultraproduct `Language.group.Structure` on `Ultrapower U G` (induced from
`TauCeti.Group.structureOfGroup G`) coincides with `TauCeti.Group.structureOfGroup` for the
canonical group instance `instGroupUltrapower`. -/
theorem ultraproduct_structure_eq_structureOfGroup :
    @Ultraproduct.structure I (fun _ ↦ G) U Language.group (fun _ ↦ structureOfGroup G) =
      structureOfGroup (Ultrapower U G) := by
  let _ : Language.group.Structure G := structureOfGroup G
  apply Language.Structure.ext
  · funext n F xs
    refine Quotient.induction_on_pi xs fun f ↦ ?_
    have hcast :
        @funMap Language.group (Ultrapower U G)
            (@Ultraproduct.structure I (fun _ ↦ G) U Language.group (fun _ ↦ structureOfGroup G))
            n F (fun i ↦ (f i : Ultrapower U G)) =
          (fun a ↦ @funMap Language.group G (structureOfGroup G) n F (fun i ↦ f i a) :
            Ultrapower U G) :=
      Ultraproduct.funMap_cast (u := U) (M := fun _ ↦ G) F f
    cases F with
    | one =>
      change @funMap Language.group (Ultrapower U G) _ 0 oneFunc
          (fun i ↦ (f i : Ultrapower U G)) = _
      rw [hcast, show (fun a : I ↦ @funMap Language.group G (structureOfGroup G) 0 oneFunc _) =
        fun _ ↦ (1 : G) from funext fun _ ↦ funMap_one _]
      exact (@funMap_one (Ultrapower U G) _ _ _ (fun i ↦ (f i : Ultrapower U G))).symm
    | inv =>
      change @funMap Language.group (Ultrapower U G) _ 1 invFunc
          (fun i ↦ (f i : Ultrapower U G)) = _
      rw [hcast, show (fun a : I ↦ @funMap Language.group G (structureOfGroup G) 1 invFunc _) =
        fun a ↦ (f 0 a)⁻¹ from funext fun _ ↦ funMap_inv _]
      exact (@funMap_inv (Ultrapower U G) _ _ _ (fun i ↦ (f i : Ultrapower U G))).symm
    | mul =>
      change @funMap Language.group (Ultrapower U G) _ 2 mulFunc
          (fun i ↦ (f i : Ultrapower U G)) = _
      rw [hcast, show (fun a : I ↦ @funMap Language.group G (structureOfGroup G) 2 mulFunc _) =
        fun a ↦ f 0 a * f 1 a from funext fun _ ↦ funMap_mul _]
      exact (@funMap_mul (Ultrapower U G) _ _ _ (fun i ↦ (f i : Ultrapower U G))).symm
  · funext n r xs
    cases r

/-- The canonical diagonal elementary embedding `G ↪ₑ[Language.group] Ultrapower U G`, where both
domain and codomain carry `TauCeti.Group.structureOfGroup`. -/
def ultrapowerElementaryEmbedding :
    @Language.ElementaryEmbedding Language.group G (Ultrapower U G)
      (structureOfGroup G) (structureOfGroup (Ultrapower U G)) :=
  @Language.ElementaryEmbedding.mk Language.group G (Ultrapower U G)
    (structureOfGroup G) (structureOfGroup (Ultrapower U G))
    (Ultrapower.const U) fun {n} φ x ↦ by
      have h := @Ultrapower.formula_realize_const Language.group I G (structureOfGroup G) U _ φ x
      rwa [ultraproduct_structure_eq_structureOfGroup U G] at h

@[simp, grind =]
theorem ultrapowerElementaryEmbedding_apply (x : G) :
    ultrapowerElementaryEmbedding U G x = Ultrapower.const U x := rfl

/-- Canonical group isomorphism `(G × H)^U ≃* G^U × H^U` commuting ultrapowers with direct
products of groups. -/
def ultrapowerProdMulEquiv :
    Ultrapower U (G × H) ≃* Ultrapower U G × Ultrapower U H where
  toFun x := Quotient.liftOn' x
    (fun f : I → G × H ↦
      (((fun i ↦ (f i).1) : Ultrapower U G), ((fun i ↦ (f i).2) : Ultrapower U H)))
    fun _ _ h ↦ Prod.ext
      (Quotient.sound' (Filter.Eventually.mono h fun _ hi ↦ congrArg Prod.fst hi))
      (Quotient.sound' (Filter.Eventually.mono h fun _ hi ↦ congrArg Prod.snd hi))
  invFun p := Quotient.liftOn₂' p.1 p.2
    (fun (f : I → G) (g : I → H) ↦ ((fun i ↦ (f i, g i)) : Ultrapower U (G × H)))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound' <|
      (Filter.Eventually.and h₁ h₂).mono fun _ ⟨hf, hg⟩ ↦ Prod.ext hf hg
  left_inv x := Quotient.inductionOn x fun _ ↦ rfl
  right_inv := fun ⟨x, y⟩ ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ ↦ rfl

@[simp, grind =]
theorem ultrapowerProdMulEquiv_apply (f : I → G × H) :
    ultrapowerProdMulEquiv U G H (f : Ultrapower U (G × H)) =
      (((fun i ↦ (f i).1) : Ultrapower U G), ((fun i ↦ (f i).2) : Ultrapower U H)) := rfl

@[simp, grind =]
theorem ultrapowerProdMulEquiv_symm_apply (f : I → G) (g : I → H) :
    (ultrapowerProdMulEquiv U G H).symm ((f : Ultrapower U G), (g : Ultrapower U H)) =
      ((fun i ↦ (f i, g i)) : Ultrapower U (G × H)) := rfl

@[simp, grind =]
theorem ultrapowerProdMulEquiv_const (g : G) (h : H) :
    ultrapowerProdMulEquiv U G H (Ultrapower.const U (g, h)) =
      (Ultrapower.const U g, Ultrapower.const U h) := rfl

@[simp, grind =]
theorem ultrapowerProdMulEquiv_symm_const (g : G) (h : H) :
    (ultrapowerProdMulEquiv U G H).symm (Ultrapower.const U g, Ultrapower.const U h) =
      Ultrapower.const U (g, h) := rfl

end GroupUltrapower

section SubstructuresAndHomomorphisms

attribute [local instance] TauCeti.Group.structureOfGroup

variable {G H : Type*} [Group G] [Group H]

/-- The canonical `Language.group.Substructure G` associated with a subgroup `K : Subgroup G`,
with respect to `TauCeti.Group.structureOfGroup G`. -/
def substructureOfSubgroup (K : Subgroup G) : Language.group.Substructure G where
  carrier := K
  fun_mem {n} f xs hxs := by
    cases f with
    | one => simpa only [funMap_one, SetLike.mem_coe] using K.one_mem
    | inv => simpa only [funMap_inv, SetLike.mem_coe] using K.inv_mem (hxs 0)
    | mul => simpa only [funMap_mul, SetLike.mem_coe] using K.mul_mem (hxs 0) (hxs 1)

@[simp, grind =]
theorem mem_substructureOfSubgroup (K : Subgroup G) {x : G} :
    x ∈ substructureOfSubgroup K ↔ x ∈ K := Iff.rfl

@[simp]
theorem coe_substructureOfSubgroup (K : Subgroup G) :
    (substructureOfSubgroup K : Set G) = (K : Set G) := rfl

@[simp]
theorem substructureOfSubgroup_top : substructureOfSubgroup (⊤ : Subgroup G) = ⊤ := rfl

/-- Canonical `Language.group`-isomorphism identifying a subgroup `K` (equipped with
`structureOfGroup K`) with its substructure `substructureOfSubgroup K` (equipped with
`Substructure.inducedStructure`). -/
def substructureOfSubgroupEquiv (K : Subgroup G) :
    K ≃[Language.group] substructureOfSubgroup K where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' {n} f xs := by
    apply Subtype.ext
    cases f with
    | one =>
      exact ((congrArg Subtype.val (funMap_one xs)).trans (OneMemClass.coe_one K)).trans
        (funMap_one (fun i ↦ (xs i : G))).symm
    | inv =>
      exact ((congrArg Subtype.val (funMap_inv xs)).trans (InvMemClass.coe_inv (xs 0))).trans
        (funMap_inv (fun i ↦ (xs i : G))).symm
    | mul =>
      exact ((congrArg Subtype.val (funMap_mul xs)).trans
        (K.coe_mul (xs 0) (xs 1))).trans (funMap_mul (fun i ↦ (xs i : G))).symm
  map_rel' {n} r := nomatch r

@[simp, grind =]
theorem substructureOfSubgroupEquiv_apply (K : Subgroup G) (x : K) :
    (substructureOfSubgroupEquiv K x : G) = x := rfl

@[simp, grind =]
theorem substructureOfSubgroupEquiv_symm_apply (K : Subgroup G) (x : substructureOfSubgroup K) :
    ((substructureOfSubgroupEquiv K).symm x : G) = x := rfl

/-- The canonical subgroup of `G` associated with a `Language.group.Substructure G`. -/
def subgroupOfSubstructure (S : Language.group.Substructure G) : Subgroup G where
  carrier := S
  one_mem' := by have h := S.fun_mem oneFunc ![] finZeroElim; rwa [funMap_one] at h
  mul_mem' {a b} ha hb := by
    have h := S.fun_mem mulFunc ![a, b] (fun i ↦ by fin_cases i <;> assumption)
    rwa [funMap_mul] at h
  inv_mem' {a} ha := by
    have h := S.fun_mem invFunc ![a] (fun i ↦ by fin_cases i; exact ha)
    rwa [funMap_inv] at h

@[simp, grind =]
theorem mem_subgroupOfSubstructure (S : Language.group.Substructure G) {x : G} :
    x ∈ subgroupOfSubstructure S ↔ x ∈ S := Iff.rfl

@[simp]
theorem subgroupOfSubstructure_substructureOfSubgroup (K : Subgroup G) :
    subgroupOfSubstructure (substructureOfSubgroup K) = K := rfl

@[simp]
theorem substructureOfSubgroup_subgroupOfSubstructure (S : Language.group.Substructure G) :
    substructureOfSubgroup (subgroupOfSubstructure S) = S := rfl

/-- Every `Language.group`-homomorphism between groups (with their canonical group-language
structures) is a group homomorphism `H →* G`. -/
def monoidHomOfGroupLanguageHom (f : H →[Language.group] G) : H →* G where
  toFun := f
  map_one' := by simpa only [funMap_one] using f.map_fun oneFunc ![]
  map_mul' x y := by
    simpa only [funMap_mul, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using f.map_fun mulFunc ![x, y]

@[simp, grind =]
theorem monoidHomOfGroupLanguageHom_apply (f : H →[Language.group] G) (x : H) :
    monoidHomOfGroupLanguageHom f x = f x := rfl

/-- The group-language substructure associated with the range subgroup of
`monoidHomOfGroupLanguageHom f` coincides with the language-homomorphism range `f.range`. -/
theorem substructureOfSubgroup_range_monoidHomOfGroupLanguageHom (f : H →[Language.group] G) :
    substructureOfSubgroup (monoidHomOfGroupLanguageHom f).range = f.range := by
  ext x; simp [mem_substructureOfSubgroup]

end SubstructuresAndHomomorphisms

end TauCeti.Group

namespace Subgroup

open FirstOrder FirstOrder.Language TauCeti.Group

section ExistentiallyClosedSubgroup

attribute [local instance] TauCeti.Group.structureOfGroup

variable {G : Type*} [Group G]

/-- A subgroup `H` of a group `G` is *existentially closed* in `G` if its canonical
`Language.group.Substructure` is existentially closed in `G` (equipped with
`TauCeti.Group.structureOfGroup G`). -/
def IsExistentiallyClosed (H : Subgroup G) : Prop :=
  (substructureOfSubgroup H).IsExistentiallyClosed

/-- Definitional unfolding of `Subgroup.IsExistentiallyClosed`. -/
theorem isExistentiallyClosed_def (H : Subgroup G) :
    H.IsExistentiallyClosed ↔ (substructureOfSubgroup H).IsExistentiallyClosed := Iff.rfl

/-- A subgroup `H ≤ G` is existentially closed in `G` if and only if every existential
`Language.group`-formula with parameters in `H` reflects from `G` to `H` (both equipped with
`TauCeti.Group.structureOfGroup`). -/
theorem isExistentiallyClosed_iff (H : Subgroup G) :
    H.IsExistentiallyClosed ↔
      ∀ {k : ℕ} (φ : Language.group.BoundedFormula (Fin k) 0), φ.IsExistential →
        ∀ (v : Fin k → H), φ.Realize (((↑) : H → G) ∘ v) default → φ.Realize v default := by
  rw [isExistentiallyClosed_def, Language.Substructure.isExistentiallyClosed_def]
  let e := substructureOfSubgroupEquiv H
  constructor
  · intro hS k φ hφ v hG
    have hcomp : (substructureOfSubgroup H).subtype ∘ (e ∘ v) = ((↑) : H → G) ∘ v :=
      funext fun _ ↦ rfl
    exact (StrongHomClass.realize_formula e φ (v := v)).mp (hS φ hφ (e ∘ v) (hcomp.symm ▸ hG))
  · intro hH k φ hφ v hG
    have hcomp : ((↑) : H → G) ∘ (e.symm ∘ v) = (substructureOfSubgroup H).subtype ∘ v :=
      funext fun _ ↦ rfl
    have h1 := (StrongHomClass.realize_formula e φ (v := e.symm ∘ v)).mpr
      (hH φ hφ (e.symm ∘ v) (hcomp.symm ▸ hG))
    simpa [Formula.Realize, Function.comp_def, e.apply_symm_apply] using h1

/-- Quantifier-free matrix characterization of `Subgroup.IsExistentiallyClosed`: `H ≤ G` is
existentially closed iff every quantifier-free `Language.group`-formula with parameters in `H`
that has a witness tuple in `G` already has a witness tuple in `H`. -/
theorem isExistentiallyClosed_iff_exists_qf (H : Subgroup G) :
    H.IsExistentiallyClosed ↔
      ∀ {k m : ℕ} (ψ : Language.group.BoundedFormula (Fin k) m), ψ.IsQF →
        ∀ (v : Fin k → H), (∃ xs : Fin m → G, ψ.Realize (((↑) : H → G) ∘ v) xs) →
          ∃ xs : Fin m → H, ψ.Realize v xs := by
  rw [isExistentiallyClosed_iff]
  constructor
  · intro hH k m ψ hψ v hG
    exact BoundedFormula.realize_exs.mp
      (hH ψ.exs hψ.isExistential.isExistential_exs v (BoundedFormula.realize_exs.mpr hG))
  · intro h k φ hφ v hG
    obtain ⟨_, ψ, hψ, rfl⟩ := BoundedFormula.isExistential_iff_exists_isQF_exs.mp hφ
    exact BoundedFormula.realize_exs.mpr (h ψ hψ v (BoundedFormula.realize_exs.mp hG))

/-- The full subgroup `⊤ : Subgroup G` is existentially closed in `G`. -/
@[simp]
theorem isExistentiallyClosed_top : (⊤ : Subgroup G).IsExistentiallyClosed := by
  rw [isExistentiallyClosed_def, substructureOfSubgroup_top]
  exact Language.Substructure.isExistentiallyClosed_top

/-- If the inclusion of a subgroup `H ≤ G` is an elementary `Language.group`-embedding
`H ↪ₑ[Language.group] G`, then `H` is existentially closed in `G`. -/
theorem isExistentiallyClosed_of_elementaryEmbedding (H : Subgroup G)
    (f : H ↪ₑ[Language.group] G) (hf : ∀ x : H, f x = x) :
    H.IsExistentiallyClosed := by
  rw [isExistentiallyClosed_iff]
  intro k φ _ v hG
  have hcomp : (f : H → G) ∘ v = ((↑) : H → G) ∘ v := funext fun i ↦ hf (v i)
  exact (f.map_formula φ v).mp (hcomp.symm ▸ hG)

end ExistentiallyClosedSubgroup

end Subgroup

namespace TauCeti.Group

open FirstOrder FirstOrder.Language

section ElementaryAndWitnesses

attribute [local instance] TauCeti.Group.structureOfGroup

variable {H G : Type*} [Group H] [Group G]

/-- Every elementary embedding `f : H ↪ₑ[Language.group] G` between groups (equipped with
`structureOfGroup`) is an existentially closed embedding, so all existential
`Language.group`-formulas with parameters in `H` reflect from `G` to `H`. -/
theorem isExistentiallyClosed_of_elementaryEmbedding (f : H ↪ₑ[Language.group] G) :
    f.toEmbedding.IsExistentiallyClosed := f.isExistentiallyClosed

/-- The range subgroup of any elementary embedding `f : H ↪ₑ[Language.group] G` (with
`structureOfGroup`) is an existentially closed subgroup of `G`. -/
theorem isExistentiallyClosed_range_of_elementaryEmbedding (f : H ↪ₑ[Language.group] G) :
    (monoidHomOfGroupLanguageHom f.toHom).range.IsExistentiallyClosed := by
  rw [Subgroup.isExistentiallyClosed_def,
    substructureOfSubgroup_range_monoidHomOfGroupLanguageHom]
  exact f.isExistentiallyClosed_range

/-- Positive witness on the nontrivial group `Multiplicative ℤ`: the top subgroup `⊤` is
existentially closed in `Multiplicative ℤ`. -/
theorem isExistentiallyClosed_top_multiplicative_int :
    (⊤ : Subgroup (Multiplicative ℤ)).IsExistentiallyClosed := Subgroup.isExistentiallyClosed_top

/-- Positive witness via `ElementarySubstructure.isExistentiallyClosed` and
`Ultrapower.elementaryEmbedding` on `Multiplicative ℤ`: for every ultrafilter `U` on any index
type `I`, the diagonal subgroup of `Ultrapower U (Multiplicative ℤ)` is existentially closed. -/
theorem isExistentiallyClosed_range_ultrapower_multiplicative_int
    {I : Type*} (U : Ultrafilter I) :
    (monoidHomOfGroupLanguageHom
      (ultrapowerElementaryEmbedding U (Multiplicative ℤ)).toHom).range.IsExistentiallyClosed :=
  isExistentiallyClosed_range_of_elementaryEmbedding
    (ultrapowerElementaryEmbedding U (Multiplicative ℤ))

/-- Negative witness on the nontrivial group `Multiplicative ℤ`: the even subgroup
`Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))` is *not* existentially closed in
`Multiplicative ℤ`, because `∃ x, x * x = c` holds in `Multiplicative ℤ` for `c = 2` (witnessed
by `x = 1`) and fails in `2ℤ`. -/
theorem not_isExistentiallyClosed_evenSubgroup_multiplicative_int :
    ¬ (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).IsExistentiallyClosed := by
  intro hEC
  let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  let ψ : Language.group.BoundedFormula (Fin 1) 1 :=
    (((&0 : Language.group.Term (Fin 1 ⊕ Fin 1)) * &0) =' Term.var (Sum.inl 0))
  have hψ_ex : ψ.ex.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isQF.isExistential.ex
  let v : Fin 1 → H := fun _ ↦ ⟨Multiplicative.ofAdd (2 : ℤ), Subgroup.mem_zpowers _⟩
  have hG : ψ.ex.Realize (((↑) : H → Multiplicative ℤ) ∘ v) default := by
    rw [BoundedFormula.realize_ex]
    refine ⟨Multiplicative.ofAdd (1 : ℤ), ?_⟩
    simp only [ψ, BoundedFormula.realize_bdEqual, realize_mul, Term.realize_var,
      Sum.elim_inr, Sum.elim_inl, Function.comp_apply, v]
    change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ) =
      Multiplicative.ofAdd (2 : ℤ)
    rw [← ofAdd_add]; rfl
  have hH : ψ.ex.Realize v default :=
    (Subgroup.isExistentiallyClosed_iff H).mp hEC ψ.ex hψ_ex v hG
  rw [BoundedFormula.realize_ex] at hH
  obtain ⟨⟨x, hx⟩, hxsq⟩ := hH
  simp only [ψ, BoundedFormula.realize_bdEqual, realize_mul, Term.realize_var,
    Sum.elim_inl, v] at hxsq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hxmul : (Multiplicative.ofAdd (2 : ℤ)) ^ k * (Multiplicative.ofAdd (2 : ℤ)) ^ k =
      Multiplicative.ofAdd (2 : ℤ) := by rw [hk]; exact congrArg Subtype.val hxsq
  have hadd := congrArg Multiplicative.toAdd hxmul
  simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at hadd
  omega

/-- Non-vacuity witness: `Multiplicative ℤ` possesses an existentially closed subgroup. -/
theorem exists_nontrivial_isExistentiallyClosed_subgroup :
    ∃ H : Subgroup (Multiplicative ℤ), H.IsExistentiallyClosed :=
  ⟨⊤, isExistentiallyClosed_top_multiplicative_int⟩

/-- Non-tautology witness: `Multiplicative ℤ` possesses a subgroup that is not existentially
closed. -/
theorem exists_nontrivial_not_isExistentiallyClosed_subgroup :
    ∃ H : Subgroup (Multiplicative ℤ), ¬ H.IsExistentiallyClosed :=
  ⟨Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)),
    not_isExistentiallyClosed_evenSubgroup_multiplicative_int⟩

end ElementaryAndWitnesses

/-- Direct witness applying `ElementarySubstructure.isExistentiallyClosed` to the elementary range
of `Ultrapower.elementaryEmbedding` on `Multiplicative ℤ`. -/
theorem isExistentiallyClosed_ultrapower_elementaryRange_multiplicative_int
    {I : Type*} (U : Ultrafilter I) :
    let _ : Language.group.Structure (Multiplicative ℤ) := structureOfGroup (Multiplicative ℤ)
    (Ultrapower.elementaryEmbedding Language.group (Multiplicative ℤ) U).elemRange
      |>.toSubstructure.IsExistentiallyClosed :=
  let _ : Language.group.Structure (Multiplicative ℤ) := structureOfGroup (Multiplicative ℤ)
  ElementarySubstructure.isExistentiallyClosed _

end TauCeti.Group

namespace FirstOrder.Language.Substructure

open TauCeti.Group

section SubstructureWitnesses

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Non-vacuity witness on a nontrivial structure (`Multiplicative ℤ` in `Language.group`):
there exists an existentially closed substructure (arising from an elementary substructure). -/
theorem exists_nontrivial_isExistentiallyClosed :
    ∃ S : Language.group.Substructure (Multiplicative ℤ), S.IsExistentiallyClosed :=
  ⟨(⊤ : Language.group.ElementarySubstructure (Multiplicative ℤ)).toSubstructure,
    ElementarySubstructure.isExistentiallyClosed ⊤⟩

/-- Non-tautology witness on a nontrivial structure (`Multiplicative ℤ` in `Language.group`):
there exists a substructure that is not existentially closed. -/
theorem exists_nontrivial_not_isExistentiallyClosed :
    ∃ S : Language.group.Substructure (Multiplicative ℤ), ¬ S.IsExistentiallyClosed :=
  ⟨substructureOfSubgroup (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))),
    not_isExistentiallyClosed_evenSubgroup_multiplicative_int⟩

end SubstructureWitnesses

end FirstOrder.Language.Substructure

end GroupUltrapowersAndSubgroups
