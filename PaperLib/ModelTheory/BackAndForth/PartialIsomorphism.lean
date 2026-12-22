module

public import Mathlib.ModelTheory.PartialEquiv
public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Language
public import TauCeti.ModelTheory.Infinitary.Operations

import Mathlib.Data.Fintype.Basic
import TauCeti.SetTheory.Ordinal.Family

/-!
# Finite Partial Isomorphisms, Back-and-Forth Sequences, and Exact Karp Equivalence

This module develops finite partial `L`-isomorphisms (`FirstOrder.Language.FinitePartialIso`),
ordinal-indexed back-and-forth sequences (`FirstOrder.Language.IsBackAndForthSeq`,
`FirstOrder.Language.IsFiniteBackAndForthSeq`), exact-rank Karp equivalence for `L_{∞ω}`
formulas and sentences across arbitrary signatures and independent universes, bridges to
`TauCeti.BFEquiv`, and concrete ordinal-level sharpness witnesses, under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.qrank_mapBound`
- `FirstOrder.Language.FinitePartialIso`, `FirstOrder.Language.PartialEquiv.finiteRestrict`
- `FirstOrder.Language.IsBackAndForthSeq`, `FirstOrder.Language.IsFiniteBackAndForthSeq`,
  `FirstOrder.Language.IsBackAndForthSeq.toFiniteBackAndForthSeq`
- `FirstOrder.Language.IsBackAndForthSeq.realize_iff_of_qrank_le`,
  `FirstOrder.Language.IsFiniteBackAndForthSeq.realize_iff_of_qrank_le`,
  `FirstOrder.Language.exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_le`,
  `FirstOrder.Language.exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_lt`
- `FirstOrder.Language.IsFiniteBackAndForthSeq.bfEquiv_graphExpansion`,
  `FirstOrder.Language.IsFiniteBackAndForthSeq.bfEquiv`,
  `FirstOrder.Language.exists_isFiniteBackAndForthSeq_of_bfEquiv`
- Sharpness witnesses: `Empty` vs `Unit` (`0` vs `1`) and `Fin 1` vs `Fin 2` (`1` vs `2`).

## References

* Tapani Hyttinen, Jouko Väänänen, *On highly equivalent non-isomorphic countable models of
  arithmetic and set theory*, arXiv:2208.13052 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u' uι uκ w w' o

namespace FirstOrder.Language

/-- Relabelling bound-variable slots along `f : Fin m → Fin n` preserves quantifier rank. -/
theorem BoundedFormulaInf.qrank_mapBound {L : Language.{u, v}} {ι : Type uι} {α : Type u'} :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormulaInf ι α m),
      (φ.mapBound f).qrank = φ.qrank
  | _, _, _, .falsum => by simp
  | _, _, _, .equal _ _ => by simp
  | _, _, _, .rel _ _ => by simp
  | _, _, f, .imp φ ψ => by simp [qrank_mapBound f φ, qrank_mapBound f ψ]
  | _, _, f, .all φ => by simp [qrank_mapBound _ φ]
  | _, _, f, .iSup φs => by simp [fun i ↦ qrank_mapBound f (φs i)]
  | _, _, f, .iInf φs => by simp [fun i ↦ qrank_mapBound f (φs i)]

section FinitePartialIso

/-- A finite partial `L`-isomorphism between `M` and `N`: a bijection between a finite subset
`dom ⊆ M` and `cod ⊆ N` preserving all `L`-term equations and `L`-relations on `L`-terms. -/
structure FinitePartialIso (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] where
  /-- The finite domain in `M`. -/
  dom : Set M
  /-- The codomain in `N`. -/
  cod : Set N
  /-- Finiteness of the domain. -/
  dom_finite : dom.Finite
  /-- Underlying bijection between `dom` and `cod`. -/
  toEquiv : dom ≃ cod
  /-- Preservation of `L`-term equalities on tuples from `dom`. -/
  map_term_eq : ∀ {n : ℕ} (a : Fin n → dom) (t₁ t₂ : L.Term (Fin n)),
    t₁.realize (fun i ↦ (a i : M)) = t₂.realize (fun i ↦ (a i : M)) ↔
      t₁.realize (fun i ↦ (toEquiv (a i) : N)) = t₂.realize (fun i ↦ (toEquiv (a i) : N))
  /-- Preservation of `L`-relations applied to `L`-terms on tuples from `dom`. -/
  map_rel : ∀ {n l : ℕ} (R : L.Relations l) (a : Fin n → dom) (ts : Fin l → L.Term (Fin n)),
    Structure.RelMap R (fun i ↦ (ts i).realize (fun j ↦ (a j : M))) ↔
      Structure.RelMap R (fun i ↦ (ts i).realize (fun j ↦ (toEquiv (a j) : N)))

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

namespace FinitePartialIso

/-- The codomain of a finite partial isomorphism is finite. -/
theorem cod_finite (f : FinitePartialIso L M N) : f.cod.Finite := by
  have _ : Finite f.dom := f.dom_finite.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv f.dom f.toEquiv)

/-- The inverse finite partial isomorphism from `N` to `M`. -/
def symm (f : FinitePartialIso L M N) : FinitePartialIso L N M where
  dom := f.cod
  cod := f.dom
  dom_finite := f.cod_finite
  toEquiv := f.toEquiv.symm
  map_term_eq {n} b t₁ t₂ := by
    have h : (fun i ↦ (f.toEquiv (f.toEquiv.symm (b i)) : N)) = fun i ↦ (b i : N) :=
      funext fun i ↦ congrArg Subtype.val (f.toEquiv.apply_symm_apply (b i))
    rw [← h]; exact (f.map_term_eq (fun i ↦ f.toEquiv.symm (b i)) t₁ t₂).symm
  map_rel {n l} R b ts := by
    have h : (fun i ↦ (f.toEquiv (f.toEquiv.symm (b i)) : N)) = fun i ↦ (b i : N) :=
      funext fun i ↦ congrArg Subtype.val (f.toEquiv.apply_symm_apply (b i))
    rw [← h]; exact (f.map_rel R (fun i ↦ f.toEquiv.symm (b i)) ts).symm

@[simp]
theorem symm_dom (f : FinitePartialIso L M N) : f.symm.dom = f.cod := (rfl)

@[simp]
theorem symm_cod (f : FinitePartialIso L M N) : f.symm.cod = f.dom := (rfl)

@[simp]
theorem symm_toEquiv_apply (f : FinitePartialIso L M N) (y : f.symm.dom) :
    (f.symm.toEquiv y : M) = (f.toEquiv.symm ⟨y.val, f.symm_dom ▸ y.property⟩ : M) := (rfl)

@[simp]
theorem symm_symm (f : FinitePartialIso L M N) : f.symm.symm = f := (rfl)

/-- Two finite partial isomorphisms are equal when they share `dom` and agree pointwise. -/
@[ext (iff := false)]
theorem ext {f g : FinitePartialIso L M N} (hdom : f.dom = g.dom)
    (heq : ∀ x : f.dom, (f.toEquiv x : N) = (g.toEquiv ⟨x.val, hdom ▸ x.property⟩ : N)) : f =
      g := by
  have hcod : f.cod = g.cod := by
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · let x := f.toEquiv.symm ⟨y, hy⟩
      have hx : y = (g.toEquiv ⟨x.val, hdom ▸ x.property⟩ : N) :=
        (congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨y, hy⟩)).symm.trans (heq x)
      exact hx ▸ (g.toEquiv ⟨x.val, hdom ▸ x.property⟩).property
    · let x' := g.toEquiv.symm ⟨y, hy⟩
      have hxf : x'.val ∈ f.dom := by rw [hdom]; exact x'.property
      have hx : (f.toEquiv ⟨x'.val, hxf⟩ : N) = y :=
        (heq ⟨x'.val, hxf⟩).trans ((congrArg (fun z ↦ (g.toEquiv z : N)) (Subtype.ext rfl)).trans
          (congrArg Subtype.val (g.toEquiv.apply_symm_apply ⟨y, hy⟩)))
      exact hx.symm ▸ (f.toEquiv ⟨x'.val, hxf⟩).property
  rcases f with ⟨df, cf, _, ef, _, _⟩; rcases g with ⟨dg, cg, _, eg, _, _⟩
  dsimp only at hdom hcod heq; subst hdom hcod
  have hef : ef = eg := by
    ext x; exact (heq x).trans (congrArg (fun z ↦ (eg z : N)) (Subtype.ext rfl))
  subst hef; rfl

/-- Extensionality characterization for `FinitePartialIso`. -/
theorem ext_iff {f g : FinitePartialIso L M N} :
    f = g ↔ ∃ hdom : f.dom = g.dom,
      ∀ x : f.dom, (f.toEquiv x : N) = (g.toEquiv ⟨x.val, hdom ▸ x.property⟩ : N) :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hdom, heq⟩ ↦ ext hdom heq⟩

instance instLE : LE (FinitePartialIso L M N) where
  le f g := ∃ h : f.dom ⊆ g.dom,
    ∀ x : f.dom, (f.toEquiv x : N) = (g.toEquiv ⟨x.val, h x.property⟩ : N)

/-- Definitional unfolding of `≤` on `FinitePartialIso`. -/
theorem le_def (f g : FinitePartialIso L M N) :
    (f ≤ g) = (∃ h : f.dom ⊆ g.dom,
      ∀ x : f.dom, (f.toEquiv x : N) = (g.toEquiv ⟨x.val, h x.property⟩ : N)) := (rfl)

/-- Characterization of `≤` on `FinitePartialIso`. -/
theorem le_iff {f g : FinitePartialIso L M N} :
    f ≤ g ↔ ∃ h : f.dom ⊆ g.dom,
      ∀ x : f.dom, (f.toEquiv x : N) = (g.toEquiv ⟨x.val, h x.property⟩ : N) := Iff.rfl

/-- Extension of finite partial isomorphisms implies inclusion of domains. -/
@[gcongr]
theorem dom_le_dom {f g : FinitePartialIso L M N} (h : f ≤ g) : f.dom ⊆ g.dom := h.1

/-- An extending finite partial isomorphism agrees with the smaller one on `f.dom`. -/
theorem toEquiv_apply_of_le {f g : FinitePartialIso L M N} (h : f ≤ g)
    {x : M} (hx : x ∈ f.dom) :
    (g.toEquiv ⟨x, dom_le_dom h hx⟩ : N) = (f.toEquiv ⟨x, hx⟩ : N) :=
  (h.2 ⟨x, hx⟩).symm

/-- Extension of finite partial isomorphisms implies inclusion of codomains. -/
@[gcongr]
theorem cod_le_cod {f g : FinitePartialIso L M N} (h : f ≤ g) : f.cod ⊆ g.cod := by
  intro y hy
  let x := f.toEquiv.symm ⟨y, hy⟩
  have hy' : (f.toEquiv x : N) = y := congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨y, hy⟩)
  rw [← hy', ← toEquiv_apply_of_le h x.property]
  exact (g.toEquiv ⟨x.val, dom_le_dom h x.property⟩).property

instance instPartialOrder : PartialOrder (FinitePartialIso L M N) where
  le_refl _ := ⟨Set.Subset.rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ hfg hgh :=
    ⟨hfg.1.trans hgh.1, fun x ↦ (hfg.2 x).trans (hgh.2 ⟨x.val, hfg.1 x.property⟩)⟩
  le_antisymm _ _ hfg hgf := ext (Set.Subset.antisymm hfg.1 hgf.1) fun x ↦ hfg.2 x

/-- Inversion preserves the extension partial order on `FinitePartialIso`. -/
@[gcongr]
theorem symm_le_symm {f g : FinitePartialIso L M N} (h : f ≤ g) : f.symm ≤ g.symm := by
  refine ⟨cod_le_cod h, fun y ↦ ?_⟩
  let x := f.toEquiv.symm y
  let x' := g.toEquiv.symm ⟨y.val, cod_le_cod h y.property⟩
  have heq : (g.toEquiv ⟨x.val, dom_le_dom h x.property⟩ : N) = (g.toEquiv x' : N) := by
    rw [toEquiv_apply_of_le h x.property, congrArg Subtype.val (f.toEquiv.apply_symm_apply y),
      congrArg Subtype.val (g.toEquiv.apply_symm_apply ⟨y.val, cod_le_cod h y.property⟩)]
  exact congrArg Subtype.val (g.toEquiv.injective (Subtype.ext heq))

@[simp]
theorem symm_le_symm_iff {f g : FinitePartialIso L M N} : f.symm ≤ g.symm ↔ f ≤ g :=
  ⟨fun h ↦ by simpa only [symm_symm] using symm_le_symm h, symm_le_symm⟩

theorem symm_le_iff {f : FinitePartialIso L M N} {g : FinitePartialIso L N M} :
    f.symm ≤ g ↔ f ≤ g.symm := by
  rw [← symm_le_symm_iff (f := f.symm) (g := g), symm_symm]

private def emptySetEquiv (M : Type w) (N : Type w') : ↥(∅ : Set M) ≃ ↥(∅ : Set N) where
  toFun x := False.elim (Set.notMem_empty _ x.property)
  invFun y := False.elim (Set.notMem_empty _ y.property)
  left_inv x := False.elim (Set.notMem_empty _ x.property)
  right_inv y := False.elim (Set.notMem_empty _ y.property)

section EmptyOfAtomicAgree

variable (heq : ∀ (t₁ t₂ : L.Term (Fin 0)),
  t₁.realize (Fin.elim0 : Fin 0 → M) = t₂.realize Fin.elim0 ↔
    t₁.realize (Fin.elim0 : Fin 0 → N) = t₂.realize Fin.elim0)
variable (hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin 0)),
  Structure.RelMap R (fun i ↦ (ts i).realize (Fin.elim0 : Fin 0 → M)) ↔
    Structure.RelMap R (fun i ↦ (ts i).realize (Fin.elim0 : Fin 0 → N)))

/-- Empty partial isomorphism built from agreement on closed `L`-terms and relations. -/
def emptyOfAtomicAgree : FinitePartialIso L M N where
  dom := ∅
  cod := ∅
  dom_finite := Set.finite_empty
  toEquiv := emptySetEquiv M N
  map_term_eq {n} a t₁ t₂ := by
    cases n with
    | zero =>
      have hM : (fun i ↦ (a i : M)) = Fin.elim0 := Subsingleton.elim _ _
      have hN : (fun i ↦ (emptySetEquiv M N (a i) : N)) = Fin.elim0 := Subsingleton.elim _ _
      rw [hM, hN]; exact heq t₁ t₂
    | succ _ => exact False.elim (Set.notMem_empty _ (a 0).property)
  map_rel {n l} R a ts := by
    cases n with
    | zero =>
      have hM : (fun j ↦ (a j : M)) = Fin.elim0 := Subsingleton.elim _ _
      have hN : (fun j ↦ (emptySetEquiv M N (a j) : N)) = Fin.elim0 := Subsingleton.elim _ _
      rw [hM, hN]; exact hrel R ts
    | succ _ => exact False.elim (Set.notMem_empty _ (a 0).property)

@[simp]
theorem emptyOfAtomicAgree_dom : (emptyOfAtomicAgree heq hrel).dom = ∅ := (rfl)

@[simp]
theorem emptyOfAtomicAgree_cod : (emptyOfAtomicAgree heq hrel).cod = ∅ := (rfl)

theorem emptyOfAtomicAgree_le (f : FinitePartialIso L M N) :
    emptyOfAtomicAgree heq hrel ≤ f :=
  ⟨Set.empty_subset _, fun x ↦
    False.elim (Set.eq_empty_iff_forall_notMem.mp
      (emptyOfAtomicAgree_dom heq hrel) x.val x.property)⟩

end EmptyOfAtomicAgree

/-- Canonical empty finite partial isomorphism in a relational language with no 0-ary relations. -/
def empty [L.IsRelational] [IsEmpty (L.Relations 0)] : FinitePartialIso L M N :=
  emptyOfAtomicAgree
    (fun t₁ _ ↦ match t₁ with | .var i => Fin.elim0 i | .func fn _ => isEmptyElim fn)
    (fun {l} R ts ↦ match l with
      | 0 => isEmptyElim R
      | _ + 1 => match ts 0 with | .var i => Fin.elim0 i | .func fn _ => isEmptyElim fn)

@[simp]
theorem empty_dom [L.IsRelational] [IsEmpty (L.Relations 0)] :
    (empty : FinitePartialIso L M N).dom = ∅ := (rfl)

@[simp]
theorem empty_cod [L.IsRelational] [IsEmpty (L.Relations 0)] :
    (empty : FinitePartialIso L M N).cod = ∅ := (rfl)

theorem empty_le [L.IsRelational] [IsEmpty (L.Relations 0)] (f : FinitePartialIso L M N) :
    empty ≤ f :=
  ⟨Set.empty_subset _, fun x ↦
    False.elim (Set.eq_empty_iff_forall_notMem.mp empty_dom x.val x.property)⟩

end FinitePartialIso

private theorem embedding_realize_term {A B : Type*} [L.Structure A] [L.Structure B]
    (e : A ↪[L] B) {ι : Type*} (t : L.Term ι) (a : ι → A) :
    t.realize (e ∘ a) = e (t.realize a) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp only [Term.realize_func, e.map_fun]; congr 1; exact funext ih

/-- Restrict a partial `L`-equivalence `f : M ≃ₚ[L] N` to a finite subset `s ⊆ f.dom`. -/
noncomputable def PartialEquiv.finiteRestrict (f : M ≃ₚ[L] N) {s : Set M} (hs : s ⊆ f.dom)
    (hsf : s.Finite) : FinitePartialIso L M N :=
  let g : s → N := fun x ↦ (f.toEquiv ⟨x.val, hs x.property⟩ : N)
  have hg : Function.Injective g := fun _ _ hxy ↦
    Subtype.ext (congrArg (Subtype.val : f.dom → M) (f.toEquiv.injective (Subtype.ext hxy)))
  let e : s ≃ Set.range g := Equiv.ofInjective g hg
  { dom := s, cod := Set.range g, dom_finite := hsf, toEquiv := e
    map_term_eq {n} a t₁ t₂ := by
      let a' : Fin n → f.dom := fun i ↦ ⟨(a i).val, hs (a i).property⟩
      have hM : (fun i ↦ (a i : M)) = f.dom.subtype ∘ a' := rfl
      have hN : (fun i ↦ (e (a i) : N)) = f.toEmbedding ∘ a' := rfl
      rw [hM, hN, embedding_realize_term f.dom.subtype t₁ a',
        embedding_realize_term f.dom.subtype t₂ a',
        embedding_realize_term f.toEmbedding t₁ a', embedding_realize_term f.toEmbedding t₂ a',
        f.dom.subtype.injective.eq_iff, f.toEmbedding.injective.eq_iff]
    map_rel {n l} R a ts := by
      let a' : Fin n → f.dom := fun i ↦ ⟨(a i).val, hs (a i).property⟩
      have hM : (fun i ↦ (ts i).realize (fun j ↦ (a j : M))) =
          f.dom.subtype ∘ fun i ↦ (ts i).realize a' :=
        funext fun i ↦ embedding_realize_term f.dom.subtype (ts i) a'
      have hN : (fun i ↦ (ts i).realize (fun j ↦ (e (a j) : N))) =
          f.toEmbedding ∘ fun i ↦ (ts i).realize a' :=
        funext fun i ↦ embedding_realize_term f.toEmbedding (ts i) a'
      rw [hM, hN, f.dom.subtype.map_rel, f.toEmbedding.map_rel] }

@[simp]
theorem PartialEquiv.finiteRestrict_dom (f : M ≃ₚ[L] N) {s : Set M} (hs : s ⊆ f.dom)
    (hsf : s.Finite) : (f.finiteRestrict hs hsf).dom = s := (rfl)

@[simp]
theorem PartialEquiv.finiteRestrict_toEquiv (f : M ≃ₚ[L] N) {s : Set M} (hs : s ⊆ f.dom)
    (hsf : s.Finite) {x : M} (hx : x ∈ (f.finiteRestrict hs hsf).dom) :
    ((f.finiteRestrict hs hsf).toEquiv ⟨x, hx⟩ : N) =
      (f.toEquiv ⟨x, hs (PartialEquiv.finiteRestrict_dom f hs hsf ▸ hx)⟩ : N) := (rfl)

@[simp]
theorem PartialEquiv.mem_finiteRestrict_cod (f : M ≃ₚ[L] N) {s : Set M} (hs : s ⊆ f.dom)
    (hsf : s.Finite) {y : N} :
    y ∈ (f.finiteRestrict hs hsf).cod ↔ ∃ x : s, (f.toEquiv ⟨x.val, hs x.property⟩ : N) = y :=
      Iff.rfl

/-- Finite restriction preserves `≤` across partial equivalences and finite subsets. -/
theorem PartialEquiv.finiteRestrict_le_finiteRestrict {f g : M ≃ₚ[L] N} (hfg : f ≤ g)
    {s t : Set M} (hs : s ⊆ f.dom) (ht : t ⊆ g.dom) (hsf : s.Finite) (htf : t.Finite)
    (hst : s ⊆ t) : f.finiteRestrict hs hsf ≤ g.finiteRestrict ht htf :=
  ⟨hst, fun x ↦
    (congrArg Subtype.val (PartialEquiv.toEquiv_inclusion_apply hfg ⟨x.val, hs x.property⟩)).symm⟩

end FinitePartialIso

section BackAndForthSeq

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

/-- Ordinal-indexed back-and-forth sequence of partial `L`-equivalences up to depth `α`. -/
structure IsBackAndForthSeq (α : Ordinal.{o}) (P : Ordinal.{o} → Set (M ≃ₚ[L] N)) : Prop where
  /-- The top level `P α` is nonempty. -/
  nonempty : (P α).Nonempty
  /-- Levels decrease monotonically up to `α`. -/
  antitone : ∀ ⦃β γ : Ordinal.{o}⦄, β ≤ γ → γ ≤ α → P γ ⊆ P β
  /-- Forth extension below `α`. -/
  forth : ∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ x : M, ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom
  /-- Back extension below `α`. -/
  back : ∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ y : N, ∃ g ∈ P β, f ≤ g ∧ y ∈ g.cod

/-- Unfolding characterization of `IsBackAndForthSeq`. -/
theorem isBackAndForthSeq_iff {α : Ordinal.{o}} {P : Ordinal.{o} → Set (M ≃ₚ[L] N)} :
    IsBackAndForthSeq α P ↔
      (P α).Nonempty ∧
      (∀ ⦃β γ : Ordinal.{o}⦄, β ≤ γ → γ ≤ α → P γ ⊆ P β) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ x : M, ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ y : N, ∃ g ∈ P β, f ≤ g ∧ y ∈ g.cod) :=
  ⟨fun h ↦ ⟨h.nonempty, h.antitone, h.forth, h.back⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Definitional unfolding of `IsBackAndForthSeq`. -/
theorem isBackAndForthSeq_def (α : Ordinal.{o}) (P : Ordinal.{o} → Set (M ≃ₚ[L] N)) :
    IsBackAndForthSeq α P =
      ((P α).Nonempty ∧
      (∀ ⦃β γ : Ordinal.{o}⦄, β ≤ γ → γ ≤ α → P γ ⊆ P β) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ x : M, ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ y : N, ∃ g ∈ P β, f ≤ g ∧ y ∈ g.cod)) :=
  propext isBackAndForthSeq_iff

/-- Symmetry of a back-and-forth sequence of partial equivalences. -/
theorem IsBackAndForthSeq.symm {α : Ordinal.{o}} {P : Ordinal.{o} → Set (M ≃ₚ[L] N)}
    (hP : IsBackAndForthSeq α P) :
    IsBackAndForthSeq α (fun β ↦ { g : N ≃ₚ[L] M | g.symm ∈ P β }) where
  nonempty := let ⟨f, hf⟩ := hP.nonempty; ⟨f.symm, by simpa using hf⟩
  antitone _ _ hβγ hγα _ hg := hP.antitone hβγ hγα hg
  forth _ hβ g hg y := by
    obtain ⟨f, hf, hgf, hy⟩ := hP.back hβ g.symm hg y
    exact ⟨f.symm, by simpa using hf, PartialEquiv.symm_le_iff.mp hgf, hy⟩
  back _ hβ g hg x := by
    obtain ⟨f, hf, hgf, hx⟩ := hP.forth hβ g.symm hg x
    exact ⟨f.symm, by simpa using hf, PartialEquiv.symm_le_iff.mp hgf, hx⟩

/-- Restricting an `α`-back-and-forth sequence of partial equivalences to depth `β ≤ α`. -/
theorem IsBackAndForthSeq.mono {α β : Ordinal.{o}} {P : Ordinal.{o} → Set (M ≃ₚ[L] N)}
    (hP : IsBackAndForthSeq α P) (hβα : β ≤ α) : IsBackAndForthSeq β P where
  nonempty := let ⟨f, hf⟩ := hP.nonempty; ⟨f, hP.antitone hβα le_rfl hf⟩
  antitone _ _ hγδ hδβ := hP.antitone hγδ (hδβ.trans hβα)
  forth _ hγ := hP.forth (hγ.trans_le hβα)
  back _ hγ := hP.back (hγ.trans_le hβα)

/-- Ordinal-indexed back-and-forth sequence of finite partial `L`-isomorphisms up to depth `α`. -/
structure IsFiniteBackAndForthSeq (α : Ordinal.{o})
    (P : Ordinal.{o} → Set (FinitePartialIso L M N)) : Prop where
  /-- The top level `P α` is nonempty. -/
  nonempty : (P α).Nonempty
  /-- Levels decrease monotonically up to `α`. -/
  antitone : ∀ ⦃β γ : Ordinal.{o}⦄, β ≤ γ → γ ≤ α → P γ ⊆ P β
  /-- Forth extension below `α`. -/
  forth : ∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ x : M, ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom
  /-- Back extension below `α`. -/
  back : ∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ y : N, ∃ g ∈ P β, f ≤ g ∧ y ∈ g.cod

/-- Unfolding characterization of `IsFiniteBackAndForthSeq`. -/
theorem isFiniteBackAndForthSeq_iff {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} :
    IsFiniteBackAndForthSeq α P ↔
      (P α).Nonempty ∧
      (∀ ⦃β γ : Ordinal.{o}⦄, β ≤ γ → γ ≤ α → P γ ⊆ P β) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ x : M, ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ y : N, ∃ g ∈ P β, f ≤ g ∧ y ∈ g.cod) :=
  ⟨fun h ↦ ⟨h.nonempty, h.antitone, h.forth, h.back⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Definitional unfolding of `IsFiniteBackAndForthSeq`. -/
theorem isFiniteBackAndForthSeq_def (α : Ordinal.{o})
    (P : Ordinal.{o} → Set (FinitePartialIso L M N)) :
    IsFiniteBackAndForthSeq α P =
      ((P α).Nonempty ∧
      (∀ ⦃β γ : Ordinal.{o}⦄, β ≤ γ → γ ≤ α → P γ ⊆ P β) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ x : M, ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom) ∧
      (∀ ⦃β : Ordinal.{o}⦄, β < α → ∀ f ∈ P (β + 1), ∀ y : N, ∃ g ∈ P β, f ≤ g ∧ y ∈ g.cod)) :=
  propext isFiniteBackAndForthSeq_iff

/-- Symmetry of a back-and-forth sequence of finite partial isomorphisms. -/
theorem IsFiniteBackAndForthSeq.symm {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P) :
    IsFiniteBackAndForthSeq α (fun β ↦ { g : FinitePartialIso L N M | g.symm ∈ P β }) where
  nonempty := let ⟨f, hf⟩ := hP.nonempty; ⟨f.symm, by simpa using hf⟩
  antitone _ _ hβγ hγα _ hg := hP.antitone hβγ hγα hg
  forth _ hβ g hg y := by
    obtain ⟨f, hf, hgf, hy⟩ := hP.back hβ g.symm hg y
    exact ⟨f.symm, by simpa using hf, FinitePartialIso.symm_le_iff.mp hgf, hy⟩
  back _ hβ g hg x := by
    obtain ⟨f, hf, hgf, hx⟩ := hP.forth hβ g.symm hg x
    exact ⟨f.symm, by simpa using hf, FinitePartialIso.symm_le_iff.mp hgf, hx⟩

/-- Restricting an `α`-back-and-forth sequence of finite partial isomorphisms to depth `β ≤ α`. -/
theorem IsFiniteBackAndForthSeq.mono {α β : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P)
    (hβα : β ≤ α) : IsFiniteBackAndForthSeq β P where
  nonempty := let ⟨f, hf⟩ := hP.nonempty; ⟨f, hP.antitone hβα le_rfl hf⟩
  antitone _ _ hγδ hδβ := hP.antitone hγδ (hδβ.trans hβα)
  forth _ hγ := hP.forth (hγ.trans_le hβα)
  back _ hγ := hP.back (hγ.trans_le hβα)

/-- Closure of a family of partial equivalences `P` under finite restrictions at level `β`. -/
def IsBackAndForthSeq.finiteRestrictions (P : Ordinal.{o} → Set (M ≃ₚ[L] N))
    (β : Ordinal.{o}) : Set (FinitePartialIso L M N) :=
  { g | ∃ f ∈ P β, ∃ hs : g.dom ⊆ f.dom, g = f.finiteRestrict hs g.dom_finite }

@[simp]
theorem IsBackAndForthSeq.mem_finiteRestrictions_iff (P : Ordinal.{o} → Set (M ≃ₚ[L] N))
    (β : Ordinal.{o}) (g : FinitePartialIso L M N) :
    g ∈ IsBackAndForthSeq.finiteRestrictions P β ↔
      ∃ f ∈ P β, ∃ hs : g.dom ⊆ f.dom, g = f.finiteRestrict hs g.dom_finite := Iff.rfl

/-- Restricting a back-and-forth sequence of partial equivalences to finite domains gives a
back-and-forth sequence of finite partial isomorphisms at the same ordinal depth. -/
theorem IsBackAndForthSeq.toFiniteBackAndForthSeq {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (M ≃ₚ[L] N)} (hP : IsBackAndForthSeq α P) :
    IsFiniteBackAndForthSeq α (IsBackAndForthSeq.finiteRestrictions P) where
  nonempty :=
    let ⟨f, hf⟩ := hP.nonempty
    ⟨f.finiteRestrict (Set.empty_subset _) Set.finite_empty, f, hf, Set.empty_subset _, rfl⟩
  antitone _ _ hβγ hγα _ := fun ⟨f, hf, hs, hge⟩ ↦ ⟨f, hP.antitone hβγ hγα hf, hs, hge⟩
  forth _ hβ g hg x := by
    obtain ⟨f, hf, hs, hge⟩ := hg
    obtain ⟨f', hf', hff', hx⟩ := hP.forth hβ f hf x
    have ht : insert x g.dom ⊆ f'.dom :=
      Set.insert_subset hx (hs.trans (PartialEquiv.dom_le_dom hff'))
    exact ⟨f'.finiteRestrict ht (g.dom_finite.insert x), ⟨f', hf', ht, rfl⟩,
      le_of_eq_of_le hge
        (PartialEquiv.finiteRestrict_le_finiteRestrict hff' hs ht _ _ (Set.subset_insert x _)),
      Set.mem_insert x _⟩
  back _ hβ g hg y := by
    obtain ⟨f, hf, hs, hge⟩ := hg
    obtain ⟨f', hf', hff', hy⟩ := hP.back hβ f hf y
    let x : M := (f'.toEquiv.symm ⟨y, hy⟩ : M)
    have ht : insert x g.dom ⊆ f'.dom :=
      Set.insert_subset (f'.toEquiv.symm ⟨y, hy⟩).property (hs.trans (PartialEquiv.dom_le_dom hff'))
    refine ⟨f'.finiteRestrict ht (g.dom_finite.insert x), ⟨f', hf', ht, rfl⟩,
      le_of_eq_of_le hge
        (PartialEquiv.finiteRestrict_le_finiteRestrict hff' hs ht _ _ (Set.subset_insert x _)), ?_⟩
    rw [PartialEquiv.mem_finiteRestrict_cod]
    exact ⟨⟨x, Set.mem_insert x _⟩, congrArg Subtype.val (f'.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩

end BackAndForthSeq

section SharedSnocHelpers

private theorem snoc_val_eq {M : Type*} {n : ℕ} {s t : Set M} (hst : s ⊆ t)
    (a : Fin n → s) (x : t) :
    (fun i ↦ ((Fin.snoc (α := fun _ ↦ t) (fun j ↦ ⟨(a j : M), hst (a j).property⟩) x i : t) : M)) =
      Fin.snoc (α := fun _ ↦ M) (fun j ↦ (a j : M)) (x : M) := by
  funext i; induction i using Fin.lastCases <;> simp

private theorem snoc_map_eq {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {f g : FinitePartialIso L M N} (hfg : f ≤ g) {n : ℕ}
    (a : Fin n → f.dom) (x : g.dom) :
    (fun i ↦ (g.toEquiv
        (Fin.snoc (α := fun _ ↦ g.dom) (fun j ↦ ⟨(a j : M), hfg.1 (a j).property⟩) x i) : N)) =
      Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (a j) : N)) (g.toEquiv x : N) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
      simp only [Fin.snoc_castSucc]; exact FinitePartialIso.toEquiv_apply_of_le hfg (a j).property

private theorem snoc_map_partialEquiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {f g : M ≃ₚ[L] N} (hfg : f ≤ g) {n : ℕ}
    (a : Fin n → f.dom) (x : g.dom) :
    (fun i ↦ (g.toEquiv (Fin.snoc (α := fun _ ↦ g.dom)
        (fun j ↦ ⟨(a j : M), PartialEquiv.dom_le_dom hfg (a j).property⟩) x i) : N)) =
      Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (a j) : N)) (g.toEquiv x : N) := by
  funext i; induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact congrArg Subtype.val (PartialEquiv.toEquiv_inclusion_apply hfg (a j))

private def extendEquiv {L : Language.{u, v}} {M : Type w} {N : Type w'} [DecidableEq M]
    [DecidableEq N] [L.Structure M] [L.Structure N] (f : FinitePartialIso L M N)
    {x : M} (hx : x ∉ f.dom) {y : N} (hy : y ∉ f.cod) :
    ↥(insert x f.dom) ≃ ↥(insert y f.cod) where
  toFun z := if hz : z.val = x then ⟨y, Set.mem_insert y f.cod⟩
    else ⟨(f.toEquiv ⟨z.val, (Set.mem_insert_iff.mp z.property).resolve_left hz⟩ : N),
      Set.mem_insert_of_mem y (f.toEquiv _).property⟩
  invFun w := if hw : w.val = y then ⟨x, Set.mem_insert x f.dom⟩
    else ⟨(f.toEquiv.symm ⟨w.val, (Set.mem_insert_iff.mp w.property).resolve_left hw⟩ : M),
      Set.mem_insert_of_mem x (f.toEquiv.symm _).property⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    by_cases hzx : z = x
    · subst hzx; simp
    · have hzf : z ∈ f.dom := (Set.mem_insert_iff.mp hz).resolve_left hzx
      have hne : (f.toEquiv ⟨z, hzf⟩ : N) ≠ y := fun h ↦ hy (h ▸ (f.toEquiv ⟨z, hzf⟩).property)
      simp [hzx, hne]
  right_inv := fun ⟨w, hw⟩ ↦ by
    by_cases hwy : w = y
    · subst hwy; simp
    · have hwf : w ∈ f.cod := (Set.mem_insert_iff.mp hw).resolve_left hwy
      have hne : (f.toEquiv.symm ⟨w, hwf⟩ : M) ≠ x :=
        fun h ↦ hx (h ▸ (f.toEquiv.symm ⟨w, hwf⟩).property)
      simp [hwy, hne]

private def extendIdx {M : Type*} [DecidableEq M] {s : Set M} {m : ℕ} (e : s ≃ Fin m) (x : M)
    (z : ↥(insert x s)) : Fin (m + 1) :=
  if hz : z.val = x then Fin.last m
  else (e ⟨z.val, (Set.mem_insert_iff.mp z.property).resolve_left hz⟩).castSucc

private theorem extendIdx_val_eq {M : Type*} [DecidableEq M] {s : Set M} {m : ℕ} (e : s ≃ Fin m)
    (x : M) (z : ↥(insert x s)) :
    Fin.snoc (α := fun _ ↦ M) (fun i ↦ (e.symm i : M)) x (extendIdx e x z) = (z : M) := by
  dsimp only [extendIdx]; split_ifs with hz <;> simp [hz]

private theorem extendIdx_map_eq {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [DecidableEq M] [DecidableEq N] [L.Structure M] [L.Structure N] (f : FinitePartialIso L M N)
    {m : ℕ} (e : f.dom ≃ Fin m) {x : M} (hx : x ∉ f.dom) {y : N} (hy : y ∉ f.cod)
    (z : ↥(insert x f.dom)) :
    Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (e.symm i) : N)) y (extendIdx e x z) =
      (extendEquiv f hx hy z : N) := by
  by_cases hz : z.val = x
  · simp [extendIdx, extendEquiv, hz]
  · simp [extendIdx, extendEquiv, hz]

private abbrev SnocTermAgree {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : FinitePartialIso L M N) {m : ℕ} (e : f.dom ≃ Fin m)
    (x : M) (y : N) : Prop :=
  ∀ (t₁ t₂ : L.Term (Fin (m + 1))),
    t₁.realize (Fin.snoc (α := fun _ ↦ M) (fun i ↦ (e.symm i : M)) x) =
      t₂.realize (Fin.snoc (α := fun _ ↦ M) (fun i ↦ (e.symm i : M)) x) ↔
    t₁.realize (Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (e.symm i) : N)) y) =
      t₂.realize (Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (e.symm i) : N)) y)

private abbrev SnocRelAgree {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : FinitePartialIso L M N) {m : ℕ} (e : f.dom ≃ Fin m)
    (x : M) (y : N) : Prop :=
  ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin (m + 1))),
    Structure.RelMap R (fun i ↦ (ts i).realize
      (Fin.snoc (α := fun _ ↦ M) (fun j ↦ (e.symm j : M)) x)) ↔
    Structure.RelMap R (fun i ↦ (ts i).realize
      (Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (e.symm j) : N)) y))

private def extendIsoFromSnoc {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [DecidableEq M] [DecidableEq N] [L.Structure M] [L.Structure N] (f : FinitePartialIso L M N)
    {m : ℕ} (e : f.dom ≃ Fin m) {x : M} (hx : x ∉ f.dom) {y : N} (hy : y ∉ f.cod)
    (heq : SnocTermAgree f e x y) (hrel : SnocRelAgree f e x y) :
    FinitePartialIso L M N where
  dom := insert x f.dom
  cod := insert y f.cod
  dom_finite := f.dom_finite.insert x
  toEquiv := extendEquiv f hx hy
  map_term_eq {n} c t₁ t₂ := by
    let h := extendIdx e x ∘ c
    have hM : (fun i ↦ (c i : M)) =
        Fin.snoc (α := fun _ ↦ M) (fun j ↦ (e.symm j : M)) x ∘ h :=
      funext fun i ↦ (extendIdx_val_eq e x (c i)).symm
    have hN : (fun i ↦ (extendEquiv f hx hy (c i) : N)) =
        Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (e.symm j) : N)) y ∘ h :=
      funext fun i ↦ (extendIdx_map_eq f e hx hy (c i)).symm
    rw [hM, hN, ← Term.realize_relabel, ← Term.realize_relabel,
      ← Term.realize_relabel, ← Term.realize_relabel]
    exact heq (t₁.relabel h) (t₂.relabel h)
  map_rel {n l} R c ts := by
    let h := extendIdx e x ∘ c
    have hM : (fun i ↦ (ts i).realize (fun j ↦ (c j : M))) =
        fun i ↦ ((ts i).relabel h).realize
          (Fin.snoc (α := fun _ ↦ M) (fun j ↦ (e.symm j : M)) x) := by
      ext i; rw [Term.realize_relabel]; congr 1
      exact funext fun j ↦ (extendIdx_val_eq e x (c j)).symm
    have hN : (fun i ↦ (ts i).realize (fun j ↦ (extendEquiv f hx hy (c j) : N))) =
        fun i ↦ ((ts i).relabel h).realize
          (Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (e.symm j) : N)) y) := by
      ext i; rw [Term.realize_relabel]; congr 1
      exact funext fun j ↦ (extendIdx_map_eq f e hx hy (c j)).symm
    rw [hM, hN]; exact hrel R (fun i ↦ (ts i).relabel h)

private theorem extendIsoFromSnoc_le {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [DecidableEq M] [DecidableEq N] [L.Structure M] [L.Structure N] (f : FinitePartialIso L M N)
    {m : ℕ} (e : f.dom ≃ Fin m) {x : M} (hx : x ∉ f.dom) {y : N} (hy : y ∉ f.cod)
    (heq : SnocTermAgree f e x y) (hrel : SnocRelAgree f e x y) :
    f ≤ extendIsoFromSnoc f e hx hy heq hrel :=
  ⟨Set.subset_insert x f.dom, fun z ↦ by
    change (f.toEquiv z : N) =
      ((extendEquiv f hx hy).toFun ⟨z.val, Set.mem_insert_of_mem x z.property⟩ : N)
    dsimp only [extendEquiv]; split_ifs with h
    · exact absurd (h ▸ z.property) hx
    · rfl⟩

end SharedSnocHelpers

section KarpForward

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

private theorem FinitePartialIso.realize_equal_iff {f : FinitePartialIso L M N} {A : Type u'}
    {n : ℕ} (v : A → f.dom) (a : Fin n → f.dom) (t₁ t₂ : L.Term (A ⊕ Fin n)) :
    t₁.realize (Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M))) =
      t₂.realize (Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M))) ↔
    t₁.realize (Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N))) =
      t₂.realize (Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N))) := by
  have _ : Finite f.dom := f.dom_finite.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin f.dom
  let u : A ⊕ Fin n → Fin m := e ∘ Sum.elim v a
  have hM : Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M)) = (fun k ↦ (e.symm k : M)) ∘ u := by
    ext s; cases s <;> simp [u]
  have hN : Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)) =
      (fun k ↦ (f.toEquiv (e.symm k) : N)) ∘ u := by
    ext s; cases s <;> simp [u]
  rw [hM, hN, ← Term.realize_relabel, ← Term.realize_relabel,
    ← Term.realize_relabel, ← Term.realize_relabel]
  exact f.map_term_eq e.symm (t₁.relabel u) (t₂.relabel u)

private theorem FinitePartialIso.realize_rel_iff {f : FinitePartialIso L M N} {A : Type u'}
    {n l : ℕ} (R : L.Relations l) (v : A → f.dom) (a : Fin n → f.dom)
    (ts : Fin l → L.Term (A ⊕ Fin n)) :
    Structure.RelMap R
        (fun i ↦ (ts i).realize (Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M)))) ↔
      Structure.RelMap R (fun i ↦ (ts i).realize
        (Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)))) := by
  have _ : Finite f.dom := f.dom_finite.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin f.dom
  let u : A ⊕ Fin n → Fin m := e ∘ Sum.elim v a
  have hM : (fun i ↦ (ts i).realize (Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M)))) =
      fun i ↦ ((ts i).relabel u).realize (fun k ↦ (e.symm k : M)) := by
    ext i; rw [Term.realize_relabel]; congr 1; ext s; cases s <;> simp [u]
  have hN : (fun i ↦ (ts i).realize
        (Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)))) =
      fun i ↦ ((ts i).relabel u).realize (fun k ↦ (f.toEquiv (e.symm k) : N)) := by
    ext i; rw [Term.realize_relabel]; congr 1; ext s; cases s <;> simp [u]
  rw [hM, hN]; exact f.map_rel R e.symm (fun i ↦ (ts i).relabel u)

/-- **Karp forward direction for finite back-and-forth sequences**: any `f ∈ P β` preserves
realization of all `L_{∞ω}` formulas of quantifier rank at most `β` on parameters in `f.dom`. -/
theorem IsFiniteBackAndForthSeq.realize_iff_of_qrank_le {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P)
    {κ : Type uκ} {A : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf κ A n) {β : Ordinal.{o}}, β ≤ α →
      ∀ {f : FinitePartialIso L M N}, f ∈ P β →
      Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} β →
      ∀ (v : A → f.dom) (a : Fin n → f.dom),
        φ.Realize (fun x ↦ (v x : M)) (fun i ↦ (a i : M)) ↔
          φ.Realize (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)) := by
  intro n φ
  induction φ with
  | falsum => intro _ _ _ _ _ _ _; simp only [BoundedFormulaInf.realize_falsum]
  | equal t₁ t₂ =>
    intro _ _ f _ _ v a
    simp only [BoundedFormulaInf.realize_equal]; exact f.realize_equal_iff v a t₁ t₂
  | rel R ts =>
    intro _ _ f _ _ v a
    simp only [BoundedFormulaInf.realize_rel]; exact f.realize_rel_iff R v a ts
  | imp φ ψ ihφ ihψ =>
    intro β hβα f hf hrank v a
    rw [BoundedFormulaInf.qrank_imp] at hrank
    simp only [BoundedFormulaInf.realize_imp,
      ihφ hβα hf ((Ordinal.lift_le.mpr (le_max_left _ _)).trans hrank) v a,
      ihψ hβα hf ((Ordinal.lift_le.mpr (le_max_right _ _)).trans hrank) v a]
  | all φ ih =>
    intro β hβα f hf hrank v a
    rw [BoundedFormulaInf.qrank_all] at hrank
    have hlt : Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} β :=
      (Ordinal.lift_lt.mpr (Order.lt_succ φ.qrank)).trans_le hrank
    obtain ⟨γ, hγ⟩ := Ordinal.mem_range_lift_of_le hlt.le
    have hγlt : γ < β := by rwa [← hγ, Ordinal.lift_lt] at hlt
    have hf' := hP.antitone (Order.add_one_le_of_lt hγlt) hβα hf
    have hγα : γ < α := hγlt.trans_le hβα
    simp only [BoundedFormulaInf.realize_all]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨g, hg, hfg, hy⟩ := hP.back hγα f hf' y
      let x' : g.dom := g.toEquiv.symm ⟨y, hy⟩
      let v' : A → g.dom := fun x ↦ ⟨(v x : M), hfg.1 (v x).property⟩
      let a' : Fin _ → g.dom := fun i ↦ ⟨(a i : M), hfg.1 (a i).property⟩
      have hv : (fun x ↦ (f.toEquiv (v x) : N)) = fun x ↦ (g.toEquiv (v' x) : N) :=
        funext fun x ↦ (FinitePartialIso.toEquiv_apply_of_le hfg (v x).property).symm
      have haN : Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (a i) : N)) y =
          fun i ↦ (g.toEquiv (Fin.snoc (α := fun _ ↦ g.dom) a' x' i) : N) := by
        rw [snoc_map_eq hfg a x']; congr 1
        exact (congrArg Subtype.val (g.toEquiv.apply_symm_apply ⟨y, hy⟩)).symm
      have hM : φ.Realize (fun x ↦ (v' x : M))
          (fun i ↦ (Fin.snoc (α := fun _ ↦ g.dom) a' x' i : M)) := by
        dsimp only [v', a']; simpa only [snoc_val_eq hfg.1 a x'] using h (x' : M)
      rw [hv, haN]; exact (ih hγα.le hg hγ.symm.le v' _).mp hM
    · obtain ⟨g, hg, hfg, hx⟩ := hP.forth hγα f hf' x
      let x' : g.dom := ⟨x, hx⟩
      let v' : A → g.dom := fun x ↦ ⟨(v x : M), hfg.1 (v x).property⟩
      let a' : Fin _ → g.dom := fun i ↦ ⟨(a i : M), hfg.1 (a i).property⟩
      have hv : (fun x ↦ (f.toEquiv (v x) : N)) = fun x ↦ (g.toEquiv (v' x) : N) :=
        funext fun x ↦ (FinitePartialIso.toEquiv_apply_of_le hfg (v x).property).symm
      have haN : Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (a i) : N)) (g.toEquiv x' : N) =
          fun i ↦ (g.toEquiv (Fin.snoc (α := fun _ ↦ g.dom) a' x' i) : N) :=
        (snoc_map_eq hfg a x').symm
      have hN := (ih hγα.le hg hγ.symm.le v' (Fin.snoc (α := fun _ ↦ g.dom) a' x')).mpr
        (by rw [← hv, ← haN]; exact h (g.toEquiv x' : N))
      dsimp only [v', a'] at hN; simpa only [snoc_val_eq hfg.1 a x'] using hN
  | iSup φs ih =>
    intro β hβα f hf hrank v a
    simp only [BoundedFormulaInf.realize_iSup]
    exact exists_congr fun i ↦ ih i hβα hf ((Ordinal.lift_le.mpr
      (BoundedFormulaInf.qrank_iSup (φs := φs) ▸ Ordinal.le_iSup _ i)).trans hrank) v a
  | iInf φs ih =>
    intro β hβα f hf hrank v a
    simp only [BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun i ↦ ih i hβα hf ((Ordinal.lift_le.mpr
      (BoundedFormulaInf.qrank_iInf (φs := φs) ▸ Ordinal.le_iSup _ i)).trans hrank) v a

/-- **Sentence preservation for finite back-and-forth sequences**: an `α`-back-and-forth sequence
of finite partial isomorphisms yields agreement on all `L_{∞ω}` sentences of rank at most `α`. -/
theorem IsFiniteBackAndForthSeq.realize_sentenceInf_iff_of_qrank_le {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P)
    {κ : Type uκ} (φ : L.SentenceInf κ) (hφ : Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α) :
    φ.Realize M ↔ φ.Realize N := by
  obtain ⟨f, hf⟩ := hP.nonempty
  have hvM : (fun x ↦ ((Empty.elim x : f.dom) : M)) = Empty.elim := funext fun x ↦ Empty.elim x
  have hvN : (fun x ↦ (f.toEquiv (Empty.elim x) : N)) = Empty.elim :=
    funext fun x ↦ Empty.elim x
  have haM : (fun i ↦ ((Fin.elim0 i : f.dom) : M)) = default := Subsingleton.elim _ _
  have haN : (fun i ↦ (f.toEquiv (Fin.elim0 i) : N)) = default := Subsingleton.elim _ _
  have hr := hP.realize_iff_of_qrank_le φ le_rfl hf hφ Empty.elim Fin.elim0
  rw [hvM, hvN, haM, haN] at hr
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def] using hr

/-- Strict-rank sentence preservation for `IsFiniteBackAndForthSeq`. -/
theorem IsFiniteBackAndForthSeq.realize_sentenceInf_iff_of_qrank_lt {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P)
    {κ : Type uκ} (φ : L.SentenceInf κ) (hφ : Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α) :
    φ.Realize M ↔ φ.Realize N :=
  hP.realize_sentenceInf_iff_of_qrank_le φ hφ.le

/-- **Karp forward direction for partial equivalences**: any `f ∈ P β` preserves realization of
all `L_{∞ω}` formulas of quantifier rank at most `β` on parameters in `f.dom`. -/
theorem IsBackAndForthSeq.realize_iff_of_qrank_le {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (M ≃ₚ[L] N)} (hP : IsBackAndForthSeq α P)
    {κ : Type uκ} {A : Type u'} :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf κ A n) {β : Ordinal.{o}}, β ≤ α →
      ∀ {f : M ≃ₚ[L] N}, f ∈ P β →
      Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} β →
      ∀ (v : A → f.dom) (a : Fin n → f.dom),
        φ.Realize (fun x ↦ (v x : M)) (fun i ↦ (a i : M)) ↔
          φ.Realize (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)) := by
  intro n φ
  induction φ with
  | falsum => intro _ _ _ _ _ _ _; simp only [BoundedFormulaInf.realize_falsum]
  | equal t₁ t₂ =>
    intro _ _ f _ _ v a
    simp only [BoundedFormulaInf.realize_equal]
    have hM : Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M)) = f.dom.subtype ∘ Sum.elim v a := by
      ext s; cases s <;> rfl
    have hN : Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)) =
        f.toEmbedding ∘ Sum.elim v a := by ext s; cases s <;> rfl
    rw [hM, hN, embedding_realize_term, embedding_realize_term, embedding_realize_term,
      embedding_realize_term, f.dom.subtype.injective.eq_iff, f.toEmbedding.injective.eq_iff]
  | rel R ts =>
    intro _ _ f _ _ v a
    simp only [BoundedFormulaInf.realize_rel]
    have hM' : Sum.elim (fun x ↦ (v x : M)) (fun i ↦ (a i : M)) = f.dom.subtype ∘ Sum.elim v a :=
      by ext s; cases s <;> rfl
    have hN' : Sum.elim (fun x ↦ (f.toEquiv (v x) : N)) (fun i ↦ (f.toEquiv (a i) : N)) =
        f.toEmbedding ∘ Sum.elim v a := by ext s; cases s <;> rfl
    have hM : (fun i ↦ (ts i).realize (f.dom.subtype ∘ Sum.elim v a)) =
        f.dom.subtype ∘ fun i ↦ (ts i).realize (Sum.elim v a) := by
      ext i; dsimp only [Function.comp_apply]
      exact embedding_realize_term f.dom.subtype (ts i) (Sum.elim v a)
    have hN : (fun i ↦ (ts i).realize (f.toEmbedding ∘ Sum.elim v a)) =
        f.toEmbedding ∘ fun i ↦ (ts i).realize (Sum.elim v a) := by
      ext i; dsimp only [Function.comp_apply]
      exact embedding_realize_term f.toEmbedding (ts i) (Sum.elim v a)
    rw [hM', hN', hM, hN, f.dom.subtype.map_rel, f.toEmbedding.map_rel]
  | imp φ ψ ihφ ihψ =>
    intro β hβα f hf hrank v a
    rw [BoundedFormulaInf.qrank_imp] at hrank
    simp only [BoundedFormulaInf.realize_imp,
      ihφ hβα hf ((Ordinal.lift_le.mpr (le_max_left _ _)).trans hrank) v a,
      ihψ hβα hf ((Ordinal.lift_le.mpr (le_max_right _ _)).trans hrank) v a]
  | all φ ih =>
    intro β hβα f hf hrank v a
    rw [BoundedFormulaInf.qrank_all] at hrank
    have hlt : Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} β :=
      (Ordinal.lift_lt.mpr (Order.lt_succ φ.qrank)).trans_le hrank
    obtain ⟨γ, hγ⟩ := Ordinal.mem_range_lift_of_le hlt.le
    have hγlt : γ < β := by rwa [← hγ, Ordinal.lift_lt] at hlt
    have hf' := hP.antitone (Order.add_one_le_of_lt hγlt) hβα hf
    have hγα : γ < α := hγlt.trans_le hβα
    simp only [BoundedFormulaInf.realize_all]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · obtain ⟨g, hg, hfg, hy⟩ := hP.back hγα f hf' y
      let x' : g.dom := g.toEquiv.symm ⟨y, hy⟩
      let v' : A → g.dom := fun x ↦ ⟨(v x : M), PartialEquiv.dom_le_dom hfg (v x).property⟩
      let a' : Fin _ → g.dom := fun i ↦ ⟨(a i : M), PartialEquiv.dom_le_dom hfg (a i).property⟩
      have hv : (fun x ↦ (f.toEquiv (v x) : N)) = fun x ↦ (g.toEquiv (v' x) : N) := funext fun x ↦
        (congrArg Subtype.val (PartialEquiv.toEquiv_inclusion_apply hfg (v x))).symm
      have haN : Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (a i) : N)) y =
          fun i ↦ (g.toEquiv (Fin.snoc (α := fun _ ↦ g.dom) a' x' i) : N) := by
        rw [snoc_map_partialEquiv hfg a x']; congr 1
        exact (congrArg Subtype.val (g.toEquiv.apply_symm_apply ⟨y, hy⟩)).symm
      have hM : φ.Realize (fun x ↦ (v' x : M))
          (fun i ↦ (Fin.snoc (α := fun _ ↦ g.dom) a' x' i : M)) := by
        dsimp only [v', a']
        simpa only [snoc_val_eq (PartialEquiv.dom_le_dom hfg) a x'] using h (x' : M)
      rw [hv, haN]; exact (ih hγα.le hg hγ.symm.le v' _).mp hM
    · obtain ⟨g, hg, hfg, hx⟩ := hP.forth hγα f hf' x
      let x' : g.dom := ⟨x, hx⟩
      let v' : A → g.dom := fun x ↦ ⟨(v x : M), PartialEquiv.dom_le_dom hfg (v x).property⟩
      let a' : Fin _ → g.dom := fun i ↦ ⟨(a i : M), PartialEquiv.dom_le_dom hfg (a i).property⟩
      have hv : (fun x ↦ (f.toEquiv (v x) : N)) = fun x ↦ (g.toEquiv (v' x) : N) := funext fun x ↦
        (congrArg Subtype.val (PartialEquiv.toEquiv_inclusion_apply hfg (v x))).symm
      have haN : Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (a i) : N)) (g.toEquiv x' : N) =
          fun i ↦ (g.toEquiv (Fin.snoc (α := fun _ ↦ g.dom) a' x' i) : N) :=
        (snoc_map_partialEquiv hfg a x').symm
      have hN := (ih hγα.le hg hγ.symm.le v' (Fin.snoc (α := fun _ ↦ g.dom) a' x')).mpr
        (by rw [← hv, ← haN]; exact h (g.toEquiv x' : N))
      dsimp only [v', a'] at hN
      simpa only [snoc_val_eq (PartialEquiv.dom_le_dom hfg) a x'] using hN
  | iSup φs ih =>
    intro β hβα f hf hrank v a
    simp only [BoundedFormulaInf.realize_iSup]
    exact exists_congr fun i ↦ ih i hβα hf ((Ordinal.lift_le.mpr
      (BoundedFormulaInf.qrank_iSup (φs := φs) ▸ Ordinal.le_iSup _ i)).trans hrank) v a
  | iInf φs ih =>
    intro β hβα f hf hrank v a
    simp only [BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun i ↦ ih i hβα hf ((Ordinal.lift_le.mpr
      (BoundedFormulaInf.qrank_iInf (φs := φs) ▸ Ordinal.le_iSup _ i)).trans hrank) v a

/-- Sentence preservation for back-and-forth sequences of partial equivalences. -/
theorem IsBackAndForthSeq.realize_sentenceInf_iff_of_qrank_le {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (M ≃ₚ[L] N)} (hP : IsBackAndForthSeq α P)
    {κ : Type uκ} (φ : L.SentenceInf κ) (hφ : Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α) :
    φ.Realize M ↔ φ.Realize N :=
  hP.toFiniteBackAndForthSeq.realize_sentenceInf_iff_of_qrank_le φ hφ

/-- Strict-rank sentence preservation for `IsBackAndForthSeq`. -/
theorem IsBackAndForthSeq.realize_sentenceInf_iff_of_qrank_lt {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (M ≃ₚ[L] N)} (hP : IsBackAndForthSeq α P)
    {κ : Type uκ} (φ : L.SentenceInf κ) (hφ : Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α) :
    φ.Realize M ↔ φ.Realize N :=
  hP.realize_sentenceInf_iff_of_qrank_le φ hφ.le

end KarpForward

section KarpConverse

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

private def TupleAgreeLe (L : Language.{u, v}) {A : Type*} {B : Type*}
    [L.Structure A] [L.Structure B] (κ : Type uκ) {n : ℕ} (β : Ordinal.{o})
    (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : L.BoundedFormulaInf κ Empty n,
    Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} β →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

private def IsoAgreeLe (κ : Type uκ) (β : Ordinal.{o}) (f : FinitePartialIso L M N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → f.dom),
    TupleAgreeLe L κ β (fun i ↦ (a i : M)) (fun i ↦ (f.toEquiv (a i) : N))

private def IsoAgreeLt (κ : Type uκ) (α : Ordinal.{o}) (f : FinitePartialIso L M N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → f.dom) (φ : L.BoundedFormulaInf κ Empty n),
    Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
      (φ.Realize Empty.elim (fun i ↦ (a i : M)) ↔
        φ.Realize Empty.elim (fun i ↦ (f.toEquiv (a i) : N)))

omit [L.Structure N] in
private theorem qrank_iInfAlong_ex_le {κ : Type uκ} {m : ℕ} {β : Ordinal.{o}}
    (cN : TauCeti.IndexCoding N κ) (ψ : N → L.BoundedFormulaInf κ Empty (m + 1))
    (hψ : ∀ y, Ordinal.lift.{o} (ψ y).qrank ≤ Ordinal.lift.{uκ} β) :
    Ordinal.lift.{o} (BoundedFormulaInf.iInfAlong cN ψ).ex.qrank ≤ Ordinal.lift.{uκ} (β + 1) := by
  rw [BoundedFormulaInf.qrank_ex, BoundedFormulaInf.iInfAlong_def, BoundedFormulaInf.qrank_iInf,
    Order.succ_eq_add_one, Ordinal.lift_add_one, Ordinal.lift_add_one,
    TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  gcongr
  refine Ordinal.iSup_le fun k ↦ ?_
  rcases hdec : cN.decode k with _ | y
  · rw [cN.pad_of_decode_none hdec, BoundedFormulaInf.qrank_top, Ordinal.lift_zero]
    exact zero_le
  · rw [cN.pad_of_decode_some hdec]; exact hψ y

private theorem sep_of_not_tupleAgreeLe {κ : Type uκ} {n : ℕ} {β : Ordinal.{o}}
    {A : Type*} {B : Type*} [L.Structure A] [L.Structure B] {u : Fin n → A} {v : Fin n → B}
    (h : ¬ TupleAgreeLe L κ β u v) :
    ∃ χ : L.BoundedFormulaInf κ Empty n,
      Ordinal.lift.{o} χ.qrank ≤ Ordinal.lift.{uκ} β ∧
      χ.Realize Empty.elim u ∧ ¬ χ.Realize Empty.elim v := by
  classical
  dsimp only [TupleAgreeLe] at h; push Not at h
  obtain ⟨φ, hrank, hφ⟩ := h
  rcases hφ with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨φ, hrank, hu, hv⟩
  · exact ⟨φ.not, by simpa only [BoundedFormulaInf.qrank_not] using hrank,
      by simpa using hu, by simpa using hv⟩

private theorem tupleAgreeLe_snoc_forth {κ : Type uκ} {n : ℕ} {β : Ordinal.{o}}
    (cN : TauCeti.IndexCoding N κ) {a : Fin n → M} {b : Fin n → N}
    (hab : TupleAgreeLe L κ (β + 1) a b) (x : M) :
    ∃ y : N, TupleAgreeLe L κ β (Fin.snoc (α := fun _ ↦ M) a x)
      (Fin.snoc (α := fun _ ↦ N) b y) := by
  classical
  by_contra hne
  choose ψ hrank hψa hψb using fun y : N ↦
    sep_of_not_tupleAgreeLe (L := L) (κ := κ) (β := β)
      (u := Fin.snoc (α := fun _ ↦ M) a x) (v := Fin.snoc (α := fun _ ↦ N) b y)
      fun h ↦ hne ⟨y, h⟩
  have hΘ := hab (BoundedFormulaInf.iInfAlong cN ψ).ex (qrank_iInfAlong_ex_le cN ψ hrank)
  simp only [BoundedFormulaInf.realize_ex, BoundedFormulaInf.realize_iInfAlong] at hΘ
  obtain ⟨y, hy⟩ := hΘ.mp ⟨x, hψa⟩
  exact hψb y (hy y)

private theorem tupleAgreeLe_snoc_back {κ : Type uκ} {n : ℕ} {β : Ordinal.{o}}
    (cN : TauCeti.IndexCoding N κ) {a : Fin n → M} {b : Fin n → N}
    (hab : TupleAgreeLe L κ (β + 1) a b) (y : N) :
    ∃ x : M, TupleAgreeLe L κ β (Fin.snoc (α := fun _ ↦ M) a x)
      (Fin.snoc (α := fun _ ↦ N) b y) := by
  classical
  by_contra hne
  choose fy hfy using tupleAgreeLe_snoc_forth cN hab
  have hsep (y' : N) : ∃ χ : L.BoundedFormulaInf κ Empty (n + 1),
      Ordinal.lift.{o} χ.qrank ≤ Ordinal.lift.{uκ} β ∧
      χ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ N) b y) ∧
      (TupleAgreeLe L κ β (Fin.snoc (α := fun _ ↦ N) b y)
        (Fin.snoc (α := fun _ ↦ N) b y') ∨
        ¬ χ.Realize Empty.elim (Fin.snoc (α := fun _ ↦ N) b y')) := by
    by_cases h : TupleAgreeLe L κ β (Fin.snoc (α := fun _ ↦ N) b y)
        (Fin.snoc (α := fun _ ↦ N) b y')
    · exact ⟨⊤, by simp only [BoundedFormulaInf.qrank_top, Ordinal.lift_zero, zero_le],
        by simp, .inl h⟩
    · obtain ⟨χ, hr, h₁, h₂⟩ := sep_of_not_tupleAgreeLe h
      exact ⟨χ, hr, h₁, .inr h₂⟩
  choose χ hrank hχy hχy' using hsep
  have hΘ := hab (BoundedFormulaInf.iInfAlong cN χ).ex (qrank_iInfAlong_ex_le cN χ hrank)
  simp only [BoundedFormulaInf.realize_ex, BoundedFormulaInf.realize_iInfAlong] at hΘ
  obtain ⟨x, hx⟩ := hΘ.mpr ⟨y, hχy⟩
  refine hne ⟨x, fun φ hφ ↦ ?_⟩
  rcases hχy' (fy x) with h | h
  · exact (hfy x φ hφ).trans (h φ hφ).symm
  · exact absurd ((hfy x _ (hrank (fy x))).mp (hx (fy x))) h

private theorem iso_extend_of_tupleAgreeLe {κ : Type uκ} {β : Ordinal.{o}}
    (f : FinitePartialIso L M N) {m : ℕ} (e : f.dom ≃ Fin m) {x : M} (hx : x ∉ f.dom)
    (y : N) (hxy : TupleAgreeLe L κ β
      (Fin.snoc (α := fun _ ↦ M) (fun i ↦ (e.symm i : M)) x)
      (Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (e.symm i) : N)) y)) :
    ∃ g : FinitePartialIso L M N, IsoAgreeLe κ β g ∧ f ≤ g ∧ x ∈ g.dom ∧ y ∈ g.cod := by
  classical
  have hy : y ∉ f.cod := by
    intro hyc
    let i : Fin m := e (f.toEquiv.symm ⟨y, hyc⟩)
    have hyeq : (f.toEquiv (e.symm i) : N) = y := by simp [i]
    have h0 : Ordinal.lift.{o} (BoundedFormulaInf.equal (L := L) (ι := κ) (α := Empty)
        (Term.var (Sum.inr i.castSucc)) (Term.var (Sum.inr (Fin.last m)))).qrank ≤
        Ordinal.lift.{uκ} β := by
      simp only [BoundedFormulaInf.qrank_equal, Ordinal.lift_zero, zero_le]
    have hreal := (hxy _ h0).mpr (by simp [hyeq])
    simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last] at hreal
    exact hx (hreal ▸ (e.symm i).property)
  let heq : SnocTermAgree f e x y := fun t₁ t₂ ↦ by
    have h0 : Ordinal.lift.{o} (BoundedFormulaInf.equal (L := L) (ι := κ) (α := Empty)
        (t₁.relabel Sum.inr) (t₂.relabel Sum.inr)).qrank ≤ Ordinal.lift.{uκ} β := by
      simp only [BoundedFormulaInf.qrank_equal, Ordinal.lift_zero, zero_le]
    simpa [Term.realize_relabel] using hxy _ h0
  let hrel : SnocRelAgree f e x y := fun R ts ↦ by
    have h0 : Ordinal.lift.{o} (BoundedFormulaInf.rel (L := L) (ι := κ) (α := Empty)
        R (fun i ↦ (ts i).relabel Sum.inr)).qrank ≤ Ordinal.lift.{uκ} β := by
      simp only [BoundedFormulaInf.qrank_rel, Ordinal.lift_zero, zero_le]
    simpa [Term.realize_relabel] using hxy _ h0
  let g := extendIsoFromSnoc f e hx hy heq hrel
  refine ⟨g, fun n c φ hφ ↦ ?_, extendIsoFromSnoc_le f e hx hy heq hrel,
    Set.mem_insert x f.dom, Set.mem_insert y f.cod⟩
  let h := extendIdx e x ∘ c
  have hM : (fun i ↦ (c i : M)) =
      Fin.snoc (α := fun _ ↦ M) (fun j ↦ (e.symm j : M)) x ∘ h :=
    funext fun i ↦ (extendIdx_val_eq e x (c i)).symm
  have hN : (fun i ↦ (g.toEquiv (c i) : N)) =
      Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (e.symm j) : N)) y ∘ h :=
    funext fun i ↦ (extendIdx_map_eq f e hx hy (c i)).symm
  rw [hM, hN, ← BoundedFormulaInf.realize_mapBound, ← BoundedFormulaInf.realize_mapBound]
  exact hxy (φ.mapBound h) (by simpa only [BoundedFormulaInf.qrank_mapBound] using hφ)

private theorem isoAgreeLe_forth {κ : Type uκ} {β : Ordinal.{o}} (cN : TauCeti.IndexCoding N κ)
    {f : FinitePartialIso L M N} (hf : IsoAgreeLe κ (β + 1) f) (x : M) :
    ∃ g : FinitePartialIso L M N, IsoAgreeLe κ β g ∧ f ≤ g ∧ x ∈ g.dom := by
  by_cases hx : x ∈ f.dom
  · exact ⟨f, fun n a φ hφ ↦ hf n a φ (hφ.trans (Ordinal.lift_le.mpr (Order.le_succ β))),
      le_rfl, hx⟩
  · have _ : Finite f.dom := f.dom_finite.to_subtype
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin f.dom
    obtain ⟨y, hy⟩ := tupleAgreeLe_snoc_forth cN (hf m e.symm) x
    obtain ⟨g, hg, hfg, hxg, _⟩ := iso_extend_of_tupleAgreeLe f e hx y hy
    exact ⟨g, hg, hfg, hxg⟩

private theorem isoAgreeLe_back {κ : Type uκ} {β : Ordinal.{o}} (cN : TauCeti.IndexCoding N κ)
    {f : FinitePartialIso L M N} (hf : IsoAgreeLe κ (β + 1) f) (y : N) :
    ∃ g : FinitePartialIso L M N, IsoAgreeLe κ β g ∧ f ≤ g ∧ y ∈ g.cod := by
  by_cases hy : y ∈ f.cod
  · exact ⟨f, fun n a φ hφ ↦ hf n a φ (hφ.trans (Ordinal.lift_le.mpr (Order.le_succ β))),
      le_rfl, hy⟩
  · have _ : Finite f.dom := f.dom_finite.to_subtype
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin f.dom
    obtain ⟨x, hx⟩ := tupleAgreeLe_snoc_back cN (hf m e.symm) y
    have hxf : x ∉ f.dom := by
      intro hxm
      let i : Fin m := e ⟨x, hxm⟩
      have h0 : Ordinal.lift.{o} (BoundedFormulaInf.equal (L := L) (ι := κ) (α := Empty)
          (Term.var (Sum.inr i.castSucc)) (Term.var (Sum.inr (Fin.last m)))).qrank ≤
          Ordinal.lift.{uκ} β := by
        simp only [BoundedFormulaInf.qrank_equal, Ordinal.lift_zero, zero_le]
      have hreal := (hx _ h0).mp (by simp [i])
      simp only [BoundedFormulaInf.realize_equal, Term.realize_var, Sum.elim_inr,
        Fin.snoc_castSucc, Fin.snoc_last] at hreal
      exact hy (hreal ▸ (f.toEquiv (e.symm i)).property)
    obtain ⟨g, hg, hfg, _, hyg⟩ := iso_extend_of_tupleAgreeLe f e hxf y hx
    exact ⟨g, hg, hfg, hyg⟩

private theorem empty_of_sentence_agree {κ : Type uκ}
    (h0 : ∀ φ : L.SentenceInf κ, φ.qrank = 0 → (φ.Realize M ↔ φ.Realize N)) :
    ∃ f : FinitePartialIso L M N, f.dom = ∅ := by
  have heq : ∀ (t₁ t₂ : L.Term (Fin 0)),
      t₁.realize (Fin.elim0 : Fin 0 → M) = t₂.realize Fin.elim0 ↔
        t₁.realize (Fin.elim0 : Fin 0 → N) = t₂.realize Fin.elim0 := fun t₁ t₂ ↦ by
    simpa [SentenceInf.realize_def, FormulaInf.realize_def, Term.realize_relabel,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using
      h0 (BoundedFormulaInf.equal (t₁.relabel Sum.inr) (t₂.relabel Sum.inr))
        BoundedFormulaInf.qrank_equal
  have hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin 0)),
      Structure.RelMap R (fun i ↦ (ts i).realize (Fin.elim0 : Fin 0 → M)) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize (Fin.elim0 : Fin 0 → N)) := fun R ts ↦ by
    simpa [SentenceInf.realize_def, FormulaInf.realize_def, Term.realize_relabel,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using
      h0 (BoundedFormulaInf.rel R (fun i ↦ (ts i).relabel Sum.inr)) BoundedFormulaInf.qrank_rel
  exact ⟨FinitePartialIso.emptyOfAtomicAgree heq hrel,
    FinitePartialIso.emptyOfAtomicAgree_dom heq hrel⟩

/-- **Karp converse direction at exact ordinal rank**: agreement on all `L_{∞ω}` sentences over
a carrier `κ` coding `N` of quantifier rank at most `α` yields a back-and-forth sequence of finite
partial isomorphisms of depth `α`. -/
theorem exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_le {κ : Type uκ}
    (cN : TauCeti.IndexCoding N κ) {α : Ordinal.{o}}
    (h : ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
      (φ.Realize M ↔ φ.Realize N)) :
    ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P := by
  let P : Ordinal.{o} → Set (FinitePartialIso L M N) := fun β ↦ { f | IsoAgreeLe κ β f }
  obtain ⟨f₀, hf₀⟩ := empty_of_sentence_agree (L := L) (M := M) (N := N) (κ := κ)
    fun φ hq ↦ h φ (by rw [hq, Ordinal.lift_zero]; exact zero_le)
  refine ⟨P, ⟨f₀, fun n a φ hφ ↦ ?_⟩, ?_, fun _ _ _ hf ↦ isoAgreeLe_forth cN hf,
      fun _ _ _ hf ↦ isoAgreeLe_back cN hf⟩
  · cases n with
    | zero =>
      simpa [SentenceInf.realize_def, FormulaInf.realize_def,
        Subsingleton.elim (fun i ↦ (a i : M)) (default : Fin 0 → M),
        Subsingleton.elim (fun i ↦ (f₀.toEquiv (a i) : N)) (default : Fin 0 → N)] using h φ hφ
    | succ _ => exact False.elim (Set.notMem_empty _ (by rw [← hf₀]; exact (a 0).property))
  · exact fun β γ hβγ _ f hf n a φ hφ ↦ hf n a φ (hφ.trans (Ordinal.lift_le.mpr hβγ))

/-- **Karp equivalence at exact ordinal rank**: existence of a depth-`α` finite back-and-forth
sequence is equivalent to agreement on `L_{∞ω}` sentences over `κ` of rank at most `α`. -/
theorem exists_isFiniteBackAndForthSeq_iff_infEquiv_qrank_le {κ : Type uκ}
    (cN : TauCeti.IndexCoding N κ) (α : Ordinal.{o}) :
    (∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P) ↔
      ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
        (φ.Realize M ↔ φ.Realize N) :=
  ⟨fun ⟨_, hP⟩ φ hφ ↦ hP.realize_sentenceInf_iff_of_qrank_le φ hφ,
    exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_le cN⟩

/-- **Karp converse at a limit ordinal**: agreement on `L_{∞ω}` sentences over `κ` of quantifier
rank strictly below a limit ordinal `α` yields a depth-`α` finite back-and-forth sequence. -/
theorem exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_lt {κ : Type uκ}
    (cN : TauCeti.IndexCoding N κ) {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    (h : ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
      (φ.Realize M ↔ φ.Realize N)) :
    ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P := by
  let P : Ordinal.{o} → Set (FinitePartialIso L M N) :=
    fun β ↦ { f | if β < α then IsoAgreeLe κ β f else IsoAgreeLt κ α f }
  obtain ⟨f₀, hf₀⟩ := empty_of_sentence_agree (L := L) (M := M) (N := N) (κ := κ) fun φ hq ↦ by
    have hlt : Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α := by
      have hp := Ordinal.lift_lt.{uκ}.mpr hα.pos
      rw [Ordinal.lift_zero] at hp
      rwa [hq, Ordinal.lift_zero]
    exact h φ hlt
  refine ⟨P, ⟨f₀, ?_⟩, ?_, ?_, ?_⟩
  · simp only [P, Set.mem_ofPred_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl α)]
    intro n a φ hφ
    cases n with
    | zero =>
      simpa [SentenceInf.realize_def, FormulaInf.realize_def,
        Subsingleton.elim (fun i ↦ (a i : M)) (default : Fin 0 → M),
        Subsingleton.elim (fun i ↦ (f₀.toEquiv (a i) : N)) (default : Fin 0 → N)] using h φ hφ
    | succ _ => exact False.elim (Set.notMem_empty _ (by rw [← hf₀]; exact (a 0).property))
  · intro β γ hβγ hγα f hf
    simp only [P, Set.mem_ofPred_eq] at hf ⊢
    by_cases hγlt : γ < α
    · simp only [hγlt, ↓reduceIte, hβγ.trans_lt hγlt] at hf ⊢
      exact fun n a φ hφ ↦ hf n a φ (hφ.trans (Ordinal.lift_le.mpr hβγ))
    · have hγαeq : γ = α := le_antisymm hγα (not_lt.mp hγlt)
      subst hγαeq
      simp only [lt_irrefl, ↓reduceIte] at hf
      split_ifs with hβα
      · exact fun n a φ hφ ↦ hf n a φ (hφ.trans_lt (Ordinal.lift_lt.mpr hβα))
      · exact hf
  · intro β hβ f hf x
    simp only [P, Set.mem_ofPred_eq, hα.add_one_lt hβ, ↓reduceIte, hβ] at hf ⊢
    exact isoAgreeLe_forth cN hf x
  · intro β hβ f hf y
    simp only [P, Set.mem_ofPred_eq, hα.add_one_lt hβ, ↓reduceIte, hβ] at hf ⊢
    exact isoAgreeLe_back cN hf y

/-- **Karp equivalence at a limit ordinal**: existence of a depth-`α` finite back-and-forth
sequence is equivalent to agreement on `L_{∞ω}` sentences over `κ` of rank below `α`. -/
theorem exists_isFiniteBackAndForthSeq_iff_infEquiv_qrank_lt {κ : Type uκ}
    (cN : TauCeti.IndexCoding N κ) {α : Ordinal.{o}} (hα : Order.IsSuccLimit α) :
    (∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P) ↔
      ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
        (φ.Realize M ↔ φ.Realize N) :=
  ⟨fun ⟨_, hP⟩ φ hφ ↦ hP.realize_sentenceInf_iff_of_qrank_lt φ hφ,
    exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_lt cN hα⟩

end KarpConverse

section BFEquivBridge

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

private theorem isFiniteBackAndForthSeq_bfEquiv_tuple [L.IsRelational] {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P) :
    ∀ {β : Ordinal.{o}}, β ≤ α → ∀ {f : FinitePartialIso L M N}, f ∈ P β →
      ∀ {n : ℕ} (a : Fin n → f.dom),
        TauCeti.BFEquiv (L := L) β n (fun i ↦ (a i : M)) (fun i ↦ (f.toEquiv (a i) : N)) := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro _ f _ n a
    refine TauCeti.BFEquiv.zero.mpr ((TauCeti.sameAtomicType_iff _ _).mpr ⟨fun i j ↦ ?_,
      fun {k} R g ↦ ?_⟩)
    · exact f.map_term_eq a (.var i) (.var j)
    · exact f.map_rel R a (fun i ↦ .var (g i))
  | add_one β ih =>
    intro hβα f hf n a
    have hβ : β < α := (Order.lt_succ β).trans_le hβα
    refine (TauCeti.BFEquiv.add_one β _ _).mpr
      ⟨ih hβ.le (hP.antitone (Order.le_succ β) hβα hf) a, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨g, hg, hfg, hx⟩ := hP.forth hβ f hf x
      refine ⟨(g.toEquiv ⟨x, hx⟩ : N), ?_⟩
      have hbf := ih hβ.le hg (Fin.snoc (α := fun _ ↦ g.dom)
        (fun j ↦ ⟨(a j : M), hfg.1 (a j).property⟩) ⟨x, hx⟩)
      rwa [snoc_val_eq hfg.1 a ⟨x, hx⟩, snoc_map_eq hfg a ⟨x, hx⟩] at hbf
    · obtain ⟨g, hg, hfg, hy⟩ := hP.back hβ f hf y
      let x' : g.dom := g.toEquiv.symm ⟨y, hy⟩
      refine ⟨(x' : M), ?_⟩
      have hbf := ih hβ.le hg (Fin.snoc (α := fun _ ↦ g.dom)
        (fun j ↦ ⟨(a j : M), hfg.1 (a j).property⟩) x')
      have hy' : (g.toEquiv x' : N) = y := congrArg Subtype.val (g.toEquiv.apply_symm_apply ⟨y, hy⟩)
      rwa [snoc_val_eq hfg.1 a x', snoc_map_eq hfg a x', hy'] at hbf
  | limit β hβ ih =>
    intro hβα f hf n a
    exact (TauCeti.BFEquiv.limit hβ _ _).mpr fun γ hγ ↦
      ih γ hγ (hγ.le.trans hβα) (hP.antitone hγ.le hβα hf) a

/-- In a relational language, a depth-`α` finite back-and-forth sequence yields `TauCeti.BFEquiv`
at level `α` on the empty tuples. -/
theorem IsFiniteBackAndForthSeq.bfEquiv [L.IsRelational] {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P) :
    TauCeti.BFEquiv (L := L) α 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  obtain ⟨f, hf⟩ := hP.nonempty
  simpa only [Subsingleton.elim (fun i ↦ ((Fin.elim0 : Fin 0 → f.dom) i : M)) Fin.elim0,
    Subsingleton.elim (fun i ↦ (f.toEquiv ((Fin.elim0 : Fin 0 → f.dom) i) : N)) Fin.elim0] using
    isFiniteBackAndForthSeq_bfEquiv_tuple hP le_rfl hf (Fin.elim0 : Fin 0 → f.dom)

private theorem relTerm_eq_var [L.IsRelational] {n : ℕ} (t : L.Term (Fin n)) :
    ∃ i : Fin n, t = Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func fn _ => exact isEmptyElim fn

private def toGraphExpansionIso (f : FinitePartialIso L M N) :
    @FinitePartialIso L.graphLanguage M N (graphExpansion L M) (graphExpansion L N) :=
  let _ := graphExpansion L M; let _ := graphExpansion L N
  { dom := f.dom, cod := f.cod, dom_finite := f.dom_finite, toEquiv := f.toEquiv
    map_term_eq {n} a t₁ t₂ := by
      obtain ⟨i, rfl⟩ := relTerm_eq_var t₁; obtain ⟨j, rfl⟩ := relTerm_eq_var t₂
      exact f.map_term_eq a (.var i) (.var j)
    map_rel {n l} R a ts := by
      choose g hg using fun i ↦ relTerm_eq_var (ts i)
      obtain rfl : ts = fun i ↦ Term.var (g i) := funext hg
      cases R with
      | base R' =>
        rw [graphExpansion_relMap_base, graphExpansion_relMap_base]
        exact f.map_rel R' a (fun i ↦ .var (g i))
      | graph fn =>
        rw [graphExpansion_relMap_graph, graphExpansion_relMap_graph]
        exact f.map_term_eq a (.func fn fun i ↦ .var (g i.castSucc)) (.var (g (Fin.last _))) }

/-- For an arbitrary language `L`, a depth-`α` finite back-and-forth sequence yields
`TauCeti.BFEquiv` at level `α` on the graph-expanded structures `graphExpansion L M` and
`graphExpansion L N`. -/
theorem IsFiniteBackAndForthSeq.bfEquiv_graphExpansion {α : Ordinal.{o}}
    {P : Ordinal.{o} → Set (FinitePartialIso L M N)} (hP : IsFiniteBackAndForthSeq α P) :
    @TauCeti.BFEquiv L.graphLanguage _ M N (graphExpansion L M) (graphExpansion L N)
      α 0 Fin.elim0 Fin.elim0 := by
  let _ := graphExpansion L M; let _ := graphExpansion L N
  let Q : Ordinal.{o} →
      Set (@FinitePartialIso L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)) :=
    fun β ↦ toGraphExpansionIso '' P β
  have hQ : IsFiniteBackAndForthSeq α Q :=
    { nonempty := let ⟨f, hf⟩ := hP.nonempty; ⟨toGraphExpansionIso f, f, hf, rfl⟩
      antitone := fun β γ hβγ hγα _ ⟨f, hf, hfeq⟩ ↦ ⟨f, hP.antitone hβγ hγα hf, hfeq⟩
      forth := fun β hβ _ ⟨f, hf, hfe⟩ x ↦ by
        obtain ⟨g, hg, hfg, hx⟩ := hP.forth hβ f hf x
        refine ⟨toGraphExpansionIso g, ⟨g, hg, rfl⟩, ?_, hx⟩
        rw [← hfe]; exact ⟨hfg.1, hfg.2⟩
      back := fun β hβ _ ⟨f, hf, hfe⟩ y ↦ by
        obtain ⟨g, hg, hfg, hy⟩ := hP.back hβ f hf y
        refine ⟨toGraphExpansionIso g, ⟨g, hg, rfl⟩, ?_, hy⟩
        rw [← hfe]; exact ⟨hfg.1, hfg.2⟩ }
  exact hQ.bfEquiv

/-- In a relational language, `TauCeti.BFEquiv` at depth `α` on the empty tuples yields a
depth-`α` finite back-and-forth sequence. -/
theorem exists_isFiniteBackAndForthSeq_of_bfEquiv [L.IsRelational] {α : Ordinal.{o}}
    (h : TauCeti.BFEquiv (L := L) α 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) :
    ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P := by
  classical
  let P : Ordinal.{o} → Set (FinitePartialIso L M N) := fun β ↦
    { f | ∀ (n : ℕ) (a : Fin n → f.dom),
      TauCeti.BFEquiv (L := L) β n (fun i ↦ (a i : M)) (fun i ↦ (f.toEquiv (a i) : N)) }
  have heq : ∀ (t₁ t₂ : L.Term (Fin 0)),
      t₁.realize (Fin.elim0 : Fin 0 → M) = t₂.realize Fin.elim0 ↔
        t₁.realize (Fin.elim0 : Fin 0 → N) = t₂.realize Fin.elim0 := fun t₁ _ ↦ by
    obtain ⟨i, _⟩ := relTerm_eq_var t₁; exact Fin.elim0 i
  have hrel : ∀ {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin 0)),
      Structure.RelMap R (fun i ↦ (ts i).realize (Fin.elim0 : Fin 0 → M)) ↔
        Structure.RelMap R (fun i ↦ (ts i).realize (Fin.elim0 : Fin 0 → N)) := fun {l} R ts ↦
    match l with
    | 0 => by
      have h1 : (fun i : Fin 0 ↦ (ts i).realize (Fin.elim0 : Fin 0 → M)) = Fin.elim0 ∘ Fin.elim0 :=
        Subsingleton.elim _ _
      have h2 : (fun i : Fin 0 ↦ (ts i).realize (Fin.elim0 : Fin 0 → N)) = Fin.elim0 ∘ Fin.elim0 :=
        Subsingleton.elim _ _
      rw [h1, h2]
      exact h.sameAtomicType.rel_iff R Fin.elim0
    | _ + 1 => by obtain ⟨i, _⟩ := relTerm_eq_var (ts 0); exact Fin.elim0 i
  let f₀ := FinitePartialIso.emptyOfAtomicAgree heq hrel
  have extendStep : ∀ {β : Ordinal.{o}} {f : FinitePartialIso L M N} {m : ℕ} (e : f.dom ≃ Fin m)
      {x : M} (hx : x ∉ f.dom) (y : N),
      TauCeti.BFEquiv (L := L) β (m + 1)
        (Fin.snoc (α := fun _ ↦ M) (fun i ↦ (e.symm i : M)) x)
        (Fin.snoc (α := fun _ ↦ N) (fun i ↦ (f.toEquiv (e.symm i) : N)) y) →
      ∃ g ∈ P β, f ≤ g ∧ x ∈ g.dom ∧ y ∈ g.cod := by
    intro β f m e x hx y hxy
    have hy : y ∉ f.cod := by
      intro hyc; let i : Fin m := e (f.toEquiv.symm ⟨y, hyc⟩)
      have hxeq := (hxy.sameAtomicType.eq_iff i.castSucc (Fin.last m)).mpr (by simp [i])
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hxeq
      exact hx (hxeq ▸ (e.symm i).property)
    have hsat := hxy.sameAtomicType
    let heqt : SnocTermAgree f e x y := by
      intro t₁ t₂
      obtain ⟨i, rfl⟩ := relTerm_eq_var t₁; obtain ⟨j, rfl⟩ := relTerm_eq_var t₂
      exact hsat.eq_iff i j
    let hrelt : SnocRelAgree f e x y := by
      intro l R ts
      choose g hg using fun i ↦ relTerm_eq_var (ts i)
      obtain rfl : ts = fun i ↦ Term.var (g i) := funext hg
      exact hsat.rel_iff R g
    let g := extendIsoFromSnoc f e hx hy heqt hrelt
    refine ⟨g, fun n c ↦ ?_, extendIsoFromSnoc_le f e hx hy heqt hrelt,
      Set.mem_insert x f.dom, Set.mem_insert y f.cod⟩
    have hM : (fun i ↦ (c i : M)) =
        Fin.snoc (α := fun _ ↦ M) (fun j ↦ (e.symm j : M)) x ∘ (extendIdx e x ∘ c) :=
      funext fun i ↦ (extendIdx_val_eq e x (c i)).symm
    have hN : (fun i ↦ (g.toEquiv (c i) : N)) =
        Fin.snoc (α := fun _ ↦ N) (fun j ↦ (f.toEquiv (e.symm j) : N)) y ∘
          (extendIdx e x ∘ c) :=
      funext fun i ↦ (extendIdx_map_eq f e hx hy (c i)).symm
    rw [hM, hN]; exact hxy.comp (extendIdx e x ∘ c)
  refine ⟨P, ⟨f₀, fun n a ↦ ?_⟩, fun _ _ hβγ _ _ hf n a ↦ (hf n a).mono hβγ, ?_, ?_⟩
  · cases n with
    | zero => simpa [Subsingleton.elim (fun i ↦ (a i : M)) Fin.elim0,
        Subsingleton.elim (fun i ↦ (f₀.toEquiv (a i) : N)) Fin.elim0] using h
    | succ _ =>
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp
        (FinitePartialIso.emptyOfAtomicAgree_dom heq hrel) (a 0).val (a 0).property)
  · intro β _ f hf x
    by_cases hx : x ∈ f.dom
    · exact ⟨f, fun n a ↦ (hf n a).mono (Order.le_succ β), le_rfl, hx⟩
    · have _ : Finite f.dom := f.dom_finite.to_subtype
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin f.dom
      obtain ⟨y, hy⟩ := ((TauCeti.BFEquiv.add_one β _ _).mp (hf m e.symm)).2.1 x
      obtain ⟨g, hg, hfg, hxg, _⟩ := extendStep e hx y hy; exact ⟨g, hg, hfg, hxg⟩
  · intro β _ f hf y
    by_cases hy : y ∈ f.cod
    · exact ⟨f, fun n a ↦ (hf n a).mono (Order.le_succ β), le_rfl, hy⟩
    · have _ : Finite f.dom := f.dom_finite.to_subtype
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin f.dom
      obtain ⟨x, hx⟩ := ((TauCeti.BFEquiv.add_one β _ _).mp (hf m e.symm)).2.2 y
      have hxf : x ∉ f.dom := by
        intro hxm; let i : Fin m := e ⟨x, hxm⟩
        have hyeq := (hx.sameAtomicType.eq_iff i.castSucc (Fin.last m)).mp (by simp [i])
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hyeq
        exact hy (hyeq ▸ (f.toEquiv (e.symm i)).property)
      obtain ⟨g, hg, hfg, _, hyg⟩ := extendStep e hxf y hx; exact ⟨g, hg, hfg, hyg⟩

/-- In a relational language, `TauCeti.BFEquiv` at depth `α` on the empty tuples holds if and
only if there exists a depth-`α` finite back-and-forth sequence. -/
theorem bfEquiv_iff_exists_isFiniteBackAndForthSeq [L.IsRelational] {α : Ordinal.{o}} :
    TauCeti.BFEquiv (L := L) α 0 (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P :=
  ⟨exists_isFiniteBackAndForthSeq_of_bfEquiv, fun ⟨_, hP⟩ ↦ hP.bfEquiv⟩

end BFEquivBridge

section SharpnessWitnesses

/-- In any relational language without 0-ary relations, `Empty` and `Unit` admit a depth-`0`
finite back-and-forth sequence. -/
theorem exists_isFiniteBackAndForthSeq_zero_empty_unit {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] [L.Structure Empty] [L.Structure Unit] :
    ∃ P : Ordinal.{o} → Set (FinitePartialIso L Empty Unit),
      IsFiniteBackAndForthSeq (0 : Ordinal.{o}) P := by
  refine ⟨fun _ ↦ {FinitePartialIso.empty}, ⟨FinitePartialIso.empty, rfl⟩,
    fun _ _ _ _ ↦ Set.Subset.rfl, fun _ hβ ↦ ?_, fun _ hβ ↦ ?_⟩ <;>
    exact False.elim (not_lt_of_ge zero_le hβ)

/-- `Empty` and `Unit` admit no depth-`1` finite back-and-forth sequence in any language. -/
theorem not_exists_isFiniteBackAndForthSeq_one_empty_unit {L : Language.{u, v}}
    [L.Structure Empty] [L.Structure Unit] :
    ¬ ∃ P : Ordinal.{o} → Set (FinitePartialIso L Empty Unit),
      IsFiniteBackAndForthSeq (1 : Ordinal.{o}) P := by
  rintro ⟨P, hP⟩; obtain ⟨f, hf⟩ := hP.nonempty
  have hf' : f ∈ P ((0 : Ordinal.{o}) + 1) := by simpa only [zero_add] using hf
  obtain ⟨g, _, _, hy⟩ := hP.back (zero_lt_one : (0 : Ordinal.{o}) < 1) f hf' ()
  exact isEmptyElim (g.toEquiv.symm ⟨(), hy⟩).val

/-- `Empty` and `Unit` admit no depth-`1` back-and-forth sequence of partial equivalences in any
language. -/
theorem not_exists_isBackAndForthSeq_one_empty_unit {L : Language.{u, v}}
    [L.Structure Empty] [L.Structure Unit] :
    ¬ ∃ P : Ordinal.{o} → Set (Empty ≃ₚ[L] Unit),
      IsBackAndForthSeq (1 : Ordinal.{o}) P := by
  rintro ⟨P, hP⟩; obtain ⟨f, hf⟩ := hP.nonempty
  have hf' : f ∈ P ((0 : Ordinal.{o}) + 1) := by simpa only [zero_add] using hf
  obtain ⟨g, _, _, hy⟩ := hP.back (zero_lt_one : (0 : Ordinal.{o}) < 1) f hf' ()
  exact isEmptyElim (g.toEquiv.symm ⟨(), hy⟩).val

private def singletonEmptyIso (y : Fin 2) :
    @FinitePartialIso Language.empty (Fin 1) (Fin 2)
      Language.emptyStructure Language.emptyStructure :=
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 1))
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 2))
  { dom := {(0 : Fin 1)}, cod := {y}, dom_finite := Set.finite_singleton _
    toEquiv :=
      { toFun := fun _ ↦ ⟨y, Set.mem_singleton y⟩
        invFun := fun _ ↦ ⟨0, Set.mem_singleton 0⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Subsingleton.elim x 0).symm
        right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by simpa using hw.symm) }
    map_term_eq {n} a t₁ t₂ := by
      obtain ⟨i, rfl⟩ := relTerm_eq_var (L := Language.empty) t₁
      obtain ⟨j, rfl⟩ := relTerm_eq_var (L := Language.empty) t₂
      simp [Subsingleton.elim (a i) (a j)]
    map_rel R := isEmptyElim R }

/-- In `Language.empty`, `Fin 1` and `Fin 2` admit a depth-`1` finite back-and-forth sequence. -/
theorem exists_isFiniteBackAndForthSeq_one_fin1_fin2 :
    ∃ P : Ordinal.{o} → Set (@FinitePartialIso Language.empty (Fin 1) (Fin 2)
        Language.emptyStructure Language.emptyStructure),
      @IsFiniteBackAndForthSeq Language.empty (Fin 1) (Fin 2)
        Language.emptyStructure Language.emptyStructure (1 : Ordinal.{o}) P := by
  classical
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 1))
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 2))
  let emp := @FinitePartialIso.empty Language.empty (Fin 1) (Fin 2)
    Language.emptyStructure Language.emptyStructure _ _
  let P : Ordinal.{o} → Set (@FinitePartialIso Language.empty (Fin 1) (Fin 2)
      Language.emptyStructure Language.emptyStructure) := fun β ↦ if β = 0 then Set.univ else {emp}
  refine ⟨P, ⟨emp, by simp [P]⟩, ?_, ?_, ?_⟩
  · intro β γ hβγ _ f hf
    by_cases hβ0 : β = 0
    · simp [P, hβ0]
    · have hγ0 : γ ≠ 0 := fun h ↦ hβ0 (le_antisymm (h ▸ hβγ) zero_le)
      simpa [P, hβ0, hγ0] using hf
  · intro β hβ f hf x
    have hβ0 : β = 0 := le_antisymm
      (Order.lt_succ_iff.mp (by simpa only [Order.succ_eq_add_one, zero_add] using hβ)) zero_le
    subst hβ0; simp only [zero_add, P, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at hf
    rcases hf with rfl
    exact ⟨singletonEmptyIso 0, by simp [P], FinitePartialIso.empty_le _,
      by simp [singletonEmptyIso, Subsingleton.elim x 0]⟩
  · intro β hβ f hf y
    have hβ0 : β = 0 := le_antisymm
      (Order.lt_succ_iff.mp (by simpa only [Order.succ_eq_add_one, zero_add] using hβ)) zero_le
    subst hβ0; simp only [zero_add, P, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at hf
    rcases hf with rfl
    exact ⟨singletonEmptyIso y, by simp [P], FinitePartialIso.empty_le _,
      by simp [singletonEmptyIso]⟩

/-- In `Language.empty`, `Fin 1` and `Fin 2` admit no depth-`2` finite back-and-forth sequence. -/
theorem not_exists_isFiniteBackAndForthSeq_two_fin1_fin2 :
    ¬ ∃ P : Ordinal.{o} → Set (@FinitePartialIso Language.empty (Fin 1) (Fin 2)
        Language.emptyStructure Language.emptyStructure),
      @IsFiniteBackAndForthSeq Language.empty (Fin 1) (Fin 2)
        Language.emptyStructure Language.emptyStructure (2 : Ordinal.{o}) P := by
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 1))
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 2))
  rintro ⟨P, hP⟩; obtain ⟨f, hf⟩ := hP.nonempty
  obtain ⟨g, hg, _, hgdom⟩ := hP.forth (one_lt_two : (1 : Ordinal.{o}) < 2) f
    (by rwa [one_add_one_eq_two]) (0 : Fin 1)
  let y₀ : Fin 2 := (g.toEquiv ⟨0, hgdom⟩ : Fin 2)
  let y : Fin 2 := if y₀ = 0 then 1 else 0
  have hyne : y ≠ y₀ := by dsimp only [y]; split_ifs with h <;> simp [h, Ne.symm]
  obtain ⟨h, _, hgh, hy⟩ := hP.back (zero_lt_two : (0 : Ordinal.{o}) < 2) g (by rwa [zero_add]) y
  have hsub : (⟨(0 : Fin 1), FinitePartialIso.dom_le_dom hgh hgdom⟩ : h.dom) =
      h.toEquiv.symm ⟨y, hy⟩ := Subtype.ext (Subsingleton.elim _ _)
  have heq : (h.toEquiv ⟨(0 : Fin 1), FinitePartialIso.dom_le_dom hgh hgdom⟩ : Fin 2) = y := by
    rw [hsub]; exact congrArg Subtype.val (h.toEquiv.apply_symm_apply ⟨y, hy⟩)
  rw [FinitePartialIso.toEquiv_apply_of_le hgh hgdom] at heq; exact hyne heq.symm

end SharpnessWitnesses

end FirstOrder.Language
