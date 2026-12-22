module

public import PaperLib.Algebra.Universal.Modularity.Maltsev

/-!
# Congruence Three-Permutability and Pointed Weak Regularity

This module develops Maltsev characterizations of congruence `3`-permutable varieties
(Hagemann–Mitschke) and pointed weakly regular varieties (Csákány–Fichtner) over
`FirstOrder.Language`, implemented in `PaperLib.Algebra.Universal.CongruencePermutability.Basic`
under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.IsThreePermutable`,
  `PaperLib.FirstOrder.Language.IsThreePermutableClass`: congruence `3`-permutability
  `(θ ∘ φ) ∘ θ = (φ ∘ θ) ∘ φ` for an `L`-structure and for a class of bundled `L`-structures.
- `PaperLib.FirstOrder.Language.IsThreePermutableTermsOn`,
  `PaperLib.FirstOrder.Language.IsThreePermutableTerms`,
  `PaperLib.FirstOrder.Language.threePermDayTerms`: Hagemann–Mitschke ternary terms and the
  associated explicit length-`4` Day shifting term sequence.
- `PaperLib.FirstOrder.Language.Congruence.constClass`,
  `PaperLib.FirstOrder.Language.IsWeaklyRegularAt`,
  `PaperLib.FirstOrder.Language.IsWeaklyRegularClassAt`,
  `PaperLib.FirstOrder.Language.IsWeaklyRegularAt.constClassOrderEmbedding`: constant congruence
  classes `[c]_θ`, pointed weak regularity at a closed term `c`, and its order embedding into
  `Set M`.
- `PaperLib.FirstOrder.Language.IsWeakRegularityTermSeqOn`,
  `PaperLib.FirstOrder.Language.IsWeakRegularityTermSeq`: Csákány–Fichtner binary term sequences
  characterizing equality via simultaneous evaluation to `c`.
- `PaperLib.FirstOrder.Language.PointedBinOp`, `PaperLib.FirstOrder.Language.pointedBinLanguage`,
  `PaperLib.FirstOrder.Language.pointedConstTerm`, `PaperLib.FirstOrder.Language.pointedBinTerm`,
  `PaperLib.FirstOrder.Language.BoolImp`, `PaperLib.FirstOrder.Language.boolImpSub3`,
  `PaperLib.FirstOrder.Language.Fin3JoinTop`, `PaperLib.FirstOrder.Language.fin3JoinCollapseHom`:
  pointed binary signature, Tarski implication algebras, and bounded join-semilattice countermodel.

## Main results

- `PaperLib.FirstOrder.Language.{IsThreePermutable.of_le, IsThreePermutable.of_permutes,`
  `IsThreePermutable.sup_rel_iff, isThreePermutable_iff_sup_rel, IsThreePermutable.of_surjective,`
  `IsThreePermutable.isCongruenceModular, IsThreePermutableClass.isCongruenceModularClass}`:
  structural properties of congruence `3`-permutability, three-fold join collapse, and Jónsson's
  `3`-permutable modularity theorem.
- `PaperLib.FirstOrder.Language.{IsThreePermutableTermsOn.isThreePermutable,`
  `IsThreePermutableTermsOn.isDayTermSeqOn, isThreePermutableClass_classHSP_iff,`
  `IsEquationalVariety.isThreePermutableClass_iff}`: single-structure sufficiency, explicit Day
  terms, and the Hagemann–Mitschke Maltsev theorem.
- `PaperLib.FirstOrder.Language.{IsWeaklyRegularAt.le_iff_constClass_subset,`
  `isWeaklyRegularAt_iff_le_iff_constClass_subset, IsWeaklyRegularAt.of_surjective,`
  `Congruence.rel_iff_forall_realize_mem_constClass, isWeaklyRegularAt_of_quotient_terms,`
  `IsEquationalVariety.isWeaklyRegularClassAt_iff, isWeaklyRegularClassAt_classHSP_iff}`:
  order-embedding criterion, quotient sufficiency, and the Csákány–Fichtner Maltsev theorem.
- `PaperLib.FirstOrder.Language.{isThreePermutableClass_ringClass,`
  `isWeaklyRegularClassAt_ringClass_zero, isThreePermutableClass_classHSP_boolXor,`
  `isThreePermutableClass_classHSP_boolImp, isWeaklyRegularClassAt_classHSP_boolImp,`
  `not_permutes_boolImpSub3, not_isThreePermutable_empty_fin4, isThreePermutable_empty_fin3,`
  `not_isThreePermutableTermsOn_empty_fin3, not_isWeaklyRegularAt_fin3JoinTop,`
  `not_isWeakRegularityTermSeqOn_fin3JoinTop, not_isWeakRegularityTermSeq_classHSP_fin3JoinTop}`:
  positive benchmarks, strict `3`-permutability witness, and separating countermodels.

## References

- J. Hagemann and A. Mitschke, *On `n`-permutable congruences*, Algebra Universalis **3** (1973),
  8–12, `doi:10.1007/bf02945100`.
- B. Csákány, *Characterizations of regular varieties*, Acta Sci. Math. (Szeged) **31** (1970),
  187–189.
- K. Fichtner, *Eine Bemerkung über Mannigfaltigkeiten universeller Algebren mit Idealen*,
  Monatsb. Deutsch. Akad. Wiss. Berlin **12** (1970), 21–25.
- I. Chajda, G. Eigenthaler, and H. Länger, *Congruence Classes in Universal Algebra*, Research
  and Exposition in Mathematics **26**, Heldermann Verlag, Lemgo, 2003.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics **78**, Springer, 1981, `doi:10.1007/978-1-4613-8130-3`.
* Ivan Chajda, Helmut Länger, *Join-semilattices whose principal filters are pseudocomplemented
  lattices*, arXiv:2105.07276 (2021) (source licensed under CC BY 4.0).

## Tags

universal algebra, congruence permutability, Hagemann-Mitschke theorem, weak regularity,
Csakany-Fichtner theorem
-/

public section
universe u v w w'
namespace PaperLib.FirstOrder.Language
open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder.Language
open CategoryTheory (Bundled)
section Helpers
private def finFreeMap {L : Language.{u, v}} (K : Set (Bundled.{max u w} L.Structure)) {k : ℕ}
    (r : ℕ) (τ : Fin k → Fin r) :
    FreeAlgebra K (ULift.{max u w} (Fin k)) →[L] FreeAlgebra K (ULift.{max u w} (Fin r)) :=
  FreeAlgebra.lift (fun _ _ ht ↦ FreeAlgebra.satisfiesEquation_of_equationalCongruence _ ht)
    (FreeAlgebra.iot K _ ∘ fun i ↦ ULift.up (τ i.down))

private lemma satisfiesEq_relabel_of_ker {L : Language.{u, v}}
    {K : Set (Bundled.{max u w} L.Structure)} {k r : ℕ} (τ : Fin k → Fin r)
    {s₁ s₂ : L.Term (ULift.{max u w} (Fin k))} {A : Bundled.{max u w} L.Structure} (hA : A ∈ K)
    (h : Congruence.ker (finFreeMap K r τ) (FreeAlgebra.quotMk K _ s₁)
      (FreeAlgebra.quotMk K _ s₂)) :
    SatisfiesEquation A ((s₁.relabel ULift.down).relabel τ)
      ((s₂.relabel ULift.down).relabel τ) := by
  rw [Congruence.ker_rel, finFreeMap, FreeAlgebra.lift_quotMk, FreeAlgebra.lift_quotMk,
    ← Term.realize_relabel, ← Term.realize_relabel, FreeAlgebra.realize_iot,
    FreeAlgebra.realize_iot] at h
  exact satisfiesEquation_iff.mpr fun ν ↦ by
    simpa only [Term.realize_relabel, Function.comp_def] using
      FreeAlgebra.quotMk_eq_iff.mp h A hA (ν ∘ ULift.down)

private lemma forall_finEqs_mem_classHSP {L : Language.{u, v}} {E : Set L.FinEquation}
    {K : Set (Bundled.{w} L.Structure)} (hK : ∀ A ∈ K, ∀ e ∈ E, SatisfiesEquation A e.2.1 e.2.2)
    {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) :
    ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦
  mem_modelsFinEquations_iff.mp (classHSP_subset_modelsFinEquations_finEquationalTheory K hB)
    e (mem_finEquationalTheory_iff.mpr fun A hA ↦ hK A hA e he)

private lemma hom_realize_closed_term {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) (c : L.Term Empty) :
    f (c.realize Empty.elim) = c.realize Empty.elim := by
  rw [← HomClass.realize_term f]; congr 1; funext e; exact e.elim

private lemma hom_comp_fin2 {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) (x y : M) : (f ∘ ![x, y]) = ![f x, f y] := by
  funext j; fin_cases j <;> rfl

private lemma term_realize_pi {L : Language.{u, v}} {ι : Type*} {A : ι → Type w}
    [∀ j, L.Structure (A j)] {α : Type*} (s : L.Term α) (v : α → ∀ j, A j) (j : ι) :
    s.realize v j = s.realize (fun a ↦ v a j) := by
  induction s with
  | var _ => rfl
  | func f ts ih =>
    change Structure.funMap f (fun i ↦ (ts i).realize v j) = _
    exact congrArg (Structure.funMap f) (funext ih)
end Helpers

/-! ### Part A: Congruence Three-Permutability and the Hagemann–Mitschke Theorem -/

section ThreePermutability
/-- An `L`-structure `M` is *congruence `3`-permutable* if `(θ ∘ φ) ∘ θ = (φ ∘ θ) ∘ φ` for all
`θ, φ : L.Congruence M`. -/
@[expose] def IsThreePermutable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ θ φ : L.Congruence M, Relation.Comp (θ.relComp φ) θ = Relation.Comp (φ.relComp θ) φ

theorem isThreePermutable_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsThreePermutable L M =
      ∀ θ φ : L.Congruence M, Relation.Comp (θ.relComp φ) θ = Relation.Comp (φ.relComp θ) φ := rfl

@[grind =] theorem isThreePermutable_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsThreePermutable L M ↔
      ∀ θ φ : L.Congruence M, Relation.Comp (θ.relComp φ) θ = Relation.Comp (φ.relComp θ) φ :=
  Iff.rfl

/-- A class `K` of bundled `L`-structures is *congruence `3`-permutable* if every `A ∈ K` is. -/
@[expose] def IsThreePermutableClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    Prop :=
  ∀ A ∈ K, IsThreePermutable L A

theorem isThreePermutableClass_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    IsThreePermutableClass K = ∀ A ∈ K, IsThreePermutable L A := rfl

@[grind =] theorem isThreePermutableClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsThreePermutableClass K ↔ ∀ A ∈ K, IsThreePermutable L A := Iff.rfl

section SingleThreePermutable
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Symmetric one-sided reduction: `(θ ∘ φ) ∘ θ ≤ (φ ∘ θ) ∘ φ` for all `θ, φ` suffices. -/
theorem IsThreePermutable.of_le
    (h : ∀ θ φ : L.Congruence M, Relation.Comp (θ.relComp φ) θ ≤ Relation.Comp (φ.relComp θ) φ) :
    IsThreePermutable L M := fun θ φ ↦ le_antisymm (h θ φ) (h φ θ)

/-- Every congruence `2`-permutable `L`-structure (`∀ θ φ, θ.Permutes φ`) is `3`-permutable. -/
theorem IsThreePermutable.of_permutes (h : ∀ θ φ : L.Congruence M, θ.Permutes φ) :
    IsThreePermutable L M :=
  of_le fun θ φ a d ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ by
    obtain ⟨u, hbu, hud⟩ := (Congruence.permutes_iff.mp (h φ θ) b d).mp ⟨c, hbc, hcd⟩
    exact ⟨u, ⟨a, φ.refl a, θ.trans hab hbu⟩, hud⟩

/-- **Three-Fold Relational Join Formula**: under `IsThreePermutable L M`, `θ ⊔ φ = (θ ∘ φ) ∘ θ`. -/
theorem IsThreePermutable.sup_rel_iff (h : IsThreePermutable L M) (θ φ : L.Congruence M)
    (x y : M) : (θ ⊔ φ) x y ↔ Relation.Comp (θ.relComp φ) θ x y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨v, ⟨u, hxu, huv⟩, hvy⟩ ↦
    (θ ⊔ φ).trans (le_sup_left (a := θ) hxu)
      ((θ ⊔ φ).trans (le_sup_right (b := φ) huv) (le_sup_left (a := θ) hvy))⟩
  replace hxy := Congruence.sup_rel_iff_reflTransGen.mp hxy
  induction hxy with
  | refl => exact ⟨x, ⟨x, θ.refl x, φ.refl x⟩, θ.refl x⟩
  | @tail w z _ hs ih =>
    rcases ih with ⟨v, ⟨u, hxu, huv⟩, hvw⟩
    rcases hs with hθ | hφ
    · exact ⟨v, ⟨u, hxu, huv⟩, θ.trans hvw hθ⟩
    · have huz : Relation.Comp (φ.relComp θ) φ u z := ⟨w, ⟨v, huv, hvw⟩, hφ⟩
      rw [← h θ φ] at huz; rcases huz with ⟨v', ⟨u', huu', hu'v'⟩, hv'z⟩
      exact ⟨v', ⟨u', θ.trans hxu huu', hu'v'⟩, hv'z⟩

/-- Equivalence between `IsThreePermutable L M` and the join formula `θ ⊔ φ = (θ ∘ φ) ∘ θ`. -/
theorem isThreePermutable_iff_sup_rel : IsThreePermutable L M ↔
    ∀ (θ φ : L.Congruence M) (x y : M), (θ ⊔ φ) x y ↔ Relation.Comp (θ.relComp φ) θ x y :=
  ⟨fun h ↦ h.sup_rel_iff, fun hsup ↦ IsThreePermutable.of_le fun θ φ x y hxy ↦ by
    rw [← hsup φ θ x y, sup_comm, hsup θ φ x y]; exact hxy⟩

/-- Congruence `3`-permutability descends along surjective `L`-homomorphisms. -/
theorem IsThreePermutable.of_surjective {N : Type w'} [L.Structure N] {f : M →[L] N}
    (hf : Function.Surjective f) (hM : IsThreePermutable L M) : IsThreePermutable L N :=
  of_le fun θ ψ a d ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ by
    obtain ⟨a', rfl⟩ := hf a; obtain ⟨b', rfl⟩ := hf b
    obtain ⟨c', rfl⟩ := hf c; obtain ⟨d', rfl⟩ := hf d
    have hchain : Relation.Comp ((θ.comap f).relComp (ψ.comap f)) (θ.comap f) a' d' :=
      ⟨c', ⟨b', hab, hbc⟩, hcd⟩
    rw [hM (θ.comap f) (ψ.comap f)] at hchain
    rcases hchain with ⟨v', ⟨u', hau', hu'v'⟩, hv'd⟩
    exact ⟨f v', ⟨f u', hau', hu'v'⟩, hv'd⟩

/-- **Jónsson's `3`-Permutable Modularity Theorem**: every `3`-permutable `L`-structure is
congruence-modular. -/
theorem IsThreePermutable.isCongruenceModular (h : IsThreePermutable L M) :
    IsCongruenceModular L M := by
  refine ⟨fun {γ} α {β} hγβ x z ⟨hsup, hxzβ⟩ ↦ ?_⟩
  obtain ⟨v, ⟨u, hxu, huv⟩, hvz⟩ := (h.sup_rel_iff γ α x z).mp hsup
  have huvβ : β u v := β.trans (β.symm (hγβ hxu)) (β.trans hxzβ (β.symm (hγβ hvz)))
  exact (γ ⊔ α ⊓ β).trans (le_sup_left (a := γ) hxu)
    ((γ ⊔ α ⊓ β).trans (le_sup_right (b := α ⊓ β) ⟨huv, huvβ⟩) (le_sup_left (a := γ) hvz))
end SingleThreePermutable

/-- Every congruence `3`-permutable class of `L`-structures is congruence-modular. -/
theorem IsThreePermutableClass.isCongruenceModularClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsThreePermutableClass K) :
    IsCongruenceModularClass K := fun A hA ↦ (hK A hA).isCongruenceModular

/-- Ternary terms `t₁, t₂ : L.Term (Fin 3)` form *Hagemann–Mitschke `3`-permutability terms* on `M`
if `t₁(x, y, y) = x`, `t₁(x, x, y) = t₂(x, y, y)`, and `t₂(x, x, y) = y` for all `x, y : M`. -/
@[expose] def IsThreePermutableTermsOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (t₁ t₂ : L.Term (Fin 3)) : Prop :=
  (∀ x y : M, t₁.realize ![x, y, y] = x) ∧
  (∀ x y : M, t₁.realize ![x, x, y] = t₂.realize ![x, y, y]) ∧
  (∀ x y : M, t₂.realize ![x, x, y] = y)

theorem isThreePermutableTermsOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (t₁ t₂ : L.Term (Fin 3)) : IsThreePermutableTermsOn L M t₁ t₂ =
      ((∀ x y : M, t₁.realize ![x, y, y] = x) ∧
       (∀ x y : M, t₁.realize ![x, x, y] = t₂.realize ![x, y, y]) ∧
       (∀ x y : M, t₂.realize ![x, x, y] = y)) := rfl

@[grind =] theorem isThreePermutableTermsOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {t₁ t₂ : L.Term (Fin 3)} : IsThreePermutableTermsOn L M t₁ t₂ ↔
      (∀ x y : M, t₁.realize ![x, y, y] = x) ∧
      (∀ x y : M, t₁.realize ![x, x, y] = t₂.realize ![x, y, y]) ∧
      (∀ x y : M, t₂.realize ![x, x, y] = y) := Iff.rfl

/-- `t₁, t₂` form *Hagemann–Mitschke `3`-permutability terms* across `K` if
`IsThreePermutableTermsOn L A t₁ t₂` holds on every `A ∈ K`. -/
@[expose] def IsThreePermutableTerms {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (t₁ t₂ : L.Term (Fin 3)) : Prop := ∀ A ∈ K, IsThreePermutableTermsOn L A t₁ t₂

theorem isThreePermutableTerms_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (t₁ t₂ : L.Term (Fin 3)) :
    IsThreePermutableTerms K t₁ t₂ = ∀ A ∈ K, IsThreePermutableTermsOn L A t₁ t₂ := rfl

@[grind =] theorem isThreePermutableTerms_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {t₁ t₂ : L.Term (Fin 3)} :
    IsThreePermutableTerms K t₁ t₂ ↔ ∀ A ∈ K, IsThreePermutableTermsOn L A t₁ t₂ := Iff.rfl

private def threePermFinEqs {L : Language.{u, v}} (t₁ t₂ : L.Term (Fin 3)) : Set L.FinEquation :=
  {⟨2, t₁.relabel ![0, 1, 1], Term.var 0⟩, ⟨2, t₁.relabel ![0, 0, 1], t₂.relabel ![0, 1, 1]⟩,
   ⟨2, t₂.relabel ![0, 0, 1], Term.var 1⟩}

private lemma isThreePermutableTermsOn_iff_finEqs {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {t₁ t₂ : L.Term (Fin 3)} :
    IsThreePermutableTermsOn L M t₁ t₂ ↔
      ∀ e ∈ threePermFinEqs t₁ t₂, SatisfiesEquation M e.2.1 e.2.2 := by
  have ht3 : ∀ v : Fin 3 → M, ![v 0, v 1, v 2] = v := fun v ↦ funext fun j ↦ by fin_cases j <;> rfl
  refine ⟨fun ⟨h1, h2, h3⟩ e he ↦ ?_, fun h ↦
    ⟨fun x y ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inl rfl)) ![x, y]
       rwa [Term.realize_relabel, Term.realize_var, ← ht3 (![x, y] ∘ ![0, 1, 1])] at h₀,
     fun x y ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inr (.inl rfl))) ![x, y]
       rwa [Term.realize_relabel, Term.realize_relabel,
         ← ht3 (![x, y] ∘ ![0, 0, 1]), ← ht3 (![x, y] ∘ ![0, 1, 1])] at h₀,
     fun x y ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inr (.inr rfl))) ![x, y]
       rwa [Term.realize_relabel, Term.realize_var, ← ht3 (![x, y] ∘ ![0, 0, 1])] at h₀⟩⟩
  rcases he with rfl | rfl | rfl
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_var, ← ht3 (u ∘ ![0, 1, 1])]; exact h1 _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_relabel,
        ← ht3 (u ∘ ![0, 0, 1]), ← ht3 (u ∘ ![0, 1, 1])]; exact h2 _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_var, ← ht3 (u ∘ ![0, 0, 1])]; exact h3 _ _
namespace IsThreePermutableTermsOn
/-- Indexed direct products preserve `IsThreePermutableTermsOn` coordinatewise. -/
theorem pi {L : Language.{u, v}} {ι : Type*} {M : ι → Type w} [∀ i, L.Structure (M i)]
    {t₁ t₂ : L.Term (Fin 3)} (h : ∀ j, IsThreePermutableTermsOn L (M j) t₁ t₂) :
    IsThreePermutableTermsOn L (∀ j, M j) t₁ t₂ :=
  isThreePermutableTermsOn_iff_finEqs.mpr fun e he ↦
    SatisfiesEquation.pi fun j ↦ isThreePermutableTermsOn_iff_finEqs.mp (h j) e he
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {t₁ t₂ : L.Term (Fin 3)}
/-- First Hagemann–Mitschke law `t₁.realize ![x, y, y] = x`. -/
theorem first_realize (ht : IsThreePermutableTermsOn L M t₁ t₂) (x y : M) :
    t₁.realize ![x, y, y] = x := ht.1 x y

/-- Middle Hagemann–Mitschke law `t₁.realize ![x, x, y] = t₂.realize ![x, y, y]`. -/
theorem mid_realize (ht : IsThreePermutableTermsOn L M t₁ t₂) (x y : M) :
    t₁.realize ![x, x, y] = t₂.realize ![x, y, y] := ht.2.1 x y

/-- Second Hagemann–Mitschke law `t₂.realize ![x, x, y] = y`. -/
theorem second_realize (ht : IsThreePermutableTermsOn L M t₁ t₂) (x y : M) :
    t₂.realize ![x, x, y] = y := ht.2.2 x y

/-- `IsThreePermutableTermsOn` pushes forward along surjective `L`-homomorphisms. -/
theorem of_surjective {N : Type w'} [L.Structure N] {φ : M →[L] N} (hφ : Function.Surjective φ)
    (ht : IsThreePermutableTermsOn L M t₁ t₂) : IsThreePermutableTermsOn L N t₁ t₂ :=
  isThreePermutableTermsOn_iff_finEqs.mpr fun e he ↦
    (isThreePermutableTermsOn_iff_finEqs.mp ht e he).of_surjective φ hφ

/-- `IsThreePermutableTermsOn` restricts to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (ht : IsThreePermutableTermsOn L M t₁ t₂) :
    IsThreePermutableTermsOn L S t₁ t₂ :=
  isThreePermutableTermsOn_iff_finEqs.mpr fun e he ↦
    S.subtype.satisfiesEquation (isThreePermutableTermsOn_iff_finEqs.mp ht e he)

/-- Binary direct products preserve `IsThreePermutableTermsOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsThreePermutableTermsOn L M t₁ t₂)
    (hN : IsThreePermutableTermsOn L N t₁ t₂) : IsThreePermutableTermsOn L (M × N) t₁ t₂ :=
  isThreePermutableTermsOn_iff_finEqs.mpr fun e he ↦
    (isThreePermutableTermsOn_iff_finEqs.mp hM e he).prod
      (isThreePermutableTermsOn_iff_finEqs.mp hN e he)

/-- **Single-Structure Sufficiency**: any `M` carrying Hagemann–Mitschke terms is `3`-permutable. -/
theorem isThreePermutable (ht : IsThreePermutableTermsOn L M t₁ t₂) : IsThreePermutable L M :=
  IsThreePermutable.of_le fun θ φ a d ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ by
    let u := t₁.realize ![a, b, c]; let v := t₂.realize ![b, c, d]
    have hau : φ a u := by
      have h₀ := φ.realize_term_equiv t₁ (v₁ := ![a, b, b]) (v₂ := ![a, b, c]) fun j ↦ by
        fin_cases j; exacts [φ.refl a, φ.refl b, hbc]
      rwa [ht.first_realize a b] at h₀
    have huv₁ : θ u (t₁.realize ![b, b, d]) :=
      θ.realize_term_equiv t₁ fun j ↦ by fin_cases j; exacts [hab, θ.refl b, hcd]
    have huv₂ : θ (t₂.realize ![b, d, d]) v :=
      θ.realize_term_equiv t₂ fun j ↦ by fin_cases j; exacts [θ.refl b, θ.symm hcd, θ.refl d]
    have hvd : φ v d := by
      have h₀ := φ.realize_term_equiv t₂ (v₁ := ![b, c, d]) (v₂ := ![c, c, d]) fun j ↦ by
        fin_cases j; exacts [hbc, φ.refl c, φ.refl d]
      rwa [ht.second_realize c d] at h₀
    exact ⟨v, ⟨u, hau, θ.trans (ht.mid_realize b d ▸ huv₁) huv₂⟩, hvd⟩
end IsThreePermutableTermsOn
/-- Explicit length-`4` Day terms `(y₀, y₀, t₁(y₀, y₁, y₂), t₂(y₁, y₂, y₃), y₃)`. -/
@[expose] def threePermDayTerms {L : Language.{u, v}} (t₁ t₂ : L.Term (Fin 3)) :
    Fin 5 → L.Term (Fin 4)
  | 0 => Term.var 0 | 1 => Term.var 0 | 2 => t₁.relabel ![0, 1, 2]
  | 3 => t₂.relabel ![1, 2, 3] | 4 => Term.var 3

/-- Any Hagemann–Mitschke pair `(t₁, t₂)` on `M` induces length-`4` Day terms on `M`. -/
theorem IsThreePermutableTermsOn.isDayTermSeqOn {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {t₁ t₂ : L.Term (Fin 3)} (ht : IsThreePermutableTermsOn L M t₁ t₂) :
    IsDayTermSeqOn L M (threePermDayTerms t₁ t₂) := by
  have hc : ∀ (u : Fin 4 → M) (τ : Fin 3 → Fin 4), u ∘ τ = ![u (τ 0), u (τ 1), u (τ 2)] :=
    fun _ _ ↦ funext fun j ↦ by fin_cases j <;> rfl
  refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun i x y ↦ ?_, fun i hi x w₀ ↦ ?_,
    fun i hi x y w₀ ↦ ?_⟩
  · fin_cases i
    exacts [rfl, rfl,
      by change (t₁.relabel ![0, 1, 2]).realize ![x, y, y, x] = x
         rw [Term.realize_relabel, hc]; exact ht.first_realize x y,
      by change (t₂.relabel ![1, 2, 3]).realize ![x, y, y, x] = x
         rw [Term.realize_relabel, hc]; exact ht.second_realize y x, rfl]
  · fin_cases i
    exacts [rfl, (Nat.not_even_one hi).elim,
      by change (t₁.relabel ![0, 1, 2]).realize ![x, x, w₀, w₀] =
           (t₂.relabel ![1, 2, 3]).realize ![x, x, w₀, w₀]
         rw [Term.realize_relabel, Term.realize_relabel, hc, hc]; exact ht.mid_realize x w₀,
      ((by decide : ¬ Even 3) hi).elim]
  · fin_cases i
    exacts [(Nat.not_odd_zero hi).elim,
      by change x = (t₁.relabel ![0, 1, 2]).realize ![x, y, y, w₀]
         rw [Term.realize_relabel, hc]; exact (ht.first_realize x y).symm,
      ((by decide : ¬ Odd 2) hi).elim,
      by change (t₂.relabel ![1, 2, 3]).realize ![x, y, y, w₀] = w₀
         rw [Term.realize_relabel, hc]; exact ht.second_realize y w₀]

/-- Every Hagemann–Mitschke pair `(t₁, t₂)` for `K` persists equationally across `classHSP K`. -/
theorem IsThreePermutableTerms.isThreePermutableTermsOn_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {t₁ t₂ : L.Term (Fin 3)}
    (ht : IsThreePermutableTerms K t₁ t₂) {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) :
    IsThreePermutableTermsOn L B t₁ t₂ :=
  isThreePermutableTermsOn_iff_finEqs.mpr
    (forall_finEqs_mem_classHSP (fun A hA ↦ isThreePermutableTermsOn_iff_finEqs.mp (ht A hA)) hB)

/-- **Hagemann–Mitschke Maltsev Theorem**: over an algebraic language `L`, `classHSP K` is
congruence `3`-permutable iff `K` admits Hagemann–Mitschke terms `t₁, t₂ : L.Term (Fin 3)`. -/
theorem isThreePermutableClass_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) : IsThreePermutableClass (classHSP K) ↔
      ∃ t₁ t₂ : L.Term (Fin 3), IsThreePermutableTerms K t₁ t₂ := by
  refine ⟨fun h3 ↦ ?_,
    fun ⟨t₁, t₂, ht⟩ B hB ↦ (ht.isThreePermutableTermsOn_of_mem_classHSP hB).isThreePermutable⟩
  let V4 := ULift.{max u w} (Fin 4)
  have hF4 := h3 (Bundled.of (FreeAlgebra K V4)) (freeAlgebra_mem_classHSP K V4)
  let g : Fin 4 → FreeAlgebra K V4 := fun i ↦ FreeAlgebra.iot K V4 (ULift.up i)
  let θ := Congruence.ker (finFreeMap K 2 ![0, 0, 1, 1])
  let φ := Congruence.ker (finFreeMap K 3 ![0, 1, 1, 2])
  have hg03 : Relation.Comp (θ.relComp φ) θ (g 0) (g 3) :=
    ⟨g 2, ⟨g 1, (Congruence.ker_rel _).mpr rfl, (Congruence.ker_rel _).mpr rfl⟩,
      (Congruence.ker_rel _).mpr rfl⟩
  rw [hF4 θ φ] at hg03; rcases hg03 with ⟨v, ⟨u, hgu, huv⟩, hvg⟩
  obtain ⟨s₁, rfl⟩ := FreeAlgebra.quotMk_surjective K V4 u
  obtain ⟨s₂, rfl⟩ := FreeAlgebra.quotMk_surjective K V4 v
  let s₁' : L.Term (Fin 4) := s₁.relabel ULift.down
  let s₂' : L.Term (Fin 4) := s₂.relabel ULift.down
  refine ⟨s₁'.relabel ![0, 1, 2, 2], s₂'.relabel ![0, 0, 1, 2],
    fun A hA ↦ isThreePermutableTermsOn_iff_finEqs.mpr fun e he ↦ ?_⟩
  rcases he with rfl | rfl | rfl
  · have h₀ := satisfiesEquation_iff.mp ((satisfiesEq_relabel_of_ker ![0, 1, 1, 2] hA
      (s₁ := Term.var (ULift.up 0)) (s₂ := s₁) hgu).symm)
    refine satisfiesEquation_iff.mpr fun ν ↦ ?_
    have h₁ := h₀ (ν ∘ ![0, 1, 1]); simp only [s₁', Term.realize_relabel, Term.realize_var] at h₁ ⊢
    exact (congrArg s₁.realize (funext fun ⟨i⟩ ↦ by fin_cases i <;> rfl)).trans h₁
  · have h₀ := satisfiesEquation_iff.mp (satisfiesEq_relabel_of_ker ![0, 0, 1, 1] hA huv)
    refine satisfiesEquation_iff.mpr fun ν ↦ ?_
    have h₁ := h₀ ν; simp only [s₁', s₂', Term.realize_relabel] at h₁ ⊢
    exact (congrArg s₁.realize (funext fun ⟨i⟩ ↦ by fin_cases i <;> rfl)).trans
      (h₁.trans (congrArg s₂.realize (funext fun ⟨i⟩ ↦ by fin_cases i <;> rfl)))
  · have h₀ := satisfiesEquation_iff.mp (satisfiesEq_relabel_of_ker ![0, 1, 1, 2] hA
      (s₁ := s₂) (s₂ := Term.var (ULift.up 3)) hvg)
    refine satisfiesEquation_iff.mpr fun ν ↦ ?_
    have h₁ := h₀ (ν ∘ ![0, 0, 1]); simp only [s₂', Term.realize_relabel, Term.realize_var] at h₁ ⊢
    exact (congrArg s₂.realize (funext fun ⟨i⟩ ↦ by fin_cases i <;> rfl)).trans h₁

/-- **Hagemann–Mitschke Maltsev Theorem (Equational Variety Form)**. -/
theorem IsEquationalVariety.isThreePermutableClass_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsThreePermutableClass V ↔ ∃ t₁ t₂ : L.Term (Fin 3), IsThreePermutableTerms V t₁ t₂ := by
  conv_lhs => rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact isThreePermutableClass_classHSP_iff V
end ThreePermutability

/-! ### Part B: Pointed Weak Regularity and the Csákány–Fichtner Theorem -/

namespace Congruence
section ConstClass
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- The `c`-congruence class `{x : M | θ x (c.realize Empty.elim)}` of `θ : L.Congruence M`. -/
@[expose] def constClass (θ : L.Congruence M) (c : L.Term Empty) : Set M :=
  {x | θ x (c.realize Empty.elim)}

theorem constClass_def (θ : L.Congruence M) (c : L.Term Empty) :
    constClass θ c = {x : M | θ x (c.realize Empty.elim)} := rfl

@[simp, grind =] theorem mem_constClass_iff {θ : L.Congruence M} {c : L.Term Empty} {x : M} :
    x ∈ constClass θ c ↔ θ x (c.realize Empty.elim) := Iff.rfl

/-- The realized constant `c.realize Empty.elim` always belongs to `constClass θ c`. -/
theorem self_mem_constClass (θ : L.Congruence M) (c : L.Term Empty) :
    c.realize Empty.elim ∈ constClass θ c := θ.refl _

/-- Every constant congruence class `constClass θ c` is nonempty. -/
theorem constClass_nonempty (θ : L.Congruence M) (c : L.Term Empty) :
    (constClass θ c).Nonempty := ⟨c.realize Empty.elim, self_mem_constClass θ c⟩

/-- Monotonicity of `constClass θ c` with respect to congruence inclusion `θ ≤ φ`. -/
theorem constClass_mono {θ φ : L.Congruence M} (h : θ ≤ φ) (c : L.Term Empty) :
    constClass θ c ⊆ constClass φ c := fun _ hx ↦ h hx

/-- The `c`-congruence class of `⊥` is `{c.realize Empty.elim}`. -/
@[simp] theorem constClass_bot (c : L.Term Empty) :
    constClass (⊥ : L.Congruence M) c = {c.realize Empty.elim} := by ext x; simp

/-- The `c`-congruence class of `⊤` is `Set.univ`. -/
@[simp] theorem constClass_top (c : L.Term Empty) :
    constClass (⊤ : L.Congruence M) c = Set.univ := by ext x; simp

/-- The `c`-congruence class of `θ ⊓ φ` is `constClass θ c ∩ constClass φ c`. -/
@[simp] theorem constClass_inf (θ φ : L.Congruence M) (c : L.Term Empty) :
    constClass (θ ⊓ φ) c = constClass θ c ∩ constClass φ c := rfl

/-- Pulling back `ψ : L.Congruence N` along `f : M →[L] N` pulls back its `c`-congruence class. -/
theorem constClass_comap (f : M →[L] N) (ψ : L.Congruence N) (c : L.Term Empty) :
    constClass (ψ.comap f) c = f ⁻¹' (constClass ψ c) := by
  ext x
  simp only [mem_constClass_iff, _root_.FirstOrder.Language.Congruence.comap_rel,
    Set.mem_preimage, hom_realize_closed_term f c]

/-- The `c`-congruence class of `ker f` is `{x : M | f x = c.realize Empty.elim}`. -/
@[simp] theorem constClass_ker (f : M →[L] N) (c : L.Term Empty) :
    constClass (_root_.FirstOrder.Language.Congruence.ker f) c =
      {x : M | f x = c.realize Empty.elim} := by
  ext x
  simp only [mem_constClass_iff, _root_.FirstOrder.Language.Congruence.ker_rel,
    hom_realize_closed_term f c, Set.mem_ofPred_eq]
end ConstClass
end Congruence
section WeakRegularity
/-- An `L`-structure `M` is *weakly regular at `c`* if
`Congruence.constClass θ c = Congruence.constClass φ c → θ = φ`. -/
@[expose] def IsWeaklyRegularAt (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (c : L.Term Empty) : Prop :=
  ∀ θ φ : L.Congruence M, Congruence.constClass θ c = Congruence.constClass φ c → θ = φ

theorem isWeaklyRegularAt_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (c : L.Term Empty) : IsWeaklyRegularAt L M c =
      ∀ θ φ : L.Congruence M, Congruence.constClass θ c = Congruence.constClass φ c → θ = φ := rfl

@[grind =] theorem isWeaklyRegularAt_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : L.Term Empty} : IsWeaklyRegularAt L M c ↔
      ∀ θ φ : L.Congruence M, Congruence.constClass θ c = Congruence.constClass φ c → θ = φ :=
  Iff.rfl

/-- Pointwise element characterization of `IsWeaklyRegularAt L M c`. -/
theorem isWeaklyRegularAt_iff_forall {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : L.Term Empty} : IsWeaklyRegularAt L M c ↔ ∀ θ φ : L.Congruence M,
      (∀ x : M, θ x (c.realize Empty.elim) ↔ φ x (c.realize Empty.elim)) → θ = φ := by
  simp only [isWeaklyRegularAt_iff, Set.ext_iff, Congruence.mem_constClass_iff]

/-- A class `K` of bundled `L`-structures is *weakly regular at `c`* if every `A ∈ K` is. -/
@[expose] def IsWeaklyRegularClassAt {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (c : L.Term Empty) : Prop := ∀ A ∈ K, IsWeaklyRegularAt L A c

theorem isWeaklyRegularClassAt_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (c : L.Term Empty) : IsWeaklyRegularClassAt K c = ∀ A ∈ K, IsWeaklyRegularAt L A c := rfl

@[grind =] theorem isWeaklyRegularClassAt_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} :
    IsWeaklyRegularClassAt K c ↔ ∀ A ∈ K, IsWeaklyRegularAt L A c := Iff.rfl
section SingleWeakRegularity
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {c : L.Term Empty}
/-- Under `IsWeaklyRegularAt L M c`,
`θ ≤ φ ↔ Congruence.constClass θ c ⊆ Congruence.constClass φ c`. -/
theorem IsWeaklyRegularAt.le_iff_constClass_subset (h : IsWeaklyRegularAt L M c)
    (θ φ : L.Congruence M) : θ ≤ φ ↔ Congruence.constClass θ c ⊆ Congruence.constClass φ c :=
  ⟨fun hle ↦ Congruence.constClass_mono hle c, fun hsub ↦ inf_eq_left.mp <|
    h (θ ⊓ φ) θ (by rw [Congruence.constClass_inf, Set.inter_eq_left.mpr hsub])⟩

/-- Order embedding `L.Congruence M ↪o Set M` given by `θ ↦ Congruence.constClass θ c`. -/
@[expose] def IsWeaklyRegularAt.constClassOrderEmbedding (h : IsWeaklyRegularAt L M c) :
    L.Congruence M ↪o Set M :=
  ⟨⟨fun θ ↦ Congruence.constClass θ c, fun θ φ heq ↦ h θ φ heq⟩,
   fun {θ φ} ↦ (h.le_iff_constClass_subset θ φ).symm⟩

@[simp, grind =] theorem IsWeaklyRegularAt.constClassOrderEmbedding_apply
    (h : IsWeaklyRegularAt L M c) (θ : L.Congruence M) :
    h.constClassOrderEmbedding θ = Congruence.constClass θ c := rfl

/-- `IsWeaklyRegularAt L M c` holds iff
`θ ≤ φ ↔ Congruence.constClass θ c ⊆ Congruence.constClass φ c` for all `θ, φ`. -/
theorem isWeaklyRegularAt_iff_le_iff_constClass_subset : IsWeaklyRegularAt L M c ↔
    ∀ θ φ : L.Congruence M, θ ≤ φ ↔ Congruence.constClass θ c ⊆ Congruence.constClass φ c :=
  ⟨fun h ↦ h.le_iff_constClass_subset, fun h θ φ heq ↦
    le_antisymm ((h θ φ).mpr heq.subset) ((h φ θ).mpr heq.symm.subset)⟩

/-- Pointed weak regularity at `c` descends along surjective `L`-homomorphisms. -/
theorem IsWeaklyRegularAt.of_surjective {N : Type w'} [L.Structure N] {f : M →[L] N}
    (hf : Function.Surjective f) (hM : IsWeaklyRegularAt L M c) : IsWeaklyRegularAt L N c :=
  fun θ ψ heq ↦
    _root_.FirstOrder.Language.Congruence.comap_injective_of_surjective hf <|
      hM (θ.comap f) (ψ.comap f) <| by
        rw [Congruence.constClass_comap, Congruence.constClass_comap, heq]
end SingleWeakRegularity
/-- A tuple `t : Fin (n + 1) → L.Term (Fin 2)` forms a *Csákány–Fichtner term sequence* at `c` on
`M` if `(∀ i, (t i).realize ![x, y] = c.realize Empty.elim) ↔ x = y`. -/
@[expose] def IsWeakRegularityTermSeqOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (c : L.Term Empty) {n : ℕ} (t : Fin (n + 1) → L.Term (Fin 2)) : Prop :=
  ∀ x y : M, (∀ i : Fin (n + 1), (t i).realize ![x, y] = c.realize Empty.elim) ↔ x = y

theorem isWeakRegularityTermSeqOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (c : L.Term Empty) {n : ℕ} (t : Fin (n + 1) → L.Term (Fin 2)) :
    IsWeakRegularityTermSeqOn L M c t =
      ∀ x y : M, (∀ i : Fin (n + 1), (t i).realize ![x, y] = c.realize Empty.elim) ↔ x = y := rfl

@[grind =] theorem isWeakRegularityTermSeqOn_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {c : L.Term Empty} {n : ℕ} {t : Fin (n + 1) → L.Term (Fin 2)} :
    IsWeakRegularityTermSeqOn L M c t ↔
      ∀ x y : M, (∀ i : Fin (n + 1), (t i).realize ![x, y] = c.realize Empty.elim) ↔ x = y :=
  Iff.rfl

/-- `t` is a *Csákány–Fichtner term sequence* at `c` across `K` if `IsWeakRegularityTermSeqOn`
holds on every `A ∈ K`. -/
@[expose] def IsWeakRegularityTermSeq {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (c : L.Term Empty) {n : ℕ} (t : Fin (n + 1) → L.Term (Fin 2)) : Prop :=
  ∀ A ∈ K, IsWeakRegularityTermSeqOn L A c t

theorem isWeakRegularityTermSeq_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (c : L.Term Empty) {n : ℕ} (t : Fin (n + 1) → L.Term (Fin 2)) :
    IsWeakRegularityTermSeq K c t = ∀ A ∈ K, IsWeakRegularityTermSeqOn L A c t := rfl

@[grind =] theorem isWeakRegularityTermSeq_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {n : ℕ}
    {t : Fin (n + 1) → L.Term (Fin 2)} :
    IsWeakRegularityTermSeq K c t ↔ ∀ A ∈ K, IsWeakRegularityTermSeqOn L A c t := Iff.rfl
namespace IsWeakRegularityTermSeqOn
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {c : L.Term Empty} {n : ℕ}
  {t : Fin (n + 1) → L.Term (Fin 2)}
/-- Diagonal identity `(t i).realize ![x, x] = c.realize Empty.elim`. -/
theorem realize_diag (ht : IsWeakRegularityTermSeqOn L M c t) (i : Fin (n + 1)) (x : M) :
    (t i).realize ![x, x] = c.realize Empty.elim := (ht x x).mpr rfl i

/-- Quasi-equational separation `(∀ i, (t i).realize ![x, y] = c.realize Empty.elim) → x = y`. -/
theorem eq_of_forall_realize_eq (ht : IsWeakRegularityTermSeqOn L M c t) {x y : M}
    (h : ∀ i : Fin (n + 1), (t i).realize ![x, y] = c.realize Empty.elim) : x = y := (ht x y).mp h

/-- Constructor splitting `IsWeakRegularityTermSeqOn` into diagonal identities and separation. -/
theorem of_diag_and_imp (hdiag : ∀ (i : Fin (n + 1)) (x : M),
    (t i).realize ![x, x] = c.realize Empty.elim)
    (himp : ∀ ⦃x y : M⦄,
      (∀ i : Fin (n + 1), (t i).realize ![x, y] = c.realize Empty.elim) → x = y) :
    IsWeakRegularityTermSeqOn L M c t := by
  intro x y; exact ⟨fun h ↦ himp h, by rintro rfl i; exact hdiag i x⟩

/-- `IsWeakRegularityTermSeqOn` pulls back along any injective `L`-homomorphism. -/
theorem of_injective {N : Type w'} [L.Structure N] {e : N →[L] M} (he : Function.Injective e)
    (ht : IsWeakRegularityTermSeqOn L M c t) : IsWeakRegularityTermSeqOn L N c t := fun x y ↦ by
  have heq : ∀ i : Fin (n + 1), ((t i).realize ![x, y] = c.realize Empty.elim) ↔
      ((t i).realize ![e x, e y] = c.realize Empty.elim) := fun i ↦ by
    rw [← he.eq_iff, ← HomClass.realize_term e, hom_comp_fin2 e x y, hom_realize_closed_term e c]
  simp only [heq, ht (e x) (e y), he.eq_iff]

/-- `IsWeakRegularityTermSeqOn` restricts to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (ht : IsWeakRegularityTermSeqOn L M c t) :
    IsWeakRegularityTermSeqOn L S c t := ht.of_injective (e := S.subtype.toHom) S.subtype_injective

/-- Binary direct products preserve `IsWeakRegularityTermSeqOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsWeakRegularityTermSeqOn L M c t)
    (hN : IsWeakRegularityTermSeqOn L N c t) : IsWeakRegularityTermSeqOn L (M × N) c t :=
  fun x y ↦ by
    have hp (i : Fin (n + 1)) : ((t i).realize ![x, y] = c.realize Empty.elim) ↔
        ((t i).realize ![x.1, y.1] = c.realize Empty.elim ∧
         (t i).realize ![x.2, y.2] = c.realize Empty.elim) := by
      rw [Prod.ext_iff]
      change (Hom.fst L M N) ((t i).realize ![x, y]) = (Hom.fst L M N) (c.realize Empty.elim) ∧
          (Hom.snd L M N) ((t i).realize ![x, y]) = (Hom.snd L M N) (c.realize Empty.elim) ↔ _
      rw [← HomClass.realize_term (Hom.fst L M N), hom_comp_fin2,
        hom_realize_closed_term (Hom.fst L M N) c, ← HomClass.realize_term (Hom.snd L M N),
        hom_comp_fin2, hom_realize_closed_term (Hom.snd L M N) c]; rfl
    simp only [hp, forall_and, hM x.1 y.1, hN x.2 y.2, ← Prod.ext_iff]

/-- Indexed direct products preserve `IsWeakRegularityTermSeqOn` coordinatewise. -/
theorem pi {ι : Type*} {A : ι → Type w} [∀ j, L.Structure (A j)]
    (h : ∀ j, IsWeakRegularityTermSeqOn L (A j) c t) :
    IsWeakRegularityTermSeqOn L (∀ j, A j) c t := fun x y ↦ by
  have hcoord (i : Fin (n + 1)) : ((t i).realize ![x, y] = c.realize Empty.elim) ↔
      ∀ j : ι, (t i).realize ![x j, y j] = c.realize Empty.elim := by
    rw [funext_iff]; refine forall_congr' fun j ↦ ?_
    rw [term_realize_pi (t i) ![x, y] j, term_realize_pi c Empty.elim j,
      show (fun a ↦ (![x, y] : Fin 2 → ∀ k, A k) a j) = ![x j, y j] from
        funext fun a ↦ by fin_cases a <;> rfl,
      show (fun e : Empty ↦ (Empty.elim e : ∀ k, A k) j) = Empty.elim from funext fun e ↦ e.elim]
  exact (forall_congr' hcoord).trans
    (forall_comm.trans ((forall_congr' fun j ↦ h j (x j) (y j)).trans funext_iff.symm))
end IsWeakRegularityTermSeqOn

/-- **Congruence Recovery from Quotient Terms**: if `t` is a Csákány–Fichtner term sequence at `c`
on `θ.Quotient`, then `θ x y ↔ ∀ i, (t i).realize ![x, y] ∈ Congruence.constClass θ c`. -/
theorem Congruence.rel_iff_forall_realize_mem_constClass {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {θ : L.Congruence M} {c : L.Term Empty} {n : ℕ}
    {t : Fin (n + 1) → L.Term (Fin 2)} (hq : IsWeakRegularityTermSeqOn L θ.Quotient c t)
    (x y : M) : θ x y ↔ ∀ i : Fin (n + 1), (t i).realize ![x, y] ∈ Congruence.constClass θ c := by
  rw [← θ.quotMk_eq_iff, ← hq (θ.quotMk x) (θ.quotMk y)]
  exact forall_congr' fun i ↦ by
    rw [← hom_comp_fin2 θ.quotMk x y, HomClass.realize_term θ.quotMk,
      ← hom_realize_closed_term θ.quotMk c, θ.quotMk_eq_iff, Congruence.mem_constClass_iff]

/-- **Single-Structure Sufficiency from Quotients**: if `t` is a Csákány–Fichtner term sequence at
`c` on `θ.Quotient` for every `θ : L.Congruence M`, then `M` is weakly regular at `c`. -/
theorem isWeaklyRegularAt_of_quotient_terms {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {c : L.Term Empty} {n : ℕ} {t : Fin (n + 1) → L.Term (Fin 2)}
    (hq : ∀ θ : L.Congruence M, IsWeakRegularityTermSeqOn L θ.Quotient c t) :
    IsWeaklyRegularAt L M c := fun θ φ heq ↦
  _root_.FirstOrder.Language.Congruence.ext fun x y ↦ by
    rw [Congruence.rel_iff_forall_realize_mem_constClass (hq θ) x y, heq,
      ← Congruence.rel_iff_forall_realize_mem_constClass (hq φ) x y]

/-- Sufficiency direction of Csákány–Fichtner on any equational variety `V`. -/
theorem IsEquationalVariety.isWeaklyRegularClassAt_of_termSeq {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {c : L.Term Empty} {n : ℕ}
    {t : Fin (n + 1) → L.Term (Fin 2)} (ht : IsWeakRegularityTermSeq V c t) :
    IsWeaklyRegularClassAt V c :=
  fun _ hA ↦ isWeaklyRegularAt_of_quotient_terms fun θ ↦ ht _ (hV.quotient_mem hA θ)

/-- **Csákány–Fichtner Maltsev Theorem (Equational Variety Form)**: over an algebraic language `L`,
an equational variety `V` is weakly regular at `c : L.Term Empty` iff `V` admits a Csákány–Fichtner
binary term sequence `t : Fin (n + 1) → L.Term (Fin 2)` at `c`. -/
theorem IsEquationalVariety.isWeaklyRegularClassAt_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) (c : L.Term Empty) :
    IsWeaklyRegularClassAt V c ↔
      ∃ (n : ℕ) (t : Fin (n + 1) → L.Term (Fin 2)), IsWeakRegularityTermSeq V c t := by
  refine ⟨fun hreg ↦ ?_,
    fun ⟨_, _, ht⟩ ↦ IsEquationalVariety.isWeaklyRegularClassAt_of_termSeq hV ht⟩
  let X2 := ULift.{max u w} (Fin 2); let F2 := FreeAlgebra V X2
  have hF2_reg : IsWeaklyRegularAt L F2 c :=
    hreg _ ((isEquationalVariety_iff_eq_classHSP.mp hV).ge (freeAlgebra_mem_classHSP V X2))
  let g₀ : F2 := FreeAlgebra.iot V X2 (ULift.up 0)
  let g₁ : F2 := FreeAlgebra.iot V X2 (ULift.up 1)
  let cF : F2 := c.realize Empty.elim
  let θ : L.Congruence F2 := _root_.FirstOrder.Language.Congruence.principal g₀ g₁
  let R : Set (F2 × F2) := (fun u ↦ (u, cF)) '' (Congruence.constClass θ c)
  let φ : L.Congruence F2 := _root_.FirstOrder.Language.Congruence.conGenSet R
  have hφ_le_θ : φ ≤ θ :=
    _root_.FirstOrder.Language.Congruence.conGenSet_le_iff.mpr <| by
      rintro _ ⟨u, hu, rfl⟩; exact hu
  have hθ_eq_φ : θ = φ := hF2_reg θ φ <| Set.Subset.antisymm
    (fun u hu ↦ _root_.FirstOrder.Language.Congruence.le_conGenSet_of_mem ⟨u, hu, rfl⟩)
    (Congruence.constClass_mono hφ_le_θ c)
  have hg₀₁ : θ g₀ g₁ := _root_.FirstOrder.Language.Congruence.self_principal g₀ g₁
  rw [hθ_eq_φ] at hg₀₁
  obtain ⟨F₀, hF₀R, hF₀_gen⟩ :=
    _root_.FirstOrder.Language.Congruence.mem_conGenSet_iff_exists_finset.mp hg₀₁
  let m : ℕ := F₀.card; let e₀ : Fin m ≃ F₀ := F₀.equivFin.symm
  let u : Fin (m + 1) → F2 := Fin.cases cF (fun j ↦ (e₀ j).val.1)
  have hu_θ : ∀ i : Fin (m + 1), θ (u i) cF := Fin.cases (θ.refl cF) fun j ↦ by
    obtain ⟨w, hw, hw_eq⟩ := hF₀R (e₀ j).property; simp only [u, Fin.cases_succ, ← hw_eq]; exact hw
  have hF₀_sub : (↑F₀ : Set (F2 × F2)) ⊆ Set.range (fun i : Fin (m + 1) ↦ (u i, cF)) :=
    fun p hp ↦ by
      let j : Fin m := e₀.symm ⟨p, hp⟩
      have hej : (e₀ j).val = p := congrArg Subtype.val (e₀.apply_symm_apply ⟨p, hp⟩)
      obtain ⟨w, _, hw_eq⟩ := hF₀R hp
      exact ⟨j.succ, by simp only [u, Fin.cases_succ, hej]; rw [← hw_eq]⟩
  have hG_eq_θ :
      _root_.FirstOrder.Language.Congruence.conGenSet
        (Set.range fun i : Fin (m + 1) ↦ (u i, cF)) = θ :=
    le_antisymm
      (_root_.FirstOrder.Language.Congruence.conGenSet_le_iff.mpr <| by
        rintro _ ⟨i, rfl⟩; exact hu_θ i)
      (_root_.FirstOrder.Language.Congruence.principal_le_iff.mpr
        (_root_.FirstOrder.Language.Congruence.conGenSet_mono hF₀_sub hF₀_gen))
  choose s₀ hs₀ using fun i ↦ FreeAlgebra.quotMk_surjective V X2 (u i)
  refine ⟨m, fun i ↦ (s₀ i).relabel ULift.down, fun A hA a b ↦ ?_⟩
  let ψ : F2 →[L] A := FreeAlgebra.liftOfMem hA (![a, b] ∘ ULift.down)
  have hψ_u : ∀ i : Fin (m + 1), ψ (u i) = ((s₀ i).relabel ULift.down).realize ![a, b] :=
    fun i ↦ by rw [← hs₀ i, FreeAlgebra.liftOfMem_quotMk, Term.realize_relabel]
  have hker_iff : (∀ i : Fin (m + 1),
      ((s₀ i).relabel ULift.down).realize ![a, b] = c.realize Empty.elim) ↔
      _root_.FirstOrder.Language.Congruence.conGenSet
        (Set.range fun i : Fin (m + 1) ↦ (u i, cF)) ≤
        _root_.FirstOrder.Language.Congruence.ker ψ := by
    rw [_root_.FirstOrder.Language.Congruence.conGenSet_le_iff, Set.forall_mem_range]
    exact forall_congr' fun i ↦ by
      rw [_root_.FirstOrder.Language.Congruence.ker_rel, hψ_u i, hom_realize_closed_term ψ c]
  rw [hker_iff, hG_eq_θ, _root_.FirstOrder.Language.Congruence.principal_le_iff,
    _root_.FirstOrder.Language.Congruence.ker_rel]; rfl

/-- **Csákány–Fichtner Maltsev Theorem (`classHSP` Form)**. -/
theorem isWeaklyRegularClassAt_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) (c : L.Term Empty) :
    IsWeaklyRegularClassAt (classHSP K) c ↔ ∃ (n : ℕ) (t : Fin (n + 1) → L.Term (Fin 2)),
      IsWeakRegularityTermSeq (classHSP K) c t :=
  IsEquationalVariety.isWeaklyRegularClassAt_iff (isEquationalVariety_classHSP K) c
end WeakRegularity

/-! ### Part C: Positive Benchmarks, Strict Three-Permutability, and Countermodels -/

section SeparationModels
/-- Ternary Mal'cev term `(x₀ + (-x₁)) + x₂` over `FirstOrder.Language.ring`. -/
@[expose] def ringMalcevTerm : Language.ring.Term (Fin 3) :=
  (Term.var 0 + -Term.var 1) + Term.var 2

/-- Binary difference term `x₀ + (-x₁)` over `FirstOrder.Language.ring`. -/
@[expose] def ringSubTerm : Language.ring.Term (Fin 2) := Term.var 0 + -Term.var 1

/-- `(ringMalcevTerm, Term.var 2)` forms Hagemann–Mitschke terms on any compatible ring `R`. -/
theorem isThreePermutableTermsOn_of_ring (R : Type w) [Ring R] [FirstOrder.Ring.CompatibleRing R] :
    IsThreePermutableTermsOn Language.ring R ringMalcevTerm (Term.var 2) :=
  ⟨fun x y ↦ by simp [ringMalcevTerm, add_assoc], fun x y ↦ by simp [ringMalcevTerm], fun _ _ ↦ rfl⟩

/-- Every compatible ring `R` is congruence `3`-permutable over `Language.ring`. -/
theorem isThreePermutable_of_ring (R : Type w) [Ring R] [FirstOrder.Ring.CompatibleRing R] :
    IsThreePermutable Language.ring R := (isThreePermutableTermsOn_of_ring R).isThreePermutable

/-- `![ringSubTerm]` forms a Csákány–Fichtner sequence at `0` on any compatible ring `R`. -/
theorem isWeakRegularityTermSeqOn_zero_of_ring (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] :
    IsWeakRegularityTermSeqOn Language.ring R 0 ![ringSubTerm] :=
  fun x y ↦ by simp [ringSubTerm, add_neg_eq_zero]

private lemma exists_ring_of_mem_ringClass {R : Type w} {str : Language.ring.Structure R}
    (hA : Bundled.mk R str ∈ ringClass.{w}) :
    ∃ inst : Ring R, (@FirstOrder.Ring.compatibleRingOfRing R
      inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str :=
  mem_ringClass_iff.mp hA

/-- The equational variety `ringClass` of associative unital rings is congruence `3`-permutable. -/
theorem isThreePermutableClass_ringClass : IsThreePermutableClass ringClass.{w} := by
  rintro ⟨R, str⟩ hA; obtain ⟨inst, rfl⟩ := exists_ring_of_mem_ringClass hA
  exact @isThreePermutable_of_ring R inst (@FirstOrder.Ring.compatibleRingOfRing R
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero)

/-- The equational variety `ringClass` of associative unital rings is weakly regular at `0`. -/
theorem isWeaklyRegularClassAt_ringClass_zero : IsWeaklyRegularClassAt ringClass.{w} 0 := by
  refine IsEquationalVariety.isWeaklyRegularClassAt_of_termSeq isEquationalVariety_ringClass
    (t := ![ringSubTerm]) ?_
  rintro ⟨R, str⟩ hA; obtain ⟨inst, rfl⟩ := exists_ring_of_mem_ringClass hA
  exact @isWeakRegularityTermSeqOn_zero_of_ring R inst (@FirstOrder.Ring.compatibleRingOfRing R
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero)

/-- Every compatible ring `R` is weakly regular at `0` over `Language.ring`. -/
theorem isWeaklyRegularAt_zero_of_ring (R : Type w) [Ring R]
    [cR : FirstOrder.Ring.CompatibleRing R] : IsWeaklyRegularAt Language.ring R 0 := by
  refine isWeaklyRegularClassAt_ringClass_zero ⟨R, cR.toStructure⟩ (mem_ringClass_iff.mpr
    ⟨inferInstance, Language.Structure.ext (funext₃ fun _ f x ↦ ?_) (funext₂ fun _ r ↦ r.elim)⟩)
  cases f
  exacts [((FirstOrder.Ring.compatibleRingOfRing R).funMap_add x).trans (cR.funMap_add x).symm,
    ((FirstOrder.Ring.compatibleRingOfRing R).funMap_mul x).trans (cR.funMap_mul x).symm,
    ((FirstOrder.Ring.compatibleRingOfRing R).funMap_neg x).trans (cR.funMap_neg x).symm,
    ((FirstOrder.Ring.compatibleRingOfRing R).funMap_zero x).trans (cR.funMap_zero x).symm,
    ((FirstOrder.Ring.compatibleRingOfRing R).funMap_one x).trans (cR.funMap_one x).symm]

/-- Ternary exclusive-or term `x₀ * (x₁ * x₂)` over `binLanguage`. -/
@[expose] def boolXorThreePermTerm₁ : binLanguage.Term (Fin 3) :=
  binMulTerm (Term.var 0) (binMulTerm (Term.var 1) (Term.var 2))

/-- `(boolXorThreePermTerm₁, Term.var 2)` forms Hagemann–Mitschke terms on `BoolXor`. -/
theorem isThreePermutableTermsOn_boolXor :
    IsThreePermutableTermsOn binLanguage BoolXor boolXorThreePermTerm₁ (Term.var 2) :=
  ⟨fun ⟨x⟩ ⟨y⟩ ↦ BoolXor.ext <| (by decide : ∀ a b : Bool, (a != (b != b)) = a) x y,
   fun ⟨x⟩ ⟨y⟩ ↦ BoolXor.ext <| (by decide : ∀ a b : Bool, (a != (a != b)) = b) x y,
   fun _ _ ↦ rfl⟩

/-- `BoolXor` is congruence `3`-permutable over `binLanguage`. -/
theorem isThreePermutable_boolXor : IsThreePermutable binLanguage BoolXor :=
  isThreePermutableTermsOn_boolXor.isThreePermutable

/-- The variety `classHSP {Bundled.of BoolXor}` is congruence `3`-permutable. -/
theorem isThreePermutableClass_classHSP_boolXor :
    IsThreePermutableClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  (isThreePermutableClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨boolXorThreePermTerm₁, Term.var 2, by rintro A rfl; exact isThreePermutableTermsOn_boolXor⟩

/-- Arity-indexed signature with one nullary constant `const` and one binary operation `op`. -/
inductive PointedBinOp : ℕ → Type
  /-- Distinguished nullary constant symbol of arity `0`. -/ | const : PointedBinOp 0
  /-- Binary operation symbol of arity `2`. -/ | op : PointedBinOp 2

/-- Algebraic first-order language generated by one binary symbol and one nullary constant. -/
@[expose] def pointedBinLanguage : Language.{0, 0} := ⟨PointedBinOp, fun _ ↦ Empty⟩

/-- `pointedBinLanguage` is algebraic. -/
instance instIsAlgebraicPointedBinLanguage : pointedBinLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Closed constant term `PointedBinOp.const` over `pointedBinLanguage`. -/
@[expose] def pointedConstTerm : pointedBinLanguage.Term Empty := .func PointedBinOp.const Fin.elim0

/-- Binary operation term constructor `t₁ ⋆ t₂` over `pointedBinLanguage`. -/
@[expose] def pointedBinTerm {α : Type*} (t₁ t₂ : pointedBinLanguage.Term α) :
    pointedBinLanguage.Term α :=
  Term.func (L := pointedBinLanguage) PointedBinOp.op (Fin.cases t₁ fun _ ↦ t₂)

/-- Tarski's two-element pointed implication algebra `(Bool, (!x) || y, true)`. -/
@[ext] structure BoolImp : Type where
  /-- Construct an element of `BoolImp` from `Bool`. -/ ofBool ::
  /-- Underlying Boolean value of `BoolImp`. -/ toBool : Bool

/-- `BoolImp` is nontrivial (`⟨false⟩ ≠ ⟨true⟩`). -/
instance BoolImp.instNontrivial : Nontrivial BoolImp :=
  ⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolImp.toBool h)⟩

/-- `pointedBinLanguage`-structure on `BoolImp` with `const ↦ true` and `op ↦ ((!x) || y)`. -/
instance BoolImp.instStructure : pointedBinLanguage.Structure BoolImp where
  funMap f x := match f with | .const => ⟨true⟩ | .op => ⟨!(x 0).toBool || (x 1).toBool⟩
  RelMap r _ := Empty.elim r

/-- First Hagemann–Mitschke term `(x₂ → x₁) → x₀` for Tarski implication algebras. -/
@[expose] def boolImpTerm₁ : pointedBinLanguage.Term (Fin 3) :=
  pointedBinTerm (pointedBinTerm (.var 2) (.var 1)) (.var 0)

/-- Second Hagemann–Mitschke term `(x₀ → x₁) → x₂` for Tarski implication algebras. -/
@[expose] def boolImpTerm₂ : pointedBinLanguage.Term (Fin 3) :=
  pointedBinTerm (pointedBinTerm (.var 0) (.var 1)) (.var 2)

/-- Two-term Csákány–Fichtner sequence `![x₀ → x₁, x₁ → x₀]` over `pointedBinLanguage`. -/
@[expose] def boolImpWeakRegTerms : Fin 2 → pointedBinLanguage.Term (Fin 2) :=
  ![pointedBinTerm (.var 0) (.var 1), pointedBinTerm (.var 1) (.var 0)]

/-- `(boolImpTerm₁, boolImpTerm₂)` forms Hagemann–Mitschke terms on `BoolImp`. -/
theorem isThreePermutableTermsOn_boolImp :
    IsThreePermutableTermsOn pointedBinLanguage BoolImp boolImpTerm₁ boolImpTerm₂ :=
  ⟨fun ⟨x⟩ ⟨y⟩ ↦ BoolImp.ext <| (by decide : ∀ a b : Bool, (!(!b || b) || a) = a) x y,
   fun ⟨x⟩ ⟨y⟩ ↦ BoolImp.ext <| (by decide : ∀ a b : Bool, (!(!b || a) || a) = (!(!a || b) || b))
     x y,
   fun ⟨x⟩ ⟨y⟩ ↦ BoolImp.ext <| (by decide : ∀ a b : Bool, (!(!a || a) || b) = b) x y⟩

/-- The Tarski implication variety `classHSP {Bundled.of BoolImp}` is congruence `3`-permutable. -/
theorem isThreePermutableClass_classHSP_boolImp :
    IsThreePermutableClass (classHSP {Bundled.of (c := pointedBinLanguage.Structure) BoolImp}) :=
  (isThreePermutableClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨boolImpTerm₁, boolImpTerm₂, by rintro A rfl; exact isThreePermutableTermsOn_boolImp⟩

@[simp] private lemma pointedBinTerm_realize {α M : Type*} [pointedBinLanguage.Structure M]
    (t₁ t₂ : pointedBinLanguage.Term α) (v : α → M) :
    (pointedBinTerm t₁ t₂).realize v =
      Structure.funMap (L := pointedBinLanguage) PointedBinOp.op ![t₁.realize v, t₂.realize v] :=
  congrArg (Structure.funMap (L := pointedBinLanguage) PointedBinOp.op)
    (funext fun (j : Fin 2) ↦ by fin_cases j <;> rfl)

/-- `boolImpWeakRegTerms` (`![x → y, y → x]`) forms a Csákány–Fichtner weak regularity term
sequence at `pointedConstTerm` across `classHSP {Bundled.of BoolImp}`. -/
theorem isWeakRegularityTermSeq_classHSP_boolImp : IsWeakRegularityTermSeq
    (classHSP {Bundled.of (c := pointedBinLanguage.Structure) BoolImp})
    pointedConstTerm boolImpWeakRegTerms := by
  let c1 : pointedBinLanguage.Term (Fin 1) :=
    Term.func (L := pointedBinLanguage) PointedBinOp.const Fin.elim0
  let eRefl : pointedBinLanguage.FinEquation := ⟨1, pointedBinTerm (Term.var 0) (Term.var 0), c1⟩
  let eLeft : pointedBinLanguage.FinEquation := ⟨1, pointedBinTerm c1 (Term.var 0), Term.var 0⟩
  let eComm : pointedBinLanguage.FinEquation :=
    ⟨2, pointedBinTerm (pointedBinTerm (Term.var 0) (Term.var 1)) (Term.var 1),
        pointedBinTerm (pointedBinTerm (Term.var 1) (Term.var 0)) (Term.var 0)⟩
  have hBool : ∀ e ∈ ({eRefl, eLeft, eComm} : Set pointedBinLanguage.FinEquation),
      SatisfiesEquation BoolImp e.2.1 e.2.2 := by
    rintro e (rfl | rfl | rfl) <;> refine satisfiesEquation_iff.mpr fun v ↦ BoolImp.ext ?_
    exacts [(by decide : ∀ a : Bool, (!a || a) = true) (v 0).toBool,
      (by decide : ∀ a : Bool, (!true || a) = a) (v 0).toBool,
      (by decide : ∀ a b : Bool, (!(!a || b) || b) = (!(!b || a) || a)) (v 0).toBool (v 1).toBool]
  intro B hB
  have hEqs := forall_finEqs_mem_classHSP
    (K := {Bundled.of (c := pointedBinLanguage.Structure) BoolImp})
    (by rintro A rfl; exact hBool) hB
  have hc1 : ∀ v : Fin 1 → B, c1.realize v = pointedConstTerm.realize Empty.elim := fun _ ↦
    congrArg (Structure.funMap (L := pointedBinLanguage) PointedBinOp.const)
      (funext fun i : Fin 0 ↦ i.elim0)
  refine IsWeakRegularityTermSeqOn.of_diag_and_imp (Fin.forall_fin_two.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩)
      (fun x y hxy ↦ ?_)
  · simpa only [boolImpWeakRegTerms, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, eRefl, pointedBinTerm_realize, Term.realize_var, hc1]
      using satisfiesEquation_iff.mp (hEqs eRefl (.inl rfl)) ![x]
  · simpa only [boolImpWeakRegTerms, Matrix.cons_val_one, Matrix.cons_val_fin_one, eRefl,
      pointedBinTerm_realize, Term.realize_var, Matrix.cons_val_zero, hc1]
      using satisfiesEquation_iff.mp (hEqs eRefl (.inl rfl)) ![x]
  · have h0 := hxy 0; have h1 := hxy 1
    simp only [boolImpWeakRegTerms, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pointedBinTerm_realize, Term.realize_var] at h0 h1
    have hxy_comm := satisfiesEquation_iff.mp (hEqs eComm (.inr (.inr rfl))) ![x, y]
    simp only [eComm, pointedBinTerm_realize, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hxy_comm
    have hl : ∀ z : B, Structure.funMap (L := pointedBinLanguage) PointedBinOp.op
        ![pointedConstTerm.realize Empty.elim, z] = z := fun z ↦ by
      simpa only [eLeft, pointedBinTerm_realize, Term.realize_var, Matrix.cons_val_zero, hc1]
        using satisfiesEquation_iff.mp (hEqs eLeft (.inr (.inl rfl))) ![z]
    rw [h0, h1, hl y, hl x] at hxy_comm; exact hxy_comm.symm

/-- The Tarski implication variety `classHSP {Bundled.of BoolImp}` is weakly regular at
`pointedConstTerm`. -/
theorem isWeaklyRegularClassAt_classHSP_boolImp : IsWeaklyRegularClassAt
    (classHSP {Bundled.of (c := pointedBinLanguage.Structure) BoolImp}) pointedConstTerm :=
  (isWeaklyRegularClassAt_classHSP_iff.{0, 0, 0} _ pointedConstTerm).mpr
    ⟨1, boolImpWeakRegTerms, isWeakRegularityTermSeq_classHSP_boolImp⟩

/-- Three-element `pointedBinLanguage`-substructure `{(false, true), (true, false), (true, true)}`
inside `BoolImp × BoolImp`. -/
@[expose] def boolImpSub3 : pointedBinLanguage.Substructure (BoolImp × BoolImp) where
  carrier := {p | p.1.toBool || p.2.toBool}
  fun_mem {n} f x hx := match n, f with
    | 0, .const => rfl
    | 2, .op => (by decide : ∀ a₁ a₂ b₁ b₂ : Bool,
        (a₁ || a₂) = true → (b₁ || b₂) = true → ((!a₁ || b₁) || (!a₂ || b₂)) = true)
        (x 0).1.toBool (x 0).2.toBool (x 1).1.toBool (x 1).2.toBool (hx 0) (hx 1)

/-- The `3`-element implication algebra `boolImpSub3` is congruence `3`-permutable. -/
theorem isThreePermutable_boolImpSub3 : IsThreePermutable pointedBinLanguage boolImpSub3 :=
  ((isThreePermutableTermsOn_boolImp.prod
    isThreePermutableTermsOn_boolImp).restrictSubstructure).isThreePermutable

/-- The `3`-element implication algebra `boolImpSub3` is weakly regular at `pointedConstTerm`. -/
theorem isWeaklyRegularAt_boolImpSub3 :
    IsWeaklyRegularAt pointedBinLanguage boolImpSub3 pointedConstTerm := by
  have hmem := subset_classHSP _
    (Set.mem_singleton (Bundled.of (c := pointedBinLanguage.Structure) BoolImp))
  exact isWeaklyRegularClassAt_classHSP_boolImp _
    ((isEquationalVariety_classHSP _).substructure_mem (prod_mem_classHSP hmem hmem) boolImpSub3)

/-- **Strict `3`-Permutability Witness**: `boolImpSub3` is `3`-permutable yet not `2`-permutable. -/
theorem not_permutes_boolImpSub3 :
    ∃ θ φ : pointedBinLanguage.Congruence boolImpSub3, ¬ θ.Permutes φ := by
  let θ := (_root_.FirstOrder.Language.Congruence.ker
    (Hom.fst pointedBinLanguage BoolImp BoolImp)).restrict boolImpSub3
  let φ := (_root_.FirstOrder.Language.Congruence.ker
    (Hom.snd pointedBinLanguage BoolImp BoolImp)).restrict boolImpSub3
  refine ⟨θ, φ, fun hp ↦ ?_⟩
  let p01 : boolImpSub3 := ⟨(⟨false⟩, ⟨true⟩), rfl⟩
  let p10 : boolImpSub3 := ⟨(⟨true⟩, ⟨false⟩), rfl⟩
  have hφθ : φ.relComp θ p01 p10 :=
    ⟨⟨(⟨true⟩, ⟨true⟩), rfl⟩,
      (_root_.FirstOrder.Language.Congruence.ker_rel _).mpr rfl,
      (_root_.FirstOrder.Language.Congruence.ker_rel _).mpr rfl⟩
  obtain ⟨⟨⟨⟨u₁⟩, ⟨u₂⟩⟩, hu⟩, hθu, hφu⟩ :=
    (_root_.FirstOrder.Language.Congruence.permutes_iff.mp hp.symm p01 p10).mp hφθ
  have h1 : false = u₁ :=
    congrArg BoolImp.toBool ((_root_.FirstOrder.Language.Congruence.ker_rel _).mp hθu)
  have h2 : u₂ = false :=
    congrArg BoolImp.toBool ((_root_.FirstOrder.Language.Congruence.ker_rel _).mp hφu)
  subst h1; subst h2; exact Bool.false_ne_true hu

/-- Over `Language.empty`, `Fin 4` is *not* congruence `3`-permutable. -/
theorem not_isThreePermutable_empty_fin4 : ¬ IsThreePermutable Language.empty (Fin 4) :=
  fun h ↦ not_isCongruenceModular_empty_fin4 h.isCongruenceModular

/-- Over `Language.empty`, `Fin 4` admits no Hagemann–Mitschke ternary terms. -/
theorem not_isThreePermutableTermsOn_empty_fin4 (t₁ t₂ : Language.empty.Term (Fin 3)) :
    ¬ IsThreePermutableTermsOn Language.empty (Fin 4) t₁ t₂ :=
  fun ht ↦ not_isThreePermutable_empty_fin4 ht.isThreePermutable

/-- Canonical `Language.empty`-structure on `Fin 3` with empty function and relation maps. -/
scoped instance instEmptyLanguageStructureFin3 : Language.empty.Structure (Fin 3) :=
  ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ Empty.elim r⟩

/-- Over `Language.empty`, the `3`-element set `Fin 3` *is* congruence `3`-permutable. -/
theorem isThreePermutable_empty_fin3 : IsThreePermutable Language.empty (Fin 3) :=
  IsThreePermutable.of_le fun θ φ a d ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ by
    have hpig := (by decide : ∀ x y z w : Fin 3,
      x = y ∨ y = z ∨ z = w ∨ x = z ∨ y = w ∨ x = w) a b c d
    rcases hpig with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨d, ⟨c, hbc, hcd⟩, φ.refl d⟩, ⟨d, ⟨a, φ.refl a, θ.trans hab hcd⟩, φ.refl d⟩,
      ⟨b, ⟨a, φ.refl a, hab⟩, hbc⟩, ⟨d, ⟨a, φ.refl a, hcd⟩, φ.refl d⟩,
      ⟨b, ⟨a, φ.refl a, hab⟩, φ.refl b⟩, ⟨a, ⟨a, φ.refl a, θ.refl a⟩, φ.refl a⟩]

/-- Over `Language.empty`, `Fin 3` admits *no* Hagemann–Mitschke ternary terms. -/
theorem not_isThreePermutableTermsOn_empty_fin3 (t₁ t₂ : Language.empty.Term (Fin 3)) :
    ¬ IsThreePermutableTermsOn Language.empty (Fin 3) t₁ t₂ := by
  intro ⟨h1, h2, h3⟩
  cases t₁ with
  | func f _ => exact Empty.elim f
  | var i => cases t₂ with
    | func f _ => exact Empty.elim f
    | var j =>
      have hi := h1 0 1; have hj := h3 0 1; have hmid := h2 0 1
      simp only [Term.realize_var] at hi hj hmid; fin_cases i <;> fin_cases j <;> simp_all

/-- Three-element chain join-semilattice `{0 < 1 < 2}` with `max` and top `2`. -/
@[ext] structure Fin3JoinTop : Type where
  /-- Construct an element of `Fin3JoinTop` from `Fin 3`. -/ ofFin ::
  /-- Underlying `Fin 3` coordinate of `Fin3JoinTop`. -/ toFin : Fin 3

/-- `Fin3JoinTop` is nontrivial (`⟨0⟩ ≠ ⟨2⟩`). -/
instance Fin3JoinTop.instNontrivial : Nontrivial Fin3JoinTop := ⟨⟨0⟩, ⟨2⟩, fun h ↦ by cases h⟩

/-- `pointedBinLanguage`-structure on `Fin3JoinTop` with `const ↦ 2` and `op ↦ max`. -/
instance Fin3JoinTop.instStructure : pointedBinLanguage.Structure Fin3JoinTop where
  funMap f x := match f with | .const => ⟨2⟩ | .op => ⟨max (x 0).toFin (x 1).toFin⟩
  RelMap r _ := Empty.elim r

/-- Endomorphism of `Fin3JoinTop` collapsing `0` and `1` to `1` while fixing `2`. -/
@[expose] def fin3JoinCollapseHom : Fin3JoinTop →[pointedBinLanguage] Fin3JoinTop where
  toFun x := ⟨if x.toFin = 2 then 2 else 1⟩
  map_fun' {n} f x := match n, f with
    | 0, .const => rfl
    | 2, .op => Fin3JoinTop.ext <| (by decide : ∀ a b : Fin 3,
        (if max a b = 2 then (2 : Fin 3) else 1) =
          max (if a = 2 then 2 else 1) (if b = 2 then 2 else 1)) (x 0).toFin (x 1).toFin
  map_rel' {_} r := Empty.elim r

@[simp, grind =] theorem fin3JoinCollapseHom_apply (x : Fin3JoinTop) :
    fin3JoinCollapseHom x = ⟨if x.toFin = 2 then 2 else 1⟩ := rfl

/-- `Fin3JoinTop` is *not* weakly regular at `pointedConstTerm`. -/
theorem not_isWeaklyRegularAt_fin3JoinTop :
    ¬ IsWeaklyRegularAt pointedBinLanguage Fin3JoinTop pointedConstTerm := by
  intro hreg; let θ := _root_.FirstOrder.Language.Congruence.ker fin3JoinCollapseHom
  have hconst : pointedConstTerm.realize (Empty.elim : Empty → Fin3JoinTop) = ⟨2⟩ := rfl
  have hclass : Congruence.constClass θ pointedConstTerm =
      Congruence.constClass (⊥ : pointedBinLanguage.Congruence Fin3JoinTop) pointedConstTerm := by
    ext ⟨x⟩; simp only [θ, Congruence.constClass_ker, Congruence.constClass_bot, hconst,
      fin3JoinCollapseHom_apply, Fin3JoinTop.ext_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert x; decide
  have h01 : θ ⟨0⟩ ⟨1⟩ := (_root_.FirstOrder.Language.Congruence.ker_rel _).mpr rfl
  rw [hreg θ ⊥ hclass] at h01
  exact (by decide : (0 : Fin 3) ≠ 1)
    (congrArg Fin3JoinTop.toFin (_root_.FirstOrder.Language.Congruence.bot_rel.mp h01))

private lemma fin3JoinTop_term_dichotomy (s : pointedBinLanguage.Term (Fin 2)) :
    (∀ x y : Fin3JoinTop, s.realize ![x, y] = ⟨2⟩) ∨
      (s.realize ![Fin3JoinTop.ofFin 0, Fin3JoinTop.ofFin 0]).toFin = 0 := by
  induction s with
  | var i => right; fin_cases i <;> rfl
  | @func m f ts ih => match m, f with
    | 0, .const => left; intro _ _; rfl
    | 2, .op =>
      rcases ih 0 with h0 | h0
      · left; intro x y; change Fin3JoinTop.ofFin (max ((ts 0).realize ![x, y]).toFin _) = ⟨2⟩
        rw [h0 x y]; exact Fin3JoinTop.ext ((by decide : ∀ b : Fin 3, max 2 b = 2) _)
      · rcases ih 1 with h1 | h1
        · left; intro x y; change Fin3JoinTop.ofFin (max _ ((ts 1).realize ![x, y]).toFin) = ⟨2⟩
          rw [h1 x y]; exact Fin3JoinTop.ext ((by decide : ∀ a : Fin 3, max a 2 = 2) _)
        · right; change max ((ts 0).realize ![Fin3JoinTop.ofFin 0, Fin3JoinTop.ofFin 0]).toFin
            ((ts 1).realize ![Fin3JoinTop.ofFin 0, Fin3JoinTop.ofFin 0]).toFin = 0
          rw [h0, h1]; rfl

/-- `Fin3JoinTop` admits no Csákány–Fichtner weak regularity term sequence at `pointedConstTerm`. -/
theorem not_isWeakRegularityTermSeqOn_fin3JoinTop {n : ℕ}
    (t : Fin (n + 1) → pointedBinLanguage.Term (Fin 2)) :
    ¬ IsWeakRegularityTermSeqOn pointedBinLanguage Fin3JoinTop pointedConstTerm t := by
  intro ht
  have hall2 : ∀ i : Fin (n + 1), (t i).realize ![Fin3JoinTop.ofFin 0, Fin3JoinTop.ofFin 1] =
      pointedConstTerm.realize (Empty.elim : Empty → Fin3JoinTop) := fun i ↦
    (fin3JoinTop_term_dichotomy (t i)).elim (fun hc ↦ hc ⟨0⟩ ⟨1⟩) fun hzero ↦ by
      have hdiag := congrArg Fin3JoinTop.toFin (ht.realize_diag i ⟨0⟩)
      rw [hzero] at hdiag; exact ((by decide : (0 : Fin 3) ≠ 2) hdiag).elim
  exact (by decide : (0 : Fin 3) ≠ 1)
    (congrArg Fin3JoinTop.toFin (ht.eq_of_forall_realize_eq hall2))

/-- `classHSP {Bundled.of Fin3JoinTop}` admits no Csákány–Fichtner term sequence at
`pointedConstTerm`. -/
theorem not_isWeakRegularityTermSeq_classHSP_fin3JoinTop {n : ℕ}
    (t : Fin (n + 1) → pointedBinLanguage.Term (Fin 2)) :
    ¬ IsWeakRegularityTermSeq
      (classHSP {Bundled.of (c := pointedBinLanguage.Structure) Fin3JoinTop}) pointedConstTerm t :=
  fun ht ↦ not_isWeakRegularityTermSeqOn_fin3JoinTop t (ht _ (subset_classHSP _ rfl))
end SeparationModels
end PaperLib.FirstOrder.Language
