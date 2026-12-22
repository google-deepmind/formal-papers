module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Order.Filter.Finite

/-!
# Many-Sorted Filter Reduced Products, Ultraproducts, and Łoś's Theorem

This module develops filter reduced products, ultrapowers, unconditional sort-indexed
ultraproducts, Łoś's theorem, and canonical ultrapower elementary embeddings for multi-sorted
first-order structures over an arbitrary sort type `S : Type w`, allowing empty sort carriers and
empty structures throughout. Whenever sort nonemptiness is fiber-uniform along `U : Ultrafilter I`
(`IsUniformSortNonempty U M`)—in particular when all fibers are nonempty, and unconditionally for
every ultrapower `MSUltrapower U M` regardless of empty sorts—`MSUltraproduct U M` and
`MSReducedProduct (U : Filter I) M` are canonically `L`-isomorphic.

## Main declarations

- `FirstOrder.MSLanguage.MSReducedProduct`, `FirstOrder.MSLanguage.MSUltrapower`,
  `FirstOrder.MSLanguage.MSUltraproduct`: filter reduced products, ultrapowers, and unconditional
  sort-indexed ultraproducts of multi-sorted `L`-structures (`instMSStructure`, `const`,
  `constHom`).
- `FirstOrder.MSLanguage.MSReducedProduct.realize_term`,
  `FirstOrder.MSLanguage.MSReducedProduct.realize_of_isAtomic_iff`,
  `FirstOrder.MSLanguage.IsUniformSortNonempty`,
  `FirstOrder.MSLanguage.MSUltraproduct.equivReducedProduct`,
  `FirstOrder.MSLanguage.MSUltraproduct.equivReducedProductOfNonempty`,
  `FirstOrder.MSLanguage.MSUltraproduct.equivUltrapower`: coordinate-to-germ projection, atomic
  preservation, fiber-uniformity with nontrivial witnesses, and canonical `L`-isomorphisms.
- `FirstOrder.MSLanguage.MSUltraproduct.realize_boundedFormula_iff`,
  `FirstOrder.MSLanguage.MSUltraproduct.realize_sentence_iff`,
  `FirstOrder.MSLanguage.MSReducedProduct.realize_boundedFormula_iff`,
  `FirstOrder.MSLanguage.MSReducedProduct.realize_sentence_iff`,
  `FirstOrder.MSLanguage.MSUltrapower.elementaryEmbedding`,
  `FirstOrder.MSLanguage.MSUltrapower.elementarilyEquivalent`,
  `FirstOrder.MSLanguage.Equiv.mapUltrapower`: unconditional and filter-germ Łoś theorems,
  canonical ultrapower elementary embeddings, and functoriality of ultrapowers.

## References

* Chrysafis Hartonas, *A Characterization Result for Non-Distributive Logics*, arXiv:2001.00232
  (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

/- Explicit universe variables parameterize symbol, sort, index, carrier, and variable universes. -/
universe u v w w₁ w₂ w₃ z z₁

namespace FirstOrder.MSLanguage

open Filter
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-! ### Filter Reduced Products and Ultrapowers -/

/-- Filter reduced product carrier `∏ i, M i / F` of `M : I → S → Type w₁` modulo `F`-eventual
equality, assigning to each sort `s : S` the quotient `Filter.Product F (fun i ↦ M i s)`. -/
def MSReducedProduct {I : Type z} (F : Filter I) (M : I → S → Type w₁) (s : S) :
    Type (max z w₁) := Filter.Product F (fun i ↦ M i s)

namespace MSReducedProduct

variable {I : Type z}

/-- Coordinate-to-germ quotient projection `(∀ i, M i s) → MSReducedProduct F M s`. -/
@[coe] def mkCoord (F : Filter I) {M : I → S → Type w₁} (s : S) (a : ∀ i, M i s) :
    MSReducedProduct F M s := (a : Filter.Product F (fun i ↦ M i s))

/-- Coercion from coordinate sections `∀ i, M i s` to `MSReducedProduct F M s`. -/
instance instCoeTC (F : Filter I) (M : I → S → Type w₁) (s : S) :
    CoeTC (∀ i, M i s) (MSReducedProduct F M s) := ⟨mkCoord F s⟩

/-- Definitional unfolding of `MSReducedProduct.mkCoord` as coercion to `Filter.Product`. -/
lemma mkCoord_def (F : Filter I) {M : I → S → Type w₁} (s : S) (a : ∀ i, M i s) :
    mkCoord F s a = (a : Filter.Product F (fun i ↦ M i s)) := rfl

/-- Quotient induction principle for `MSReducedProduct F M s`. -/
@[elab_as_elim] protected theorem ind {F : Filter I} {M : I → S → Type w₁} {s : S}
    {P : MSReducedProduct F M s → Prop} (h : ∀ a : ∀ i, M i s, P (a : MSReducedProduct F M s))
    (q : MSReducedProduct F M s) : P q := Quotient.inductionOn q h

/-- The coordinate-to-germ projection `mkCoord F s` is surjective in every sort `s : S`. -/
theorem mk_surjective (F : Filter I) {M : I → S → Type w₁} (s : S) :
    Function.Surjective (mkCoord F (M := M) s) := fun q ↦ MSReducedProduct.ind (fun a ↦ ⟨a, rfl⟩) q

/-- Two coordinate sections represent the same germ in `MSReducedProduct F M s` iff they agree
`F`-eventually. -/
@[simp, grind =] lemma coe_eq_coe_iff {F : Filter I} {M : I → S → Type w₁} {s : S}
    {a b : ∀ i, M i s} :
    (a : MSReducedProduct F M s) = (b : MSReducedProduct F M s) ↔ ∀ᶠ i in F, a i = b i :=
  Quotient.eq''

/-- Sort `s` of `MSReducedProduct F M` is nonempty iff every fiber `M i s` is nonempty. -/
@[simp, grind =] theorem nonempty_iff {F : Filter I} {M : I → S → Type w₁} {s : S} :
    Nonempty (MSReducedProduct F M s) ↔ ∀ i : I, Nonempty (M i s) := by
  refine ⟨fun ⟨q⟩ i ↦ ?_, fun h ↦ ⟨mkCoord F s fun i ↦ Classical.choice (h i)⟩⟩
  induction q using MSReducedProduct.ind with | _ a => exact ⟨a i⟩

/-- Constructive existence of coordinate representatives for any finite tuple of germs. -/
theorem exists_rep_tuple (F : Filter I) {M : I → S → Type w₁} :
    ∀ {n : ℕ} {σ : Fin n → S} (qs : ∀ k : Fin n, MSReducedProduct F M (σ k)),
      ∃ xs : ∀ k : Fin n, ∀ i, M i (σ k), (fun k ↦ (xs k : MSReducedProduct F M (σ k))) = qs
  | 0, _, _ => ⟨fun k ↦ k.elim0, funext fun k ↦ k.elim0⟩
  | n + 1, _, qs => by
    induction h0 : qs 0 using MSReducedProduct.ind with
    | _ x₀ =>
      obtain ⟨xtail, htail⟩ := exists_rep_tuple F (fun k : Fin n ↦ qs k.succ)
      exact ⟨Fin.cons x₀ xtail, funext (Fin.cases h0.symm fun k ↦ congrFun htail k)⟩

/-- Constructive `n`-ary quotient lift of coordinatewise maps onto `MSReducedProduct F M`. -/
def liftTuple (F : Filter I) {M : I → S → Type w₁} {s : S} :
    ∀ {n : ℕ} {σ : Fin n → S} (op : ∀ i : I, (∀ k : Fin n, M i (σ k)) → M i s),
      { Φ : (∀ k : Fin n, MSReducedProduct F M (σ k)) → MSReducedProduct F M s //
        ∀ xs : ∀ k : Fin n, ∀ i : I, M i (σ k),
          Φ (fun k ↦ (xs k : MSReducedProduct F M (σ k))) =
            (fun i ↦ op i (fun k ↦ xs k i) : MSReducedProduct F M s) }
  | 0, _, op =>
    ⟨fun _ ↦ (fun i ↦ op i (fun k ↦ k.elim0) : MSReducedProduct F M s),
      fun _ ↦ congrArg (mkCoord F s) (funext fun i ↦ congrArg (op i) (funext fun k ↦ k.elim0))⟩
  | n + 1, σ, op =>
    let recStep (x₀ : ∀ i, M i (σ 0)) :=
      liftTuple (n := n) (σ := fun k ↦ σ k.succ) F (fun i xtail ↦ op i (Fin.cons (x₀ i) xtail))
    ⟨fun qs ↦ Quotient.liftOn' (qs 0) (fun x₀ ↦ (recStep x₀).val (fun k ↦ qs k.succ))
        (fun x₀ y₀ (hxy : ∀ᶠ i in F, x₀ i = y₀ i) ↦ by
          obtain ⟨xtail, htail⟩ := exists_rep_tuple F (fun k : Fin n ↦ qs k.succ)
          rw [← htail, (recStep x₀).property xtail, (recStep y₀).property xtail, coe_eq_coe_iff]
          exact hxy.mono fun i hi ↦ congrArg (fun z ↦ op i (Fin.cons z (fun k ↦ xtail k i))) hi),
      fun xs ↦ by
        change (recStep (xs 0)).val (fun k ↦ (xs k.succ : MSReducedProduct F M (σ k.succ))) = _
        rw [(recStep (xs 0)).property (fun k ↦ xs k.succ)]
        exact congrArg (mkCoord F s)
          (funext fun i ↦ congrArg (op i) (funext (Fin.cases rfl fun _ ↦ rfl)))⟩

/-- Canonical constructive `L`-structure on `MSReducedProduct F M` (zero choice, allowing empty sort
carriers and arbitrary filters `F`). -/
instance instMSStructure (F : Filter I) (M : I → S → Type w₁) [∀ i, L.MSStructure (M i)] :
    L.MSStructure (MSReducedProduct F M) where
  funMap {n σ s} f qs :=
    (liftTuple (n := n) (σ := σ) (s := s) F (fun _ xs ↦ MSStructure.funMap f xs)).val qs
  relMap {n σ} R :=
    { qs | ∃ xs : ∀ k : Fin n, ∀ i : I, M i (σ k),
        (∀ k, (xs k : MSReducedProduct F M (σ k)) = qs k) ∧
          ∀ᶠ i in F, (fun k ↦ xs k i) ∈ MSStructure.relMap R }

/-- Function interpretation in `MSReducedProduct F M` acts coordinatewise on section germs. -/
@[simp] theorem funMap_coe {F : Filter I} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (xs : ∀ k : Fin n, ∀ i : I, M i (σ k)) :
    MSStructure.funMap f (fun k ↦ (xs k : MSReducedProduct F M (σ k))) =
      (fun i ↦ MSStructure.funMap f (fun k ↦ xs k i) : MSReducedProduct F M s) :=
  (liftTuple (n := n) (σ := σ) (s := s) F (fun _ ys ↦ MSStructure.funMap f ys)).property xs

/-- A germ tuple satisfies `R` in `MSReducedProduct F M` iff it has coordinate representatives
satisfying `R` `F`-eventually. -/
lemma mem_relMap_iff {F : Filter I} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) (qs : ∀ k : Fin n, MSReducedProduct F M (σ k)) :
    qs ∈ MSStructure.relMap R ↔ ∃ xs : ∀ k : Fin n, ∀ i : I, M i (σ k),
      (∀ k, (xs k : MSReducedProduct F M (σ k)) = qs k) ∧
        ∀ᶠ i in F, (fun k ↦ xs k i) ∈ MSStructure.relMap R := Iff.rfl

/-- A tuple of coordinate-section germs satisfies `R` in `MSReducedProduct F M` iff `R` holds
coordinatewise `F`-eventually. -/
@[simp] theorem mem_relMap_coe_iff {F : Filter I} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ) (xs : ∀ k : Fin n, ∀ i : I, M i (σ k)) :
    (fun k ↦ (xs k : MSReducedProduct F M (σ k))) ∈ MSStructure.relMap R ↔
      ∀ᶠ i in F, (fun k ↦ xs k i) ∈ MSStructure.relMap R := by
  refine ⟨fun ⟨ys, hys, hev⟩ ↦ ?_, fun hev ↦ ⟨xs, fun _ ↦ rfl, hev⟩⟩
  have hall : ∀ᶠ i in F, ∀ k : Fin n, ys k i = xs k i :=
    eventually_all.mpr fun k ↦ coe_eq_coe_iff.mp (hys k)
  exact (hev.and hall).mono fun _ ⟨hr, heq⟩ ↦ funext heq ▸ hr

/-- Canonical `L`-homomorphism `P →[L] MSReducedProduct F M` induced by `π : ∀ i, P →[L] M i`. -/
def liftHom {P : S → Type w₂} [L.MSStructure P] (F : Filter I) {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (π : ∀ i, P →[L] M i) : P →[L] MSReducedProduct F M where
  toFun s p := (fun i ↦ π i s p : MSReducedProduct F M s)
  map_fun' f x := by
    rw [funMap_coe]; exact congrArg (mkCoord F _) (funext fun i ↦ (π i).map_fun f x)
  map_rel' r x hx :=
    (mem_relMap_coe_iff r _).mpr (Eventually.of_forall fun i ↦ (π i).map_rel r x hx)

/-- Definitional unfolding of `MSReducedProduct.liftHom`. -/
lemma liftHom_def {P : S → Type w₂} [L.MSStructure P] (F : Filter I) {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (π : ∀ i, P →[L] M i) :
    liftHom F π = ⟨fun s p ↦ (fun i ↦ π i s p : MSReducedProduct F M s),
      (liftHom F π).map_fun', (liftHom F π).map_rel'⟩ := rfl

/-- Evaluation of `MSReducedProduct.liftHom` on a sort element `p : P s`. -/
@[simp, grind =] lemma liftHom_apply {P : S → Type w₂} [L.MSStructure P] (F : Filter I)
    {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)] (π : ∀ i, P →[L] M i) (s : S) (p : P s) :
    liftHom F π s p = (fun i ↦ π i s p : MSReducedProduct F M s) := rfl

/-- Term evaluation commutes unconditionally with the coordinate-to-germ projection onto
`MSReducedProduct F M` for every filter `F : Filter I`. -/
@[simp] theorem realize_term {α : S → Type z₁} (F : Filter I) {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (v : ∀ i s, α s → M i s) {s : S} (t : L.MSTerm α s) :
    t.realize (fun r a ↦ (fun i ↦ v i r a : MSReducedProduct F M r)) =
      (fun i ↦ t.realize (v i) : MSReducedProduct F M s) := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [MSTerm.realize_func, ih, funMap_coe]

private lemma realize_term_sum {α : S → Type z₁} {Γ : List S} (F : Filter I)
    {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]
    (v : ∀ i s, α s → M i s) (xs : ∀ i ⦃s⦄, BVar Γ s → M i s)
    {s : S} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    t.realize (fun r ↦ Sum.elim (fun a ↦ (fun i ↦ v i r a : MSReducedProduct F M r))
        (fun u ↦ (fun i ↦ xs i u : MSReducedProduct F M r))) =
      (fun i ↦ t.realize (fun r ↦ Sum.elim (v i r) (@xs i r)) : MSReducedProduct F M s) := by
  have hval : (fun r ↦ Sum.elim (fun a ↦ (fun i ↦ v i r a : MSReducedProduct F M r))
      (fun u ↦ (fun i ↦ xs i u : MSReducedProduct F M r))) =
      fun r x ↦ (fun i ↦ Sum.elim (v i r) (@xs i r) x : MSReducedProduct F M r) := by
    funext r x; cases x <;> rfl
  rw [hval, realize_term]

/-- Every atomic bounded formula (`equal` or `rel`) is satisfied in `MSReducedProduct F M` at
coordinate-germ assignments if and only if it holds `F`-eventually across `M i`. -/
theorem realize_of_isAtomic_iff {α : S → Type z₁} {Γ : List S} (F : Filter I)
    {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)] {φ : L.MSBoundedFormula α Γ}
    (hφ : φ.IsAtomic) (v : ∀ i s, α s → M i s) (xs : ∀ i ⦃s⦄, BVar Γ s → M i s) :
    φ.Realize (fun s a ↦ (fun i ↦ v i s a : MSReducedProduct F M s))
        (fun ⦃s⦄ u ↦ (fun i ↦ xs i u : MSReducedProduct F M s)) ↔
      ∀ᶠ i in F, φ.Realize (v i) (xs i) := by
  rw [MSBoundedFormula.isAtomic_iff] at hφ
  rcases hφ with ⟨s, t₁, t₂, rfl⟩ | ⟨n, σ, R, ts, rfl⟩
  · simp only [MSBoundedFormula.realize_equal, realize_term_sum, coe_eq_coe_iff]
  · simp only [MSBoundedFormula.realize_rel, realize_term_sum, mem_relMap_coe_iff]

/-- Over a proper filter `F` (`[Filter.NeBot F]`), every atomic bounded formula as well as `⊥` is
satisfied in `MSReducedProduct F M` at coordinate-germ assignments iff it holds `F`-eventually. -/
theorem realize_of_isAtomic_or_bot_iff {α : S → Type z₁} {Γ : List S} (F : Filter I)
    [Filter.NeBot F] {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)] {φ : L.MSBoundedFormula α Γ}
    (hφ : φ.IsAtomic ∨ φ = ⊥) (v : ∀ i s, α s → M i s) (xs : ∀ i ⦃s⦄, BVar Γ s → M i s) :
    φ.Realize (fun s a ↦ (fun i ↦ v i s a : MSReducedProduct F M s))
        (fun ⦃s⦄ u ↦ (fun i ↦ xs i u : MSReducedProduct F M s)) ↔
      ∀ᶠ i in F, φ.Realize (v i) (xs i) := by
  rcases hφ with ha | rfl
  · exact realize_of_isAtomic_iff F ha v xs
  · simp only [MSBoundedFormula.realize_bot, eventually_const]

end MSReducedProduct

/-- Ultrapower `M^U` of `M : S → Type w₁` along `U : Ultrafilter I`, defined as `MSReducedProduct (U
: Filter I) (fun _ ↦ M)`. -/
abbrev MSUltrapower {I : Type z} (U : Ultrafilter I) (M : S → Type w₁) :
    S → Type (max z w₁) := MSReducedProduct (U : Filter I) (fun _ ↦ M)

namespace MSUltrapower

variable {I : Type z}

/-- Constant-germ diagonal map `M s → MSUltrapower U M s` sending `x` to `↑(fun _ : I ↦ x)`. -/
def const (U : Ultrafilter I) (M : S → Type w₁) (s : S) (x : M s) : MSUltrapower U M s :=
  ↑(fun _ : I ↦ x)

/-- Definitional unfolding of `MSUltrapower.const` as a constant section germ. -/
lemma const_def (U : Ultrafilter I) (M : S → Type w₁) (s : S) (x : M s) :
    const U M s x = ((fun _ : I ↦ x) : MSReducedProduct (U : Filter I) (fun _ ↦ M) s) := rfl

/-- Constant-germ images in `MSUltrapower U M s` are equal iff their elements are equal. -/
@[simp, grind =] lemma const_inj {U : Ultrafilter I} {M : S → Type w₁} {s : S} {x y : M s} :
    const U M s x = const U M s y ↔ x = y :=
  MSReducedProduct.coe_eq_coe_iff.trans const_eventuallyEq

/-- The diagonal map `MSUltrapower.const U M s` is injective in every sort `s : S`. -/
theorem const_injective (U : Ultrafilter I) (M : S → Type w₁) (s : S) :
    Function.Injective (const U M s) := fun _ _ h ↦ const_inj.mp h

/-- Sort `s` of `MSUltrapower U M` is nonempty if and only if `M s` is nonempty. -/
theorem nonempty_iff (U : Ultrafilter I) (M : S → Type w₁) (s : S) :
    Nonempty (MSUltrapower U M s) ↔ Nonempty (M s) := by
  rw [MSReducedProduct.nonempty_iff]
  obtain ⟨i₀, -⟩ := Ultrafilter.nonempty_of_mem (f := U) Filter.univ_mem
  exact ⟨fun h ↦ h i₀, fun h _ ↦ h⟩

/-- Canonical diagonal `L`-homomorphism `M →[L] MSUltrapower U M` (allowing empty sort carriers). -/
def constHom (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] : M →[L] MSUltrapower U M :=
  MSReducedProduct.liftHom (U : Filter I) (fun _ ↦ Hom.id L M)

/-- Definitional unfolding of `MSUltrapower.constHom` via `MSReducedProduct.liftHom`. -/
lemma constHom_def (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    constHom (L := L) U M = MSReducedProduct.liftHom (U : Filter I) (fun _ ↦ Hom.id L M) := rfl

/-- Applying `MSUltrapower.constHom` at sort `s` agrees with `MSUltrapower.const`. -/
@[simp, grind =] lemma constHom_apply (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M]
    (s : S) (x : M s) : constHom (L := L) U M s x = const U M s x := rfl

end MSUltrapower

/-! ### Unconditional Sort-Indexed Ultraproducts and Fiber-Uniformity Bridges -/

/-- Partial fiberwise sections of `M : I → S → Type w₁` at sort `s`, paired with a proof that `{i :
I | Nonempty (M i s)} ∈ (U : Filter I)`. -/
def MSUltraSection {I : Type z} (U : Ultrafilter I) (M : I → S → Type w₁) (s : S) :
    Type (max z w₁) :=
  Subtype fun _ : ∀ i : I, Nonempty (M i s) → M i s ↦ {i : I | Nonempty (M i s)} ∈ (U : Filter I)

/-- Equivalence relation of `U`-eventual fiberwise equality on `MSUltraSection U M s`. -/
@[instance_reducible] def msUltraSetoid {I : Type z} (U : Ultrafilter I) (M : I → S → Type w₁)
    (s : S) : Setoid (MSUltraSection U M s) where
  r a b := ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s), a.val i h = b.val i h
  iseqv :=
    ⟨fun _ ↦ Eventually.of_forall fun _ _ ↦ rfl,
      fun h ↦ h.mono fun _ hi hne ↦ (hi hne).symm,
      fun h₁ h₂ ↦ (h₁.and h₂).mono fun _ ⟨ha, hb⟩ hne ↦ (ha hne).trans (hb hne)⟩

/-- Unconditional sort-indexed ultraproduct `∏^ms_U M i` of `M : I → S → Type w₁` along `U :
Ultrafilter I`, allowing fiberwise empty sort carriers on `U`-negligible sets of indices. -/
def MSUltraproduct {I : Type z} (U : Ultrafilter I) (M : I → S → Type w₁) (s : S) :
    Type (max z w₁) := Quotient (msUltraSetoid U M s)

namespace MSUltraproduct

variable {I : Type z}

/-- Constructs an element of `MSUltraproduct U M s` from a partial section `a` and `ha`. -/
def mk (U : Ultrafilter I) {M : I → S → Type w₁} {s : S} (a : ∀ i : I, Nonempty (M i s) → M i s)
    (ha : {i : I | Nonempty (M i s)} ∈ (U : Filter I)) : MSUltraproduct U M s :=
  Quotient.mk (msUltraSetoid U M s) ⟨a, ha⟩

/-- Definitional unfolding of `MSUltraproduct.mk` as a quotient class of `msUltraSetoid`. -/
lemma mk_def (U : Ultrafilter I) {M : I → S → Type w₁} {s : S}
    (a : ∀ i : I, Nonempty (M i s) → M i s) (ha : {i : I | Nonempty (M i s)} ∈ (U : Filter I)) :
    mk U a ha = Quotient.mk (msUltraSetoid U M s) ⟨a, ha⟩ := rfl

/-- Quotient induction principle for `MSUltraproduct U M s`. -/
@[elab_as_elim] protected theorem ind {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    {P : MSUltraproduct U M s → Prop}
    (h : ∀ (a : ∀ i, Nonempty (M i s) → M i s) (ha : {i | Nonempty (M i s)} ∈ (U : Filter I)),
      P (mk U a ha))
    (x : MSUltraproduct U M s) : P x := Quotient.inductionOn x fun g ↦ h g.val g.property

/-- Two partial sections represent the same element of `MSUltraproduct U M s` iff they agree
`U`-eventually on all nonempty fibers. -/
@[grind =] theorem mk_eq_mk_iff {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    {a b : ∀ i : I, Nonempty (M i s) → M i s}
    {ha hb : {i : I | Nonempty (M i s)} ∈ (U : Filter I)} :
    mk U a ha = mk U b hb ↔ ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s), a i h = b i h :=
  Quotient.eq

/-- Chosen partial-section representative of `x : MSUltraproduct U M s`. -/
noncomputable def rep {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    (x : MSUltraproduct U M s) : MSUltraSection U M s := Quotient.out x

/-- The set of indices with nonempty `M i s` fiber belongs to `U` whenever `MSUltraproduct U M s`
has an element `x`. -/
lemma rep_nonempty_mem {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    (x : MSUltraproduct U M s) : {i : I | Nonempty (M i s)} ∈ (U : Filter I) := x.rep.property

/-- Forming the quotient class of the chosen representative `x.rep` recovers `x`. -/
@[simp] lemma mk_rep {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    (x : MSUltraproduct U M s) : mk U x.rep.val x.rep.property = x := Quotient.out_eq x

/-- The chosen representative of `mk U a ha` agrees `U`-eventually with `a` on nonempty fibers. -/
lemma rep_mk_eventually {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    (a : ∀ i : I, Nonempty (M i s) → M i s) (ha : {i : I | Nonempty (M i s)} ∈ (U : Filter I)) :
    ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s), (mk U a ha).rep.val i h = a i h :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (msUltraSetoid U M s) ⟨a, ha⟩))

/-- Two elements of `MSUltraproduct U M s` are equal iff their chosen partial-section
representatives agree `U`-eventually on nonempty fibers. -/
theorem eq_iff {U : Ultrafilter I} {M : I → S → Type w₁} {s : S} (x y : MSUltraproduct U M s) :
    x = y ↔ ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s), x.rep.val i h = y.rep.val i h := by
  refine ⟨fun h ↦ by subst h; exact Eventually.of_forall fun _ _ ↦ rfl, fun h ↦ ?_⟩
  rw [← mk_rep x, ← mk_rep y, mk_eq_mk_iff]; exact h

/-- Sort `s` of `MSUltraproduct U M` is nonempty iff `{i | Nonempty (M i s)} ∈ U`. -/
@[simp, grind =] theorem nonempty_iff {U : Ultrafilter I} {M : I → S → Type w₁} {s : S} :
    Nonempty (MSUltraproduct U M s) ↔ {i : I | Nonempty (M i s)} ∈ (U : Filter I) :=
  ⟨fun ⟨x⟩ ↦ x.rep_nonempty_mem, fun hs ↦ ⟨mk U (fun _ h ↦ Classical.choice h) hs⟩⟩

/-- Sort `s` of `MSUltraproduct U M` is empty iff `{i | Nonempty (M i s)} ∉ U`. -/
theorem isEmpty_iff {U : Ultrafilter I} {M : I → S → Type w₁} {s : S} :
    IsEmpty (MSUltraproduct U M s) ↔ {i : I | Nonempty (M i s)} ∉ (U : Filter I) := by
  rw [← not_nonempty_iff, nonempty_iff]

/-- If the nonempty-fiber set of sort `s` is not in `U`, then `M i s` is `U`-eventually empty. -/
lemma eventually_isEmpty_of_notMem {U : Ultrafilter I} {M : I → S → Type w₁} {s : S}
    (hs : {i : I | Nonempty (M i s)} ∉ (U : Filter I)) :
    ∀ᶠ i in (U : Filter I), IsEmpty (M i s) := by
  have hc : ∀ᶠ i in (U : Filter I), i ∈ {i : I | Nonempty (M i s)}ᶜ :=
    (Ultrafilter.mem_or_compl_mem U {i : I | Nonempty (M i s)}).resolve_left hs
  exact hc.mono fun _ hi ↦ not_nonempty_iff.mp hi

/-- Unconditional `L`-structure on `MSUltraproduct U M`, interpreting functions on `U`-eventually
nonempty fibers and relations via `U`-eventual fiberwise membership. -/
noncomputable instance instMSStructure (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] : L.MSStructure (MSUltraproduct U M) where
  funMap {n σ s} f xs :=
    mk U
      (fun i hne ↦ by
        classical
        exact if hi : ∀ k : Fin n, Nonempty (M i (σ k)) then
          MSStructure.funMap f fun k ↦ (xs k).rep.val i (hi k)
        else Classical.choice hne)
      (by
        have hall : ∀ᶠ i in (U : Filter I), ∀ k : Fin n, Nonempty (M i (σ k)) :=
          eventually_all.mpr fun k ↦ (xs k).rep_nonempty_mem
        exact hall.mono fun i hi ↦ ⟨MSStructure.funMap f fun k ↦ (xs k).rep.val i (hi k)⟩)
  relMap {n σ} R :=
    { xs | ∀ᶠ i in (U : Filter I), ∃ hi : ∀ k : Fin n, Nonempty (M i (σ k)),
        (fun k ↦ (xs k).rep.val i (hi k)) ∈ MSStructure.relMap R }

/-- The representative of `MSStructure.funMap f xs` in `MSUltraproduct U M` agrees `U`-eventually
with the fiberwise function evaluation on the representatives of `xs`. -/
lemma funMap_rep_eventually {U : Ultrafilter I} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]
    {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (xs : ∀ k : Fin n, MSUltraproduct U M (σ k)) :
    ∀ᶠ i in (U : Filter I), ∀ (hi : ∀ k : Fin n, Nonempty (M i (σ k))) (hs : Nonempty (M i s)),
      (MSStructure.funMap f xs).rep.val i hs =
        MSStructure.funMap f (fun k ↦ (xs k).rep.val i (hi k)) := by
  classical
  have hall : ∀ᶠ i in (U : Filter I), ∀ k : Fin n, Nonempty (M i (σ k)) :=
    eventually_all.mpr fun k ↦ (xs k).rep_nonempty_mem
  have hmem : {i : I | Nonempty (M i s)} ∈ (U : Filter I) :=
    hall.mono fun i hi ↦ ⟨MSStructure.funMap f fun k ↦ (xs k).rep.val i (hi k)⟩
  let a : ∀ i : I, Nonempty (M i s) → M i s := fun i hne ↦
    if hi : ∀ k : Fin n, Nonempty (M i (σ k)) then
      MSStructure.funMap f fun k ↦ (xs k).rep.val i (hi k)
    else Classical.choice hne
  have heq : MSStructure.funMap f xs = mk U a hmem :=
    mk_eq_mk_iff.mpr (Eventually.of_forall fun _ _ ↦ by congr 1)
  rw [heq]
  refine (rep_mk_eventually a hmem).mono fun i ho hi hs ↦ ?_
  rw [ho hs]; exact dite_eq_left_of_eq_true (eq_true hi)

/-- A tuple `xs` satisfies `R` in `MSUltraproduct U M` iff `U`-eventually all argument fibers are
nonempty and the chosen representatives satisfy `R`. -/
@[grind =] lemma mem_relMap_iff {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (xs : ∀ k : Fin n, MSUltraproduct U M (σ k)) :
    xs ∈ MSStructure.relMap R ↔ ∀ᶠ i in (U : Filter I),
      ∃ hi : ∀ k : Fin n, Nonempty (M i (σ k)),
        (fun k ↦ (xs k).rep.val i (hi k)) ∈ MSStructure.relMap R := Iff.rfl

/-- A tuple of `MSUltraproduct.mk` classes satisfies `R` iff `U`-eventually the argument fibers are
nonempty and the given partial sections satisfy `R`. -/
theorem mem_relMap_mk_iff {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (as : ∀ k : Fin n, ∀ i : I, Nonempty (M i (σ k)) → M i (σ k))
    (has : ∀ k : Fin n, {i : I | Nonempty (M i (σ k))} ∈ (U : Filter I)) :
    (fun k ↦ mk U (as k) (has k)) ∈ MSStructure.relMap R ↔ ∀ᶠ i in (U : Filter I),
      ∃ hi : ∀ k : Fin n, Nonempty (M i (σ k)),
        (fun k ↦ as k i (hi k)) ∈ MSStructure.relMap R := by
  rw [mem_relMap_iff]
  have hrep : ∀ᶠ i in (U : Filter I), ∀ k (hk : Nonempty (M i (σ k))),
      (mk U (as k) (has k)).rep.val i hk = as k i hk :=
    eventually_all.mpr fun k ↦ rep_mk_eventually (as k) (has k)
  refine eventually_congr (hrep.mono fun i hr ↦ ?_)
  exact ⟨fun ⟨hi, hmem⟩ ↦ ⟨hi, funext (fun k ↦ hr k (hi k)) ▸ hmem⟩,
    fun ⟨hi, hmem⟩ ↦ ⟨hi, funext (fun k ↦ (hr k (hi k)).symm) ▸ hmem⟩⟩

end MSUltraproduct

/-- Uniform sort nonemptiness of `M : I → S → Type w₁` along `U : Ultrafilter I`: every sort `s`
whose nonempty-fiber index set belongs to `U` is nonempty at every index `i : I`. -/
def IsUniformSortNonempty {I : Type z} (U : Ultrafilter I) (M : I → S → Type w₁) : Prop :=
  ∀ s : S, {i : I | Nonempty (M i s)} ∈ (U : Filter I) → ∀ i : I, Nonempty (M i s)

/-- Unfolding characterization of `IsUniformSortNonempty U M`. -/
@[grind =] lemma isUniformSortNonempty_iff {I : Type z} {U : Ultrafilter I}
    {M : I → S → Type w₁} : IsUniformSortNonempty U M ↔
      ∀ s : S, {i : I | Nonempty (M i s)} ∈ (U : Filter I) → ∀ i : I, Nonempty (M i s) := Iff.rfl

/-- Every family `M` with globally nonempty fibers `[∀ i s, Nonempty (M i s)]` satisfies
`IsUniformSortNonempty U M`. -/
theorem isUniformSortNonempty_of_nonempty {I : Type z} (U : Ultrafilter I) (M : I → S → Type w₁)
    [h : ∀ i s, Nonempty (M i s)] : IsUniformSortNonempty U M := fun s _ i ↦ h i s

/-- Every constant family `fun _ ↦ M` satisfies `IsUniformSortNonempty U (fun _ ↦ M)`
unconditionally (regardless of which sorts of `M` are empty or nonempty). -/
theorem isUniformSortNonempty_const {I : Type z} (U : Ultrafilter I) (M : S → Type w₁) :
    IsUniformSortNonempty U (fun _ ↦ M) := by
  intro s hs _; obtain ⟨_, hne⟩ := Ultrafilter.nonempty_of_mem hs; exact hne

/-- `IsUniformSortNonempty` is invariant under sortwise fiber equivalences. -/
theorem isUniformSortNonempty_congr {I : Type z} {U : Ultrafilter I} {M : I → S → Type w₁}
    {N : I → S → Type w₂} (e : ∀ i s, M i s ≃ N i s) :
    IsUniformSortNonempty U M ↔ IsUniformSortNonempty U N := by
  have heq : ∀ s, {i : I | Nonempty (M i s)} = {i : I | Nonempty (N i s)} :=
    fun s ↦ Set.ext fun i ↦ (e i s).nonempty_congr
  exact ⟨fun h s hs i ↦ (e i s).nonempty_congr.mp (h s (heq s ▸ hs) i),
    fun h s hs i ↦ (e i s).nonempty_congr.mpr (h s (heq s ▸ hs) i)⟩

/-- `IsUniformSortNonempty U M` holds iff `MSUltraproduct U M` and `MSReducedProduct (U : Filter I)
M` have the exact same nonempty sorts. -/
theorem isUniformSortNonempty_iff_nonempty_equiv {I : Type z} {U : Ultrafilter I}
    {M : I → S → Type w₁} : IsUniformSortNonempty U M ↔ ∀ s : S,
      Nonempty (MSUltraproduct U M s) ↔ Nonempty (MSReducedProduct (U : Filter I) M s) := by
  simp only [isUniformSortNonempty_iff, MSUltraproduct.nonempty_iff, MSReducedProduct.nonempty_iff]
  exact ⟨fun h s ↦ ⟨h s, fun hall ↦ Eventually.of_forall hall⟩, fun h s hs ↦ (h s).mp hs⟩

/-- Positive witness: on nontrivial `ULift Bool` index, sort, and carrier types,
`IsUniformSortNonempty` holds. -/
theorem exists_isUniformSortNonempty :
    ∃ I : Type z, Nontrivial I ∧ ∃ S : Type w, Nontrivial S ∧
      ∃ (U : Ultrafilter I) (M : I → S → Type w₁), (∀ i s, Nontrivial (M i s)) ∧
      IsUniformSortNonempty U M :=
  ⟨ULift.{z} Bool, nontrivial_ulift_bool, ULift.{w} Bool, nontrivial_ulift_bool,
    pure (ULift.up true), fun _ _ ↦ ULift.{w₁} Bool, fun _ _ ↦ nontrivial_ulift_bool,
    fun _ _ _ ↦ ⟨ULift.up true⟩⟩

/-- Negative witness: on nontrivial `ULift Bool` index and sort types, a family with nontrivial
`ULift Bool` fibers on `U` and an empty fiber outside `U` violates `IsUniformSortNonempty`. -/
theorem exists_not_isUniformSortNonempty :
    ∃ I : Type z, Nontrivial I ∧ ∃ S : Type w, Nontrivial S ∧
      ∃ (U : Ultrafilter I) (M : I → S → Type w₁), (∃ i, ∀ s, Nontrivial (M i s)) ∧
      ¬ IsUniformSortNonempty U M := by
  let I₀ := ULift.{z} Bool; let S₀ := ULift.{w} Bool
  let U₀ : Ultrafilter I₀ := pure (ULift.up true)
  let M₀ : I₀ → S₀ → Type w₁ := fun i s ↦
    match i.down, s.down with | false, true => PEmpty.{w₁ + 1} | _, _ => ULift.{w₁} Bool
  refine ⟨I₀, nontrivial_ulift_bool, S₀, nontrivial_ulift_bool, U₀, M₀,
    ⟨ULift.up true, fun s ↦ by cases hs : s.down <;> exact nontrivial_ulift_bool⟩, fun hU ↦ ?_⟩
  obtain ⟨x⟩ := hU (ULift.up true) (Ultrafilter.mem_pure.mpr ⟨ULift.up true⟩) (ULift.up false)
  exact PEmpty.elim x

namespace MSUltraproduct

variable {I : Type z}

/-- Sortwise bijection `MSUltraproduct U M s ≃ MSReducedProduct (U : Filter I) M s` under `hU`. -/
def equivReducedProductSort {U : Ultrafilter I} {M : I → S → Type w₁}
    (hU : IsUniformSortNonempty U M) (s : S) :
    MSUltraproduct U M s ≃ MSReducedProduct (U : Filter I) M s where
  toFun x := Quotient.liftOn x
    (fun g ↦ (fun i ↦ g.val i (hU s g.property i) : MSReducedProduct (U : Filter I) M s))
    fun _ _ hg ↦ MSReducedProduct.coe_eq_coe_iff.mpr (hg.mono fun _ hi ↦ hi _)
  invFun q := Quotient.liftOn' q
    (fun a : ∀ i, M i s ↦ mk U (fun i _ ↦ a i) (Eventually.of_forall fun i ↦ ⟨a i⟩))
    fun _ _ ha ↦ mk_eq_mk_iff.mpr (ha.mono fun _ hi _ ↦ hi)
  left_inv x := MSUltraproduct.ind (fun _ _ ↦
    mk_eq_mk_iff.mpr (Eventually.of_forall fun _ _ ↦ rfl)) x
  right_inv q := MSReducedProduct.ind (fun _ ↦ rfl) q

/-- Evaluation of `equivReducedProductSort` on a partial-section class `mk U a ha`. -/
@[simp] lemma equivReducedProductSort_mk {U : Ultrafilter I} {M : I → S → Type w₁}
    (hU : IsUniformSortNonempty U M) (s : S) (a : ∀ i : I, Nonempty (M i s) → M i s)
    (ha : {i : I | Nonempty (M i s)} ∈ (U : Filter I)) : equivReducedProductSort hU s (mk U a ha) =
      (fun i ↦ a i (hU s ha i) : MSReducedProduct (U : Filter I) M s) := rfl

private lemma equivReducedProductSort_eq_rep {U : Ultrafilter I} {M : I → S → Type w₁}
    (hU : IsUniformSortNonempty U M) (s : S) (x : MSUltraproduct U M s) :
    equivReducedProductSort hU s x =
      (fun i ↦ x.rep.val i (hU s x.rep_nonempty_mem i) : MSReducedProduct (U : Filter I) M s) := by
  conv_lhs => rw [← mk_rep x, equivReducedProductSort_mk]

/-- Canonical `L`-isomorphism `MSUltraproduct U M ≃[L] MSReducedProduct (U : Filter I) M` under
fiber-uniform sort nonemptiness `hU : IsUniformSortNonempty U M`. -/
noncomputable def equivReducedProduct {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (hU : IsUniformSortNonempty U M) :
    MSUltraproduct U M ≃[L] MSReducedProduct (U : Filter I) M where
  toEquiv := equivReducedProductSort hU
  map_fun' {n σ s} f xs := by
    let y : MSUltraproduct U M s := MSStructure.funMap f xs
    change equivReducedProductSort hU s y =
      MSStructure.funMap f (fun k ↦ equivReducedProductSort hU (σ k) (xs k))
    rw [equivReducedProductSort_eq_rep hU s y]
    simp_rw [fun k ↦ equivReducedProductSort_eq_rep hU (σ k) (xs k)]
    rw [MSReducedProduct.funMap_coe, MSReducedProduct.coe_eq_coe_iff]
    exact (funMap_rep_eventually f xs).mono fun i hfun ↦
      hfun (fun k ↦ hU (σ k) (xs k).rep_nonempty_mem i) (hU s y.rep_nonempty_mem i)
  map_rel' {n σ} R xs := by
    change (fun k ↦ equivReducedProductSort hU (σ k) (xs k)) ∈ MSStructure.relMap R ↔ _
    simp_rw [fun k ↦ equivReducedProductSort_eq_rep hU (σ k) (xs k)]
    rw [MSReducedProduct.mem_relMap_coe_iff, mem_relMap_iff]
    exact ⟨fun h ↦ h.mono fun i hr ↦ ⟨fun k ↦ hU (σ k) (xs k).rep_nonempty_mem i, hr⟩,
      fun h ↦ h.mono fun _ ⟨_, hr⟩ ↦ hr⟩

/-- Evaluation of `equivReducedProduct` on a partial-section class `mk U a ha`. -/
@[simp, grind =] lemma equivReducedProduct_mk {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (hU : IsUniformSortNonempty U M) {s : S}
    (a : ∀ i : I, Nonempty (M i s) → M i s) (ha : {i : I | Nonempty (M i s)} ∈ (U : Filter I)) :
    equivReducedProduct (L := L) hU s (mk U a ha) =
      (fun i ↦ a i (hU s ha i) : MSReducedProduct (U : Filter I) M s) := rfl

/-- Evaluation of `(equivReducedProduct hU).symm` on a coordinate-section germ. -/
@[simp, grind =] lemma equivReducedProduct_symm_coe {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (hU : IsUniformSortNonempty U M) {s : S} (a : ∀ i : I, M i s) :
    (equivReducedProduct (L := L) hU).symm s (a : MSReducedProduct (U : Filter I) M s) =
      mk U (fun i _ ↦ a i) (Eventually.of_forall fun i ↦ ⟨a i⟩) := rfl

/-- `MSUltraproduct U M` and `MSReducedProduct (U : Filter I) M` are `L`-isomorphic iff
`IsUniformSortNonempty U M` holds. -/
theorem nonempty_equivReducedProduct_iff {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] :
    Nonempty (MSUltraproduct U M ≃[L] MSReducedProduct (U : Filter I) M) ↔
      IsUniformSortNonempty U M :=
  ⟨fun ⟨e⟩ ↦ isUniformSortNonempty_iff_nonempty_equiv.mpr fun s ↦ (e.toEquiv s).nonempty_congr,
    fun hU ↦ ⟨equivReducedProduct hU⟩⟩

/-- Canonical `L`-isomorphism `MSUltraproduct U M ≃[L] MSReducedProduct (U : Filter I) M` whenever
every coordinate sort fiber `M i s` is nonempty. -/
noncomputable def equivReducedProductOfNonempty (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] [∀ i s, Nonempty (M i s)] :
    MSUltraproduct U M ≃[L] MSReducedProduct (U : Filter I) M :=
  equivReducedProduct (isUniformSortNonempty_of_nonempty U M)

/-- Definitional unfolding of `equivReducedProductOfNonempty` via `equivReducedProduct`. -/
lemma equivReducedProductOfNonempty_def (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] [∀ i s, Nonempty (M i s)] :
    equivReducedProductOfNonempty (L := L) U M =
      equivReducedProduct (isUniformSortNonempty_of_nonempty U M) := rfl

/-- Evaluation of `equivReducedProductOfNonempty` on a partial-section class `mk U a ha`. -/
@[simp] lemma equivReducedProductOfNonempty_mk (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] [h : ∀ i s, Nonempty (M i s)] {s : S}
    (a : ∀ i : I, Nonempty (M i s) → M i s) (ha : {i : I | Nonempty (M i s)} ∈ (U : Filter I)) :
    equivReducedProductOfNonempty (L := L) U M s (mk U a ha) =
      (fun i ↦ a i (h i s) : MSReducedProduct (U : Filter I) M s) := rfl

/-- Evaluation of `(equivReducedProductOfNonempty U M).symm` on a coordinate-section germ. -/
@[simp] lemma equivReducedProductOfNonempty_symm_coe (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] [∀ i s, Nonempty (M i s)] {s : S} (a : ∀ i : I, M i s) :
    (equivReducedProductOfNonempty (L := L) U M).symm s (a : MSReducedProduct (U : Filter I) M s) =
      mk U (fun i _ ↦ a i) (Eventually.of_forall fun i ↦ ⟨a i⟩) := rfl

/-- Unconditional canonical `L`-isomorphism `MSUltraproduct U (fun _ ↦ M) ≃[L] MSUltrapower U M` for
any `L`-structure `M` (allowing arbitrary empty or nonempty sort carriers). -/
noncomputable def equivUltrapower (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    MSUltraproduct U (fun _ ↦ M) ≃[L] MSUltrapower U M :=
  equivReducedProduct (isUniformSortNonempty_const U M)

/-- Definitional unfolding of `equivUltrapower` via `equivReducedProduct`. -/
lemma equivUltrapower_def (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    equivUltrapower (L := L) U M = equivReducedProduct (isUniformSortNonempty_const U M) := rfl

/-- Evaluation of `equivUltrapower` on a partial-section class `mk U a ha`. -/
@[simp] lemma equivUltrapower_mk (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] {s : S}
    (a : I → Nonempty (M s) → M s)
    (ha : Set.ofPred (Function.const I (Nonempty (M s))) ∈ (U : Filter I)) :
    equivUltrapower (L := L) U M s (mk U a ha) =
      (fun i ↦ a i (isUniformSortNonempty_const U M s ha i) : MSUltrapower U M s) := rfl

/-- Evaluation of `(equivUltrapower U M).symm` on a coordinate-section germ. -/
@[simp] lemma equivUltrapower_symm_coe (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M]
    {s : S} (a : I → M s) : (equivUltrapower (L := L) U M).symm s (a : MSUltrapower U M s) =
      mk U (fun i _ ↦ a i) (Eventually.of_forall fun i ↦ ⟨a i⟩) := rfl

/-! ### Many-Sorted Łoś Theorem and Ultrapower Elementary Embeddings -/

private lemma bvar_nonempty_eventually (U : Ultrafilter I) (M : I → S → Type w₁)
    {Γ : List S} (xs : ∀ ⦃s⦄, BVar Γ s → MSUltraproduct U M s) :
    ∀ᶠ i in (U : Filter I), ∀ r, BVar Γ r → Nonempty (M i r) :=
  (eventually_all.mpr fun p : Σ r, BVar Γ r ↦ (xs p.2).rep_nonempty_mem).mono
    fun _ hi r u ↦ hi ⟨r, u⟩

private lemma term_realize_bvar_eventually (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] {Γ : List S} (xs : ∀ ⦃s⦄, BVar Γ s → MSUltraproduct U M s)
    {s : S} (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) :
    ∀ᶠ i in (U : Filter I), ∀ (hΓ : ∀ r, BVar Γ r → Nonempty (M i r)) (hs : Nonempty (M i s)),
      (t.realize (fun r ↦ Sum.elim Empty.elim (@xs r))).rep.val i hs =
        t.realize (M := M i) (fun r ↦ Sum.elim Empty.elim (fun u ↦ (xs u).rep.val i (hΓ r u))) := by
  induction t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr _ => exact Eventually.of_forall fun _ _ _ ↦ rfl
  | @func n σ s₀ f ts ih =>
    have hall_ih := eventually_all.mpr ih
    let ys : ∀ k : Fin n, MSUltraproduct U M (σ k) :=
      fun k ↦ (ts k).realize (fun r ↦ Sum.elim Empty.elim (@xs r))
    have hall_ne : ∀ᶠ i in (U : Filter I), ∀ k : Fin n, Nonempty (M i (σ k)) :=
      eventually_all.mpr fun k ↦ (ys k).rep_nonempty_mem
    refine ((funMap_rep_eventually f ys).and (hall_ne.and hall_ih)).mono
      fun i ⟨hf, hne, heq⟩ hΓ hs ↦ ?_
    simp only [MSTerm.realize_func]; rw [hf hne hs]
    exact congrArg (MSStructure.funMap f) (funext fun k ↦ heq k hΓ (hne k))

private lemma not_eventually_false (U : Ultrafilter I) : ¬ (∀ᶠ _ : I in (U : Filter I), False) :=
  fun h ↦ (Ultrafilter.neBot U).ne (empty_mem_iff_bot.mp h)

private lemma realize_all_step (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] {Γ₀ : List S} {s₀ : S}
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ₀))
    (ih : ∀ xs : ∀ ⦃s⦄, BVar (s₀ :: Γ₀) s → MSUltraproduct U M s,
      θ.Realize (fun _ ↦ Empty.elim) xs ↔
        ∀ᶠ i in (U : Filter I), ∃ hΓ : ∀ r, BVar (s₀ :: Γ₀) r → Nonempty (M i r),
          θ.Realize (M := M i) (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ (xs u).rep.val i (hΓ r u)))
    (xs : ∀ ⦃s⦄, BVar Γ₀ s → MSUltraproduct U M s) : (θ.all s₀).Realize (fun _ ↦ Empty.elim) xs ↔
      ∀ᶠ i in (U : Filter I), ∃ hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r),
        (θ.all s₀).Realize (M := M i) (fun _ ↦ Empty.elim)
          (fun ⦃r⦄ u ↦ (xs u).rep.val i (hΓ r u)) := by
  have hmem := bvar_nonempty_eventually U M xs
  rw [MSBoundedFormula.realize_all]; simp_rw [MSBoundedFormula.realize_all]
  by_cases hs₀ : {i : I | Nonempty (M i s₀)} ∈ (U : Filter I)
  · refine ⟨fun hall ↦ ?_, fun hev a ↦ ?_⟩
    · by_contra hnot; rw [← Ultrafilter.eventually_not] at hnot
      have hex : ∀ i, Nonempty (M i s₀) → (hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r)) →
          (¬ ∃ hΓ' : ∀ r, BVar Γ₀ r → Nonempty (M i r),
            ∀ a : M i s₀, θ.Realize (M := M i) (fun _ ↦ Empty.elim)
              (BVar.cons a fun ⦃r⦄ u ↦ (xs u).rep.val i (hΓ' r u))) →
          ∃ a : M i s₀, ¬ θ.Realize (M := M i) (fun _ ↦ Empty.elim)
            (BVar.cons a fun ⦃r⦄ u ↦ (xs u).rep.val i (hΓ r u)) := by
        intro i _ hΓ hn; by_contra hall_a
        exact hn ⟨hΓ, fun a ↦ Classical.not_not.mp fun hna ↦ hall_a ⟨a, hna⟩⟩
      classical
      let a_sec : ∀ i : I, Nonempty (M i s₀) → M i s₀ := fun i hne ↦
        if hc : ∃ hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r),
            ¬ ∃ hΓ' : ∀ r, BVar Γ₀ r → Nonempty (M i r),
              ∀ a : M i s₀, θ.Realize (M := M i) (fun _ ↦ Empty.elim)
                (BVar.cons a fun ⦃r⦄ u ↦ (xs u).rep.val i (hΓ' r u)) then
          Classical.choose (hex i hne hc.choose hc.choose_spec)
        else Classical.choice hne
      have haU := (ih (BVar.cons (mk U a_sec hs₀) xs)).mp (hall (mk U a_sec hs₀))
      have hout := rep_mk_eventually a_sec hs₀
      refine not_eventually_false U
        ((haU.and (hout.and (hmem.and hnot))).mono fun i ⟨⟨hΓ₁, hθ⟩, ho, hΓ, hn⟩ ↦ ?_)
      have hne : Nonempty (M i s₀) := hΓ₁ s₀ BVar.zero
      have hc : ∃ hΓ₀ : ∀ r, BVar Γ₀ r → Nonempty (M i r), _ := ⟨hΓ, hn⟩
      apply Classical.choose_spec (hex i hne hc.choose hc.choose_spec)
      convert hθ using 1; funext r u; cases u with
      | zero =>
        change Classical.choose _ = (mk U a_sec hs₀).rep.val i (hΓ₁ s₀ BVar.zero)
        rw [ho (hΓ₁ s₀ BVar.zero)]; dsimp only [a_sec]
        rw [dite_eq_left_of_eq_true (eq_true hc)]
      | succ _ => rfl
    · rw [ih (BVar.cons a xs)]
      have ha_ne : ∀ᶠ i in (U : Filter I), Nonempty (M i s₀) := a.rep_nonempty_mem
      refine (hev.and ha_ne).mono fun i ⟨⟨hΓ, hall_i⟩, hne⟩ ↦
        ⟨fun r u ↦ match u with | .zero => hne | .succ w => hΓ r w, ?_⟩
      convert hall_i (a.rep.val i hne) using 1; funext r u; cases u <;> rfl
  · exact ⟨fun _ ↦ (hmem.and (eventually_isEmpty_of_notMem hs₀)).mono
        fun _ ⟨hΓ, hE⟩ ↦ ⟨hΓ, fun a ↦ hE.elim a⟩,
      fun _ a ↦ (isEmpty_iff.mpr hs₀).elim a⟩

/-- **Unconditional Many-Sorted Łoś Theorem (Bounded Formulas)**: a bounded formula `φ` with no free
variables is satisfied in `MSUltraproduct U M` at `xs` if and only if `U`-eventually `M i` has
nonempty fibers along `Γ` and satisfies `φ` at the chosen partial-section representatives of
`xs` (requiring zero nonemptiness assumptions on sorts or structures). -/
theorem realize_boundedFormula_iff (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
    (xs : ∀ ⦃s⦄, BVar Γ s → MSUltraproduct U M s) : φ.Realize (fun _ ↦ Empty.elim) xs ↔
      ∀ᶠ i in (U : Filter I), ∃ hΓ : ∀ r, BVar Γ r → Nonempty (M i r),
        φ.Realize (M := M i) (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ (xs u).rep.val i (hΓ r u)) := by
  induction φ with
  | falsum =>
    rw [show (MSBoundedFormula.falsum : L.MSBoundedFormula (fun _ ↦ Empty) _).Realize
        (fun _ ↦ Empty.elim) xs ↔ False from MSBoundedFormula.realize_bot]
    exact ⟨False.elim, fun h ↦ not_eventually_false U (h.mono fun i ⟨_, hf⟩ ↦
      (MSBoundedFormula.realize_bot (M := M i)).mp hf)⟩
  | @equal Γ₀ s₀ t₁ t₂ =>
    have hmem := bvar_nonempty_eventually U M xs
    have ht₁ := term_realize_bvar_eventually U M xs t₁
    have ht₂ := term_realize_bvar_eventually U M xs t₂
    have hs₀ : ∀ᶠ i in (U : Filter I), Nonempty (M i s₀) :=
      (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))).rep_nonempty_mem
    rw [MSBoundedFormula.realize_equal, eq_iff]
    refine ⟨fun heq ↦ (heq.and (hmem.and (hs₀.and (ht₁.and ht₂)))).mono
        fun i ⟨he, hΓ, hs, h₁, h₂⟩ ↦
          ⟨hΓ, by rw [MSBoundedFormula.realize_equal, ← h₁ hΓ hs, ← h₂ hΓ hs, he hs]⟩,
      fun hev ↦ (hev.and (ht₁.and ht₂)).mono fun i ⟨⟨hΓ, he⟩, h₁, h₂⟩ hs ↦ ?_⟩
    rw [MSBoundedFormula.realize_equal] at he; rw [h₁ hΓ hs, h₂ hΓ hs, he]
  | @rel Γ₀ n σ R ts =>
    have hmem := bvar_nonempty_eventually U M xs
    have hts := eventually_all.mpr fun k ↦ term_realize_bvar_eventually U M xs (ts k)
    have hne : ∀ᶠ i in (U : Filter I), ∀ k : Fin n, Nonempty (M i (σ k)) :=
      eventually_all.mpr fun k ↦
        ((ts k).realize (fun r ↦ Sum.elim Empty.elim (@xs r))).rep_nonempty_mem
    rw [MSBoundedFormula.realize_rel, mem_relMap_iff]
    refine ⟨fun hr ↦ (hr.and (hmem.and hts)).mono fun i ⟨⟨hi, hrm⟩, hΓ, heq⟩ ↦ ⟨hΓ, ?_⟩,
      fun hr ↦ (hr.and (hne.and hts)).mono fun i ⟨⟨hΓ, hrm⟩, hi, heq⟩ ↦ ⟨hi, ?_⟩⟩
    · rw [MSBoundedFormula.realize_rel]
      convert hrm using 1; exact funext fun k ↦ (heq k hΓ (hi k)).symm
    · rw [MSBoundedFormula.realize_rel] at hrm
      convert hrm using 1; exact funext fun k ↦ heq k hΓ (hi k)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hmem := bvar_nonempty_eventually U M xs
    rw [MSBoundedFormula.realize_imp, ih₁ xs, ih₂ xs, ← Ultrafilter.eventually_imp]
    refine eventually_congr (hmem.mono fun i hΓ ↦ ?_)
    simp only [MSBoundedFormula.realize_imp]
    exact ⟨fun h ↦ ⟨hΓ, fun h₁ ↦ (h ⟨hΓ, h₁⟩).2⟩, fun ⟨_, h⟩ ⟨_, h₁⟩ ↦ ⟨hΓ, h h₁⟩⟩
  | @all Γ₀ s₀ θ ih => exact realize_all_step U M θ ih xs

/-- **Unconditional Many-Sorted Łoś Theorem (Sentences)**: for every `L`-sentence `σ` and arbitrary
structures `M i` (allowing empty sort carriers and empty structures), `MSUltraproduct U M ⊨ σ`
holds if and only if `M i ⊨ σ` holds `U`-eventually. -/
@[simp] theorem realize_sentence_iff (U : Ultrafilter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] (σ : L.MSSentence) :
    MSUltraproduct U M ⊨ σ ↔ ∀ᶠ i in (U : Filter I), M i ⊨ σ := by
  rw [MSSentence.realize_iff, realize_boundedFormula_iff U M σ BVar.elimNil]
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  rw [MSSentence.realize_iff]
  refine ⟨fun ⟨hΓ, h⟩ ↦ ?_, fun h ↦ Exists.intro (fun _ u ↦ nomatch u) ?_⟩
  · have heq : (fun ⦃r⦄ (u : BVar [] r) ↦
        (BVar.elimNil (M := MSUltraproduct U M) u).rep.val i (hΓ r u)) = BVar.elimNil :=
      BVar.eq_elimNil _
    rwa [heq] at h
  · have heq : (fun ⦃r⦄ (u : BVar [] r) ↦
        (BVar.elimNil (M := MSUltraproduct U M) u).rep.val i (nomatch u)) = BVar.elimNil :=
      BVar.eq_elimNil _
    rwa [heq]

end MSUltraproduct

namespace MSReducedProduct

variable {I : Type z}

private lemma appendVals_coe {F : Filter I} {M : I → S → Type w₁} :
    ∀ {Δ₁ Δ₂ : List S} (v₁ : ∀ i s, BVar Δ₁ s → M i s) (v₂ : ∀ i s, BVar Δ₂ s → M i s)
      {s : S} (u : BVar (Δ₁ ++ Δ₂) s),
      (fun i ↦ BVar.appendVals (v₁ i) (v₂ i) s u : MSReducedProduct F M s) =
        BVar.appendVals (fun r w ↦ (fun i ↦ v₁ i r w : MSReducedProduct F M r))
          (fun r z ↦ (fun i ↦ v₂ i r z : MSReducedProduct F M r)) s u
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: _, _, v₁, v₂, _, .succ u => appendVals_coe (fun i r w ↦ v₁ i r w.succ) v₂ u

private lemma realize_mapVars_append {N : S → Type*} [L.MSStructure N] {Δ Γ : List S}
    (φ₀ : L.MSBoundedFormula (BVar Δ) Γ) (w : ∀ s, BVar Δ s → N s) (zs : ∀ ⦃s⦄, BVar Γ s → N s) :
    (φ₀.mapVars fun ⦃_⦄ x ↦ Sum.inr (x.elim BVar.inlAppend (BVar.inrAppend Δ))).Realize
        (fun _ ↦ Empty.elim) (fun ⦃s⦄ u ↦ BVar.appendVals w (fun _ z ↦ zs z) s u) ↔
      φ₀.Realize w zs := by
  rw [MSBoundedFormula.realize_mapVars]
  refine Eq.to_iff (congrArg₂ φ₀.Realize (funext fun _ ↦ funext fun _ ↦ ?_)
    (funext fun _ ↦ funext fun _ ↦ ?_))
  · simp only [Sum.elim_inr, Sum.elim_inl, BVar.appendVals_inlAppend]
  · simp only [Sum.elim_inr, BVar.appendVals_inrAppend]

/-- **Filter-Germ Many-Sorted Łoś Theorem (Bounded Formulas)**: under uniform sort nonemptiness `hU
: IsUniformSortNonempty U M`, every bounded formula `φ` in arbitrary free variables `α` and
bound context `Γ` is satisfied in `MSReducedProduct (U : Filter I) M` at coordinate-germ
valuations if and only if it holds `U`-eventually across the coordinate structures `M i`. -/
theorem realize_boundedFormula_iff {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] {α : S → Type z₁} {Γ : List S} (hU : IsUniformSortNonempty U M)
    (φ : L.MSBoundedFormula α Γ) (v : ∀ i s, α s → M i s) (xs : ∀ i ⦃s⦄, BVar Γ s → M i s) :
    φ.Realize (fun s a ↦ (fun i ↦ v i s a : MSReducedProduct (U : Filter I) M s))
        (fun ⦃s⦄ u ↦ (fun i ↦ xs i u : MSReducedProduct (U : Filter I) M s)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (v i) (xs i) := by
  obtain ⟨Δ, g, φ₀, rfl⟩ := MSBoundedFormula.exists_bvar_relabelFree φ
  simp only [MSBoundedFormula.realize_relabelFree]
  let ψ₀ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ Γ) :=
    φ₀.mapVars fun ⦃_⦄ x ↦ Sum.inr (x.elim BVar.inlAppend (BVar.inrAppend Δ))
  let bs : ∀ i ⦃s⦄, BVar (Δ ++ Γ) s → M i s :=
    fun i ⦃s⦄ u ↦ BVar.appendVals (fun r w ↦ v i r (g w)) (fun r z ↦ xs i z) s u
  have hbs_coe : (fun ⦃s⦄ u ↦ (fun i ↦ bs i u : MSReducedProduct (U : Filter I) M s)) =
      fun ⦃s⦄ u ↦ BVar.appendVals
        (fun r w ↦ (fun i ↦ v i r (g w) : MSReducedProduct (U : Filter I) M r))
        (fun r z ↦ (fun i ↦ xs i z : MSReducedProduct (U : Filter I) M r)) s u :=
    funext fun _ ↦ funext fun u ↦ appendVals_coe _ _ u
  rw [← realize_mapVars_append φ₀, ← hbs_coe]; simp_rw [← realize_mapVars_append φ₀]
  let e := (MSUltraproduct.equivReducedProduct (L := L) hU).symm
  have htrans := e.realize_boundedFormula ψ₀ (fun _ ↦ Empty.elim)
    (fun ⦃s⦄ u ↦ (fun i ↦ bs i u : MSReducedProduct (U : Filter I) M s))
  have hempty : (fun s (a : Empty) ↦ e s (Empty.elim a)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  let qs : ∀ ⦃s⦄, BVar (Δ ++ Γ) s → MSUltraproduct U M s :=
    fun ⦃s⦄ u ↦ MSUltraproduct.mk U (fun i _ ↦ bs i u) (Eventually.of_forall fun i ↦ ⟨bs i u⟩)
  have hqs : (fun ⦃s⦄ u ↦ e s (fun i ↦ bs i u : MSReducedProduct (U : Filter I) M s)) = qs :=
    funext fun _ ↦ funext fun _ ↦ MSUltraproduct.equivReducedProduct_symm_coe (L := L) hU _
  rw [hempty, hqs] at htrans; rw [← htrans, MSUltraproduct.realize_boundedFormula_iff U M ψ₀ qs]
  have hrep : ∀ᶠ i in (U : Filter I), ∀ (p : Σ r, BVar (Δ ++ Γ) r) (h : Nonempty (M i p.1)),
      (qs p.2).rep.val i h = bs i p.2 :=
    eventually_all.mpr fun p ↦ MSUltraproduct.rep_mk_eventually
      (fun i _ ↦ bs i p.2) (Eventually.of_forall fun i ↦ ⟨bs i p.2⟩)
  refine eventually_congr (hrep.mono fun i hr ↦
    ⟨fun ⟨hΞ, hψ⟩ ↦ ?_, fun hψ ↦ ⟨fun _ u ↦ ⟨bs i u⟩, ?_⟩⟩)
  · have h₁ : (fun ⦃r⦄ u ↦ (qs u).rep.val i (hΞ r u)) = bs i :=
      funext fun r ↦ funext fun u ↦ hr ⟨r, u⟩ (hΞ r u)
    rwa [h₁] at hψ
  · have h₂ : (fun ⦃r⦄ u ↦ (qs u).rep.val i ⟨bs i u⟩) = bs i :=
      funext fun r ↦ funext fun u ↦ hr ⟨r, u⟩ ⟨bs i u⟩
    rwa [h₂]

/-- Filter-germ Łoś theorem for open formulas `φ : L.MSFormula α` under `IsUniformSortNonempty`. -/
theorem realize_formula_iff {U : Ultrafilter I} {M : I → S → Type w₁} [∀ i, L.MSStructure (M i)]
    {α : S → Type z₁} (hU : IsUniformSortNonempty U M) (φ : L.MSFormula α)
    (v : ∀ i s, α s → M i s) :
    φ.Realize (fun s a ↦ (fun i ↦ v i s a : MSReducedProduct (U : Filter I) M s)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (v i) := by
  simp only [MSFormula.realize_iff]
  let xs₀ : ∀ i ⦃s⦄, BVar ([] : List S) s → M i s := fun i ⦃_⦄ u ↦ BVar.elimNil (M := M i) u
  have h := realize_boundedFormula_iff hU φ v xs₀
  have heq : (fun ⦃s⦄ (u : BVar [] s) ↦
      (fun i ↦ xs₀ i u : MSReducedProduct (U : Filter I) M s)) = BVar.elimNil := BVar.eq_elimNil _
  rwa [heq] at h

/-- **Filter-Germ Many-Sorted Łoś Theorem (Sentences)**: under `hU : IsUniformSortNonempty U M`,
`MSReducedProduct (U : Filter I) M ⊨ σ` holds if and only if `M i ⊨ σ` holds `U`-eventually. -/
theorem realize_sentence_iff {U : Ultrafilter I} {M : I → S → Type w₁}
    [∀ i, L.MSStructure (M i)] (hU : IsUniformSortNonempty U M) (σ : L.MSSentence) :
    MSReducedProduct (U : Filter I) M ⊨ σ ↔ ∀ᶠ i in (U : Filter I), M i ⊨ σ :=
  (MSUltraproduct.equivReducedProduct hU).realize_sentence σ |>.symm.trans
    (MSUltraproduct.realize_sentence_iff U M σ)

end MSReducedProduct

namespace MSUltrapower

variable {I : Type z}

/-- Canonical ultrapower elementary embedding `M ↪ₑ[L] MSUltrapower U M` given by the constant-germ
diagonal map `MSUltrapower.const` (unconditional on `M`, allowing empty sort carriers). -/
noncomputable def elementaryEmbedding (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    M ↪ₑ[L] MSUltrapower U M where
  toFun := const U M
  map_formula' φ v := by
    change φ.Realize (fun s u ↦ ((fun _ : I ↦ v s u) : MSUltrapower U M s)) ↔ φ.Realize v
    rw [MSReducedProduct.realize_formula_iff (isUniformSortNonempty_const U M) φ (fun _ ↦ v),
      eventually_const]

/-- Evaluation of `MSUltrapower.elementaryEmbedding` at sort `s` agrees with `const`. -/
@[simp, grind =] lemma elementaryEmbedding_apply (U : Ultrafilter I) (M : S → Type w₁)
    [L.MSStructure M] (s : S) (x : M s) :
    elementaryEmbedding (L := L) U M s x = const U M s x := rfl

/-- The underlying function family of `MSUltrapower.elementaryEmbedding` is `const`. -/
lemma elementaryEmbedding_toFun (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    (elementaryEmbedding (L := L) U M : ∀ s, M s → MSUltrapower U M s) = const U M := rfl

/-- The underlying `L`-homomorphism of `MSUltrapower.elementaryEmbedding` is `constHom`. -/
@[simp] lemma elementaryEmbedding_toHom (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    (elementaryEmbedding (L := L) U M).toHom = constHom (L := L) U M := Hom.ext rfl

/-- Every multi-sorted `L`-structure `M` (with arbitrary empty or nonempty sorts) is elementarily
equivalent to its ultrapower `MSUltrapower U M`. -/
theorem elementarilyEquivalent (U : Ultrafilter I) (M : S → Type w₁) [L.MSStructure M] :
    M ≅[L] MSUltrapower U M := (elementaryEmbedding (L := L) U M).elementarilyEquivalent

end MSUltrapower

namespace Equiv

variable {I : Type z}

/-- Sortwise bijection on `MSReducedProduct F` induced by coordinatewise equivalences. -/
def mapReducedProductSort (F : Filter I) {M : I → S → Type w₁} {N : I → S → Type w₂}
    (g : ∀ i s, M i s ≃ N i s) (s : S) : MSReducedProduct F M s ≃ MSReducedProduct F N s where
  toFun q := Quotient.liftOn' q
    (fun a : ∀ i, M i s ↦ (fun i ↦ g i s (a i) : MSReducedProduct F N s))
    fun _ _ ha ↦ MSReducedProduct.coe_eq_coe_iff.mpr (ha.mono fun i hi ↦ congrArg (g i s) hi)
  invFun q := Quotient.liftOn' q
    (fun b : ∀ i, N i s ↦ (fun i ↦ (g i s).symm (b i) : MSReducedProduct F M s))
    fun _ _ hb ↦ MSReducedProduct.coe_eq_coe_iff.mpr (hb.mono fun i hi ↦ congrArg (g i s).symm hi)
  left_inv q := MSReducedProduct.ind (fun a ↦ MSReducedProduct.coe_eq_coe_iff.mpr
    (Eventually.of_forall fun i ↦ (g i s).symm_apply_apply (a i))) q
  right_inv q := MSReducedProduct.ind (fun b ↦ MSReducedProduct.coe_eq_coe_iff.mpr
    (Eventually.of_forall fun i ↦ (g i s).apply_symm_apply (b i))) q

/-- Evaluation of `mapReducedProductSort` on a coordinate-section germ. -/
@[simp] lemma mapReducedProductSort_coe (F : Filter I) {M : I → S → Type w₁} {N : I → S → Type w₂}
    (g : ∀ i s, M i s ≃ N i s) (s : S) (a : ∀ i, M i s) :
    mapReducedProductSort F g s (a : MSReducedProduct F M s) =
      (fun i ↦ g i s (a i) : MSReducedProduct F N s) := rfl

/-- Coordinatewise `L`-isomorphisms `g : ∀ i, M i ≃[L] N i` induce a canonical `L`-isomorphism on
filter reduced products `MSReducedProduct F M ≃[L] MSReducedProduct F N`. -/
def mapReducedProduct (F : Filter I) {M : I → S → Type w₁} {N : I → S → Type w₂}
    [∀ i, L.MSStructure (M i)] [∀ i, L.MSStructure (N i)] (g : ∀ i, M i ≃[L] N i) :
    MSReducedProduct F M ≃[L] MSReducedProduct F N where
  toEquiv := mapReducedProductSort F (fun i s ↦ (g i).toEquiv s)
  map_fun' {n σ s} f qs := by
    obtain ⟨xs, rfl⟩ := MSReducedProduct.exists_rep_tuple F qs
    change mapReducedProductSort F (fun i r ↦ (g i).toEquiv r) s
        (MSStructure.funMap f (fun k ↦ (xs k : MSReducedProduct F M (σ k)))) =
      MSStructure.funMap f (fun k ↦ mapReducedProductSort F (fun i r ↦ (g i).toEquiv r) (σ k)
        (xs k : MSReducedProduct F M (σ k)))
    simp only [MSReducedProduct.funMap_coe, mapReducedProductSort_coe,
      MSReducedProduct.coe_eq_coe_iff]
    exact Eventually.of_forall fun i ↦ (g i).map_fun f (fun k ↦ xs k i)
  map_rel' {n σ} R qs := by
    obtain ⟨xs, rfl⟩ := MSReducedProduct.exists_rep_tuple F qs
    change (fun k ↦ mapReducedProductSort F (fun i r ↦ (g i).toEquiv r) (σ k)
        (xs k : MSReducedProduct F M (σ k))) ∈ MSStructure.relMap R ↔ _
    simp only [mapReducedProductSort_coe, MSReducedProduct.mem_relMap_coe_iff]
    exact eventually_congr (Eventually.of_forall fun i ↦ (g i).map_rel R (fun k ↦ xs k i))

/-- Evaluation of `mapReducedProduct` on a coordinate-section germ. -/
@[simp, grind =] lemma mapReducedProduct_coe (F : Filter I) {M : I → S → Type w₁}
    {N : I → S → Type w₂} [∀ i, L.MSStructure (M i)] [∀ i, L.MSStructure (N i)]
    (g : ∀ i, M i ≃[L] N i) (s : S) (a : ∀ i, M i s) :
    mapReducedProduct F g s (a : MSReducedProduct F M s) =
      (fun i ↦ g i s (a i) : MSReducedProduct F N s) := rfl

/-- The inverse of `mapReducedProduct F g` is `mapReducedProduct F` of the coordinate inverses. -/
@[simp, grind =] lemma mapReducedProduct_symm (F : Filter I) {M : I → S → Type w₁}
    {N : I → S → Type w₂} [∀ i, L.MSStructure (M i)] [∀ i, L.MSStructure (N i)]
    (g : ∀ i, M i ≃[L] N i) :
    (mapReducedProduct F g).symm = mapReducedProduct F (fun i ↦ (g i).symm) :=
  Equiv.ext (funext fun _ ↦ _root_.Equiv.ext fun _ ↦ rfl)

/-- `mapReducedProduct` sends coordinatewise identity isomorphisms to the identity isomorphism. -/
@[simp, grind =] lemma mapReducedProduct_refl (F : Filter I) (M : I → S → Type w₁)
    [∀ i, L.MSStructure (M i)] :
    mapReducedProduct F (fun i ↦ Equiv.refl L (M i)) = Equiv.refl L (MSReducedProduct F M) :=
  Equiv.ext (funext fun _ ↦ _root_.Equiv.ext fun q ↦ MSReducedProduct.ind (fun _ ↦ rfl) q)

/-- `mapReducedProduct` preserves composition of coordinatewise `L`-isomorphisms. -/
@[simp] lemma mapReducedProduct_comp (F : Filter I) {M : I → S → Type w₁} {N : I → S → Type w₂}
    {P : I → S → Type w₃} [∀ i, L.MSStructure (M i)] [∀ i, L.MSStructure (N i)]
    [∀ i, L.MSStructure (P i)] (h : ∀ i, N i ≃[L] P i) (g : ∀ i, M i ≃[L] N i) :
    mapReducedProduct F (fun i ↦ (h i).comp (g i)) =
      (mapReducedProduct F h).comp (mapReducedProduct F g) :=
  Equiv.ext (funext fun _ ↦ _root_.Equiv.ext fun q ↦ MSReducedProduct.ind (fun _ ↦ rfl) q)

/-- Functorial `L`-isomorphism `MSUltrapower U M ≃[L] MSUltrapower U N` from `g : M ≃[L] N`. -/
def mapUltrapower {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (U : Ultrafilter I) (g : M ≃[L] N) : MSUltrapower U M ≃[L] MSUltrapower U N :=
  mapReducedProduct (U : Filter I) (fun _ ↦ g)

/-- Definitional unfolding of `Equiv.mapUltrapower` via `mapReducedProduct`. -/
lemma mapUltrapower_def {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (U : Ultrafilter I) (g : M ≃[L] N) :
    g.mapUltrapower U = mapReducedProduct (U : Filter I) (fun _ ↦ g) := rfl

/-- `mapUltrapower` commutes with constant-germ diagonal elements `MSUltrapower.const`. -/
@[simp, grind =] lemma mapUltrapower_const {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (U : Ultrafilter I) (g : M ≃[L] N) (s : S) (x : M s) :
    g.mapUltrapower U s (MSUltrapower.const U M s x) = MSUltrapower.const U N s (g s x) := rfl

/-- The inverse of `g.mapUltrapower U` is `g.symm.mapUltrapower U`. -/
@[simp, grind =] lemma mapUltrapower_symm {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (U : Ultrafilter I) (g : M ≃[L] N) :
    (g.mapUltrapower U).symm = g.symm.mapUltrapower U :=
  mapReducedProduct_symm (U : Filter I) (fun _ ↦ g)

/-- `mapUltrapower` sends the identity `L`-isomorphism to the identity on `MSUltrapower U M`. -/
@[simp, grind =] lemma mapUltrapower_refl (U : Ultrafilter I) (M : S → Type w₁)
    [L.MSStructure M] : (Equiv.refl L M).mapUltrapower U = Equiv.refl L (MSUltrapower U M) :=
  mapReducedProduct_refl (U : Filter I) (fun _ ↦ M)

/-- `mapUltrapower` preserves composition of `L`-isomorphisms. -/
@[simp, grind =] lemma mapUltrapower_comp {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]
    (U : Ultrafilter I) (h : N ≃[L] P) (g : M ≃[L] N) :
    (h.comp g).mapUltrapower U = (h.mapUltrapower U).comp (g.mapUltrapower U) :=
  mapReducedProduct_comp (U : Filter I) (fun _ ↦ h) (fun _ ↦ g)

/-- Pointwise naturality of `MSUltrapower.elementaryEmbedding` with respect to `g.mapUltrapower`. -/
@[simp] lemma mapUltrapower_elementaryEmbedding_apply {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (U : Ultrafilter I) (g : M ≃[L] N) (s : S) (x : M s) :
    g.mapUltrapower U s (MSUltrapower.elementaryEmbedding (L := L) U M s x) =
      MSUltrapower.elementaryEmbedding (L := L) U N s (g s x) := rfl

/-- The functorial ultrapower isomorphism `g.mapUltrapower U` intertwines the canonical diagonal
elementary embeddings `MSUltrapower.elementaryEmbedding`. -/
theorem toElementaryEmbedding_mapUltrapower_comp {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (U : Ultrafilter I) (g : M ≃[L] N) :
    (g.mapUltrapower U).toElementaryEmbedding.comp
        (MSUltrapower.elementaryEmbedding (L := L) U M) =
      (MSUltrapower.elementaryEmbedding (L := L) U N).comp g.toElementaryEmbedding :=
  ElementaryEmbedding.ext rfl

end Equiv

end FirstOrder.MSLanguage
