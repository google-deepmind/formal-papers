module

public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Basic
public import PaperLib.RingTheory.Spectrum.ZariskiLattice.Universal
public import Mathlib.Order.LatticeIntervals
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import PaperLib.RingTheory.Spectrum.Constructible

/-!
# The Pointfree Zariski Lattice and Joyal Supports

This module develops the constructive, pointfree theory of the Zariski lattice $\mathcal{L}(R)$ of
a commutative semiring $R$ via Joyal supports and Español's small list-quotient presentation,
together with its localization-away downset isomorphism and its classical comparison with compact
open subsets of $\mathrm{Spec}(R)$.

## Main declarations

* `Ring.IsJoyalSupport`, `Ring.JoyalSupport`, `Ring.IsJoyalSupport.le_finset_sup_of_mem_span`,
  `Ring.IsJoyalSupport.le_finset_sup_of_mem_radical_span` (from `Universal`).
* `Ring.ZariskiLattice`, `Ring.ZariskiLattice.ofList`, `Ring.ZariskiLattice.basic`,
  `Ring.ZariskiLattice.ofFin`, `Ring.ZariskiLattice.radicalIdeal`,
  `Ring.ZariskiLattice.ofList_eq_ofList_iff`, `Ring.ZariskiLattice.exists_fin_sup_basic`.
* `Ring.ZariskiLattice.basicSupport`, `Ring.ZariskiLattice.lift`, `Ring.ZariskiLattice.liftEquiv`,
  `Ring.ZariskiLattice.map`, `Ring.ZariskiLattice.congrRingEquiv`.
* `Ring.ZariskiLattice.basic_le_basic_iff_mem_radical`,
  `Ring.ZariskiLattice.basic_le_basic_iff_isUnit_algebraMap`,
  `Ring.ZariskiLattice.finset_sup_basic_eq_top_iff`, `Ring.ZariskiLattice.awaySupport`,
  `Ring.ZariskiLattice.awayToIic`, `Ring.ZariskiLattice.coe_awayToIic_map_algebraMap`,
  `Ring.ZariskiLattice.awayOrderIsoIic`.
* `PrimeSpectrum.comapCompactOpens`, `Ring.ZariskiLattice.orderIsoCompactOpens`.

## References

* Joyal (1975); Español (1983); Johnstone, *Stone Spaces* (1982), Section V.3.
* Zeuner & Mörtberg (2023), Cubical Agda formalization of the Zariski lattice and localizations
  in agda/cubical (cited as \cite{ZeunerMortberg23} in arXiv:2403.13088), directly corresponding
  prior mechanization of Español's Zariski lattice and Joyal supports.
* Zeuner & Hutzler (2024), The Functor of Points Approach to Schemes in Cubical Agda,
  arXiv:2403.13088, related formalization building on the agda/cubical Zariski lattice.
* Prior mechanization — Cubical Agda (agda/cubical): Zeuner & Mörtberg (2023) [cited as
  ZeunerMortberg23 in arXiv:2403.13088], and Zeuner & Hutzler (2024),
  Cubical.Papers.FunctorialQcQsSchemes
  (https://github.com/agda/cubical/blob/master/Cubical/Papers/FunctorialQcQsSchemes.agda)
-/

public section

universe u v w

namespace Ring

/-! ### 1. Canonical Zariski Lattice Carrier & Español API -/

/-- Setoid on `List R` identifying generator lists whose generated ideals have equal radicals. -/
abbrev zariskiListSetoid (R : Type u) [CommSemiring R] : Setoid (List R) :=
  RingTheory.ZariskiLattice.setoid R

/-- The *Zariski lattice* `ZariskiLattice R` of a commutative semiring `R`, constructed via
Español's small quotient of `List R` modulo equality of radical ideals. -/
abbrev ZariskiLattice (R : Type u) [CommSemiring R] : Type u :=
  RingTheory.ZariskiLattice R

namespace ZariskiLattice

section LatticeStructure

variable {R : Type u} [CommSemiring R]

/-- Element of `ZariskiLattice R` represented by a finite list of generators. -/
abbrev ofList (l : List R) : ZariskiLattice R :=
  RingTheory.ZariskiLattice.ofList l

theorem ofList_surjective : Function.Surjective (ofList (R := R)) :=
  fun u ↦ ⟨Quotient.out u.toQuotient, by
    rw [ofList, RingTheory.ZariskiLattice.ofList_def, Quotient.out_eq]⟩

/-- Basic Joyal generator `D(f)` of `ZariskiLattice R`, represented by `[f]`. -/
abbrev basic (f : R) : ZariskiLattice R :=
  RingTheory.ZariskiLattice.basicOpen f

theorem basic_def (f : R) : basic f = ofList [f] :=
  RingTheory.ZariskiLattice.basicOpen_def f

/-- Element of `ZariskiLattice R` represented by a `Fin n`-indexed family of generators. -/
@[expose] def ofFin {n : ℕ} (f : Fin n → R) : ZariskiLattice R := ofList (List.ofFn f)

theorem ofFin_def {n : ℕ} (f : Fin n → R) : ofFin f = ofList (List.ofFn f) := rfl

theorem ofList_eq_ofList_iff_radical_eq {l₁ l₂ : List R} :
    ofList l₁ = ofList l₂ ↔
      (Ideal.span {x : R | x ∈ l₁}).radical = (Ideal.span {x : R | x ∈ l₂}).radical := by
  rw [RingTheory.ZariskiLattice.ofList_eq_iff, RingTheory.ZariskiLattice.listIdeal_def,
    RingTheory.ZariskiLattice.listIdeal_def]

/-- Español's small elementwise criterion: two generator lists represent the same element of
`ZariskiLattice R` iff every entry of each list has a power in the ideal spanned by the other. -/
theorem ofList_eq_ofList_iff {l₁ l₂ : List R} :
    ofList l₁ = ofList l₂ ↔
      (∀ a ∈ l₁, ∃ k : ℕ, a ^ k ∈ Ideal.span {x : R | x ∈ l₂}) ∧
        (∀ b ∈ l₂, ∃ k : ℕ, b ^ k ∈ Ideal.span {x : R | x ∈ l₁}) := by
  rw [ofList_eq_ofList_iff_radical_eq, ← RingTheory.ZariskiLattice.listIdeal_def l₁,
    ← RingTheory.ZariskiLattice.listIdeal_def l₂, ← RingTheory.ZariskiLattice.rel_iff_radical_eq,
    RingTheory.ZariskiLattice.rel_def]
  simp only [Ideal.mem_radical_iff, RingTheory.ZariskiLattice.listIdeal_def]
  exact and_comm

/-- Radical ideal canonically associated to an element of `ZariskiLattice R`. -/
def radicalIdeal : ZariskiLattice R → Ideal R :=
  RingTheory.ZariskiLattice.toIdeal

theorem radicalIdeal_injective : Function.Injective (radicalIdeal (R := R)) :=
  RingTheory.ZariskiLattice.toIdeal_injective

theorem isRadical_radicalIdeal (u : ZariskiLattice R) : (radicalIdeal u).IsRadical := by
  induction u using RingTheory.ZariskiLattice.inductionOn with | h l =>
  change (RingTheory.ZariskiLattice.toIdeal (ofList l)).IsRadical
  rw [RingTheory.ZariskiLattice.toIdeal_ofList]
  exact Ideal.radical_isRadical _

@[simp, grind =] theorem radicalIdeal_ofList (l : List R) :
    radicalIdeal (ofList l) = (Ideal.span {x : R | x ∈ l}).radical := by
  rw [radicalIdeal, RingTheory.ZariskiLattice.toIdeal_ofList,
    RingTheory.ZariskiLattice.listIdeal_def]

@[simp, grind =] theorem radicalIdeal_basic (f : R) :
    radicalIdeal (basic f) = (Ideal.span ({f} : Set R)).radical := by
  rw [basic_def, radicalIdeal_ofList]
  have hset : {x : R | x ∈ ([f] : List R)} = ({f} : Set R) := by ext; simp
  rw [hset]

@[simp, grind =] theorem radicalIdeal_ofFin {n : ℕ} (f : Fin n → R) :
    radicalIdeal (ofFin f) = (Ideal.span (Set.range f)).radical := by
  have hset : {x : R | x ∈ List.ofFn f} = Set.range f := by ext x; simp
  rw [ofFin_def, radicalIdeal_ofList, hset]

/-- Pairwise product of two generator lists, representing binary meets in `ZariskiLattice R`. -/
protected abbrev mulList (l₁ l₂ : List R) : List R :=
  RingTheory.ZariskiLattice.listMul l₁ l₂

/-- `ZariskiLattice R` is a distributive lattice ordered by inclusion of radical ideals. -/
@[expose, instance_reducible]
def instDistribLattice : DistribLattice (ZariskiLattice R) :=
  RingTheory.ZariskiLattice.instDistribLatticeZariskiLattice

theorem instDistribLattice_eq :
    instDistribLattice (R := R) = RingTheory.ZariskiLattice.instDistribLatticeZariskiLattice := by
  rfl

theorem le_iff_radicalIdeal_le {u v : ZariskiLattice R} :
    u ≤ v ↔ radicalIdeal u ≤ radicalIdeal v :=
  RingTheory.ZariskiLattice.le_iff_toIdeal_le

@[grind =] theorem ofList_sup_ofList (l₁ l₂ : List R) :
    ofList l₁ ⊔ ofList l₂ = ofList (l₁ ++ l₂) :=
  RingTheory.ZariskiLattice.ofList_sup l₁ l₂

@[simp, grind =] theorem radicalIdeal_sup (u v : ZariskiLattice R) :
    radicalIdeal (u ⊔ v) = (radicalIdeal u ⊔ radicalIdeal v).radical :=
  RingTheory.ZariskiLattice.toIdeal_sup u v

@[simp, grind =] theorem radicalIdeal_inf (u v : ZariskiLattice R) :
    radicalIdeal (u ⊓ v) = radicalIdeal u ⊓ radicalIdeal v :=
  RingTheory.ZariskiLattice.toIdeal_inf u v

@[grind =] theorem basic_mul (f g : R) : basic (f * g) = basic f ⊓ basic g :=
  RingTheory.ZariskiLattice.basicOpen_mul f g

/-- `ZariskiLattice R` is a bounded lattice with `⊥ = ofList []` and `⊤ = ofList [1]`. -/
@[expose, instance_reducible]
def instBoundedOrder : BoundedOrder (ZariskiLattice R) :=
  RingTheory.ZariskiLattice.instBoundedOrderZariskiLattice

theorem instBoundedOrder_eq :
    instBoundedOrder (R := R) = RingTheory.ZariskiLattice.instBoundedOrderZariskiLattice := by
  rfl

/-- Default inhabitant `⊥` of `ZariskiLattice R`. -/
@[expose, instance_reducible]
def instInhabited : Inhabited (ZariskiLattice R) :=
  RingTheory.ZariskiLattice.instInhabited

theorem instInhabited_eq :
    instInhabited (R := R) = RingTheory.ZariskiLattice.instInhabited := by
  rfl

theorem bot_eq_ofList_nil : (⊥ : ZariskiLattice R) = ofList [] :=
  RingTheory.ZariskiLattice.bot_def

theorem top_eq_ofList_one : (⊤ : ZariskiLattice R) = ofList [1] :=
  RingTheory.ZariskiLattice.top_def

@[grind =] theorem basic_one : basic (1 : R) = ⊤ :=
  RingTheory.ZariskiLattice.basicOpen_one

@[simp, grind =] theorem radicalIdeal_bot :
    radicalIdeal (⊥ : ZariskiLattice R) = nilradical R := by
  rw [radicalIdeal, RingTheory.ZariskiLattice.toIdeal_bot]; rfl

@[grind =] theorem basic_zero : basic (0 : R) = ⊥ :=
  RingTheory.ZariskiLattice.basicOpen_zero

@[simp, grind =] theorem radicalIdeal_top : radicalIdeal (⊤ : ZariskiLattice R) = ⊤ :=
  RingTheory.ZariskiLattice.toIdeal_top

/-- Every `ofList l` decomposes as the iterated binary join of basic supports of `l`. -/
theorem ofList_eq_foldr_basic (l : List R) :
    ofList l = l.foldr (fun x acc ↦ basic x ⊔ acc) ⊥ := by
  induction l with
  | nil => exact RingTheory.ZariskiLattice.ofList_nil
  | cons a tl ih =>
    rw [List.foldr_cons, ← ih]
    exact RingTheory.ZariskiLattice.ofList_cons a tl

/-- Every `ofFin f` equals the finitary supremum of `basic (f i)` over `Fin n`. -/
theorem ofFin_eq_finset_sup_basic {n : ℕ} (f : Fin n → R) :
    ofFin f = Finset.univ.sup (fun i ↦ basic (f i)) := by
  rw [ofFin_def]
  change RingTheory.ZariskiLattice.ofList (List.ofFn f) =
    Finset.univ.sup (fun i ↦ basic (f i))
  rw [RingTheory.ZariskiLattice.ofList_eq_finset_sup]
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    have hi : (i : ℕ) < n := by simpa using i.isLt
    have hget : (List.ofFn f)[i] = f ⟨i, hi⟩ := by simp
    rw [show RingTheory.ZariskiLattice.basicOpen (List.ofFn f)[i] =
      basic (List.ofFn f)[i] from rfl, hget]
    exact Finset.le_sup (f := fun j : Fin n ↦ basic (f j)) (Finset.mem_univ (⟨i, hi⟩ : Fin n))
  · refine Finset.sup_le fun j _ ↦ ?_
    let j' : Fin (List.ofFn f).length := Fin.cast (List.length_ofFn.symm) j
    have hget : (List.ofFn f)[j'] = f j := by simp [j']
    rw [← hget]
    exact Finset.le_sup (f := fun i : Fin (List.ofFn f).length ↦
      RingTheory.ZariskiLattice.basicOpen (List.ofFn f)[i]) (Finset.mem_univ j')

/-- Every element of `ZariskiLattice R` is a finite join of basic supports. -/
theorem exists_fin_sup_basic (u : ZariskiLattice R) :
    ∃ (n : ℕ) (f : Fin n → R), u = Finset.univ.sup (fun i ↦ basic (f i)) := by
  obtain ⟨l, rfl⟩ := ofList_surjective u
  exact ⟨l.length, l.get, by
    rw [← ofFin_eq_finset_sup_basic, ofFin_def, List.ofFn_get]⟩

/-- `ZariskiLattice R` is a subsingleton if and only if `R` is a subsingleton. -/
theorem subsingleton_iff : Subsingleton (ZariskiLattice R) ↔ Subsingleton R :=
  RingTheory.ZariskiLattice.subsingleton_iff

/-- `ZariskiLattice R` is nontrivial whenever `R` is nontrivial. -/
theorem instNontrivial [Nontrivial R] : Nontrivial (ZariskiLattice R) :=
  RingTheory.ZariskiLattice.instNontrivial

/-- The canonical map `basic : R → ZariskiLattice R` is a Joyal support. -/
theorem isJoyalSupport_basic : IsJoyalSupport (basic (R := R)) := by
  rw [isJoyalSupport_iff]
  exact ⟨⟨basic_one, basic_zero⟩, basic_mul, RingTheory.ZariskiLattice.basicOpen_add_le⟩

end LatticeStructure

/-! ### 2. Universal Property & Functoriality -/

/-- Universal bundled Joyal support `R → ZariskiLattice R`. -/
def basicSupport (R : Type u) [CommSemiring R] : JoyalSupport R (ZariskiLattice R) :=
  RingTheory.ZariskiLattice.basicOpenSupport R

theorem basicSupport_def (R : Type u) [CommSemiring R] :
    basicSupport R = JoyalSupport.ofIsJoyalSupport basic isJoyalSupport_basic :=
  DFunLike.ext _ _ fun f ↦ by
    rw [basicSupport, RingTheory.ZariskiLattice.basicOpenSupport_apply,
      JoyalSupport.ofIsJoyalSupport_apply]

section UniversalAndFunctorial

variable {R : Type u} [CommSemiring R] {L : Type v} [DistribLattice L] [BoundedOrder L]

@[simp, grind =] theorem basicSupport_apply (f : R) : basicSupport R f = basic f := by
  rw [basicSupport, RingTheory.ZariskiLattice.basicOpenSupport_apply]

/-- Fold evaluation of a Joyal support along a generator list. -/
@[expose] protected def evalList (d : JoyalSupport R L) (l : List R) : L :=
  l.foldr (fun x acc ↦ d x ⊔ acc) ⊥

protected theorem evalList_def (d : JoyalSupport R L) (l : List R) :
    ZariskiLattice.evalList d l = l.foldr (fun x acc ↦ d x ⊔ acc) ⊥ := rfl

/-- Monotonicity of list-fold evaluation of a Joyal support under radical inclusion. -/
protected theorem evalList_le_of_radical_le (d : JoyalSupport R L) {l₁ l₂ : List R}
    (h : (Ideal.span {x : R | x ∈ l₁}).radical ≤ (Ideal.span {x : R | x ∈ l₂}).radical) :
    ZariskiLattice.evalList d l₁ ≤ ZariskiLattice.evalList d l₂ := by
  have hall : ∀ a ∈ l₁, d a ≤ ZariskiLattice.evalList d l₂ := fun a ha ↦
    d.isJoyalSupport.le_foldr_of_mem_radical_span l₂ (h (Ideal.le_radical (Ideal.subset_span ha)))
  suffices ∀ m : List R, (∀ a ∈ m, d a ≤ ZariskiLattice.evalList d l₂) →
      ZariskiLattice.evalList d m ≤ ZariskiLattice.evalList d l₂ from this l₁ hall
  intro m hm; induction m with
  | nil => exact bot_le
  | cons a tl ih =>
    exact sup_le (hm a List.mem_cons_self) (ih fun b hb ↦ hm b (List.mem_cons_of_mem a hb))

/-- Universal property of `ZariskiLattice R`: any Joyal support lifts to a `BoundedLatticeHom`. -/
def lift (d : JoyalSupport R L) : BoundedLatticeHom (ZariskiLattice R) L :=
  RingTheory.ZariskiLattice.lift d

@[simp, grind =] theorem lift_ofList (d : JoyalSupport R L) (l : List R) :
    lift d (ofList l) = l.foldr (fun x acc ↦ d x ⊔ acc) ⊥ := by
  rw [lift, RingTheory.ZariskiLattice.lift_ofList]
  induction l with
  | nil => simp
  | cons a tl ih =>
      rw [List.foldr_cons, Fin.univ_succ, Finset.sup_cons, Finset.sup_map, ← ih]
      congr 1

protected theorem evalList_eq_lift_ofList (d : JoyalSupport R L) (l : List R) :
    ZariskiLattice.evalList d l = lift d (ofList l) :=
  (lift_ofList d l).symm

@[simp, grind =] theorem lift_basic (d : JoyalSupport R L) (f : R) : lift d (basic f) = d f :=
  RingTheory.ZariskiLattice.lift_basicOpen d f

@[simp, grind =] theorem lift_ofFin (d : JoyalSupport R L) {n : ℕ} (f : Fin n → R) :
    lift d (ofFin f) = Finset.univ.sup (fun i ↦ d (f i)) := by
  rw [ofFin_eq_finset_sup_basic, map_finset_sup]
  congr 1; ext i; exact lift_basic d (f i)

/-- Bounded lattice homomorphisms out of `ZariskiLattice R` are uniquely determined on `basic`. -/
theorem hom_ext {φ ψ : BoundedLatticeHom (ZariskiLattice R) L}
    (h : ∀ f : R, φ (basic f) = ψ (basic f)) : φ = ψ := by
  have h1 := RingTheory.ZariskiLattice.lift_unique
    ((basicSupport R).compBoundedLatticeHom ψ) φ fun f ↦ by simpa using h f
  have h2 := RingTheory.ZariskiLattice.lift_unique
    ((basicSupport R).compBoundedLatticeHom ψ) ψ fun f ↦ by simp
  exact h1.trans h2.symm

/-- Universal equivalence between Joyal supports and bounded lattice homomorphisms. -/
def liftEquiv : JoyalSupport R L ≃ BoundedLatticeHom (ZariskiLattice R) L :=
  (RingTheory.ZariskiLattice.universalEquiv R L).symm

@[simp, grind =] theorem liftEquiv_apply (d : JoyalSupport R L) : liftEquiv d = lift d := by
  rw [liftEquiv, lift, RingTheory.ZariskiLattice.universalEquiv_symm_apply]

@[simp, grind =] theorem liftEquiv_symm_apply (φ : BoundedLatticeHom (ZariskiLattice R) L)
    (f : R) : liftEquiv.symm φ f = φ (basic f) := by
  rw [liftEquiv, Equiv.symm_symm_apply, RingTheory.ZariskiLattice.universalEquiv_apply]

/-- Unbundled existence and uniqueness of the bounded lattice homomorphism extending `d`. -/
theorem existsUnique_boundedLatticeHom_of_isJoyalSupport {d : R → L} (hd : IsJoyalSupport d) :
    ∃! φ : BoundedLatticeHom (ZariskiLattice R) L, ∀ f : R, φ (basic f) = d f :=
  ⟨lift (JoyalSupport.ofIsJoyalSupport d hd), fun f ↦ by simp,
    fun _ hψ ↦ hom_ext fun f ↦ by simp [hψ f]⟩

/-- Covariant functoriality of `ZariskiLattice` along a semiring homomorphism. -/
def map {S : Type v} [CommSemiring S] (φ : R →+* S) :
    BoundedLatticeHom (ZariskiLattice R) (ZariskiLattice S) :=
  RingTheory.ZariskiLattice.mapHom φ

@[simp, grind =] theorem map_basic {S : Type v} [CommSemiring S] (φ : R →+* S) (f : R) :
    map φ (basic f) = basic (φ f) :=
  RingTheory.ZariskiLattice.mapHom_basicOpen φ f

@[simp, grind =] theorem map_ofList {S : Type v} [CommSemiring S] (φ : R →+* S) (l : List R) :
    map φ (ofList l) = ofList (l.map φ) := by
  rw [ofList_eq_foldr_basic, ofList_eq_foldr_basic]
  induction l with
  | nil => simp
  | cons a tl ih => simp [map_sup, ih]

@[simp, grind =] theorem map_ofFin {S : Type v} [CommSemiring S] (φ : R →+* S) {n : ℕ}
    (f : Fin n → R) : map φ (ofFin f) = ofFin (φ ∘ f) := by
  rw [ofFin_def, map_ofList, List.map_ofFn, ofFin_def]

@[simp] theorem map_id : map (RingHom.id R) = BoundedLatticeHom.id (ZariskiLattice R) :=
  RingTheory.ZariskiLattice.mapHom_id

theorem map_comp {S : Type v} {T : Type w} [CommSemiring S] [CommSemiring T] (ψ : S →+* T)
    (φ : R →+* S) : map (ψ.comp φ) = (map ψ).comp (map φ) :=
  RingTheory.ZariskiLattice.mapHom_comp ψ φ

@[simp] theorem map_comp_apply {S : Type v} {T : Type w} [CommSemiring S] [CommSemiring T]
    (ψ : S →+* T) (φ : R →+* S) (u : ZariskiLattice R) : map ψ (map φ u) = map (ψ.comp φ) u := by
  rw [map_comp]; rfl

/-- A semiring isomorphism induces an order isomorphism on Zariski lattices. -/
def congrRingEquiv {S : Type v} [CommSemiring S] (e : R ≃+* S) :
    ZariskiLattice R ≃o ZariskiLattice S where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv u := by simp
  right_inv v := by simp
  map_rel_iff' := ⟨fun h ↦ by simpa using OrderHomClass.mono (map e.symm.toRingHom) h,
    fun h ↦ OrderHomClass.mono (map e.toRingHom) h⟩

@[simp, grind =] theorem congrRingEquiv_apply {S : Type v} [CommSemiring S] (e : R ≃+* S)
    (u : ZariskiLattice R) : congrRingEquiv e u = map e.toRingHom u := by rfl

@[simp, grind =] theorem congrRingEquiv_symm {S : Type v} [CommSemiring S] (e : R ≃+* S) :
    (congrRingEquiv e).symm = congrRingEquiv e.symm := by rfl

end UniversalAndFunctorial

/-! ### 3. Radical, Unit, Cover & Localization Downset Isomorphism -/

section LocalizationAndCovers

variable {R : Type u} [CommSemiring R]

theorem basic_le_basic_iff (g f : R) :
    basic g ≤ basic f ↔
      (Ideal.span ({g} : Set R)).radical ≤ (Ideal.span ({f} : Set R)).radical :=
  RingTheory.ZariskiLattice.basicOpen_le_iff_radical

/-- `basic g ≤ basic f` holds if and only if `g` belongs to the radical of `(f)`. -/
theorem basic_le_basic_iff_mem_radical (g f : R) :
    basic g ≤ basic f ↔ g ∈ (Ideal.span ({f} : Set R)).radical :=
  RingTheory.ZariskiLattice.basicOpen_le_iff

/-- `basic g ≤ basic f` holds iff `f` becomes a unit in any localization away from `g`. -/
theorem basic_le_basic_iff_isUnit_algebraMap (g f : R) {S : Type v} [CommSemiring S] [Algebra R S]
    [IsLocalization.Away g S] : basic g ≤ basic f ↔ IsUnit (algebraMap R S f) := by
  rw [basic_le_basic_iff_mem_radical, Ideal.mem_radical_iff,
    IsLocalization.Away.algebraMap_isUnit_iff g]
  simp [Ideal.mem_span_singleton]

/-- A basic support equals `⊤` if and only if its defining element is a unit. -/
theorem basic_eq_top_iff (f : R) : basic f = ⊤ ↔ IsUnit f := by
  refine ⟨fun hf ↦ ?_, isJoyalSupport_basic.eq_top_of_isUnit⟩
  have hle : basic 1 ≤ basic f := by rw [basic_one, hf]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((basic_le_basic_iff_mem_radical 1 f).mp hle)
  rw [one_pow, Ideal.mem_span_singleton] at hn; exact isUnit_of_dvd_one hn

/-- `ofList l = ⊤` holds if and only if `1` lies in the ideal generated by the entries of `l`. -/
theorem ofList_eq_top_iff (l : List R) :
    ofList l = ⊤ ↔ (1 : R) ∈ Ideal.span {x : R | x ∈ l} := by
  refine ⟨fun hl ↦ ?_, fun h1 ↦ radicalIdeal_injective ?_⟩
  · have hrad : (1 : R) ∈ (Ideal.span {x : R | x ∈ l}).radical := by
      rw [← radicalIdeal_ofList, hl, radicalIdeal_top]; exact Submodule.mem_top
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad; simpa using hn
  · rw [radicalIdeal_ofList, (Ideal.eq_top_iff_one _).mpr h1, Ideal.radical_top, radicalIdeal_top]

private lemma radical_sup_radical (I J : Ideal R) :
    (I.radical ⊔ J.radical).radical = (I ⊔ J).radical :=
  (Ideal.radical_sup I J).symm

private lemma radicalIdeal_finset_sup {ι : Type*} (s : Finset ι) (f : ι → R) :
    radicalIdeal (s.sup (fun i ↦ basic (f i))) = (Ideal.span (f '' (s : Set ι))).radical := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radicalIdeal_bot]; rfl
  | insert a s _ ih =>
    have hset : f '' ((insert a s : Finset ι) : Set ι) = {f a} ∪ f '' (s : Set ι) := by
      ext x; simp
    rw [Finset.sup_insert, radicalIdeal_sup, radicalIdeal_basic, ih, radical_sup_radical,
      ← Ideal.span_union, hset]

/-- A finite family of basic supports covers `⊤` iff the elements generate the unit ideal. -/
theorem finset_sup_basic_eq_top_iff {ι : Type*} (s : Finset ι) (f : ι → R) :
    s.sup (fun i ↦ basic (f i)) = ⊤ ↔ (1 : R) ∈ Ideal.span (f '' (s : Set ι)) := by
  refine ⟨fun htop ↦ ?_, fun h1 ↦ radicalIdeal_injective ?_⟩
  · have hrad : (1 : R) ∈ (Ideal.span (f '' (s : Set ι))).radical := by
      rw [← radicalIdeal_finset_sup, htop, radicalIdeal_top]; exact Submodule.mem_top
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad; simpa using hn
  · rw [radicalIdeal_finset_sup, (Ideal.eq_top_iff_one _).mpr h1, Ideal.radical_top,
      radicalIdeal_top]

/-- `Fin n`-indexed basic cover characterization by unimodularity. -/
theorem univ_sup_basic_eq_top_iff {n : ℕ} (f : Fin n → R) :
    Finset.univ.sup (fun i ↦ basic (f i)) = ⊤ ↔ (1 : R) ∈ Ideal.span (Set.range f) := by
  simpa using finset_sup_basic_eq_top_iff (Finset.univ : Finset (Fin n)) f

/-- Absorbing powers of `f` inside `basic · ⊓ basic f`. -/
theorem basic_mul_pow_inf_basic (a f : R) (t : ℕ) :
    basic (a * f ^ t) ⊓ basic f = basic a ⊓ basic f := by
  cases t with
  | zero => simp
  | succ k => rw [basic_mul, isJoyalSupport_basic.map_pow_succ, inf_assoc, inf_idem]

/-- Canonical Joyal support `Localization.Away f → Set.Iic (basic f)` sending `a / f^n` to
`basic a ⊓ basic f`. -/
def awaySupport (f : R) : JoyalSupport (Localization.Away f) (Set.Iic (basic f)) where
  toFun x :=
    Localization.liftOn x (fun a _ ↦ ⟨basic a ⊓ basic f, Set.mem_Iic.mpr inf_le_right⟩)
      fun {a c b d} h ↦ Subtype.ext <| by
        dsimp only
        obtain ⟨e, he⟩ := Localization.r_iff_exists.mp h
        obtain ⟨k, hk⟩ := b.property; obtain ⟨m, hm⟩ := d.property; obtain ⟨t, ht⟩ := e.property
        have hmul : a * f ^ (m + t) = c * f ^ (k + t) := by
          calc
            a * f ^ (m + t) = (e : R) * ((d : R) * a) := by rw [← ht, ← hm]; ring
            _ = (e : R) * ((b : R) * c) := he
            _ = c * f ^ (k + t) := by rw [← ht, ← hk]; ring
        rw [← basic_mul_pow_inf_basic a f (m + t), hmul, basic_mul_pow_inf_basic]
  map_one' := Subtype.ext <| by
    rw [← Localization.mk_one]; change basic 1 ⊓ basic f = basic f; simp
  map_zero' := Subtype.ext <| by
    rw [← Localization.mk_zero (1 : Submonoid.powers f)]; change basic 0 ⊓ basic f = ⊥; simp
  map_mul' x y :=
    Localization.induction_on₂ x y fun ⟨a, _⟩ ⟨c, _⟩ ↦ Subtype.ext <| by
      change basic (a * c) ⊓ basic f = (basic a ⊓ basic f) ⊓ (basic c ⊓ basic f)
      rw [basic_mul, inf_inf_distrib_right]
  map_add_le' x y :=
    Localization.induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ ↦ by
      rw [Localization.add_mk]
      change basic ((b : R) * c + (d : R) * a) ⊓ basic f ≤
        (basic a ⊓ basic f) ⊔ (basic c ⊓ basic f)
      obtain ⟨k, hk⟩ := b.property; obtain ⟨m, hm⟩ := d.property
      calc
        basic ((b : R) * c + (d : R) * a) ⊓ basic f
            ≤ (basic ((b : R) * c) ⊔ basic ((d : R) * a)) ⊓ basic f :=
              inf_le_inf_right _ (isJoyalSupport_basic.map_add_le _ _)
        _ = (basic (c * f ^ k) ⊓ basic f) ⊔ (basic (a * f ^ m) ⊓ basic f) := by
              rw [← hk, ← hm, mul_comm (f ^ k) c, mul_comm (f ^ m) a, inf_sup_right]
        _ = (basic a ⊓ basic f) ⊔ (basic c ⊓ basic f) := by
              rw [basic_mul_pow_inf_basic, basic_mul_pow_inf_basic, sup_comm]

@[simp, grind =] theorem coe_awaySupport_mk (f a : R) (b : Submonoid.powers f) :
    (awaySupport f (Localization.mk a b) : ZariskiLattice R) = basic a ⊓ basic f := by rfl

@[simp, grind =] theorem coe_awaySupport_mk' (f a : R) (b : Submonoid.powers f) :
    (awaySupport f (IsLocalization.mk' (Localization.Away f) a b) : ZariskiLattice R) =
      basic a ⊓ basic f := by rw [← Localization.mk_eq_mk'_apply, coe_awaySupport_mk]

@[simp, grind =] theorem coe_awaySupport_algebraMap (f a : R) :
    (awaySupport f (algebraMap R (Localization.Away f) a) : ZariskiLattice R) =
      basic a ⊓ basic f := by rw [← Localization.mk_one_eq_algebraMap, coe_awaySupport_mk]

/-- Canonical bounded lattice homomorphism from `ZariskiLattice (Localization.Away f)` to
`Set.Iic (basic f)`. -/
def awayToIic (f : R) :
    BoundedLatticeHom (ZariskiLattice (Localization.Away f)) (Set.Iic (basic f)) :=
  lift (awaySupport f)

@[simp, grind =] theorem awayToIic_basic (f : R) (z : Localization.Away f) :
    awayToIic f (basic z) = awaySupport f z := lift_basic (awaySupport f) z

/-- Factorization of `u ↦ u ⊓ basic f` through `map (algebraMap R (Localization.Away f))`. -/
@[simp, grind =] theorem coe_awayToIic_map_algebraMap (f : R) (u : ZariskiLattice R) :
    (awayToIic f (map (algebraMap R (Localization.Away f)) u) : ZariskiLattice R) =
      u ⊓ basic f := by
  let infHom : BoundedLatticeHom (ZariskiLattice R) (Set.Iic (basic f)) :=
    { toFun := fun v ↦ ⟨v ⊓ basic f, Set.mem_Iic.mpr inf_le_right⟩
      map_sup' := fun _ _ ↦ Subtype.ext (by simp [inf_sup_right])
      map_inf' := fun _ _ ↦ Subtype.ext (by simp [inf_inf_distrib_right])
      map_top' := Subtype.ext (by simp)
      map_bot' := Subtype.ext (by simp) }
  have heq : (awayToIic f).comp (map (algebraMap R (Localization.Away f))) = infHom :=
    hom_ext fun a ↦ Subtype.ext (by simp [infHom])
  exact congrArg Subtype.val (DFunLike.congr_fun heq u)

/-- Bounded lattice homomorphism `Set.Iic (basic f) → ZariskiLattice (Localization.Away f)`. -/
protected def iicToAway (f : R) :
    BoundedLatticeHom (Set.Iic (basic f)) (ZariskiLattice (Localization.Away f)) where
  toFun v := map (algebraMap R (Localization.Away f)) v.val
  map_sup' v₁ v₂ := map_sup (map (algebraMap R (Localization.Away f))) v₁.val v₂.val
  map_inf' v₁ v₂ := map_inf (map (algebraMap R (Localization.Away f))) v₁.val v₂.val
  map_top' := by
    change map (algebraMap R (Localization.Away f)) (basic f) = ⊤
    rw [map_basic, basic_eq_top_iff]; exact IsLocalization.Away.algebraMap_isUnit f
  map_bot' := map_bot (map (algebraMap R (Localization.Away f)))

@[simp] protected theorem iicToAway_apply (f : R) (v : Set.Iic (basic f)) :
    ZariskiLattice.iicToAway f v = map (algebraMap R (Localization.Away f)) v.val := by rfl

/-- Left-inverse identity `(iicToAway f) ∘ (awayToIic f) = id`. -/
protected theorem iicToAway_awayToIic (f : R) (w : ZariskiLattice (Localization.Away f)) :
    ZariskiLattice.iicToAway f (awayToIic f w) = w := by
  have hcomp : (ZariskiLattice.iicToAway f).comp (awayToIic f) =
      BoundedLatticeHom.id (ZariskiLattice (Localization.Away f)) := by
    refine hom_ext fun z ↦ Localization.induction_on z fun ⟨a, b⟩ ↦ ?_
    obtain ⟨n, hn⟩ := b.property; dsimp only at hn
    simp only [BoundedLatticeHom.comp_apply, awayToIic_basic, ZariskiLattice.iicToAway_apply,
      coe_awaySupport_mk, map_inf, map_basic, BoundedLatticeHom.id_apply]
    have hf_unit : IsUnit (algebraMap R (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    have hfn_unit : IsUnit (algebraMap R (Localization.Away f) (f ^ n)) := by
      rw [map_pow]; exact hf_unit.pow n
    have hmul : Localization.mk a b * algebraMap R (Localization.Away f) (f ^ n) =
        algebraMap R (Localization.Away f) a := by
      rw [Localization.mk_eq_mk'_apply, hn]
      exact IsLocalization.mk'_spec (Localization.Away f) a b
    rw [(basic_eq_top_iff _).mpr hf_unit, inf_top_eq, ← hmul, basic_mul,
      (basic_eq_top_iff _).mpr hfn_unit, inf_top_eq]
  exact DFunLike.congr_fun hcomp w

/-- The Zariski lattice of `Localization.Away f` is canonically order-isomorphic to the principal
downset `Set.Iic (basic f)` in `ZariskiLattice R`. -/
def awayOrderIsoIic (f : R) : ZariskiLattice (Localization.Away f) ≃o Set.Iic (basic f) where
  toFun := awayToIic f
  invFun := ZariskiLattice.iicToAway f
  left_inv := ZariskiLattice.iicToAway_awayToIic f
  right_inv v := Subtype.ext <| by
    change (awayToIic f (map (algebraMap R (Localization.Away f)) v.val) : ZariskiLattice R) = v.val
    rw [coe_awayToIic_map_algebraMap]; exact inf_of_le_left (Set.mem_Iic.mp v.property)
  map_rel_iff' := ⟨fun h ↦ by
      have h' := OrderHomClass.mono (ZariskiLattice.iicToAway f) h
      change ZariskiLattice.iicToAway f (awayToIic f _) ≤
        ZariskiLattice.iicToAway f (awayToIic f _) at h'
      rw [ZariskiLattice.iicToAway_awayToIic, ZariskiLattice.iicToAway_awayToIic] at h'
      exact h',
    fun h ↦ OrderHomClass.mono (awayToIic f) h⟩

@[simp, grind =] theorem awayOrderIsoIic_apply (f : R)
    (w : ZariskiLattice (Localization.Away f)) : awayOrderIsoIic f w = awayToIic f w := by rfl

@[simp, grind =] theorem awayOrderIsoIic_symm_apply (f : R) (v : Set.Iic (basic f)) :
    (awayOrderIsoIic f).symm v = map (algebraMap R (Localization.Away f)) v.val := by rfl

end LocalizationAndCovers

end ZariskiLattice

end Ring

/-! ### 4. Classical Spectral Space Comparison & Arithmetic Witnesses -/

namespace PrimeSpectrum

section CompactOpens

variable {R : Type u} [CommSemiring R] {S : Type v} [CommSemiring S]

/-- Pullback of compact open subsets along `PrimeSpectrum.comap φ`. -/
def comapCompactOpens (φ : R →+* S) (K : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    TopologicalSpace.CompactOpens (PrimeSpectrum S) where
  carrier := PrimeSpectrum.comap φ ⁻¹' K
  isCompact' :=
    (PrimeSpectrum.isSpectralMap_comap φ).isCompact_preimage_of_isOpen K.isOpen K.isCompact
  isOpen' := K.isOpen.preimage (PrimeSpectrum.continuous_comap φ)

@[simp, grind =] theorem coe_comapCompactOpens (φ : R →+* S)
    (K : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    (comapCompactOpens φ K : Set (PrimeSpectrum S)) = PrimeSpectrum.comap φ ⁻¹' K := by rfl

end CompactOpens

end PrimeSpectrum

namespace Ring.ZariskiLattice

/-- Joyal support sending `f : R` to the underlying set of `PrimeSpectrum.basicOpen f`. -/
protected def basicOpenSetSupport (R : Type u) [CommSemiring R] :
    JoyalSupport R (Set (PrimeSpectrum R)) where
  toFun f := PrimeSpectrum.basicOpen f
  map_one' := by simp
  map_zero' := by simp
  map_mul' f g := by ext p; simp [PrimeSpectrum.basicOpen_mul]
  map_add_le' f g p hp := by
    simp only [PrimeSpectrum.mem_basicOpen, SetLike.mem_coe, Set.mem_union] at hp ⊢
    by_contra h; push Not at h; exact hp (p.asIdeal.add_mem h.1 h.2)

@[simp] protected theorem basicOpenSetSupport_apply {R : Type u} [CommSemiring R] (f : R) :
    ZariskiLattice.basicOpenSetSupport R f = PrimeSpectrum.basicOpen f := by rfl

section SpectralHelpers

variable {R : Type u} [CommSemiring R]

/-- Compactness and openness of lifted basic-open set supports. -/
protected theorem isCompact_and_isOpen_lift_basicOpenSetSupport (u : ZariskiLattice R) :
    IsCompact (lift (ZariskiLattice.basicOpenSetSupport R) u) ∧
      IsOpen (lift (ZariskiLattice.basicOpenSetSupport R) u) := by
  obtain ⟨l, rfl⟩ := ofList_surjective u; rw [lift_ofList]
  induction l with
  | nil => exact ⟨isCompact_empty, isOpen_empty⟩
  | cons a _ ih =>
    exact ⟨(PrimeSpectrum.isCompact_basicOpen a).union ih.1,
      PrimeSpectrum.isOpen_basicOpen.union ih.2⟩

private lemma lift_basicOpenSetSupport_eq_zeroLocus_compl (u : ZariskiLattice R) :
    lift (ZariskiLattice.basicOpenSetSupport R) u =
      (PrimeSpectrum.zeroLocus (radicalIdeal u))ᶜ := by
  obtain ⟨l, rfl⟩ := ofList_surjective u
  have hmem : ∀ p : PrimeSpectrum R, p ∈ lift (ZariskiLattice.basicOpenSetSupport R) (ofList l) ↔
      ∃ x ∈ l, x ∉ p.asIdeal := fun p ↦ by
    rw [lift_ofList]; induction l with
    | nil => simp
    | cons a _ ih =>
      simp only [List.foldr_cons, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]; rfl
  ext p; rw [hmem p, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, radicalIdeal_ofList]
  have hrad : ((Ideal.span {x : R | x ∈ l}).radical : Set R) ⊆ p.asIdeal ↔
      ∀ x ∈ l, x ∈ p.asIdeal := by
    rw [SetLike.coe_subset_coe]
    refine ⟨fun h x hx ↦ h (Ideal.le_radical (Ideal.subset_span hx)), fun h ↦ ?_⟩
    exact (Ideal.radical_mono (Ideal.span_le.mpr fun x hx ↦ h x hx)).trans_eq
      p.isPrime.isRadical.radical
  rw [hrad]; push Not; rfl

end SpectralHelpers

/-- Canonical map sending `u : ZariskiLattice R` to the corresponding compact open of
`PrimeSpectrum R`. -/
def toCompactOpens (R : Type u) [CommSemiring R] (u : ZariskiLattice R) :
    TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
  ⟨⟨lift (ZariskiLattice.basicOpenSetSupport R) u,
      (ZariskiLattice.isCompact_and_isOpen_lift_basicOpenSetSupport u).1⟩,
    (ZariskiLattice.isCompact_and_isOpen_lift_basicOpenSetSupport u).2⟩

section SpectralProperties

variable {R : Type u} [CommSemiring R]

@[simp, grind =] theorem coe_toCompactOpens (u : ZariskiLattice R) :
    (toCompactOpens R u : Set (PrimeSpectrum R)) = (PrimeSpectrum.zeroLocus (radicalIdeal u))ᶜ :=
  lift_basicOpenSetSupport_eq_zeroLocus_compl u

@[simp, grind =] theorem toCompactOpens_basic (f : R) :
    toCompactOpens R (basic f) =
      ⟨⟨PrimeSpectrum.basicOpen f, PrimeSpectrum.isCompact_basicOpen f⟩,
        (PrimeSpectrum.basicOpen f).isOpen⟩ :=
  TopologicalSpace.CompactOpens.ext (lift_basic (ZariskiLattice.basicOpenSetSupport R) f)

theorem toCompactOpens_le_iff {u v : ZariskiLattice R} :
    toCompactOpens R u ≤ toCompactOpens R v ↔ u ≤ v := by
  rw [← SetLike.coe_subset_coe, coe_toCompactOpens, coe_toCompactOpens, Set.compl_subset_compl,
    PrimeSpectrum.zeroLocus_subset_zeroLocus_iff, (isRadical_radicalIdeal v).radical,
    le_iff_radicalIdeal_le]

/-- The canonical map `toCompactOpens R : ZariskiLattice R → CompactOpens (PrimeSpectrum R)` is
bijective. -/
theorem toCompactOpens_bijective : Function.Bijective (toCompactOpens R) := by
  refine ⟨fun u v h ↦ le_antisymm (toCompactOpens_le_iff.mp h.le)
    (toCompactOpens_le_iff.mp h.ge), fun K ↦ ?_⟩
  obtain ⟨B, hB, hK⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.open_eq_sUnion K.isOpen
  choose g hg using fun b : B ↦ hB b.property
  have hcov : (K : Set (PrimeSpectrum R)) ⊆
      ⋃ b : B, (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)) := by
    rw [hK]; intro p hp; rcases Set.mem_sUnion.mp hp with ⟨s, hsB, hps⟩
    have hgs : (PrimeSpectrum.basicOpen (g ⟨s, hsB⟩) : Set (PrimeSpectrum R)) = s := hg ⟨s, hsB⟩
    exact Set.mem_iUnion.mpr ⟨⟨s, hsB⟩, hgs.symm ▸ hps⟩
  obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover
    (fun b : B ↦ (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen) hcov
  classical
  refine ⟨t.sup (fun b ↦ basic (g b)), TopologicalSpace.CompactOpens.ext ?_⟩
  change lift (ZariskiLattice.basicOpenSetSupport R) (t.sup (fun b ↦ basic (g b))) =
    (K : Set (PrimeSpectrum R))
  rw [map_finset_sup]
  have hsup : ∀ m : Finset B,
      m.sup (⇑(lift (ZariskiLattice.basicOpenSetSupport R)) ∘ fun b ↦ basic (g b)) =
        ⋃ b ∈ m, (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)) := fun m ↦ by
    induction m using Finset.induction_on with
    | empty => simp
    | insert a m' _ ih =>
      rw [Finset.sup_insert, Finset.set_biUnion_insert, Function.comp_apply, lift_basic, ih]; rfl
  rw [hsup t]; refine Set.Subset.antisymm (Set.iUnion₂_subset fun b _ ↦ ?_) ht
  have hgb : (PrimeSpectrum.basicOpen (g b) : Set (PrimeSpectrum R)) = b.val := hg b
  rw [hgb, hK]; exact Set.subset_sUnion_of_mem b.property

end SpectralProperties

/-- Classical comparison theorem: `ZariskiLattice R` is canonically order-isomorphic to the poset
`TopologicalSpace.CompactOpens (PrimeSpectrum R)` of compact open subsets of `PrimeSpectrum R`. -/
noncomputable def orderIsoCompactOpens (R : Type u) [CommSemiring R] :
    ZariskiLattice R ≃o TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
  { Equiv.ofBijective (toCompactOpens R) toCompactOpens_bijective with
    map_rel_iff' := toCompactOpens_le_iff }

section SpectralNaturality

variable {R : Type u} [CommSemiring R]

@[simp, grind =] theorem orderIsoCompactOpens_apply (u : ZariskiLattice R) :
    orderIsoCompactOpens R u = toCompactOpens R u := by rfl

theorem coe_orderIsoCompactOpens (u : ZariskiLattice R) :
    (orderIsoCompactOpens R u : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.zeroLocus (radicalIdeal u))ᶜ := coe_toCompactOpens u

theorem orderIsoCompactOpens_basic (f : R) :
    orderIsoCompactOpens R (basic f) =
      ⟨⟨PrimeSpectrum.basicOpen f, PrimeSpectrum.isCompact_basicOpen f⟩,
        (PrimeSpectrum.basicOpen f).isOpen⟩ := toCompactOpens_basic f

/-- Naturality of `orderIsoCompactOpens` with respect to `PrimeSpectrum.comap` at the set level. -/
theorem coe_orderIsoCompactOpens_map {S : Type v} [CommSemiring S] (φ : R →+* S)
    (u : ZariskiLattice R) :
    (orderIsoCompactOpens S (map φ u) : Set (PrimeSpectrum S)) =
      PrimeSpectrum.comap φ ⁻¹' (orderIsoCompactOpens R u : Set (PrimeSpectrum R)) := by
  let preimageHom : BoundedLatticeHom (Set (PrimeSpectrum R)) (Set (PrimeSpectrum S)) :=
    { toFun := fun U ↦ PrimeSpectrum.comap φ ⁻¹' U
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  have heq : (lift (ZariskiLattice.basicOpenSetSupport S)).comp (map φ) =
      preimageHom.comp (lift (ZariskiLattice.basicOpenSetSupport R)) :=
    hom_ext fun f ↦ by
      ext p
      simp only [BoundedLatticeHom.comp_apply, map_basic, lift_basic]
      change p ∈ (PrimeSpectrum.basicOpen (φ f) : Set (PrimeSpectrum S)) ↔
        PrimeSpectrum.comap φ p ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))
      simp
  exact DFunLike.congr_fun heq u

/-- Naturality of `orderIsoCompactOpens` with respect to `PrimeSpectrum.comapCompactOpens`. -/
theorem orderIsoCompactOpens_map {S : Type v} [CommSemiring S] (φ : R →+* S)
    (u : ZariskiLattice R) :
    orderIsoCompactOpens S (map φ u) =
      PrimeSpectrum.comapCompactOpens φ (orderIsoCompactOpens R u) :=
  TopologicalSpace.CompactOpens.ext (coe_orderIsoCompactOpens_map φ u)

end SpectralNaturality

section IntBenchmarks

/-- In `ZariskiLattice ℤ`, `basic 2` is strictly below `⊤`. -/
theorem basic_two_int_ne_top : basic (2 : ℤ) ≠ ⊤ :=
  RingTheory.ZariskiLattice.basicOpen_two_ne_top_int

/-- In `ZariskiLattice ℤ`, `basic 2` is strictly above `⊥`. -/
theorem basic_two_int_ne_bot : basic (2 : ℤ) ≠ ⊥ :=
  RingTheory.ZariskiLattice.basicOpen_two_ne_bot_int

/-- Coprime integers `2` and `3` generate an open cover `D(2) ⊔ D(3) = ⊤` in `ZariskiLattice ℤ`. -/
theorem basic_two_sup_basic_three_int : basic (2 : ℤ) ⊔ basic (3 : ℤ) = ⊤ := by
  rw [basic_def, basic_def, ofList_sup_ofList, ofList_eq_top_iff]
  have h2 : (2 : ℤ) ∈ Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)} := Ideal.subset_span (by simp)
  have h3 : (3 : ℤ) ∈ Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)} := Ideal.subset_span (by simp)
  have h1 : (-1 : ℤ) * 2 + 3 = 1 := by norm_num
  rw [← h1]
  exact (Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)}).add_mem
    ((Ideal.span {x : ℤ | x ∈ ([2, 3] : List ℤ)}).mul_mem_left (-1) h2) h3

/-- Multiplicativity witness `D(6) = D(2) ⊓ D(3)` in `ZariskiLattice ℤ`. -/
theorem basic_six_int_eq_inf : basic (6 : ℤ) = basic (2 : ℤ) ⊓ basic (3 : ℤ) := by
  have h6 : (6 : ℤ) = 2 * 3 := by norm_num
  rw [h6, basic_mul]

end IntBenchmarks

end Ring.ZariskiLattice
