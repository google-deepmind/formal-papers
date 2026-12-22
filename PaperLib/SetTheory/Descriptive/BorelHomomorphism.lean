module

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Dynamics.Transitive
public import TauCeti.Topology.MetricSpace.Polish.Pi

import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.SetTheory.Descriptive.GenericErgodicity
import TauCeti.Topology.Baire.BaireMeasurableMap
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Borel Homomorphisms, Clemens Relative Primeness, and Indexed Powers of $E_0$

This module develops invariant descriptive set theory infrastructure on `Setoid`, `Subgroup`, and
product Cantor spaces under standard Lean axioms, building on
`TauCeti.SetTheory.Descriptive.BorelReducibility`, `TauCeti.SetTheory.Descriptive.EZero`,
`TauCeti.SetTheory.Descriptive.GenericErgodicity`, and `PaperLib.SetTheory.Descriptive.Defs`:

1. **Borel homomorphisms, analytic pullbacks, and strict Borel reducibility**:
   `Setoid.IsBorelHom`, `Setoid.BorelReducible.of_comap`, analytic `Setoid.comap` pullback
   `MeasureTheory.AnalyticSet.comap_setoid_of_measurable`, and `Setoid.BorelStrictlyReducible`
   (`<_B`) with `(⊥ : Setoid (ℕ → Bool)) <_B E₀` (`Setoid.borelStrictlyReducible_bot_eZero`).
2. **Clemens relative primeness, primeness, and regularity**:
   `Setoid.IsPrimeTo`, `Setoid.IsPrimeBorel`, `Setoid.IsRegularBorel` (Clemens, *Trans. Amer. Math.
   Soc.* 375 (2022), 111–149), `Setoid.IsPrimeBorel.isRegularBorel`, primeness of
   `(⊥ : Setoid Bool)`, and non-regularity / non-primeness of `(⊥ : Setoid (Fin 3))`.
3. **Bit-flip group actions, indexed powers $E_0^I, E_0^k, E_0^{\mathbb{N}}$, and Hjorth–Kechris
   irreducibility**:
   the discrete group `Descriptive.BitFlip X` ($\bigoplus_{x \in X} \mathbb{Z}_2$) without
   `[DecidableEq X]`, its continuous action on `X → Bool`, `Descriptive.finSuppBitFlip X Y` with
   dense orbits and topological transitivity on `Y → X → Bool` for all `X, Y`, indexed powers
   `Descriptive.eZeroPow`, `Descriptive.eZeroFin`, `Descriptive.eZeroNat`, projections
   `Descriptive.eZeroProj`, orbit identifications, Borelness/analyticity, bireducibility
   $E_0^k \sim_B E_0$ (`k > 0`), and Baire-category proofs of $E_0^{\mathbb{N}} \not\le_B E_0$ and
   $E_0^{\mathbb{N}} \not\le_B E_0^k$.

## Main declarations

- `Setoid.IsBorelHom`, `Setoid.isBorelHom_iff_measurable_and_le_comap`,
  `Setoid.BorelReducible.of_comap`, `MeasureTheory.AnalyticSet.comap_setoid_of_measurable`
- `Setoid.BorelStrictlyReducible`, `Setoid.BorelStrictlyReducible.irrefl`,
  `Setoid.BorelStrictlyReducible.asymm`, `Setoid.BorelStrictlyReducible.trans`,
  `Setoid.BorelStrictlyReducible.trans_borelReducible`,
  `Setoid.BorelReducible.trans_borelStrictlyReducible`, `Setoid.borelStrictlyReducible_bot_eZero`
- `Setoid.IsPrimeTo`, `Setoid.IsPrimeBorel`, `Setoid.IsRegularBorel`,
  `Setoid.IsPrimeBorel.isRegularBorel`, `Setoid.isPrimeBorel_bot_bool`,
  `Setoid.isRegularBorel_bot_bool`, `Setoid.not_isRegularBorel_bot_fin_three`,
  `Setoid.not_isPrimeBorel_bot_fin_three`
- `Descriptive.BitFlip`, `Descriptive.finSuppBitFlip`, `Descriptive.eZeroPow`,
  `Descriptive.eZeroFin`, `Descriptive.eZeroNat`, `Descriptive.eZeroProj`,
  `Descriptive.orbitRel_bitFlip_nat_eq_eZero`, `Descriptive.orbitRel_pi_bitFlip_eq_eZeroPow`,
  `Descriptive.isBorel_eZeroPow`, `Descriptive.isBorel_eZeroFin`, `Descriptive.isBorel_eZeroNat`,
  `Descriptive.analyticSet_eZeroNat`, `Descriptive.isBorelHom_eZeroProj`,
  `Descriptive.eZeroFinHomeomorph`, `Descriptive.borelBireducible_eZeroFin_eZero`,
  `Descriptive.not_borelReducible_eZeroNat_eZero`,
  `Descriptive.not_borelReducible_eZeroNat_eZeroFin`,
  `Descriptive.borelStrictlyReducible_eZero_eZeroNat`,
  `Descriptive.borelStrictlyReducible_eZeroFin_eZeroNat`

## References

* Assaf Shani, *Generic dichotomy for homomorphisms for $E_0^\mathbb{N}$*, arXiv:2408.01261
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped Pointwise
universe u

/-! ### 1. Borel homomorphisms, analytic pullbacks, and strict Borel reducibility -/

namespace Setoid
section BorelHomomorphism
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A map `f : X → Y` between measurable spaces is a **Borel homomorphism** from `E : Setoid X` to
`F : Setoid Y` (`E.IsBorelHom F f`) if `f` is measurable and preserves equivalence. -/
def IsBorelHom (E : Setoid X) (F : Setoid Y) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ ⦃x₁ x₂ : X⦄, E x₁ x₂ → F (f x₁) (f x₂)

lemma isBorelHom_def (E : Setoid X) (F : Setoid Y) (f : X → Y) :
    E.IsBorelHom F f = (Measurable f ∧ ∀ ⦃x₁ x₂ : X⦄, E x₁ x₂ → F (f x₁) (f x₂)) := rfl

@[simp, grind =] lemma isBorelHom_iff {E : Setoid X} {F : Setoid Y} {f : X → Y} :
    E.IsBorelHom F f ↔ Measurable f ∧ ∀ ⦃x₁ x₂ : X⦄, E x₁ x₂ → F (f x₁) (f x₂) := Iff.rfl

/-- Every Borel homomorphism is measurable. -/
lemma IsBorelHom.measurable {E : Setoid X} {F : Setoid Y} {f : X → Y}
    (hf : E.IsBorelHom F f) : Measurable f := hf.1

/-- A Borel homomorphism maps `E`-equivalent pairs to `F`-equivalent pairs. -/
lemma IsBorelHom.map_rel {E : Setoid X} {F : Setoid Y} {f : X → Y}
    (hf : E.IsBorelHom F f) {x₁ x₂ : X} (h : E x₁ x₂) : F (f x₁) (f x₂) := hf.2 h

/-- The identity map `id : X → X` is a Borel homomorphism from `E` to itself. -/
@[grind .] theorem isBorelHom_id (E : Setoid X) : E.IsBorelHom E id :=
  ⟨measurable_id, fun _ _ h ↦ h⟩

/-- Composition of Borel homomorphisms is a Borel homomorphism. -/
theorem IsBorelHom.comp {E : Setoid X} {F : Setoid Y} {G : Setoid Z} {g : Y → Z} {f : X → Y}
    (hg : F.IsBorelHom G g) (hf : E.IsBorelHom F f) : E.IsBorelHom G (g ∘ f) :=
  ⟨hg.measurable.comp hf.measurable, fun _ _ h ↦ hg.map_rel (hf.map_rel h)⟩

/-- Every constant map `fun _ ↦ y` is a Borel homomorphism from `E` to `F`. -/
theorem isBorelHom_const (E : Setoid X) (F : Setoid Y) (y : Y) : E.IsBorelHom F (fun _ ↦ y) :=
  ⟨measurable_const, fun _ _ _ ↦ F.refl y⟩

/-- `f` is a Borel homomorphism from `E` to `F` iff `f` is measurable and `E ≤ F.comap f`. -/
theorem isBorelHom_iff_measurable_and_le_comap {E : Setoid X} {F : Setoid Y} {f : X → Y} :
    E.IsBorelHom F f ↔ Measurable f ∧ E ≤ F.comap f := Iff.rfl

/-- If `E` is Borel reducible to `F.comap f` along measurable `f`, then `E` is Borel reducible to
`F`. -/
theorem BorelReducible.of_comap {E : Setoid X} {F : Setoid Z} {f : Y → Z}
    (h : E.BorelReducible (F.comap f)) (hf : Measurable f) : E.BorelReducible F :=
  h.trans (borelReducible_comap hf F)

end BorelHomomorphism
end Setoid

namespace MeasureTheory

/-- Pulling back `F : Setoid Y` with analytic graph along measurable `f : X → Y` between Polish
Borel spaces yields `F.comap f` with analytic graph in `X × X`. -/
theorem AnalyticSet.comap_setoid_of_measurable {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {F : Setoid Y} (hF : AnalyticSet {q : Y × Y | F q.1 q.2}) (hf : Measurable f) :
    AnalyticSet {p : X × X | (F.comap f) p.1 p.2} := by
  let g : X × X → Y × Y := Prod.map f f
  have hpre : g.graph.preimage {q : Y × Y | F q.1 q.2} = {p : X × X | (F.comap f) p.1 p.2} := by
    ext p; simp [SetRel.mem_preimage, Function.mem_graph, Setoid.comap_rel, g]
  rw [← hpre]
  exact (hf.prodMap hf).measurableSet_graph.analyticSet.relPreimage hF

end MeasureTheory

namespace Setoid
section BorelStrictlyReducible
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Strict Borel reducibility `E.BorelStrictlyReducible F` (`E <_B F`): `E ≤_B F` and `¬ F ≤_B E`.
-/
def BorelStrictlyReducible (E : Setoid X) (F : Setoid Y) : Prop :=
  E.BorelReducible F ∧ ¬ F.BorelReducible E

lemma borelStrictlyReducible_def (E : Setoid X) (F : Setoid Y) :
    E.BorelStrictlyReducible F = (E.BorelReducible F ∧ ¬ F.BorelReducible E) := rfl

@[simp, grind =] lemma borelStrictlyReducible_iff {E : Setoid X} {F : Setoid Y} :
    E.BorelStrictlyReducible F ↔ E.BorelReducible F ∧ ¬ F.BorelReducible E := Iff.rfl

/-- Strict Borel reducibility `E <_B F` implies Borel reducibility `E ≤_B F`. -/
lemma BorelStrictlyReducible.borelReducible {E : Setoid X} {F : Setoid Y}
    (h : E.BorelStrictlyReducible F) : E.BorelReducible F := h.1

/-- Strict Borel reducibility `E <_B F` implies `¬ F.BorelReducible E`. -/
lemma BorelStrictlyReducible.not_borelReducible {E : Setoid X} {F : Setoid Y}
    (h : E.BorelStrictlyReducible F) : ¬ F.BorelReducible E := h.2

/-- Irreflexivity of `Setoid.BorelStrictlyReducible`. -/
theorem BorelStrictlyReducible.irrefl (E : Setoid X) : ¬ E.BorelStrictlyReducible E :=
  fun h ↦ h.not_borelReducible .rfl

/-- Asymmetry of `Setoid.BorelStrictlyReducible`. -/
theorem BorelStrictlyReducible.asymm {E : Setoid X} {F : Setoid Y}
    (h : E.BorelStrictlyReducible F) : ¬ F.BorelStrictlyReducible E :=
  fun h' ↦ h.not_borelReducible h'.borelReducible

/-- Right-weak transitivity: `E <_B F` and `F ≤_B G` imply `E <_B G`. -/
@[trans] theorem BorelStrictlyReducible.trans_borelReducible
    {E : Setoid X} {F : Setoid Y} {G : Setoid Z}
    (h₁ : E.BorelStrictlyReducible F) (h₂ : F.BorelReducible G) : E.BorelStrictlyReducible G :=
  ⟨h₁.borelReducible.trans h₂, fun hGE ↦ h₁.not_borelReducible (h₂.trans hGE)⟩

/-- Left-weak transitivity: `E ≤_B F` and `F <_B G` imply `E <_B G`. -/
@[trans] theorem BorelReducible.trans_borelStrictlyReducible
    {E : Setoid X} {F : Setoid Y} {G : Setoid Z}
    (h₁ : E.BorelReducible F) (h₂ : F.BorelStrictlyReducible G) : E.BorelStrictlyReducible G :=
  ⟨h₁.trans h₂.borelReducible, fun hGE ↦ h₂.not_borelReducible (hGE.trans h₁)⟩

/-- Transitivity of `Setoid.BorelStrictlyReducible`. -/
@[trans] protected theorem BorelStrictlyReducible.trans
    {E : Setoid X} {F : Setoid Y} {G : Setoid Z}
    (h₁ : E.BorelStrictlyReducible F) (h₂ : F.BorelStrictlyReducible G) :
    E.BorelStrictlyReducible G := h₁.trans_borelReducible h₂.borelReducible

/-- `(⊥ : Setoid (ℕ → Bool))` is strictly Borel reducible to `TauCeti.eZero`. -/
theorem borelStrictlyReducible_bot_eZero :
    (⊥ : Setoid (ℕ → Bool)).BorelStrictlyReducible TauCeti.eZero :=
  ⟨TauCeti.borelReducible_bot_eZero, fun h ↦ TauCeti.not_isSmooth_eZero (isSmooth_def.mpr h)⟩

end BorelStrictlyReducible

/-! ### 2. Clemens relative primeness, primeness, and regularity -/

section IsPrimeTo
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `E : Setoid X` is **prime to** `F : Setoid Y` (`E.IsPrimeTo F`, Clemens) if every Borel
homomorphism `f : X → Y` from `E` to `F` admits `y : Y` such that `E` Borel-reduces to its
restriction on `{x : X | F (f x) y}`. -/
def IsPrimeTo (E : Setoid X) (F : Setoid Y) : Prop :=
  ∀ ⦃f : X → Y⦄, E.IsBorelHom F f →
    ∃ y : Y, E.BorelReducible (E.comap (Subtype.val : {x : X | F (f x) y} → X))

lemma isPrimeTo_def (E : Setoid X) (F : Setoid Y) :
    E.IsPrimeTo F = (∀ ⦃f : X → Y⦄, E.IsBorelHom F f →
      ∃ y : Y, E.BorelReducible (E.comap (Subtype.val : {x : X | F (f x) y} → X))) := rfl

@[simp, grind =] lemma isPrimeTo_iff {E : Setoid X} {F : Setoid Y} :
    E.IsPrimeTo F ↔ ∀ ⦃f : X → Y⦄, E.IsBorelHom F f →
      ∃ y : Y, E.BorelReducible (E.comap (Subtype.val : {x : X | F (f x) y} → X)) := Iff.rfl

end IsPrimeTo

section ClemensPrimeness

variable {X : Type u} [MeasurableSpace X]

/-- `E : Setoid X` (`X : Type u`) is **prime among Borel equivalence relations** (`E.IsPrimeBorel`,
Clemens) if for every Polish Borel space `Y : Type u` and Borel `F : Setoid Y`, either
`E.BorelReducible F` or `E.IsPrimeTo F`. -/
def IsPrimeBorel (E : Setoid X) : Prop :=
  ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : Setoid Y), F.IsBorel → E.BorelReducible F ∨ E.IsPrimeTo F

lemma isPrimeBorel_def (E : Setoid X) :
    E.IsPrimeBorel =
      (∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (F : Setoid Y), F.IsBorel → E.BorelReducible F ∨ E.IsPrimeTo F) := rfl

lemma isPrimeBorel_iff {E : Setoid X} :
    E.IsPrimeBorel ↔
      ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (F : Setoid Y), F.IsBorel → E.BorelReducible F ∨ E.IsPrimeTo F := Iff.rfl

/-- `E : Setoid X` (`X : Type u`) is **regular among Borel equivalence relations**
(`E.IsRegularBorel`, Clemens) if `E.IsPrimeTo F` holds for every Borel `F : Setoid Y` on a Polish
Borel space `Y : Type u` with `F.BorelStrictlyReducible E`. -/
def IsRegularBorel (E : Setoid X) : Prop :=
  ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : Setoid Y), F.IsBorel → F.BorelStrictlyReducible E → E.IsPrimeTo F

lemma isRegularBorel_def (E : Setoid X) :
    E.IsRegularBorel =
      (∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (F : Setoid Y), F.IsBorel → F.BorelStrictlyReducible E → E.IsPrimeTo F) := rfl

lemma isRegularBorel_iff {E : Setoid X} :
    E.IsRegularBorel ↔
      ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (F : Setoid Y), F.IsBorel → F.BorelStrictlyReducible E → E.IsPrimeTo F := Iff.rfl

/-- Every prime Borel equivalence relation is regular (`Setoid.IsRegularBorel`). -/
theorem IsPrimeBorel.isRegularBorel {E : Setoid X} (hE : E.IsPrimeBorel) : E.IsRegularBorel :=
  fun _ _ _ _ _ F hFB hFE ↦ (hE F hFB).elim (fun hEF ↦ False.elim (hFE.not_borelReducible hEF)) id

end ClemensPrimeness
section ClemensWitnesses

/-- Two-class equality `(⊥ : Setoid Bool)` is prime among Borel equivalence relations. -/
theorem isPrimeBorel_bot_bool : (⊥ : Setoid Bool).IsPrimeBorel := by
  rintro Y _ _ _ _ F -
  by_cases htwo : ∃ y₁ y₂ : Y, ¬ F y₁ y₂
  · obtain ⟨y₁, y₂, hne⟩ := htwo
    refine Or.inl (borelReducible_iff.mpr ⟨fun b ↦ if b then y₁ else y₂,
      measurable_of_countable _, fun b₁ b₂ ↦ ?_⟩)
    cases b₁ <;> cases b₂
    · exact ⟨fun _ ↦ F.refl y₂, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ False.elim (hne (F.symm h))⟩
    · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ False.elim (hne h)⟩
    · exact ⟨fun _ ↦ F.refl y₁, fun _ ↦ rfl⟩
  · push Not at htwo
    refine Or.inr fun f _ ↦ ⟨f false, borelReducible_iff.mpr
      ⟨fun b ↦ ⟨b, htwo (f b) (f false)⟩, measurable_id.subtype_mk, fun _ _ ↦ Iff.rfl⟩⟩

/-- Two-class equality `(⊥ : Setoid Bool)` is regular among Borel equivalence relations. -/
theorem isRegularBorel_bot_bool : (⊥ : Setoid Bool).IsRegularBorel :=
  isPrimeBorel_bot_bool.isRegularBorel

/-- Three-class equality `(⊥ : Setoid (Fin 3))` is not regular among Borel equivalence relations,
witnessed by `F = (⊥ : Setoid Bool)` and `0, 1 ↦ false`, `2 ↦ true`. -/
theorem not_isRegularBorel_bot_fin_three : ¬ (⊥ : Setoid (Fin 3)).IsRegularBorel := by
  intro hreg
  have hstrict : (⊥ : Setoid Bool).BorelStrictlyReducible (⊥ : Setoid (Fin 3)) := by
    refine ⟨borelReducible_bot_bot_iff.mpr ⟨fun b ↦ if b then 1 else 0, measurable_of_countable _,
      fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp_all⟩, fun hred ↦ ?_⟩
    obtain ⟨g, -, hinj⟩ := borelReducible_bot_bot_iff.mp hred
    have hcard := Fintype.card_le_of_injective g hinj; simp at hcard
  let f : Fin 3 → Bool := fun i ↦ decide (i = 2)
  have hf : (⊥ : Setoid (Fin 3)).IsBorelHom (⊥ : Setoid Bool) f :=
    ⟨measurable_of_countable f, fun _ _ h ↦ congrArg f h⟩
  obtain ⟨y, hred⟩ := hreg (⊥ : Setoid Bool) isBorel_bot hstrict hf
  obtain ⟨g, -, hg⟩ := borelReducible_iff.mp hred
  have hsurj : Surjective (fun i : Fin 3 ↦ (g i).val) :=
    Finite.surjective_of_injective fun i j hij ↦ (hg i j).mpr hij
  obtain ⟨i₀, hi₀⟩ := hsurj 0; obtain ⟨i₂, hi₂⟩ := hsurj 2
  have hy₀ : f 0 = y := by simpa [hi₀] using (g i₀).property
  have hy₂ : f 2 = y := by simpa [hi₂] using (g i₂).property
  have h02 : f 0 = f 2 := hy₀.trans hy₂.symm; revert h02; decide

/-- Three-class equality `(⊥ : Setoid (Fin 3))` is not prime among Borel equivalence relations. -/
theorem not_isPrimeBorel_bot_fin_three : ¬ (⊥ : Setoid (Fin 3)).IsPrimeBorel :=
  fun h ↦ not_isRegularBorel_bot_fin_three h.isRegularBorel

end ClemensWitnesses
end Setoid

/-! ### 3. Finite-support bit-flip group actions and indexed powers of $E_0$ -/

namespace Descriptive
section BitFlip

/-- Finite-support bit-flip group `Descriptive.BitFlip X` (`⨁_{x ∈ X} ℤ/2ℤ`) under coordinatewise
`Bool.xor`, requiring no `[DecidableEq X]`. -/
@[ext] structure BitFlip (X : Type*) where
  /-- Underlying Boolean indicator function on `X`. -/
  toFun : X → Bool
  /-- Finiteness of the flipped support `{x : X | toFun x = true}`. -/
  finite_support : {x : X | toFun x = true}.Finite

namespace BitFlip
variable {X : Type*}

/-- Function-like coercion `(BitFlip X) → X → Bool`. -/
instance instFunLike : FunLike (BitFlip X) X Bool where
  coe := BitFlip.toFun
  coe_injective := fun _ _ ↦ BitFlip.ext

@[simp] lemma toFun_eq_coe (g : BitFlip X) : g.toFun = ⇑g := rfl

@[simp] lemma mk_apply (f : X → Bool) (hf : {x : X | f x = true}.Finite) (x : X) :
    (⟨f, hf⟩ : BitFlip X) x = f x := rfl

/-- Finiteness of `{x : X | g x = true}` for `g : BitFlip X`. -/
lemma finite_setOf_eq_true (g : BitFlip X) : {x : X | g x = true}.Finite := g.finite_support

/-- Construct an element of `BitFlip X` flipping precisely a finite subset `s : Set X`. -/
noncomputable def ofSet {s : Set X} (hs : s.Finite) : BitFlip X where
  toFun x := @decide (x ∈ s) (Classical.propDecidable (x ∈ s))
  finite_support := hs.subset fun x hx ↦
    @of_decide_eq_true (x ∈ s) (Classical.propDecidable (x ∈ s)) hx

lemma ofSet_def {s : Set X} (hs : s.Finite) (x : X) :
    ofSet hs x = @decide (x ∈ s) (Classical.propDecidable (x ∈ s)) := rfl

@[simp, grind =] lemma ofSet_eq_true_iff {s : Set X} (hs : s.Finite) {x : X} :
    ofSet hs x = true ↔ x ∈ s := by classical simp [ofSet_def]

@[simp, grind =] lemma ofSet_eq_false_iff {s : Set X} (hs : s.Finite) {x : X} :
    ofSet hs x = false ↔ x ∉ s := by classical simp [ofSet_def]

/-- Commutative group structure on `BitFlip X` via `Bool.xor` (`1` = `false`, `g⁻¹ = g`). -/
instance instCommGroup : CommGroup (BitFlip X) where
  one := ⟨fun _ ↦ false, by simp⟩
  mul g h := ⟨fun x ↦ Bool.xor (g x) (h x), (g.finite_support.union h.finite_support).subset
    fun x hx ↦ by
      dsimp at hx
      cases hgx : g x <;> cases hhx : h x
      · rw [hgx, hhx] at hx; cases hx
      · exact Or.inr hhx
      · exact Or.inl hgx
      · exact Or.inl hgx⟩
  inv g := g
  mul_assoc a b c := BitFlip.ext <| funext fun x ↦ by
    change Bool.xor (Bool.xor (a x) (b x)) (c x) = Bool.xor (a x) (Bool.xor (b x) (c x))
    cases a x <;> cases b x <;> cases c x <;> rfl
  one_mul a := BitFlip.ext <| funext fun x ↦ by change Bool.xor false (a x) = a x; cases a x <;> rfl
  mul_one a := BitFlip.ext <| funext fun x ↦ by change Bool.xor (a x) false = a x; cases a x <;> rfl
  inv_mul_cancel a := BitFlip.ext <| funext fun x ↦ by
    change Bool.xor (a x) (a x) = false; cases a x <;> rfl
  mul_comm a b := BitFlip.ext <| funext fun x ↦ by
    change Bool.xor (a x) (b x) = Bool.xor (b x) (a x); cases a x <;> cases b x <;> rfl

@[simp, grind =] lemma one_apply (x : X) : (1 : BitFlip X) x = false := rfl

@[simp, grind =] lemma mul_apply (g h : BitFlip X) (x : X) : (g * h) x = Bool.xor (g x) (h x) := rfl

@[simp, grind =] lemma inv_eq_self (g : BitFlip X) : g⁻¹ = g := rfl

@[simp, grind =] lemma mul_self (g : BitFlip X) : g * g = 1 := inv_mul_cancel g

/-- Discrete topology on `BitFlip X`. -/
instance instTopologicalSpace : TopologicalSpace (BitFlip X) := ⊥

/-- `BitFlip X` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (BitFlip X) := ⟨rfl⟩

/-- `BitFlip X` with the discrete topology is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (BitFlip X) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- For countable `X`, `BitFlip X` is countable (injecting into `Finset X` via support). -/
instance instCountable [Countable X] : Countable (BitFlip X) := by
  refine Function.Injective.countable (f := fun g : BitFlip X ↦ g.finite_support.toFinset)
    fun g h hgh ↦ DFunLike.ext g h fun x ↦ ?_
  dsimp at hgh
  have hx : x ∈ g.finite_support.toFinset ↔ x ∈ h.finite_support.toFinset := by rw [hgh]
  simp only [Finite.mem_toFinset, mem_ofPred_eq] at hx
  cases hgx : g x <;> cases hhx : h x <;> simp_all

/-- Every countable discrete group `BitFlip X` (`[Countable X]`) is a Polish space. -/
instance instPolishSpace [Countable X] : PolishSpace (BitFlip X) := PolishSpace.mk

/-- Coordinatewise scalar action of `BitFlip X` on `X → Bool` via `Bool.xor`. -/
instance instSMul : SMul (BitFlip X) (X → Bool) := ⟨fun g z x ↦ Bool.xor (g x) (z x)⟩

@[simp, grind =] lemma smul_apply (g : BitFlip X) (z : X → Bool) (x : X) :
    (g • z) x = Bool.xor (g x) (z x) := rfl

/-- Coordinatewise bit-flip `MulAction` of `BitFlip X` on `X → Bool`. -/
instance instMulAction : MulAction (BitFlip X) (X → Bool) where
  one_smul z := funext fun x ↦ by rw [smul_apply, one_apply]; cases z x <;> rfl
  mul_smul g h z := funext fun x ↦ by
    simp only [smul_apply, mul_apply]; cases g x <;> cases h x <;> cases z x <;> rfl

/-- Joint continuity of the bit-flip action of discrete `BitFlip X` on `X → Bool`. -/
instance instContinuousSMul : ContinuousSMul (BitFlip X) (X → Bool) where
  continuous_smul := continuous_pi fun x ↦ by
    have h₁ : Continuous (fun p : BitFlip X × (X → Bool) ↦ p.1 x) :=
      (continuous_of_discreteTopology (f := fun g : BitFlip X ↦ g x)).comp continuous_fst
    have h₂ : Continuous (fun p : BitFlip X × (X → Bool) ↦ p.2 x) :=
      (continuous_apply x).comp continuous_snd
    exact (continuous_of_discreteTopology (f := fun q : Bool × Bool ↦ Bool.xor q.1 q.2)).comp
      (h₁.prodMk h₂)

/-- Two configurations in `X → Bool` lie in the same `BitFlip X`-orbit iff they differ finitely. -/
theorem mem_orbit_iff_finite {z₁ z₂ : X → Bool} :
    z₁ ∈ MulAction.orbit (BitFlip X) z₂ ↔ {x : X | z₁ x ≠ z₂ x}.Finite := by
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ g.finite_support.subset fun x hx ↦ ?_, fun hfin ↦ ⟨ofSet hfin, ?_⟩⟩
  · subst hg; dsimp at hx ⊢; cases hgx : g x <;> cases hzx : z₂ x <;> simp_all
  · ext x; by_cases hx : z₁ x ≠ z₂ x
    · rw [smul_apply, (ofSet_eq_true_iff hfin).mpr hx]
      cases hz₁ : z₁ x <;> cases hz₂ : z₂ x <;> simp_all
    · push Not at hx
      rw [smul_apply, (ofSet_eq_false_iff hfin).mpr (by simpa using hx), hx]; cases z₂ x <;> rfl

end BitFlip

/-- Verification of joint continuity for `Y → BitFlip X` acting on `Y → X → Bool`. -/
theorem continuousSMul_pi_bitFlip (X Y : Type*) :
    ContinuousSMul (Y → BitFlip X) (Y → X → Bool) := inferInstance

/-- Verification that `Y → BitFlip X` is a Polish space when `X` and `Y` are countable. -/
theorem polishSpace_pi_bitFlip (X Y : Type*) [Countable X] [Countable Y] :
    PolishSpace (Y → BitFlip X) := inferInstance

/-- Subgroup `Descriptive.finSuppBitFlip X Y ≤ (Y → BitFlip X)` of families `g` with
`{y : Y | g y ≠ 1}` finite. -/
def finSuppBitFlip (X Y : Type*) : Subgroup (Y → BitFlip X) where
  carrier := {g : Y → BitFlip X | {y : Y | g y ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {g h} hg hh := (hg.union hh).subset fun y (hy : g y * h y ≠ 1) ↦ by
    by_cases hgy : g y = 1
    · exact Or.inr fun hhy ↦ hy (by simp [hgy, hhy])
    · exact Or.inl hgy
  inv_mem' {g} hg := by simpa using hg

lemma finSuppBitFlip_def (X Y : Type*) :
    (finSuppBitFlip X Y : Set (Y → BitFlip X)) = {g | {y : Y | g y ≠ 1}.Finite} := rfl

@[simp, grind =] lemma mem_finSuppBitFlip_iff {X Y : Type*} {g : Y → BitFlip X} :
    g ∈ finSuppBitFlip X Y ↔ {y : Y | g y ≠ 1}.Finite := Iff.rfl

/-- For countable `X` and `Y`, `finSuppBitFlip X Y` is countable. -/
instance instCountableFinSuppBitFlip (X Y : Type*) [Countable X] [Countable Y] :
    Countable (finSuppBitFlip X Y) := by
  have hfin : ∀ γ : finSuppBitFlip X Y, {p : Y × X | γ.val p.1 p.2 = true}.Finite := fun γ ↦ by
    refine (γ.property.biUnion fun y _ ↦ (finite_singleton y).prod
        (γ.val y).finite_support).subset ?_
    rintro ⟨y, x⟩ (hx : γ.val y x = true)
    have hy : γ.val y ≠ 1 := fun h1 ↦ by
      have hfalse : (1 : BitFlip X) x = true := h1 ▸ hx
      simp at hfalse
    exact mem_biUnion hy ⟨rfl, hx⟩
  refine Function.Injective.countable (f := fun γ ↦ (hfin γ).toFinset) fun γ₁ γ₂ hEq ↦ ?_
  dsimp at hEq; ext y x
  have hp : (y, x) ∈ (hfin γ₁).toFinset ↔ (y, x) ∈ (hfin γ₂).toFinset := by rw [hEq]
  simp only [Finite.mem_toFinset, mem_ofPred_eq] at hp
  cases h₁ : γ₁.val y x <;> cases h₂ : γ₂.val y x <;> simp_all

/-- Every `finSuppBitFlip X Y`-orbit in `Y → X → Bool` is dense, for arbitrary `X` and `Y`. -/
theorem dense_orbit_finSuppBitFlip {X Y : Type*} (u : Y → X → Bool) :
    Dense (MulAction.orbit (finSuppBitFlip X Y) u) := by
  classical
  refine dense_iff_inter_open.mpr fun V hVo ⟨v, hv⟩ ↦ ?_
  obtain ⟨J, W, hJW, hWV⟩ := isOpen_pi_iff.mp hVo v hv
  have hcoord : ∀ y ∈ J, ∃ I : Finset X, ∀ w : X → Bool, (∀ x ∈ I, w x = v y x) → w ∈ W y := by
    intro y hy
    obtain ⟨I, O, hIO, hOW⟩ := isOpen_pi_iff.mp (hJW y hy).1 (v y) (hJW y hy).2
    exact ⟨I, fun w hw ↦ hOW fun x hx ↦ hw x hx ▸ (hIO x hx).2⟩
  choose! I hI using hcoord
  let g : Y → BitFlip X := fun y ↦
    if y ∈ J then BitFlip.ofSet ((I y).finite_toSet.subset (sep_subset _ fun x ↦ u y x ≠ v y x))
    else 1
  have hg_mem : g ∈ finSuppBitFlip X Y := J.finite_toSet.subset fun y hy ↦ by
    by_contra hyJ; exact hy (ite_eq_right hyJ)
  let γ : finSuppBitFlip X Y := ⟨g, hg_mem⟩
  have hγu : γ • u ∈ V := hWV fun y hyJ ↦ hI y hyJ ((γ • u) y) fun x hxI ↦ by
    have hyJ' : y ∈ J := Finset.mem_coe.mp hyJ
    change (g y • u y) x = v y x
    rw [show g y = BitFlip.ofSet ((I y).finite_toSet.subset
      (sep_subset _ fun x ↦ u y x ≠ v y x)) from ite_eq_left hyJ', BitFlip.smul_apply]
    by_cases hne : u y x ≠ v y x
    · have ht : BitFlip.ofSet ((I y).finite_toSet.subset
          (sep_subset _ fun x ↦ u y x ≠ v y x)) x = true :=
        (BitFlip.ofSet_eq_true_iff _).mpr ⟨hxI, hne⟩
      rw [ht]; cases hu : u y x <;> cases hvx : v y x <;> simp_all
    · push Not at hne
      have hf : BitFlip.ofSet ((I y).finite_toSet.subset
          (sep_subset _ fun x ↦ u y x ≠ v y x)) x = false :=
        (BitFlip.ofSet_eq_false_iff _).mpr fun hmem ↦ hmem.2 (by simp [hne])
      rw [hf, hne]; cases v y x <;> rfl
  exact ⟨γ • u, hγu, MulAction.mem_orbit u γ⟩

/-- Topological transitivity of `finSuppBitFlip X Y` on `Y → X → Bool` for all types `X, Y`. -/
instance instIsTopologicallyTransitiveFinSuppBitFlip (X Y : Type*) :
    MulAction.IsTopologicallyTransitive (finSuppBitFlip X Y) (Y → X → Bool) where
  exists_smul_inter := fun _ ⟨u, hu⟩ hVo hVne ↦ by
    obtain ⟨_, ⟨hV, γ, rfl⟩⟩ := (dense_orbit_finSuppBitFlip u).inter_open_nonempty _ hVo hVne
    exact ⟨γ, γ • u, ⟨u, hu, rfl⟩, hV⟩

/-- Topological transitivity of `Y → BitFlip X` on `Y → X → Bool` for all types `X, Y`. -/
instance instIsTopologicallyTransitivePiBitFlip (X Y : Type*) :
    MulAction.IsTopologicallyTransitive (Y → BitFlip X) (Y → X → Bool) where
  exists_smul_inter := fun hUo hUne hVo hVne ↦ by
    obtain ⟨γ, _, ⟨u, hu, rfl⟩, hzV⟩ :=
      MulAction.IsTopologicallyTransitive.exists_smul_inter (M := finSuppBitFlip X Y)
        hUo hUne hVo hVne
    exact ⟨γ.val, γ.val • u, ⟨u, hu, rfl⟩, hzV⟩

/-- Topological transitivity of `BitFlip X` on `X → Bool` for every type `X`. -/
instance instIsTopologicallyTransitiveBitFlip (X : Type*) :
    MulAction.IsTopologicallyTransitive (BitFlip X) (X → Bool) where
  exists_smul_inter := fun {U V} hUo ⟨u, hu⟩ hVo ⟨v, hv⟩ ↦ by
    have hUo' : IsOpen {f : Unit → X → Bool | f () ∈ U} := hUo.preimage (continuous_apply ())
    have hVo' : IsOpen {f : Unit → X → Bool | f () ∈ V} := hVo.preimage (continuous_apply ())
    obtain ⟨g, _, ⟨f, hf, rfl⟩, hgf⟩ :=
      MulAction.IsTopologicallyTransitive.exists_smul_inter (M := Unit → BitFlip X)
        hUo' ⟨fun _ ↦ u, hu⟩ hVo' ⟨fun _ ↦ v, hv⟩
    exact ⟨g (), g () • f (), ⟨f (), hf, rfl⟩, hgf⟩

end BitFlip

/-! ### 4. Indexed powers $E_0^I$, $E_0^k$, $E_0^{\mathbb{N}}$, and Hjorth–Kechris irreducibility -/

section EZeroPowers

/-- Indexed product equivalence relation `Descriptive.eZeroPow I` ($E_0^I$) on `I → ℕ → Bool`. -/
def eZeroPow (I : Type*) : Setoid (I → ℕ → Bool) where
  r x y := ∀ i : I, TauCeti.eZero (x i) (y i)
  iseqv := ⟨fun _ _ ↦ TauCeti.eZero.refl _, fun h i ↦ TauCeti.eZero.symm (h i),
    fun h₁ h₂ i ↦ TauCeti.eZero.trans (h₁ i) (h₂ i)⟩

lemma eZeroPow_def (I : Type*) :
    eZeroPow I = @piSetoid I (fun _ ↦ ℕ → Bool) (fun _ ↦ TauCeti.eZero) := rfl

@[simp, grind =] lemma eZeroPow_rel {I : Type*} {x y : I → ℕ → Bool} :
    eZeroPow I x y ↔ ∀ i : I, TauCeti.eZero (x i) (y i) := Iff.rfl

/-- Finite `k`-fold power `Descriptive.eZeroFin k` ($E_0^k$) on `Fin k → ℕ → Bool`. -/
def eZeroFin (k : ℕ) : Setoid (Fin k → ℕ → Bool) := eZeroPow (Fin k)

lemma eZeroFin_def (k : ℕ) : eZeroFin k = eZeroPow (Fin k) := rfl

@[simp, grind =] lemma eZeroFin_rel {k : ℕ} {x y : Fin k → ℕ → Bool} :
    eZeroFin k x y ↔ ∀ i : Fin k, TauCeti.eZero (x i) (y i) := Iff.rfl

/-- Countable infinite power `Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) on `ℕ → ℕ → Bool`. -/
def eZeroNat : Setoid (ℕ → ℕ → Bool) := eZeroPow ℕ

lemma eZeroNat_def : eZeroNat = eZeroPow ℕ := rfl

@[simp, grind =] lemma eZeroNat_rel {x y : ℕ → ℕ → Bool} :
    eZeroNat x y ↔ ∀ i : ℕ, TauCeti.eZero (x i) (y i) := Iff.rfl

/-- Prefix projection `Descriptive.eZeroProj k : (ℕ → ℕ → Bool) → (Fin k → ℕ → Bool)`. -/
def eZeroProj (k : ℕ) (x : ℕ → ℕ → Bool) (i : Fin k) : ℕ → Bool := x i.val

lemma eZeroProj_def (k : ℕ) : eZeroProj k = fun x i ↦ x i.val := rfl

@[simp, grind =] lemma eZeroProj_apply (k : ℕ) (x : ℕ → ℕ → Bool) (i : Fin k) :
    eZeroProj k x i = x i.val := rfl

/-- The orbit equivalence relation of `BitFlip ℕ` on `ℕ → Bool` equals `TauCeti.eZero`. -/
theorem orbitRel_bitFlip_nat_eq_eZero :
    MulAction.orbitRel (BitFlip ℕ) (ℕ → Bool) = TauCeti.eZero := by
  ext x y; rw [MulAction.orbitRel_apply, BitFlip.mem_orbit_iff_finite, TauCeti.eZero_iff_finite]

/-- For every `I`, the orbit relation of `I → BitFlip ℕ` on `I → ℕ → Bool` equals `eZeroPow I`. -/
theorem orbitRel_pi_bitFlip_eq_eZeroPow (I : Type*) :
    MulAction.orbitRel (I → BitFlip ℕ) (I → ℕ → Bool) = eZeroPow I := by
  ext x y
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, eZeroPow_rel]
  have hcoord : ∀ i : I, TauCeti.eZero (x i) (y i) ↔ ∃ g : BitFlip ℕ, g • y i = x i := fun i ↦ by
    rw [← orbitRel_bitFlip_nat_eq_eZero, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  simp_rw [hcoord]
  refine ⟨fun ⟨g, hg⟩ i ↦ ⟨g i, congrFun hg i⟩, fun h ↦ ?_⟩
  choose g hg using h
  exact ⟨g, funext hg⟩

private lemma polishSpace_pi_cantor (I : Type*) [Countable I] : PolishSpace (I → ℕ → Bool) :=
  (Homeomorph.piCurry : (I × ℕ → Bool) ≃ₜ (I → ℕ → Bool)).symm.isClosedEmbedding.polishSpace

/-- For countable `I`, `Descriptive.eZeroPow I` is a Borel equivalence relation. -/
theorem isBorel_eZeroPow (I : Type*) [Countable I] : (eZeroPow I).IsBorel := by
  have heq : {p : (I → ℕ → Bool) × (I → ℕ → Bool) | eZeroPow I p.1 p.2} =
      ⋂ i : I, (fun p : (I → ℕ → Bool) × (I → ℕ → Bool) ↦ (p.1 i, p.2 i)) ⁻¹'
        {q : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero q.1 q.2} := by ext p; simp
  rw [Setoid.isBorel_iff, heq]
  exact MeasurableSet.iInter fun i ↦ TauCeti.measurableSet_eZero.preimage
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- For every `k : ℕ`, `Descriptive.eZeroFin k` ($E_0^k$) is a Borel equivalence relation. -/
theorem isBorel_eZeroFin (k : ℕ) : (eZeroFin k).IsBorel := isBorel_eZeroPow (Fin k)

/-- `Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) is a Borel equivalence relation. -/
theorem isBorel_eZeroNat : eZeroNat.IsBorel := isBorel_eZeroPow ℕ

/-- The graph of `Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) is analytic. -/
theorem analyticSet_eZeroNat :
    MeasureTheory.AnalyticSet {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | eZeroNat p.1 p.2} := by
  have : PolishSpace (ℕ → ℕ → Bool) := polishSpace_pi_cantor ℕ
  exact isBorel_eZeroNat.measurableSet_setOf.analyticSet

/-- Continuity of the prefix projection `Descriptive.eZeroProj k`. -/
@[fun_prop] theorem continuous_eZeroProj (k : ℕ) : Continuous (eZeroProj k) :=
  continuous_pi fun i ↦ continuous_apply i.val

/-- Measurability of the prefix projection `Descriptive.eZeroProj k`. -/
@[fun_prop] theorem measurable_eZeroProj (k : ℕ) : Measurable (eZeroProj k) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

/-- For every `k : ℕ`, `Descriptive.eZeroProj k` is a Borel homomorphism `eZeroNat → eZeroFin k`. -/
theorem isBorelHom_eZeroProj (k : ℕ) : eZeroNat.IsBorelHom (eZeroFin k) (eZeroProj k) :=
  ⟨measurable_eZeroProj k, fun _ _ h i ↦ h i.val⟩

/-- Coordinate-interleaving homeomorphism `(Fin k → ℕ → Bool) ≃ₜ (ℕ → Bool)` for `0 < k`, sending
`u` to `fun m ↦ u ⟨m % k, Nat.mod_lt m hk⟩ (m / k)` with inverse `fun z i n ↦ z (k * n + i.1)`. -/
def eZeroFinHomeomorph {k : ℕ} (hk : 0 < k) : (Fin k → ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun u m := u ⟨m % k, Nat.mod_lt m hk⟩ (m / k)
  invFun z i n := z (k * n + i.val)
  left_inv u := funext fun i ↦ funext fun n ↦ by
    have hmod : (k * n + i.val) % k = i.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (k * n + i.val) / k = n := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
    simp only [hdiv]; exact congrArg (fun j : Fin k ↦ u j n) (Fin.ext hmod)
  right_inv z := funext fun m ↦ congrArg z (Nat.div_add_mod m k)
  continuous_toFun := continuous_pi fun m ↦
    (continuous_apply (m / k)).comp (continuous_apply (⟨m % k, Nat.mod_lt m hk⟩ : Fin k))
  continuous_invFun :=
    continuous_pi fun i ↦ continuous_pi fun n ↦ continuous_apply (k * n + i.val)

lemma eZeroFinHomeomorph_def {k : ℕ} (hk : 0 < k) :
    (eZeroFinHomeomorph hk : (Fin k → ℕ → Bool) → ℕ → Bool) =
      fun u m ↦ u ⟨m % k, Nat.mod_lt m hk⟩ (m / k) := rfl

@[simp, grind =] lemma eZeroFinHomeomorph_apply {k : ℕ} (hk : 0 < k)
    (u : Fin k → ℕ → Bool) (m : ℕ) :
    eZeroFinHomeomorph hk u m = u ⟨m % k, Nat.mod_lt m hk⟩ (m / k) := rfl

@[simp, grind =] lemma eZeroFinHomeomorph_symm_apply {k : ℕ} (hk : 0 < k)
    (z : ℕ → Bool) (i : Fin k) (n : ℕ) :
    (eZeroFinHomeomorph hk).symm z i n = z (k * n + i.val) := rfl

/-- Coordinate interleaving `eZeroFinHomeomorph hk` reduces `eZeroFin k` to `TauCeti.eZero`. -/
theorem eZero_eZeroFinHomeomorph_iff {k : ℕ} (hk : 0 < k) {u v : Fin k → ℕ → Bool} :
    TauCeti.eZero (eZeroFinHomeomorph hk u) (eZeroFinHomeomorph hk v) ↔ eZeroFin k u v := by
  constructor
  · intro h i
    rw [TauCeti.eZero_iff, eventually_atTop] at h ⊢
    obtain ⟨M, hM⟩ := h
    refine ⟨M, fun n hn ↦ ?_⟩
    have hm : M ≤ k * n + i.val :=
      hn.trans ((Nat.le_mul_of_pos_left n hk).trans (Nat.le_add_right _ _))
    have hleft := congrFun (congrFun ((eZeroFinHomeomorph hk).symm_apply_apply u) i) n
    have hright := congrFun (congrFun ((eZeroFinHomeomorph hk).symm_apply_apply v) i) n
    exact hleft.symm.trans ((hM (k * n + i.val) hm).trans hright)
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i ↦ TauCeti.eZero_iff.mp (h i))
    refine TauCeti.eZero_iff.mpr (eventually_atTop.mpr ⟨k * N, fun m hm ↦ ?_⟩)
    have hdiv : N ≤ m / k := by
      simpa only [Nat.mul_div_cancel_left N hk] using Nat.div_le_div_right (c := k) hm
    simpa using hN (m / k) hdiv ⟨m % k, Nat.mod_lt m hk⟩

/-- For every `k > 0`, `Descriptive.eZeroFin k` ($E_0^k$) is Borel bireducible with `TauCeti.eZero`.
-/
theorem borelBireducible_eZeroFin_eZero {k : ℕ} (hk : 0 < k) :
    (eZeroFin k).BorelBireducible TauCeti.eZero := by
  refine Setoid.borelBireducible_iff.mpr
    ⟨Setoid.borelReducible_iff.mpr ⟨eZeroFinHomeomorph hk,
      (eZeroFinHomeomorph hk).continuous.measurable,
      fun u v ↦ (eZero_eZeroFinHomeomorph_iff hk).symm⟩,
     Setoid.borelReducible_iff.mpr ⟨(eZeroFinHomeomorph hk).symm,
      (eZeroFinHomeomorph hk).symm.continuous.measurable, fun x y ↦ ?_⟩⟩
  have h := eZero_eZeroFinHomeomorph_iff hk
    (u := (eZeroFinHomeomorph hk).symm x) (v := (eZeroFinHomeomorph hk).symm y)
  rwa [(eZeroFinHomeomorph hk).apply_symm_apply x, (eZeroFinHomeomorph hk).apply_symm_apply y] at h

/-- `TauCeti.eZero` is Borel reducible to `Descriptive.eZeroNat` via `z ↦ fun _ ↦ z`. -/
theorem borelReducible_eZero_eZeroNat : TauCeti.eZero.BorelReducible eZeroNat :=
  Setoid.borelReducible_iff.mpr ⟨fun z _ ↦ z, (continuous_pi fun _ ↦ continuous_id).measurable,
    fun _ _ ↦ ⟨fun h _ ↦ h, fun h ↦ h 0⟩⟩

/-- For every `k : ℕ`, `Descriptive.eZeroFin k` is Borel reducible to `Descriptive.eZeroNat`. -/
theorem borelReducible_eZeroFin_eZeroNat (k : ℕ) : (eZeroFin k).BorelReducible eZeroNat := by
  let pad : (Fin k → ℕ → Bool) → (ℕ → ℕ → Bool) :=
    fun u m ↦ if h : m < k then u ⟨m, h⟩ else fun _ ↦ false
  have hcont : Continuous pad := continuous_pi fun m ↦ by
    dsimp [pad]; split_ifs with h
    · exact continuous_apply (⟨m, h⟩ : Fin k)
    · exact continuous_const
  refine Setoid.borelReducible_iff.mpr ⟨pad, hcont.measurable, fun u v ↦ ⟨fun h m ↦ ?_, fun h i ↦
    by simpa [pad, i.isLt] using h i.val⟩⟩
  dsimp [pad]; split_ifs with hm
  · exact h ⟨m, hm⟩
  · exact TauCeti.eZero.refl _

private def splitPiHomeomorph (α : Type*) [TopologicalSpace α] (k : ℕ) :
    ((Fin k → α) × (ℕ → α)) ≃ₜ (ℕ → α) where
  toFun p m := if h : m < k then p.1 ⟨m, h⟩ else p.2 (m - k)
  invFun x := (fun i ↦ x i.val, fun n ↦ x (k + n))
  left_inv := fun ⟨a, b⟩ ↦ Prod.ext (funext fun i ↦ dite_eq_left i.isLt) (funext fun n ↦ by
    dsimp; rw [dite_eq_right (by omega)]; exact congrArg b (by omega))
  right_inv x := funext fun m ↦ by dsimp; split_ifs with hm <;> [rfl; exact congrArg x (by omega)]
  continuous_toFun := continuous_pi fun m ↦ by
    split_ifs with hm
    · exact (continuous_apply (⟨m, hm⟩ : Fin k)).comp continuous_fst
    · exact (continuous_apply (m - k)).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply i.val).prodMk
      (continuous_pi fun n ↦ continuous_apply (k + n))

private lemma splitPiHomeomorph_apply_lt {α : Type*} [TopologicalSpace α] {k m : ℕ} (hm : m < k)
    (a : Fin k → α) (b : ℕ → α) : splitPiHomeomorph α k (a, b) m = a ⟨m, hm⟩ := dite_eq_left hm

private lemma splitPiHomeomorph_apply_add {α : Type*} [TopologicalSpace α] (k n : ℕ)
    (a : Fin k → α) (b : ℕ → α) : splitPiHomeomorph α k (a, b) (k + n) = b n := by
  change (if h : k + n < k then a ⟨k + n, h⟩ else b (k + n - k)) = b n
  rw [dite_eq_right (by omega)]; exact congrArg b (by omega)

private lemma smul_splitPiHomeomorph (k : ℕ) (g_lt : Fin k → BitFlip ℕ) (h : ℕ → BitFlip ℕ)
    (a : Fin k → ℕ → Bool) (b : ℕ → ℕ → Bool) :
    splitPiHomeomorph (BitFlip ℕ) k (g_lt, h) • splitPiHomeomorph (ℕ → Bool) k (a, b) =
      splitPiHomeomorph (ℕ → Bool) k (g_lt • a, h • b) := by
  ext m n
  change (splitPiHomeomorph (BitFlip ℕ) k (g_lt, h) m •
    splitPiHomeomorph (ℕ → Bool) k (a, b) m) n =
    splitPiHomeomorph (ℕ → Bool) k (g_lt • a, h • b) m n
  by_cases hm : m < k
  · simp [splitPiHomeomorph_apply_lt hm]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm)
    simp [splitPiHomeomorph_apply_add]

private lemma exists_cylinder_stabilization_of_continuousOn
    {r : (ℕ → ℕ → Bool) → (ℕ → Bool)}
    (hr_rel : ∀ x y, eZeroNat x y ↔ TauCeti.eZero (r x) (r y))
    {C : Set (ℕ → ℕ → Bool)} (hC_Gδ : IsGδ C) (hC_res : C ∈ residual (ℕ → ℕ → Bool))
    (hr_cont : ContinuousOn r C) :
    ∃ (N k : ℕ) (g₀_lt : Fin k → BitFlip ℕ) (a : Fin k → ℕ → Bool),
      {b | splitPiHomeomorph (ℕ → Bool) k (a, b) ∈ C} ∈ residual (ℕ → ℕ → Bool) ∧
      {b | splitPiHomeomorph (ℕ → Bool) k (g₀_lt • a, b) ∈ C} ∈ residual (ℕ → ℕ → Bool) ∧
      ∀ (b : ℕ → ℕ → Bool) (h : ℕ → BitFlip ℕ),
        splitPiHomeomorph (ℕ → Bool) k (a, b) ∈ C →
        splitPiHomeomorph (ℕ → Bool) k (g₀_lt • a, h • b) ∈ C →
        ∀ j ≥ N, r (splitPiHomeomorph (ℕ → Bool) k (a, b)) j =
          r (splitPiHomeomorph (ℕ → Bool) k (g₀_lt • a, h • b)) j := by
  let X := ℕ → ℕ → Bool
  let G := ℕ → BitFlip ℕ
  borelize G
  have : PolishSpace X := polishSpace_pi_cantor ℕ
  have : ∀ k : ℕ, PolishSpace (Fin k → ℕ → Bool) := fun k ↦ polishSpace_pi_cantor (Fin k)
  let Z₀ : Set (X × G) := {p : X × G | p.1 ∈ C ∧ p.2 • p.1 ∈ C}
  have hact_cont : Continuous (fun p : X × G ↦ p.2 • p.1) := continuous_snd.smul continuous_fst
  have hZ₀_Gδ : IsGδ Z₀ := (hC_Gδ.preimage continuous_fst).inter (hC_Gδ.preimage hact_cont)
  have : PolishSpace Z₀ := hZ₀_Gδ.polishSpace
  have hZ₀_res : Z₀ ∈ residual (X × G) := by
    rw [← hZ₀_Gδ.measurableSet.baireMeasurableSet.eventually_eventually_right_iff_mem_residual]
    exact Eventually.of_forall fun g ↦ inter_mem hC_res
      (tendsto_residual_of_isOpenMap (continuous_const_smul g) (isOpenMap_smul g) hC_res)
  have : Nonempty Z₀ := (dense_of_mem_residual hZ₀_res).nonempty.to_subtype
  let F : ℕ → Set Z₀ := fun N ↦ {p : Z₀ | ∀ j ≥ N, r p.val.1 j = r (p.val.2 • p.val.1) j}
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := fun N ↦ by
    have hc₁ : Continuous (fun p : Z₀ ↦ r p.val.1) :=
      hr_cont.comp_continuous (continuous_fst.comp continuous_subtypeVal) fun p ↦ p.property.1
    have hc₂ : Continuous (fun p : Z₀ ↦ r (p.val.2 • p.val.1)) :=
      hr_cont.comp_continuous (hact_cont.comp continuous_subtypeVal) fun p ↦ p.property.2
    have heq : F N = ⋂ (j : ℕ) (_ : N ≤ j), {p : Z₀ | r p.val.1 j = r (p.val.2 • p.val.1) j} := by
      ext p; simp [F]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp hc₁) ((continuous_apply j).comp hc₂)
  have hF_cover : (⋃ N : ℕ, F N) = univ := by
    ext p; simp only [mem_iUnion, mem_univ, iff_true, F]
    have horb : (MulAction.orbitRel G X) (p.val.2 • p.val.1) p.val.1 :=
        MulAction.mem_orbit p.val.1 p.val.2
    rw [orbitRel_pi_bitFlip_eq_eZeroPow] at horb
    exact eventually_atTop.mp
      (TauCeti.eZero_iff.mp ((hr_rel p.val.1 (p.val.2 • p.val.1)).mp ((eZeroPow ℕ).symm horb)))
  have hex_int : ∃ N : ℕ, (interior (F N)).Nonempty := by
    by_contra! hemp
    have hd : Dense (⋂ N : ℕ, (F N)ᶜ) := BaireSpace.baire_property (fun N ↦ (F N)ᶜ)
      (fun N ↦ (hF_closed N).isOpen_compl)
      (fun N ↦ by rw [dense_iff_closure_eq, closure_compl, hemp N, compl_empty])
    obtain ⟨p, hp⟩ := hd.nonempty
    exact (by rwa [← compl_iUnion, hF_cover, compl_univ] at hp : p ∈ (∅ : Set Z₀))
  obtain ⟨N, p₀, hp₀⟩ := hex_int
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F N))
  have hp₀O : p₀.val ∈ O := by change p₀ ∈ Subtype.val ⁻¹' O; rw [hO_eq]; exact hp₀
  obtain ⟨U_X, U_G, hUX_open, hUG_open, hx₀U, hg₀U, hprodO⟩ :=
    isOpen_prod_iff.mp hO_open p₀.val.1 p₀.val.2 hp₀O
  obtain ⟨I_X, V_coord, hVX, hVX_sub⟩ := isOpen_pi_iff.mp hUX_open p₀.val.1 hx₀U
  obtain ⟨I_G, W_coord, hWG, hWG_sub⟩ := isOpen_pi_iff.mp hUG_open p₀.val.2 hg₀U
  let k : ℕ := (I_X ∪ I_G).sup id + 1
  have hk_IX : ∀ m ∈ I_X, m < k := fun m hm ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left I_G hm))
  have hk_IG : ∀ m ∈ I_G, m < k := fun m hm ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right I_X hm))
  let eX := splitPiHomeomorph (ℕ → Bool) k
  let eG := splitPiHomeomorph (BitFlip ℕ) k
  let g₀_lt : Fin k → BitFlip ℕ := fun i ↦ p₀.val.2 i.val
  let V_lt : Set (Fin k → ℕ → Bool) := {a | ∀ i : Fin k, i.val ∈ I_X → a i ∈ V_coord i.val}
  have hV_lt_open : IsOpen V_lt := by
    have heq : V_lt = ⋂ (i : Fin k) (_ : i.val ∈ I_X), (fun a : Fin k → ℕ → Bool ↦ a i) ⁻¹'
        V_coord i.val := by ext a; simp [V_lt]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun hi ↦
      (hVX i.val hi).1.preimage (continuous_apply i)
  have hsec_res : {a : Fin k → ℕ → Bool | {b : X | eX (a, b) ∈ C} ∈ residual X} ∈
      residual (Fin k → ℕ → Bool) :=
    TauCeti.eventually_eventually_left_of_mem_residual
      (tendsto_residual_of_isOpenMap eX.continuous eX.isOpenMap hC_res)
  obtain ⟨a, haV, ha_res, ha'_res⟩ :=
    (dense_of_mem_residual (inter_mem hsec_res (tendsto_residual_of_isOpenMap
      (continuous_const_smul g₀_lt) (isOpenMap_smul g₀_lt) hsec_res))).inter_open_nonempty
      V_lt hV_lt_open ⟨fun i ↦ p₀.val.1 i.val, fun i hi ↦ (hVX i.val hi).2⟩
  refine ⟨N, k, g₀_lt, a, ha_res, ha'_res, fun b h hbC hgbC j hj ↦ ?_⟩
  have hact := smul_splitPiHomeomorph k g₀_lt h a b
  have hxU : eX (a, b) ∈ U_X := hVX_sub fun m hm ↦ by
    rw [splitPiHomeomorph_apply_lt (hk_IX m hm)]; exact haV ⟨m, hk_IX m hm⟩ hm
  have hgU : eG (g₀_lt, h) ∈ U_G := hWG_sub fun m hm ↦ by
    rw [splitPiHomeomorph_apply_lt (hk_IG m hm)]; exact (hWG m hm).2
  have hmem : (⟨(eX (a, b), eG (g₀_lt, h)), hbC, hact.symm ▸ hgbC⟩ : Z₀) ∈ Subtype.val ⁻¹' O :=
    hprodO ⟨hxU, hgU⟩
  rw [hO_eq] at hmem
  simpa only [eG, eX, hact] using interior_subset hmem j hj

/-- **Hjorth–Kechris irreducibility of $E_0^{\mathbb{N}}$ to $E_0$.** The countable infinite power
`Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) is not Borel reducible to `TauCeti.eZero` ($E_0$). -/
theorem not_borelReducible_eZeroNat_eZero : ¬ eZeroNat.BorelReducible TauCeti.eZero := by
  intro hred
  obtain ⟨r, hr_meas, hr_rel⟩ := Setoid.borelReducible_iff.mp hred
  let X := ℕ → ℕ → Bool
  have : PolishSpace X := polishSpace_pi_cantor ℕ
  obtain ⟨C, hC_Gδ, hC_res, hr_cont⟩ := hr_meas.exists_isGδ_mem_residual_continuousOn
  obtain ⟨N, k, g₀_lt, a, ha_res, ha'_res, hstab⟩ :=
    exists_cylinder_stabilization_of_continuousOn hr_rel hC_Gδ hC_res hr_cont
  let eX := splitPiHomeomorph (ℕ → Bool) k
  let a' : Fin k → ℕ → Bool := g₀_lt • a
  let C_base : Set X := {b : X | eX (a, b) ∈ C} ∩ {b : X | eX (a', b) ∈ C}
  have hslice_meas : ∀ u : Fin k → ℕ → Bool, MeasurableSet {b : X | eX (u, b) ∈ C} := fun u ↦
    hC_Gδ.measurableSet.preimage
      (eX.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hC_base_meas : MeasurableSet C_base := (hslice_meas a).inter (hslice_meas a')
  have hC_base_res : C_base ∈ residual X := inter_mem ha_res ha'_res
  let H := finSuppBitFlip ℕ ℕ
  let C_inv : Set X := ⋂ γ : H, (γ • ·) ⁻¹' C_base
  have hC_inv_meas : MeasurableSet C_inv :=
    MeasurableSet.iInter fun γ ↦ hC_base_meas.preimage (continuous_const_smul γ).measurable
  have hC_inv_res : C_inv ∈ residual X :=
    countable_iInter_mem.mpr fun γ ↦ tendsto_residual_of_isOpenMap
      (continuous_const_smul γ) (isOpenMap_smul γ) hC_base_res
  have hC_inv_sub : C_inv ⊆ C_base := fun b hb ↦ by simpa using mem_iInter.mp hb (1 : H)
  have hC_inv_smul : ∀ {b : X}, b ∈ C_inv → ∀ δ : H, δ • b ∈ C_inv := fun hb δ ↦
    mem_iInter.mpr fun γ ↦ by simpa [mul_smul] using mem_iInter.mp hb (γ * δ)
  have hinv_coord : ∀ {b : X}, b ∈ C_inv → ∀ δ : H, ∀ j ≥ N,
      r (eX (a', δ • b)) j = r (eX (a', b)) j := fun {b} hb δ j hj ↦ by
    have hb_base := hC_inv_sub hb
    have hδb_base := hC_inv_sub (hC_inv_smul hb δ)
    have h₁ : r (eX (a, b)) j = r (eX (a', b)) j := by
      simpa [eX, a'] using hstab b 1 hb_base.1 (by simpa [a'] using hb_base.2) j hj
    exact (hstab b δ.val hb_base.1 hδb_base.2 j hj).symm.trans h₁
  have hconst : ∀ j : ℕ, N ≤ j → ∃ c : Bool,
      {b : X | b ∈ C_inv ∧ r (eX (a', b)) j = c} ∈ residual X := fun j hj ↦ by
    let B : Set X := {b : X | b ∈ C_inv ∧ r (eX (a', b)) j = true}
    have hB_meas : MeasurableSet B := hC_inv_meas.inter <|
      (measurableSet_singleton true).preimage <|
        (measurable_pi_apply j).comp <|
          hr_meas.comp (eX.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hB_inv : Quotient.mk (MulAction.orbitRel H X) ⁻¹'
        (Quotient.mk (MulAction.orbitRel H X) '' B) = B := by
      refine Subset.antisymm (fun b' ⟨b, hbB, hrel⟩ ↦ ?_) (subset_preimage_image _ _)
      obtain ⟨δ, rfl⟩ := Quotient.exact hrel.symm
      exact ⟨hC_inv_smul hbB.1 δ, (hinv_coord hbB.1 δ j hj).trans hbB.2⟩
    rcases MulAction.isMeagre_or_mem_residual_of_orbitRel_invariant
        hB_meas.baireMeasurableSet hB_inv with hmeag | hres
    · refine ⟨false, mem_of_superset (inter_mem hC_inv_res hmeag) fun b ⟨hbC, hbnot⟩ ↦ ⟨hbC, ?_⟩⟩
      cases hval : r (eX (a', b)) j
      · rfl
      · exact False.elim (hbnot ⟨hbC, hval⟩)
    · exact ⟨true, hres⟩
  choose! c hc using hconst
  let M : Set X := C_inv ∩ ⋂ (j : ℕ) (_ : N ≤ j), {b : X | b ∈ C_inv ∧ r (eX (a', b)) j = c j}
  have hM_res : M ∈ residual X :=
    inter_mem hC_inv_res (countable_iInter_mem.mpr fun j ↦ countable_iInter_mem.mpr (hc j))
  let e1 := splitPiHomeomorph (ℕ → Bool) 1
  let φ : (ℕ → Bool) ≃ₜ (Fin 1 → ℕ → Bool) := (Homeomorph.funUnique (Fin 1) (ℕ → Bool)).symm
  let ψ : ((ℕ → Bool) × X) ≃ₜ X := (φ.prodCongr (.refl X)).trans e1
  have hM1 : ψ ⁻¹' M ∈ residual ((ℕ → Bool) × X) :=
    tendsto_residual_of_isOpenMap ψ.continuous ψ.isOpenMap hM_res
  obtain ⟨t₀, ht₀⟩ :=
    (dense_of_mem_residual (TauCeti.eventually_eventually_right_of_mem_residual hM1)).nonempty
  obtain ⟨u₁, hu₁⟩ := (dense_of_mem_residual ht₀).nonempty
  have hsub : {u : ℕ → Bool | ψ (u, t₀) ∈ M} ⊆ {u₂ : ℕ → Bool | TauCeti.eZero u₁ u₂} :=
    fun u₂ hu₂ ↦ by
      have heZ : TauCeti.eZero (r (eX (a', ψ (u₁, t₀)))) (r (eX (a', ψ (u₂, t₀)))) :=
        TauCeti.eZero_iff.mpr <| eventually_atTop.mpr ⟨N, fun j hj ↦
          (mem_iInter₂.mp hu₁.2 j hj).2.trans (mem_iInter₂.mp hu₂.2 j hj).2.symm⟩
      have hk0 := ((hr_rel _ _).mpr heZ) (k + 0)
      rw [splitPiHomeomorph_apply_add k 0, splitPiHomeomorph_apply_add k 0] at hk0
      have hb0 : ∀ u : ℕ → Bool, ψ (u, t₀) 0 = u := fun u ↦ by
        simpa [ψ, e1, φ] using splitPiHomeomorph_apply_lt (k := 1) (m := 0) (by omega) (φ u) t₀
      rwa [hb0 u₁, hb0 u₂] at hk0
  exact not_isMeagre_of_mem_residual ht₀ ((TauCeti.countable_setOf_eZero u₁).isMeagre.mono hsub)

/-- For every `k : ℕ`, `eZeroNat` ($E_0^{\mathbb{N}}$) is not Borel reducible to `eZeroFin k`. -/
theorem not_borelReducible_eZeroNat_eZeroFin (k : ℕ) :
    ¬ eZeroNat.BorelReducible (eZeroFin k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro h0
    have hsmooth0 : (eZeroFin 0).IsSmooth := Setoid.isSmooth_iff.mpr ⟨fun _ _ ↦ false,
      measurable_const, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ i ↦ i.elim0⟩⟩
    exact TauCeti.not_isSmooth_eZero ((borelReducible_eZero_eZeroNat.trans h0).isSmooth hsmooth0)
  · exact fun hk_red ↦ not_borelReducible_eZeroNat_eZero
      (hk_red.trans (Setoid.borelBireducible_iff.mp (borelBireducible_eZeroFin_eZero hk)).1)

/-- `TauCeti.eZero` ($E_0$) is strictly Borel reducible to `Descriptive.eZeroNat`. -/
theorem borelStrictlyReducible_eZero_eZeroNat : TauCeti.eZero.BorelStrictlyReducible eZeroNat :=
  ⟨borelReducible_eZero_eZeroNat, not_borelReducible_eZeroNat_eZero⟩

/-- For every `k : ℕ`, `eZeroFin k` ($E_0^k$) is strictly Borel reducible to `eZeroNat`. -/
theorem borelStrictlyReducible_eZeroFin_eZeroNat (k : ℕ) :
    (eZeroFin k).BorelStrictlyReducible eZeroNat :=
  ⟨borelReducible_eZeroFin_eZeroNat k, not_borelReducible_eZeroNat_eZeroFin k⟩

end EZeroPowers
end Descriptive
