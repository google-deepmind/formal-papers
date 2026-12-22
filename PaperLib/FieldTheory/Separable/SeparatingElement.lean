module

public import PaperLib.FieldTheory.Separable.MacLane

import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.FieldTheory.Separable.TranscendenceDegreeOne
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Separating Elements in Transcendence Degree One

This module formalizes separating elements (separating parameters) of field extensions `F / k`:
elements `x : F` that are transcendental over `k` and over whose simple subfield `k⟮x⟯` the
ambient field `F` is separable algebraic. We identify separating elements with singleton
separating transcendence bases, deduce separable generation, geometric reducedness, transcendental
separability, transcendence degree one, reduced and domain base-change theorems, and finite
dimensionality over `k⟮x⟯` for finitely generated extensions. In transcendence degree one under
`Algebra.EssFiniteType k F`, we establish the equivalence of the existence of a separating element
with separable generation, transcendental separability, and geometric reducedness (automatic over a
perfect base field), together with the purely inseparable obstruction from elements outside `k`
having a `q ^ n`-th power in `k`.

## Main declarations

* `Algebra.IsSeparatingElement`: predicate that `x : F` is transcendental over `k` and `F` is
  separable over `k⟮x⟯`.
* `Algebra.isSeparatingElement_def`, `Algebra.isSeparatingElement_iff`,
  `Algebra.IsSeparatingElement.transcendental`, `Algebra.IsSeparatingElement.isSeparable_adjoin`,
  `Algebra.IsSeparatingElement.isAlgebraic_adjoin`, `AlgEquiv.isSeparatingElement_apply`,
  `AlgEquiv.isSeparatingElement_iff`: foundational API and invariance under `k`-algebra
  equivalences.
* `Algebra.isSeparatingElement_iff_isSeparatingTranscendenceBasis_singleton`,
  `Algebra.IsSeparatingElement.isSeparablyGenerated`,
  `Algebra.IsSeparatingElement.isGeometricallyReduced`,
  `Algebra.IsSeparatingElement.isTranscendentalSeparable`,
  `Algebra.IsSeparatingElement.trdeg_eq_one`,
  `Algebra.IsSeparatingElement.isReduced_tensorProduct`,
  `Algebra.IsSeparatingElement.isDomain_tensorProduct`: singleton separating transcendence basis
  characterization, permanence to separable generation and geometric reducedness, transcendence
  degree one, and reduced/domain tensor-product consequences.
* `Algebra.IsSeparatingElement.finiteDimensional_adjoin`,
  `Algebra.exists_isSeparatingElement_iff_isGeometricallyReduced`,
  `Algebra.exists_isSeparatingElement_iff_isSeparablyGenerated`,
  `Algebra.exists_isSeparatingElement_iff_isTranscendentalSeparable`,
  `Algebra.exists_isSeparatingElement_tfae`,
  `Algebra.exists_isSeparatingElement_of_perfectField`: finiteness over `k⟮x⟯` and equivalences
  for the existence of separating elements in finitely generated extensions of transcendence
  degree one.
* `Algebra.not_isSeparatingElement_of_pow_mem`,
  `Algebra.not_exists_isSeparatingElement_of_pow_mem`: purely inseparable obstruction to separating
  elements from elements outside `(algebraMap k F).range` with a `q ^ n`-th power in
  `(algebraMap k F).range`.
* `RatFunc.isSeparatingElement_X`, `RatFunc.isSeparatingElement_X_sub_inv`,
  `RatFunc.not_isSeparatingElement_C`,
  `RatFunc.not_exists_isSeparatingElement_adjoinPthRoots_ratFunc_zmod_two`: concrete `[Nontrivial]`
  positive and negative witnesses at both the element and extension levels.
-/

@[expose] public section

open scoped TensorProduct IntermediateField Polynomial

/-! ### Separating elements and invariance under algebra equivalences -/

section SeparatingElement

/-- An element `x` of a field extension `F / k` is a *separating element* if `x` is transcendental
over `k` and `F` is separable algebraic over the simple intermediate field `k⟮x⟯`. -/
def Algebra.IsSeparatingElement (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]
    (x : F) : Prop :=
  Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

/-- Definitional formula for `Algebra.IsSeparatingElement`. -/
theorem Algebra.isSeparatingElement_def (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]
    (x : F) :
    Algebra.IsSeparatingElement k x = (Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F) :=
  rfl

/-- An element `x : F` is a separating element of `F / k` if and only if `x` is transcendental
over `k` and `F` is separable over `k⟮x⟯`. -/
@[simp, grind =]
theorem Algebra.isSeparatingElement_iff {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F} :
    Algebra.IsSeparatingElement k x ↔ Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F :=
  Iff.rfl

/-- Every separating element of `F / k` is transcendental over `k`. -/
theorem Algebra.IsSeparatingElement.transcendental {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Algebra.IsSeparatingElement k x) : Transcendental k x :=
  hx.1

/-- If `x` is a separating element of `F / k`, then `F` is separable over `k⟮x⟯`. -/
theorem Algebra.IsSeparatingElement.isSeparable_adjoin {k F : Type*} [Field k] [Field F]
    [Algebra k F] {x : F} (hx : Algebra.IsSeparatingElement k x) : Algebra.IsSeparable k⟮x⟯ F :=
  hx.2

/-- If `x` is a separating element of `F / k`, then `F` is algebraic over `k⟮x⟯`. -/
theorem Algebra.IsSeparatingElement.isAlgebraic_adjoin {k F : Type*} [Field k] [Field F]
    [Algebra k F] {x : F} (hx : Algebra.IsSeparatingElement k x) :
    Algebra.IsAlgebraic k⟮x⟯ F := by
  have := hx.isSeparable_adjoin
  exact Algebra.IsSeparable.isAlgebraic k⟮x⟯ F

/-- A `k`-algebra equivalence of fields carries separating elements to separating elements. -/
theorem AlgEquiv.isSeparatingElement_apply {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') {x : F}
    (hx : Algebra.IsSeparatingElement k x) :
    Algebra.IsSeparatingElement k (e x) := by
  have := hx.isSeparable_adjoin
  exact ⟨(isAlgebraic_algHom_iff e.toAlgHom e.injective).not.mpr hx.transcendental,
    IntermediateField.isSeparable_adjoin_simple_map e⟩

/-- A `k`-algebra equivalence of fields preserves and reflects separating elements. -/
theorem AlgEquiv.isSeparatingElement_iff {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') {x : F} :
    Algebra.IsSeparatingElement k (e x) ↔ Algebra.IsSeparatingElement k x :=
  ⟨fun h ↦ by simpa using e.symm.isSeparatingElement_apply h, e.isSeparatingElement_apply⟩

end SeparatingElement

/-! ### Consequences of a separating element -/

section Consequences

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- An element `x : F` is a separating element of `F / k` if and only if `{x}` is a separating
transcendence basis of `F / k`. -/
theorem Algebra.isSeparatingElement_iff_isSeparatingTranscendenceBasis_singleton {x : F} :
    Algebra.IsSeparatingElement k x ↔ Algebra.IsSeparatingTranscendenceBasis k ({x} : Set F) := by
  rw [Algebra.isSeparatingElement_iff, Algebra.isSeparatingTranscendenceBasis_iff]
  refine ⟨fun ⟨htr, hsep⟩ ↦ ⟨?_, hsep⟩,
    fun ⟨htb, hsep⟩ ↦ ⟨htb.1.transcendental ⟨x, rfl⟩, hsep⟩⟩
  have : Algebra.IsSeparable k⟮x⟯ F := hsep
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨(algebraicIndependent_singleton_iff ⟨x, rfl⟩).mpr htr, ?_⟩
  rw [Subtype.range_val, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  exact Algebra.IsSeparable.isAlgebraic k⟮x⟯ F

/-- Any field extension `F / k` admitting a separating element is separably generated. -/
theorem Algebra.IsSeparatingElement.isSeparablyGenerated {x : F}
    (hx : Algebra.IsSeparatingElement k x) :
    Algebra.IsSeparablyGenerated k F :=
  (Algebra.isSeparablyGenerated_iff_exists_isSeparatingTranscendenceBasis k F).mpr
    ⟨{x}, Algebra.isSeparatingElement_iff_isSeparatingTranscendenceBasis_singleton.mp hx⟩

/-- Any field extension `F / k` admitting a separating element is geometrically reduced over `k`. -/
theorem Algebra.IsSeparatingElement.isGeometricallyReduced {x : F}
    (hx : Algebra.IsSeparatingElement k x) :
    Algebra.IsGeometricallyReduced k F := by
  have := hx.isSeparable_adjoin
  exact TauCeti.isGeometricallyReduced_of_separating hx.transcendental

/-- Any field extension `F / k` admitting a separating element is transcendentally separable. -/
theorem Algebra.IsSeparatingElement.isTranscendentalSeparable {x : F}
    (hx : Algebra.IsSeparatingElement k x) :
    Algebra.IsTranscendentalSeparable k F :=
  (Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k F).mpr hx.isGeometricallyReduced

/-- Any field extension `F / k` admitting a separating element has transcendence degree one. -/
theorem Algebra.IsSeparatingElement.trdeg_eq_one {x : F}
    (hx : Algebra.IsSeparatingElement k x) :
    Algebra.trdeg k F = 1 := by
  have htb := (Algebra.isSeparatingTranscendenceBasis_iff.mp
    (Algebra.isSeparatingElement_iff_isSeparatingTranscendenceBasis_singleton.mp hx)).1
  simpa using htb.cardinalMk_eq_trdeg.symm

/-- If `F / k` admits a separating element, then `F ⊗[k] A` is reduced for every reduced
commutative `k`-algebra `A`. -/
theorem Algebra.IsSeparatingElement.isReduced_tensorProduct {x : F}
    (hx : Algebra.IsSeparatingElement k x) (A : Type*) [CommRing A] [IsReduced A] [Algebra k A] :
    IsReduced (F ⊗[k] A) := by
  have := hx.isSeparable_adjoin
  exact TauCeti.isReduced_tensorProduct_of_separating hx.transcendental A

/-- If `F / k` admits a separating element and `k` is integrally closed in `F`, then `F ⊗[k] A` is
an integral domain for every commutative `k`-algebra domain `A`. -/
theorem Algebra.IsSeparatingElement.isDomain_tensorProduct {x : F}
    (hx : Algebra.IsSeparatingElement k x) (hex : IsIntegrallyClosedIn k F) (A : Type*)
    [CommRing A] [IsDomain A] [Algebra k A] :
    IsDomain (F ⊗[k] A) := by
  have := hx.isGeometricallyReduced
  exact TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hex A

end Consequences

/-! ### Existence of separating elements in transcendence degree one -/

section TranscendenceDegreeOne

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]

/-- In a finitely generated field extension `F / k`, `F` is finite-dimensional over `k⟮x⟯` for
every separating element `x : F`. -/
theorem Algebra.IsSeparatingElement.finiteDimensional_adjoin {x : F}
    (hx : Algebra.IsSeparatingElement k x) :
    FiniteDimensional k⟮x⟯ F := by
  have := hx.isAlgebraic_adjoin
  have : Algebra.EssFiniteType k⟮x⟯ F := Algebra.EssFiniteType.of_comp k k⟮x⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- A finitely generated field extension `F / k` of transcendence degree one admits a separating
element if and only if `F` is geometrically reduced over `k`. -/
theorem Algebra.exists_isSeparatingElement_iff_isGeometricallyReduced
    (htr : Algebra.trdeg k F = 1) :
    (∃ x : F, Algebra.IsSeparatingElement k x) ↔ Algebra.IsGeometricallyReduced k F :=
  ⟨fun ⟨_, hx⟩ ↦ hx.isGeometricallyReduced, fun _ ↦ by
    simpa only [Algebra.isSeparatingElement_iff] using
      TauCeti.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced htr⟩

/-- A finitely generated field extension `F / k` of transcendence degree one admits a separating
element if and only if `F / k` is separably generated. -/
theorem Algebra.exists_isSeparatingElement_iff_isSeparablyGenerated
    (htr : Algebra.trdeg k F = 1) :
    (∃ x : F, Algebra.IsSeparatingElement k x) ↔ Algebra.IsSeparablyGenerated k F := by
  rw [Algebra.exists_isSeparatingElement_iff_isGeometricallyReduced htr,
    Algebra.isSeparablyGenerated_iff_isGeometricallyReduced]

/-- A finitely generated field extension `F / k` of transcendence degree one admits a separating
element if and only if `F / k` is transcendentally separable. -/
theorem Algebra.exists_isSeparatingElement_iff_isTranscendentalSeparable
    (htr : Algebra.trdeg k F = 1) :
    (∃ x : F, Algebra.IsSeparatingElement k x) ↔ Algebra.IsTranscendentalSeparable k F := by
  rw [Algebra.exists_isSeparatingElement_iff_isGeometricallyReduced htr,
    Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced]

/-- For a finitely generated field extension `F / k` of transcendence degree one, the following
four conditions are equivalent:
1. `F / k` admits a separating element;
2. `F / k` is separably generated;
3. `F / k` is transcendentally separable;
4. `F` is geometrically reduced over `k`. -/
theorem Algebra.exists_isSeparatingElement_tfae (htr : Algebra.trdeg k F = 1) :
    List.TFAE
      [∃ x : F, Algebra.IsSeparatingElement k x,
        Algebra.IsSeparablyGenerated k F,
        Algebra.IsTranscendentalSeparable k F,
        Algebra.IsGeometricallyReduced k F] := by
  tfae_have 1 ↔ 4 := Algebra.exists_isSeparatingElement_iff_isGeometricallyReduced htr
  tfae_have 2 ↔ 4 := Algebra.isSeparablyGenerated_iff_isGeometricallyReduced k F
  tfae_have 3 ↔ 4 := Algebra.isTranscendentalSeparable_iff_isGeometricallyReduced k F
  tfae_finish

/-- Every finitely generated field extension `F / k` of transcendence degree one over a perfect
field `k` admits a separating element. -/
theorem Algebra.exists_isSeparatingElement_of_perfectField [PerfectField k]
    (htr : Algebra.trdeg k F = 1) :
    ∃ x : F, Algebra.IsSeparatingElement k x := by
  simpa only [Algebra.isSeparatingElement_iff] using
    TauCeti.exists_transcendental_and_isSeparable_adjoin_of_perfectField htr

end TranscendenceDegreeOne

/-! ### Purely inseparable obstruction -/

section Obstruction

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- If `k` has exponential characteristic `q` and `F` contains an element `α` outside
`(algebraMap k F).range` with `α ^ q ^ n ∈ (algebraMap k F).range` for some `n : ℕ`, then `x` is
not a separating element of `F / k`. -/
theorem Algebra.not_isSeparatingElement_of_pow_mem (q : ℕ) [ExpChar k q] {α : F}
    (hα : α ∉ (algebraMap k F).range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k F).range)
    (x : F) :
    ¬ Algebra.IsSeparatingElement k x :=
  fun hx ↦
    TauCeti.not_isSeparable_adjoin_of_pow_mem q hα hn hx.transcendental hx.isSeparable_adjoin

/-- If `k` has exponential characteristic `q` and `F` contains an element `α` outside
`(algebraMap k F).range` with `α ^ q ^ n ∈ (algebraMap k F).range` for some `n : ℕ`, then `F / k`
admits no separating element. -/
theorem Algebra.not_exists_isSeparatingElement_of_pow_mem (q : ℕ) [ExpChar k q] {α : F}
    (hα : α ∉ (algebraMap k F).range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k F).range) :
    ¬ ∃ x : F, Algebra.IsSeparatingElement k x :=
  fun ⟨x, hx⟩ ↦ Algebra.not_isSeparatingElement_of_pow_mem q hα hn x hx

end Obstruction

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma essFiniteType_of_adjoin_simple_eq_top {K E : Type*} [Field K] [Field E]
    [Algebra K E] {y : E} (hy : K⟮y⟯ = ⊤) : Algebra.EssFiniteType K E := by
  have htop_fg : IntermediateField.FG (⊤ : IntermediateField K E) :=
    hy ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_singleton y)
  have : Algebra.EssFiniteType K (⊤ : IntermediateField K E) :=
    IntermediateField.essFiniteType_iff.mpr htop_fg
  exact Algebra.EssFiniteType.of_surjective IntermediateField.topEquiv.toAlgHom
    IntermediateField.topEquiv.surjective

/-- In the rational function field `RatFunc k` over any field `k`, the indeterminate `RatFunc.X`
is a separating element over `k`. -/
theorem RatFunc.isSeparatingElement_X (k : Type*) [Field k] :
    Algebra.IsSeparatingElement k (RatFunc.X : RatFunc k) :=
  Algebra.isSeparatingElement_iff_isSeparatingTranscendenceBasis_singleton.mpr
    (RatFunc.isSeparatingTranscendenceBasis_singleton_X k)

/-- In the rational function field `RatFunc k` over any field `k` (in arbitrary characteristic),
the nonconstant rational function `RatFunc.X - RatFunc.X⁻¹` is a separating element over `k`. -/
theorem RatFunc.isSeparatingElement_X_sub_inv (k : Type*) [Field k] :
    Algebra.IsSeparatingElement k (RatFunc.X - RatFunc.X⁻¹ : RatFunc k) := by
  set t : RatFunc k := RatFunc.X - RatFunc.X⁻¹ with ht
  rw [Algebra.isSeparatingElement_iff]
  refine ⟨TauCeti.transcendental_ratFunc_X_sub_inv k, ?_⟩
  let g : k⟮t⟯ := IntermediateField.AdjoinSimple.gen k t
  let p : k⟮t⟯[X] := Polynomial.X ^ 2 - Polynomial.C g * Polynomial.X - 1
  have hgen : (k⟮t⟯)⟮(RatFunc.X : RatFunc k)⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top k RatFunc.adjoin_X
  have hp : Polynomial.aeval (RatFunc.X : RatFunc k) p = 0 := by
    dsimp only [p, g]
    simp only [map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      IntermediateField.AdjoinSimple.algebraMap_gen, ht]
    have hX := RatFunc.X_ne_zero (K := k)
    field_simp
    ring
  have hd : Polynomial.aeval (RatFunc.X : RatFunc k) (Polynomial.derivative p) ≠ 0 := by
    intro hd0
    have hsum : (RatFunc.X : RatFunc k) + RatFunc.X⁻¹ = 0 := by
      have hcalc : Polynomial.aeval (RatFunc.X : RatFunc k) (Polynomial.derivative p) =
          (RatFunc.X : RatFunc k) + RatFunc.X⁻¹ := by
        dsimp only [p, g]
        rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
          Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_one]
        simp only [Nat.cast_ofNat, mul_one, sub_zero, map_sub, map_mul, map_ofNat, map_pow,
          Polynomial.aeval_X, Polynomial.aeval_C, IntermediateField.AdjoinSimple.algebraMap_gen, ht]
        ring
      exact hcalc.symm.trans hd0
    have heval : Polynomial.aeval (RatFunc.X : RatFunc k) (Polynomial.X ^ 2 + 1 : k[X]) = 0 := by
      simp only [map_add, map_pow, map_one, Polynomial.aeval_X]
      have hX := RatFunc.X_ne_zero (K := k)
      have hmul := congrArg (· * (RatFunc.X : RatFunc k)) hsum
      rw [zero_mul] at hmul
      field_simp at hmul
      exact hmul
    have hzero := (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := k)))
      (heval.trans (map_zero _).symm)
    have hcoeff := congrArg (fun q : k[X] ↦ q.coeff 2) hzero
    norm_num [Polynomial.coeff_one] at hcoeff
  exact TauCeti.algebra_isSeparable_of_aeval_derivative_ne_zero hgen hp hd

/-- Over any field `k`, no constant rational function `RatFunc.C c` is a separating element of
`RatFunc k / k`. -/
theorem RatFunc.not_isSeparatingElement_C (k : Type*) [Field k] (c : k) :
    ¬ Algebra.IsSeparatingElement k (RatFunc.C c) := by
  intro hc
  apply hc.transcendental
  rw [← RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap c

/-- Over the imperfect field `k = RatFunc (ZMod 2)`, the univariate rational function field
`F = RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))` is finitely generated over `k` of transcendence
degree `1`, yet admits no separating element over `k` (and hence is neither separably generated,
transcendentally separable, nor geometrically reduced over `k`). -/
theorem RatFunc.not_exists_isSeparatingElement_adjoinPthRoots_ratFunc_zmod_two :
    Nontrivial (RatFunc (ZMod 2)) ∧
      Nontrivial (RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))) ∧
      Algebra.EssFiniteType (RatFunc (ZMod 2)) (RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))) ∧
      Algebra.trdeg (RatFunc (ZMod 2)) (RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))) = 1 ∧
      ¬ (∃ x : RatFunc (AdjoinPthRoots (RatFunc (ZMod 2))),
          Algebra.IsSeparatingElement (RatFunc (ZMod 2)) x) ∧
      ¬ Algebra.IsSeparablyGenerated
          (RatFunc (ZMod 2)) (RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))) ∧
      ¬ Algebra.IsTranscendentalSeparable
          (RatFunc (ZMod 2)) (RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))) ∧
      ¬ Algebra.IsGeometricallyReduced
          (RatFunc (ZMod 2)) (RatFunc (AdjoinPthRoots (RatFunc (ZMod 2)))) := by
  let k := RatFunc (ZMod 2)
  let L := AdjoinPthRoots k
  let F := RatFunc L
  have : CharP k 2 := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) k) 2 (by decide)
  have : ExpChar k 2 := .prime Nat.prime_two
  let : Algebra (ZMod 2) L := ((algebraMap k L).comp (algebraMap (ZMod 2) k)).toAlgebra
  have : IsScalarTower (ZMod 2) k L := .of_algebraMap_eq fun _ ↦ rfl
  let e : k ≃ₐ[ZMod 2] L :=
    AlgEquiv.ofCommutes (AdjoinPthRoots.root k) fun c ↦ DFunLike.congr_fun
      (Subsingleton.elim ((AdjoinPthRoots.root k).toRingHom.comp (algebraMap (ZMod 2) k))
        (algebraMap (ZMod 2) L)) c
  have hL_top : k⟮AdjoinPthRoots.root k RatFunc.X⟯ = ⊤ := by
    have hZ_top : (ZMod 2)⟮AdjoinPthRoots.root k RatFunc.X⟯ = ⊤ := by
      have hmap := congrArg (IntermediateField.orderIsoMapComap e) (RatFunc.adjoin_X (K := ZMod 2))
      rwa [map_top, IntermediateField.orderIsoMapComap_apply, IntermediateField.adjoin_map,
        Set.image_singleton, AlgEquiv.coe_toAlgHom] at hmap
    exact IntermediateField.adjoin_eq_top_of_adjoin_eq_top (ZMod 2) hZ_top
  have : Algebra.EssFiniteType k L := essFiniteType_of_adjoin_simple_eq_top hL_top
  have : Algebra.EssFiniteType L F :=
    essFiniteType_of_adjoin_simple_eq_top (RatFunc.adjoin_X (K := L))
  have h_eft : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k L F
  have h_trdeg : Algebra.trdeg k F = 1 :=
    (TauCeti.trdeg_eq_of_isAlgebraic_base (R := k) (S := L) (A := F)).symm.trans
      (RatFunc.isSeparatingElement_X L).trdeg_eq_one
  set α : F := RatFunc.C (AdjoinPthRoots.root k RatFunc.X) with hα_def
  have hα_notMem : α ∉ (algebraMap k F).range := by
    rintro ⟨g, hg⟩
    apply AdjoinPthRoots.not_surjective_algebraMap_ratFunc_zmod_two
    have hgL : algebraMap k L g = AdjoinPthRoots.root k RatFunc.X := by
      apply (algebraMap L F).injective
      rw [← IsScalarTower.algebraMap_apply k L F, hg, hα_def, ← RatFunc.algebraMap_eq_C]
    have hbot : (⊤ : IntermediateField k L) = ⊥ := by
      rw [← hL_top, ← hgL]
      exact le_bot_iff.mp (IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.algebraMap_mem ⊥ g)))
    intro y
    have hy : y ∈ (⊥ : IntermediateField k L) := hbot ▸ trivial
    exact IntermediateField.mem_bot.mp hy
  have hα_pow : α ^ 2 ^ 1 ∈ (algebraMap k F).range := by
    refine ⟨RatFunc.X, ?_⟩
    rw [pow_one, hα_def, ← RatFunc.algebraMap_eq_C, ← map_pow, AdjoinPthRoots.root_pow 2,
      ← IsScalarTower.algebraMap_apply k L F]
  have hno_sep : ¬ ∃ x : F, Algebra.IsSeparatingElement k x :=
    Algebra.not_exists_isSeparatingElement_of_pow_mem 2 hα_notMem hα_pow
  exact ⟨inferInstance, inferInstance, h_eft, h_trdeg, hno_sep,
    mt (Algebra.exists_isSeparatingElement_iff_isSeparablyGenerated h_trdeg).mpr hno_sep,
    mt (Algebra.exists_isSeparatingElement_iff_isTranscendentalSeparable h_trdeg).mpr hno_sep,
    mt (Algebra.exists_isSeparatingElement_iff_isGeometricallyReduced h_trdeg).mpr hno_sep⟩

end Witnesses
