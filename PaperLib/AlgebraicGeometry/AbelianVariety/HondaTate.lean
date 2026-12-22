/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate

import PaperLib.NumberTheory.AlgebraicIntegers.WeilNumber
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# The Honda–Tate Isogeny Foundations over Finite Fields

Over a finite field `k` of cardinality `q = Nat.card k`, every abelian variety `A` over `k` carries
a canonical `q`-power Frobenius endomorphism `frobeniusHom A : A ⟶ A` whose underlying scheme
morphism is `Scheme.qPowerFrobenius` and which commutes with every homomorphism of abelian varieties
over `k`. Consequently, `frobeniusEnd A` lies in the centre of `End A`, its image
`frobeniusRatEnd A` in `RatEnd A = ℚ ⊗[ℤ] End A` is preserved by conjugation along every isogeny,
and its rational minimal polynomial `frobeniusMinpoly A := minpoly ℚ (frobeniusRatEnd A)` is an
isogeny invariant.

This module develops (under standard Lean axioms) the foundations of simple abelian varieties
(`IsSimple`), the isogeny relation (`AreIsogenous`), canonical `q`-power Frobenius endomorphisms and
their minimal polynomials, and general Weil `q`-numbers in `AlgebraicClosure ℚ` (`IsWeilNumber`)
modulo Galois conjugacy (`AreGaloisConjugate`), together with elliptic-curve base-case witnesses and
hypothesis-sharpness counterexamples. The Honda–Tate classification megatheorem built on these
definitions lives in `PaperLib.AlgebraicGeometry.AbelianVariety.PrymIsogenyFrobenius`.

## Main declarations

* `PaperLib.AlgebraicGeometry.AbelianVariety.IsSimple`, `isSimple_iff`, `IsSimple.dim_ne_zero`,
  `IsSimple.of_iso`, `isSimple_congr`, `not_isSimple_of_dim_eq_zero`, `not_isSimple_trivial`,
  `isSimple_toAbelianVariety`, `not_isSimple_prod_of_dim_ne_zero`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.AreIsogenous`, `areIsogenous_iff`,
  `areIsogenous_refl`, `AreIsogenous.trans`, `AreIsogenous.dim_eq`,
  `AreIsogenous.nonempty_isogenyCategory_iso`, `AreIsogenous.symm_toAbelianVariety`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.frobeniusHom`, `toSchemeHom_frobeniusHom`,
  `frobeniusHom_comp`, `frobeniusEnd`, `frobeniusRatEnd`, `frobeniusMinpoly`,
  `frobeniusEnd_comm`, `ratEndAlgEquiv_frobeniusRatEnd`, `frobeniusMinpoly_eq_of_isIsogeny`,
  `frobeniusMinpoly_eq_of_areIsogenous`, `frobeniusMinpoly_prod_self`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.IsWeilNumber`, `AreGaloisConjugate`,
  `isWeilNumber_iff`, `areGaloisConjugate_iff`, `areGaloisConjugate_iff_exists_algEquiv`,
  `IsWeilNumber.of_areGaloisConjugate`, `IsWeilNumber.norm_emb_eq_sqrt`,
  `isWeilNumber_of_quadratic_root`, `weilNumberConjugacySetoid`.
* Base-case and sharpness witnesses (under standard Lean axioms):
  `exists_weilNumber_of_ellipticCurve_finiteField`,
  `exists_f2_supersingular_weilNumber`, `exists_nonSimple_same_frobeniusMinpoly_not_areIsogenous`,
  `frobeniusMinpoly_trivial_eq_one`, `not_exists_weilNumber_trivial`,
  `not_isWeilNumber_two_two`, `not_isWeilNumber_zero`.

## References

* J. Tate, *Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2 (1966),
  134–144, DOI: 10.1007/bf01404549.
* T. Honda, *Isogeny classes of abelian varieties over finite fields*, J. Math. Soc. Japan 20
  (1968), 83–95, DOI: 10.2969/jmsj/02010083.
* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki, Exp. 352, Lecture Notes in Math. 179, Springer (1971),
  DOI: 10.1007/bfb0058807.
* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), 521–560, DOI: 10.24033/asens.1183.
* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman, eds.),
  Springer (1986), 103–150, DOI: 10.1007/978-1-4613-8655-1_5.
* S. Lang, *Abelian Varieties*, Springer (1983), DOI: 10.1007/978-1-4419-8534-7.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

/-! ### Simple abelian varieties -/

section Simple

variable {K : Type u} [Field K]

/-- An abelian variety `A` over `K` is **simple** if `A.dim ≠ 0` and every abelian subvariety
`f : B ⟶ A` (a homomorphism whose underlying scheme morphism is a closed immersion) is either
zero-dimensional or an isomorphism. -/
def IsSimple (A : AbelianVariety K) : Prop :=
  A.dim ≠ 0 ∧ ∀ (B : AbelianVariety K) (f : B ⟶ A),
    IsClosedImmersion (Hom.toSchemeHom f) → B.dim = 0 ∨ IsIso f

@[grind =]
theorem isSimple_iff (A : AbelianVariety K) :
    IsSimple A ↔
      A.dim ≠ 0 ∧ ∀ (B : AbelianVariety K) (f : B ⟶ A),
        IsClosedImmersion (Hom.toSchemeHom f) → B.dim = 0 ∨ IsIso f :=
  Iff.rfl

/-- Every simple abelian variety has nonzero dimension. -/
theorem IsSimple.dim_ne_zero {A : AbelianVariety K} (hA : IsSimple A) : A.dim ≠ 0 :=
  hA.1

/-- A homomorphism of abelian varieties whose underlying scheme morphism is an isomorphism is itself
an isomorphism in `AbelianVariety K`. -/
private lemma isIso_of_isIso_toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B)
    [IsIso (Hom.toSchemeHom f)] : IsIso f := by
  let gOver : B.toOver ⟶ A.toOver :=
    Over.homMk (inv (Hom.toSchemeHom f)) (by
      rw [IsIso.inv_comp_eq, Hom.toSchemeHom_comp_hom])
  have hfgOver : Hom.toOverHom f ≫ gOver = 𝟙 A.toOver :=
    Over.OverMorphism.ext (IsIso.hom_inv_id (Hom.toSchemeHom f))
  have hgfOver : gOver ≫ Hom.toOverHom f = 𝟙 B.toOver :=
    Over.OverMorphism.ext (IsIso.inv_hom_id (Hom.toSchemeHom f))
  have hgOne : η[B.toOver] ≫ gOver = η[A.toOver] := by
    rw [← Hom.one_hom f, Category.assoc, hfgOver, Category.comp_id]
  let g : B ⟶ A := (Hom.equivPointed B A).symm ⟨gOver, hgOne⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Hom.toOverHom_injective
    rw [Hom.toOverHom_comp, Hom.toOverHom_id, Hom.toOverHom_equivPointed_symm_apply]
    exact hfgOver
  · apply Hom.toOverHom_injective
    rw [Hom.toOverHom_comp, Hom.toOverHom_id, Hom.toOverHom_equivPointed_symm_apply]
    exact hgfOver

/-- Simplicity is preserved under isomorphisms of abelian varieties. -/
theorem IsSimple.of_iso {A B : AbelianVariety K} (hA : IsSimple A) (e : A ≅ B) :
    IsSimple B := by
  refine ⟨by rw [← dim_eq_of_iso e]; exact hA.dim_ne_zero, fun C f hf ↦ ?_⟩
  have hci : IsClosedImmersion (Hom.toSchemeHom (f ≫ e.inv)) := by
    rw [Hom.toSchemeHom_comp]
    have : IsClosedImmersion (Hom.toSchemeHom f) := hf
    have : IsIso (Hom.toSchemeHom e.inv) := by
      rw [← isoToScheme_inv e]; infer_instance
    infer_instance
  rcases hA.2 C (f ≫ e.inv) hci with hdim | hiso
  · exact Or.inl hdim
  · right
    have heq : f = (f ≫ e.inv) ≫ e.hom := by simp
    rw [heq]
    infer_instance

/-- Simplicity is invariant under isomorphisms of abelian varieties. -/
theorem isSimple_congr {A B : AbelianVariety K} (e : A ≅ B) :
    IsSimple A ↔ IsSimple B :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- No zero-dimensional abelian variety is simple. -/
theorem not_isSimple_of_dim_eq_zero {A : AbelianVariety K} (h : A.dim = 0) : ¬ IsSimple A :=
  fun hA ↦ hA.dim_ne_zero h

variable (K) in
/-- The trivial zero-dimensional abelian variety `trivial K` is not simple. -/
theorem not_isSimple_trivial : ¬ IsSimple (trivial K) :=
  not_isSimple_of_dim_eq_zero (dim_trivial K)

/-- **Base case (under standard Lean axioms):** every elliptic curve `W.toAbelianVariety` over any
field `K` is a
simple `1`-dimensional abelian variety. -/
theorem isSimple_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    IsSimple W.toAbelianVariety := by
  refine ⟨by rw [W.dim_toAbelianVariety]; exact one_ne_zero, fun B f hf ↦ ?_⟩
  have hle : B.dim ≤ W.toAbelianVariety.dim :=
    hf.isClosedEmbedding.isInducing.topologicalKrullDim_le
  rw [← finrank_tangentSpace_eq_dim B, W.dim_toAbelianVariety] at hle
  have hfin_le : Module.finrank K B.TangentSpace ≤ 1 := by exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin_le with h0 | h1
  · left
    rw [← finrank_tangentSpace_eq_dim B, h0]
    rfl
  · right
    have hdim_eq :
        topologicalKrullDim B.toScheme = topologicalKrullDim W.toAbelianVariety.toScheme := by
      change B.dim = W.toAbelianVariety.dim
      rw [← finrank_tangentSpace_eq_dim B, h1, W.dim_toAbelianVariety]
      rfl
    have hfin_dim : topologicalKrullDim W.toAbelianVariety.toScheme ≠ ⊤ := by
      change W.toAbelianVariety.dim ≠ ⊤
      rw [W.dim_toAbelianVariety]
      decide
    have : Surjective (Hom.toSchemeHom f) :=
      PaperLib.AlgebraicGeometry.surjective_of_isFinite_of_topologicalKrullDim_eq
        (Hom.toSchemeHom f) hfin_dim hdim_eq
    have : IsIso (Hom.toSchemeHom f) :=
      AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective (Hom.toSchemeHom f)
    exact isIso_of_isIso_toSchemeHom f

/-- The product `A.prod B` of two positive-dimensional abelian varieties is never simple. -/
theorem not_isSimple_prod_of_dim_ne_zero {A B : AbelianVariety K}
    (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ IsSimple (A.prod B) := by
  intro hSimple
  let i : A ⟶ A.prod B := AbelianVariety.prod.lift (𝟙 A) 1
  have hsec : Hom.toSchemeHom i ≫ Hom.toSchemeHom (AbelianVariety.prod.fst A B) =
      𝟙 A.toScheme := by
    rw [← Hom.toSchemeHom_comp, AbelianVariety.prod.lift_fst, Hom.toSchemeHom_id]
  have hci : IsClosedImmersion (Hom.toSchemeHom i) :=
    (Hom.toSchemeHom i).isClosedImmersion_of_comp_eq_id hsec
  rcases hSimple.2 A i hci with h0 | hiso
  · exact hA h0
  · have hdim : A.dim = (A.prod B).dim := dim_eq_of_iso (asIso i)
    rw [dim_prod, ← finrank_tangentSpace_eq_dim A, ← finrank_tangentSpace_eq_dim B] at hdim
    have hnat : Module.finrank K A.TangentSpace =
        Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace := by
      exact_mod_cast hdim
    have hB0 : Module.finrank K B.TangentSpace = 0 := by omega
    exact hB (by rw [← finrank_tangentSpace_eq_dim B, hB0]; rfl)

end Simple

/-! ### Isogeny relation -/

section IsogenyRelation

variable {K : Type u} [Field K]

/-- Two abelian varieties `A` and `B` over `K` are **isogenous** if there exists an isogeny
`f : A ⟶ B`. -/
def AreIsogenous (A B : AbelianVariety K) : Prop :=
  ∃ f : A ⟶ B, IsIsogeny f

@[grind =]
theorem areIsogenous_iff (A B : AbelianVariety K) :
    AreIsogenous A B ↔ ∃ f : A ⟶ B, IsIsogeny f :=
  Iff.rfl

/-- Every abelian variety is isogenous to itself via the identity morphism. -/
theorem areIsogenous_refl (A : AbelianVariety K) : AreIsogenous A A :=
  ⟨𝟙 A, isIsogeny_id A⟩

/-- Isomorphic abelian varieties are isogenous. -/
theorem AreIsogenous.of_iso {A B : AbelianVariety K} (e : A ≅ B) : AreIsogenous A B :=
  ⟨e.hom, isIsogeny_of_isIso e.hom⟩

/-- Transitivity of the isogeny relation via composition of isogenies. -/
theorem AreIsogenous.trans {A B C : AbelianVariety K}
    (hAB : AreIsogenous A B) (hBC : AreIsogenous B C) : AreIsogenous A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨f ≫ g, hf.comp hg⟩

/-- Isogenous abelian varieties have equal topological Krull dimension. -/
theorem AreIsogenous.dim_eq {A B : AbelianVariety K} (h : AreIsogenous A B) :
    A.dim = B.dim := by
  obtain ⟨f, hf⟩ := h
  exact IsIsogeny.dim_eq hf

/-- Isogenous abelian varieties are isomorphic in `IsogenyCategory K`. -/
theorem AreIsogenous.nonempty_isogenyCategory_iso {A B : AbelianVariety K}
    (h : AreIsogenous A B) :
    Nonempty ((toIsogenyCategory K).obj A ≅ (toIsogenyCategory K).obj B) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨IsIsogeny.toIsogenyCategoryIso hf⟩

/-- Symmetry of the isogeny relation for elliptic curves, witnessed by the factorisation dual
`IsIsogeny.dual`. -/
theorem AreIsogenous.symm_toAbelianVariety {W W' : WeierstrassCurve K}
    [W.IsElliptic] [W'.IsElliptic]
    (h : AreIsogenous W.toAbelianVariety W'.toAbelianVariety) :
    AreIsogenous W'.toAbelianVariety W.toAbelianVariety := by
  obtain ⟨f, hf⟩ := h
  exact ⟨IsIsogeny.dual hf, isIsogeny_dual_toAbelianVariety hf⟩

end IsogenyRelation

/-! ### Canonical `q`-power Frobenius endomorphism over finite fields -/

section Frobenius

variable {k : Type u} [Field k] [Finite k]

variable (k) in
private lemma exists_prime_pow_card :
    ∃ a : ℕ, (ringChar k).Prime ∧ Nat.card k = (ringChar k) ^ a := by
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
  exact ⟨n, hp, by rw [Nat.card_eq_fintype_card, hn]⟩

omit [Finite k] in
private lemma frobenius_unit_comm (A : AbelianVariety k)
    (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ) (ha : Nat.card k = p ^ a) :
    η[A.toOver] ≫
      Over.homMk (Scheme.qPowerFrobenius k A.toOver.hom a ha)
        (Scheme.qPowerFrobenius_over k A.toOver.hom a ha) =
      η[A.toOver] := by
  apply Over.OverMorphism.ext
  change η[A.toOver].left ≫ Scheme.qPowerFrobenius k A.toOver.hom a ha = η[A.toOver].left
  have hnat := Scheme.iterateFrobenius_naturality (p := p)
    (X := Spec (.of k)) (Y := A.toScheme)
    (Scheme.natCast_spec_eq_zero (CommRingCat.of k))
    (Scheme.natCast_eq_zero_of_hom A.toOver.hom (Scheme.natCast_spec_eq_zero (CommRingCat.of k)))
    (show Spec (.of k) ⟶ A.toScheme from η[A.toOver].left) a
  rw [Scheme.iterateFrobenius_spec_eq_id k a ha, Category.id_comp] at hnat
  rw [Scheme.qPowerFrobenius_eq_iterated]
  exact hnat.symm

/-- The canonical **`q`-power Frobenius endomorphism** `π_A : A ⟶ A` of an abelian variety `A`
over a finite field `k` of cardinality `q = Nat.card k`, constructed from `Scheme.qPowerFrobenius`
via Chevalley–Rosenlicht rigidity (`Hom.equivPointed`). -/
def frobeniusHom (A : AbelianVariety k) : A ⟶ A :=
  let hcard := exists_prime_pow_card k
  let _ : Fact (ringChar k).Prime := ⟨hcard.choose_spec.1⟩
  (Hom.equivPointed A A).symm
    ⟨Over.homMk (Scheme.qPowerFrobenius k A.toOver.hom hcard.choose hcard.choose_spec.2)
      (Scheme.qPowerFrobenius_over k A.toOver.hom hcard.choose hcard.choose_spec.2),
      frobenius_unit_comm A (ringChar k) hcard.choose hcard.choose_spec.2⟩

/-- The underlying scheme morphism of `frobeniusHom A` equals `Scheme.qPowerFrobenius` for any
characteristic `p` and exponent `a` satisfying `Nat.card k = p ^ a`. -/
theorem toSchemeHom_frobeniusHom (A : AbelianVariety k) (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : ℕ) (ha : Nat.card k = p ^ a) :
    Hom.toSchemeHom (frobeniusHom A) = Scheme.qPowerFrobenius k A.toOver.hom a ha := by
  have hp : p = ringChar k := CharP.eq k ‹CharP k p› (ringChar.charP k)
  subst hp
  have hcard := exists_prime_pow_card k
  have ha_eq : a = hcard.choose :=
    Nat.pow_right_injective hcard.choose_spec.1.one_lt (ha.symm.trans hcard.choose_spec.2)
  subst ha_eq
  change (Hom.toOverHom (frobeniusHom A)).left = _
  rw [frobeniusHom, Hom.toOverHom_equivPointed_symm_apply]
  rfl

/-- Naturality of the `q`-power Frobenius endomorphism: every homomorphism `f : A ⟶ B` of abelian
varieties over a finite field `k` commutes with Frobenius. -/
@[reassoc]
theorem frobeniusHom_comp {A B : AbelianVariety k} (f : A ⟶ B) :
    frobeniusHom A ≫ f = f ≫ frobeniusHom B := by
  obtain ⟨a, hp, ha⟩ := exists_prime_pow_card k
  have : Fact (ringChar k).Prime := ⟨hp⟩
  apply Hom.ext
  rw [Hom.toSchemeHom_comp, Hom.toSchemeHom_comp,
    toSchemeHom_frobeniusHom A (ringChar k) a ha,
    toSchemeHom_frobeniusHom B (ringChar k) a ha]
  exact Scheme.qPowerFrobenius_naturality k A.toOver.hom B.toOver.hom (Hom.toSchemeHom f) a ha

/-- The `q`-power Frobenius endomorphism regarded as an element of the endomorphism ring `End A`. -/
def frobeniusEnd (A : AbelianVariety k) : AbelianVariety.End A :=
  End.ofHom (frobeniusHom A)

/-- Defining equation of `frobeniusEnd A`. -/
theorem frobeniusEnd_def (A : AbelianVariety k) :
    frobeniusEnd A = End.ofHom (frobeniusHom A) := by
  rw [frobeniusEnd]

/-- The `q`-power Frobenius endomorphism regarded as an element of `RatEnd A = ℚ ⊗[ℤ] End A`. -/
def frobeniusRatEnd (A : AbelianVariety k) : RatEnd A :=
  toRatEnd A (frobeniusEnd A)

/-- Defining equation of `frobeniusRatEnd A`. -/
theorem frobeniusRatEnd_def (A : AbelianVariety k) :
    frobeniusRatEnd A = toRatEnd A (frobeniusEnd A) := by
  rw [frobeniusRatEnd]

/-- The rational minimal polynomial `minpoly ℚ (frobeniusRatEnd A) ∈ ℚ[X]` of the `q`-power
Frobenius endomorphism in `RatEnd A`. -/
def frobeniusMinpoly (A : AbelianVariety k) : Polynomial ℚ :=
  minpoly ℚ (frobeniusRatEnd A)

/-- Defining equation of `frobeniusMinpoly A`. -/
theorem frobeniusMinpoly_def (A : AbelianVariety k) :
    frobeniusMinpoly A = minpoly ℚ (frobeniusRatEnd A) := by
  rw [frobeniusMinpoly]

/-- `frobeniusEnd A` lies in the centre of `End A`. -/
theorem frobeniusEnd_comm (A : AbelianVariety k) (x : AbelianVariety.End A) :
    frobeniusEnd A * x = x * frobeniusEnd A := by
  apply AbelianVariety.End.ext
  simp only [End.toHom_mul, frobeniusEnd_def, End.toHom_ofHom]
  exact (frobeniusHom_comp x.toHom).symm

/-- Conjugation along any isogeny `f : A ⟶ B` maps `frobeniusRatEnd A` to `frobeniusRatEnd B`. -/
theorem ratEndAlgEquiv_frobeniusRatEnd {A B : AbelianVariety k} {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIsogeny.ratEndAlgEquiv hf (frobeniusRatEnd A) = frobeniusRatEnd B := by
  apply (ratEndAlgEquivEnd B).injective
  rw [IsIsogeny.ratEndAlgEquiv_apply, AlgEquiv.apply_symm_apply]
  apply CategoryTheory.End.ext
  rw [Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom]
  have hA : (ratEndAlgEquivEnd A (frobeniusRatEnd A)).asHom =
      (toIsogenyCategory k).map (frobeniusHom A) := by
    rw [ratEndAlgEquivEnd_apply_asHom, frobeniusRatEnd_def, toRatEnd_apply,
      ratEndLinearEquivRatHom_tmul, frobeniusEnd_def, End.toHom_ofHom,
      toIsogenyCategory_map, toRatHom_def]
  have hB : (ratEndAlgEquivEnd B (frobeniusRatEnd B)).asHom =
      (toIsogenyCategory k).map (frobeniusHom B) := by
    rw [ratEndAlgEquivEnd_apply_asHom, frobeniusRatEnd_def, toRatEnd_apply,
      ratEndLinearEquivRatHom_tmul, frobeniusEnd_def, End.toHom_ofHom,
      toIsogenyCategory_map, toRatHom_def]
  rw [hA, hB, IsIsogeny.toIsogenyCategoryIso_hom, ← Functor.map_comp, frobeniusHom_comp f,
    Functor.map_comp, ← Category.assoc, ← IsIsogeny.toIsogenyCategoryIso_hom hf,
    Iso.inv_hom_id, Category.id_comp]

/-- **Under standard Lean axioms, isogeny invariance of `frobeniusMinpoly`:** any isogeny `f : A ⟶
B` induces equality
of Frobenius minimal polynomials `frobeniusMinpoly A = frobeniusMinpoly B`. -/
theorem frobeniusMinpoly_eq_of_isIsogeny {A B : AbelianVariety k} {f : A ⟶ B} (hf : IsIsogeny f) :
    frobeniusMinpoly A = frobeniusMinpoly B := by
  rw [frobeniusMinpoly_def, frobeniusMinpoly_def, ← ratEndAlgEquiv_frobeniusRatEnd hf,
    minpoly.algEquiv_eq]

/-- **Under standard Lean axioms, isogeny invariance of `frobeniusMinpoly`:** isogenous abelian
varieties over a finite
field have identical Frobenius minimal polynomials. -/
theorem frobeniusMinpoly_eq_of_areIsogenous {A B : AbelianVariety k} (h : AreIsogenous A B) :
    frobeniusMinpoly A = frobeniusMinpoly B := by
  obtain ⟨f, hf⟩ := h
  exact frobeniusMinpoly_eq_of_isIsogeny hf

end Frobenius

section DiagonalEnd

variable {K : Type u} [Field K]

private def diagEndHom (A : AbelianVariety K) :
    AbelianVariety.End A →+* AbelianVariety.End (A.prod A) where
  toFun x := AbelianVariety.End.ofHom
    (AbelianVariety.prod.lift (AbelianVariety.prod.fst A A ≫ x.toHom)
      (AbelianVariety.prod.snd A A ≫ x.toHom))
  map_one' := by
    apply AbelianVariety.End.ext
    simp only [AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_one, Category.comp_id]
    apply AbelianVariety.prod.hom_ext <;> simp
  map_mul' x y := by
    apply AbelianVariety.End.ext
    simp only [AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_mul]
    apply AbelianVariety.prod.hom_ext
    · rw [AbelianVariety.prod.lift_fst, Category.assoc, AbelianVariety.prod.lift_fst,
        ← Category.assoc (AbelianVariety.prod.lift _ _), AbelianVariety.prod.lift_fst,
        Category.assoc]
    · rw [AbelianVariety.prod.lift_snd, Category.assoc, AbelianVariety.prod.lift_snd,
        ← Category.assoc (AbelianVariety.prod.lift _ _), AbelianVariety.prod.lift_snd,
        Category.assoc]
  map_zero' := by
    apply AbelianVariety.End.ext
    simp only [AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_zero, Hom.comp_one]
    apply AbelianVariety.prod.hom_ext <;> simp
  map_add' x y := by
    apply AbelianVariety.End.ext
    simp only [AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_add]
    apply AbelianVariety.prod.hom_ext
    · rw [AbelianVariety.prod.lift_fst, Hom.mul_comp, AbelianVariety.prod.lift_fst,
        AbelianVariety.prod.lift_fst, Hom.comp_mul]
    · rw [AbelianVariety.prod.lift_snd, Hom.mul_comp, AbelianVariety.prod.lift_snd,
        AbelianVariety.prod.lift_snd, Hom.comp_mul]

private def diagRatEndHom (A : AbelianVariety K) : RatEnd A →ₐ[ℚ] RatEnd (A.prod A) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ (RatEnd (A.prod A)))
    ((toRatEnd (A.prod A)).comp (diagEndHom A)).toIntAlgHom
    (fun q _ ↦ Algebra.commutes q _)

private lemma diagRatEndHom_tmul (A : AbelianVariety K) (q : ℚ) (x : AbelianVariety.End A) :
    diagRatEndHom A (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] diagEndHom A x := by
  have h :
      diagRatEndHom A (q ⊗ₜ[ℤ] x) =
        Algebra.ofId ℚ (RatEnd (A.prod A)) q *
          ((toRatEnd (A.prod A)).comp (diagEndHom A)).toIntAlgHom x := rfl
  rw [h, Algebra.ofId_apply, RingHom.toIntAlgHom_coe, RingHom.comp_apply, toRatEnd_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, _root_.one_mul, TensorProduct.smul_tmul',
    smul_eq_mul, _root_.mul_one]

private def retractEndLinear (A : AbelianVariety K) :
    AbelianVariety.End (A.prod A) →ₗ[ℤ] AbelianVariety.End A :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun g ↦
        AbelianVariety.End.ofHom
          (AbelianVariety.prod.inl A A ≫ g.toHom ≫ AbelianVariety.prod.fst A A)
      map_zero' := by apply AbelianVariety.End.ext; simp
      map_add' := fun x y ↦ by apply AbelianVariety.End.ext; simp [Hom.mul_comp, Hom.comp_mul] }

private lemma retractEndLinear_apply (A : AbelianVariety K) (g : AbelianVariety.End (A.prod A)) :
    retractEndLinear A g =
      AbelianVariety.End.ofHom
        (AbelianVariety.prod.inl A A ≫ g.toHom ≫ AbelianVariety.prod.fst A A) :=
  rfl

private lemma diagRatEndHom_injective (A : AbelianVariety K) :
    Function.Injective (diagRatEndHom A) := by
  let retract : RatEnd (A.prod A) →ₗ[ℚ] RatEnd A :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id (retractEndLinear A)
  have hleft : Function.LeftInverse retract (diagRatEndHom A) := fun z ↦ by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro q x
      rw [diagRatEndHom_tmul]
      change q ⊗ₜ[ℤ] retractEndLinear A (diagEndHom A x) = q ⊗ₜ[ℤ] x
      congr 1
      rw [retractEndLinear_apply]
      apply AbelianVariety.End.ext
      dsimp only [diagEndHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_ofHom,
        AbelianVariety.prod.lift_fst, ← Category.assoc, AbelianVariety.prod.inl_fst,
        Category.id_comp]
    · intro u v hu hv
      rw [map_add, map_add, hu, hv]
  exact hleft.injective

end DiagonalEnd

section FrobeniusProd

variable {k : Type u} [Field k] [Finite k]

/-- The diagonal product `A.prod A` has the same Frobenius minimal polynomial as `A`. -/
theorem frobeniusMinpoly_prod_self (A : AbelianVariety k) :
    frobeniusMinpoly (A.prod A) = frobeniusMinpoly A := by
  have hdiag : diagRatEndHom A (frobeniusRatEnd A) = frobeniusRatEnd (A.prod A) := by
    rw [frobeniusRatEnd_def, toRatEnd_apply, diagRatEndHom_tmul, frobeniusRatEnd_def,
      toRatEnd_apply]
    congr 1
    apply AbelianVariety.End.ext
    rw [frobeniusEnd_def, frobeniusEnd_def]
    dsimp only [diagEndHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [AbelianVariety.End.toHom_ofHom]
    apply AbelianVariety.prod.hom_ext
    · rw [AbelianVariety.prod.lift_fst, frobeniusHom_comp]
    · rw [AbelianVariety.prod.lift_snd, frobeniusHom_comp]
  rw [frobeniusMinpoly_def, frobeniusMinpoly_def, ← hdiag,
    minpoly.algHom_eq (diagRatEndHom A) (diagRatEndHom_injective A)]

end FrobeniusProd

/-! ### General Weil `q`-numbers and Galois conjugacy -/

section WeilNumbers

/-- An algebraic number `π : AlgebraicClosure ℚ` is a **Weil `q`-number** if `0 < q`, `π` is an
algebraic integer (`IsIntegral ℤ π`), and every complex root `z : ℂ` of `minpoly ℚ π` has complex
modulus `‖z‖ = Real.sqrt (q : ℝ)`. -/
def IsWeilNumber (q : ℕ) (π : AlgebraicClosure ℚ) : Prop :=
  0 < q ∧ IsIntegral ℤ π ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ π) = 0 → ‖z‖ = Real.sqrt (q : ℝ)

/-- Two algebraic numbers `π₁, π₂ : AlgebraicClosure ℚ` are **Galois conjugate** over `ℚ` if they
have the same minimal polynomial over `ℚ`. -/
def AreGaloisConjugate (π₁ π₂ : AlgebraicClosure ℚ) : Prop :=
  minpoly ℚ π₁ = minpoly ℚ π₂

@[grind =]
theorem isWeilNumber_iff (q : ℕ) (π : AlgebraicClosure ℚ) :
    IsWeilNumber q π ↔
      0 < q ∧ IsIntegral ℤ π ∧
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ π) = 0 → ‖z‖ = Real.sqrt (q : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem areGaloisConjugate_iff (π₁ π₂ : AlgebraicClosure ℚ) :
    AreGaloisConjugate π₁ π₂ ↔ minpoly ℚ π₁ = minpoly ℚ π₂ :=
  Iff.rfl

/-- Two elements of `AlgebraicClosure ℚ` are Galois conjugate if and only if some
`ℚ`-automorphism of `AlgebraicClosure ℚ` maps the first to the second. -/
theorem areGaloisConjugate_iff_exists_algEquiv (π₁ π₂ : AlgebraicClosure ℚ) :
    AreGaloisConjugate π₁ π₂ ↔
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ π₁ = π₂ := by
  rw [areGaloisConjugate_iff, eq_comm, Normal.minpoly_eq_iff_mem_orbit]
  rfl

/-- The property of being a Weil `q`-number is invariant under Galois conjugacy. -/
theorem IsWeilNumber.of_areGaloisConjugate {q : ℕ} {π₁ π₂ : AlgebraicClosure ℚ}
    (h₁ : IsWeilNumber q π₁) (hconj : AreGaloisConjugate π₁ π₂) :
    IsWeilNumber q π₂ := by
  obtain ⟨σ, rfl⟩ := (areGaloisConjugate_iff_exists_algEquiv π₁ π₂).mp hconj
  refine ⟨h₁.1, IsIntegral.map σ.toRingHom.toIntAlgHom h₁.2.1, fun z hz ↦ ?_⟩
  exact h₁.2.2 z (by rwa [hconj])

/-- Under every ring embedding `emb : AlgebraicClosure ℚ →+* ℂ`, a Weil `q`-number `π` has complex
modulus `Real.sqrt (q : ℝ)`. -/
theorem IsWeilNumber.norm_emb_eq_sqrt {q : ℕ} {π : AlgebraicClosure ℚ}
    (h : IsWeilNumber q π) (emb : AlgebraicClosure ℚ →+* ℂ) :
    ‖emb π‖ = Real.sqrt (q : ℝ) := by
  let embAlg : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
    { toRingHom := emb
      commutes' := fun r ↦ by simp }
  refine h.2.2 (emb π) ?_
  change Polynomial.aeval (embAlg π) (minpoly ℚ π) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval ℚ π, map_zero]

/-- Any algebraic root `π : AlgebraicClosure ℚ` of `X² - a X + q = 0` with `0 < q` and
`a² ≤ 4q` is a Weil `q`-number. -/
theorem isWeilNumber_of_quadratic_root {q : ℕ} (hq : 0 < q) {a : ℤ}
    (ha : a ^ 2 ≤ 4 * (q : ℤ)) {π : AlgebraicClosure ℚ}
    (hroot : π ^ 2 - (a : AlgebraicClosure ℚ) * π + (q : AlgebraicClosure ℚ) = 0) :
    IsWeilNumber q π := by
  have hint : IsIntegral ℤ π := by
    let Pℤ : Polynomial ℤ :=
      Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (q : ℤ)
    have hmonic : Pℤ.Monic := by
      have hdeg1 : (Polynomial.C a * Polynomial.X).degree <
          (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by simp)
      have hdeg2 : (Polynomial.C (q : ℤ)).degree <
          (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X : Polynomial ℤ).degree := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
      exact ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg2
    refine ⟨Pℤ, hmonic, ?_⟩
    dsimp only [Pℤ]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simpa using hroot
  refine ⟨hq, hint, fun z hz ↦ ?_⟩
  let Pℚ : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (q : ℚ)
  have hPπ : Polynomial.aeval π Pℚ = 0 := by simpa [Pℚ] using hroot
  obtain ⟨g, hg⟩ := minpoly.dvd ℚ π hPπ
  have hPz : Polynomial.aeval z Pℚ = 0 := by
    rw [hg, map_mul, hz, zero_mul]
  have hzquad : z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0 := by
    simpa [Pℚ] using hPz
  obtain ⟨w, hw_add, hw_mul⟩ := (WeilNumber.exists_add_star_and_mul_star_iff_sq_le q a).mpr ha
  have hfac : (z - w) * (z - star w) = 0 := by
    calc
      (z - w) * (z - star w) = z ^ 2 - (w + star w) * z + w * star w := by ring
      _ = z ^ 2 - (a : ℂ) * z + (q : ℂ) := by rw [hw_add, hw_mul]
      _ = 0 := hzquad
  rcases mul_eq_zero.mp hfac with hzw | hzsw
  · have hzeq : z = w := sub_eq_zero.mp hzw
    rw [hzeq]
    exact WeilNumber.norm_eq_sqrt_of_mul_star hw_mul
  · have hzeq : z = star w := sub_eq_zero.mp hzsw
    rw [hzeq]
    exact WeilNumber.norm_eq_sqrt_of_mul_star (by rw [star_star, mul_comm]; exact hw_mul)

/-- The Galois conjugacy setoid on the subtype of Weil `q`-numbers in `AlgebraicClosure ℚ`. -/
def weilNumberConjugacySetoid (q : ℕ) :
    Setoid {π : AlgebraicClosure ℚ // IsWeilNumber q π} where
  r x y := AreGaloisConjugate x.val y.val
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

@[simp, grind =]
theorem weilNumberConjugacySetoid_r (q : ℕ)
    (x y : {π : AlgebraicClosure ℚ // IsWeilNumber q π}) :
    (weilNumberConjugacySetoid q).r x y ↔ AreGaloisConjugate x.val y.val :=
  Iff.rfl

private lemma exists_root_quadratic_algClosed (q : ℕ) (a : ℤ) :
    ∃ π : AlgebraicClosure ℚ,
      π ^ 2 - (a : AlgebraicClosure ℚ) * π + (q : AlgebraicClosure ℚ) = 0 := by
  let P : Polynomial (AlgebraicClosure ℚ) :=
    Polynomial.X ^ 2 - Polynomial.C (a : AlgebraicClosure ℚ) * Polynomial.X +
      Polynomial.C (q : AlgebraicClosure ℚ)
  have hdeg1 : (Polynomial.C (a : AlgebraicClosure ℚ) * Polynomial.X).degree <
      (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure ℚ)).degree :=
    lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (a : AlgebraicClosure ℚ)) (by simp)
  have hdeg2 : (Polynomial.C (q : AlgebraicClosure ℚ)).degree <
      (Polynomial.X ^ 2 - Polynomial.C (a : AlgebraicClosure ℚ) * Polynomial.X :
        Polynomial (AlgebraicClosure ℚ)).degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
  have hdeg : P.degree = 2 := by
    dsimp only [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg2,
      Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
    simp
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_root P (by rw [hdeg]; decide)
  exact ⟨π, by simpa [P, Polynomial.IsRoot] using hπ⟩

end WeilNumbers

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section BaseCasesAndSharpness

/-- **Weierstrass/elliptic-curve base case (standard Lean axioms):** for every Weierstrass curve
`W` (in
particular every elliptic curve) over any finite field `k`, the Hasse bound
`W.frobeniusTrace ^ 2 ≤ 4 * Nat.card k` yields a Weil `(Nat.card k)`-number
`π : AlgebraicClosure ℚ` solving the Frobenius characteristic equation
`π² - a_q π + q = 0`. -/
theorem exists_weilNumber_of_ellipticCurve_finiteField {k : Type u} [Field k] [Finite k]
    (W : WeierstrassCurve k) :
    ∃ π : AlgebraicClosure ℚ, IsWeilNumber (Nat.card k) π ∧
      π ^ 2 - (W.frobeniusTrace : AlgebraicClosure ℚ) * π +
        (Nat.card k : AlgebraicClosure ℚ) = 0 := by
  obtain ⟨π, hroot⟩ := exists_root_quadratic_algClosed (Nat.card k) W.frobeniusTrace
  exact ⟨π, isWeilNumber_of_quadratic_root Nat.card_pos W.frobeniusTrace_sq_le_four_mul_card hroot,
    hroot⟩

/-- **Under standard Lean axioms, concrete `𝔽₂` witness:** the supersingular elliptic curve `W :=
⟨0, 0, 1, 0, 0⟩`
(`Y² + Y = X³`) over `ZMod 2` gives a simple abelian variety of Frobenius trace `0`, with an
explicit Weil `2`-number `π : AlgebraicClosure ℚ` having minimal polynomial `X² + 2`. -/
theorem exists_f2_supersingular_weilNumber :
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    ∃ hW : W.IsElliptic,
      @IsSimple (ZMod 2) _ (@WeierstrassCurve.toAbelianVariety (ZMod 2) _ W hW) ∧
        W.frobeniusTrace = 0 ∧
        ∃ π : AlgebraicClosure ℚ, IsWeilNumber 2 π ∧
          minpoly ℚ π = Polynomial.X ^ 2 + Polynomial.C 2 := by
  let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  have hW : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    decide
  refine ⟨hW, @isSimple_toAbelianVariety (ZMod 2) _ W hW, ?_, ?_⟩
  · rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
      Nat.card_eq_fintype_card, ZMod.card]
    let e : {p : ZMod 2 × ZMod 2 // W.toAffine.Equation p.1 p.2} ≃ Bool :=
      { toFun := fun p ↦ decide (p.val.2 = 1)
        invFun := fun b ↦
          ⟨(0, if b then 1 else 0), by
            rw [WeierstrassCurve.Affine.equation_iff]
            cases b <;> decide⟩
        left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
          apply Subtype.ext
          dsimp only
          rw [WeierstrassCurve.Affine.equation_iff] at h
          fin_cases x <;> fin_cases y <;>
            simp only [W, Fin.zero_eta, Fin.isValue, Fin.mk_one] at h ⊢
          · rfl
          · rfl
          · exact absurd h (by decide)
          · exact absurd h (by decide)
        right_inv := fun b ↦ by cases b <;> decide }
    have hcard :
        Nat.card {p : ZMod 2 × ZMod 2 // W.toAffine.Equation p.1 p.2} = 2 := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      decide
    rw [hcard]
    norm_num
  · obtain ⟨π, hroot⟩ := exists_root_quadratic_algClosed 2 0
    have hweil : IsWeilNumber 2 π :=
      isWeilNumber_of_quadratic_root (by decide) (by decide) hroot
    refine ⟨π, hweil, ?_⟩
    have hπ2 : π ^ 2 + (2 : AlgebraicClosure ℚ) = 0 := by simpa using hroot
    let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C 2
    have hlt : (Polynomial.C (2 : ℚ)).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree :=
      lt_of_le_of_lt Polynomial.degree_C_le (by simp)
    have hdeg : P.degree = 2 := by
      dsimp only [P]
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]
      simp
    have hnatDeg : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have hmonic : P.Monic := (Polynomial.monic_X_pow 2).add_of_left hlt
    have hirr : Irreducible P := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hnatDeg]; decide) fun r hr ↦ ?_
      have hr' : r ^ 2 + 2 = 0 := by simpa [P, Polynomial.IsRoot] using hr
      nlinarith [sq_nonneg r]
    exact (minpoly.eq_of_irreducible_of_monic hirr (by simpa [P] using hπ2) hmonic).symm

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of `IsSimple`):** over `ZMod
2`,
`E := f2SupersingularCurve.toAbelianVariety` and `E.prod E` share the exact same Frobenius minimal
polynomial, yet `E.prod E` is not simple and `E` is not isogenous to `E.prod E`. -/
theorem exists_nonSimple_same_frobeniusMinpoly_not_areIsogenous :
    let E := f2SupersingularCurve.toAbelianVariety
    IsSimple E ∧ ¬ IsSimple (E.prod E) ∧
      frobeniusMinpoly E = frobeniusMinpoly (E.prod E) ∧
      ¬ AreIsogenous E (E.prod E) := by
  let E := f2SupersingularCurve.toAbelianVariety
  have hdim : E.dim = 1 := f2SupersingularCurve.dim_toAbelianVariety
  have hne0 : E.dim ≠ 0 := by rw [hdim]; exact one_ne_zero
  refine ⟨isSimple_toAbelianVariety f2SupersingularCurve,
    not_isSimple_prod_of_dim_ne_zero hne0 hne0,
    (frobeniusMinpoly_prod_self E).symm, fun hisog ↦ ?_⟩
  have hdeq : E.dim = (E.prod E).dim := hisog.dim_eq
  rw [dim_prod, hdim] at hdeq
  exact absurd (by exact_mod_cast hdeq : (1 : ℕ) = 1 + 1) (by decide)

/-- **Under standard Lean axioms, zero-dimensional Frobenius minimal polynomial:** on the trivial
abelian variety
`trivial k` over any finite field `k`, `RatEnd (trivial k)` is the zero ring and
`frobeniusMinpoly (trivial k) = 1`. -/
theorem frobeniusMinpoly_trivial_eq_one (k : Type u) [Field k] [Finite k] :
    frobeniusMinpoly (trivial k) = 1 := by
  have h1 : Polynomial.aeval (frobeniusRatEnd (trivial k)) (1 : Polynomial ℚ) = 0 :=
    Subsingleton.elim _ _
  have hdvd : frobeniusMinpoly (trivial k) ∣ (1 : Polynomial ℚ) := by
    rw [frobeniusMinpoly_def]
    exact minpoly.dvd ℚ (frobeniusRatEnd (trivial k)) h1
  have hmonic : (frobeniusMinpoly (trivial k)).Monic := by
    rw [frobeniusMinpoly_def]
    exact minpoly.monic ⟨1, Polynomial.monic_one, by simpa using h1⟩
  have hdeg : (frobeniusMinpoly (trivial k)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using Polynomial.natDegree_le_of_dvd hdvd one_ne_zero)
  exact Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of `dim ≠ 0` / `IsSimple`):**
over any finite
field `k`, the zero-dimensional abelian variety `trivial k` is not simple and its Frobenius minimal
polynomial `1` is not the minimal polynomial of any algebraic number `π : AlgebraicClosure ℚ`. -/
theorem not_exists_weilNumber_trivial (k : Type u) [Field k] [Finite k] :
    ¬ IsSimple (trivial k) ∧
      ∀ π : AlgebraicClosure ℚ, frobeniusMinpoly (trivial k) ≠ minpoly ℚ π := by
  refine ⟨not_isSimple_trivial k, fun π h ↦ ?_⟩
  rw [frobeniusMinpoly_trivial_eq_one k] at h
  exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral π)).not_isUnit (h ▸ isUnit_one)

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of archimedean Weil
modulus):** `2` is an
algebraic integer in `AlgebraicClosure ℚ` but is not a Weil `2`-number. -/
theorem not_isWeilNumber_two_two : ¬ IsWeilNumber 2 (2 : AlgebraicClosure ℚ) := by
  intro h
  have hmin : minpoly ℚ (2 : AlgebraicClosure ℚ) = Polynomial.X - Polynomial.C 2 := by
    simpa using minpoly.eq_X_sub_C (A := ℚ) (B := AlgebraicClosure ℚ) 2
  have hnorm : ‖(2 : ℂ)‖ = Real.sqrt (2 : ℝ) := by
    refine h.2.2 2 ?_
    rw [hmin]
    simp
  have hsq : ‖(2 : ℂ)‖ ^ 2 = (Real.sqrt (2 : ℝ)) ^ 2 := congrArg (· ^ 2) hnorm
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of `0 < q`):** no algebraic
number is a Weil
`0`-number. -/
theorem not_isWeilNumber_zero (π : AlgebraicClosure ℚ) : ¬ IsWeilNumber 0 π :=
  fun h ↦ lt_irrefl 0 h.1

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.AbelianVariety

end
