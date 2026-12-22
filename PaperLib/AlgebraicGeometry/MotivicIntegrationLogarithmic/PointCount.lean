module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.MotivicRing.Basic
public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.MotivicRing.Lefschetz
public import TauCeti.AlgebraicGeometry.RationalPoint.Count

import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Finite-Field Rational-Point Realizations and Non-Degeneracy of Motivic Rings

This module constructs finite-field rational-point counting realizations for the Grothendieck ring
$K_0(\mathrm{Var}_{\mathrm{Spec}\,k})$ and the localized motivic ring
$M_{\mathrm{Spec}\,k} = K_0(\mathrm{Var}_{\mathrm{Spec}\,k})[\mathbb{L}^{-1}]$, establishing their
unconditional non-degeneracy and the distinctness of all powers of the Lefschetz motive:

- **Finiteness and motivic invariance of rational points**: for any commutative ring $k$, finite
  field $L$ over $k$, and finite-type $\mathrm{Spec}\,k$-scheme $X$, the set of $L$-rational points
  $\mathrm{Hom}_{\mathrm{Spec}\,k}(\mathrm{Spec}\,L, X)$ is finite (`finite_rationalPoints`), and
  counting $L$-rational points defines a $\mathbb{Z}$-valued motivic invariant
  (`isMotivicInvariant_numberOfRationalPoints`).
- **Point-counting ring homomorphisms**: `pointCountRingHom` is the unique ring homomorphism
  $K_0(\mathrm{Var}_{\mathrm{Spec}\,k}) \longrightarrow \mathbb{Z}$ sending $[X] \mapsto |X(L)|$ and
  $\mathbb{L}_{\mathrm{Spec}\,k} \mapsto |L| \ge 2$ (`two_le_card_of_finite_field`), and
  `localizedPointCountRingHom` is its unique extension
  $M_{\mathrm{Spec}\,k} \longrightarrow \mathbb{Q}$ sending
  $\mathbb{L}_{\mathrm{Spec}\,k}^{-1} \mapsto |L|^{-1}$.
- **Non-degeneracy and distinctness of Lefschetz powers**: whenever $k$ admits an algebra map to a
  finite field $L$ (in particular for every finite field $k$ and for $k = \mathbb{Z}$ via
  $\mathbb{F}_2$), both $K_0(\mathrm{Var}_{\mathrm{Spec}\,k})$ and $M_{\mathrm{Spec}\,k}$ are
  nontrivial commutative rings in which all natural powers $\mathbb{L}^d$ ($d \in \mathbb{N}$) and
  all integer powers $\mathbb{L}^m$ ($m \in \mathbb{Z}$) are pairwise distinct.

## Main declarations

- `AlgebraicGeometry.finite_rationalPoints`,
  `AlgebraicGeometry.isMotivicInvariant_numberOfRationalPoints`: finiteness and motivic invariance
  of $L$-rational point counts on `FiniteTypeOver (Spec (.of k))`.
- `AlgebraicGeometry.pointCountRingHom`, `AlgebraicGeometry.pointCountRingHom_unique`,
  `AlgebraicGeometry.two_le_card_of_finite_field`,
  `AlgebraicGeometry.localizedPointCountRingHom`,
  `AlgebraicGeometry.localizedPointCountRingHom_unique`: finite-field point-counting ring
  homomorphisms into $\mathbb{Z}$ and $\mathbb{Q}$ and their uniqueness.
- `AlgebraicGeometry.nontrivial_grothendieckRing_of_finite_field`,
  `AlgebraicGeometry.nontrivial_localizedMotivicRing_of_finite_field`,
  `AlgebraicGeometry.injective_lefschetzClass_pow`,
  `AlgebraicGeometry.injective_localizedLefschetzUnit_zpow`,
  `AlgebraicGeometry.injective_val_localizedLefschetzUnit_zpow`: non-degeneracy and injectivity of
  natural and integer powers of the Lefschetz motive.
- `AlgebraicGeometry.instNontrivialGrothendieckRingOfFiniteField`,
  `AlgebraicGeometry.instNontrivialLocalizedMotivicRingOfFiniteField`,
  `AlgebraicGeometry.instNontrivialGrothendieckRingSpecInt`,
  `AlgebraicGeometry.instNontrivialLocalizedMotivicRingSpecInt`,
  `AlgebraicGeometry.instNontrivialGrothendieckRingSpecULiftInt`,
  `AlgebraicGeometry.instNontrivialLocalizedMotivicRingSpecULiftInt`,
  `AlgebraicGeometry.exists_isMotivicInvariant_specInt`: `Nontrivial` instances over finite fields
  and $\mathrm{Spec}\,\mathbb{Z}$, and positive non-vacuity witness for `IsMotivicInvariant`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

section PointCounting

private lemma finite_algHom_of_finiteType {k A L : Type*} [CommSemiring k] [Semiring A]
    [Semiring L] [Algebra k A] [Algebra k L] [Algebra.FiniteType k A] [Finite L] :
    Finite (A →ₐ[k] L) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  refine Finite.of_injective (fun (φ : A →ₐ[k] L) (g : s) ↦ φ g.val) ?_
  intro φ₁ φ₂ h
  have hle : (⊤ : Subalgebra k A) ≤ AlgHom.equalizer φ₁ φ₂ := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro a ha
    exact congrFun h ⟨a, ha⟩
  ext a
  exact hle trivial

private lemma lift_spec_field_of_isPreimmersion {L : Type u} [Field L] {X Y : Scheme.{u}}
    (g : Y ⟶ X) [IsPreimmersion g] (x : Spec (.of L) ⟶ X) {y₀ : Y}
    (hy₀ : g y₀ = x (IsLocalRing.closedPoint L)) :
    ∃ y : Spec (.of L) ⟶ Y, y ≫ g = x := by
  have hbij : Function.Bijective (g.residueFieldMap y₀) :=
    (g.residueDegree_eq_one_iff y₀).mp (g.residueDegree_eq_one_of_surjectiveOnStalks y₀)
  have hiso : IsIso (g.residueFieldMap y₀) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  let β : Y.residueField y₀ ⟶ .of L :=
    inv (g.residueFieldMap y₀) ≫ (X.residueFieldCongr hy₀).hom ≫
      X.descResidueField (Scheme.stalkClosedPointTo x)
  refine ⟨Spec.map β ≫ Y.fromSpecResidueField y₀, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, Spec.map_comp_assoc,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]

/-- For a finite field $L$ over a commutative ring $k$ and any scheme $X$ of finite type over
$\mathrm{Spec}\,k$, the type of $L$-rational points
$\mathrm{Hom}_{\mathrm{Spec}\,k}(\mathrm{Spec}\,L, X)$ is finite. -/
theorem finite_rationalPoints {k : Type u} [CommRing k] (L : Type u) [Field L] [Finite L]
    [Algebra k L] (X : FiniteTypeOver (Spec (.of k))) :
    Finite {x : Spec (.of L) ⟶ X.left //
      x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k L))} := by
  classical
  let fX : X.left ⟶ Spec (.of k) := X.hom
  have hqc : QuasiCompact fX := inferInstanceAs (QuasiCompact X.hom)
  have hlft : LocallyOfFiniteType fX := inferInstanceAs (LocallyOfFiniteType X.hom)
  have hcomp : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace fX
  have hchart (p : X.left) :
      ∃ (R : CommRingCat.{u}) (g : Spec R ⟶ X.left),
        IsOpenImmersion g ∧ p ∈ Set.range g := by
    obtain ⟨R, g, hg, hp, -⟩ :=
      X.left.exists_affine_mem_range_and_range_subset (x := p) (U := ⊤) trivial
    exact ⟨R, g, hg, hp⟩
  choose R g hg hp using hchart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ Set.range (g p))
    (fun p ↦ (g p).isOpenEmbedding.isOpen_range)
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩)
  let φ (i : t) : CommRingCat.of k ⟶ R i.val := Spec.preimage (g i.val ≫ fX)
  let alg (i : t) : Algebra k (R i.val) := (φ i).hom.toAlgebra
  have hft (i : t) : @Algebra.FiniteType k (R i.val) _ _ (alg i) := by
    have hcomp_ft : LocallyOfFiniteType (Spec.map (φ i)) := by
      have : LocallyOfFiniteType (g i.val) :=
        have := hg i.val
        inferInstance
      rw [Spec.map_preimage]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ i)).mp hcomp_ft
  have hfin_sigma : Finite (Σ i : t, @AlgHom k (R i.val) L _ _ _ (alg i) _) := by
    refine @Finite.instSigma t (fun i ↦ @AlgHom k (R i.val) L _ _ _ (alg i) _) inferInstance ?_
    intro i
    let : Algebra k (R i.val) := alg i
    have : Algebra.FiniteType k (R i.val) := hft i
    exact finite_algHom_of_finiteType
  let p₀ : Spec (.of L) := IsLocalRing.closedPoint L
  have hmem (x : Spec (.of L) ⟶ X.left) : ∃ i : t, x p₀ ∈ Set.range (g i.val) := by
    have hx : x p₀ ∈ ⋃ p ∈ t, Set.range (g p) := ht trivial
    obtain ⟨p, hp_mem, hxp⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨⟨p, hp_mem⟩, hxp⟩
  let encodeAux (x : {x : Spec (.of L) ⟶ X.left //
        x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k L))})
      (i : t) (hi_mem : x.val p₀ ∈ Set.range (g i.val)) :
      @AlgHom k (R i.val) L _ _ _ (alg i) _ :=
    have hi_open : IsOpenImmersion (g i.val) := hg i.val
    have hsub : Set.range x.val ⊆ Set.range (g i.val) := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q p₀]
      exact hi_mem
    let y : Spec (.of L) ⟶ Spec (R i.val) := IsOpenImmersion.lift (g i.val) x.val hsub
    let ψ : R i.val ⟶ CommRingCat.of L := Spec.preimage y
    have hcomp_eq : φ i ≫ ψ = CommRingCat.ofHom (algebraMap k L) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
        IsOpenImmersion.lift_fac, x.property]
    { toRingHom := ψ.hom
      commutes' := fun c ↦ congr($hcomp_eq c) }
  let encode :
      {x : Spec (.of L) ⟶ X.left //
        x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k L))} →
      Σ i : t, @AlgHom k (R i.val) L _ _ _ (alg i) _ := fun x ↦
    ⟨(hmem x.val).choose, encodeAux x (hmem x.val).choose (hmem x.val).choose_spec⟩
  refine Finite.of_injective encode ?_
  intro x₁ x₂ heq
  have hi_eq : (hmem x₁.val).choose = (hmem x₂.val).choose := congrArg Sigma.fst heq
  let i : t := (hmem x₁.val).choose
  have hi_open : IsOpenImmersion (g i.val) := hg i.val
  have hmem₁ : x₁.val p₀ ∈ Set.range (g i.val) := (hmem x₁.val).choose_spec
  have hmem₂ : x₂.val p₀ ∈ Set.range (g i.val) := by
    have hs := (hmem x₂.val).choose_spec
    rwa [← hi_eq] at hs
  have halg_heq : HEq (encodeAux x₁ i hmem₁) (encodeAux x₂ i hmem₂) :=
    (Sigma.ext_iff.mp heq).2.trans (by
      have hcongr : ∀ (j : t) (hj : x₂.val p₀ ∈ Set.range (g j.val)), (hmem x₂.val).choose = j →
          HEq (encodeAux x₂ (hmem x₂.val).choose (hmem x₂.val).choose_spec)
              (encodeAux x₂ j hj) := by
        rintro _ _ rfl
        rfl
      exact hcongr i hmem₂ hi_eq.symm)
  have halg_eq : encodeAux x₁ i hmem₁ = encodeAux x₂ i hmem₂ := eq_of_heq halg_heq
  have hsub₁ : Set.range x₁.val ⊆ Set.range (g i.val) := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q p₀]
    exact hmem₁
  have hsub₂ : Set.range x₂.val ⊆ Set.range (g i.val) := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q p₀]
    exact hmem₂
  have hψ :
      (Spec.preimage (IsOpenImmersion.lift (g i.val) x₁.val hsub₁)).hom =
        (Spec.preimage (IsOpenImmersion.lift (g i.val) x₂.val hsub₂)).hom :=
    congrArg AlgHom.toRingHom halg_eq
  have hy :
      IsOpenImmersion.lift (g i.val) x₁.val hsub₁ =
          IsOpenImmersion.lift (g i.val) x₂.val hsub₂ := by
    rw [← Spec.map_preimage (IsOpenImmersion.lift (g i.val) x₁.val hsub₁),
      ← Spec.map_preimage (IsOpenImmersion.lift (g i.val) x₂.val hsub₂)]
    congr 1
    exact CommRingCat.hom_ext hψ
  apply Subtype.ext
  rw [← IsOpenImmersion.lift_fac (g i.val) x₁.val hsub₁,
    ← IsOpenImmersion.lift_fac (g i.val) x₂.val hsub₂, hy]

private noncomputable def scissorRationalPointsEquiv {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Algebra k L] {X Z U : FiniteTypeOver (Spec (.of k))} (i : Z ⟶ X) (j : U ⟶ X)
    (hi : IsClosedImmersion i.left) (hj : IsOpenImmersion j.left)
    (hdisj : Disjoint (Set.range i.left) (Set.range j.left))
    (hcov : Set.range i.left ∪ Set.range j.left = Set.univ) :
    {z : Spec (.of L) ⟶ Z.left // z ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k L))} ⊕
        {u : Spec (.of L) ⟶ U.left // u ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃
      {x : Spec (.of L) ⟶ X.left // x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k L))} := by
  classical
  let sL : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let p₀ : Spec (.of L) := IsLocalRing.closedPoint L
  let fwd :
      {z : Spec (.of L) ⟶ Z.left // z ≫ Z.hom = sL} ⊕
          {u : Spec (.of L) ⟶ U.left // u ≫ U.hom = sL} →
        {x : Spec (.of L) ⟶ X.left // x ≫ X.hom = sL} :=
    Sum.elim
      (fun z ↦ ⟨z.val ≫ i.left, by rw [Category.assoc, MorphismProperty.Over.w i, z.property]⟩)
      (fun u ↦ ⟨u.val ≫ j.left, by rw [Category.assoc, MorphismProperty.Over.w j, u.property]⟩)
  refine Equiv.ofBijective fwd ⟨?_, ?_⟩
  · rintro (z₁ | u₁) (z₂ | u₂) heq
    · congr 1
      apply Subtype.ext
      exact (cancel_mono i.left).mp (congrArg Subtype.val heq)
    · exfalso
      have hpt : i.left (z₁.val p₀) = j.left (u₂.val p₀) :=
        congrArg (fun x ↦ x.val p₀) heq
      exact Set.disjoint_left.mp hdisj ⟨z₁.val p₀, rfl⟩ ⟨u₂.val p₀, hpt.symm⟩
    · exfalso
      have hpt : j.left (u₁.val p₀) = i.left (z₂.val p₀) :=
        congrArg (fun x ↦ x.val p₀) heq
      exact Set.disjoint_left.mp hdisj ⟨z₂.val p₀, hpt.symm⟩ ⟨u₁.val p₀, rfl⟩
    · congr 1
      apply Subtype.ext
      exact (cancel_mono j.left).mp (congrArg Subtype.val heq)
  · intro x
    have hx_mem : x.val p₀ ∈ Set.range i.left ∪ Set.range j.left := by
      rw [hcov]
      trivial
    rcases hx_mem with ⟨z₀, hz₀⟩ | ⟨u₀, hu₀⟩
    · obtain ⟨z, hz⟩ := lift_spec_field_of_isPreimmersion i.left x.val hz₀
      refine ⟨Sum.inl ⟨z, ?_⟩, Subtype.ext hz⟩
      rw [← MorphismProperty.Over.w i, ← Category.assoc, hz, x.property]
    · obtain ⟨u, hu⟩ := lift_spec_field_of_isPreimmersion j.left x.val hu₀
      refine ⟨Sum.inr ⟨u, ?_⟩, Subtype.ext hu⟩
      rw [← MorphismProperty.Over.w j, ← Category.assoc, hu, x.property]

/-- Over a commutative ring $k$ and a finite field $L$ equipped with a $k$-algebra structure,
counting $L$-rational points $X \mapsto |X(L)| \in \mathbb{Z}$ defines a motivic invariant on
`FiniteTypeOver (Spec (.of k))`. -/
theorem isMotivicInvariant_numberOfRationalPoints {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] :
    IsMotivicInvariant
      (fun X : FiniteTypeOver (Spec (.of k)) ↦
        ((X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L : ℤ)) := by
  have hiso_eq :
      ∀ {X Y : FiniteTypeOver (Spec (.of k))} (e : X ≅ Y),
        (X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L =
          (Y.hom : Y.left ⟶ Spec (.of k)).numberOfRationalPoints L := by
    intro X Y e
    rw [Scheme.Hom.numberOfRationalPoints_def, Scheme.Hom.numberOfRationalPoints_def]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val ≫ e.hom.left, by
          rw [Category.assoc, MorphismProperty.Over.w e.hom, x.property]⟩
        invFun := fun y ↦ ⟨y.val ≫ e.inv.left, by
          rw [Category.assoc, MorphismProperty.Over.w e.inv, y.property]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          dsimp only
          have hid : e.hom.left ≫ e.inv.left = 𝟙 (X.left : Scheme.{u}) := by
            rw [← MorphismProperty.Comma.comp_left, Iso.hom_inv_id]
            rfl
          rw [Category.assoc, hid]
          exact Category.comp_id (x.val : Spec (.of L) ⟶ X.left)
        right_inv := fun y ↦ Subtype.ext <| by
          dsimp only
          have hid : e.inv.left ≫ e.hom.left = 𝟙 (Y.left : Scheme.{u}) := by
            rw [← MorphismProperty.Comma.comp_left, Iso.inv_hom_id]
            rfl
          rw [Category.assoc, hid]
          exact Category.comp_id (y.val : Spec (.of L) ⟶ Y.left) }
  rw [isMotivicInvariant_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcard :
        ((FiniteTypeOver.base (Spec (.of k))).hom :
          (FiniteTypeOver.base (Spec (.of k))).left ⟶ Spec (.of k)).numberOfRationalPoints L =
          1 := by
      rw [Scheme.Hom.numberOfRationalPoints_def]
      exact @Nat.card_unique _
        ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap k L)), Category.comp_id _⟩⟩
        ⟨fun x y ↦ Subtype.ext <| by
          have hx : (x.val : Spec (.of L) ⟶ Spec (.of k)) =
              Spec.map (CommRingCat.ofHom (algebraMap k L)) :=
            (Category.comp_id (x.val : Spec (.of L) ⟶ Spec (.of k))).symm.trans x.property
          have hy : (y.val : Spec (.of L) ⟶ Spec (.of k)) =
              Spec.map (CommRingCat.ofHom (algebraMap k L)) :=
            (Category.comp_id (y.val : Spec (.of L) ⟶ Spec (.of k))).symm.trans y.property
          exact hx.trans hy.symm⟩
    exact_mod_cast hcard
  · intro E hE
    have hcard :
        (E.hom : E.left ⟶ Spec (.of k)).numberOfRationalPoints L = 0 := by
      rw [Scheme.Hom.numberOfRationalPoints_def]
      exact @Nat.card_of_isEmpty _ ⟨fun x ↦ hE.false (x.val (IsLocalRing.closedPoint L))⟩
    exact_mod_cast hcard
  · intro X Y ⟨e⟩
    exact congrArg Nat.cast (hiso_eq e)
  · intro X Z U i j hi hj hdisj hcov
    have hcard :
        (X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L =
          (Z.hom : Z.left ⟶ Spec (.of k)).numberOfRationalPoints L +
            (U.hom : U.left ⟶ Spec (.of k)).numberOfRationalPoints L := by
      rw [Scheme.Hom.numberOfRationalPoints_def, Scheme.Hom.numberOfRationalPoints_def,
        Scheme.Hom.numberOfRationalPoints_def]
      exact (Nat.card_congr (scissorRationalPointsEquiv L i j hi hj hdisj hcov)).symm.trans
        (@Nat.card_sum _ _ (finite_rationalPoints L Z) (finite_rationalPoints L U))
    exact_mod_cast hcard
  · intro P X Y p₁ p₂ hp
    let isoP : P.left ≅ (FiniteTypeOver.pullbackObj X Y).left := hp.isoPullback
    let eP : P ≅ FiniteTypeOver.pullbackObj X Y :=
      MorphismProperty.Over.isoMk isoP <| by
        change hp.isoPullback.hom ≫ pullback.fst X.hom Y.hom ≫ X.hom = P.hom
        rw [← Category.assoc, hp.isoPullback_hom_fst, MorphismProperty.Over.w p₁]
    have hmul :
        (P.hom : P.left ⟶ Spec (.of k)).numberOfRationalPoints L =
          (X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L *
            (Y.hom : Y.left ⟶ Spec (.of k)).numberOfRationalPoints L := by
      rw [hiso_eq eP]
      exact Scheme.Hom.numberOfRationalPoints_pullback (X.hom : X.left ⟶ Spec (.of k))
        (Y.hom : Y.left ⟶ Spec (.of k))
    exact_mod_cast hmul

/-- The finite-field rational-point counting ring homomorphism
$\#_L : K_0(\mathrm{Var}_{\mathrm{Spec}\,k}) \longrightarrow \mathbb{Z}$ sending
$[X] \mapsto |X(L)|$. -/
noncomputable def pointCountRingHom (k L : Type u) [CommRing k] [Field L] [Finite L]
    [Algebra k L] : GrothendieckRing (Spec (.of k)) →+* ℤ :=
  (grothendieckRingLiftEquiv (Spec (.of k)) ℤ).symm
    ⟨fun X ↦ ((X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L : ℤ),
      isMotivicInvariant_numberOfRationalPoints L⟩

/-- Definitional unfolding of `pointCountRingHom k L` via `(grothendieckRingLiftEquiv _ ℤ).symm`
applied to $L$-rational point counts. -/
lemma pointCountRingHom_def (k L : Type u) [CommRing k] [Field L] [Finite L] [Algebra k L] :
    pointCountRingHom k L =
      (grothendieckRingLiftEquiv (Spec (.of k)) ℤ).symm
        ⟨fun X ↦ ((X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L : ℤ),
          isMotivicInvariant_numberOfRationalPoints L⟩ :=
  rfl

/-- Evaluating `pointCountRingHom k L` on $[X]$ gives the $L$-rational point count
$|X(L)| \in \mathbb{Z}$. -/
@[simp, grind =]
theorem pointCountRingHom_grothendieckClass {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Finite L] [Algebra k L] (X : FiniteTypeOver (Spec (.of k))) :
    pointCountRingHom k L (grothendieckClass X) =
      ((X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L : ℤ) :=
  grothendieckRingLiftEquiv_symm_apply_grothendieckClass _ X

/-- Relative affine $n$-space $\mathbb{A}^n_{\mathrm{Spec}\,k}$ has $|L|^n$ $L$-rational points. -/
@[simp, grind =]
theorem numberOfRationalPoints_affineSpace {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Algebra k L] (n : ℕ) :
    (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)).numberOfRationalPoints L =
      Nat.card L ^ n := by
  let : (Spec (.of L)).Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap k L))⟩
  have heq :
      {x : Spec (.of L) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) //
          x ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) =
            Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃
        (Fin n → L) :=
    (Equiv.subtypeEquivRight fun x ↦ ⟨fun h ↦ ⟨h⟩, fun h ↦ h.comp_over⟩).trans <|
      (AffineSpace.homOverEquiv (n := ULift.{u} (Fin n)) (S := Spec (.of k))
        (X := Spec (.of L))).trans <|
      Equiv.arrowCongr Equiv.ulift
        (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.toEquiv
  rw [Scheme.Hom.numberOfRationalPoints_def]
  exact (Nat.card_congr heq).trans (by rw [Nat.card_fun, Nat.card_fin])

/-- On relative affine $n$-space $\mathbb{A}^n_{\mathrm{Spec}\,k}$, the point-counting homomorphism
takes the value $|L|^n \in \mathbb{Z}$. -/
theorem pointCountRingHom_affineSpace {k : Type u} [CommRing k] (L : Type u) [Field L] [Finite L]
    [Algebra k L] (n : ℕ) :
    pointCountRingHom k L (grothendieckClass (FiniteTypeOver.affineSpace n (Spec (.of k)))) =
      (Nat.card L : ℤ) ^ n := by
  simp

/-- `pointCountRingHom` sends the Lefschetz motive $\mathbb{L}_{\mathrm{Spec}\,k}$ to
$|L| \in \mathbb{Z}$. -/
@[simp, grind =]
theorem pointCountRingHom_lefschetzClass {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Finite L] [Algebra k L] :
    pointCountRingHom k L (lefschetzClass (Spec (.of k))) = (Nat.card L : ℤ) := by
  rw [lefschetzClass_def, pointCountRingHom_affineSpace, pow_one]

/-- `pointCountRingHom` sends the multiplicative group class $[\mathbb{G}_{m, k}]$ to
$|L| - 1 \in \mathbb{Z}$. -/
theorem pointCountRingHom_multiplicativeGroupOver {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] :
    pointCountRingHom k L (grothendieckClass (multiplicativeGroupOver k)) =
      (Nat.card L : ℤ) - 1 := by
  rw [grothendieckClass_multiplicativeGroupOver, map_sub, map_one, pointCountRingHom_lefschetzClass]

/-- `pointCountRingHom k L` is the unique ring homomorphism
$K_0(\mathrm{Var}_{\mathrm{Spec}\,k}) \longrightarrow \mathbb{Z}$ sending $[X]$ to $|X(L)|$ for
every finite-type $\mathrm{Spec}\,k$-scheme $X$. -/
theorem pointCountRingHom_unique {k : Type u} [CommRing k] (L : Type u) [Field L] [Finite L]
    [Algebra k L] {φ : GrothendieckRing (Spec (.of k)) →+* ℤ}
    (hφ : ∀ X : FiniteTypeOver (Spec (.of k)),
      φ (grothendieckClass X) =
        ((X.hom : X.left ⟶ Spec (.of k)).numberOfRationalPoints L : ℤ)) :
    φ = pointCountRingHom k L := by
  ext X
  rw [hφ X, pointCountRingHom_grothendieckClass]

/-- Every finite field has cardinality at least $2$. -/
theorem two_le_card_of_finite_field (L : Type*) [Field L] [Finite L] : 2 ≤ Nat.card L :=
  Finite.one_lt_card

/-- Extension of the finite-field rational-point counting homomorphism to the localized motivic ring
$\#_L^{\mathrm{loc}} : M_{\mathrm{Spec}\,k} \longrightarrow \mathbb{Q}$, sending
$\mathbb{L}_{\mathrm{Spec}\,k}^{-1}$ to $|L|^{-1} \in \mathbb{Q}$. -/
noncomputable def localizedPointCountRingHom (k L : Type u) [CommRing k] [Field L] [Finite L]
    [Algebra k L] : LocalizedMotivicRing (Spec (.of k)) →+* ℚ :=
  IsLocalization.Away.lift (lefschetzClass (Spec (.of k)))
    (g := (Int.castRingHom ℚ).comp (pointCountRingHom k L)) <| by
      rw [RingHom.comp_apply, pointCountRingHom_lefschetzClass]
      change IsUnit (Nat.card L : ℚ)
      refine IsUnit.mk0 _ ?_
      have h2 : (2 : ℚ) ≤ Nat.card L := by exact_mod_cast two_le_card_of_finite_field L
      linarith

/-- Definitional unfolding of `localizedPointCountRingHom k L` via `IsLocalization.Away.lift` at
`lefschetzClass (Spec (.of k))`. -/
lemma localizedPointCountRingHom_def (k L : Type u) [CommRing k] [Field L] [Finite L]
    [Algebra k L] :
    localizedPointCountRingHom k L =
      IsLocalization.Away.lift (lefschetzClass (Spec (.of k)))
        (g := (Int.castRingHom ℚ).comp (pointCountRingHom k L)) (by
          rw [RingHom.comp_apply, pointCountRingHom_lefschetzClass]
          change IsUnit (Nat.card L : ℚ)
          refine IsUnit.mk0 _ ?_
          have h2 : (2 : ℚ) ≤ Nat.card L := by exact_mod_cast two_le_card_of_finite_field L
          linarith) :=
  rfl

/-- `localizedPointCountRingHom k L` extends `pointCountRingHom k L` along the localization map from
`GrothendieckRing (Spec (.of k))`. -/
@[simp, grind =]
theorem localizedPointCountRingHom_algebraMap {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Finite L] [Algebra k L] (x : GrothendieckRing (Spec (.of k))) :
    localizedPointCountRingHom k L
        (algebraMap (GrothendieckRing (Spec (.of k)))
          (LocalizedMotivicRing (Spec (.of k))) x) =
      (pointCountRingHom k L x : ℚ) := by
  rw [localizedPointCountRingHom_def]
  exact IsLocalization.Away.lift_eq (S := LocalizedMotivicRing (Spec (.of k)))
    (lefschetzClass (Spec (.of k))) _ x

/-- `localizedPointCountRingHom k L` maps the Lefschetz unit $\mathbb{L}_{\mathrm{Spec}\,k}$ to
$|L| \in \mathbb{Q}$. -/
theorem localizedPointCountRingHom_localizedLefschetzUnit {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] :
    localizedPointCountRingHom k L (localizedLefschetzUnit (Spec (.of k))) = (Nat.card L : ℚ) := by
  simp

/-- `localizedPointCountRingHom k L` maps `IsLocalization.Away.invSelf (lefschetzClass _)` to
$|L|^{-1} \in \mathbb{Q}$. -/
@[simp, grind =]
theorem localizedPointCountRingHom_invSelf_lefschetzClass {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] :
    localizedPointCountRingHom k L
        (IsLocalization.Away.invSelf (R := GrothendieckRing (Spec (.of k)))
          (S := LocalizedMotivicRing (Spec (.of k))) (lefschetzClass (Spec (.of k)))) =
      (Nat.card L : ℚ)⁻¹ := by
  rw [← val_inv_localizedLefschetzUnit]
  have hmul :
      localizedPointCountRingHom k L (localizedLefschetzUnit (Spec (.of k))) *
          localizedPointCountRingHom k L
            (((localizedLefschetzUnit (Spec (.of k)))⁻¹ :
              (LocalizedMotivicRing (Spec (.of k)))ˣ) :
              LocalizedMotivicRing (Spec (.of k))) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [localizedPointCountRingHom_localizedLefschetzUnit] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- `localizedPointCountRingHom k L` maps the inverse Lefschetz unit
$\mathbb{L}_{\mathrm{Spec}\,k}^{-1}$ to $|L|^{-1} \in \mathbb{Q}$. -/
theorem localizedPointCountRingHom_localizedLefschetzUnit_inv {k : Type u} [CommRing k]
    (L : Type u) [Field L] [Finite L] [Algebra k L] :
    localizedPointCountRingHom k L
        (((localizedLefschetzUnit (Spec (.of k)))⁻¹ :
          (LocalizedMotivicRing (Spec (.of k)))ˣ) :
          LocalizedMotivicRing (Spec (.of k))) =
      (Nat.card L : ℚ)⁻¹ := by
  simp

/-- `localizedPointCountRingHom k L` is the unique ring homomorphism
$M_{\mathrm{Spec}\,k} \longrightarrow \mathbb{Q}$ extending `pointCountRingHom k L` along the
localization map $K_0(\mathrm{Var}_{\mathrm{Spec}\,k}) \longrightarrow M_{\mathrm{Spec}\,k}$. -/
theorem localizedPointCountRingHom_unique {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Finite L] [Algebra k L] {ψ : LocalizedMotivicRing (Spec (.of k)) →+* ℚ}
    (hψ : ∀ x : GrothendieckRing (Spec (.of k)),
      ψ (algebraMap (GrothendieckRing (Spec (.of k)))
        (LocalizedMotivicRing (Spec (.of k))) x) = (pointCountRingHom k L x : ℚ)) :
    ψ = localizedPointCountRingHom k L :=
  localizedMotivicRing_hom_ext fun x ↦ by
    rw [hψ x, localizedPointCountRingHom_algebraMap]

/-- Whenever $k$ admits a $k$-algebra map to a finite field $L$, the Grothendieck ring
$K_0(\mathrm{Var}_{\mathrm{Spec}\,k})$ is nontrivial. -/
theorem nontrivial_grothendieckRing_of_finite_field {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] :
    Nontrivial (GrothendieckRing (Spec (.of k))) :=
  (pointCountRingHom k L).domain_nontrivial

/-- Whenever $k$ admits a $k$-algebra map to a finite field $L$, the localized motivic ring
$M_{\mathrm{Spec}\,k}$ is nontrivial. -/
theorem nontrivial_localizedMotivicRing_of_finite_field {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] :
    Nontrivial (LocalizedMotivicRing (Spec (.of k))) :=
  (localizedPointCountRingHom k L).domain_nontrivial

/-- Whenever $k$ admits a $k$-algebra map to a finite field $L$, the natural-number powers
$d \mapsto \mathbb{L}_{\mathrm{Spec}\,k}^d$ in $K_0(\mathrm{Var}_{\mathrm{Spec}\,k})$ are pairwise
distinct. -/
theorem injective_lefschetzClass_pow {k : Type u} [CommRing k] (L : Type u) [Field L] [Finite L]
    [Algebra k L] :
    Function.Injective (fun d : ℕ ↦ lefschetzClass (Spec (.of k)) ^ d) := by
  intro d₁ d₂ h
  have hval := congrArg (pointCountRingHom k L) h
  simp only [map_pow, pointCountRingHom_lefschetzClass] at hval
  have hq : (Nat.card L : ℚ) ^ d₁ = (Nat.card L : ℚ) ^ d₂ := by exact_mod_cast hval
  have h1 : (1 : ℚ) < Nat.card L := by
    have h2 : (2 : ℚ) ≤ Nat.card L := by exact_mod_cast two_le_card_of_finite_field L
    linarith
  exact (pow_right_strictMono₀ h1).injective hq

private lemma localizedPointCountRingHom_zpow_unit {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Finite L] [Algebra k L] (m : ℤ) :
    localizedPointCountRingHom k L
        ((localizedLefschetzUnit (Spec (.of k)) ^ m :
          (LocalizedMotivicRing (Spec (.of k)))ˣ) : LocalizedMotivicRing (Spec (.of k))) =
      (Nat.card L : ℚ) ^ m := by
  cases m with
  | ofNat n =>
    simp [zpow_natCast]
  | negSucc n =>
    rw [zpow_negSucc]
    have hmul :
        localizedPointCountRingHom k L
            (((localizedLefschetzUnit (Spec (.of k))) ^ (n + 1) :
              (LocalizedMotivicRing (Spec (.of k)))ˣ) :
              LocalizedMotivicRing (Spec (.of k))) *
          localizedPointCountRingHom k L
            ((((localizedLefschetzUnit (Spec (.of k))) ^ (n + 1))⁻¹ :
              (LocalizedMotivicRing (Spec (.of k)))ˣ) :
              LocalizedMotivicRing (Spec (.of k))) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [Units.val_pow_eq_pow_val, map_pow,
      localizedPointCountRingHom_localizedLefschetzUnit] at hmul
    rw [eq_inv_of_mul_eq_one_right hmul, zpow_negSucc]

/-- Whenever $k$ admits a $k$-algebra map to a finite field $L$, all integer powers
$m \mapsto \mathbb{L}_{\mathrm{Spec}\,k}^m$ in $M_{\mathrm{Spec}\,k}^\times$ are pairwise
distinct. -/
theorem injective_localizedLefschetzUnit_zpow {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Finite L] [Algebra k L] :
    Function.Injective (fun m : ℤ ↦ localizedLefschetzUnit (Spec (.of k)) ^ m) := by
  intro m₁ m₂ h
  have hval := congrArg (fun u : (LocalizedMotivicRing (Spec (.of k)))ˣ ↦
    localizedPointCountRingHom k L (u : LocalizedMotivicRing (Spec (.of k)))) h
  dsimp only at hval
  rw [localizedPointCountRingHom_zpow_unit L m₁,
    localizedPointCountRingHom_zpow_unit L m₂] at hval
  have h1 : (1 : ℚ) < Nat.card L := by
    have h2 : (2 : ℚ) ≤ Nat.card L := by exact_mod_cast two_le_card_of_finite_field L
    linarith
  exact (zpow_right_strictMono₀ h1).injective hval

/-- Whenever $k$ admits a $k$-algebra map to a finite field $L$, the coerced integer powers
$m \mapsto (\mathbb{L}_{\mathrm{Spec}\,k}^m : M_{\mathrm{Spec}\,k})$ in the localized motivic ring
are pairwise distinct. -/
theorem injective_val_localizedLefschetzUnit_zpow {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Finite L] [Algebra k L] :
    Function.Injective (fun m : ℤ ↦
      ((localizedLefschetzUnit (Spec (.of k)) ^ m :
        (LocalizedMotivicRing (Spec (.of k)))ˣ) : LocalizedMotivicRing (Spec (.of k)))) :=
  Units.val_injective.comp (injective_localizedLefschetzUnit_zpow L)

/-- Over any finite field $k$, the Grothendieck ring $K_0(\mathrm{Var}_{\mathrm{Spec}\,k})$ is
nontrivial. -/
instance instNontrivialGrothendieckRingOfFiniteField (k : Type u) [Field k] [Finite k] :
    Nontrivial (GrothendieckRing (Spec (.of k))) :=
  nontrivial_grothendieckRing_of_finite_field k

/-- Over any finite field $k$, the localized motivic ring $M_{\mathrm{Spec}\,k}$ is nontrivial. -/
instance instNontrivialLocalizedMotivicRingOfFiniteField (k : Type u) [Field k] [Finite k] :
    Nontrivial (LocalizedMotivicRing (Spec (.of k))) :=
  nontrivial_localizedMotivicRing_of_finite_field k

/-- Unconditional nontriviality of $K_0(\mathrm{Var}_{\mathrm{Spec}\,\mathbb{Z}})$, witnessed by
counting $\mathbb{F}_2$-rational points. -/
instance instNontrivialGrothendieckRingSpecInt :
    Nontrivial (GrothendieckRing (Spec (.of ℤ))) :=
  nontrivial_grothendieckRing_of_finite_field (ZMod 2)

/-- Unconditional nontriviality of the localized motivic ring
$M_{\mathrm{Spec}\,\mathbb{Z}} = K_0(\mathrm{Var}_{\mathrm{Spec}\,\mathbb{Z}})[\mathbb{L}^{-1}]$,
witnessed by $\mathbb{F}_2$-rational point realization into $\mathbb{Q}$. -/
instance instNontrivialLocalizedMotivicRingSpecInt :
    Nontrivial (LocalizedMotivicRing (Spec (.of ℤ))) :=
  nontrivial_localizedMotivicRing_of_finite_field (ZMod 2)

/-- Unconditional nontriviality of $K_0(\mathrm{Var}_{\mathrm{Spec}(\mathrm{ULift}\,\mathbb{Z})})$
in any universe `u`, witnessed via `ULift.{u} (ZMod 2)`. -/
instance instNontrivialGrothendieckRingSpecULiftInt :
    Nontrivial (GrothendieckRing (Spec (.of (ULift.{u} ℤ)))) := by
  let : Algebra (ULift.{u} ℤ) (ULift.{u} (ZMod 2)) :=
    ((Int.castRingHom (ULift.{u} (ZMod 2))).comp ULift.ringEquiv.toRingHom).toAlgebra
  exact nontrivial_grothendieckRing_of_finite_field (ULift.{u} (ZMod 2))

/-- Unconditional nontriviality of $M_{\mathrm{Spec}(\mathrm{ULift}\,\mathbb{Z})}$ in any universe
`u`, witnessed via `ULift.{u} (ZMod 2)`. -/
instance instNontrivialLocalizedMotivicRingSpecULiftInt :
    Nontrivial (LocalizedMotivicRing (Spec (.of (ULift.{u} ℤ)))) := by
  let : Algebra (ULift.{u} ℤ) (ULift.{u} (ZMod 2)) :=
    ((Int.castRingHom (ULift.{u} (ZMod 2))).comp ULift.ringEquiv.toRingHom).toAlgebra
  exact nontrivial_localizedMotivicRing_of_finite_field (ULift.{u} (ZMod 2))

/-- Domain-authentic positive non-vacuity witness: there exists a $\mathbb{Z}$-valued motivic
invariant on `FiniteTypeOver (Spec (.of ℤ))`. -/
theorem exists_isMotivicInvariant_specInt :
    ∃ μ : FiniteTypeOver (Spec (.of ℤ)) → ℤ, IsMotivicInvariant μ :=
  ⟨fun X ↦ ((X.hom : X.left ⟶ Spec (.of ℤ)).numberOfRationalPoints (ZMod 2) : ℤ),
    isMotivicInvariant_numberOfRationalPoints (ZMod 2)⟩

end PointCounting

end AlgebraicGeometry
