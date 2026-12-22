module

public import PaperLib.AlgebraicGeometry.Analytification.Affine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.AlgebraicGeometry.Gluing.Pushout

import TauCeti.AlgebraicGeometry.Gluing.Separated

/-!
# Analytification of Closed Immersions, Fiber Products, and Separatedness

Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero inversion,
we prove that closed immersions over `Spec K` induce closed embeddings on analytifications, fiber
products over `Spec K` commute with analytification up to canonical homeomorphism, separated
`Spec K`-schemes have Hausdorff (`T₂`) analytifications, and the affine line with doubled origin
`doubledOriginLine K` is locally of finite type, non-separated, and has non-Hausdorff
analytification over any nontrivially normed field `K`.

## Main declarations

- `AlgebraicGeometry.Scheme.Hom.range_analytificationMap_of_isClosedImmersion`: characterizes the
  image of `i.analytificationMap` for a closed immersion `i` over `Spec K` as the preimage of
  `Set.range i` under `toScheme`.
- `AlgebraicGeometry.Scheme.Hom.isClosedEmbedding_analytificationMap`: closed immersions over
  `Spec K` induce closed topological embeddings on analytifications.
- `AlgebraicGeometry.Scheme.instOverPullback`: canonical `Scheme.Over` structure on a fiber product
  `Limits.pullback f g`.
- `AlgebraicGeometry.Scheme.Analytification.pullbackEquiv`,
  `AlgebraicGeometry.Scheme.Analytification.pullbackHomeomorph`: canonical bijection and
  homeomorphism between `(Limits.pullback f g).Analytification K` and the fiber product of
  `X.Analytification K` and `Y.Analytification K` over `S.Analytification K`.
- `AlgebraicGeometry.Scheme.Analytification.prodOverEquiv`,
  `AlgebraicGeometry.Scheme.Analytification.prodOverHomeomorph`: canonical bijection and
  homeomorphism between `(Limits.pullback (X ↘ Spec K) (Y ↘ Spec K)).Analytification K` and
  `X.Analytification K × Y.Analytification K`.
- `AlgebraicGeometry.Scheme.Hom.isClosed_diagonal_fiber_of_isSeparated`: separated morphisms over
  `Spec K` have closed relative diagonal on analytifications.
- `AlgebraicGeometry.Scheme.Analytification.instT2SpaceOfIsSeparated`: separated `Spec K`-schemes
  have Hausdorff (`T₂`) analytifications.
- `AlgebraicGeometry.doubledOriginLine`,
  `AlgebraicGeometry.instLocallyOfFiniteTypeDoubledOriginLine`,
  `AlgebraicGeometry.not_isSeparated_doubledOriginLine`,
  `AlgebraicGeometry.not_t2Space_analytification_doubledOriginLine`: the doubled-origin affine line
  over `Spec K` is locally of finite type, non-separated, and has non-Hausdorff analytification
  over any nontrivially normed field `K`.
- `AlgebraicGeometry.t2Space_analytification_affineLine_complex`,
  `AlgebraicGeometry.not_t2Space_analytification_doubledOriginLine_complex`,
  `AlgebraicGeometry.nontrivial_analytification_doubledOriginLine_complex`: complex Hausdorffness,
  non-Hausdorffness, and non-vacuity witnesses.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

/-! ### Closed immersions -/

namespace Scheme.Hom

section ClosedImmersionRange

private theorem evalTop_eq_zero_of_toScheme_mem_range {K : Type u} [Field K] {Z X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {i : Z ⟶ X} {p : X.Analytification K}
    (hp : p.toScheme ∈ Set.range i) {s : Γ(X, ⊤)} (hs : i.appTop s = 0) : p.evalTop s = 0 := by
  by_contra hne
  obtain ⟨z, hz⟩ := hp
  have hz_mem : z ∈ i ⁻¹ᵁ X.basicOpen s := show i z ∈ X.basicOpen s from
    hz.symm ▸ (Scheme.Analytification.toScheme_mem_basicOpen_top_iff p s).mpr hne
  rw [Scheme.preimage_basicOpen_top, hs, Scheme.basicOpen_zero] at hz_mem
  exact hz_mem

variable {K : Type u} [Field K] {Z X : Scheme.{u}}
  [Scheme.Over Z (Spec (.of K))] [Scheme.Over X (Spec (.of K))]

private instance instIsOverMorphismRestrict (f : Z ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))]
    (U : X.Opens) : Scheme.Hom.IsOver (f ∣_ U) (Spec (.of K)) where
  comp_over := by
    change (f ∣_ U) ≫ (U.ι ≫ (X ↘ Spec (.of K))) = (f ⁻¹ᵁ U).ι ≫ (Z ↘ Spec (.of K))
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over]

private theorem exists_lift_of_ker_appTop_le_evalTop [IsAffine X] (i : Z ⟶ X)
    [IsClosedImmersion i] [Scheme.Hom.IsOver i (Spec (.of K))] (p : X.Analytification K)
    (hvan : ∀ s : Γ(X, ⊤), i.appTop s = 0 → p.evalTop s = 0) :
    p ∈ Set.range (i.analytificationMap (K := K)) := by
  have hker_top : RingHom.ker i.appTop.hom ≤ RingHom.ker p.hom.appTop.hom := fun s hs ↦ by
    have hev : p.evalTop s = 0 := hvan s hs
    rw [Scheme.Analytification.evalTop_apply] at hev
    exact RingHom.mem_ker.mpr ((ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of K)).hom).1 (hev.trans (map_zero _).symm))
  have hker : i.ker ≤ p.hom.ker := by
    rw [Scheme.ker_of_isAffine i, Scheme.ker_of_isAffine p.hom]
    exact Scheme.IdealSheafData.le_of_isAffine (by simpa using hker_top)
  refine ⟨Scheme.Analytification.mk (IsClosedImmersion.lift i p.hom hker) ?_,
    Scheme.Analytification.ext (IsClosedImmersion.lift_fac i p.hom hker)⟩
  rw [← comp_over i (Spec (.of K)), ← Category.assoc, IsClosedImmersion.lift_fac, p.over]

/-- Over a field `K`, the image of `i.analytificationMap` for a closed immersion `i : Z ⟶ X` over
`Spec K` consists precisely of those `K`-points of `X` whose underlying Zariski point lies in
`Set.range i`. -/
theorem range_analytificationMap_of_isClosedImmersion (i : Z ⟶ X) [IsClosedImmersion i]
    [Scheme.Hom.IsOver i (Spec (.of K))] :
    Set.range (i.analytificationMap (K := K)) =
      { p : X.Analytification K | p.toScheme ∈ Set.range i } := by
  ext p
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ ⟨q.toScheme, (Scheme.Analytification.toScheme_analytificationMap
    i q).symm⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  have hp_top : p.toScheme ∈ (⊤ : X.Opens) := trivial
  rw [← iSup_affineOpens_eq_top X, Opens.mem_iSup] at hp_top
  obtain ⟨U, hpU⟩ := hp_top
  have _ : IsAffine U.val := U.property
  have hpU_range : p ∈ Set.range (U.val.ι.analytificationMap (K := K)) := by
    rw [U.val.ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
      Scheme.Opens.opensRange_ι]; exact hpU
  obtain ⟨pU, rfl⟩ := hpU_range
  have hzU : z ∈ i ⁻¹ᵁ U.val := by change i z ∈ U.val; rwa [hz]
  let zU : (i ⁻¹ᵁ U.val : Scheme.{u}) := ⟨z, hzU⟩
  have hpU_mem : pU.toScheme ∈ Set.range (i ∣_ U.val) := by
    refine ⟨zU, U.val.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply (i ∣_ U.val) U.val.ι zU, morphismRestrict_ι, Scheme.Hom.comp_apply,
      Scheme.Opens.ι_apply, hz, Scheme.Analytification.toScheme_analytificationMap]
  obtain ⟨qU, hqU⟩ := exists_lift_of_ker_appTop_le_evalTop (i ∣_ U.val) pU
    fun s hs ↦ evalTop_eq_zero_of_toScheme_mem_range hpU_mem hs
  refine ⟨(i ⁻¹ᵁ U.val).ι.analytificationMap qU, ?_⟩
  rw [← hqU]; ext1; simp only [analytificationMap_hom, Category.assoc, morphismRestrict_ι]

end ClosedImmersionRange

section ClosedImmersionTopology

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K] {Z X : Scheme.{u}}
  [Scheme.Over Z (Spec (.of K))] [Scheme.Over X (Spec (.of K))]

private theorem isClosedEmbedding_analytificationMap_of_isAffine [IsAffine X] (i : Z ⟶ X)
    [IsClosedImmersion i] [Scheme.Hom.IsOver i (Spec (.of K))] :
    Topology.IsClosedEmbedding (i.analytificationMap (K := K)) := by
  obtain ⟨_, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  let σ : Γ(Z, ⊤) → Γ(X, ⊤) := Function.surjInv hsurj
  let R : X.Analytification K → (Γ(Z, ⊤) → K) := fun p b ↦ p.evalTop (σ b)
  have hR : Continuous R := continuous_pi fun b ↦
    Scheme.Analytification.continuous_evalTop (σ b)
  have hcomp : R ∘ i.analytificationMap (K := K) = fun q b ↦ q.evalTop b := by
    ext q b; change (i.analytificationMap q).evalTop (σ b) = q.evalTop b
    rw [evalTop_analytificationMap, Function.surjInv_eq hsurj b]
  have hEmbZ := Scheme.Analytification.isEmbedding_evalTop_of_isAffine (K := K) (X := Z)
  have hInd : Topology.IsInducing (i.analytificationMap (K := K)) :=
    Topology.IsInducing.of_comp i.continuous_analytificationMap hR
      (hcomp.symm ▸ hEmbZ.toIsInducing)
  have hRange : Set.range (i.analytificationMap (K := K)) =
      ⋂ (s : Γ(X, ⊤)) (_ : i.appTop s = 0), { p : X.Analytification K | p.evalTop s = 0 } := by
    ext p; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, exists_lift_of_ker_appTop_le_evalTop i p⟩
    rintro ⟨q, rfl⟩ s hs; rw [evalTop_analytificationMap, hs, map_zero]
  have hClosed : IsClosed (Set.range (i.analytificationMap (K := K))) := by
    rw [hRange]; exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (Scheme.Analytification.continuous_evalTop s)
  exact ⟨⟨hInd, i.analytificationMap_injective⟩, hClosed⟩

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, every closed immersion `i : Z ⟶ X` over `Spec K` induces a closed topological embedding
`Z.Analytification K → X.Analytification K`. -/
theorem isClosedEmbedding_analytificationMap (i : Z ⟶ X) [IsClosedImmersion i]
    [Scheme.Hom.IsOver i (Spec (.of K))] :
    Topology.IsClosedEmbedding (i.analytificationMap (K := K)) := by
  refine .of_continuous_injective_isClosedMap i.continuous_analytificationMap
    i.analytificationMap_injective fun F hF ↦ ?_
  rw [← isOpen_compl_iff]
  have hcover : (⋃ U : X.affineOpens, Set.range (U.val.ι.analytificationMap (K := K))) =
      Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hp : p.toScheme ∈ (⊤ : X.Opens) := trivial
    rw [← iSup_affineOpens_eq_top X, Opens.mem_iSup] at hp
    obtain ⟨U, hpU⟩ := hp
    refine ⟨U, ?_⟩
    rw [U.val.ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
      Scheme.Opens.opensRange_ι]; exact hpU
  have hdecomp : (i.analytificationMap (K := K) '' F)ᶜ =
      ⋃ U : X.affineOpens, U.val.ι.analytificationMap (K := K) ''
        ((U.val.ι.analytificationMap (K := K) ⁻¹' (i.analytificationMap (K := K) '' F))ᶜ) := by
    ext p; simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hqU, heq⟩ ↦ heq ▸ hqU⟩
    obtain ⟨U, qU, rfl⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ p)
    exact ⟨U, qU, hp, rfl⟩
  rw [hdecomp]
  refine isOpen_iUnion fun U ↦ U.val.ι.isOpenEmbedding_analytificationMap.isOpenMap _ ?_
  rw [isOpen_compl_iff]
  have hpre : U.val.ι.analytificationMap (K := K) ⁻¹' (i.analytificationMap (K := K) '' F) =
      (i ∣_ U.val).analytificationMap (K := K) ''
        ((i ⁻¹ᵁ U.val).ι.analytificationMap (K := K) ⁻¹' F) := by
    ext pU; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨q, hqF, hqp⟩
      have hqU : q.toScheme ∈ i ⁻¹ᵁ U.val := by
        change i q.toScheme ∈ U.val
        rw [← Scheme.Analytification.toScheme_analytificationMap, hqp,
          Scheme.Analytification.toScheme_analytificationMap]; exact pU.toScheme.property
      have hq_range : q ∈ Set.range ((i ⁻¹ᵁ U.val).ι.analytificationMap (K := K)) := by
        rw [(i ⁻¹ᵁ U.val).ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
          Scheme.Opens.opensRange_ι]; exact hqU
      obtain ⟨qU, rfl⟩ := hq_range
      refine ⟨qU, hqF, U.val.ι.analytificationMap_injective ?_⟩
      have hcomm : U.val.ι.analytificationMap ((i ∣_ U.val).analytificationMap qU) =
          i.analytificationMap ((i ⁻¹ᵁ U.val).ι.analytificationMap qU) := by
        ext1; simp only [analytificationMap_hom, Category.assoc, morphismRestrict_ι]
      exact hcomm.trans hqp
    · rintro ⟨qU, hqU, rfl⟩
      refine ⟨(i ⁻¹ᵁ U.val).ι.analytificationMap qU, hqU, ?_⟩
      ext1; simp only [analytificationMap_hom, Category.assoc, morphismRestrict_ι]
  rw [hpre]
  have _ : IsAffine U.val := U.property
  exact (isClosedEmbedding_analytificationMap_of_isAffine (i ∣_ U.val)).isClosedMap _
    (hF.preimage (i ⁻¹ᵁ U.val).ι.continuous_analytificationMap)

end ClosedImmersionTopology

end Scheme.Hom

/-! ### Fiber products and products over `Spec K` -/

/-- For a scheme `X` over `Spec K`, the structure morphism `X ↘ Spec K` is itself a morphism over
`Spec K`. -/
instance Scheme.Hom.instIsOverOverSpecSelf {K : Type u} [CommRing K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] : Scheme.Hom.IsOver (X ↘ Spec (.of K)) (Spec (.of K)) where
  comp_over := by simp [specOverSpec_over]

/-- Canonical `Scheme.Over` structure on a fiber product `Limits.pullback f g` induced via the
second projection, agreeing definitionally with `Scheme.canonicallyOverPullback` when
`f = (X ↘ S)`. -/
noncomputable instance Scheme.instOverPullback {X Y S B : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [Scheme.Over Y B] : Scheme.Over (Limits.pullback f g) B where
  hom := Limits.pullback.snd f g ≫ (Y ↘ B)

/-- The second projection from `Limits.pullback f g` is a morphism over `B`. -/
instance Scheme.Hom.instIsOverPullbackSnd {X Y S B : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [Scheme.Over Y B] : Scheme.Hom.IsOver (Limits.pullback.snd f g) B where
  comp_over := rfl

/-- The first projection from `Limits.pullback f g` is a morphism over `B` when `f` and `g` are
morphisms over `B`. -/
instance Scheme.Hom.instIsOverPullbackFst {X Y S B : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [Scheme.Over X B] [Scheme.Over Y B] [Scheme.Over S B]
    [Scheme.Hom.IsOver f B] [Scheme.Hom.IsOver g B] :
    Scheme.Hom.IsOver (Limits.pullback.fst f g) B where
  comp_over := by
    change Limits.pullback.fst f g ≫ (X ↘ B) = Limits.pullback.snd f g ≫ (Y ↘ B)
    rw [← comp_over f B, ← comp_over g B, Limits.pullback.condition_assoc]

/-- The diagonal morphism `X ⟶ Limits.pullback f f` is a morphism over `B`. -/
instance Scheme.Hom.instIsOverPullbackDiagonal {X S B : Scheme.{u}} (f : X ⟶ S)
    [Scheme.Over X B] : Scheme.Hom.IsOver (Limits.pullback.diagonal f) B where
  comp_over := by
    change Limits.pullback.diagonal f ≫ Limits.pullback.snd f f ≫ (X ↘ B) = X ↘ B
    rw [Limits.pullback.diagonal_snd_assoc]

namespace Scheme.Analytification

section PullbackEquiv

variable {K : Type u} [CommRing K] {X Y S : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
  (f : X ⟶ S) (g : Y ⟶ S)
  [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))]

/-- Over any commutative ring `K`, the `K`-points of `Limits.pullback f g` are canonically in
bijection with pairs `(x, y)` of `K`-points of `X` and `Y` having the same image in `S`. -/
noncomputable def pullbackEquiv :
    (Limits.pullback f g).Analytification K ≃
      { pq : X.Analytification K × Y.Analytification K //
        f.analytificationMap pq.1 = g.analytificationMap pq.2 } where
  toFun p := ⟨((Limits.pullback.fst f g).analytificationMap p,
    (Limits.pullback.snd f g).analytificationMap p), by
    ext1; simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, Limits.pullback.condition]⟩
  invFun pq := mk (Limits.pullback.lift pq.val.1.hom pq.val.2.hom
    ((f.analytificationMap_hom pq.val.1).symm.trans
      ((congrArg hom pq.property).trans (g.analytificationMap_hom pq.val.2)))) (by
    change Limits.pullback.lift _ _ _ ≫ (Limits.pullback.snd f g ≫ (Y ↘ Spec (.of K))) = _
    rw [Limits.pullback.lift_snd_assoc, pq.val.2.over])
  left_inv p := by
    ext1; apply Limits.pullback.hom_ext <;> simp only [mk_hom, Scheme.Hom.analytificationMap_hom,
      Limits.pullback.lift_fst, Limits.pullback.lift_snd]
  right_inv pq := by
    apply Subtype.ext; apply Prod.ext <;> ext1 <;> simp only [mk_hom,
      Scheme.Hom.analytificationMap_hom, Limits.pullback.lift_fst, Limits.pullback.lift_snd]

/-- Definitional characterization of `pullbackEquiv f g` as the pair of projection maps on
`K`-points. -/
theorem pullbackEquiv_def (p : (Limits.pullback f g).Analytification K) :
    (pullbackEquiv f g p : X.Analytification K × Y.Analytification K) =
      ((Limits.pullback.fst f g).analytificationMap p,
        (Limits.pullback.snd f g).analytificationMap p) := rfl

/-- First coordinate of `pullbackEquiv f g p` is the first projection on `K`-points. -/
@[simp, grind =]
theorem pullbackEquiv_apply_fst (p : (Limits.pullback f g).Analytification K) :
    (pullbackEquiv (K := K) f g p).val.1 = (Limits.pullback.fst f g).analytificationMap p := rfl

/-- Second coordinate of `pullbackEquiv f g p` is the second projection on `K`-points. -/
@[simp, grind =]
theorem pullbackEquiv_apply_snd (p : (Limits.pullback f g).Analytification K) :
    (pullbackEquiv (K := K) f g p).val.2 = (Limits.pullback.snd f g).analytificationMap p := rfl

/-- Underlying scheme morphism of `(pullbackEquiv f g).symm pq` as a `Limits.pullback.lift`. -/
@[simp, grind =]
theorem pullbackEquiv_symm_hom
    (pq : { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 }) :
    ((pullbackEquiv (K := K) f g).symm pq).hom =
      Limits.pullback.lift pq.val.1.hom pq.val.2.hom ((f.analytificationMap_hom pq.val.1).symm.trans
        ((congrArg hom pq.property).trans (g.analytificationMap_hom pq.val.2))) := rfl

/-- Applying the first pullback projection to `(pullbackEquiv f g).symm pq` recovers `pq.1.1`. -/
@[simp, grind =]
theorem fst_analytificationMap_pullbackEquiv_symm
    (pq : { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 }) :
    (Limits.pullback.fst f g).analytificationMap ((pullbackEquiv f g).symm pq) = pq.val.1 := by
  ext1; simp only [Scheme.Hom.analytificationMap_hom, pullbackEquiv_symm_hom,
    Limits.pullback.lift_fst]

/-- Applying the second pullback projection to `(pullbackEquiv f g).symm pq` recovers `pq.1.2`. -/
@[simp, grind =]
theorem snd_analytificationMap_pullbackEquiv_symm
    (pq : { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 }) :
    (Limits.pullback.snd f g).analytificationMap ((pullbackEquiv f g).symm pq) = pq.val.2 := by
  ext1; simp only [Scheme.Hom.analytificationMap_hom, pullbackEquiv_symm_hom,
    Limits.pullback.lift_snd]

end PullbackEquiv

section ProdOverEquiv

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]

/-- Over any commutative ring `K`, the `K`-points of the fiber product of `X` and `Y` over
`Spec K` are canonically in bijection with `X.Analytification K × Y.Analytification K`. -/
noncomputable def prodOverEquiv :
    (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K ≃
      X.Analytification K × Y.Analytification K where
  toFun p := ((Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p,
    (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p)
  invFun pq := mk (Limits.pullback.lift pq.1.hom pq.2.hom (pq.1.over.trans pq.2.over.symm)) (by
    change Limits.pullback.lift _ _ _ ≫ (Limits.pullback.snd _ _ ≫ (Y ↘ Spec (.of K))) = _
    rw [Limits.pullback.lift_snd_assoc, pq.2.over])
  left_inv p := by
    ext1; apply Limits.pullback.hom_ext <;> simp only [mk_hom, Scheme.Hom.analytificationMap_hom,
      Limits.pullback.lift_fst, Limits.pullback.lift_snd]
  right_inv pq := by
    apply Prod.ext <;> ext1 <;> simp only [mk_hom, Scheme.Hom.analytificationMap_hom,
      Limits.pullback.lift_fst, Limits.pullback.lift_snd]

/-- Definitional characterization of `prodOverEquiv` as the pair of projection maps on
`K`-points. -/
theorem prodOverEquiv_def
    (p : (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K) :
    prodOverEquiv (K := K) (X := X) (Y := Y) p =
      ((Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p,
        (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p) := rfl

/-- First coordinate of `prodOverEquiv p` is the first projection on `K`-points. -/
@[simp, grind =]
theorem prodOverEquiv_apply_fst
    (p : (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K) :
    (prodOverEquiv p).1 =
      (Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p := rfl

/-- Second coordinate of `prodOverEquiv p` is the second projection on `K`-points. -/
@[simp, grind =]
theorem prodOverEquiv_apply_snd
    (p : (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K) :
    (prodOverEquiv p).2 =
      (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p := rfl

/-- Underlying scheme morphism of `prodOverEquiv.symm pq` as a `Limits.pullback.lift`. -/
@[simp, grind =]
theorem prodOverEquiv_symm_hom (pq : X.Analytification K × Y.Analytification K) :
    ((prodOverEquiv (K := K) (X := X) (Y := Y)).symm pq).hom =
      Limits.pullback.lift pq.1.hom pq.2.hom (pq.1.over.trans pq.2.over.symm) := rfl

/-- Applying the first projection over `Spec K` to `prodOverEquiv.symm pq` recovers `pq.1`. -/
@[simp, grind =]
theorem fst_analytificationMap_prodOverEquiv_symm (pq : X.Analytification K × Y.Analytification K) :
    (Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap
      ((prodOverEquiv (K := K) (X := X) (Y := Y)).symm pq) = pq.1 := by
  ext1; simp only [Scheme.Hom.analytificationMap_hom, prodOverEquiv_symm_hom,
    Limits.pullback.lift_fst]

/-- Applying the second projection over `Spec K` to `prodOverEquiv.symm pq` recovers `pq.2`. -/
@[simp, grind =]
theorem snd_analytificationMap_prodOverEquiv_symm (pq : X.Analytification K × Y.Analytification K) :
    (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap
      ((prodOverEquiv (K := K) (X := X) (Y := Y)).symm pq) = pq.2 := by
  ext1; simp only [Scheme.Hom.analytificationMap_hom, prodOverEquiv_symm_hom,
    Limits.pullback.lift_snd]

end ProdOverEquiv

section PullbackHomeomorph

private theorem subring_closure_range_eq_top_of_isPushout {R A B D : CommRingCat.{u}}
    {f : R ⟶ A} {g : R ⟶ B} {inl : A ⟶ D} {inr : B ⟶ D} (h : IsPushout f g inl inr) :
    Subring.closure (Set.range inl ∪ Set.range inr) = ⊤ := by
  let T : Subring D := Subring.closure (Set.range inl ∪ Set.range inr)
  let ι : CommRingCat.of T ⟶ D := CommRingCat.ofHom T.subtype
  let inl' : A ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (inl.hom.codRestrict T fun a ↦ Subring.subset_closure (Or.inl ⟨a, rfl⟩))
  let inr' : B ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (inr.hom.codRestrict T fun b ↦ Subring.subset_closure (Or.inr ⟨b, rfl⟩))
  have hinl : inl' ≫ ι = inl := by ext a; rfl
  have hinr : inr' ≫ ι = inr := by ext b; rfl
  have hcomm : f ≫ inl' = g ≫ inr' := by ext r; exact ConcreteCategory.congr_hom h.w r
  have hid : h.desc inl' inr' hcomm ≫ ι = 𝟙 D := h.hom_ext
    (by rw [← Category.assoc, h.inl_desc, hinl, Category.comp_id])
    (by rw [← Category.assoc, h.inr_desc, hinr, Category.comp_id])
  rw [eq_top_iff]; intro d _
  have hd := ConcreteCategory.congr_hom hid d
  change T.subtype ((h.desc inl' inr' hcomm) d) = d at hd
  exact hd ▸ ((h.desc inl' inr' hcomm) d).property

private theorem continuous_pullbackEquiv_symm_of_isAffine {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]
    {X Y S : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over S (Spec (.of K))] [IsAffine X] [IsAffine Y] [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S)
    [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))] :
    Continuous (pullbackEquiv (K := K) f g).symm := by
  rw [isEmbedding_evalTop_of_isAffine.continuous_iff, continuous_pi_iff]
  have hPush : IsPushout f.appTop g.appTop (Limits.pullback.fst f g).appTop
      (Limits.pullback.snd f g).appTop := by
    have _ : ∀ j : WalkingSpan, IsAffine ((span f.op g.op).obj j).unop := by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
    exact (IsPullback.of_hasPullback f g).flip.op.map Scheme.Γ
  let C : Subring Γ(Limits.pullback f g, ⊤) :=
    { carrier := { c | Continuous fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop c }
      mul_mem' := fun {a b} ha hb ↦ by
        change Continuous fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop (a * b)
        simp_rw [map_mul]; exact ha.mul hb
      one_mem' := by
        change Continuous fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop 1
        simp_rw [map_one]; exact continuous_const
      add_mem' := fun {a b} ha hb ↦ by
        change Continuous fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop (a + b)
        simp_rw [map_add]; exact ha.add hb
      zero_mem' := by
        change Continuous fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop 0
        simp_rw [map_zero]; exact continuous_const
      neg_mem' := fun {a} ha ↦ by
        change Continuous fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop (-a)
        simp_rw [map_neg]; exact ha.neg }
  have hle : Subring.closure (Set.range (Limits.pullback.fst f g).appTop ∪
      Set.range (Limits.pullback.snd f g).appTop) ≤ C := by
    refine Subring.closure_le.mpr ?_
    rintro c (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · have heq : (fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop
          ((Limits.pullback.fst f g).appTop a)) = fun pq ↦ pq.val.1.evalTop a := by
        ext pq
        rw [← Scheme.Hom.evalTop_analytificationMap, fst_analytificationMap_pullbackEquiv_symm]
      change Continuous _; rw [heq]
      exact (continuous_evalTop a).comp (continuous_fst.comp continuous_subtypeVal)
    · have heq : (fun pq ↦ ((pullbackEquiv (K := K) f g).symm pq).evalTop
          ((Limits.pullback.snd f g).appTop b)) = fun pq ↦ pq.val.2.evalTop b := by
        ext pq
        rw [← Scheme.Hom.evalTop_analytificationMap, snd_analytificationMap_pullbackEquiv_symm]
      change Continuous _; rw [heq]
      exact (continuous_evalTop b).comp (continuous_snd.comp continuous_subtypeVal)
  rw [subring_closure_range_eq_top_of_isPushout hPush, top_le_iff] at hle
  exact fun c ↦ hle.ge (Subring.mem_top c)

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K] {X Y S : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
  (f : X ⟶ S) (g : Y ⟶ S)
  [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))]

private theorem continuous_pullbackEquiv_symm : Continuous (pullbackEquiv (K := K) f g).symm := by
  refine continuous_iff_continuousAt.mpr fun pq₀ ↦ ?_
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hs₀W, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.analytificationMap pq₀.val.1).toScheme) isOpen_univ
  let W : S.Opens := W₀; have _ : IsAffine W := hW₀
  have hx₀_pre : pq₀.val.1.toScheme ∈ (f ⁻¹ᵁ W : Set X) := by
    change f pq₀.val.1.toScheme ∈ W; rwa [← toScheme_analytificationMap]
  have hy₀_pre : pq₀.val.2.toScheme ∈ (g ⁻¹ᵁ W : Set Y) := by
    change g pq₀.val.2.toScheme ∈ W; rwa [← toScheme_analytificationMap, ← pq₀.property]
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hx₀U, hUW₀⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx₀_pre (f ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hy₀V, hVW₀⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy₀_pre (g ⁻¹ᵁ W).isOpen
  let U : X.Opens := U₀; let V : Y.Opens := V₀
  have _ : IsAffine U := hU₀; have _ : IsAffine V := hV₀
  have hUW : U ≤ f ⁻¹ᵁ W := hUW₀; have hVW : V ≤ g ⁻¹ᵁ W := hVW₀
  let f₀ : (U : Scheme.{u}) ⟶ W := f.resLE W U hUW
  let g₀ : (V : Scheme.{u}) ⟶ W := g.resLE W V hVW
  have _ : Scheme.Hom.IsOver f₀ (Spec (.of K)) := ⟨by
    change f.resLE W U hUW ≫ (W.ι ≫ (S ↘ Spec (.of K))) = U.ι ≫ (X ↘ Spec (.of K))
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, comp_over]⟩
  have _ : Scheme.Hom.IsOver g₀ (Spec (.of K)) := ⟨by
    change g.resLE W V hVW ≫ (W.ι ≫ (S ↘ Spec (.of K))) = V.ι ≫ (Y ↘ Spec (.of K))
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, comp_over]⟩
  let jUV : Limits.pullback f₀ g₀ ⟶ Limits.pullback f g :=
    Limits.pullback.map f₀ g₀ f g U.ι V.ι W.ι (f.resLE_comp_ι hUW) (g.resLE_comp_ι hVW)
  have _ : Scheme.Hom.IsOver jUV (Spec (.of K)) := ⟨by
    change jUV ≫ (Limits.pullback.snd f g ≫ (Y ↘ Spec (.of K))) =
      Limits.pullback.snd f₀ g₀ ≫ (V.ι ≫ (Y ↘ Spec (.of K)))
    rw [← Category.assoc, Limits.pullback.lift_snd, Category.assoc]⟩
  have hEmbU := U.ι.isOpenEmbedding_analytificationMap (K := K)
  have hEmbV := V.ι.isOpenEmbedding_analytificationMap (K := K)
  let O : Set { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 } :=
    { pq | pq.val.1 ∈ Set.range (U.ι.analytificationMap (K := K)) ∧
      pq.val.2 ∈ Set.range (V.ι.analytificationMap (K := K)) }
  have hO_open : IsOpen O :=
    (hEmbU.isOpen_range.preimage (continuous_fst.comp continuous_subtypeVal)).inter
      (hEmbV.isOpen_range.preimage (continuous_snd.comp continuous_subtypeVal))
  have hpq₀O : pq₀ ∈ O := ⟨by
    rw [U.ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
      Scheme.Opens.opensRange_ι]; exact hx₀U, by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
      Scheme.Opens.opensRange_ι]; exact hy₀V⟩
  let uOf (pq : O) : (U : Scheme.{u}).Analytification K :=
    hEmbU.toHomeomorph.symm ⟨pq.val.val.1, pq.property.1⟩
  let vOf (pq : O) : (V : Scheme.{u}).Analytification K :=
    hEmbV.toHomeomorph.symm ⟨pq.val.val.2, pq.property.2⟩
  have huOf_cont : Continuous uOf := hEmbU.toHomeomorph.symm.continuous.comp
    ((continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
  have hvOf_cont : Continuous vOf := hEmbV.toHomeomorph.symm.continuous.comp
    ((continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
  have huOf_eq (pq : O) : U.ι.analytificationMap (uOf pq) = pq.val.val.1 :=
    congrArg Subtype.val (hEmbU.toHomeomorph.apply_symm_apply ⟨pq.val.val.1, pq.property.1⟩)
  have hvOf_eq (pq : O) : V.ι.analytificationMap (vOf pq) = pq.val.val.2 :=
    congrArg Subtype.val (hEmbV.toHomeomorph.apply_symm_apply ⟨pq.val.val.2, pq.property.2⟩)
  have huv_comm (pq : O) : f₀.analytificationMap (uOf pq) = g₀.analytificationMap (vOf pq) := by
    apply W.ι.analytificationMap_injective
    have h1 : W.ι.analytificationMap (f₀.analytificationMap (uOf pq)) =
        f.analytificationMap pq.val.val.1 := by
      rw [← huOf_eq]; ext1
      simp only [f₀, Scheme.Hom.analytificationMap_hom, Category.assoc, Scheme.Hom.resLE_comp_ι]
    have h2 : W.ι.analytificationMap (g₀.analytificationMap (vOf pq)) =
        g.analytificationMap pq.val.val.2 := by
      rw [← hvOf_eq]; ext1
      simp only [g₀, Scheme.Hom.analytificationMap_hom, Category.assoc, Scheme.Hom.resLE_comp_ι]
    rw [h1, h2, pq.val.property]
  let uvOf (pq : O) : { uv : (U : Scheme.{u}).Analytification K ×
      (V : Scheme.{u}).Analytification K //
      f₀.analytificationMap uv.1 = g₀.analytificationMap uv.2 } := ⟨(uOf pq, vOf pq), huv_comm pq⟩
  have hlocal_cont : Continuous
      (fun pq : O ↦ jUV.analytificationMap ((pullbackEquiv (K := K) f₀ g₀).symm (uvOf pq))) :=
    jUV.continuous_analytificationMap.comp
      ((continuous_pullbackEquiv_symm_of_isAffine f₀ g₀).comp
        ((huOf_cont.prodMk hvOf_cont).subtype_mk _))
  have hlocal_eq (pq : O) :
      jUV.analytificationMap ((pullbackEquiv (K := K) f₀ g₀).symm (uvOf pq)) =
        (pullbackEquiv (K := K) f g).symm pq.val := by
    ext1; apply Limits.pullback.hom_ext
    · rw [Scheme.Hom.analytificationMap_hom, pullbackEquiv_symm_hom, pullbackEquiv_symm_hom,
        Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
        Limits.pullback.lift_fst, ← Scheme.Hom.analytificationMap_hom, huOf_eq]
    · rw [Scheme.Hom.analytificationMap_hom, pullbackEquiv_symm_hom, pullbackEquiv_symm_hom,
        Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
        Limits.pullback.lift_snd, ← Scheme.Hom.analytificationMap_hom, hvOf_eq]
  have hContOn : ContinuousOn (pullbackEquiv (K := K) f g).symm O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : O.domRestrict (pullbackEquiv (K := K) f g).symm =
        fun pq : O ↦ jUV.analytificationMap ((pullbackEquiv (K := K) f₀ g₀).symm (uvOf pq)) :=
      funext fun pq ↦ (hlocal_eq pq).symm
    rw [hfun]; exact hlocal_cont
  exact hContOn.continuousAt (hO_open.mem_nhds hpq₀O)

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification of a fiber product `Limits.pullback f g` is canonically homeomorphic
to the topological fiber product of `X.Analytification K` and `Y.Analytification K` over
`S.Analytification K`. -/
noncomputable def pullbackHomeomorph :
    (Limits.pullback f g).Analytification K ≃ₜ
      { pq : X.Analytification K × Y.Analytification K //
        f.analytificationMap pq.1 = g.analytificationMap pq.2 } where
  toFun := pullbackEquiv f g
  invFun := (pullbackEquiv f g).symm
  left_inv := (pullbackEquiv f g).left_inv
  right_inv := (pullbackEquiv f g).right_inv
  continuous_toFun := by
    have heq : (pullbackEquiv (K := K) f g :
        (Limits.pullback f g).Analytification K → _) =
        fun p ↦ ⟨((Limits.pullback.fst f g).analytificationMap p,
          (Limits.pullback.snd f g).analytificationMap p), (pullbackEquiv f g p).property⟩ := rfl
    change Continuous (pullbackEquiv (K := K) f g); rw [heq]
    exact ((Limits.pullback.fst f g).continuous_analytificationMap.prodMk
      (Limits.pullback.snd f g).continuous_analytificationMap).subtype_mk _
  continuous_invFun := by exact continuous_pullbackEquiv_symm f g

/-- The underlying bijection of `pullbackHomeomorph` is `pullbackEquiv`. -/
theorem pullbackHomeomorph_toEquiv :
    (pullbackHomeomorph (K := K) f g).toEquiv = pullbackEquiv f g := rfl

/-- First coordinate of `pullbackHomeomorph f g p` is the first projection on `K`-points. -/
@[simp, grind =]
theorem pullbackHomeomorph_apply_fst (p : (Limits.pullback f g).Analytification K) :
    (pullbackHomeomorph (K :=
        K) f g p).val.1 = (Limits.pullback.fst f g).analytificationMap p := rfl

/-- Second coordinate of `pullbackHomeomorph f g p` is the second projection on `K`-points. -/
@[simp, grind =]
theorem pullbackHomeomorph_apply_snd (p : (Limits.pullback f g).Analytification K) :
    (pullbackHomeomorph (K :=
        K) f g p).val.2 = (Limits.pullback.snd f g).analytificationMap p := rfl

/-- Underlying scheme morphism of `(pullbackHomeomorph f g).symm pq` as a
`Limits.pullback.lift`. -/
@[simp, grind =]
theorem pullbackHomeomorph_symm_hom
    (pq : { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 }) :
    ((pullbackHomeomorph (K := K) f g).symm pq).hom =
      Limits.pullback.lift pq.val.1.hom pq.val.2.hom ((f.analytificationMap_hom pq.val.1).symm.trans
        ((congrArg hom pq.property).trans (g.analytificationMap_hom pq.val.2))) := rfl

/-- Applying the first pullback projection to `(pullbackHomeomorph f g).symm pq` recovers
`pq.1.1`. -/
@[simp, grind =]
theorem fst_analytificationMap_pullbackHomeomorph_symm
    (pq : { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 }) :
    (Limits.pullback.fst f g).analytificationMap ((pullbackHomeomorph f g).symm pq) = pq.val.1 :=
  fst_analytificationMap_pullbackEquiv_symm f g pq

/-- Applying the second pullback projection to `(pullbackHomeomorph f g).symm pq` recovers
`pq.1.2`. -/
@[simp, grind =]
theorem snd_analytificationMap_pullbackHomeomorph_symm
    (pq : { pq : X.Analytification K × Y.Analytification K //
      f.analytificationMap pq.1 = g.analytificationMap pq.2 }) :
    (Limits.pullback.snd f g).analytificationMap ((pullbackHomeomorph f g).symm pq) = pq.val.2 :=
  snd_analytificationMap_pullbackEquiv_symm f g pq

end PullbackHomeomorph

section ProdOverHomeomorph

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification of the fiber product of `X` and `Y` over `Spec K` is canonically
homeomorphic to `X.Analytification K × Y.Analytification K`. -/
noncomputable def prodOverHomeomorph :
    (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K ≃ₜ
      X.Analytification K × Y.Analytification K where
  toFun := prodOverEquiv
  invFun := prodOverEquiv.symm
  left_inv := prodOverEquiv.left_inv
  right_inv := prodOverEquiv.right_inv
  continuous_toFun := by
    have heq : (prodOverEquiv (K := K) (X := X) (Y := Y) :
        (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K → _) =
        fun p ↦ ((Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p,
          (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p) := rfl
    change Continuous (prodOverEquiv (K := K) (X := X) (Y := Y)); rw [heq]
    exact (Limits.pullback.fst (X ↘ Spec (.of K))
      (Y ↘ Spec (.of K))).continuous_analytificationMap.prodMk
      (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).continuous_analytificationMap
  continuous_invFun := by
    have heq : ((prodOverEquiv (K := K) (X := X) (Y := Y)).symm :
        X.Analytification K × Y.Analytification K →
          (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K) =
        (pullbackHomeomorph (K := K) (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).symm ∘
          fun pq ↦ ⟨pq, Subsingleton.elim _ _⟩ := by
      ext1 pq; ext1; apply Limits.pullback.hom_ext <;>
        simp only [prodOverEquiv_symm_hom, Function.comp_apply, pullbackHomeomorph_symm_hom,
          Limits.pullback.lift_fst, Limits.pullback.lift_snd]
    change Continuous (prodOverEquiv (K := K) (X := X) (Y := Y)).symm; rw [heq]
    exact (pullbackHomeomorph (K := K) (X ↘ Spec (.of K))
      (Y ↘ Spec (.of K))).symm.continuous.comp (continuous_id.subtype_mk _)

/-- The underlying bijection of `prodOverHomeomorph` is `prodOverEquiv`. -/
theorem prodOverHomeomorph_toEquiv :
    (prodOverHomeomorph (K := K) (X := X) (Y := Y)).toEquiv = prodOverEquiv := rfl

/-- First coordinate of `prodOverHomeomorph p` is the first projection on `K`-points. -/
@[simp, grind =]
theorem prodOverHomeomorph_apply_fst
    (p : (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K) :
    (prodOverHomeomorph p).1 =
      (Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p := rfl

/-- Second coordinate of `prodOverHomeomorph p` is the second projection on `K`-points. -/
@[simp, grind =]
theorem prodOverHomeomorph_apply_snd
    (p : (Limits.pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).Analytification K) :
    (prodOverHomeomorph p).2 =
      (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap p := rfl

/-- Underlying scheme morphism of `prodOverHomeomorph.symm pq` as a `Limits.pullback.lift`. -/
@[simp, grind =]
theorem prodOverHomeomorph_symm_hom (pq : X.Analytification K × Y.Analytification K) :
    ((prodOverHomeomorph (K := K) (X := X) (Y := Y)).symm pq).hom =
      Limits.pullback.lift pq.1.hom pq.2.hom (pq.1.over.trans pq.2.over.symm) := rfl

/-- Applying the first projection over `Spec K` to `prodOverHomeomorph.symm pq` recovers
`pq.1`. -/
@[simp, grind =]
theorem fst_analytificationMap_prodOverHomeomorph_symm
    (pq : X.Analytification K × Y.Analytification K) :
    (Limits.pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap
      (prodOverHomeomorph.symm pq) = pq.1 := fst_analytificationMap_prodOverEquiv_symm pq

/-- Applying the second projection over `Spec K` to `prodOverHomeomorph.symm pq` recovers
`pq.2`. -/
@[simp, grind =]
theorem snd_analytificationMap_prodOverHomeomorph_symm
    (pq : X.Analytification K × Y.Analytification K) :
    (Limits.pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).analytificationMap
      (prodOverHomeomorph.symm pq) = pq.2 := snd_analytificationMap_prodOverEquiv_symm pq

end ProdOverHomeomorph

end Scheme.Analytification

/-! ### Separatedness, Hausdorffness, and the doubled-origin line -/

section SeparatedHausdorff

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K]

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, for a separated morphism `f : X ⟶ Y` over `Spec K`, the relative diagonal
`{ pq | pq.1.1 = pq.1.2 }` is closed in the topological fiber product of `X.Analytification K`
with itself over `Y.Analytification K`. -/
theorem Scheme.Hom.isClosed_diagonal_fiber_of_isSeparated {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of K))] [IsSeparated f] :
    IsClosed { pq : { pq : X.Analytification K × X.Analytification K //
      f.analytificationMap pq.1 = f.analytificationMap pq.2 } | pq.val.1 = pq.val.2 } := by
  let Ψ := Scheme.Analytification.pullbackHomeomorph (K := K) f f
  have hClosedRange :=
    (Limits.pullback.diagonal f).isClosedEmbedding_analytificationMap (K := K) |>.isClosed_range
  have hdiag_fst (x : X.Analytification K) :
      (Ψ ((Limits.pullback.diagonal f).analytificationMap x)).val.1 = x := by
    ext1; simp only [Ψ, Scheme.Analytification.pullbackHomeomorph_apply_fst,
      Scheme.Hom.analytificationMap_hom, Category.assoc, Limits.pullback.diagonal_fst,
      Category.comp_id]
  have hdiag_snd (x : X.Analytification K) :
      (Ψ ((Limits.pullback.diagonal f).analytificationMap x)).val.2 = x := by
    ext1; simp only [Ψ, Scheme.Analytification.pullbackHomeomorph_apply_snd,
      Scheme.Hom.analytificationMap_hom, Category.assoc, Limits.pullback.diagonal_snd,
      Category.comp_id]
  have himg : Ψ '' Set.range ((Limits.pullback.diagonal f).analytificationMap (K := K)) =
      { pq | pq.val.1 = pq.val.2 } := by
    ext pq; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hdiag_fst x).trans (hdiag_snd x).symm,
      fun h ↦ ⟨pq.val.1, Subtype.ext (Prod.ext (hdiag_fst pq.val.1)
          ((hdiag_snd pq.val.1).trans h))⟩⟩
  rw [← himg]; exact Ψ.isClosedMap _ hClosedRange

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification `X.Analytification K` of any scheme `X` separated over `Spec K` is
a Hausdorff (`T₂`) topological space. -/
instance Scheme.Analytification.instT2SpaceOfIsSeparated {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))] :
    T2Space (X.Analytification K) := by
  rw [t2_iff_isClosed_diagonal]
  let Ψ := prodOverHomeomorph (K := K) (X := X) (Y := X)
  have hClosedRange := (Limits.pullback.diagonal
    (X ↘ Spec (.of K))).isClosedEmbedding_analytificationMap (K := K) |>.isClosed_range
  have hdiag_fst (x : X.Analytification K) :
      (Ψ ((Limits.pullback.diagonal (X ↘ Spec (.of K))).analytificationMap x)).1 = x := by
    ext1; simp only [Ψ, prodOverHomeomorph_apply_fst, Scheme.Hom.analytificationMap_hom,
      Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
  have hdiag_snd (x : X.Analytification K) :
      (Ψ ((Limits.pullback.diagonal (X ↘ Spec (.of K))).analytificationMap x)).2 = x := by
    ext1; simp only [Ψ, prodOverHomeomorph_apply_snd, Scheme.Hom.analytificationMap_hom,
      Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
  have himg : Ψ '' Set.range
      ((Limits.pullback.diagonal (X ↘ Spec (.of K))).analytificationMap (K := K)) =
      Set.diagonal (X.Analytification K) := by
    ext pq; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_diagonal_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hdiag_fst x).trans (hdiag_snd x).symm,
      fun h ↦ ⟨pq.1, Prod.ext (hdiag_fst pq.1) ((hdiag_snd pq.1).trans h)⟩⟩
  rw [← himg]; exact Ψ.isClosedMap _ hClosedRange

end SeparatedHausdorff

section DoubledOriginLine

section Field

variable (K : Type u) [Field K]

/-- The punctured affine line open subset `D(X)` inside `Spec K[X]`. -/
noncomputable def puncturedAffineLineOpens : (Spec (.of (Polynomial K))).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)

/-- Definitional unfolding of `puncturedAffineLineOpens K` as the basic open `D(X)` in
`Spec K[X]`. -/
theorem puncturedAffineLineOpens_def :
    puncturedAffineLineOpens K = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := rfl

/-- The affine line over `Spec K` with doubled origin, glued from two copies of `Spec K[X]` along
`D(X)` via the identity map. -/
noncomputable def doubledOriginLine : Scheme.{u} :=
  Limits.pushout (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι

/-- Definitional unfolding of `doubledOriginLine K` as the pushout of two copies of `Spec K[X]`
along `puncturedAffineLineOpens K`. -/
theorem doubledOriginLine_def : doubledOriginLine K =
    Limits.pushout (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι := rfl

/-- Canonical `Scheme.Over` structure on `doubledOriginLine K` over `Spec K`. -/
noncomputable instance instOverDoubledOriginLine :
    Scheme.Over (doubledOriginLine K) (Spec (.of K)) where
  hom := Limits.pushout.desc
    (Spec (.of (Polynomial K)) ↘ Spec (.of K)) (Spec (.of (Polynomial K)) ↘ Spec (.of K)) rfl

/-- Definitional unfolding of the structure morphism `doubledOriginLine K ↘ Spec K` as
`Limits.pushout.desc` of `Spec K[X] ↘ Spec K`. -/
theorem doubledOriginLine_over_def : (doubledOriginLine K ↘ Spec (.of K)) =
    Limits.pushout.desc (Spec (.of (Polynomial K)) ↘ Spec (.of K))
      (Spec (.of (Polynomial K)) ↘ Spec (.of K)) rfl := rfl

/-- The first affine chart open immersion `Spec K[X] ⟶ doubledOriginLine K`. -/
noncomputable def doubledOriginInl : Spec (.of (Polynomial K)) ⟶ doubledOriginLine K :=
  Limits.pushout.inl (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι

/-- Definitional unfolding of `doubledOriginInl K` as the left pushout inclusion. -/
theorem doubledOriginInl_def : doubledOriginInl K =
    Limits.pushout.inl (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι := rfl

/-- The second affine chart open immersion `Spec K[X] ⟶ doubledOriginLine K`. -/
noncomputable def doubledOriginInr : Spec (.of (Polynomial K)) ⟶ doubledOriginLine K :=
  Limits.pushout.inr (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι

/-- Definitional unfolding of `doubledOriginInr K` as the right pushout inclusion. -/
theorem doubledOriginInr_def : doubledOriginInr K =
    Limits.pushout.inr (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι := rfl

/-- The first chart inclusion `doubledOriginInl K` is an open immersion. -/
instance instIsOpenImmersionDoubledOriginInl : IsOpenImmersion (doubledOriginInl K) :=
  inferInstanceAs (IsOpenImmersion (Limits.pushout.inl _ _))

/-- The second chart inclusion `doubledOriginInr K` is an open immersion. -/
instance instIsOpenImmersionDoubledOriginInr : IsOpenImmersion (doubledOriginInr K) :=
  inferInstanceAs (IsOpenImmersion (Limits.pushout.inr _ _))

/-- The first chart inclusion `doubledOriginInl K` is a morphism over `Spec K`. -/
instance instIsOverDoubledOriginInl : Scheme.Hom.IsOver (doubledOriginInl K) (Spec (.of K)) where
  comp_over := Limits.pushout.inl_desc
    (Spec (.of (Polynomial K)) ↘ Spec (.of K)) (Spec (.of (Polynomial K)) ↘ Spec (.of K)) rfl

/-- The second chart inclusion `doubledOriginInr K` is a morphism over `Spec K`. -/
instance instIsOverDoubledOriginInr : Scheme.Hom.IsOver (doubledOriginInr K) (Spec (.of K)) where
  comp_over := Limits.pushout.inr_desc
    (Spec (.of (Polynomial K)) ↘ Spec (.of K)) (Spec (.of (Polynomial K)) ↘ Spec (.of K)) rfl

/-- The doubled-origin line `doubledOriginLine K` is locally of finite type over `Spec K`. -/
instance instLocallyOfFiniteTypeDoubledOriginLine :
    LocallyOfFiniteType (doubledOriginLine K ↘ Spec (.of K)) :=
  LocallyOfFiniteType.pushout_desc
    (puncturedAffineLineOpens K).ι (puncturedAffineLineOpens K).ι
    (Spec (.of (Polynomial K)) ↘ Spec (.of K)) (Spec (.of (Polynomial K)) ↘ Spec (.of K)) rfl

/-- Over any field `K`, `doubledOriginLine K` is not separated over `Spec K`. -/
theorem not_isSeparated_doubledOriginLine :
    ¬ IsSeparated (doubledOriginLine K ↘ Spec (.of K)) := by
  let j := (puncturedAffineLineOpens K).ι
  change ¬ IsSeparated (Limits.pushout.desc
    (Spec (.of (Polynomial K)) ↘ Spec (.of K)) (Spec (.of (Polynomial K)) ↘ Spec (.of K))
    (rfl : j ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)) =
      j ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K))))
  rw [IsSeparated.pushout_desc_iff]; intro hClosedLift
  have hfac : Limits.pullback.lift j j
      (rfl : j ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)) =
        j ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K))) =
      j ≫ Limits.pullback.diagonal (Spec (.of (Polynomial K)) ↘ Spec (.of K)) := by
    apply Limits.pullback.hom_ext <;> simp
  rw [hfac, IsClosedImmersion.comp_iff] at hClosedLift
  have hClosedRange : IsClosed (Set.range j) := hClosedLift.isClosedEmbedding.isClosed_range
  rw [Scheme.Opens.range_ι, puncturedAffineLineOpens_def] at hClosedRange
  let F : Set (PrimeSpectrum (Polynomial K)) :=
    (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) : Set (PrimeSpectrum (Polynomial K)))
  change IsClosed F at hClosedRange
  let pGen : PrimeSpectrum (Polynomial K) := ⟨⊥, inferInstance⟩
  let pZero : PrimeSpectrum (Polynomial K) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K)) ⟨⊥, inferInstance⟩
  have hpGen : pGen ∈ F := (PrimeSpectrum.mem_basicOpen _ _).mpr Polynomial.X_ne_zero
  refine (PrimeSpectrum.mem_basicOpen _ _).mp (?_ : pZero ∈ F)
    (show Polynomial.eval (0 : K) Polynomial.X = 0 from Polynomial.eval_X)
  rw [← hClosedRange.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro P hP; rw [Ideal.mem_bot.mp ((PrimeSpectrum.mem_vanishingIdeal F P).mp hP pGen hpGen)]
  exact Ideal.zero_mem _

end Field

/-- Over a nontrivially normed field `K`, `(doubledOriginLine K).Analytification K` is not `T₂`. -/
theorem not_t2Space_analytification_doubledOriginLine {K : Type u}
    [NontriviallyNormedField K] : ¬ T2Space ((doubledOriginLine K).Analytification K) := by
  intro hT2
  let j := (puncturedAffineLineOpens K).ι
  have _ : Scheme.Hom.IsOver j (Spec (.of K)) := ⟨rfl⟩
  let pt : K → (Spec (.of (Polynomial K))).Analytification K :=
    fun c ↦ Spec.analytificationEquivAlgHom.symm (Polynomial.aeval c)
  have hpt_cont : Continuous pt := by
    rw [Spec.isEmbedding_analytificationEquivAlgHom.continuous_iff, continuous_pi_iff]; intro P
    have heq : (fun a : K ↦ ((fun p a ↦ Spec.analytificationEquivAlgHom p a) ∘ pt) a P) =
        fun c ↦ P.eval c := by
      ext c
      change Spec.analytificationEquivAlgHom
        (Spec.analytificationEquivAlgHom.symm (Polynomial.aeval c)) P = P.eval c
      rw [Equiv.apply_symm_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        Algebra.algebraMap_self, Polynomial.map_id]
    rw [heq]; refine Polynomial.induction_on' P (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
    · simp_rw [Polynomial.eval_add]; exact hp.add hq
    · simp_rw [Polynomial.eval_monomial]; exact continuous_const.mul (continuous_pow n)
  have hpt_mem_iff (c : K) : (pt c).toScheme ∈ puncturedAffineLineOpens K ↔ c ≠ 0 := by
    let xSec : Γ(Spec (.of (Polynomial K)), ⊤) :=
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X
    have hbasic : (Spec (.of (Polynomial K))).basicOpen xSec = puncturedAffineLineOpens K := by
      rw [puncturedAffineLineOpens_def, basicOpen_eq_of_affine', Iso.inv_hom_id_apply]
    rw [← hbasic, Scheme.Analytification.toScheme_mem_basicOpen_top_iff,
      Spec.evalTop_eq_analytificationEquivAlgHom, Iso.inv_hom_id_apply]
    change Spec.analytificationEquivAlgHom
      (Spec.analytificationEquivAlgHom.symm (Polynomial.aeval c)) Polynomial.X ≠ 0 ↔ c ≠ 0
    rw [Equiv.apply_symm_apply, Polynomial.aeval_X]
  let o₁ := (doubledOriginInl K).analytificationMap (pt 0)
  let o₂ := (doubledOriginInr K).analytificationMap (pt 0)
  have ho_ne : o₁ ≠ o₂ := by
    intro heq
    have hsch := congrArg Scheme.Analytification.toScheme heq
    rw [Scheme.Analytification.toScheme_analytificationMap,
      Scheme.Analytification.toScheme_analytificationMap] at hsch
    have hpush : Limits.pushout.inl j j (pt 0).toScheme =
        Limits.pushout.inr j j (pt 0).toScheme := hsch
    obtain ⟨u, hu, -⟩ := (Scheme.pushout_inl_eq_inr_iff j j _ _).mp hpush
    exact (hpt_mem_iff 0).mp (hu ▸ u.property) rfl
  have hagree {c : K} (hc : c ≠ 0) :
      (doubledOriginInl K).analytificationMap (pt c) =
        (doubledOriginInr K).analytificationMap (pt c) := by
    have hrange : pt c ∈ Set.range (j.analytificationMap (K := K)) := by
      rw [j.range_analytificationMap_of_isOpenImmersion, Set.mem_ofPred_eq,
        Scheme.Opens.opensRange_ι]; exact (hpt_mem_iff c).mpr hc
    obtain ⟨q, hq⟩ := hrange
    rw [← hq]; ext1
    have hcond : j ≫ doubledOriginInl K = j ≫ doubledOriginInr K := Limits.pushout.condition
    simp only [Scheme.Hom.analytificationMap_hom, Category.assoc, hcond]
  obtain ⟨V₁, V₂, hV₁, hV₂, ho₁, ho₂, hdisj⟩ := t2_separation ho_ne
  let W : Set K := (fun c ↦ (doubledOriginInl K).analytificationMap (pt c)) ⁻¹' V₁ ∩
    (fun c ↦ (doubledOriginInr K).analytificationMap (pt c)) ⁻¹' V₂
  have hW_open : IsOpen W :=
    (hV₁.preimage ((doubledOriginInl K).continuous_analytificationMap.comp hpt_cont)).inter
      (hV₂.preimage ((doubledOriginInr K).continuous_analytificationMap.comp hpt_cont))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open 0 ⟨ho₁, ho₂⟩
  obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt K hε
  have hcW : c ∈ W := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hc_lt)
  have hcV₁ : (doubledOriginInl K).analytificationMap (pt c) ∈ V₁ := hcW.1
  have hcV₂ : (doubledOriginInr K).analytificationMap (pt c) ∈ V₂ := hcW.2
  rw [← hagree (norm_pos_iff.mp hc_pos)] at hcV₂
  exact Set.disjoint_left.mp hdisj hcV₁ hcV₂

end DoubledOriginLine

section Witnesses

/-- Witness that the complex analytification of the affine line `𝔸(Fin 1; Spec ℂ)` is
Hausdorff (`T₂`). -/
theorem t2Space_analytification_affineLine_complex :
    T2Space ((𝔸(Fin 1; Spec (.of ℂ))).Analytification ℂ) := inferInstance

/-- Witness that the complex analytification of `doubledOriginLine ℂ` is not Hausdorff (`T₂`). -/
theorem not_t2Space_analytification_doubledOriginLine_complex :
    ¬ T2Space ((doubledOriginLine ℂ).Analytification ℂ) :=
  not_t2Space_analytification_doubledOriginLine

/-- Non-vacuity witness showing that `(doubledOriginLine ℂ).Analytification ℂ` has at least two
distinct points. -/
theorem nontrivial_analytification_doubledOriginLine_complex :
    Nontrivial ((doubledOriginLine ℂ).Analytification ℂ) := by
  refine ⟨(doubledOriginInl ℂ).analytificationMap
    (Spec.analytificationEquivAlgHom.symm (Polynomial.aeval (0 : ℂ))),
    (doubledOriginInl ℂ).analytificationMap
    (Spec.analytificationEquivAlgHom.symm (Polynomial.aeval (1 : ℂ))), fun h ↦ ?_⟩
  have h' := congrArg (fun p ↦ Spec.analytificationEquivAlgHom p Polynomial.X)
    ((doubledOriginInl ℂ).analytificationMap_injective h)
  simp only [Equiv.apply_symm_apply, Polynomial.aeval_X] at h'
  exact zero_ne_one h'

end Witnesses

end AlgebraicGeometry

end
