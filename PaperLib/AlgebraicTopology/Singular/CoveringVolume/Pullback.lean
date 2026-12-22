module

public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# Pullback and Open-Cover Gluing of Homological Orientations

This file develops local homology transport along open embeddings between Hausdorff topological
manifolds modeled on distinct equal-dimensional real normed spaces, open-cover gluing of
homological orientations, and orientation pullback along open embeddings and local homeomorphisms:

1. **Equal-dimension local homology transport**: any open embedding $j \colon M \to N$ between
   Hausdorff topological manifolds modeled on finite-dimensional real normed spaces $E$ and $F$
   with $\dim_{\mathbb{R}} E = \dim_{\mathbb{R}} F$ intertwines local homology transport along
   paths
   (`TauCeti.localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom_of_finrank_eq`).
2. **Open-cover gluing**: `TauCeti.HomologicalOrientation.ofOpenCover` glues a family of
   homological orientations over an open cover agreeing with a pointwise local-orientation
   assignment via fundamental-groupoid generation.
3. **Orientation pullback and unit local index**: `comapOfIsOpenEmbedding` and
   `comapOfIsLocalHomeomorph` pull back homological orientations along open embeddings and local
   homeomorphisms between equal-dimensional Hausdorff manifolds, realizing local index $+1$
   everywhere (`localIndex_comapOfIsLocalHomeomorph`).

## Main declarations

* `TauCeti.localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom_of_finrank_eq`:
  naturality of local homology transport along an open embedding between manifolds of equal
  dimension.
* `TauCeti.HomologicalOrientation.ofOpenCover` and
  `TauCeti.HomologicalOrientation.ofOpenCover_apply`: gluing of homological orientations over an
  open cover.
* `TauCeti.HomologicalOrientation.comapOfIsOpenEmbedding` and
  `TauCeti.HomologicalOrientation.comapOfIsOpenEmbedding_apply`: orientation pullback along an open
  embedding between equal-dimensional Hausdorff manifolds.
* `TauCeti.HomologicalOrientation.comapOfIsLocalHomeomorph`,
  `TauCeti.HomologicalOrientation.comapOfIsLocalHomeomorph_apply_of_isOpenEmbedding`, and
  `TauCeti.HomologicalOrientation.localIndex_comapOfIsLocalHomeomorph`: orientation pullback along
  a local homeomorphism and verification that the local index equals $+1$ at every point.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology AlgebraicTopology

/-! ### Local homology transport along open embeddings with distinct model spaces -/

namespace TauCeti

section TransportDifferentModels

variable {C : Type*} [Category* C] [HasCoproducts.{0} C] [Abelian C] (R : C)
  {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {j : M → N}

omit [T2Space M] [ChartedSpace E M] in
/-- Along a path in a compact convex set of a chart of `M`, local homology transport in `N` along
the image of an open embedding `j : M → N` between manifolds of equal dimension matches local
homology comparison in `M`. -/
private theorem localHomologyRestriction_comp_conj_of_finrank_eq
    (hj : IsOpenEmbedding j) (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ)
    (φ : OpenPartialHomeomorph M E) {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) {x y : M} (γ : Path x y) (hγ : ∀ s, γ s ∈ φ.symm '' K) :
    localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj x k).hom ≫
          localHomologyTransport R N F k (Path.Homotopic.Quotient.mk (γ.map hj.continuous) :
            FundamentalGroupoid.mk (j x) ⟶ FundamentalGroupoid.mk (j y)) ≫
            (localHomologyIsoOfIsOpenEmbedding R hj y k).inv =
      localHomologyRestriction R (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k := by
  have : Nonempty M := ⟨x⟩
  let L : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hEF).toContinuousLinearEquiv
  let ψ : OpenPartialHomeomorph N F :=
    ((hj.toOpenPartialHomeomorph j).symm.trans φ).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hψ (z : F) : ψ.symm z = j (φ.symm (L.symm z)) := by simp [ψ]
  let K' : Set F := L '' K
  have hK' : Convex ℝ K' := hK.linear_image L.toLinearMap
  have hK'c : IsCompact K' := hKc.image L.continuous
  have hK'ψ : K' ⊆ ψ.target := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_univ _, ?_, mem_univ _⟩
    simpa [OpenPartialHomeomorph.trans_target] using hKφ hz
  have himg : ψ.symm '' K' = j '' (φ.symm '' K) := by
    ext w
    simp only [K', mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨φ.symm z, ⟨z, hz, rfl⟩, by simp [hψ]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨L z, ⟨z, hz, rfl⟩, by simp [hψ]⟩
  have hpre : j ⁻¹' (ψ.symm '' K') ⊆ φ.symm '' K := by
    rw [himg, hj.injective.preimage_image]
  have hγ' (s : unitInterval) : γ.map hj.continuous s ∈ ψ.symm '' K' := by
    rw [himg]
    exact ⟨γ s, hγ s, rfl⟩
  have hjx : j x ∈ ψ.symm '' K' := (γ.map hj.continuous).source ▸ hγ' 0
  have hjy : j y ∈ ψ.symm '' K' := (γ.map hj.continuous).target ▸ hγ' 1
  have hN := localHomologyRestriction_comp_localHomologyTransport R ψ hK' hK'c hK'ψ
    (γ.map hj.continuous) hγ' k
  have hx :
      localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj x k).hom =
      localHomologyMap R ⟨j, hj.continuous⟩ hpre k ≫
        localHomologyRestriction R (singleton_subset_iff.2 hjx) k := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_comp_localHomologyMap,
      localHomologyMap_comp_localHomologyRestriction]
  have hy :
      localHomologyRestriction R (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj y k).hom =
      localHomologyMap R ⟨j, hj.continuous⟩ hpre k ≫
        localHomologyRestriction R (singleton_subset_iff.2 hjy) k := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_comp_localHomologyMap,
      localHomologyMap_comp_localHomologyRestriction]
  rw [← Iso.eq_comp_inv] at hy
  rw [hy, reassoc_of% hx, reassoc_of% hN, Category.assoc]

/-- Open embeddings between Hausdorff topological manifolds of equal dimension intertwine local
homology transport along paths. -/
@[reassoc]
theorem localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom_of_finrank_eq
    (hj : IsOpenEmbedding j) (hEF : finrank ℝ E = finrank ℝ F) (k : ℕ)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    localHomologyTransport R M E k f ≫ (localHomologyIsoOfIsOpenEmbedding R hj y.as k).hom =
      (localHomologyIsoOfIsOpenEmbedding R hj x.as k).hom ≫
        localHomologyTransport R N F k (x := (FundamentalGroupoid.map ⟨j, hj.continuous⟩).obj x)
          (y := (FundamentalGroupoid.map ⟨j, hj.continuous⟩).obj y)
          ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f) := by
  set Φ := FundamentalGroupoid.map ⟨j, hj.continuous⟩
  let I (z : FundamentalGroupoid M) : localHomology R {z.as} k ≅
      localHomology R {(Φ.obj z).as} k :=
    localHomologyIsoOfIsOpenEmbedding R hj z.as k
  have key := eq_localHomologyTransport R k
    (fun {x y} f ↦ (I x).hom ≫ localHomologyTransport R N F k (Φ.map f) ≫ (I y).inv)
    (fun f g ↦ by
      rw [Functor.map_comp, localHomologyTransport_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])
    (@fun φ _ hK hKc hKφ _ _ γ hγ ↦
      localHomologyRestriction_comp_conj_of_finrank_eq R hj hEF k φ hK hKc hKφ γ hγ) f
  have h : localHomologyTransport R M E k f ≫ (I y).hom =
      (I x).hom ≫ localHomologyTransport R N F k (Φ.map f) := by
    rw [← key]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h

end TransportDifferentModels

/-! ### Open-cover gluing and orientation pullback -/

namespace HomologicalOrientation

section OpenCover

universe w

variable {M E : Type w} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ}

/-- Glue a family of homological orientations `oU i` on an open cover `U` of `M` that agree with a
pointwise local-orientation assignment `loc` via the excision isomorphisms of the inclusions
`U i → M`. -/
def ofOpenCover {ι : Type*} (U : ι → TopologicalSpace.Opens M) (hU : ∀ x : M, ∃ i, x ∈ U i)
    (loc : ∀ x : M, LocalOrientation M x n) (oU : ∀ i : ι, HomologicalOrientation (U i) E n)
    (hagree : ∀ (i : ι) (y : U i),
      loc y.val = (U i).isOpen.isOpenEmbedding_subtypeVal.localOrientationEquiv y n (oU i y)) :
    HomologicalOrientation M E n where
  toFun := loc
  localOrientationTransport_toFun' {x y} f := by
    let S : Subgroupoid (FundamentalGroupoid M) :=
      { arrows c d := {g | localOrientationTransport M E n g (loc c.as) = loc d.as}
        inv {c d g} hg := by
          rw [Set.mem_ofPred_eq, ← hg, ← Equiv.trans_apply, ← localOrientationTransport_comp]
          simp
        mul {c d e g} hg {g'} hg' := by
          rw [Set.mem_ofPred_eq, localOrientationTransport_comp, Equiv.trans_apply, hg, hg'] }
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top
        (U := fun i : ι ↦ (U i : Set M))
        (fun z ↦ let ⟨i, hi⟩ := hU z; ⟨i, (U i).isOpen.mem_nhds hi⟩)]
      refine iSup_le fun i ↦ ?_
      rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
      rintro ⟨⟨c⟩, ⟨d⟩, g⟩ -
      set subFun : C(U i, M) := ⟨Subtype.val, continuous_subtypeVal⟩
      set gM : FundamentalGroupoid.mk c.val ⟶ FundamentalGroupoid.mk d.val :=
        (FundamentalGroupoid.map subFun).map g
      change localOrientationTransport M E n gM (loc c.val) = loc d.val
      apply Subtype.ext
      rw [coe_localOrientationTransport M E n gM (loc c.val), hagree i c, hagree i d,
        IsOpenEmbedding.coe_localOrientationEquiv, IsOpenEmbedding.coe_localOrientationEquiv,
        ← (oU i).localOrientationTransport_apply g, coe_localOrientationTransport]
      have hnat :=
        localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom
          (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
          (M := U i) (E := E) (U i).isOpen.isOpenEmbedding_subtypeVal n g
      have happ := congrArg (fun ψ ↦ ψ.hom (oU i c).val) hnat.symm
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
      exact happ
    exact (hS ▸ trivial : f ∈ S.arrows x y)

/-- At each point `x`, `ofOpenCover U hU loc oU hagree` evaluates to `loc x`. -/
@[simp, grind =]
theorem ofOpenCover_apply {ι : Type*} (U : ι → TopologicalSpace.Opens M)
    (hU : ∀ x : M, ∃ i, x ∈ U i) (loc : ∀ x : M, LocalOrientation M x n)
    (oU : ∀ i : ι, HomologicalOrientation (U i) E n)
    (hagree : ∀ (i : ι) (y : U i),
      loc y.val = (U i).isOpen.isOpenEmbedding_subtypeVal.localOrientationEquiv y n (oU i y))
    (x : M) :
    ofOpenCover U hU loc oU hagree x = loc x :=
  (rfl)

end OpenCover

section Pullback

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ}

/-- Pullback of a homological orientation `o'` on `N` along an open embedding `j : M → N` between
Hausdorff manifolds of equal dimension `finrank ℝ E = finrank ℝ F`. -/
def comapOfIsOpenEmbedding (o' : HomologicalOrientation N F n) {j : M → N}
    (hj : IsOpenEmbedding j) (hEF : finrank ℝ E = finrank ℝ F) :
    HomologicalOrientation M E n where
  toFun x := (hj.localOrientationEquiv x n).symm (o' (j x))
  localOrientationTransport_toFun' {x y} f := by
    apply (hj.localOrientationEquiv y.as n).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have h :
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) hj y.as n).hom
          (localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E n f
            ((hj.localOrientationEquiv x.as n).symm (o' (j x.as))).val) =
        localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) N F n
          ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f)
          ((localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) hj x.as n).hom
            ((hj.localOrientationEquiv x.as n).symm (o' (j x.as))).val) :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans
        ((ConcreteCategory.congr_hom
          (localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom_of_finrank_eq
            (ModuleCat.of ℤ (ULift.{0} ℤ)) hj hEF n f) _).trans
          (ConcreteCategory.comp_apply _ _ _))
    rw [IsOpenEmbedding.coe_localOrientationEquiv, coe_localOrientationTransport, h,
      ← IsOpenEmbedding.coe_localOrientationEquiv, Equiv.apply_symm_apply]
    exact (coe_localOrientationTransport N F n _ _).symm.trans
      (congrArg Subtype.val (o'.localOrientationTransport_apply
        ((FundamentalGroupoid.map ⟨j, hj.continuous⟩).map f)))

/-- At `x`, `o'.comapOfIsOpenEmbedding hj hEF` corresponds to `o' (j x)` via excision. -/
@[simp, grind =]
theorem comapOfIsOpenEmbedding_apply (o' : HomologicalOrientation N F n) {j : M → N}
    (hj : IsOpenEmbedding j) (hEF : finrank ℝ E = finrank ℝ F) (x : M) :
    o'.comapOfIsOpenEmbedding hj hEF x = (hj.localOrientationEquiv x n).symm (o' (j x)) :=
  (rfl)

private theorem localOrientationEquiv_symm_comp_apply {W U : Type}
    [TopologicalSpace W] [TopologicalSpace U] [T1Space U] {i : W → U} {j : U → N}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (w : W)
    (z : LocalOrientation N (j (i w)) n) :
    hi.localOrientationEquiv w n (((hj.comp hi).localOrientationEquiv w n).symm z) =
      (hj.localOrientationEquiv (i w) n).symm z := by
  rw [← IsOpenEmbedding.localOrientationEquiv_trans hi hj, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply]

/-- Pullback of a homological orientation `o'` on `N` along a local homeomorphism `p : M → N`
between Hausdorff manifolds of equal dimension `finrank ℝ E = finrank ℝ F`. -/
def comapOfIsLocalHomeomorph (o' : HomologicalOrientation N F n) {p : M → N}
    (hp : IsLocalHomeomorph p) (hEF : finrank ℝ E = finrank ℝ F) :
    HomologicalOrientation M E n := by
  let φ : M → OpenPartialHomeomorph M N := fun x ↦ (hp x).choose
  have hφx : ∀ x, x ∈ (φ x).source := fun x ↦ (hp x).choose_spec.1
  have hφp : ∀ x, p = φ x := fun x ↦ (hp x).choose_spec.2
  let Uo : M → TopologicalSpace.Opens M := fun x ↦ ⟨(φ x).source, (φ x).open_source⟩
  have hopen (x : M) : IsOpenEmbedding (p ∘ (Subtype.val : Uo x → M)) := by
    have hrestrict : p ∘ (Subtype.val : Uo x → M) = (φ x).source.domRestrict (φ x) :=
      funext fun y ↦ congrFun (hφp x) y.val
    exact hrestrict ▸ (φ x).isOpenEmbedding_restrict
  let loc (x : M) : LocalOrientation M x n :=
    (Uo x).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hφx x⟩ n
      (((hopen x).localOrientationEquiv ⟨x, hφx x⟩ n).symm (o' (p x)))
  have hagree (b : M) (y : Uo b) :
      loc y.val =
        (Uo b).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv y n
          (((hopen b).localOrientationEquiv y n).symm (o' (p y.val))) := by
    let V : Set M := (φ b).source ∩ (φ y.val).source
    have hVo : IsOpen V := (φ b).open_source.inter (φ y.val).open_source
    have hyV : y.val ∈ V := ⟨y.property, hφx y.val⟩
    have hVb : V ⊆ (Uo b : Set M) := inter_subset_left
    have hVy : V ⊆ (Uo y.val : Set M) := inter_subset_right
    have hincl_b : IsOpenEmbedding (Set.inclusion hVb) :=
      IsOpenEmbedding.inclusion hVb (isOpen_induced_iff.2 ⟨V, hVo, by ext z; simp [V, Uo]⟩)
    have hincl_y : IsOpenEmbedding (Set.inclusion hVy) :=
      IsOpenEmbedding.inclusion hVy (isOpen_induced_iff.2 ⟨V, hVo, by ext z; simp [V, Uo]⟩)
    have hjV : IsOpenEmbedding (p ∘ (Subtype.val : V → M)) := (hopen b).comp hincl_b
    have h₁ :
        (Uo b).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv y n
            (((hopen b).localOrientationEquiv y n).symm (o' (p y.val))) =
          hVo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨y.val, hyV⟩ n
            ((hjV.localOrientationEquiv ⟨y.val, hyV⟩ n).symm (o' (p y.val))) := by
      have hc : hincl_b.localOrientationEquiv ⟨y.val, hyV⟩ n
          ((hjV.localOrientationEquiv ⟨y.val, hyV⟩ n).symm (o' (p y.val))) =
            ((hopen b).localOrientationEquiv y n).symm (o' (p y.val)) :=
        localOrientationEquiv_symm_comp_apply (n := n) hincl_b (hopen b) ⟨y.val, hyV⟩ (o' (p y.val))
      rw [← hc]
      change ((hincl_b.localOrientationEquiv ⟨y.val, hyV⟩ n).trans
        ((Uo b).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv
          (Set.inclusion hVb ⟨y.val, hyV⟩) n)) _ = _
      rw [IsOpenEmbedding.localOrientationEquiv_trans]
    have h₂ :
        loc y.val =
          hVo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨y.val, hyV⟩ n
            ((hjV.localOrientationEquiv ⟨y.val, hyV⟩ n).symm (o' (p y.val))) := by
      have hjVy : (hopen y.val).comp hincl_y = hjV := Subsingleton.elim _ _
      have hc := localOrientationEquiv_symm_comp_apply (n := n) hincl_y (hopen y.val) ⟨y.val, hyV⟩
        (o' (p y.val))
      rw [hjVy] at hc
      dsimp only [loc]
      rw [← hc]
      change ((hincl_y.localOrientationEquiv ⟨y.val, hyV⟩ n).trans
        ((Uo y.val).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv
          (Set.inclusion hVy ⟨y.val, hyV⟩) n)) _ = _
      rw [IsOpenEmbedding.localOrientationEquiv_trans]
    exact h₂.trans h₁.symm
  exact HomologicalOrientation.ofOpenCover Uo (fun b ↦ ⟨b, hφx b⟩) loc
    (fun b ↦ o'.comapOfIsOpenEmbedding (hopen b) hEF) hagree

/-- On any open sheet `U` over which a local homeomorphism `p : C(M, N)` restricts to an open
embedding `p ∘ Subtype.val`, the pulled-back orientation `o'.comapOfIsLocalHomeomorph` agrees with
the open-embedding pullback of `o'`. -/
theorem comapOfIsLocalHomeomorph_apply_of_isOpenEmbedding (o' : HomologicalOrientation N F n)
    {p : C(M, N)} (hp : IsLocalHomeomorph p) (hEF : finrank ℝ E = finrank ℝ F)
    {U : Set M} (hUo : IsOpen U) {x : M} (hx : x ∈ U)
    (hpU : IsOpenEmbedding (p ∘ (Subtype.val : U → M))) :
    (hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩ n).symm
        (o'.comapOfIsLocalHomeomorph hp hEF x) =
      (hpU.localOrientationEquiv ⟨x, hx⟩ n).symm (o' (p x)) := by
  let φ : OpenPartialHomeomorph M N := (hp x).choose
  have hφx : x ∈ φ.source := (hp x).choose_spec.1
  have hφp : (p : M → N) = φ := (hp x).choose_spec.2
  let Uox : TopologicalSpace.Opens M := ⟨φ.source, φ.open_source⟩
  let W : Set M := U ∩ (Uox : Set M)
  have hWo : IsOpen W := hUo.inter Uox.is_open'
  have hxW : x ∈ W := ⟨hx, hφx⟩
  have hWU : W ⊆ U := inter_subset_left
  have hWφ : W ⊆ (Uox : Set M) := inter_subset_right
  have hinclU : IsOpenEmbedding (Set.inclusion hWU) :=
    IsOpenEmbedding.inclusion hWU (isOpen_induced_iff.2 ⟨W, hWo, by ext z; simp [W]⟩)
  have hinclφ : IsOpenEmbedding (Set.inclusion hWφ) :=
    IsOpenEmbedding.inclusion hWφ (isOpen_induced_iff.2 ⟨W, hWo, by ext z; simp [W, Uox]⟩)
  have hpφ : IsOpenEmbedding (p ∘ (Subtype.val : Uox → M)) := by
    have hrestrict : (p : M → N) ∘ (Subtype.val : Uox → M) = φ.source.domRestrict φ :=
      funext fun y ↦ congrFun hφp y.val
    exact hrestrict ▸ φ.isOpenEmbedding_restrict
  have hpW : IsOpenEmbedding (p ∘ (Subtype.val : W → M)) := hpU.comp hinclU
  have hdef :
      o'.comapOfIsLocalHomeomorph hp hEF x =
        Uox.is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hφx⟩ n
          ((hpφ.localOrientationEquiv ⟨x, hφx⟩ n).symm (o' (p x))) := rfl
  apply (hinclU.localOrientationEquiv ⟨x, hxW⟩ n).symm.injective
  have h₁ :
      (hinclU.localOrientationEquiv ⟨x, hxW⟩ n).symm
          ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩ n).symm
            (o'.comapOfIsLocalHomeomorph hp hEF x)) =
        (hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxW⟩ n).symm
          (o'.comapOfIsLocalHomeomorph hp hEF x) := by
    apply (hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxW⟩ n).injective
    rw [Equiv.apply_symm_apply,
      ← IsOpenEmbedding.localOrientationEquiv_trans hinclU hUo.isOpenEmbedding_subtypeVal,
      Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h₂ :
      (hinclU.localOrientationEquiv ⟨x, hxW⟩ n).symm
          ((hpU.localOrientationEquiv ⟨x, hx⟩ n).symm (o' (p x))) =
        (hpW.localOrientationEquiv ⟨x, hxW⟩ n).symm (o' (p x)) := by
    apply (hpW.localOrientationEquiv ⟨x, hxW⟩ n).injective
    rw [Equiv.apply_symm_apply,
      ← IsOpenEmbedding.localOrientationEquiv_trans hinclU hpU,
      Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h₁, h₂, hdef]
  apply (hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxW⟩ n).injective
  have hpW_eq : hpφ.comp hinclφ = hpW := Subsingleton.elim _ _
  have hc := localOrientationEquiv_symm_comp_apply (n := n) hinclφ hpφ ⟨x, hxW⟩ (o' (p x))
  rw [hpW_eq] at hc
  rw [Equiv.apply_symm_apply, ← hc]
  change ((hinclφ.localOrientationEquiv ⟨x, hxW⟩ n).trans
    (Uox.is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv
      (Set.inclusion hWφ ⟨x, hxW⟩) n)) _ = _
  rw [IsOpenEmbedding.localOrientationEquiv_trans]

/-- Every local homeomorphism `p : C(M, N)` has local index `+1` everywhere with respect to the
pulled-back orientation `o'.comapOfIsLocalHomeomorph hp (hE.trans hF.symm)` and `o'`. -/
@[simp]
theorem localIndex_comapOfIsLocalHomeomorph (o' : HomologicalOrientation N F n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {p : C(M, N)} (hp : IsLocalHomeomorph p)
    (x : M) :
    (o'.comapOfIsLocalHomeomorph hp (hE.trans hF.symm)).localIndex o' p x = 1 := by
  obtain ⟨φ, hφx, hφp⟩ := hp x
  have hUo : IsOpen φ.source := φ.open_source
  have hpU : IsOpenEmbedding (p ∘ (Subtype.val : φ.source → M)) := by
    have hrestrict : (p : M → N) ∘ (Subtype.val : φ.source → M) = φ.source.domRestrict φ :=
      funext fun y ↦ congrFun hφp y.val
    exact hrestrict ▸ φ.isOpenEmbedding_restrict
  have hiso : ∀ z ∈ φ.source, p z = p x → z = x := fun z hz hpz ↦
    congrArg Subtype.val (hpU.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨x, hφx⟩) hpz)
  rw [(o'.comapOfIsLocalHomeomorph hp (hE.trans hF.symm)).localIndex_eq_iff o' hF p rfl hUo hφx
    hiso, one_smul,
    comapOfIsLocalHomeomorph_apply_of_isOpenEmbedding o' hp (hE.trans hF.symm) hUo hφx hpU]
  exact hpU.localHomologyMap_localOrientationEquiv_symm ⟨x, hφx⟩ (o' (p x)) _

end Pullback

end HomologicalOrientation

end TauCeti

end
