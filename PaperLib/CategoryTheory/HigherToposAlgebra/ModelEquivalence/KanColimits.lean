module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.QuillenCriteria
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Kan–Quillen Colimit Stability and Coproduct Pushout Decompositions

This module proves the simplicial-set and categorical colimit stability lemmas needed for the
fixed-object and full Bergner model structures:

1. **Kan–Quillen stability lemmas on `SSet.{u}`**:
   - `SSet.modelCategoryQuillen.isLeftProper`: `SSet.modelCategoryQuillen` is left proper.
   - `SSet.modelCategoryQuillen.weakEquivalence_tensorHom`: Kan–Quillen weak equivalences are
     closed under binary Cartesian products (`⊗ₘ`).
   - `SSet.modelCategoryQuillen.weakEquivalence_colimit_map_of_mono`: filtered colimits of
     Kan–Quillen weak equivalences between diagrams with monomorphic transitions are Kan–Quillen
     weak equivalences.
   - `SSet.modelCategoryQuillen.weakEquivalence_of_transfiniteComposition_mono`: `u`-indexed
     transfinite compositions of monomorphic Kan–Quillen weak equivalences are Kan–Quillen weak
     equivalences.
2. **Coproduct pushouts as transfinite compositions**:
   - `CategoryTheory.MorphismProperty.pushouts_coproducts_le_transfiniteCompositions_pushouts`:
     in any `u`-cocomplete category, every pushout of a `u`-coproduct of morphisms in `P` is a
     `u`-indexed transfinite composition of single pushouts of morphisms in `P`.

## References

* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  MorphismProperty HomotopicalAlgebra Topology
open scoped unitInterval

universe u

/-! ### 1. Kan–Quillen Stability Lemmas on `SSet.{u}` -/

namespace SSet.modelCategoryQuillen

open scoped SSet.modelCategoryQuillen

/-- The Kan–Quillen model category on `SSet.{u}` is left proper (all objects are cofibrant). -/
instance isLeftProper : IsLeftProper SSet.{u} :=
  HomotopicalAlgebra.ModelEquivalence.isLeftProper_of_all_cofibrant fun _ ↦ by
    rw [isCofibrant_iff, cofibration_iff]
    exact monomorphisms.infer_property _

/-- Left whiskering `X ◁ g` preserves Kan–Quillen weak equivalences. -/
theorem weakEquivalence_whiskerLeft (X : SSet.{u}) {Y₁ Y₂ : SSet.{u}} (g : Y₁ ⟶ Y₂)
    [WeakEquivalence g] : WeakEquivalence (X ◁ g) := by
  let fac := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) g
  have hi_anod : anodyneExtensions fac.i := by
    rw [← trivialCofibrations_eq_anodyneExtensions]; exact fac.hi
  have _ : WeakEquivalence fac.p := by
    rw [HomotopicalAlgebra.weakEquivalence_iff]
    exact (weakEquivalences SSet.{u}).of_precomp fac.i fac.p fac.hi.2
      (by rw [fac.fac]; exact mem_weakEquivalences g)
  have _ : Fibration fac.p := (fibration_iff _).mpr fac.hp
  have hp_rlp : (monomorphisms SSet.{u}).rlp fac.p :=
    rlp_monomorphisms_of_fibration_weakEquivalence fac.p
  have _ : WeakEquivalence (X ◁ fac.i) :=
    (HomotopicalAlgebra.weakEquivalence_iff _).mpr
      (weakEquivalence_of_anodyneExtensions _ (hi_anod.whiskerLeft X))
  have hpb : IsPullback (X ◁ fac.p) (snd X fac.Z) (snd X Y₂) fac.p :=
    IsPullback.of_isLimit
      (c := PullbackCone.mk (X ◁ fac.p) (snd X fac.Z) (by simp))
      (PullbackCone.IsLimit.mk (by simp)
        (fun s ↦ lift (s.fst ≫ fst X Y₂) s.snd)
        (fun s ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [s.condition])
        (fun _ ↦ by simp)
        (fun s m hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · have h1 := congrArg (· ≫ fst X Y₂) hm₁
            simpa [Category.assoc] using h1
          · simpa using hm₂))
  have hXp_rlp : (monomorphisms SSet.{u}).rlp (X ◁ fac.p) :=
    MorphismProperty.of_isPullback hpb.flip hp_rlp
  have _ : WeakEquivalence (X ◁ fac.p) := weakEquivalence_of_rlp_monomorphisms hXp_rlp
  rw [← fac.fac, MonoidalCategory.whiskerLeft_comp]
  infer_instance

/-- Right whiskering `f ▷ Y` preserves Kan–Quillen weak equivalences. -/
theorem weakEquivalence_whiskerRight {X₁ X₂ : SSet.{u}} (f : X₁ ⟶ X₂) (Y : SSet.{u})
    [WeakEquivalence f] : WeakEquivalence (f ▷ Y) := by
  have hcomm : f ▷ Y = (β_ X₁ Y).hom ≫ (Y ◁ f) ≫ (β_ Y X₂).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have _ : WeakEquivalence (Y ◁ f) := weakEquivalence_whiskerLeft Y f
  rw [hcomm]
  infer_instance

/-- Binary Cartesian products `f ⊗ₘ g` preserve Kan–Quillen weak equivalences. -/
theorem weakEquivalence_tensorHom {X₁ X₂ Y₁ Y₂ : SSet.{u}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    [WeakEquivalence f] [WeakEquivalence g] : WeakEquivalence (f ⊗ₘ g) := by
  have _ : WeakEquivalence (f ▷ Y₁) := weakEquivalence_whiskerRight f Y₁
  have _ : WeakEquivalence (X₂ ◁ g) := weakEquivalence_whiskerLeft X₂ g
  rw [MonoidalCategory.tensorHom_def]
  infer_instance

/-- In a filtered colimit of simplicial sets with monomorphic transition maps, every cocone
inclusion is a monomorphism. -/
lemma mono_ι_of_filtered_mono {J : Type u} [SmallCategory J] [IsFiltered J]
    {X : J ⥤ SSet.{u}} {c : Cocone X} (hc : IsColimit c)
    (hmono : ∀ ⦃i j : J⦄ (φ : i ⟶ j), Mono (X.map φ)) (j : J) :
    Mono (c.ι.app j) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro a b hab
  let E : SSet.{u} ⥤ Type u := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  have hcE : IsColimit (E.mapCocone c) := isColimitOfPreserves E hc
  obtain ⟨k, φ, hφ⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcE a b).1 hab
  have hinj : Function.Injective ((X.map φ).app d) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (X.map φ)).1 (hmono φ) d)
  exact hinj hφ

private lemma exists_lift_of_compactSpace_filtered_mono
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {X : J ⥤ SSet.{u}} {c : Cocone X} (hc : IsColimit c)
    (hmono : ∀ ⦃i j : J⦄ (φ : i ⟶ j), Mono (X.map φ))
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, |c.pt|)) :
    ∃ (j : J) (g' : C(K, |X.obj j|)), (toTop.map (c.ι.app j)).hom.comp g' = g := by
  classical
  obtain ⟨A, hAfin, hAg⟩ := exists_fin_subcx_of_isCompact (isCompact_range g.continuous)
  have _ : A.toSSet.Finite := hAfin
  let s : Finset A.toSSet.N := Set.Finite.toFinset (Set.toFinite Set.univ)
  have hstage : ∀ τ : A.toSSet.N, ∃ (j : J) (y : (X.obj j) _⦋τ.dim⦌),
      (c.ι.app j).app (op ⦋τ.dim⦌) y = A.ι.app (op ⦋τ.dim⦌) τ.simplex := fun τ ↦ by
    let E : SSet.{u} ⥤ Type u := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋τ.dim⦌)
    exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves E hc)
      (A.ι.app (op ⦋τ.dim⦌) τ.simplex)
  choose jτ yτ hyτ using hstage
  let j₀ : J := IsFiltered.sup (s.image jτ) ∅
  have hleA : A ≤ Subcomplex.range (c.ι.app j₀) := by
    intro d x hx
    rcases d with ⟨⟨n⟩⟩
    obtain ⟨m, φ, _, τ, hxτ⟩ := A.toSSet.exists_nonDegenerate ⟨x, hx⟩
    let τN : A.toSSet.N := SSet.N.mk τ.val τ.property
    have hjτ : jτ τN ∈ s.image jτ := Finset.mem_image.2 ⟨τN, by simp [s], rfl⟩
    let u : jτ τN ⟶ j₀ := IsFiltered.toSup (s.image jτ) ∅ hjτ
    refine ⟨(X.obj j₀).map φ.op (((X.map u).app (op ⦋m⦌)) (yτ τN)), ?_⟩
    have h1 := NatTrans.naturality_apply (c.ι.app j₀) φ.op (((X.map u).app (op ⦋m⦌)) (yτ τN))
    have h2 : (c.ι.app j₀).app (op ⦋m⦌) (((X.map u).app (op ⦋m⦌)) (yτ τN)) =
        (c.ι.app (jτ τN)).app (op ⦋m⦌) (yτ τN) := by
      have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (c.w u) (op ⦋m⦌)) (yτ τN)
      exact hw
    have h3 : A.ι.app (op ⦋n⦌) ⟨x, hx⟩ = (c.pt).map φ.op (A.ι.app (op ⦋m⦌) τN.simplex) := by
      have hn := NatTrans.naturality_apply A.ι φ.op τN.simplex
      have hx' : (⟨x, hx⟩ : A.toSSet.obj (op ⦋n⦌)) = A.toSSet.map φ.op τN.simplex := hxτ
      rw [hx']
      exact hn.symm
    exact h1.trans ((congrArg ((c.pt).map φ.op) (h2.trans (hyτ τN))).trans h3.symm)
  have _ : Mono (c.ι.app j₀) := mono_ι_of_filtered_mono hc hmono j₀
  have hsub : Set.range (toTop.map A.ι) ⊆ Set.range (toTop.map (c.ι.app j₀)) := by
    have hinv : inv (Subcomplex.toRange (c.ι.app j₀)) ≫ c.ι.app j₀ =
        (Subcomplex.range (c.ι.app j₀)).ι := by
      rw [IsIso.inv_comp_eq]
      exact (Subcomplex.toRange_ι (c.ι.app j₀)).symm
    have hfac : A.ι = (Subcomplex.homOfLE hleA ≫ inv (Subcomplex.toRange (c.ι.app j₀))) ≫
        c.ι.app j₀ := by
      rw [Category.assoc, hinv]
      exact (Subcomplex.homOfLE_ι hleA).symm
    rw [hfac, Functor.map_comp, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have hrange : Set.range g ⊆ Set.range (toTop.map (c.ι.app j₀)) := hAg.trans hsub
  choose f hf using fun p ↦ hrange ⟨p, rfl⟩
  have hemb := (isClosedEmbedding_toTop_map_of_mono (c.ι.app j₀)).isEmbedding
  have hfg : (toTop.map (c.ι.app j₀)) ∘ f = g := funext hf
  exact ⟨j₀, ⟨f, hemb.isInducing.continuous_iff.2 (hfg ▸ g.continuous)⟩, ContinuousMap.ext hf⟩

/-- A natural transformation `α : X ⟶ Y` of `u`-small filtered diagrams in `SSet.{u}` whose
transition maps are monomorphisms and whose components are Kan–Quillen weak equivalences induces a
Kan–Quillen weak equivalence on colimits. -/
theorem weakEquivalence_colimit_map_of_mono {J : Type u} [SmallCategory J] [IsFiltered J]
    {X Y : J ⥤ SSet.{u}} {cX : Cocone X} {cY : Cocone Y}
    (hcX : IsColimit cX) (hcY : IsColimit cY)
    (hX : ∀ ⦃i j : J⦄ (φ : i ⟶ j), Mono (X.map φ))
    (hY : ∀ ⦃i j : J⦄ (φ : i ⟶ j), Mono (Y.map φ))
    (α : X ⟶ Y) (hα : ∀ j : J, WeakEquivalence (α.app j))
    (f : cX.pt ⟶ cY.pt) (hf : ∀ j : J, cX.ι.app j ≫ f = α.app j ≫ cY.ι.app j) :
    WeakEquivalence f := by
  have hmonoX (j : J) : Mono (cX.ι.app j) := mono_ι_of_filtered_mono hcX hX j
  have hmonoY (j : J) : Mono (cY.ι.app j) := mono_ι_of_filtered_mono hcY hY j
  have htop_comm (j : J) : toTop.map (cX.ι.app j) ≫ toTop.map f =
      toTop.map (α.app j) ≫ toTop.map (cY.ι.app j) := by
    rw [← toTop.map_comp, ← toTop.map_comp, hf j]
  have htop_colimX : IsColimit (toTop.mapCocone cX) := isColimitOfPreserves toTop hcX
  have htop_colimY : IsColimit (toTop.mapCocone cY) := isColimitOfPreserves toTop hcY
  have hembX (j : J) :=
    let _ := hmonoX j; isClosedEmbedding_toTop_map_of_mono (cX.ι.app j)
  have hembY (j : J) :=
    let _ := hmonoY j; isClosedEmbedding_toTop_map_of_mono (cY.ι.app j)
  rw [weakEquivalence_iff]
  refine ⟨fun y ↦ ?_, fun k x₀ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨j, y', rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) htop_colimY) y
    have hαj := (weakEquivalence_iff (α.app j)).1 (hα j)
    obtain ⟨x', hjoin⟩ := hαj.exists_joined y'
    refine ⟨toTop.map (cX.ι.app j) x', ?_⟩
    change Joined ((toTop.map (cX.ι.app j) ≫ toTop.map f) x') (toTop.map (cY.ι.app j) y')
    rw [htop_comm j, ConcreteCategory.comp_apply]
    exact hjoin.map (toTop.map (cY.ι.app j)).hom.continuous
  · intro a b hab
    induction a using Quotient.inductionOn with | h γ₀ =>
    induction b using Quotient.inductionOn with | h γ₁ =>
    obtain ⟨j₀, γ₀', hγ₀'⟩ := exists_lift_of_compactSpace_filtered_mono hcX hX γ₀.val
    obtain ⟨j₁, γ₁', hγ₁'⟩ := exists_lift_of_compactSpace_filtered_mono hcX hX γ₁.val
    obtain ⟨H⟩ := Quotient.exact hab
    obtain ⟨j₂, H', hH'⟩ := exists_lift_of_compactSpace_filtered_mono hcY hY H.toContinuousMap
    obtain ⟨jx, xj₀, hxj₀⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) htop_colimX) x₀
    classical
    let s : Finset J := {j₀, j₁, j₂, jx}
    let j : J := IsFiltered.sup s ∅
    let u₀ : j₀ ⟶ j := IsFiltered.toSup s ∅ (by simp [s])
    let u₁ : j₁ ⟶ j := IsFiltered.toSup s ∅ (by simp [s])
    let u₂ : j₂ ⟶ j := IsFiltered.toSup s ∅ (by simp [s])
    let ux : jx ⟶ j := IsFiltered.toSup s ∅ (by simp [s])
    let x' : |X.obj j| := toTop.map (X.map ux) xj₀
    have hx' : toTop.map (cX.ι.app j) x' = x₀ := by
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, cX.w ux]; exact hxj₀
    have hinjX := (hembX j).injective
    have hinjY := (hembY j).injective
    let γ₀j : C(I^(Fin k), |X.obj j|) := (toTop.map (X.map u₀)).hom.comp γ₀'
    let γ₁j : C(I^(Fin k), |X.obj j|) := (toTop.map (X.map u₁)).hom.comp γ₁'
    let Hj : C(I × I^(Fin k), |Y.obj j|) := (toTop.map (Y.map u₂)).hom.comp H'
    have hγ₀j (t : I^(Fin k)) : toTop.map (cX.ι.app j) (γ₀j t) = γ₀ t := by
      change (toTop.map (X.map u₀) ≫ toTop.map (cX.ι.app j)) (γ₀' t) = γ₀ t
      rw [← toTop.map_comp, cX.w u₀]
      exact congrArg (fun q : C(I^(Fin k), |cX.pt|) ↦ q t) hγ₀'
    have hγ₁j (t : I^(Fin k)) : toTop.map (cX.ι.app j) (γ₁j t) = γ₁ t := by
      change (toTop.map (X.map u₁) ≫ toTop.map (cX.ι.app j)) (γ₁' t) = γ₁ t
      rw [← toTop.map_comp, cX.w u₁]
      exact congrArg (fun q : C(I^(Fin k), |cX.pt|) ↦ q t) hγ₁'
    have hHj (p : I × I^(Fin k)) : toTop.map (cY.ι.app j) (Hj p) = H p := by
      change (toTop.map (Y.map u₂) ≫ toTop.map (cY.ι.app j)) (H' p) = H p
      rw [← toTop.map_comp, cY.w u₂]
      exact congrArg (fun q : C(I × I^(Fin k), |cY.pt|) ↦ q p) hH'
    let l₀ : GenLoop (Fin k) |X.obj j| x' :=
      ⟨γ₀j, fun t ht ↦ hinjX ((hγ₀j t).trans ((γ₀.property t ht).trans hx'.symm))⟩
    let l₁ : GenLoop (Fin k) |X.obj j| x' :=
      ⟨γ₁j, fun t ht ↦ hinjX ((hγ₁j t).trans ((γ₁.property t ht).trans hx'.symm))⟩
    have hH_rel : GenLoop.Homotopic
        (GenLoop.map (toTop.map (α.app j)).hom rfl l₀)
        (GenLoop.map (toTop.map (α.app j)).hom rfl l₁) :=
      ⟨{ toContinuousMap := Hj
         map_zero_left := fun t ↦ hinjY (by
           have h0 := H.apply_zero t
           have hc : toTop.map f (toTop.map (cX.ι.app j) (γ₀j t)) =
               toTop.map (cY.ι.app j) (toTop.map (α.app j) (γ₀j t)) :=
             ConcreteCategory.congr_hom (htop_comm j) (γ₀j t)
           have hgoal := (hHj (0, t)).trans h0
           simp only [GenLoop.coe_coe, GenLoop.map_apply] at hgoal ⊢
           exact hgoal.trans (by rw [← hγ₀j t]; exact hc))
         map_one_left := fun t ↦ hinjY (by
           have h1 := H.apply_one t
           have hc : toTop.map f (toTop.map (cX.ι.app j) (γ₁j t)) =
               toTop.map (cY.ι.app j) (toTop.map (α.app j) (γ₁j t)) :=
             ConcreteCategory.congr_hom (htop_comm j) (γ₁j t)
           have hgoal := (hHj (1, t)).trans h1
           simp only [GenLoop.coe_coe, GenLoop.map_apply] at hgoal ⊢
           exact hgoal.trans (by rw [← hγ₁j t]; exact hc))
         prop' := fun s' t ht ↦ hinjY (by
           have hb := H.prop' s' t ht
           have hc : toTop.map f (toTop.map (cX.ι.app j) (γ₀j t)) =
               toTop.map (cY.ι.app j) (toTop.map (α.app j) (γ₀j t)) :=
             ConcreteCategory.congr_hom (htop_comm j) (γ₀j t)
           have hgoal := (hHj (s', t)).trans hb
           simp only [GenLoop.coe_coe, GenLoop.map_apply] at hgoal ⊢
           exact hgoal.trans (by rw [← hγ₀j t]; exact hc)) }⟩
    have hαj := (weakEquivalence_iff (α.app j)).1 (hα j)
    have heq : (⟦l₀⟧ : HomotopyGroup (Fin k) |X.obj j| x') = ⟦l₁⟧ :=
      (hαj.bijective k x').1 (Quotient.sound hH_rel)
    obtain ⟨Hx⟩ := Quotient.exact heq
    refine Quotient.sound ⟨{
      toFun := fun p ↦ toTop.map (cX.ι.app j) (Hx p)
      continuous_toFun := (toTop.map (cX.ι.app j)).hom.continuous.comp Hx.continuous
      map_zero_left := fun t ↦ by
        have h0 : Hx (0, t) = γ₀j t := Hx.apply_zero t
        change toTop.map (cX.ι.app j) (Hx (0, t)) = γ₀ t
        rw [h0]; exact hγ₀j t
      map_one_left := fun t ↦ by
        have h1 : Hx (1, t) = γ₁j t := Hx.apply_one t
        change toTop.map (cX.ι.app j) (Hx (1, t)) = γ₁ t
        rw [h1]; exact hγ₁j t
      prop' := fun s' t ht ↦ by
        have hb : Hx (s', t) = γ₀j t := Hx.prop' s' t ht
        change toTop.map (cX.ι.app j) (Hx (s', t)) = γ₀ t
        rw [hb]; exact hγ₀j t }⟩
  · intro z
    induction z using Quotient.inductionOn with | h γ =>
    obtain ⟨j₀, γ', hγ'⟩ := exists_lift_of_compactSpace_filtered_mono hcY hY γ.val
    obtain ⟨jx, xj₀, hxj₀⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) htop_colimX) x₀
    let j : J := IsFiltered.max j₀ jx
    let v₀ : j₀ ⟶ j := IsFiltered.leftToMax j₀ jx
    let vx : jx ⟶ j := IsFiltered.rightToMax j₀ jx
    let x' : |X.obj j| := toTop.map (X.map vx) xj₀
    have hx' : toTop.map (cX.ι.app j) x' = x₀ := by
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, cX.w vx]; exact hxj₀
    let γj : C(I^(Fin k), |Y.obj j|) := (toTop.map (Y.map v₀)).hom.comp γ'
    have hγj (t : I^(Fin k)) : toTop.map (cY.ι.app j) (γj t) = γ t := by
      change (toTop.map (Y.map v₀) ≫ toTop.map (cY.ι.app j)) (γ' t) = γ t
      rw [← toTop.map_comp, cY.w v₀]
      exact congrArg (fun q : C(I^(Fin k), |cY.pt|) ↦ q t) hγ'
    have hinjY := (hembY j).injective
    let lY : GenLoop (Fin k) |Y.obj j| (toTop.map (α.app j) x') :=
      ⟨γj, fun t ht ↦ hinjY (by
        have hc : toTop.map f (toTop.map (cX.ι.app j) x') =
            toTop.map (cY.ι.app j) (toTop.map (α.app j) x') :=
          ConcreteCategory.congr_hom (htop_comm j) x'
        rw [hx'] at hc
        exact (hγj t).trans ((γ.property t ht).trans hc))⟩
    have hαj := (weakEquivalence_iff (α.app j)).1 (hα j)
    obtain ⟨a, ha⟩ := (hαj.bijective k x').2 ⟦lY⟧
    induction a using Quotient.inductionOn with | h lX =>
    obtain ⟨H⟩ := Quotient.exact ha
    refine ⟨⟦GenLoop.map (toTop.map (cX.ι.app j)).hom hx' lX⟧, Quotient.sound ⟨{
      toFun := fun p ↦ toTop.map (cY.ι.app j) (H p)
      continuous_toFun := (toTop.map (cY.ι.app j)).hom.continuous.comp H.continuous
      map_zero_left := fun t ↦ by
        have h0 := H.apply_zero t
        have hc := ConcreteCategory.congr_hom (htop_comm j) (lX t)
        simpa [GenLoop.map_apply] using (congrArg (toTop.map (cY.ι.app j)) h0).trans (by
          simpa [GenLoop.map_apply] using hc.symm)
      map_one_left := fun t ↦ by
        have h1 : H (1, t) = γj t := H.apply_one t
        change toTop.map (cY.ι.app j) (H (1, t)) = γ t
        rw [h1]; exact hγj t
      prop' := fun s' t ht ↦ by
        have hb := H.prop' s' t ht
        have hc := ConcreteCategory.congr_hom (htop_comm j) (lX t)
        simpa [GenLoop.map_apply] using (congrArg (toTop.map (cY.ι.app j)) hb).trans (by
          simpa [GenLoop.map_apply] using hc.symm) }⟩⟩

private abbrev isFilteredOfLinearOrder {K : Type u} [LinearOrder K] [Nonempty K] : IsFiltered K :=
  { cocone_objs := fun a b ↦ ⟨max a b, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _),
      trivial⟩
    cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
    nonempty := inferInstance }

/-- Any `u`-indexed transfinite composition of monomorphic Kan–Quillen weak equivalences in
`SSet.{u}` is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_of_transfiniteComposition_mono
    {J : Type u} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    {X Y : SSet.{u}} {f : X ⟶ Y}
    (c : (monomorphisms SSet.{u} ⊓ weakEquivalences SSet.{u}).TransfiniteCompositionOfShape J f) :
    WeakEquivalence f := by
  have hle : ∀ (j : J) (i : J) (h : i ≤ j),
      Mono (c.F.map (homOfLE h)) ∧ WeakEquivalence (c.F.map (homOfLE h)) := fun j ↦ by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      intro i h
      have hij : i = j := le_antisymm h (hj h)
      subst hij
      rw [show homOfLE (le_rfl : i ≤ i) = 𝟙 i from rfl, c.F.map_id]
      exact ⟨inferInstance, inferInstance⟩
    | succ j hj ih =>
      intro i h
      rcases eq_or_lt_of_le h with rfl | hlt
      · rw [show homOfLE (le_rfl : Order.succ j ≤ Order.succ j) = 𝟙 _ from rfl, c.F.map_id]
        exact ⟨inferInstance, inferInstance⟩
      · have hij : i ≤ j := Order.le_of_lt_succ hlt
        obtain ⟨_, _⟩ := ih i hij
        have hstep := c.map_mem j hj
        have _ : Mono (c.F.map (homOfLE (Order.le_succ j))) := hstep.1
        have _ : WeakEquivalence (c.F.map (homOfLE (Order.le_succ j))) :=
          (HomotopicalAlgebra.weakEquivalence_iff _).mpr hstep.2
        have hcomp : c.F.map (homOfLE h) =
            c.F.map (homOfLE hij) ≫ c.F.map (homOfLE (Order.le_succ j)) := by
          rw [← c.F.map_comp]; rfl
        rw [hcomp]
        exact ⟨mono_comp _ _, inferInstance⟩
    | isSuccLimit j hj ih =>
      intro i h
      rcases eq_or_lt_of_le h with rfl | hlt
      · rw [show homOfLE (le_rfl : i ≤ i) = 𝟙 i from rfl, c.F.map_id]
        exact ⟨inferInstance, inferInstance⟩
      · let F' : Set.Iio j ⥤ SSet.{u} :=
          (Set.principalSegIio j).monotone.functor ⋙ c.F
        let coc : Cocone F' :=
          { pt := c.F.obj j
            ι :=
              { app := fun a ↦ c.F.map (homOfLE a.property.le)
                naturality := fun _ _ _ ↦ by
                  dsimp [F']
                  rw [Category.comp_id, ← c.F.map_comp]; rfl } }
        have hcoc : IsColimit coc := (c.isWellOrderContinuous.nonempty_isColimit j hj).some
        have _ : Nonempty (Set.Iio j) := ⟨⟨i, hlt⟩⟩
        let _ : IsFiltered (Set.Iio j) := isFilteredOfLinearOrder
        have hmonoF' : ∀ ⦃a b : Set.Iio j⦄ (φ : a ⟶ b), Mono (F'.map φ) := fun a b φ ↦
          (ih b.val b.property a.val (leOfHom φ)).1
        have hm_all : Mono (coc.ι.app ⟨i, hlt⟩) := mono_ι_of_filtered_mono hcoc hmonoF' ⟨i, hlt⟩
        let J' := Set.Ico i j
        have _ : Nonempty J' := ⟨⟨i, le_rfl, hlt⟩⟩
        let _ : IsFiltered J' := isFilteredOfLinearOrder
        let G : J' ⥤ SSet.{u} :=
          (Monotone.functor (f := (Subtype.val : J' → J)) fun _ _ h ↦ h) ⋙ c.F
        let cocG : Cocone G :=
          { pt := c.F.obj j
            ι :=
              { app := fun a ↦ c.F.map (homOfLE a.property.2.le)
                naturality := fun _ _ _ ↦ by
                  dsimp [G]; rw [Category.comp_id, ← c.F.map_comp]; rfl } }
        let liftCoc (s : Cocone G) : Cocone F' :=
          { pt := s.pt
            ι :=
              { app := fun a ↦
                  c.F.map (homOfLE (le_max_right i a.val)) ≫
                    s.ι.app ⟨max i a.val, le_max_left _ _, max_lt hlt a.property⟩
                naturality := fun a b u ↦ by
                  dsimp only [F', Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
                    Functor.const_obj_map]
                  rw [Category.comp_id, ← Category.assoc, ← c.F.map_comp]
                  have hmax : max i a.val ≤ max i b.val := max_le_max_left i (leOfHom u)
                  have hw := s.w (homOfLE hmax :
                    (⟨max i a.val, le_max_left _ _, max_lt hlt a.property⟩ : J') ⟶
                      ⟨max i b.val, le_max_left _ _, max_lt hlt b.property⟩)
                  dsimp only [G, Functor.comp_map] at hw
                  rw [← hw, ← Category.assoc, ← c.F.map_comp]
                  rfl } }
        have hcocG : IsColimit cocG :=
          { desc := fun s ↦ hcoc.desc (liftCoc s)
            fac := fun s a ↦ by
              have h := hcoc.fac (liftCoc s) ⟨a.val, a.property.2⟩
              dsimp only [coc, liftCoc] at h
              change c.F.map (homOfLE a.property.2.le) ≫ hcoc.desc (liftCoc s) = s.ι.app a
              rw [h]
              have hmax : max i a.val = a.val := max_eq_right a.property.1
              have hpair : (⟨max i a.val, le_max_left _ _, max_lt hlt a.property.2⟩ : J') = a :=
                Subtype.ext hmax
              have hcast : ∀ (b : J') (hb : b = a),
                  c.F.map (homOfLE (by rw [hb] : a.val ≤ b.val)) ≫ s.ι.app b = s.ι.app a := by
                rintro b rfl
                rw [show homOfLE (le_rfl : b.val ≤ b.val) = 𝟙 b.val from rfl, c.F.map_id,
                  Category.id_comp]
              exact hcast _ hpair
            uniq := fun s m hm ↦ hcoc.uniq (liftCoc s) m fun a ↦ by
              dsimp only [coc, liftCoc]
              have h1 := hm ⟨max i a.val, le_max_left _ _, max_lt hlt a.property⟩
              dsimp only [cocG] at h1
              rw [← h1, ← Category.assoc, ← c.F.map_comp]
              rfl }
        let Cconst : J' ⥤ SSet.{u} := (Functor.const J').obj (c.F.obj i)
        let cocConst : Cocone Cconst :=
          { pt := c.F.obj i
            ι := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp [Cconst] } }
        have hcocConst : IsColimit cocConst :=
          { desc := fun s ↦ s.ι.app ⟨i, le_rfl, hlt⟩
            fac := fun s a ↦ by
              have hw := s.w (homOfLE a.property.1 : (⟨i, le_rfl, hlt⟩ : J') ⟶ a)
              simpa [Cconst, cocConst] using hw.symm
            uniq := fun s m hm ↦ by simpa [cocConst] using hm ⟨i, le_rfl, hlt⟩ }
        let α : Cconst ⟶ G :=
          { app := fun a ↦ c.F.map (homOfLE a.property.1)
            naturality := fun _ _ _ ↦ by
              dsimp [Cconst, G]; rw [Category.id_comp, ← c.F.map_comp]; rfl }
        have hw : WeakEquivalence (c.F.map (homOfLE h)) :=
          weakEquivalence_colimit_map_of_mono hcocConst hcocG
            (fun _ _ _ ↦ by dsimp [Cconst]; infer_instance)
            (fun a b φ ↦ (ih b.val b.property.2 a.val (leOfHom φ)).1)
            α (fun a ↦ (ih a.val a.property.2 i a.property.1).2)
            (c.F.map (homOfLE h))
            (fun _ ↦ by dsimp [cocConst, cocG, α]; rw [Category.id_comp, ← c.F.map_comp]; rfl)
        exact ⟨hm_all, hw⟩
  have _ : Nonempty J := ⟨⊥⟩
  let _ : IsFiltered J := isFilteredOfLinearOrder
  let Cconst : J ⥤ SSet.{u} := (Functor.const J).obj (c.F.obj ⊥)
  let cocConst : Cocone Cconst :=
    { pt := c.F.obj ⊥
      ι := { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp [Cconst] } }
  have hcocConst : IsColimit cocConst :=
    { desc := fun s ↦ s.ι.app ⊥
      fac := fun s a ↦ by
        have hw := s.w (homOfLE bot_le : (⊥ : J) ⟶ a)
        simpa [Cconst, cocConst] using hw.symm
      uniq := fun s m hm ↦ by simpa [cocConst] using hm ⊥ }
  let α : Cconst ⟶ c.F :=
    { app := fun _ ↦ c.F.map (homOfLE bot_le)
      naturality := fun _ _ _ ↦ by
        dsimp [Cconst]; rw [Category.id_comp, ← c.F.map_comp]; rfl }
  have _ : WeakEquivalence (c.incl.app ⊥) :=
    weakEquivalence_colimit_map_of_mono hcocConst c.isColimit
      (fun _ _ _ ↦ by dsimp [Cconst]; infer_instance)
      (fun a b φ ↦ (hle b a (leOfHom φ)).1)
      α (fun j ↦ (hle j ⊥ bot_le).2)
      (c.incl.app ⊥)
      (fun j ↦ by
        dsimp [cocConst, α]
        rw [Category.id_comp]
        exact ((c.incl.naturality (homOfLE bot_le : (⊥ : J) ⟶ j)).trans
          (Category.comp_id _)).symm)
  rw [← c.fac]
  infer_instance

end SSet.modelCategoryQuillen

/-! ### 2. Pushouts of Coproducts as Transfinite Compositions of Single Pushouts -/

namespace CategoryTheory.MorphismProperty

section CoproductPushouts

variable {C : Type*} [Category.{u} C] [HasColimitsOfSize.{u, u} C]

private abbrev CoprodIdx (α : Type u) : Type u :=
  (Order.succ (Ordinal.type (@WellOrderingRel α))).ToType

private noncomputable def coprodOrdOf {α : Type u} (j : CoprodIdx α) : Ordinal.{u} :=
  j.toOrd.val

private lemma coprodOrdOf_strictMono (α : Type u) : StrictMono (coprodOrdOf (α := α)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk.symm.lt_iff_lt).2 h

private lemma coprodOrdOf_mk {α : Type u}
    (x : Set.Iio (Order.succ (Ordinal.type (@WellOrderingRel α)))) :
    coprodOrdOf (Ordinal.ToType.mk x) = x.val := by
  dsimp [coprodOrdOf, Ordinal.ToType.toOrd]
  rw [OrderIso.symm_apply_apply]

private lemma coprodOrdOf_top (α : Type u) :
    coprodOrdOf (α := α) ⊤ = Ordinal.type (@WellOrderingRel α) := by
  apply le_antisymm
  · exact Order.le_of_lt_succ (⊤ : CoprodIdx α).toOrd.property
  · have hle := (coprodOrdOf_strictMono α).monotone
      (le_top : Ordinal.ToType.mk
        (o := Order.succ (Ordinal.type (@WellOrderingRel α)))
        ⟨Ordinal.type (@WellOrderingRel α),
          Order.lt_succ (Ordinal.type (@WellOrderingRel α))⟩ ≤ ⊤)
    rwa [coprodOrdOf_mk] at hle

private lemma coprodOrdOf_bot (α : Type u) [OrderBot (CoprodIdx α)] :
    coprodOrdOf (α := α) ⊥ = 0 := by
  apply le_antisymm
  · have hpos : (0 : Ordinal.{u}) < Order.succ (Ordinal.type (@WellOrderingRel α)) :=
      lt_of_le_of_lt (bot_le : (0 : Ordinal.{u}) ≤ _) (Order.lt_succ _)
    have hle := (coprodOrdOf_strictMono α).monotone
      (bot_le : ⊥ ≤ Ordinal.ToType.mk
        (o := Order.succ (Ordinal.type (@WellOrderingRel α))) ⟨0, hpos⟩)
    rwa [coprodOrdOf_mk] at hle
  · exact bot_le

private lemma coprodOrdOf_succ {α : Type u} (j : CoprodIdx α) (hj : ¬ IsMax j) :
    coprodOrdOf (Order.succ j) = Order.succ (coprodOrdOf j) := by
  have hlt : coprodOrdOf j < Ordinal.type (@WellOrderingRel α) := by
    have hne : j ≠ ⊤ := fun h ↦ hj (h ▸ isMax_top)
    exact lt_of_le_of_ne (Order.le_of_lt_succ j.toOrd.property)
      (fun heq ↦ hne ((coprodOrdOf_strictMono α).injective (heq.trans (coprodOrdOf_top α).symm)))
  apply le_antisymm
  · let k : CoprodIdx α := Ordinal.ToType.mk
      (o := Order.succ (Ordinal.type (@WellOrderingRel α)))
      ⟨Order.succ (coprodOrdOf j), Order.succ_lt_succ_iff.2 hlt⟩
    have hk : coprodOrdOf k = Order.succ (coprodOrdOf j) := coprodOrdOf_mk _
    have hjk : j < k := (coprodOrdOf_strictMono α).lt_iff_lt.1 (hk ▸ Order.lt_succ _)
    simpa [hk] using (coprodOrdOf_strictMono α).monotone (Order.succ_le_of_lt hjk)
  · exact Order.succ_le_of_lt ((coprodOrdOf_strictMono α) (Order.lt_succ_of_not_isMax hj))

private abbrev CoprodPref {α : Type u} (j : CoprodIdx α) : Type u :=
  { a : α // Ordinal.typein (@WellOrderingRel α) a < coprodOrdOf j }

section PrefixBuild

variable {α : Type u} (X₁ X₂ : Discrete α ⥤ C) (φ : X₁ ⟶ X₂) {X : C}
  (h₁ : ∀ a : α, X₁.obj ⟨a⟩ ⟶ X)

private noncomputable def prefI (j : CoprodIdx α) :
    (∐ fun p : CoprodPref j ↦ X₁.obj ⟨p.val⟩) ⟶ (∐ fun p : CoprodPref j ↦ X₂.obj ⟨p.val⟩) :=
  Limits.Sigma.map fun p : CoprodPref j ↦ φ.app ⟨p.val⟩

private noncomputable def prefH (j : CoprodIdx α) :
    (∐ fun p : CoprodPref j ↦ X₁.obj ⟨p.val⟩) ⟶ X :=
  Sigma.desc fun p : CoprodPref j ↦ h₁ p.val

private noncomputable abbrev prefObj (j : CoprodIdx α) : C :=
  pushout (prefI X₁ X₂ φ j) (prefH X₁ h₁ j)

private noncomputable def prefInclB {j₁ j₂ : CoprodIdx α} (hle : j₁ ≤ j₂) :
    (∐ fun p : CoprodPref j₁ ↦ X₂.obj ⟨p.val⟩) ⟶ (∐ fun p : CoprodPref j₂ ↦ X₂.obj ⟨p.val⟩) :=
  Sigma.desc fun p ↦ Sigma.ι (fun q : CoprodPref j₂ ↦ X₂.obj ⟨q.val⟩)
    ⟨p.val, lt_of_lt_of_le p.property ((coprodOrdOf_strictMono α).monotone hle)⟩

private lemma ι_prefI (j : CoprodIdx α) (p : CoprodPref j) :
    Sigma.ι (fun q : CoprodPref j ↦ X₁.obj ⟨q.val⟩) p ≫ prefI X₁ X₂ φ j =
      φ.app ⟨p.val⟩ ≫ Sigma.ι (fun q : CoprodPref j ↦ X₂.obj ⟨q.val⟩) p :=
  Limits.Sigma.ι_map _ p

private lemma ι_prefI_assoc (j : CoprodIdx α) (p : CoprodPref j) {Y : C}
    (g : (∐ fun q : CoprodPref j ↦ X₂.obj ⟨q.val⟩) ⟶ Y) :
    Sigma.ι (fun q : CoprodPref j ↦ X₁.obj ⟨q.val⟩) p ≫ prefI X₁ X₂ φ j ≫ g =
      φ.app ⟨p.val⟩ ≫ Sigma.ι (fun q : CoprodPref j ↦ X₂.obj ⟨q.val⟩) p ≫ g := by
  rw [← Category.assoc, ι_prefI, Category.assoc]

private lemma ι_prefH (j : CoprodIdx α) (p : CoprodPref j) :
    Sigma.ι (fun q : CoprodPref j ↦ X₁.obj ⟨q.val⟩) p ≫ prefH X₁ h₁ j = h₁ p.val :=
  Sigma.ι_comp_desc _ p

private lemma ι_prefH_assoc (j : CoprodIdx α) (p : CoprodPref j) {Y : C} (g : X ⟶ Y) :
    Sigma.ι (fun q : CoprodPref j ↦ X₁.obj ⟨q.val⟩) p ≫ prefH X₁ h₁ j ≫ g = h₁ p.val ≫ g := by
  rw [← Category.assoc, ι_prefH]

private lemma pref_condition (j : CoprodIdx α) (p : CoprodPref j) :
    φ.app ⟨p.val⟩ ≫ Sigma.ι (fun q : CoprodPref j ↦ X₂.obj ⟨q.val⟩) p ≫
      pushout.inl (prefI X₁ X₂ φ j) (prefH X₁ h₁ j) =
    h₁ p.val ≫ pushout.inr (prefI X₁ X₂ φ j) (prefH X₁ h₁ j) := by
  have h := congrArg (Sigma.ι (fun q : CoprodPref j ↦ X₁.obj ⟨q.val⟩) p ≫ ·)
    (pushout.condition (f := prefI X₁ X₂ φ j) (g := prefH X₁ h₁ j))
  rwa [ι_prefI_assoc, ι_prefH_assoc] at h

private noncomputable def prefMap {j₁ j₂ : CoprodIdx α} (hle : j₁ ≤ j₂) :
    prefObj X₁ X₂ φ h₁ j₁ ⟶ prefObj X₁ X₂ φ h₁ j₂ :=
  pushout.desc
    (prefInclB X₂ hle ≫ pushout.inl (prefI X₁ X₂ φ j₂) (prefH X₁ h₁ j₂))
    (pushout.inr (prefI X₁ X₂ φ j₂) (prefH X₁ h₁ j₂))
    (by
      apply Sigma.hom_ext; intro p
      rw [ι_prefI_assoc, ι_prefH_assoc, prefInclB, Sigma.ι_comp_desc_assoc]
      exact pref_condition X₁ X₂ φ h₁ j₂
        ⟨p.val, lt_of_lt_of_le p.property ((coprodOrdOf_strictMono α).monotone hle)⟩)

private lemma inl_prefMap {j₁ j₂ : CoprodIdx α} (hle : j₁ ≤ j₂) :
    pushout.inl (prefI X₁ X₂ φ j₁) (prefH X₁ h₁ j₁) ≫ prefMap X₁ X₂ φ h₁ hle =
      prefInclB X₂ hle ≫ pushout.inl (prefI X₁ X₂ φ j₂) (prefH X₁ h₁ j₂) :=
  pushout.inl_desc _ _ _

private lemma inr_prefMap {j₁ j₂ : CoprodIdx α} (hle : j₁ ≤ j₂) :
    pushout.inr (prefI X₁ X₂ φ j₁) (prefH X₁ h₁ j₁) ≫ prefMap X₁ X₂ φ h₁ hle =
      pushout.inr (prefI X₁ X₂ φ j₂) (prefH X₁ h₁ j₂) :=
  pushout.inr_desc _ _ _

private noncomputable abbrev coprodPrefixFunctor : CoprodIdx α ⥤ C where
  obj := prefObj X₁ X₂ φ h₁
  map u := prefMap X₁ X₂ φ h₁ (leOfHom u)
  map_id j := by
    apply pushout.hom_ext
    · rw [inl_prefMap]
      have hincl : prefInclB X₂ (le_rfl : j ≤ j) = 𝟙 _ := by
        apply Sigma.hom_ext; intro p; simp [prefInclB]
      rw [hincl, Category.id_comp, Category.comp_id]
    · rw [inr_prefMap, Category.comp_id]
  map_comp {j₁ j₂ j₃} u v := by
    apply pushout.hom_ext
    · rw [inl_prefMap, ← Category.assoc, inl_prefMap, Category.assoc, inl_prefMap,
        ← Category.assoc]
      congr 1
      apply Sigma.hom_ext; intro p; simp [prefInclB]
    · rw [inr_prefMap, ← Category.assoc, inr_prefMap, inr_prefMap]

private lemma coprodPrefix_isWellOrderContinuous [OrderBot (CoprodIdx α)] :
    (coprodPrefixFunctor X₁ X₂ φ h₁).IsWellOrderContinuous :=
  { nonempty_isColimit := fun j hj ↦ by
      have hj_ne : j ≠ ⊥ := fun h ↦ hj.not_isMin (h ▸ isMin_bot)
      let stageOf (p : CoprodPref j) : CoprodIdx α :=
        Ordinal.ToType.mk (o := Order.succ (Ordinal.type (@WellOrderingRel α)))
          ⟨Ordinal.typein (@WellOrderingRel α) p.val, lt_trans p.property j.toOrd.property⟩
      have hstage_ord (p : CoprodPref j) :
          coprodOrdOf (stageOf p) = Ordinal.typein (@WellOrderingRel α) p.val := coprodOrdOf_mk _
      have hstage_lt (p : CoprodPref j) : stageOf p < j :=
        (coprodOrdOf_strictMono α).lt_iff_lt.1 ((hstage_ord p).symm ▸ p.property)
      have hstage_succ_lt (p : CoprodPref j) : Order.succ (stageOf p) < j :=
        hj.succ_lt (hstage_lt p)
      have hstage_mem (p : CoprodPref j) :
          Ordinal.typein (@WellOrderingRel α) p.val < coprodOrdOf (Order.succ (stageOf p)) := by
        rw [coprodOrdOf_succ _ (not_isMax_of_lt (hstage_lt p)), hstage_ord p]
        exact Order.lt_succ _
      refine ⟨{
        desc := fun s ↦ pushout.desc
          (Sigma.desc fun p ↦
            Sigma.ι (fun q : CoprodPref (Order.succ (stageOf p)) ↦ X₂.obj ⟨q.val⟩)
              ⟨p.val, hstage_mem p⟩ ≫
              pushout.inl (prefI X₁ X₂ φ (Order.succ (stageOf p)))
                (prefH X₁ h₁ (Order.succ (stageOf p))) ≫
              s.ι.app ⟨Order.succ (stageOf p), hstage_succ_lt p⟩)
          (pushout.inr (prefI X₁ X₂ φ ⊥) (prefH X₁ h₁ ⊥) ≫
            s.ι.app ⟨⊥, bot_lt_iff_ne_bot.2 hj_ne⟩)
          (by
            apply Sigma.hom_ext; intro p
            rw [ι_prefI_assoc, ι_prefH_assoc, Sigma.ι_comp_desc,
              reassoc_of% (pref_condition X₁ X₂ φ h₁ (Order.succ (stageOf p))
                ⟨p.val, hstage_mem p⟩)]
            have hw := s.w (homOfLE (bot_le : (⊥ : CoprodIdx α) ≤ Order.succ (stageOf p)) :
              (⟨⊥, bot_lt_iff_ne_bot.2 hj_ne⟩ : Set.Iio j) ⟶
                ⟨Order.succ (stageOf p), hstage_succ_lt p⟩)
            dsimp only [coprodPrefixFunctor, Functor.comp_map] at hw
            rw [← hw, ← Category.assoc (pushout.inr _ _), inr_prefMap]
            rfl)
        fac := fun s a ↦ by
          apply pushout.hom_ext
          · apply Sigma.hom_ext; intro p
            change Sigma.ι (fun q : CoprodPref a.val ↦ X₂.obj ⟨q.val⟩) p ≫
              pushout.inl (prefI X₁ X₂ φ a.val) (prefH X₁ h₁ a.val) ≫
              prefMap X₁ X₂ φ h₁ a.property.le ≫ _ = _
            rw [← Category.assoc (pushout.inl _ _), inl_prefMap, Category.assoc,
              pushout.inl_desc, prefInclB, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
            let p' : CoprodPref j := ⟨p.val, lt_of_lt_of_le p.property
              ((coprodOrdOf_strictMono α).monotone a.property.le)⟩
            have hka : stageOf p' < a.val :=
              (coprodOrdOf_strictMono α).lt_iff_lt.1 ((hstage_ord p').symm ▸ p.property)
            have hska : Order.succ (stageOf p') ≤ a.val := Order.succ_le_of_lt hka
            have hw := s.w (homOfLE hska :
              (⟨Order.succ (stageOf p'), hstage_succ_lt p'⟩ : Set.Iio j) ⟶ a)
            dsimp only [coprodPrefixFunctor, Functor.comp_map] at hw
            rw [← hw, ← Category.assoc (pushout.inl _ _), inl_prefMap,
              ← Category.assoc, prefInclB, Sigma.ι_comp_desc_assoc, Category.assoc]
          · change pushout.inr (prefI X₁ X₂ φ a.val) (prefH X₁ h₁ a.val) ≫
              prefMap X₁ X₂ φ h₁ a.property.le ≫ _ = _
            rw [← Category.assoc, inr_prefMap, pushout.inr_desc]
            have hw := s.w (homOfLE (bot_le : (⊥ : CoprodIdx α) ≤ a.val) :
              (⟨⊥, bot_lt_iff_ne_bot.2 hj_ne⟩ : Set.Iio j) ⟶ a)
            dsimp only [coprodPrefixFunctor, Functor.comp_map] at hw
            rw [← hw, ← Category.assoc (pushout.inr _ _), inr_prefMap]
        uniq := fun s m hm ↦ by
          apply pushout.hom_ext
          · apply Sigma.hom_ext; rintro ⟨pv, plt⟩
            let p : CoprodPref j := ⟨pv, plt⟩
            rw [pushout.inl_desc, Sigma.ι_comp_desc]
            have h1 : prefMap X₁ X₂ φ h₁ (hstage_succ_lt p).le ≫ m =
                s.ι.app ⟨Order.succ (stageOf p), hstage_succ_lt p⟩ :=
              hm ⟨Order.succ (stageOf p), hstage_succ_lt p⟩
            have h2 := congrArg
              (Sigma.ι (fun q : CoprodPref (Order.succ (stageOf p)) ↦ X₂.obj ⟨q.val⟩)
                ⟨p.val, hstage_mem p⟩ ≫
                pushout.inl (prefI X₁ X₂ φ (Order.succ (stageOf p)))
                  (prefH X₁ h₁ (Order.succ (stageOf p))) ≫ ·) h1
            rw [← Category.assoc (pushout.inl _ _), inl_prefMap,
              ← Category.assoc, prefInclB, Sigma.ι_comp_desc_assoc] at h2
            simpa only [Category.assoc, Set.principalSegIio_top, p] using h2
          · rw [pushout.inr_desc]
            have h1 : prefMap X₁ X₂ φ h₁ (bot_le : (⊥ : CoprodIdx α) ≤ j) ≫ m =
                s.ι.app ⟨⊥, bot_lt_iff_ne_bot.2 hj_ne⟩ :=
              hm ⟨⊥, bot_lt_iff_ne_bot.2 hj_ne⟩
            have h2 := congrArg (pushout.inr (prefI X₁ X₂ φ ⊥) (prefH X₁ h₁ ⊥) ≫ ·) h1
            rw [← Category.assoc (pushout.inr _ _), inr_prefMap] at h2
            exact h2 }⟩ }

private lemma coprodPrefix_step_pushout (P : MorphismProperty C)
    (hφ : P.functorCategory (Discrete α) φ) (j : CoprodIdx α) (hj : ¬ IsMax j) :
    P.pushouts ((coprodPrefixFunctor X₁ X₂ φ h₁).map (homOfLE (Order.le_succ j))) := by
  classical
  have hlt_o : coprodOrdOf j < Ordinal.type (@WellOrderingRel α) := by
    have hne : j ≠ ⊤ := fun h ↦ hj (h ▸ isMax_top)
    exact lt_of_le_of_ne (Order.le_of_lt_succ j.toOrd.property)
      (fun heq ↦ hne ((coprodOrdOf_strictMono α).injective (heq.trans (coprodOrdOf_top α).symm)))
  let a₀ : α := Ordinal.enum (@WellOrderingRel α) ⟨coprodOrdOf j, hlt_o⟩
  have ha₀ : Ordinal.typein (@WellOrderingRel α) a₀ = coprodOrdOf j :=
    Ordinal.typein_enum (@WellOrderingRel α) hlt_o
  have ha₀_lt : Ordinal.typein (@WellOrderingRel α) a₀ < coprodOrdOf (Order.succ j) := by
    rw [ha₀, coprodOrdOf_succ j hj]; exact Order.lt_succ _
  have hpred : ∀ p : CoprodPref (Order.succ j),
      p.val = a₀ ∨ Ordinal.typein (@WellOrderingRel α) p.val < coprodOrdOf j := fun p ↦ by
    have hle : Ordinal.typein (@WellOrderingRel α) p.val ≤ coprodOrdOf j :=
      Order.le_of_lt_succ (coprodOrdOf_succ j hj ▸ p.property)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl ((Ordinal.typein_inj (@WellOrderingRel α)).1 (heq.trans ha₀.symm))
    · exact Or.inr hlt
  refine ⟨X₁.obj ⟨a₀⟩, X₂.obj ⟨a₀⟩, φ.app ⟨a₀⟩,
    h₁ a₀ ≫ pushout.inr (prefI X₁ X₂ φ j) (prefH X₁ h₁ j),
    Sigma.ι (fun q : CoprodPref (Order.succ j) ↦ X₂.obj ⟨q.val⟩) ⟨a₀, ha₀_lt⟩ ≫
      pushout.inl (prefI X₁ X₂ φ (Order.succ j)) (prefH X₁ h₁ (Order.succ j)),
    hφ ⟨a₀⟩, ?_⟩
  have hw : φ.app ⟨a₀⟩ ≫
      Sigma.ι (fun q : CoprodPref (Order.succ j) ↦ X₂.obj ⟨q.val⟩) ⟨a₀, ha₀_lt⟩ ≫
        pushout.inl (prefI X₁ X₂ φ (Order.succ j)) (prefH X₁ h₁ (Order.succ j)) =
      (h₁ a₀ ≫ pushout.inr (prefI X₁ X₂ φ j) (prefH X₁ h₁ j)) ≫
        (coprodPrefixFunctor X₁ X₂ φ h₁).map (homOfLE (Order.le_succ j)) := by
    dsimp only [coprodPrefixFunctor]
    rw [Category.assoc, inr_prefMap]
    exact pref_condition X₁ X₂ φ h₁ (Order.succ j) ⟨a₀, ha₀_lt⟩
  refine (IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hw)
    (PushoutCocone.IsColimit.mk hw
      (fun s ↦ pushout.desc
        (Sigma.desc fun q ↦
          if hq : Ordinal.typein (@WellOrderingRel α) q.val < coprodOrdOf j then
            Sigma.ι (fun p : CoprodPref j ↦ X₂.obj ⟨p.val⟩) ⟨q.val, hq⟩ ≫
              pushout.inl (prefI X₁ X₂ φ j) (prefH X₁ h₁ j) ≫ s.inr
          else
            eqToHom (by rw [(hpred q).resolve_right hq]) ≫ s.inl)
        (pushout.inr (prefI X₁ X₂ φ j) (prefH X₁ h₁ j) ≫ s.inr)
        (by
          apply Sigma.hom_ext; intro q
          rw [ι_prefI_assoc, ι_prefH_assoc, Sigma.ι_comp_desc]
          by_cases hq : Ordinal.typein (@WellOrderingRel α) q.val < coprodOrdOf j
          · simp only [hq, ↓reduceDIte]
            exact (reassoc_of% (pref_condition X₁ X₂ φ h₁ j ⟨q.val, hq⟩)) s.inr
          · simp only [hq, ↓reduceDIte]
            have hqa : q.val = a₀ := (hpred q).resolve_right hq
            rcases q with ⟨qv, qlt⟩
            dsimp only at hqa ⊢
            subst hqa
            simpa [Category.assoc] using s.condition))
      (fun s ↦ by
        have hnot : ¬ Ordinal.typein (@WellOrderingRel α) a₀ < coprodOrdOf j := by
          rw [ha₀]; exact lt_irrefl _
        rw [Category.assoc, pushout.inl_desc, Sigma.ι_comp_desc]
        simp [hnot])
      (fun s ↦ by
        apply pushout.hom_ext
        · apply Sigma.hom_ext; intro p
          dsimp only [coprodPrefixFunctor]
          rw [← Category.assoc (pushout.inl _ _), inl_prefMap, Category.assoc, pushout.inl_desc,
            prefInclB, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
          simp [p.property]
        · dsimp only [coprodPrefixFunctor]
          rw [← Category.assoc, inr_prefMap, pushout.inr_desc])
      (fun s m hm₁ hm₂ ↦ by
        apply pushout.hom_ext
        · apply Sigma.hom_ext; intro q
          rw [pushout.inl_desc, Sigma.ι_comp_desc]
          by_cases hq : Ordinal.typein (@WellOrderingRel α) q.val < coprodOrdOf j
          · simp only [hq, ↓reduceDIte]
            have h2 := congrArg
              (Sigma.ι (fun p : CoprodPref j ↦ X₂.obj ⟨p.val⟩) ⟨q.val, hq⟩ ≫
                pushout.inl (prefI X₁ X₂ φ j) (prefH X₁ h₁ j) ≫ ·) hm₂
            dsimp only [coprodPrefixFunctor] at h2
            rw [← Category.assoc (pushout.inl _ _), inl_prefMap,
              ← Category.assoc, prefInclB, Sigma.ι_comp_desc_assoc] at h2
            simpa only [Category.assoc] using h2
          · simp only [hq, ↓reduceDIte]
            have hqa : q.val = a₀ := (hpred q).resolve_right hq
            rcases q with ⟨qv, qlt⟩
            dsimp only at hqa ⊢
            subst hqa
            simpa [Category.assoc] using hm₁
        · rw [pushout.inr_desc]
          have h2 := congrArg (pushout.inr (prefI X₁ X₂ φ j) (prefH X₁ h₁ j) ≫ ·) hm₂
          dsimp only [coprodPrefixFunctor] at h2
          rw [← Category.assoc (pushout.inr _ _), inr_prefMap] at h2
          exact h2))).flip

end PrefixBuild

/-- In any `u`-cocomplete category, every pushout of a `u`-small coproduct of morphisms in `P` is a
`u`-indexed transfinite composition of single pushouts of morphisms in `P`. -/
theorem pushouts_coproducts_le_transfiniteCompositions_pushouts (P : MorphismProperty C) :
    (coproducts.{u} P).pushouts ≤ transfiniteCompositions.{u} P.pushouts := by
  classical
  rintro X Y f ⟨U, V, i, h, _, hi, hpo⟩
  rw [coproducts_iff] at hi
  obtain ⟨α, hcol⟩ := hi
  cases hcol with
  | mk X₁ X₂ c₁ c₂ hc₁ hc₂ φ hφ =>
    rename_i i_desc
    have hcomm_i (a : Discrete α) :
        c₁.ι.app a ≫ hc₁.desc (Cocone.mk c₂.pt (φ ≫ c₂.ι)) = φ.app a ≫ c₂.ι.app a :=
      hc₁.fac (Cocone.mk c₂.pt (φ ≫ c₂.ι)) a
    let h₁ : ∀ a : α, X₁.obj ⟨a⟩ ⟶ X := fun a ↦ c₁.ι.app ⟨a⟩ ≫ h
    let J := CoprodIdx α
    have _ : Nonempty J := ⟨⊤⟩
    let _ : OrderBot J := WellFoundedLT.toOrderBot J
    let F : J ⥤ C := coprodPrefixFunctor X₁ X₂ φ h₁
    have hbot_empty : IsEmpty (CoprodPref (α := α) ⊥) := ⟨fun p ↦
      not_lt_of_ge (bot_le : (0 : Ordinal.{u}) ≤ _) (lt_of_lt_of_eq p.property (coprodOrdOf_bot α))⟩
    let isoBot : prefObj X₁ X₂ φ h₁ ⊥ ≅ X :=
      { hom := pushout.desc (Sigma.desc fun p ↦ hbot_empty.elim p) (𝟙 X)
          (Sigma.hom_ext _ _ fun p ↦ hbot_empty.elim p)
        inv := pushout.inr (prefI X₁ X₂ φ ⊥) (prefH X₁ h₁ ⊥)
        hom_inv_id := by
          apply pushout.hom_ext
          · apply Sigma.hom_ext; intro p; exact hbot_empty.elim p
          · simp
        inv_hom_id := by simp }
    let isoTop : prefObj X₁ X₂ φ h₁ ⊤ ≅ Y :=
      { hom := pushout.desc
          (Sigma.desc fun p ↦ c₂.ι.app ⟨p.val⟩ ≫ i_desc)
          f
          (by
            apply Sigma.hom_ext; intro p
            rw [ι_prefI_assoc, ι_prefH_assoc, Sigma.ι_comp_desc,
              ← Category.assoc (φ.app ⟨p.val⟩), ← hcomm_i ⟨p.val⟩, Category.assoc, ← hpo.w]
            exact (Category.assoc _ _ _).symm)
        inv := hpo.desc
          (pushout.inr (prefI X₁ X₂ φ ⊤) (prefH X₁ h₁ ⊤))
          (hc₂.desc
            { pt := prefObj X₁ X₂ φ h₁ ⊤
              ι :=
                { app := fun a ↦
                    Sigma.ι (fun p : CoprodPref (α := α) ⊤ ↦ X₂.obj ⟨p.val⟩)
                      ⟨a.as, (coprodOrdOf_top α).symm ▸ Ordinal.typein_lt_type _ a.as⟩ ≫
                      pushout.inl (prefI X₁ X₂ φ ⊤) (prefH X₁ h₁ ⊤)
                  naturality := fun a b u ↦ by
                    rcases a with ⟨a⟩; rcases b with ⟨b⟩
                    obtain rfl : a = b := Discrete.eq_of_hom u
                    simp } })
          (hc₁.hom_ext fun a ↦ by
            rw [reassoc_of% (hcomm_i a), hc₂.fac]
            dsimp
            exact (Category.assoc _ _ _).symm.trans
              (pref_condition X₁ X₂ φ h₁ ⊤
                ⟨a.as, (coprodOrdOf_top α).symm ▸ Ordinal.typein_lt_type _ a.as⟩).symm)
        hom_inv_id := by
          apply pushout.hom_ext
          · apply Sigma.hom_ext; intro p
            rw [pushout.inl_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc,
              hpo.inr_desc, hc₂.fac, Category.comp_id]
          · rw [pushout.inr_desc_assoc, hpo.inl_desc, Category.comp_id]
        inv_hom_id := by
          apply hpo.hom_ext
          · rw [hpo.inl_desc_assoc, pushout.inr_desc, Category.comp_id]
          · apply hc₂.hom_ext; intro a
            rw [hpo.inr_desc_assoc, hc₂.fac_assoc, Category.assoc, pushout.inl_desc,
              Sigma.ι_comp_desc, Category.comp_id] }
    have _ : F.IsWellOrderContinuous := coprodPrefix_isWellOrderContinuous X₁ X₂ φ h₁
    let inclNat : F ⟶ (Functor.const J).obj Y :=
      { app := fun j ↦ F.map (homOfLE (le_top : j ≤ ⊤)) ≫ isoTop.hom
        naturality := fun _ _ _ ↦ by
          dsimp
          rw [Category.comp_id, ← Category.assoc, ← F.map_comp] }
    have hisCol : IsColimit (Cocone.mk Y inclNat) :=
      { desc := fun s ↦ isoTop.inv ≫ s.ι.app ⊤
        fac := fun s j ↦ by
          dsimp [inclNat]
          rw [Category.assoc, Iso.hom_inv_id_assoc]
          exact s.w (homOfLE (le_top : j ≤ ⊤))
        uniq := fun s m hm ↦ by
          have h := hm ⊤
          dsimp [inclNat] at h
          rw [F.map_id, Category.id_comp] at h
          rw [← h, Iso.inv_hom_id_assoc] }
    have hfac : isoBot.inv ≫ inclNat.app ⊥ = f := by
      dsimp [isoBot, inclNat, F, coprodPrefixFunctor, isoTop]
      rw [← Category.assoc, inr_prefMap, pushout.inr_desc]
    exact transfiniteCompositionsOfShape_le_transfiniteCompositions P.pushouts J f
      ⟨{ F := F
         isoBot := isoBot
         incl := inclNat
         isColimit := hisCol
         fac := hfac
         map_mem := coprodPrefix_step_pushout X₁ X₂ φ h₁ P hφ }⟩

end CoproductPushouts

end CategoryTheory.MorphismProperty
