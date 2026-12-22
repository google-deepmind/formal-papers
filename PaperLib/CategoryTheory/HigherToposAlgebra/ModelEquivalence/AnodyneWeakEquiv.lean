module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RealizationTopology
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding
public import TauCeti.Topology.Category.TopCat.Compact
public import TauCeti.Topology.Category.TopCat.Limits.Homotopy
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.Category.TopCat.WeakEquivalence

import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn

/-!
# Closed Strong Deformation Retracts, Horns, and Anodyne Weak Equivalences

This module develops topological closed strong deformation retracts (`SSet.IsClosedSDR`) in
`TopCat.{u}`, shows that realized horn inclusions are closed strong deformation retracts and that
sequential colimits of closed-embedding weak homotopy equivalences between `T1` spaces are weak
homotopy equivalences, and exposes `SSet.weakEquivalence_of_anodyneExtensions` via upstream
`SSet.modelCategoryQuillen.weakEquivalence_of_anodyneExtensions`.

## Main steps

1. **Closed strong deformation retracts (`IsClosedSDR`)**: stable under isomorphisms, pushouts
   (`IsPushout.homotopyDesc`), and coproducts in `TopCat.{u}`, and contained in
   `TauCeti.TopCat.weakEquivalences`.
2. **Horns are closed SDRs (`SSet.isClosedSDR_toTop_horn_ι`)**: via
   `Convexity.StdSimplex.hornDeformation`.
3. **Sequential colimits (`weakEquivalence_of_transfiniteComposition_nat_closedEmbedding`)**:
   an `ℕ`-indexed transfinite composition of closed-embedding weak homotopy equivalences between
   `T1` spaces is a weak homotopy equivalence, proved by lifting compact cubes `I^(Fin k)` and
   `I × I^(Fin k)` into finite stages via `TauCeti.TopCat.exists_lift_of_compactSpace`.
4. **Anodyne extensions (`SSet.weakEquivalence_of_anodyneExtensions`)**: deduced from
   `SSet.modelCategoryQuillen.weakEquivalence_of_anodyneExtensions`.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite Convexity Simplicial
  Topology
open scoped unitInterval

namespace SSet

open modelCategoryQuillen

/-! ### 1. Closed Strong Deformation Retracts in `TopCat` -/

/-- A morphism `i : A ⟶ B` in `TopCat.{u}` is a *closed strong deformation retract* if `i` is a
closed embedding admitting a retraction `r : B ⟶ A` (`i ≫ r = 𝟙 A`) and a homotopy from `𝟙 B` to
`r ≫ i` fixing the image of `i` pointwise. -/
structure IsClosedSDR {A B : TopCat.{u}} (i : A ⟶ B) : Prop where
  isClosedEmbedding : IsClosedEmbedding i
  exists_retract : ∃ (r : B ⟶ A) (H : (ContinuousMap.id B).Homotopy (i.hom.comp r.hom)),
    i ≫ r = 𝟙 A ∧ ∀ (t : I) (a : A), H (t, i a) = i a

lemma IsClosedSDR.mem_weakEquivalences {A B : TopCat.{u}} {i : A ⟶ B} (hi : IsClosedSDR i) :
    TauCeti.TopCat.weakEquivalences i := by
  obtain ⟨r, H, hir, _⟩ := hi.exists_retract
  let Hleft : (r.hom.comp i.hom).Homotopy (ContinuousMap.id A) :=
    { toFun := fun p ↦ p.2
      continuous_toFun := continuous_snd
      map_zero_left := fun a ↦ (ConcreteCategory.congr_hom hir a).symm
      map_one_left := fun _ ↦ rfl }
  let heq : ContinuousMap.HomotopyEquiv A B :=
    { toFun := i.hom
      invFun := r.hom
      left_inv := ⟨Hleft⟩
      right_inv := ⟨H.symm⟩ }
  exact (TauCeti.TopCat.mem_weakEquivalences_iff i).2 heq.isWeakHomotopyEquivalence

/-- The class of closed strong deformation retracts in `TopCat.{u}`. -/
def topClosedSDR : MorphismProperty TopCat.{u} := fun _ _ i ↦ IsClosedSDR i

/-- `IsClosedSDR` is preserved under isomorphisms of arrows. -/
lemma IsClosedSDR.of_iso {A B A' B' : TopCat.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (hi : IsClosedSDR i) (eA : A ≅ A') (eB : B ≅ B') (hcomm : i ≫ eB.hom = eA.hom ≫ i') :
    IsClosedSDR i' where
  isClosedEmbedding := by
    have heq : i' = eA.inv ≫ i ≫ eB.hom := by rw [hcomm, Iso.inv_hom_id_assoc]
    rw [heq, TopCat.coe_comp, TopCat.coe_comp]
    exact (TopCat.homeoOfIso eB).isClosedEmbedding.comp
      (hi.isClosedEmbedding.comp (TopCat.homeoOfIso eA.symm).isClosedEmbedding)
  exists_retract := by
    obtain ⟨r, H, hir, hrel⟩ := hi.exists_retract
    let r' : B' ⟶ A' := eB.inv ≫ r ≫ eA.hom
    have hcomm_inv : eA.inv ≫ i = i' ≫ eB.inv := by
      rw [← cancel_mono eB.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        hcomm, Iso.inv_hom_id_assoc]
    have hir' : i' ≫ r' = 𝟙 A' := by
      dsimp [r']
      rw [← Category.assoc i' eB.inv, ← hcomm_inv, Category.assoc, ← Category.assoc i r,
        hir, Category.id_comp, Iso.inv_hom_id]
    let H' : (ContinuousMap.id B').Homotopy (i'.hom.comp r'.hom) :=
      { toFun := fun p ↦ eB.hom (H (p.1, eB.inv p.2))
        continuous_toFun := eB.hom.hom.continuous.comp
          (H.continuous.comp (continuous_fst.prodMk (eB.inv.hom.continuous.comp continuous_snd)))
        map_zero_left := fun b' ↦ by
          change eB.hom (H (0, eB.inv b')) = b'
          rw [H.apply_zero]
          exact ConcreteCategory.congr_hom eB.inv_hom_id b'
        map_one_left := fun b' ↦ by
          change eB.hom (H (1, eB.inv b')) = i' (r' b')
          rw [H.apply_one]
          exact ConcreteCategory.congr_hom hcomm (r (eB.inv b')) }
    refine ⟨r', H', hir', fun t a' ↦ ?_⟩
    change eB.hom (H (t, (i' ≫ eB.inv) a')) = i' a'
    rw [← hcomm_inv]
    change eB.hom (H (t, i (eA.inv a'))) = i' a'
    rw [hrel t (eA.inv a')]
    have hc2 := ConcreteCategory.congr_hom hcomm (eA.inv a')
    simpa using hc2

/-- `IsClosedSDR` is closed under pushouts in `TopCat.{u}`. -/
lemma IsClosedSDR.of_isPushout {A B X P : TopCat.{u}} {i : A ⟶ B} {g : A ⟶ X}
    {f : X ⟶ P} {k : B ⟶ P} (sq : IsPushout g i f k) (hi : IsClosedSDR i) :
    IsClosedSDR f where
  isClosedEmbedding := TauCeti.TopCat.isClosedEmbedding_of_isPushout sq hi.isClosedEmbedding
  exists_retract := by
    obtain ⟨r, H, hir, hrel⟩ := hi.exists_retract
    let rP : P ⟶ X := sq.desc (𝟙 X) (r ≫ g) (by rw [Category.comp_id, ← Category.assoc, hir,
      Category.id_comp])
    have hfrP : f ≫ rP = 𝟙 X := sq.inl_desc _ _ _
    have hkrP : k ≫ rP = r ≫ g := sq.inr_desc _ _ _
    let HX : ((ContinuousMap.id P).comp f.hom).Homotopy ((f.hom.comp rP.hom).comp f.hom) :=
      { toFun := fun p ↦ f p.2
        continuous_toFun := f.hom.continuous.comp continuous_snd
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun x ↦ by
          change f x = f ((f ≫ rP) x)
          rw [hfrP]; rfl }
    let HB : ((ContinuousMap.id P).comp k.hom).Homotopy ((f.hom.comp rP.hom).comp k.hom) :=
      { toFun := fun p ↦ k (H p)
        continuous_toFun := k.hom.continuous.comp H.continuous
        map_zero_left := fun b ↦ by
          change k (H (0, b)) = k b
          rw [H.apply_zero]; rfl
        map_one_left := fun b ↦ by
          change k (H (1, b)) = f ((k ≫ rP) b)
          rw [H.apply_one, hkrP]
          exact (ConcreteCategory.congr_hom sq.w (r b)).symm }
    have hXB (t : I) (a : A) : HX (t, g a) = HB (t, i a) := by
      change f (g a) = k (H (t, i a))
      rw [hrel t a]
      exact ConcreteCategory.congr_hom sq.w a
    let HP : (ContinuousMap.id P).Homotopy (f.hom.comp rP.hom) :=
      sq.homotopyDesc HX HB hXB
    refine ⟨rP, HP, hfrP, fun t x ↦ ?_⟩
    rw [IsPushout.homotopyDesc_apply_inl]
    rfl

/-- `IsClosedSDR` is closed under arbitrary coproducts in `TopCat.{u}`. -/
lemma IsClosedSDR.sigma {J : Type u} {A B : J → TopCat.{u}} (i : ∀ j, A j ⟶ B j)
    (hi : ∀ j, IsClosedSDR (i j)) :
    IsClosedSDR (Limits.Sigma.map i) where
  isClosedEmbedding :=
    (TauCeti.TopCat.isClosedEmbedding_iff _).1
      (IsStableUnderColimitsOfShape.condition _ _ _ _
        (colimit.isColimit (Discrete.functor A)) (colimit.isColimit (Discrete.functor B))
        (Discrete.natTrans fun ⟨j⟩ ↦ i j)
        (fun ⟨j⟩ ↦ (TauCeti.TopCat.isClosedEmbedding_iff _).2 (hi j).isClosedEmbedding)
        (Limits.Sigma.map i) (fun ⟨j⟩ ↦ by simp))
  exists_retract := by
    choose r H hir hrel using fun j ↦ (hi j).exists_retract
    let rS : (∐ B) ⟶ (∐ A) := Limits.Sigma.map r
    have hsr : Limits.Sigma.map i ≫ rS = 𝟙 (∐ A) := by
      apply Limits.Sigma.hom_ext
      intro j
      have h1 : Limits.Sigma.ι A j ≫ Limits.Sigma.map i = i j ≫ Limits.Sigma.ι B j := by simp
      have h2 : Limits.Sigma.ι B j ≫ rS = r j ≫ Limits.Sigma.ι A j := by simp [rS]
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, hir j, Category.id_comp,
        Category.comp_id]
    let HS_fun : C(I × (∐ B : TopCat.{u}), (∐ B : TopCat.{u})) :=
      TopCat.sigmaCylinderDesc fun j ↦
        (Limits.Sigma.ι B j).hom.comp (H j).toContinuousMap
    have hHS_zero (p : (∐ B : TopCat.{u})) : HS_fun (0, p) = p := by
      obtain ⟨j, b, rfl⟩ := TopCat.exists_sigma_ι_eq B p
      simp [HS_fun]
    have hHS_one (p : (∐ B : TopCat.{u})) :
        HS_fun (1, p) = Limits.Sigma.map i (rS p) := by
      obtain ⟨j, b, rfl⟩ := TopCat.exists_sigma_ι_eq B p
      have h1 : (H j) (1, b) = i j (r j b) := (H j).apply_one b
      have h2 : Limits.Sigma.map i (rS (Limits.Sigma.ι B j b)) =
          Limits.Sigma.ι B j (i j (r j b)) := by
        change (Limits.Sigma.ι B j ≫ rS ≫ Limits.Sigma.map i) b = _
        have hcomp : Limits.Sigma.ι B j ≫ rS ≫ Limits.Sigma.map i =
            r j ≫ i j ≫ Limits.Sigma.ι B j := by simp [rS]
        rw [hcomp]; rfl
      rw [h2, ← h1]
      simp [HS_fun]
    let HS : (ContinuousMap.id (∐ B : TopCat.{u})).Homotopy
        ((Limits.Sigma.map i).hom.comp rS.hom) :=
      { toContinuousMap := HS_fun
        map_zero_left := hHS_zero
        map_one_left := hHS_one }
    refine ⟨rS, HS, hsr, fun t a ↦ ?_⟩
    obtain ⟨j, x, rfl⟩ := TopCat.exists_sigma_ι_eq A a
    have hι : Limits.Sigma.map i (Limits.Sigma.ι A j x) = Limits.Sigma.ι B j (i j x) := by
      have hc : Limits.Sigma.ι A j ≫ Limits.Sigma.map i = i j ≫ Limits.Sigma.ι B j := by simp
      exact ConcreteCategory.congr_hom hc x
    change HS_fun (t, Limits.Sigma.map i (Limits.Sigma.ι A j x)) = _
    rw [hι]
    have hdesc : HS_fun (t, Limits.Sigma.ι B j (i j x)) =
        Limits.Sigma.ι B j ((H j) (t, i j x)) := by simp [HS_fun]
    rw [hdesc, hrel j t x]

instance instJbrU1 : topClosedSDR.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hi ↦ hi.of_iso e.symm (Iso.refl _) (by simp))
    (fun e _ hi ↦ hi.of_iso (Iso.refl _) e (by simp))

instance instJbrU2 : topClosedSDR.{u}.IsStableUnderCobaseChange where
  of_isPushout sq hi := hi.of_isPushout sq

instance instJbrU3 : topClosedSDR.{u}.IsStableUnderCoproducts.{u} :=
  ⟨fun J ↦ ⟨fun {F G cF cG} hcF hcG α hα f hf ↦ by
    let hcF' : IsColimit
        (Cocone.mk cF.pt ((Discrete.natIsoFunctor (F := F)).inv ≫ cF.ι)) :=
      (IsColimit.precomposeHomEquiv (Discrete.natIsoFunctor (F := F)).symm cF).invFun hcF
    let hcG' : IsColimit
        (Cocone.mk cG.pt ((Discrete.natIsoFunctor (F := G)).inv ≫ cG.ι)) :=
      (IsColimit.precomposeHomEquiv (Discrete.natIsoFunctor (F := G)).symm cG).invFun hcG
    let eF : (∐ fun j : J ↦ F.obj ⟨j⟩) ≅ cF.pt :=
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcF'
    let eG : (∐ fun j : J ↦ G.obj ⟨j⟩) ≅ cG.pt :=
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcG'
    have hcomm : Limits.Sigma.map (fun j : J ↦ α.app ⟨j⟩) ≫ eG.hom = eF.hom ≫ f := by
      apply Limits.Sigma.hom_ext
      intro j
      have hsm : Limits.Sigma.ι (fun j : J ↦ F.obj ⟨j⟩) j ≫
          Limits.Sigma.map (fun j : J ↦ α.app ⟨j⟩) =
          α.app ⟨j⟩ ≫ Limits.Sigma.ι (fun j : J ↦ G.obj ⟨j⟩) j := by simp
      rw [← Category.assoc, hsm, Category.assoc]
      have hG : Limits.Sigma.ι (fun j : J ↦ G.obj ⟨j⟩) j ≫ eG.hom =
          (Discrete.natIsoFunctor (F := G)).inv.app ⟨j⟩ ≫ cG.ι.app ⟨j⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hcG' ⟨j⟩
      have hF : Limits.Sigma.ι (fun j : J ↦ F.obj ⟨j⟩) j ≫ eF.hom =
          (Discrete.natIsoFunctor (F := F)).inv.app ⟨j⟩ ≫ cF.ι.app ⟨j⟩ :=
        IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hcF' ⟨j⟩
      rw [hG, ← Category.assoc (Limits.Sigma.ι _ _), hF]
      simpa using (hf ⟨j⟩).symm
    exact (IsClosedSDR.sigma (fun j : J ↦ α.app ⟨j⟩) (fun j ↦ hα ⟨j⟩)).of_iso eF eG hcomm⟩⟩

/-! ### 2. Every Horn Inclusion `|Λ[n + 1, i]| ↪ |Δ[n + 1]|` Is a Closed SDR -/

/-- Abstract criterion: a closed embedding `f : A ⟶ B` in `TopCat.{u}` is a closed SDR whenever
there is a continuous deformation `D : I × B → B` starting at `id`, landing in `range f` at `t = 1`,
and fixing `range f` pointwise for all `t`. -/
private lemma isClosedSDR_of_deform {A B : TopCat.{u}} (f : A ⟶ B)
    (hemb : IsClosedEmbedding f) (D : I × B → B) (hD_cont : Continuous D)
    (hD₀ : ∀ b : B, D (0, b) = b)
    (hD₁ : ∀ b : B, D (1, b) ∈ Set.range f)
    (hDfix : ∀ (t : I) (a : A), D (t, f a) = f a) :
    IsClosedSDR f := by
  refine ⟨hemb, ?_⟩
  choose rFun hrFun using hD₁
  have hrCont : Continuous rFun := by
    rw [hemb.isInducing.continuous_iff]
    have heq : (f : A → B) ∘ rFun = fun b ↦ D (1, b) := funext hrFun
    rw [heq]
    exact hD_cont.comp (continuous_const.prodMk continuous_id)
  let r : B ⟶ A := TopCat.ofHom ⟨rFun, hrCont⟩
  have hir : f ≫ r = 𝟙 A := by
    ext a
    apply hemb.injective
    exact (hrFun (f a)).trans (hDfix 1 a)
  let H : (ContinuousMap.id B).Homotopy (f.hom.comp r.hom) :=
    { toFun := D
      continuous_toFun := hD_cont
      map_zero_left := hD₀
      map_one_left := fun b ↦ (hrFun b).symm }
  exact ⟨r, H, hir, hDfix⟩

/-- For every horn `Λ[n + 1, i] ↪ Δ[n + 1]`, `|Λ[n + 1, i].ι|` is a closed strong deformation
retract in `TopCat.{u}`. -/
theorem isClosedSDR_toTop_horn_ι (n : ℕ) (i : Fin (n + 2)) :
    IsClosedSDR (toTop.map (horn.{u} (n + 1) i).ι) := by
  refine isClosedSDR_of_deform (toTop.map (horn.{u} (n + 1) i).ι)
    (isClosedEmbedding_toTop_map_subcomplex_stdSimplex (horn.{u} (n + 1) i))
    (fun p ↦ ⦋n + 1⦌.toTopHomeo.symm (StdSimplex.hornDeformation i p.1 (⦋n + 1⦌.toTopHomeo p.2)))
    (⦋n + 1⦌.toTopHomeo.symm.continuous.comp ((StdSimplex.continuous_hornDeformation i).comp
      (continuous_fst.prodMk (⦋n + 1⦌.toTopHomeo.continuous.comp continuous_snd))))
    (fun z ↦ by rw [StdSimplex.hornDeformation_zero, ⦋n + 1⦌.toTopHomeo.symm_apply_apply])
    (fun z ↦ by
      rw [mem_range_toTopHomeo_comp_horn_ι_iff, ← StdSimplex.mem_horn_iff]
      exact StdSimplex.hornDeformation_one_mem i (⦋n + 1⦌.toTopHomeo z))
    (fun t a ↦ ?_)
  have hbd : ⦋n + 1⦌.toTopHomeo (toTop.map (horn.{u} (n + 1) i).ι a) ∈ StdSimplex.horn i :=
    StdSimplex.mem_horn_iff.2 <|
      (mem_range_toTopHomeo_comp_horn_ι_iff i
        (⦋n + 1⦌.toTopHomeo (toTop.map (horn.{u} (n + 1) i).ι a))).1
        ⟨a, (⦋n + 1⦌.toTopHomeo.symm_apply_apply _).symm⟩
  rw [StdSimplex.hornDeformation_of_mem hbd t, ⦋n + 1⦌.toTopHomeo.symm_apply_apply]

/-! ### 3. Sequential Colimits of Closed-Embedding Weak Equivalences -/

/-- The `ℕ`-indexed transfinite composition of closed-embedding weak homotopy equivalences between
`T1` spaces is a weak homotopy equivalence. -/
theorem weakEquivalence_of_transfiniteComposition_nat_closedEmbedding
    {X Y : TopCat.{u}} {f : X ⟶ Y} (c : TransfiniteCompositionOfShape ℕ f)
    [∀ n : ℕ, T1Space (c.F.obj n)]
    (hemb : ∀ n : ℕ, IsClosedEmbedding (c.F.map (homOfLE (Nat.le_succ n))))
    (hweq : ∀ n : ℕ, TauCeti.TopCat.weakEquivalences (c.F.map (homOfLE (Nat.le_succ n)))) :
    TauCeti.TopCat.weakEquivalences f := by
  have hweq_le : ∀ {m n : ℕ} (h : m ≤ n),
      TauCeti.TopCat.weakEquivalences (c.F.map (homOfLE h)) := by
    intro m n h
    induction h with
    | refl =>
      have hid : c.F.map (homOfLE le_rfl) = 𝟙 (c.F.obj m) := c.F.map_id m
      rw [hid]
      exact TauCeti.TopCat.weakEquivalences.id_mem _
    | @step k hmk ih =>
      have hcomp : c.F.map (homOfLE (Nat.le_succ_of_le hmk)) =
          c.F.map (homOfLE hmk) ≫ c.F.map (homOfLE (Nat.le_succ k)) := by
        rw [← c.F.map_comp]; rfl
      rw [hcomp]
      exact TauCeti.TopCat.weakEquivalences.comp_mem _ _ ih (hweq k)
  have hincl_emb (n : ℕ) : IsClosedEmbedding (c.incl.app n) :=
    TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ hemb c.isColimit n
  -- Reduce to showing `c.incl.app 0 : c.F.obj 0 ⟶ Y` is a weak homotopy equivalence.
  suffices h0 : TauCeti.TopCat.weakEquivalences (c.incl.app 0) by
    rw [← c.fac]
    exact (TauCeti.TopCat.weakEquivalences.cancel_left_of_respectsIso c.isoBot.inv _).2 h0
  rw [TauCeti.TopCat.mem_weakEquivalences_iff]
  refine ⟨fun y ↦ ?_, fun k x₀ ↦ ⟨?_, ?_⟩⟩
  · -- Surjective on path components (`exists_joined`): every point lies in some stage `n`.
    obtain ⟨n, y', rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) c.isColimit) y
    have h0n := (TauCeti.TopCat.mem_weakEquivalences_iff _).1 (hweq_le (Nat.zero_le n))
    obtain ⟨x₀, hjoin⟩ := h0n.exists_joined y'
    refine ⟨x₀, ?_⟩
    have hw : c.F.map (homOfLE (Nat.zero_le n)) ≫ c.incl.app n = c.incl.app 0 := by simp
    change Joined ((c.incl.app 0) x₀) ((c.incl.app n) y')
    rw [← hw, ConcreteCategory.comp_apply]
    exact hjoin.map (c.incl.app n).hom.continuous
  · -- Injectivity on `π_k(c.F.obj 0, x₀)` (uniformly for all `k : ℕ`):
    intro a b hab
    induction a using Quotient.inductionOn with | h α =>
    induction b using Quotient.inductionOn with | h β =>
    have hhom : GenLoop.Homotopic
        (GenLoop.map (c.incl.app 0).hom rfl α) (GenLoop.map (c.incl.app 0).hom rfl β) :=
      Quotient.exact hab
    obtain ⟨H⟩ := hhom
    obtain ⟨n, H', hH'⟩ := TauCeti.TopCat.exists_lift_of_compactSpace c.isColimit
      (fun j ↦ (hincl_emb j).isEmbedding) H.toContinuousMap
    have hw : c.F.map (homOfLE (Nat.zero_le n)) ≫ c.incl.app n = c.incl.app 0 := by simp
    have h0n := (TauCeti.TopCat.mem_weakEquivalences_iff _).1 (hweq_le (Nat.zero_le n))
    have hinj := (hincl_emb n).injective
    have hH_rel : GenLoop.Homotopic
        (GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl α)
        (GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl β) :=
      ⟨{ toContinuousMap := H'
         map_zero_left := fun t ↦ hinj (by
           have h := congrArg (fun g : C(I × I^(Fin k), Y) ↦ g (0, t)) hH'
           have h0 := H.apply_zero t
           simpa [GenLoop.map_apply, ← ConcreteCategory.comp_apply, hw] using h.trans h0)
         map_one_left := fun t ↦ hinj (by
           have h := congrArg (fun g : C(I × I^(Fin k), Y) ↦ g (1, t)) hH'
           have h1 := H.apply_one t
           simpa [GenLoop.map_apply, ← ConcreteCategory.comp_apply, hw] using h.trans h1)
         prop' := fun s t ht ↦ hinj (by
           have h := congrArg (fun g : C(I × I^(Fin k), Y) ↦ g (s, t)) hH'
           have hbd := H.prop' s t ht
           simpa [GenLoop.map_apply, ← ConcreteCategory.comp_apply, hw] using h.trans hbd) }⟩
    exact (h0n.bijective k x₀).1 (Quotient.sound hH_rel)
  · -- Surjectivity on `π_k(c.F.obj 0, x₀)` (uniformly for all `k : ℕ`):
    intro z
    induction z using Quotient.inductionOn with | h γ =>
    obtain ⟨n, γ', hγ'⟩ := TauCeti.TopCat.exists_lift_of_compactSpace c.isColimit
      (fun j ↦ (hincl_emb j).isEmbedding) γ.val
    have hw : c.F.map (homOfLE (Nat.zero_le n)) ≫ c.incl.app n = c.incl.app 0 := by simp
    have hinj := (hincl_emb n).injective
    let γn : GenLoop (Fin k) (c.F.obj n) (c.F.map (homOfLE (Nat.zero_le n)) x₀) :=
      ⟨γ', fun t ht ↦ hinj (by
        have h := congrArg (fun g : C(I^(Fin k), Y) ↦ g t) hγ'
        have hbd := γ.property t ht
        simpa [← ConcreteCategory.comp_apply, hw] using h.trans hbd)⟩
    have h0n := (TauCeti.TopCat.mem_weakEquivalences_iff _).1 (hweq_le (Nat.zero_le n))
    obtain ⟨a, ha⟩ := (h0n.bijective k x₀).2 ⟦γn⟧
    refine ⟨a, ?_⟩
    induction a using Quotient.inductionOn with | h α =>
    have hhom : GenLoop.Homotopic
        (GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl α) γn :=
      Quotient.exact ha
    obtain ⟨H⟩ := hhom
    refine Quotient.sound ⟨{
      toFun := fun p ↦ (c.incl.app n) (H p)
      continuous_toFun := (c.incl.app n).hom.continuous.comp H.continuous
      map_zero_left := fun t ↦ by
        have h0 := H.apply_zero t
        have hm0 : (GenLoop.map (c.incl.app 0).hom rfl α) t = (c.incl.app 0) (α t) :=
          GenLoop.map_apply _ _ _ _
        have hmn : (GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl α) t =
            (c.F.map (homOfLE (Nat.zero_le n))) (α t) := GenLoop.map_apply _ _ _ _
        change (c.incl.app n) (H (0, t)) = (GenLoop.map (c.incl.app 0).hom rfl α) t
        rw [h0, hm0]
        change (c.incl.app n) ((GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl α) t) = _
        rw [hmn]
        exact ConcreteCategory.congr_hom hw (α t)
      map_one_left := fun t ↦ by
        change (c.incl.app n) (H (1, t)) = γ t
        rw [H.apply_one]
        exact congrArg (fun g : C(I^(Fin k), Y) ↦ g t) hγ'
      prop' := fun s t ht ↦ by
        have hbd : H (s, t) =
            (GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl α) t := H.prop' s t ht
        have hm0 : (GenLoop.map (c.incl.app 0).hom rfl α) t = (c.incl.app 0) (α t) :=
          GenLoop.map_apply _ _ _ _
        have hmn : (GenLoop.map (c.F.map (homOfLE (Nat.zero_le n))).hom rfl α) t =
            (c.F.map (homOfLE (Nat.zero_le n))) (α t) := GenLoop.map_apply _ _ _ _
        change (c.incl.app n) (H (s, t)) = (GenLoop.map (c.incl.app 0).hom rfl α) t
        rw [hbd, hm0, hmn]
        exact ConcreteCategory.congr_hom hw (α t) }⟩

/-! ### 4. Anodyne Extensions Are Weak Equivalences -/

/-- Every anodyne extension of simplicial sets is a weak equivalence for the Quillen model
structure. -/
theorem weakEquivalence_of_anodyneExtensions {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : anodyneExtensions f) :
    HomotopicalAlgebra.weakEquivalences SSet.{u} f :=
  (HomotopicalAlgebra.weakEquivalence_iff f).1
    (modelCategoryQuillen.weakEquivalence_of_anodyneExtensions hf)

end SSet
