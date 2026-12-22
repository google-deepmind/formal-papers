/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveHomotopyColimit
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Topology.Homotopy.CofiberGluing
import Mathlib.Order.RelClasses
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.Topology.CWComplex.Classical.RelativeCWComplex
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Prod
import TauCeti.Topology.Homotopy.Extension.Tower

/-!
# Hatcher's Homotopy Nerve Theorem for Good Open Covers

This module proves the second half of Hatcher's Proposition 4G.2 and deduces Hatcher's Homotopy
Nerve Theorem (Corollary 4G.3): if `U : ι → Set X` is a good open cover of a paracompact normal
space `X` (in particular, any paracompact Hausdorff space or any pseudometric space), then `X` is
homotopy equivalent to the geometric realization `(nerve U hU).Realization` of its nerve.

Building on Hatcher's homotopy colimit `NerveHomotopyColimit U hU` (denoted $\Delta X$) and the
space projection homotopy equivalence $\Delta X \simeq_h X$ from
`PaperLib.AlgebraicTopology.SimplicialComplex.NerveHomotopyColimit`, this file completes the
zig-zag $X \xleftarrow{\;\sim\;} \Delta X \xrightarrow{\;\sim\;} \lvert N(U) \rvert$ by proving
that the nerve projection $\Delta X \to \lvert N(U) \rvert$ is a homotopy equivalence whenever
every nonempty finite intersection of `U` is contractible:

1. **Cofibration and homotopy-pushout gluing:** Establish the closed-cofibration property for
   coproducts of boundary inclusions and a strict pushout-cube gluing theorem via double mapping
   cylinders (`HomotopyPushout`).
2. **Skeletal filtration and pushouts of $\Delta X$:** Filter both $\Delta X$ and
   $\lvert N(U) \rvert$ by barycentric support cardinality so each stage is a strict pushout
   attaching $U_\sigma \times D^n$ (resp. $D^n$) along the closed cofibration
   $\partial D^n \hookrightarrow D^n$, induct along the filtration, and glue across the coherent
   cofibration tower.
3. **Universe transfer and main theorems:** Transfer across universes via `ULift` homeomorphisms
   and combine with `nerveHomotopyColimit_homotopyEquiv_space` to obtain Hatcher's Homotopy Nerve
   Theorem for paracompact normal, paracompact Hausdorff, and pseudometric spaces.

## Main declarations

- `AbstractSimplicialComplex.exists_nerveHomotopyColimit_homotopyEquiv_projRealization`,
  `AbstractSimplicialComplex.nerveHomotopyColimit_homotopyEquiv_realization`: homotopy equivalence
  `NerveHomotopyColimit U hU ≃ₕ (nerve U hU).Realization` realized by `projRealization` whenever
  every nonempty finite intersection of `U` is contractible.
- `AbstractSimplicialComplex.nerveHomotopyEquiv`,
  `AbstractSimplicialComplex.nerveHomotopyEquiv_of_t2`,
  `AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric`: Hatcher's Homotopy Nerve Theorem
  for paracompact normal, paracompact Hausdorff, and pseudometric spaces.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4G,
  Proposition 4G.2 and Corollary 4G.3.
* Bishal Deb, Ankita Sarkar, Nupur Kumari, Akash Rupela, Piyush Gupta, et al., *Multimapper:
  Data Density Sensitive Topological Visualization*, arXiv:1903.02755 (2019) (source licensed
  under CC BY 4.0).
-/

noncomputable section

open Set Metric Topology CategoryTheory Limits TauCeti.SetLike
open scoped ContinuousMap

universe u v w

namespace AbstractSimplicialComplex

private def mkStandardSimplex {ι : Type*} {σ : Finset ι} (v : ι →₀ ℝ)
    (h0 : ∀ i, 0 ≤ v i) (h1 : v.sum (fun _ r ↦ r) = 1) (hsupp : v.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨v, by
    have h := (mem_standardSimplex_iff (σ := σ) (x := v)).2 ⟨h0, h1, hsupp⟩
    simpa only [Finset.coe_image] using h⟩

/-! ### 1. Cofibration and homotopy-pushout gluing helpers -/

section GluingHelpers

/-- The boundary sphere `∂𝔻 n` has the homotopy extension property inside the disk `𝔻 n`. -/
private lemma hasHomotopyExtensionProperty_range_diskBoundaryInclusion (n : ℕ) :
    TauCeti.HasHomotopyExtensionProperty (Set.range (TopCat.diskBoundaryInclusion.{w} n)) := by
  have himg := (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall
    (E := Fin n → ℝ)).image_of_isClosed (TauCeti.diskHomeomorphClosedBall.{w} n).symm
      (isClosed_sphere.preimage continuous_subtypeVal)
  have heq : (TauCeti.diskHomeomorphClosedBall.{w} n).symm ''
      (Subtype.val ⁻¹' Metric.sphere (0 : Fin n → ℝ) 1 :
        Set (Metric.closedBall (0 : Fin n → ℝ) 1)) =
      Set.range (TopCat.diskBoundaryInclusion.{w} n) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff, Homeomorph.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 hy
    · intro hz
      exact ⟨TauCeti.diskHomeomorphClosedBall n z,
        mem_sphere_zero_iff_norm.2 ((TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff z).2 hz),
        Homeomorph.symm_apply_apply _ z⟩
  rwa [heq] at himg

/-- The coproduct of closed embeddings with the homotopy extension property in `TopCat.{w}` is a
closed embedding whose range has the homotopy extension property. -/
private lemma isClosedEmbedding_and_hep_sigmaMap {J : Type w} {A B : J → TopCat.{w}}
    (f : ∀ j, A j ⟶ B j) (hf : ∀ j, IsClosedEmbedding (f j))
    (hhep : ∀ j, TauCeti.HasHomotopyExtensionProperty (Set.range (f j))) :
    IsClosedEmbedding (Limits.Sigma.map f) ∧
      TauCeti.HasHomotopyExtensionProperty (Set.range (Limits.Sigma.map f)) := by
  let eA : (∐ A : TopCat.{w}) ≃ₜ (Σ j, A j) := TopCat.homeoOfIso (TopCat.sigmaIsoSigma A)
  let eB : (∐ B : TopCat.{w}) ≃ₜ (Σ j, B j) := TopCat.homeoOfIso (TopCat.sigmaIsoSigma B)
  let g : (Σ j, A j) → (Σ j, B j) := Sigma.map id fun j ↦ f j
  have hcomm : ∀ z : (∐ A : TopCat.{w}), eB (Limits.Sigma.map f z) = g (eA z) := fun z ↦ by
    obtain ⟨j, a, rfl⟩ := TopCat.exists_sigma_ι_eq A z
    have h1 : Limits.Sigma.map f (Limits.Sigma.ι A j a) = Limits.Sigma.ι B j (f j a) := by
      rw [← ConcreteCategory.comp_apply, Limits.Sigma.ι_map, ConcreteCategory.comp_apply]
    change (TopCat.sigmaIsoSigma B).hom (Limits.Sigma.map f (Limits.Sigma.ι A j a)) =
      g ((TopCat.sigmaIsoSigma A).hom (Limits.Sigma.ι A j a))
    rw [h1, TopCat.sigmaIsoSigma_hom_ι_apply, TopCat.sigmaIsoSigma_hom_ι_apply]
    rfl
  have hg_emb : IsClosedEmbedding g := .of_continuous_injective_isClosedMap
    (continuous_sigma fun j ↦ continuous_sigmaMk.comp (f j).hom.continuous)
    (Function.Injective.sigma_map Function.injective_id fun j ↦ (hf j).injective)
    fun s hs ↦ by
      rw [isClosed_sigma_iff] at hs ⊢
      intro j
      have hpre : (fun b : B j ↦ (⟨j, b⟩ : Σ i, B i)) ⁻¹' (g '' s) =
          f j '' ((fun a : A j ↦ (⟨j, a⟩ : Σ i, A i)) ⁻¹' s) := by
        ext b
        refine ⟨?_, fun ⟨a, ha, hab⟩ ↦ ⟨⟨j, a⟩, ha, Sigma.ext rfl (heq_of_eq hab)⟩⟩
        rintro ⟨⟨j', a⟩, ha, hab⟩
        obtain rfl : j' = j := congrArg Sigma.fst hab
        exact ⟨a, ha, eq_of_heq (Sigma.mk.inj_iff.1 hab).2⟩
      rw [hpre]
      exact (hf j).isClosedMap _ (hs j)
  have hmap_eq : (Limits.Sigma.map f : (∐ A : TopCat.{w}) → (∐ B : TopCat.{w})) =
      eB.symm ∘ g ∘ eA := funext fun z ↦ by simp [← hcomm z]
  have hg_hep : TauCeti.HasHomotopyExtensionProperty (Set.range g) := by
    rw [TauCeti.hasHomotopyExtensionProperty_iff]
    intro W _ φ H hH
    let toRange (j : J) (r : Set.range (f j)) : Set.range g :=
      ⟨⟨j, r.val⟩, let ⟨a, ha⟩ := r.property; ⟨⟨j, a⟩, Sigma.ext rfl (heq_of_eq ha)⟩⟩
    have htoRange (j : J) : Continuous (toRange j) :=
      ((continuous_sigmaMk (σ := fun i : J ↦ (B i : Type w)) (i := j)).comp
        continuous_subtypeVal).subtype_mk _
    have hext : ∀ j, ∃ G : C(unitInterval × B j, W), (∀ b, G (0, b) = φ ⟨j, b⟩) ∧
        ∀ (t : unitInterval) (r : Set.range (f j)), G (t, r.val) = H (t, toRange j r) := fun j ↦
      (hhep j).exists_extension
        (φ.comp ⟨fun b : B j ↦ (⟨j, b⟩ : Σ i : J, B i),
          continuous_sigmaMk (σ := fun i : J ↦ (B i : Type w)) (i := j)⟩)
        (H.comp ⟨fun p ↦ (p.1, toRange j p.2),
          continuous_fst.prodMk ((htoRange j).comp continuous_snd)⟩)
        fun r ↦ hH (toRange j r)
    choose G hG0 hGH using hext
    refine ⟨⟨fun p ↦ G p.2.1 (p.1, p.2.2), by
        rw [← ((Homeomorph.prodComm unitInterval (Σ j, B j)).trans
          Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff', continuous_sigma_iff]
        exact fun j ↦ (G j).continuous.comp continuous_swap⟩,
      fun ⟨j, b⟩ ↦ hG0 j b, fun t ⟨⟨j, b⟩, ⟨j', a⟩, hab⟩ ↦ ?_⟩
    obtain rfl : j = j' := (congrArg Sigma.fst hab).symm
    exact hGH j t ⟨b, a, eq_of_heq (Sigma.mk.inj_iff.1 hab).2⟩
  have hrange : Set.range (Limits.Sigma.map f) = eB.symm '' Set.range g := by
    rw [hmap_eq, Set.range_comp, Set.range_comp, eA.surjective.range_eq, Set.image_univ]
  exact ⟨hmap_eq ▸ eB.symm.isClosedEmbedding.comp (hg_emb.comp eA.isClosedEmbedding),
    hrange ▸ hg_hep.image eB.symm⟩

/-- For any contractible space `A`, the projection `A × Z → Z` is a homotopy equivalence. -/
private def homotopyEquivSndOfContractible {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    [ContractibleSpace A] : A × Z ≃ₕ Z :=
  let e : A ≃ₕ Unit := Classical.choice (ContractibleSpace.hequiv_unit A)
  let H : (e.invFun.comp e.toFun).Homotopy (ContinuousMap.id A) := Classical.choice e.left_inv
  { toFun := ContinuousMap.snd
    invFun := (ContinuousMap.const Z (e.invFun ())).prodMk (ContinuousMap.id Z)
    left_inv := ⟨{
      toFun := fun q ↦ (H (q.1, q.2.1), q.2.2)
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      map_zero_left := fun ⟨a, _⟩ ↦ Prod.ext (H.apply_zero a) rfl
      map_one_left := fun ⟨a, _⟩ ↦ Prod.ext (H.apply_one a) rfl }⟩
    right_inv := by
      have : (ContinuousMap.snd : C(A × Z, Z)).comp
          ((ContinuousMap.const Z (e.invFun ())).prodMk (ContinuousMap.id Z)) =
          ContinuousMap.id Z := ContinuousMap.ext fun _ ↦ rfl
      rw [this] }

private def topHom {X Y : TopCat.{w}} (f : C(X, Y)) : X ⟶ Y :=
  TopCat.ofHom f

private lemma sigmaMap_comp_homotopic_id {J : Type w} {A B : J → TopCat.{w}}
    (f : ∀ j, C(A j, B j)) (g : ∀ j, C(B j, A j))
    (h : ∀ j, ((g j).comp (f j)).Homotopic (ContinuousMap.id (A j))) :
    ((Limits.Sigma.map fun j ↦ topHom (g j)).hom.comp
      (Limits.Sigma.map fun j ↦ topHom (f j)).hom).Homotopic
      (ContinuousMap.id (∐ A : TopCat.{w})) := by
  let H : ∀ j, ((g j).comp (f j)).Homotopy (ContinuousMap.id (A j)) :=
    fun j ↦ Classical.choice (h j)
  refine ⟨{
    toContinuousMap := TopCat.sigmaCylinderDesc fun j ↦
      (Limits.Sigma.ι A j).hom.comp (H j).toContinuousMap
    map_zero_left := fun z ↦ by
      obtain ⟨j, a, rfl⟩ := TopCat.exists_sigma_ι_eq A z
      change TopCat.sigmaCylinderDesc _ (0, Limits.Sigma.ι A j a) = _
      rw [TopCat.sigmaCylinderDesc_ι, ContinuousMap.comp_apply,
        ContinuousMap.Homotopy.coe_toContinuousMap, (H j).apply_zero]
      change Limits.Sigma.ι A j (g j (f j a)) =
        Limits.Sigma.map (fun j ↦ topHom (g j))
          (Limits.Sigma.map (fun j ↦ topHom (f j)) (Limits.Sigma.ι A j a))
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Limits.Sigma.ι_map_assoc,
        Limits.Sigma.ι_map]
      rfl
    map_one_left := fun z ↦ by
      obtain ⟨j, a, rfl⟩ := TopCat.exists_sigma_ι_eq A z
      change TopCat.sigmaCylinderDesc _ (1, Limits.Sigma.ι A j a) = Limits.Sigma.ι A j a
      rw [TopCat.sigmaCylinderDesc_ι, ContinuousMap.comp_apply,
        ContinuousMap.Homotopy.coe_toContinuousMap, (H j).apply_one]
      rfl }⟩

/-- A family of homotopy equivalences `e j : A j ≃ₕ B j` induces a homotopy equivalence on their
`TopCat` coproducts whose underlying map is `Limits.Sigma.map`. -/
private def sigmaMapHomotopyEquiv {J : Type w} {A B : J → TopCat.{w}} (e : ∀ j, A j ≃ₕ B j) :
    (∐ A : TopCat.{w}) ≃ₕ (∐ B : TopCat.{w}) where
  toFun := (Limits.Sigma.map fun j ↦ topHom (e j).toFun).hom
  invFun := (Limits.Sigma.map fun j ↦ topHom (e j).invFun).hom
  left_inv := sigmaMap_comp_homotopic_id (fun j ↦ (e j).toFun) (fun j ↦ (e j).invFun)
    fun j ↦ (e j).left_inv
  right_inv := sigmaMap_comp_homotopic_id (fun j ↦ (e j).invFun) (fun j ↦ (e j).toFun)
    fun j ↦ (e j).right_inv

private def homotopyPushoutEquivMidEq {A X Y A' : Type w}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A']
    {f₁ : C(A, X)} {g₁ : C(A, Y)} {f' : C(A', X)} {g' : C(A', Y)} (u : A ≃ₕ A')
    (hf : f₁ = f'.comp u.toFun) (hg : g₁ = g'.comp u.toFun) :
    HomotopyPushout f₁ g₁ ≃ₕ HomotopyPushout f' g' := by
  subst hf; subst hg
  exact HomotopyPushout.homotopyEquivMid f' g' u

private lemma homotopyPushoutEquivMidEq_mkCyl {A X Y A' : Type w}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A']
    {f₁ : C(A, X)} {g₁ : C(A, Y)} {f' : C(A', X)} {g' : C(A', Y)} (u : A ≃ₕ A')
    (hf : f₁ = f'.comp u.toFun) (hg : g₁ = g'.comp u.toFun) (p : unitInterval × A) :
    homotopyPushoutEquivMidEq u hf hg (HomotopyPushout.mkCyl f₁ g₁ p) =
      HomotopyPushout.mkCyl f' g' (p.1, u p.2) := by
  subst hf; subst hg; exact HomotopyPushout.homotopyEquivMid_mkCyl f' g' u p

private lemma homotopyPushoutEquivMidEq_inl {A X Y A' : Type w}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A']
    {f₁ : C(A, X)} {g₁ : C(A, Y)} {f' : C(A', X)} {g' : C(A', Y)} (u : A ≃ₕ A')
    (hf : f₁ = f'.comp u.toFun) (hg : g₁ = g'.comp u.toFun) (x : X) :
    homotopyPushoutEquivMidEq u hf hg (HomotopyPushout.inl f₁ g₁ x) =
      HomotopyPushout.inl f' g' x := by
  subst hf; subst hg; exact HomotopyPushout.homotopyEquivMid_inl f' g' u x

private lemma homotopyPushoutEquivMidEq_inr {A X Y A' : Type w}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A']
    {f₁ : C(A, X)} {g₁ : C(A, Y)} {f' : C(A', X)} {g' : C(A', Y)} (u : A ≃ₕ A')
    (hf : f₁ = f'.comp u.toFun) (hg : g₁ = g'.comp u.toFun) (y : Y) :
    homotopyPushoutEquivMidEq u hf hg (HomotopyPushout.inr f₁ g₁ y) =
      HomotopyPushout.inr f' g' y := by
  subst hf; subst hg; exact HomotopyPushout.homotopyEquivMid_inr f' g' u y

/-- Strict-square homotopy invariance for `HomotopyPushout`: `HomotopyPushout.map u v w` is a
homotopy equivalence whenever `u, v, w` are homotopy equivalences commuting strictly with the legs.
-/
private def homotopyPushoutEquivOfStrictSquare {A X Y A' X' Y' : Type w}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A'] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(A, X)} {g : C(A, Y)} {f' : C(A', X')} {g' : C(A', Y')}
    (u : A ≃ₕ A') (v : X ≃ₕ X') (w : Y ≃ₕ Y')
    (hf : v.toFun.comp f = f'.comp u.toFun) (hg : w.toFun.comp g = g'.comp u.toFun) :
    HomotopyPushout f g ≃ₕ HomotopyPushout f' g' :=
  let eRight : HomotopyPushout (v.toFun.comp f) g ≃ₕ
      HomotopyPushout (v.toFun.comp f) (w.toFun.comp g) :=
    ((HomotopyPushout.symmHomeomorph (v.toFun.comp f) g).toHomotopyEquiv.trans
      (HomotopyPushout.homotopyEquivLeft g (v.toFun.comp f) w)).trans
      (HomotopyPushout.symmHomeomorph (w.toFun.comp g) (v.toFun.comp f)).toHomotopyEquiv
  let e := ((HomotopyPushout.homotopyEquivLeft f g v).trans eRight).trans
    (homotopyPushoutEquivMidEq u hf hg)
  have htoFun : e.toFun = HomotopyPushout.map u.toFun v.toFun w.toFun hf hg := by
    refine HomotopyPushout.hom_ext (fun p ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
    · change homotopyPushoutEquivMidEq u hf hg
        (HomotopyPushout.symmHomeomorph (w.toFun.comp g) (v.toFun.comp f)
          (HomotopyPushout.homotopyEquivLeft g (v.toFun.comp f) w
            (HomotopyPushout.symmHomeomorph (v.toFun.comp f) g
              (HomotopyPushout.homotopyEquivLeft f g v (HomotopyPushout.mkCyl f g p))))) = _
      rw [HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        unitInterval.symm_symm, homotopyPushoutEquivMidEq_mkCyl, HomotopyPushout.map_mkCyl]
    · change homotopyPushoutEquivMidEq u hf hg
        (HomotopyPushout.symmHomeomorph (w.toFun.comp g) (v.toFun.comp f)
          (HomotopyPushout.homotopyEquivLeft g (v.toFun.comp f) w
            (HomotopyPushout.symmHomeomorph (v.toFun.comp f) g
              (HomotopyPushout.homotopyEquivLeft f g v (HomotopyPushout.inl f g x))))) = _
      rw [HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        homotopyPushoutEquivMidEq_inl, HomotopyPushout.map_inl]
    · change homotopyPushoutEquivMidEq u hf hg
        (HomotopyPushout.symmHomeomorph (w.toFun.comp g) (v.toFun.comp f)
          (HomotopyPushout.homotopyEquivLeft g (v.toFun.comp f) w
            (HomotopyPushout.symmHomeomorph (v.toFun.comp f) g
              (HomotopyPushout.homotopyEquivLeft f g v (HomotopyPushout.inr f g y))))) = _
      rw [HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        homotopyPushoutEquivMidEq_inr, HomotopyPushout.map_inr]
  { toFun := HomotopyPushout.map u.toFun v.toFun w.toFun hf hg
    invFun := e.invFun
    left_inv := htoFun ▸ e.left_inv
    right_inv := htoFun ▸ e.right_inv }

/-- **Gluing theorem for strict pushouts along cofibrations:** a strictly commuting cube of
homotopy equivalences `(u, v, w)` between two strict pushouts in `TopCat.{w}` whose left legs are
cofibrations induces a homotopy equivalence between the pushouts whose underlying map is `Φ`. -/
private lemma exists_homotopyEquiv_of_pushout_cube
    {A X Y P A' X' Y' P' : TopCat.{w}}
    {f : A ⟶ X} {g : A ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {j' : X' ⟶ P'} {k' : Y' ⟶ P'}
    (hP : IsPushout f g j k) (hP' : IsPushout f' g' j' k')
    (hf_emb : IsEmbedding f) (hf_hep : TauCeti.HasHomotopyExtensionProperty (Set.range f))
    (hf'_emb : IsEmbedding f') (hf'_hep : TauCeti.HasHomotopyExtensionProperty (Set.range f'))
    {u : A ⟶ A'} {v : X ⟶ X'} {w : Y ⟶ Y'} {Φ : P ⟶ P'}
    (eu : A ≃ₕ A') (ev : X ≃ₕ X') (ew : Y ≃ₕ Y')
    (hu : eu.toFun = u.hom) (hv : ev.toFun = v.hom) (hw : ew.toFun = w.hom)
    (huf : f ≫ v = u ≫ f') (hug : g ≫ w = u ≫ g')
    (hjΦ : j ≫ Φ = v ≫ j') (hkΦ : k ≫ Φ = w ≫ k') :
    ∃ e : P ≃ₕ P', e.toFun = Φ.hom := by
  have huf' : ev.toFun.comp f.hom = f'.hom.comp eu.toFun := by
    rw [hu, hv, ← TopCat.hom_comp, ← TopCat.hom_comp, huf]
  have hug' : ew.toFun.comp g.hom = g'.hom.comp eu.toFun := by
    rw [hu, hw, ← TopCat.hom_comp, ← TopCat.hom_comp, hug]
  let eA := HomotopyPushout.homotopyEquivPushoutOfLeft hP hf_emb hf_hep
  let eB := HomotopyPushout.homotopyEquivPushoutOfLeft hP' hf'_emb hf'_hep
  let eMid := homotopyPushoutEquivOfStrictSquare eu ev ew huf' hug'
  let eRaw : P ≃ₕ P' := (eA.symm.trans eMid).trans eB
  have hsq : eB.toFun.comp eMid.toFun = Φ.hom.comp eA.toFun := by
    refine HomotopyPushout.hom_ext (fun q ↦ ?_) (fun x ↦ ?_) (fun y ↦ ?_)
    · simp only [ContinuousMap.comp_apply, eA, eB, eMid, homotopyPushoutEquivOfStrictSquare,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun, HomotopyPushout.map_mkCyl,
        HomotopyPushout.toPushout_mkCyl]
      have h1 : f' (eu.toFun q.2) = v (f q.2) := by
        simpa [hv, hu] using (congrArg (fun m : C(A, X') ↦ m q.2) huf').symm
      rw [h1, ← ConcreteCategory.comp_apply, ← hjΦ, ConcreteCategory.comp_apply]
    · simp only [ContinuousMap.comp_apply, eA, eB, eMid, homotopyPushoutEquivOfStrictSquare,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun, HomotopyPushout.map_inl,
        HomotopyPushout.toPushout_inl, hv]
      exact (ConcreteCategory.congr_hom hjΦ x).symm
    · simp only [ContinuousMap.comp_apply, eA, eB, eMid, homotopyPushoutEquivOfStrictSquare,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun, HomotopyPushout.map_inr,
        HomotopyPushout.toPushout_inr, hw]
      exact (ConcreteCategory.congr_hom hkΦ y).symm
  have hhom : eRaw.toFun.Homotopic Φ.hom := by
    have h1 : eRaw.toFun = Φ.hom.comp (eA.toFun.comp eA.invFun) := by
      change (eB.toFun.comp eMid.toFun).comp eA.invFun = _
      rw [hsq, ContinuousMap.comp_assoc]
    rw [h1]
    simpa only [ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl Φ.hom).comp eA.right_inv
  exact ⟨{
    toFun := Φ.hom
    invFun := eRaw.invFun
    left_inv := ((ContinuousMap.Homotopic.refl eRaw.invFun).comp hhom.symm).trans eRaw.left_inv
    right_inv := (hhom.symm.comp (ContinuousMap.Homotopic.refl eRaw.invFun)).trans eRaw.right_inv
  }, rfl⟩

end GluingHelpers

/-! ### 2. Skeletal filtration and pushouts of `NerveHomotopyColimit` -/

section SkeletalGluing

@[instance_reducible]
private def canonicalLinearOrder (ι : Type w) : LinearOrder ι :=
  let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
  linearOrderOfSTO WellOrderingRel

section StageSets

variable {X : Type w} {ι : Type w} (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)

/-- The `n`-th skeletal stage of `NerveHomotopyColimit U hU`: points whose barycentric support has
at most `n` vertices. -/
private def stageSet (n : ℕ) : Set (NerveHomotopyColimit U hU) :=
  {z | z.coord.val.support.card ≤ n}

private lemma stageSet_mono : Monotone (stageSet U hU) :=
  fun _ _ hnm _ hz ↦ le_trans hz hnm

private lemma iUnion_stageSet : ⋃ n, stageSet U hU n = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ⟨z.coord.val.support.card, Nat.le_refl _⟩

variable [TopologicalSpace X]

private lemma isClosed_support_subset_face {ω : Face (nerve U hU)} (τ : Finset ι) :
    IsClosed {p : ↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val | p.2.val.support ⊆ τ} := by
  classical
  have hEq : {p : ↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val | p.2.val.support ⊆ τ} =
      ⋂ v ∈ ω.val \ τ, {p : ↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val | p.2.val v = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_sdiff, Finset.subset_iff,
      Finsupp.mem_support_iff]
    refine ⟨fun hsub v hv ↦ by_contra fun hne ↦ hv.2 (hsub hne), fun hzero v hv ↦ ?_⟩
    by_contra hvτ
    exact hv (hzero v ⟨StandardSimplex.support_subset p.2 (Finsupp.mem_support_iff.2 hv), hvτ⟩)
  rw [hEq]
  exact isClosed_biInter fun v _ ↦ isClosed_eq
    ((continuous_apply v).comp
      ((continuous_induced_dom (f := fun y : StandardSimplex ω.val ↦ (y.val : ι → ℝ))).comp
        continuous_snd)) continuous_const

private lemma isClosed_stageSet (n : ℕ) : IsClosed (stageSet U hU n) := by
  rw [NerveHomotopyColimit.isClosed_iff_faceMap U hU]
  intro ω
  let S : Finset (Finset ι) := ω.val.powerset.filter fun τ ↦ τ.card ≤ n
  have hEq : NerveHomotopyColimit.faceMap U hU ω ⁻¹' stageSet U hU n =
      ⋃ τ ∈ S, {p : ↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val | p.2.val.support ⊆ τ} := by
    ext p
    simp only [Set.mem_preimage, stageSet, Set.mem_ofPred_eq, NerveHomotopyColimit.faceMap_coord,
      faceInclusion_val, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hc ↦ ⟨p.2.val.support, ⟨StandardSimplex.support_subset p.2, hc⟩, Finset.Subset.rfl⟩,
      fun ⟨τ, ⟨_, hτ⟩, hsub⟩ ↦ (Finset.card_le_card hsub).trans hτ⟩
  rw [hEq]
  exact S.finite_toSet.isClosed_biUnion fun τ _ ↦ isClosed_support_subset_face U hU τ

private def faceMapStage (n : ℕ) (σ : Face (nerve U hU)) (hσ : σ.val.card ≤ n) :
    ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val → stageSet U hU n :=
  fun p ↦ ⟨NerveHomotopyColimit.faceMap U hU σ p,
    (Finset.card_le_card (by
      simpa [faceInclusion_val] using StandardSimplex.support_subset p.2)).trans hσ⟩

private lemma continuous_faceMapStage (n : ℕ) (σ : Face (nerve U hU)) (hσ : σ.val.card ≤ n) :
    Continuous (faceMapStage U hU n σ hσ) :=
  (NerveHomotopyColimit.continuous_faceMap U hU σ).subtype_mk _

private lemma continuous_stageSet_iff (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    {f : stageSet U hU n → Y} :
    Continuous f ↔ ∀ (σ : Face (nerve U hU)) (hσ : σ.val.card ≤ n),
      Continuous (f ∘ faceMapStage U hU n σ hσ) := by
  refine ⟨fun hf σ hσ ↦ hf.comp (continuous_faceMapStage U hU n σ hσ), fun h ↦
    continuous_iff_isClosed.2 fun s hs ↦ ?_⟩
  rw [(isClosed_stageSet U hU n).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    NerveHomotopyColimit.isClosed_iff_faceMap U hU]
  intro ω
  let S : Finset (Finset ι) := ω.val.powerset.filter fun τ ↦ τ.Nonempty ∧ τ.card ≤ n
  have hdecomp : NerveHomotopyColimit.faceMap U hU ω ⁻¹' (Subtype.val '' (f ⁻¹' s)) =
      ⋃ τ ∈ S, {p : ↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val |
        p.2.val.support ⊆ τ ∧
          NerveHomotopyColimit.faceMap U hU ω p ∈ Subtype.val '' (f ⁻¹' s)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, S, Finset.mem_filter,
      Finset.mem_powerset]
    refine ⟨fun ⟨z, hzs, hz⟩ ↦ ?_, fun ⟨_, _, hp⟩ ↦ hp.2⟩
    have hcard : p.2.val.support.card ≤ n := by
      have hz2 : z.val.coord.val.support.card ≤ n := z.property
      rw [hz, NerveHomotopyColimit.faceMap_coord, faceInclusion_val] at hz2
      exact hz2
    have hne : p.2.val.support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsum := StandardSimplex.sum_eq_one p.2
      rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact ⟨p.2.val.support, ⟨StandardSimplex.support_subset p.2, hne, hcard⟩, Finset.Subset.rfl,
      ⟨z, hzs, hz⟩⟩
  rw [hdecomp]
  refine S.finite_toSet.isClosed_biUnion fun τ hτ ↦ ?_
  simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hτ
  obtain ⟨hτω, hτne, hτcard⟩ := hτ
  let τFace : Face (nerve U hU) :=
    ⟨τ, (nerve U hU).isRelLowerSet_faces.mem_of_le ω.property hτω hτne⟩
  let Cτ : Set (↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val) := {p | p.2.val.support ⊆ τ}
  let incl : Cτ → ↥(⋂ i ∈ τFace.val, U i) × StandardSimplex τFace.val := fun q ↦
    (⟨q.val.1.val, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp q.val.1.property i (hτω hi)⟩,
      mkStandardSimplex q.val.2.val (StandardSimplex.nonneg q.val.2)
        (StandardSimplex.sum_eq_one q.val.2) q.property)
  have hincl_cont : Continuous incl :=
    ((continuous_subtypeVal.comp (continuous_fst.comp
      continuous_subtypeVal)).subtype_mk _).prodMk
      (continuous_induced_rng.2
        ((continuous_induced_dom (f := fun y : StandardSimplex ω.val ↦ (y.val : ι → ℝ))).comp
          (continuous_snd.comp continuous_subtypeVal)))
  have hpiece : {p : ↥(⋂ i ∈ ω.val, U i) × StandardSimplex ω.val |
        p.2.val.support ⊆ τ ∧ NerveHomotopyColimit.faceMap U hU ω p ∈ Subtype.val '' (f ⁻¹' s)} =
      Subtype.val '' (incl ⁻¹' ((f ∘ faceMapStage U hU n τFace hτcard) ⁻¹' s)) := by
    ext p
    constructor
    · rintro ⟨hpτ, ⟨z, hzs, hz⟩⟩
      refine ⟨⟨p, hpτ⟩, ?_, rfl⟩
      have hzeq : faceMapStage U hU n τFace hτcard (incl ⟨p, hpτ⟩) = z := Subtype.ext
        (NerveHomotopyColimit.ext
          ((NerveHomotopyColimit.faceMap_point U hU τFace _).trans
            ((NerveHomotopyColimit.faceMap_point U hU ω p).symm.trans
              (congrArg NerveHomotopyColimit.point hz.symm)))
          (Subtype.ext (by
            rw [faceMapStage, NerveHomotopyColimit.faceMap_coord, faceInclusion_val, hz,
              NerveHomotopyColimit.faceMap_coord, faceInclusion_val]
            rfl)))
      simpa only [Set.mem_preimage, Function.comp_apply, hzeq] using hzs
    · rintro ⟨⟨q, hqτ⟩, hqs, rfl⟩
      exact ⟨hqτ, faceMapStage U hU n τFace hτcard (incl ⟨q, hqτ⟩), hqs,
        NerveHomotopyColimit.ext
          ((NerveHomotopyColimit.faceMap_point U hU τFace _).trans
            (NerveHomotopyColimit.faceMap_point U hU ω q).symm)
          (Subtype.ext (by
            rw [faceMapStage, NerveHomotopyColimit.faceMap_coord, faceInclusion_val,
              NerveHomotopyColimit.faceMap_coord, faceInclusion_val]
            rfl))⟩
  rw [hpiece]
  exact (isClosed_support_subset_face U hU τ).isClosedEmbedding_subtypeVal.isClosedMap _
    ((hs.preimage (h τFace hτcard)).preimage hincl_cont)

private lemma isCoherentWith_stageSet : IsCoherentWith (Set.range (stageSet U hU)) := by
  refine IsCoherentWith.of_isClosed fun s hs ↦ ?_
  rw [NerveHomotopyColimit.isClosed_iff_faceMap U hU]
  intro σ
  exact (hs _ (Set.mem_range_self σ.val.card)).preimage
    (continuous_faceMapStage U hU σ.val.card σ le_rfl)

private def stageIncl (n : ℕ) :
    TopCat.of (stageSet U hU n) ⟶ TopCat.of (stageSet U hU (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion (stageSet_mono U hU n.le_succ))

end StageSets

section OrderedStages

local instance instRealizationCWComplex {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) : CWComplex (Set.univ : Set K.Realization) :=
  realizationCWComplex K

variable {X : Type w} {ι : Type w} [LinearOrder ι]
  (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)

private lemma isCoherentWith_skeletonLT_realization :
    IsCoherentWith (Set.range fun n : ℕ ↦
      (RelCWComplex.skeletonLT (Set.univ : Set (nerve U hU).Realization) (n : ℕ∞) :
        Set (nerve U hU).Realization)) := by
  refine IsCoherentWith.of_isClosed fun s hs ↦ ?_
  rw [isClosed_iff_faceInclusion]
  intro σ
  exact (hs _ (Set.mem_range_self σ.val.card)).preimage
    ((continuous_faceInclusion (nerve U hU) σ).subtype_mk fun y ↦ by
      rw [skeletonLT_realizationCWComplex]
      simpa [faceInclusion_val] using Finset.card_le_card (StandardSimplex.support_subset y))

private lemma support_faceInclusion_subset_vertexEmbedding {n : ℕ}
    (c : RealizationCell (nerve U hU) n) (y : StandardSimplex c.val.val) :
    (faceInclusion (nerve U hU) c.val y).val.support ⊆ Finset.univ.image c.vertexEmbedding := by
  rw [faceInclusion_val, c.image_vertexEmbedding]
  exact StandardSimplex.support_subset y

/-- Homeomorphism identifying `StandardSimplex c.1.1` with `TopCat.disk.{w} n`, inverse to
`TauCeti.cellDiskHom c`. -/
private def simplexHomeomorphDisk {n : ℕ} (c : RealizationCell (nerve U hU) n) :
    StandardSimplex c.val.val ≃ₜ TopCat.disk.{w} n :=
  let e1 : StandardSimplex c.val.val ≃
      {t : (nerve U hU).Realization // t.val.support ⊆ Finset.univ.image c.vertexEmbedding} :=
    { toFun := fun y ↦ ⟨faceInclusion (nerve U hU) c.val y,
        support_faceInclusion_subset_vertexEmbedding U hU c y⟩
      invFun := fun t ↦ mkStandardSimplex t.val.val
        (Realization.nonneg _ t.val) (Realization.sum_eq_one _ t.val)
        (c.image_vertexEmbedding ▸ t.property)
      left_inv := fun _ ↦ Subtype.ext (faceInclusion_val _ _ _)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (faceInclusion_val _ _ _)) }
  let h1 := ((continuous_faceInclusion (nerve U hU) c.val).subtype_mk _).homeoOfEquivCompactToT2
    (f := e1)
  (h1.trans (simplexClosedBallHomeomorph (nerve U hU) c.vertexEmbedding
    (c.image_vertexEmbedding.symm ▸ c.val.property)).symm).trans
    (TauCeti.diskHomeomorphClosedBall.{w} n).symm

private lemma cellDiskHom_simplexHomeomorphDisk {n : ℕ} (c : RealizationCell (nerve U hU) n)
    (y : StandardSimplex c.val.val) :
    (TauCeti.cellDiskHom (C := (Set.univ : Set (nerve U hU).Realization))
      ((realizationCellEquiv (nerve U hU) n).symm c)
      (simplexHomeomorphDisk U hU c y)).val = faceInclusion (nerve U hU) c.val y := by
  rw [TauCeti.coe_cellDiskHom_apply, map_realizationCellEquiv_symm,
    RealizationCell.characteristicMap_def]
  have h1 : TauCeti.diskHomeomorphClosedBall.{w} n (simplexHomeomorphDisk U hU c y) =
      (simplexClosedBallHomeomorph (nerve U hU) c.vertexEmbedding
        (c.image_vertexEmbedding.symm ▸ c.val.property)).symm
        ⟨faceInclusion (nerve U hU) c.val y,
          support_faceInclusion_subset_vertexEmbedding U hU c y⟩ := by
    simp [simplexHomeomorphDisk]
    rfl
  rw [h1, simplexCharacteristicMap_apply_symm]

variable [TopologicalSpace X]

private abbrev cellFace {n : ℕ}
    (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n) :
    RealizationCell (nerve U hU) n :=
  realizationCellEquiv (nerve U hU) n j

private def deltaCellMap {n : ℕ}
    (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n) :
    TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n) ⟶
      TopCat.of (stageSet U hU (n + 1)) :=
  TopCat.ofHom
    ⟨fun p ↦ faceMapStage U hU (n + 1) (cellFace U hU j).val (cellFace U hU j).property.le
        (p.1, (simplexHomeomorphDisk U hU (cellFace U hU j)).symm p.2),
      (continuous_faceMapStage U hU (n + 1) (cellFace U hU j).val
          (cellFace U hU j).property.le).comp
        (continuous_fst.prodMk ((simplexHomeomorphDisk U hU (cellFace U hU j)).symm.continuous.comp
          continuous_snd))⟩

private lemma deltaCellMap_coord {n : ℕ}
    (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n)
    (p : ↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n) :
    (deltaCellMap U hU j p).val.coord =
      (TauCeti.cellDiskHom (C := (Set.univ : Set (nerve U hU).Realization)) j p.2).val := by
  have h := cellDiskHom_simplexHomeomorphDisk U hU (cellFace U hU j)
    ((simplexHomeomorphDisk U hU (cellFace U hU j)).symm p.2)
  rw [Homeomorph.apply_symm_apply, Equiv.symm_apply_apply] at h
  exact (NerveHomotopyColimit.faceMap_coord U hU (cellFace U hU j).val _).trans h.symm

private lemma deltaCellMap_boundary_mem_stageSet {n : ℕ}
    (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n)
    (p : ↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.diskBoundary.{w} n) :
    (deltaCellMap U hU j (p.1, TopCat.diskBoundaryInclusion n p.2)).val ∈ stageSet U hU n := by
  have hcoord : (deltaCellMap U hU j (p.1, TopCat.diskBoundaryInclusion n p.2)).val.coord =
      (TauCeti.cellAttachingMap (C := (Set.univ : Set (nerve U hU).Realization)) j p.2).val := by
    rw [deltaCellMap_coord, TauCeti.coe_cellDiskHom_apply, TauCeti.coe_cellAttachingMap_apply]
  have hmem := (Set.ext_iff.1 (skeletonLT_realizationCWComplex (nerve U hU) n) _).1
    (TauCeti.cellAttachingMap (C := (Set.univ : Set (nerve U hU).Realization)) j p.2).property
  change (deltaCellMap U hU j
    (p.1, TopCat.diskBoundaryInclusion n p.2)).val.coord.val.support.card ≤ n
  rw [hcoord]
  simpa using hmem

private def deltaAttachingMap {n : ℕ}
    (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n) :
    TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.diskBoundary.{w} n) ⟶
      TopCat.of (stageSet U hU n) :=
  TopCat.ofHom
    ⟨fun p ↦ ⟨(deltaCellMap U hU j (p.1, TopCat.diskBoundaryInclusion n p.2)).val,
        deltaCellMap_boundary_mem_stageSet U hU j p⟩,
      ((continuous_subtypeVal.comp (deltaCellMap U hU j).hom.continuous).comp
        (continuous_fst.prodMk ((TopCat.diskBoundaryInclusion n).hom.continuous.comp
          continuous_snd))).subtype_mk _⟩

private lemma deltaBoundaryMap_cofibration (n : ℕ) :
    IsClosedEmbedding (Limits.Sigma.map fun
        j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.ofHom ((ContinuousMap.id ↥(⋂ i ∈ (cellFace U hU j).val.val, U i)).prodMap
          (TopCat.diskBoundaryInclusion.{w} n).hom)) ∧
      TauCeti.HasHomotopyExtensionProperty (Set.range
        (Limits.Sigma.map fun
          j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
          TopCat.ofHom ((ContinuousMap.id ↥(⋂ i ∈ (cellFace U hU j).val.val, U i)).prodMap
            (TopCat.diskBoundaryInclusion.{w} n).hom))) :=
  isClosedEmbedding_and_hep_sigmaMap _
    (fun _ ↦ IsClosedEmbedding.id.prodMap
      (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n))
    (fun j ↦ by
      have hrg : Set.range (TopCat.ofHom
          ((ContinuousMap.id ↥(⋂ i ∈ (cellFace U hU j).val.val, U i)).prodMap
            (TopCat.diskBoundaryInclusion.{w} n).hom)) =
          Set.univ ×ˢ Set.range (TopCat.diskBoundaryInclusion.{w} n) := by
        ext ⟨_, _⟩; simp [ContinuousMap.prodMap_apply]
      rw [hrg]
      exact (hasHomotopyExtensionProperty_range_diskBoundaryInclusion n).univ_prod
        (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n).isClosed_range)

/-- **Skeletal pushout for `NerveHomotopyColimit`:** stage `n + 1` is obtained from stage `n` by
attaching `U_j × 𝔻 n` along `U_j × ∂𝔻 n` for every `n`-cell `j` of `nerve U hU`. -/
private theorem isPushout_stageSet_succ (n : ℕ) :
    IsPushout
      (Limits.Sigma.desc fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        deltaAttachingMap U hU j)
      (Limits.Sigma.map fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.ofHom ((ContinuousMap.id ↥(⋂ i ∈ (cellFace U hU j).val.val, U i)).prodMap
          (TopCat.diskBoundaryInclusion.{w} n).hom))
      (stageIncl U hU n)
      (Limits.Sigma.desc fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        deltaCellMap U hU j) := by
  have hw : (Limits.Sigma.desc fun
        j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        deltaAttachingMap U hU j) ≫ stageIncl U hU n =
      (Limits.Sigma.map fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.ofHom ((ContinuousMap.id ↥(⋂ i ∈ (cellFace U hU j).val.val, U i)).prodMap
          (TopCat.diskBoundaryInclusion.{w} n).hom)) ≫
        Limits.Sigma.desc fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
          deltaCellMap U hU j := by
    refine Limits.Sigma.hom_ext _ _ fun j ↦ ?_
    rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  let cOf (z : stageSet U hU (n + 1)) (hle : ¬ z.val.coord.val.support.card ≤ n) :
      RealizationCell (nerve U hU) n :=
    ⟨carrier (nerve U hU) z.val.coord, by
      rw [carrier_val]; have hz : z.val.coord.val.support.card ≤ n + 1 := z.property; omega⟩
  let cellOf (z : stageSet U hU (n + 1)) (hle : ¬ z.val.coord.val.support.card ≤ n) :
      RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n :=
    (realizationCellEquiv (nerve U hU) n).symm (cOf z hle)
  have hcellOf_eq (z : stageSet U hU (n + 1)) (hle : ¬ z.val.coord.val.support.card ≤ n) :
      cellFace U hU (cellOf z hle) = cOf z hle :=
    Equiv.apply_symm_apply _ _
  let ptOf (z : stageSet U hU (n + 1)) (hle : ¬ z.val.coord.val.support.card ≤ n) :
      ↥(⋂ i ∈ (cellFace U hU (cellOf z hle)).val.val, U i) × TopCat.disk.{w} n :=
    (⟨z.val.point, by
        rw [hcellOf_eq z hle]
        exact Set.mem_iInter₂.mpr fun i hi ↦
          z.val.mem_of_mem_support i (carrier_val (nerve U hU) z.val.coord ▸ hi)⟩,
      simplexHomeomorphDisk U hU (cellFace U hU (cellOf z hle))
        ⟨z.val.coord.val, by
          rw [hcellOf_eq z hle]; exact mem_convexHull_carrier (nerve U hU) z.val.coord⟩)
  have hcell_pt (z : stageSet U hU (n + 1)) (hle : ¬ z.val.coord.val.support.card ≤ n) :
      deltaCellMap U hU (cellOf z hle) (ptOf z hle) = z := by
    refine Subtype.ext (NerveHomotopyColimit.ext
      (NerveHomotopyColimit.faceMap_point U hU (cellFace U hU (cellOf z hle)).val _)
      (Subtype.ext ?_))
    simp [deltaCellMap, faceMapStage, ptOf, Homeomorph.symm_apply_apply]
  let descFun (s : PushoutCocone
      (Limits.Sigma.desc fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        deltaAttachingMap U hU j)
      (Limits.Sigma.map fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.ofHom ((ContinuousMap.id ↥(⋂ i ∈ (cellFace U hU j).val.val, U i)).prodMap
          (TopCat.diskBoundaryInclusion.{w} n).hom)))
      (z : stageSet U hU (n + 1)) : s.pt :=
    if hle : z.val.coord.val.support.card ≤ n then s.inl ⟨z.val, hle⟩
    else (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
      TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n))
        (cellOf z hle) ≫ s.inr) (ptOf z hle)
  have hdesc_inl (s : PushoutCocone _ _) (z : stageSet U hU n) :
      descFun s (stageIncl U hU n z) = s.inl z := dite_eq_left z.property
  have hdesc_cell (s : PushoutCocone _ _)
      (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n)
      (p : ↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n) :
      descFun s (deltaCellMap U hU j p) =
        (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
          TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n))
            j ≫ s.inr) p := by
    by_cases hle : (deltaCellMap U hU j p).val.coord.val.support.card ≤ n
    · have hbd : p.2 ∈ Set.range (TopCat.diskBoundaryInclusion.{w} n) := by
        rw [← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff]
        refine le_antisymm
          (mem_closedBall_zero_iff.1 (TauCeti.diskHomeomorphClosedBall n p.2).property)
          (not_lt.1 fun hlt ↦ ?_)
        have hsupp : (deltaCellMap U hU j p).val.coord.val.support = (cellFace U hU j).val.val := by
          have hmap : RelCWComplex.map (C := (Set.univ : Set (nerve U hU).Realization)) n j =
              (cellFace U hU j).characteristicMap := by
            conv_lhs => rw [← Equiv.symm_apply_apply (realizationCellEquiv (nerve U hU) n) j]
            exact map_realizationCellEquiv_symm (nerve U hU) (cellFace U hU j)
          rw [deltaCellMap_coord, TauCeti.coe_cellDiskHom_apply, hmap]
          have hmem : (cellFace U hU j).characteristicMap (TauCeti.diskHomeomorphClosedBall n p.2) ∈
              (cellFace U hU j).characteristicMap '' Metric.ball 0 1 :=
            ⟨_, mem_ball_zero_iff.2 hlt, rfl⟩
          rwa [RealizationCell.image_characteristicMap_ball] at hmem
        rw [hsupp, (cellFace U hU j).property] at hle; omega
      obtain ⟨b, hb⟩ := hbd
      have hcond := ConcreteCategory.congr_hom
        (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
          TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.diskBoundary.{w} n))
          j ≫= s.condition) (p.1, b)
      simp only [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc,
        ConcreteCategory.comp_apply, TopCat.hom_ofHom, ContinuousMap.prodMap_apply] at hcond
      rw [show descFun s (deltaCellMap U hU j p) = s.inl ⟨(deltaCellMap U hU j p).val, hle⟩
        from dite_eq_left hle, show (⟨(deltaCellMap U hU j p).val, hle⟩ : stageSet U hU n) =
        deltaAttachingMap U hU j (p.1, b) from Subtype.ext (by simp [deltaAttachingMap, hb]), hcond]
      exact congrArg (fun q ↦ (Limits.Sigma.ι (fun
          j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
          TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n)) j ≫ s.inr) q)
        (Prod.ext rfl hb)
    · have hcard : (deltaCellMap U hU j p).val.coord.val.support.card = n + 1 := by
        have h1 : (deltaCellMap U hU j p).val.coord.val.support.card ≤ n + 1 :=
          (deltaCellMap U hU j p).property
        omega
      have hsupp : (deltaCellMap U hU j p).val.coord.val.support = (cellFace U hU j).val.val :=
        Finset.eq_of_subset_of_card_le (by simpa [deltaCellMap, faceMapStage, faceInclusion_val]
          using StandardSimplex.support_subset ((simplexHomeomorphDisk U hU
            (cellFace U hU j)).symm p.2)) (by rw [(cellFace U hU j).property, hcard])
      have hjeq : cellOf (deltaCellMap U hU j p) hle = j :=
        (realizationCellEquiv (nerve U hU) n).injective <|
          (hcellOf_eq _ hle).trans (Subtype.ext (Subtype.ext ((carrier_val _ _).trans hsupp)))
      have hpeq : HEq (ptOf (deltaCellMap U hU j p) hle) p := by
        have hpt_eq : ∀ (j' : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n)
            (hx : (deltaCellMap U hU j p).val.point ∈ ⋂ i ∈ (cellFace U hU j').val.val, U i)
            (y : StandardSimplex (cellFace U hU j').val.val),
            j = j' → y.val = (deltaCellMap U hU j p).val.coord.val →
            HEq ((⟨(deltaCellMap U hU j p).val.point, hx⟩,
              simplexHomeomorphDisk U hU (cellFace U hU j') y) :
                ↥(⋂ i ∈ (cellFace U hU j').val.val, U i) × TopCat.disk.{w} n) p := by
          rintro j' hx y rfl hy
          refine heq_of_eq (Prod.ext (Subtype.ext
            (NerveHomotopyColimit.faceMap_point U hU (cellFace U hU j).val _)) ?_)
          have hsim : y = (simplexHomeomorphDisk U hU (cellFace U hU j)).symm p.2 :=
            Subtype.ext (by simpa [deltaCellMap, faceMapStage, faceInclusion_val] using hy)
          exact (congrArg (simplexHomeomorphDisk U hU (cellFace U hU j)) hsim).trans
            (Homeomorph.apply_symm_apply _ p.2)
        exact hpt_eq _ _ _ hjeq.symm rfl
      rw [show descFun s (deltaCellMap U hU j p) = _ from dite_eq_right hle]
      have hcast : ∀ (j' : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n)
          (q : ↥(⋂ i ∈ (cellFace U hU j').val.val, U i) × TopCat.disk.{w} n),
          j = j' → HEq q p →
          (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
            TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n)) j' ≫ s.inr) q =
          (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
            TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n))
              j ≫ s.inr) p := by
        rintro j' q rfl hqp
        cases eq_of_heq hqp
        rfl
      exact hcast _ _ hjeq.symm hpeq
  have hdesc_cont (s : PushoutCocone _ _) : Continuous (descFun s) := by
    have hcont_cell (j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n) :
        Continuous (descFun s ∘ faceMapStage U hU (n + 1)
          (cellFace U hU j).val (cellFace U hU j).property.le) := by
      have hf : Continuous fun p : ↥(⋂ i ∈ (cellFace U hU j).val.val, U i) ×
            StandardSimplex (cellFace U hU j).val.val ↦
          (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
            TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n)) j ≫ s.inr)
            (p.1, simplexHomeomorphDisk U hU (cellFace U hU j) p.2) :=
        (Limits.Sigma.ι _ j ≫ s.inr).hom.continuous.comp
          (continuous_fst.prodMk ((simplexHomeomorphDisk U hU
            (cellFace U hU j)).continuous.comp continuous_snd))
      exact hf.congr fun p ↦ by
        have hpt : deltaCellMap U hU j (p.1, simplexHomeomorphDisk U hU (cellFace U hU j) p.2) =
            faceMapStage U hU (n + 1) (cellFace U hU j).val (cellFace U hU j).property.le p :=
          Subtype.ext (NerveHomotopyColimit.ext
            ((NerveHomotopyColimit.faceMap_point U hU (cellFace U hU j).val _).trans
              (NerveHomotopyColimit.faceMap_point U hU (cellFace U hU j).val p).symm)
            (Subtype.ext (by simp [deltaCellMap, faceMapStage, Homeomorph.symm_apply_apply])))
        rw [← hdesc_cell s j (p.1, simplexHomeomorphDisk U hU (cellFace U hU j) p.2), hpt]; rfl
    rw [continuous_stageSet_iff U hU (n + 1)]
    intro σ hσ
    rcases Nat.lt_or_eq_of_le hσ with hlt | heq
    · exact (s.inl.hom.continuous.comp
        (continuous_faceMapStage U hU n σ (Nat.lt_succ_iff.1 hlt))).congr
        fun p ↦ (hdesc_inl s (faceMapStage U hU n σ (Nat.lt_succ_iff.1 hlt) p)).symm
    · let j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n :=
        (realizationCellEquiv (nerve U hU) n).symm ⟨σ, heq⟩
      have h := hcont_cell j
      have hj : cellFace U hU j = ⟨σ, heq⟩ := Equiv.apply_symm_apply _ _
      rw [hj] at h
      exact h
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom ⟨descFun s, hdesc_cont s⟩)
    (fun s ↦ by ext z; exact hdesc_inl s z)
    (fun s ↦ Limits.Sigma.hom_ext _ _ fun j ↦ by
      rw [Limits.Sigma.ι_comp_desc_assoc]; ext p; exact hdesc_cell s j p)
    fun s m h₁ h₂ ↦ by
      ext z
      by_cases hle : z.val.coord.val.support.card ≤ n
      · exact (ConcreteCategory.congr_hom h₁ ⟨z.val, hle⟩).trans (hdesc_inl s ⟨z.val, hle⟩).symm
      · have h2 := ConcreteCategory.congr_hom
          (Limits.Sigma.ι (fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
            TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n))
            (cellOf z hle) ≫= h₂) (ptOf z hle)
        rw [Limits.Sigma.ι_comp_desc_assoc] at h2
        rw [← hcell_pt z hle]
        exact h2.trans (hdesc_cell s (cellOf z hle) (ptOf z hle)).symm)

private lemma hasHomotopyExtensionProperty_stageSet_succ (n : ℕ) :
    TauCeti.HasHomotopyExtensionProperty
      ((↑) ⁻¹' stageSet U hU n : Set (stageSet U hU (n + 1))) := by
  have hmc := deltaBoundaryMap_cofibration U hU n
  have hhep := (isPushout_stageSet_succ U hU n).flip.hasHomotopyExtensionProperty_range_inr
    hmc.1.isEmbedding hmc.2
  have hrange : Set.range (stageIncl U hU n) =
      ((↑) ⁻¹' stageSet U hU n : Set (stageSet U hU (n + 1))) := by
    ext ⟨z, hz⟩
    exact ⟨fun ⟨⟨w, hw⟩, h⟩ ↦ by
        have hwz : w = z := congrArg Subtype.val h
        exact hwz ▸ hw,
      fun h ↦ ⟨⟨z, h⟩, rfl⟩⟩
  rwa [hrange] at hhep

private lemma projRealization_mem_skeletonLT (n : ℕ) (z : stageSet U hU n) :
    NerveHomotopyColimit.projRealization U hU z.val ∈
      (RelCWComplex.skeletonLT (Set.univ : Set (nerve U hU).Realization) (n : ℕ∞) :
        Set (nerve U hU).Realization) := by
  rw [NerveHomotopyColimit.projRealization_apply, skeletonLT_realizationCWComplex]
  simpa [stageSet] using z.property

private def projStage (n : ℕ) :
    C(stageSet U hU n,
      (RelCWComplex.skeletonLT (Set.univ : Set (nerve U hU).Realization) (n : ℕ∞) :
        Set (nerve U hU).Realization)) :=
  ⟨fun z ↦ ⟨NerveHomotopyColimit.projRealization U hU z.val,
      projRealization_mem_skeletonLT U hU n z⟩,
    ((NerveHomotopyColimit.projRealization U hU).continuous.comp
      continuous_subtypeVal).subtype_mk _⟩

private lemma exists_stageHomotopyEquiv
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) (n : ℕ) :
    ∃ e : stageSet U hU n ≃ₕ
        (RelCWComplex.skeletonLT (Set.univ : Set (nerve U hU).Realization) (n : ℕ∞) :
          Set (nerve U hU).Realization),
      e.toFun = projStage U hU n := by
  induction n with
  | zero =>
    have hEmptyA : IsEmpty (stageSet U hU 0) := ⟨fun z ↦ by
      have hpos : 0 < z.val.coord.val.support.card :=
        Finset.card_pos.2 ((nerve U hU).isRelLowerSet_faces.prop_of_mem
          (support_mem (nerve U hU) z.val.coord))
      have hle : z.val.coord.val.support.card ≤ 0 := z.property
      omega⟩
    have hEmptyB : IsEmpty (RelCWComplex.skeletonLT (Set.univ : Set (nerve U hU).Realization)
        ((0 : ℕ) : ℕ∞) : Set (nerve U hU).Realization) := ⟨fun t ↦ by
      have hpos : 0 < t.val.val.support.card :=
        Finset.card_pos.2 ((nerve U hU).isRelLowerSet_faces.prop_of_mem
          (support_mem (nerve U hU) t.val))
      have ht := (Set.ext_iff.1 (skeletonLT_realizationCWComplex (nerve U hU) 0) _).1 t.property
      have hle : t.val.val.support.card ≤ 0 := by simpa using ht
      omega⟩
    refine ⟨{
      toFun := projStage U hU 0
      invFun := ⟨isEmptyElim, continuous_of_discreteTopology⟩
      left_inv := by
        rw [show (⟨isEmptyElim, continuous_of_discreteTopology⟩ : C(_, _)).comp
          (projStage U hU 0) = ContinuousMap.id _ from ContinuousMap.ext isEmptyElim]
      right_inv := by
        rw [show (projStage U hU 0).comp (⟨isEmptyElim, continuous_of_discreteTopology⟩ : C(_, _)) =
          ContinuousMap.id _ from ContinuousMap.ext isEmptyElim] }, rfl⟩
  | succ n ih =>
    obtain ⟨eₙ, heₙ⟩ := ih
    have hA_cof := deltaBoundaryMap_cofibration U hU n
    have hB_cof := isClosedEmbedding_and_hep_sigmaMap
      (fun _ : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.diskBoundaryInclusion.{w} n)
      (fun _ ↦ TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion n)
      (fun _ ↦ hasHomotopyExtensionProperty_range_diskBoundaryInclusion n)
    have hcontr : ∀ j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n,
        ContractibleSpace ↥(⋂ i ∈ (cellFace U hU j).val.val, U i) :=
      fun j ↦ hgood (cellFace U hU j).val.val (cellFace U hU j).val.property.1
        (cellFace U hU j).val.property.2
    let euFam : ∀ j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n,
        (TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.diskBoundary.{w} n) :
          TopCat.{w}) ≃ₕ (TopCat.diskBoundary.{w} n : TopCat.{w}) :=
      fun j ↦ @homotopyEquivSndOfContractible _ (TopCat.diskBoundary.{w} n) _ _ (hcontr j)
    let evFam : ∀ j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n,
        (TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n) :
          TopCat.{w}) ≃ₕ (TopCat.disk.{w} n : TopCat.{w}) :=
      fun j ↦ @homotopyEquivSndOfContractible _ (TopCat.disk.{w} n) _ _ (hcontr j)
    let eu := sigmaMapHomotopyEquiv
      (A := fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.diskBoundary.{w} n))
      (B := fun _ : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.diskBoundary.{w} n) euFam
    let ev := sigmaMapHomotopyEquiv
      (A := fun j : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.of (↥(⋂ i ∈ (cellFace U hU j).val.val, U i) × TopCat.disk.{w} n))
      (B := fun _ : RelCWComplex.cell (Set.univ : Set (nerve U hU).Realization) n ↦
        TopCat.disk.{w} n) evFam
    exact exists_homotopyEquiv_of_pushout_cube
      (isPushout_stageSet_succ U hU n).flip
      (TauCeti.isPushout_skeletonObj (Set.univ : Set (nerve U hU).Realization) n).flip
      hA_cof.1.isEmbedding hA_cof.2 hB_cof.1.isEmbedding hB_cof.2
      (u := Limits.Sigma.map fun j ↦ topHom (euFam j).toFun)
      (v := Limits.Sigma.map fun j ↦ topHom (evFam j).toFun)
      (w := TopCat.ofHom (projStage U hU n))
      (Φ := TopCat.ofHom (projStage U hU (n + 1)))
      eu ev eₙ rfl rfl heₙ
      (Limits.Sigma.hom_ext _ _ fun j ↦ by
        rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc,
          Limits.Sigma.ι_map, ← Category.assoc, ← Category.assoc]
        congr 1)
      (Limits.Sigma.hom_ext _ _ fun j ↦ by
        rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
        refine ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ ↦ Subtype.ext ?_
        change NerveHomotopyColimit.projRealization U hU
          (deltaCellMap U hU j (x, TopCat.diskBoundaryInclusion n b)).val =
          (TauCeti.cellAttachingMap (C := (Set.univ : Set (nerve U hU).Realization)) j b).val
        rw [NerveHomotopyColimit.projRealization_apply, deltaCellMap_coord,
          TauCeti.coe_cellDiskHom_apply, TauCeti.coe_cellAttachingMap_apply])
      (Limits.Sigma.hom_ext _ _ fun j ↦ by
        rw [Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
        refine ConcreteCategory.hom_ext _ _ fun ⟨x, d⟩ ↦ Subtype.ext ?_
        change NerveHomotopyColimit.projRealization U hU (deltaCellMap U hU j (x, d)).val = _
        rw [NerveHomotopyColimit.projRealization_apply]
        exact deltaCellMap_coord U hU j (x, d))
      (ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl)

private theorem nerveHomotopyColimit_homotopyEquiv_realization_ordered
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    ∃ e : NerveHomotopyColimit U hU ≃ₕ (nerve U hU).Realization,
      e.toFun = NerveHomotopyColimit.projRealization U hU := by
  choose e he using exists_stageHomotopyEquiv U hU hgood
  obtain ⟨h, hto, -⟩ := TauCeti.exists_homotopyEquiv_of_isCoherentWith
    (A := stageSet U hU)
    (B := fun n : ℕ ↦ (RelCWComplex.skeletonLT (Set.univ : Set (nerve U hU).Realization)
      (n : ℕ∞) : Set (nerve U hU).Realization))
    (stageSet_mono U hU)
    (fun _ _ hnm ↦ RelCWComplex.skeletonLT_mono (by exact_mod_cast hnm))
    (iUnion_stageSet U hU)
    (RelCWComplex.iUnion_skeletonLT_eq_complex (C := (Set.univ : Set (nerve U hU).Realization)))
    (isCoherentWith_stageSet U hU)
    (isCoherentWith_skeletonLT_realization U hU)
    (hasHomotopyExtensionProperty_stageSet_succ U hU)
    (fun n ↦ TauCeti.hasHomotopyExtensionProperty_skeletonLT_succ
      (C := (Set.univ : Set (nerve U hU).Realization)) n)
    (NerveHomotopyColimit.projRealization U hU)
    e (fun n a ↦ congrArg (fun m : C(stageSet U hU n, _) ↦ (m a).val) (he n))
  exact ⟨h, ContinuousMap.ext fun z ↦ congrFun hto z⟩

end OrderedStages

private theorem nerveHomotopyColimit_homotopyEquiv_realization_sameUniv
    {X : Type w} [TopologicalSpace X] {ι : Type w}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    ∃ e : NerveHomotopyColimit U hU ≃ₕ (nerve U hU).Realization,
      e.toFun = NerveHomotopyColimit.projRealization U hU := by
  let : LinearOrder ι := canonicalLinearOrder ι
  exact nerveHomotopyColimit_homotopyEquiv_realization_ordered U hU hgood

end SkeletalGluing

/-! ### 3. Universe transfer and Hatcher's Homotopy Nerve Theorem -/

section MainTheorems

private abbrev uliftCover {X : Type u} {ι : Type v} (U : ι → Set X) :
    ULift.{u} ι → Set (ULift.{v} X) :=
  fun i ↦ ULift.down ⁻¹' U i.down

private lemma uliftCover_nonempty {X : Type u} {ι : Type v} {U : ι → Set X}
    (hU : ∀ i, (U i).Nonempty) (i : ULift.{u} ι) : (uliftCover U i).Nonempty :=
  let ⟨x, hx⟩ := hU i.down; ⟨ULift.up x, hx⟩

private lemma uliftFace_mem_nerve {X : Type u} {ι : Type v} {U : ι → Set X}
    {hU : ∀ i, (U i).Nonempty} {σ' : Finset (ULift.{u} ι)}
    (hσ' : σ' ∈ nerve (uliftCover U) (uliftCover_nonempty hU)) :
    σ'.map Equiv.ulift.toEmbedding ∈ nerve U hU := by
  refine ⟨hσ'.1.map, ?_⟩
  obtain ⟨x', hx'⟩ := hσ'.2
  exact ⟨x'.down, Set.mem_iInter₂.mpr fun i hi ↦
    let ⟨j, hj, hji⟩ := Finset.mem_map.1 hi; hji ▸ Set.mem_iInter₂.mp hx' j hj⟩

private lemma uliftFaceInv_mem_nerve {X : Type u} {ι : Type v} {U : ι → Set X}
    {hU : ∀ i, (U i).Nonempty} {σ : Finset ι} (hσ : σ ∈ nerve U hU) :
    σ.map Equiv.ulift.{u}.symm.toEmbedding ∈ nerve (uliftCover U) (uliftCover_nonempty hU) := by
  refine ⟨hσ.1.map, ?_⟩
  obtain ⟨x, hx⟩ := hσ.2
  exact ⟨ULift.up x, Set.mem_iInter₂.mpr fun j hj ↦
    let ⟨i, hi, hij⟩ := Finset.mem_map.1 hj; hij ▸ Set.mem_iInter₂.mp hx i hi⟩

private def uliftSimplexDown {ι : Type v} {σ' : Finset (ULift.{u} ι)}
    (y : StandardSimplex σ') : StandardSimplex (σ'.map Equiv.ulift.toEmbedding) :=
  mkStandardSimplex (Finsupp.mapDomain ULift.down y.val)
    (fun i ↦ by
      rw [Finsupp.mapDomain_apply_of_injective ULift.down_injective y.val (ULift.up i)]
      exact StandardSimplex.nonneg y _)
    (by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      exact StandardSimplex.sum_eq_one y)
    fun i hi ↦ by
      rw [Finsupp.mem_support_iff,
        Finsupp.mapDomain_apply_of_injective ULift.down_injective y.val (ULift.up i)] at hi
      exact Finset.mem_map.2 ⟨ULift.up i,
        StandardSimplex.support_subset y (Finsupp.mem_support_iff.2 hi), rfl⟩

private def uliftSimplexUp {ι : Type v} {σ : Finset ι}
    (y : StandardSimplex σ) : StandardSimplex (σ.map Equiv.ulift.{u}.symm.toEmbedding) :=
  mkStandardSimplex (Finsupp.mapDomain ULift.up y.val)
    (fun j ↦ by
      rw [Finsupp.mapDomain_apply_of_injective ULift.up_injective y.val j.down]
      exact StandardSimplex.nonneg y _)
    (by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      exact StandardSimplex.sum_eq_one y)
    fun j hj ↦ by
      rw [Finsupp.mem_support_iff,
        Finsupp.mapDomain_apply_of_injective ULift.up_injective y.val j.down] at hj
      exact Finset.mem_map.2 ⟨j.down,
        StandardSimplex.support_subset y (Finsupp.mem_support_iff.2 hj), rfl⟩

private lemma continuous_uliftSimplexDown {ι : Type v} (σ' : Finset (ULift.{u} ι)) :
    Continuous (uliftSimplexDown (σ' := σ')) :=
  continuous_induced_rng.2 (continuous_pi fun i ↦
    ((continuous_apply (ULift.up i)).comp
      (continuous_induced_dom (f := fun y : StandardSimplex σ' ↦ (y.val : ULift.{u} ι → ℝ)))).congr
      fun y ↦ (Finsupp.mapDomain_apply_of_injective ULift.down_injective y.val (ULift.up i)).symm)

private lemma continuous_uliftSimplexUp {ι : Type v} (σ : Finset ι) :
    Continuous (fun y : StandardSimplex σ ↦ uliftSimplexUp.{u, v} y) :=
  continuous_induced_rng.2 (continuous_pi fun j : ULift.{u} ι ↦
    ((continuous_apply j.down).comp
      (continuous_induced_dom (f := fun y : StandardSimplex σ ↦ (y.val : ι → ℝ)))).congr
      fun y ↦ (Finsupp.mapDomain_apply_of_injective ULift.up_injective y.val j.down).symm)

private def realizationULiftHomeomorph {X : Type u} {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) :
    (nerve (uliftCover U) (uliftCover_nonempty hU)).Realization ≃ₜ
      (nerve U hU).Realization := by
  have hdown (v : ULift.{u} ι →₀ ℝ) (i : ι) :
      Finsupp.mapDomain ULift.down v i = v (ULift.up i) :=
    Finsupp.mapDomain_apply_of_injective ULift.down_injective v (ULift.up i)
  have hup (v : ι →₀ ℝ) (j : ULift.{u} ι) : Finsupp.mapDomain ULift.up v j = v j.down :=
    Finsupp.mapDomain_apply_of_injective ULift.up_injective v j.down
  refine {
    toFun := fun t ↦ ⟨Finsupp.mapDomain ULift.down t.val,
      let ⟨σ', hσ', ht⟩ := mem_realization_iff.1 t.property
      mem_realization_iff.2 ⟨_, uliftFace_mem_nerve hσ',
        (uliftSimplexDown (σ' := σ') ⟨t.val, ht⟩).property⟩⟩
    invFun := fun t ↦ ⟨Finsupp.mapDomain ULift.up t.val,
      let ⟨σ, hσ, ht⟩ := mem_realization_iff.1 t.property
      mem_realization_iff.2 ⟨_, uliftFaceInv_mem_nerve hσ,
        (uliftSimplexUp.{u, v} (σ := σ) ⟨t.val, ht⟩).property⟩⟩
    left_inv := fun _ ↦ Subtype.ext (Finsupp.ext fun j ↦ by rw [hup, hdown])
    right_inv := fun _ ↦ Subtype.ext (Finsupp.ext fun i ↦ by rw [hdown, hup])
    continuous_toFun := continuous_iff_faceInclusion.2 fun σ' ↦
      ((continuous_faceInclusion (nerve U hU) ⟨_, uliftFace_mem_nerve σ'.property⟩).comp
        (continuous_uliftSimplexDown σ'.val)).congr fun y ↦ Subtype.ext
          ((faceInclusion_val _ _ _).trans (congrArg (Finsupp.mapDomain ULift.down)
            (faceInclusion_val _ _ y).symm))
    continuous_invFun := continuous_iff_faceInclusion.2 fun σ ↦
      ((continuous_faceInclusion (nerve (uliftCover U) (uliftCover_nonempty hU))
          ⟨_, uliftFaceInv_mem_nerve σ.property⟩).comp
        (continuous_uliftSimplexUp.{u, v} σ.val)).congr fun y ↦ Subtype.ext
          ((faceInclusion_val _ _ _).trans (congrArg (Finsupp.mapDomain ULift.up)
            (faceInclusion_val _ _ y).symm)) }

private lemma realizationULiftHomeomorph_val {X : Type u} {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (t : (nerve (uliftCover U) (uliftCover_nonempty hU)).Realization) :
    (realizationULiftHomeomorph U hU t).val = Finsupp.mapDomain ULift.down t.val := rfl

private lemma realizationULiftHomeomorph_symm_val {X : Type u} {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (t : (nerve U hU).Realization) :
    ((realizationULiftHomeomorph U hU).symm t).val = Finsupp.mapDomain ULift.up t.val := rfl

private def nerveHomotopyColimitULiftHomeomorph {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) :
    NerveHomotopyColimit (uliftCover U) (uliftCover_nonempty hU) ≃ₜ
      NerveHomotopyColimit U hU := by
  let eR := realizationULiftHomeomorph U hU
  have heR (t : (nerve (uliftCover U) (uliftCover_nonempty hU)).Realization) (i : ι) :
      (eR t).val i = t.val (ULift.up i) := by
    rw [realizationULiftHomeomorph_val]
    exact Finsupp.mapDomain_apply_of_injective ULift.down_injective t.val (ULift.up i)
  have heR' (t : (nerve U hU).Realization) (j : ULift.{u} ι) :
      (eR.symm t).val j = t.val j.down := by
    rw [realizationULiftHomeomorph_symm_val]
    exact Finsupp.mapDomain_apply_of_injective ULift.up_injective t.val j.down
  refine {
    toFun := fun z ↦ ⟨z.point.down, eR z.coord, fun i hi ↦ by
      rw [Finsupp.mem_support_iff, heR] at hi
      exact z.mem_of_mem_support (ULift.up i) (Finsupp.mem_support_iff.2 hi)⟩
    invFun := fun z ↦ ⟨ULift.up z.point, eR.symm z.coord, fun j hj ↦ by
      rw [Finsupp.mem_support_iff, heR'] at hj
      exact z.mem_of_mem_support j.down (Finsupp.mem_support_iff.2 hj)⟩
    left_inv := fun z ↦ NerveHomotopyColimit.ext rfl (eR.symm_apply_apply z.coord)
    right_inv := fun z ↦ NerveHomotopyColimit.ext rfl (eR.apply_symm_apply z.coord)
    continuous_toFun :=
      (NerveHomotopyColimit.continuous_iff_faceMap (uliftCover U) (uliftCover_nonempty hU)).2
        fun σ' ↦ by
          let τFace : Face (nerve U hU) := ⟨_, uliftFace_mem_nerve σ'.property⟩
          let g : ↥(⋂ j ∈ σ'.val, uliftCover U j) × StandardSimplex σ'.val →
              ↥(⋂ i ∈ τFace.val, U i) × StandardSimplex τFace.val := fun p ↦
            (⟨p.1.val.down, Set.mem_iInter₂.mpr fun i hi ↦
              let ⟨j, hj, hji⟩ := Finset.mem_map.1 hi; hji ▸ Set.mem_iInter₂.mp p.1.property j hj⟩,
              uliftSimplexDown p.2)
          have hg : Continuous g :=
            ((continuous_uliftDown.comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk
              _).prodMk ((continuous_uliftSimplexDown σ'.val).comp continuous_snd)
          exact ((NerveHomotopyColimit.continuous_faceMap U hU τFace).comp hg).congr fun p ↦
            NerveHomotopyColimit.ext
              ((NerveHomotopyColimit.faceMap_point U hU τFace (g p)).trans
                (congrArg ULift.down
                  (NerveHomotopyColimit.faceMap_point (uliftCover U)
                    (uliftCover_nonempty hU) σ' p).symm))
              (Subtype.ext (by
                change (NerveHomotopyColimit.faceMap U hU τFace (g p)).coord.val =
                  (eR (NerveHomotopyColimit.faceMap (uliftCover U)
                    (uliftCover_nonempty hU) σ' p).coord).val
                rw [NerveHomotopyColimit.faceMap_coord, faceInclusion_val,
                  realizationULiftHomeomorph_val, NerveHomotopyColimit.faceMap_coord,
                  faceInclusion_val]
                rfl))
    continuous_invFun := (NerveHomotopyColimit.continuous_iff_faceMap U hU).2 fun σ ↦ by
      let τFace : Face (nerve (uliftCover U) (uliftCover_nonempty hU)) :=
        ⟨_, uliftFaceInv_mem_nerve σ.property⟩
      let g : ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val →
          ↥(⋂ j ∈ τFace.val, uliftCover U j) × StandardSimplex τFace.val := fun p ↦
        (⟨ULift.up p.1.val, Set.mem_iInter₂.mpr fun j hj ↦
          let ⟨i, hi, hij⟩ := Finset.mem_map.1 hj; hij ▸ Set.mem_iInter₂.mp p.1.property i hi⟩,
          uliftSimplexUp.{u, v} p.2)
      have hg : Continuous g :=
        ((continuous_uliftUp.comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk
          _).prodMk ((continuous_uliftSimplexUp.{u, v} σ.val).comp continuous_snd)
      exact ((NerveHomotopyColimit.continuous_faceMap (uliftCover U)
          (uliftCover_nonempty hU) τFace).comp hg).congr fun p ↦
        NerveHomotopyColimit.ext
          ((NerveHomotopyColimit.faceMap_point (uliftCover U)
            (uliftCover_nonempty hU) τFace (g p)).trans
            (congrArg ULift.up (NerveHomotopyColimit.faceMap_point U hU σ p).symm))
          (Subtype.ext (by
            change (NerveHomotopyColimit.faceMap (uliftCover U)
              (uliftCover_nonempty hU) τFace (g p)).coord.val =
              (eR.symm (NerveHomotopyColimit.faceMap U hU σ p).coord).val
            rw [NerveHomotopyColimit.faceMap_coord, faceInclusion_val,
              realizationULiftHomeomorph_symm_val, NerveHomotopyColimit.faceMap_coord,
              faceInclusion_val]
            rfl)) }

public section

/-- **Nerve projection homotopy equivalence (projection-preserving form):** For any family
`U : ι → Set X` of nonempty subsets of `X` whose nonempty finite intersections are contractible,
the canonical projection `NerveHomotopyColimit.projRealization U hU` is the forward map of a
homotopy equivalence `NerveHomotopyColimit U hU ≃ₕ (nerve U hU).Realization`. -/
theorem exists_nerveHomotopyColimit_homotopyEquiv_projRealization
    {X : Type u} [TopologicalSpace X]
    {ι : Type v} (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    ∃ e : NerveHomotopyColimit U hU ≃ₕ (nerve U hU).Realization,
      e.toFun = NerveHomotopyColimit.projRealization U hU := by
  have hgood' : ∀ σ' : Finset (ULift.{u} ι), σ'.Nonempty →
      (⋂ j ∈ σ', uliftCover U j).Nonempty → ContractibleSpace ↥(⋂ j ∈ σ', uliftCover U j) := by
    intro σ' hσ' ⟨x', hx'⟩
    let σ : Finset ι := σ'.map Equiv.ulift.toEmbedding
    have := hgood σ hσ'.map ⟨x'.down, Set.mem_iInter₂.mpr fun i hi ↦
      let ⟨j, hj, hji⟩ := Finset.mem_map.1 hi; hji ▸ Set.mem_iInter₂.mp hx' j hj⟩
    exact (Homeomorph.ulift.subtype fun y ↦ by
      simp only [Set.mem_iInter, uliftCover, Set.mem_preimage, σ, Finset.mem_map, Equiv.ulift_apply,
        Equiv.coe_toEmbedding]
      exact ⟨fun h i ⟨j, hj, hji⟩ ↦ hji ▸ h j hj,
        fun h j hj ↦ h j.down ⟨j, hj, rfl⟩⟩).contractibleSpace_iff.2 this
  obtain ⟨eMid, heMid⟩ := nerveHomotopyColimit_homotopyEquiv_realization_sameUniv
    (uliftCover U) (uliftCover_nonempty hU) hgood'
  refine ⟨((nerveHomotopyColimitULiftHomeomorph U hU).symm.toHomotopyEquiv.trans eMid).trans
    (realizationULiftHomeomorph U hU).toHomotopyEquiv, ContinuousMap.ext fun z ↦ ?_⟩
  change realizationULiftHomeomorph U hU
      (eMid.toFun ((nerveHomotopyColimitULiftHomeomorph U hU).symm z)) =
    NerveHomotopyColimit.projRealization U hU z
  rw [heMid]
  exact (realizationULiftHomeomorph U hU).apply_symm_apply z.coord

/-- **Nerve projection homotopy equivalence (Hatcher, Prop. 4G.2, second half):** For any family
`U : ι → Set X` of nonempty subsets of `X` whose nonempty finite intersections are contractible,
`NerveHomotopyColimit U hU` is homotopy equivalent to `(nerve U hU).Realization`. -/
theorem nerveHomotopyColimit_homotopyEquiv_realization
    {X : Type u} [TopologicalSpace X]
    {ι : Type v} (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (NerveHomotopyColimit U hU ≃ₕ (nerve U hU).Realization) :=
  let ⟨e, _⟩ := exists_nerveHomotopyColimit_homotopyEquiv_projRealization U hU hgood
  ⟨e⟩

/-- **Hatcher's Homotopy Nerve Theorem (Corollary 4G.3):** If `U` is a good open cover of a
paracompact normal space `X` by nonempty open sets (every nonempty finite intersection is
contractible), then `X` is homotopy equivalent to the geometric realization of its nerve
`(nerve U hU).Realization`. -/
theorem nerveHomotopyEquiv
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]
    {ι : Type v} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) := by
  obtain ⟨e₁⟩ := nerveHomotopyColimit_homotopyEquiv_space U hopen hU hcover
  obtain ⟨e₂⟩ := nerveHomotopyColimit_homotopyEquiv_realization U hU hgood
  exact ⟨e₁.symm.trans e₂⟩

/-- **Hatcher's Homotopy Nerve Theorem for paracompact Hausdorff spaces** (via Dieudonné's theorem
that every paracompact Hausdorff space is normal). -/
theorem nerveHomotopyEquiv_of_t2
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    {ι : Type v} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) :=
  nerveHomotopyEquiv U hopen hU hcover hgood

/-- **Hatcher's Homotopy Nerve Theorem for pseudometric spaces** (via Stone's theorem that every
pseudometric space is paracompact and normal). -/
theorem nerveHomotopyEquiv_of_pseudoMetric
    {X : Type u} [PseudoMetricSpace X]
    {ι : Type v} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) :=
  nerveHomotopyEquiv U hopen hU hcover hgood

end

end MainTheorems

end AbstractSimplicialComplex

end
