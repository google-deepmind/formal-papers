module

public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

import Mathlib.Topology.Covering.AddCircle
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# Balanced-Product Fiber Bundles and Serre Fibrations

For a quotient covering map `hq : IsQuotientCoveringMap q G` (`q : E → B`) and a topological space
`X` with continuous `G`-translations (`[ContinuousConstSMul G X]`), the balanced product
`TauCeti.BalancedProduct G E X` ($E \times_G X$) projects continuously to $B$ via
`TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)` ($[e, x] \mapsto q(e)$). This module
develops the associated fiber bundle and Serre fibration structure:

1. **Open quotient map and general local-section trivializations**: openness of the diagonal-orbit
   quotient map $\nu \colon E \times X \to E \times_G X$
   (`IsQuotientCoveringMap.isOpenQuotientMap_balancedProductMk`), and for any open $U \subseteq B$
   equipped with an arbitrary continuous local section $\sigma \colon U \to E$ of $q$, the explicit
   `Bundle.Trivialization` (`IsQuotientCoveringMap.balancedProductTrivializationOfSection`) and
   homeomorphism over $U$ (`IsQuotientCoveringMap.balancedProductSectionHomeomorph`,
   $U \times X \simeq_{\mathrm{t}} \pi_{q, X}^{-1}(U)$ sending $(u, x) \mapsto [\sigma(u), x]$).
2. **Canonical point-centered charts, Serre fibration property, and fiber homeomorphisms**:
   specialization to `(hq.isLocalHomeomorph.localInverseAt e₀).source` around $q(e_0)$
   (`IsQuotientCoveringMap.balancedProductTrivialization`), local triviality around every base point
   (`IsQuotientCoveringMap.exists_balancedProductTrivialization`), cubical homotopy lifting
   (`IsQuotientCoveringMap.hasHomotopyLiftingProperty_balancedProductProj_cube`), membership in
   `TauCeti.TopCat.serreFibrations`
   (`IsQuotientCoveringMap.mem_serreFibrations_balancedProductProj`), and the fiber homeomorphism
   $X \simeq_{\mathrm{t}} \pi_{q, X}^{-1}(\{q(e_0)\})$
   (`IsQuotientCoveringMap.balancedProductFiberHomeomorph`).
3. **Nontrivial witness**: integer translation `TauCeti.intTranslationMulAction`
   ($\mathrm{Multiplicative}\,\mathbb{Z} \curvearrowright \mathbb{R} \to \mathbb{R}/\mathbb{Z}$)
   yielding a `Nontrivial` balanced-product Serre fibration over `AddCircle (1 : ℝ)`
   (`IsQuotientCoveringMap.balancedProduct_intTranslation_addCircle_witness`).

## Main declarations

- `IsQuotientCoveringMap.isOpenQuotientMap_balancedProductMk`
- `IsQuotientCoveringMap.balancedProductTrivializationOfSection`,
  `IsQuotientCoveringMap.balancedProductSectionHomeomorph`
- `IsQuotientCoveringMap.balancedProductTrivialization`,
  `IsQuotientCoveringMap.exists_balancedProductTrivialization`,
  `IsQuotientCoveringMap.hasHomotopyLiftingProperty_balancedProductProj_cube`,
  `IsQuotientCoveringMap.mem_serreFibrations_balancedProductProj`,
  `IsQuotientCoveringMap.balancedProductFiberHomeomorph`
- `TauCeti.intTranslationMulAction`, `TauCeti.isQuotientCoveringMap_intTranslation_addCircle`,
  `TauCeti.fixedPoints_intTranslation_real_eq_empty`,
  `IsQuotientCoveringMap.nontrivial_balancedProduct`,
  `IsQuotientCoveringMap.balancedProduct_intTranslation_addCircle_witness`
-/

public section

open CategoryTheory Topology
open scoped ContinuousMap

namespace IsQuotientCoveringMap

section BalancedProductBundle
variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {q : E → B} (hq : IsQuotientCoveringMap q G)
include hq

/-- For a quotient covering map `hq : IsQuotientCoveringMap q G` and a space `X` with continuous
`G`-translations, the balanced-product quotient map `E × X → E ×_G X` is an open quotient map. -/
theorem isOpenQuotientMap_balancedProductMk (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsOpenQuotientMap
      (Quotient.mk (MulAction.orbitRel G (E × X)) : E × X → TauCeti.BalancedProduct G E X) :=
  (TauCeti.BalancedProduct.isQuotientCoveringMap_mk X hq).isOpenQuotientMap

private noncomputable def sectionLift {U : Set B} (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val)
    (b : B) : q ⁻¹' {b} := by
  classical
  exact if hb : b ∈ U then ⟨σ ⟨b, hb⟩, hσ ⟨b, hb⟩⟩
  else ⟨Function.surjInv hq.surjective b, Function.surjInv_eq hq.surjective b⟩

private noncomputable def sectionCoord {U : Set B} (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val)
    (e : E) : G :=
  hq.fiberEquivGroup (hq.sectionLift σ hσ (q e)) ⟨e, rfl⟩

private lemma sectionCoord_smul_sectionLift {U : Set B} (σ : C(U, E))
    (hσ : ∀ u : U, q (σ u) = u.val) (e : E) :
    hq.sectionCoord σ hσ e • (hq.sectionLift σ hσ (q e) : E) = e :=
  hq.fiberEquivGroup_smul_self _

private lemma sectionLift_coe_of_mem {U : Set B} (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val)
    {b : B} (hb : b ∈ U) :
    (hq.sectionLift σ hσ b : E) = σ ⟨b, hb⟩ := by
  simp [sectionLift, hb]

private lemma sectionCoord_smul {U : Set B} (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val)
    (g : G) (e : E) :
    hq.sectionCoord σ hσ (g • e) = g * hq.sectionCoord σ hσ e := by
  have : IsCancelSMul G E := hq.isCancelSMul
  apply IsCancelSMul.right_cancel _ _ (hq.sectionLift σ hσ (q e) : E)
  have hbase : (hq.sectionLift σ hσ (q (g • e)) : E) = (hq.sectionLift σ hσ (q e) : E) := by
    rw [hq.map_smul]
  rw [mul_smul, hq.sectionCoord_smul_sectionLift, ← hbase, hq.sectionCoord_smul_sectionLift]

private lemma sectionCoord_eq_iff_of_mem {U : Set B} (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val)
    {e : E} (he : q e ∈ U) (g : G) :
    hq.sectionCoord σ hσ e = g ↔ g • σ ⟨q e, he⟩ = e := by
  have : IsCancelSMul G E := hq.isCancelSMul
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · subst hg
    have hlift := hq.sectionCoord_smul_sectionLift σ hσ e
    rwa [hq.sectionLift_coe_of_mem σ hσ he] at hlift
  · apply IsCancelSMul.right_cancel _ _ (σ ⟨q e, he⟩)
    rw [hg, ← hq.sectionLift_coe_of_mem σ hσ he, hq.sectionCoord_smul_sectionLift]

private lemma sectionCoord_smul_section {U : Set B} (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val)
    (g : G) (u : U) :
    hq.sectionCoord σ hσ (g • σ u) = g := by
  have hu : q (g • σ u) ∈ U := by rw [hq.map_smul, hσ]; exact u.property
  rw [hq.sectionCoord_eq_iff_of_mem σ hσ hu]
  congr 2; exact Subtype.ext ((hq.map_smul g).trans (hσ u))

private lemma eventually_sectionCoord_eq {U : Set B} (hU : IsOpen U) (σ : C(U, E))
    (hσ : ∀ u : U, q (σ u) = u.val) {e₁ : E} (he₁ : q e₁ ∈ U) :
    ∀ᶠ e' in 𝓝 e₁, hq.sectionCoord σ hσ e' = hq.sectionCoord σ hσ e₁ := by
  have : ContinuousConstSMul G E := hq.toContinuousConstSMul
  let s₁ := hq.isLocalHomeomorph.localInverseAt e₁
  let g₁ := hq.sectionCoord σ hσ e₁
  have hg₁ : g₁ • σ ⟨q e₁, he₁⟩ = e₁ := (hq.sectionCoord_eq_iff_of_mem σ hσ he₁ g₁).mp rfl
  let W : Set U := {u : U | (u : B) ∈ s₁.source ∧ g₁ • σ u ∈ s₁.target}
  have hW_open : IsOpen W :=
    (s₁.open_source.preimage continuous_subtypeVal).inter
      (s₁.open_target.preimage ((continuous_const_smul g₁).comp σ.continuous))
  have hW_b : IsOpen ((Subtype.val : U → B) '' W) := hU.isOpenMap_subtypeVal W hW_open
  have hb₁_mem : (⟨q e₁, he₁⟩ : U) ∈ W :=
    ⟨hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
      hg₁.symm ▸ hq.isLocalHomeomorph.self_mem_localInverseAt_target⟩
  have hV_open : IsOpen (s₁.target ∩ q ⁻¹' ((Subtype.val : U → B) '' W)) :=
    s₁.open_target.inter (hW_b.preimage hq.continuous)
  have he₁_V : e₁ ∈ s₁.target ∩ q ⁻¹' ((Subtype.val : U → B) '' W) :=
    ⟨hq.isLocalHomeomorph.self_mem_localInverseAt_target, ⟨⟨q e₁, he₁⟩, hb₁_mem, rfl⟩⟩
  filter_upwards [hV_open.mem_nhds he₁_V] with e' ⟨he'_tgt, u', hu', hqu'⟩
  have he'_U : q e' ∈ U := hqu' ▸ u'.property
  have hu'_eq : u' = ⟨q e', he'_U⟩ := Subtype.ext hqu'
  subst hu'_eq
  refine (hq.sectionCoord_eq_iff_of_mem σ hσ he'_U g₁).mpr ?_
  refine hq.isLocalHomeomorph.injOn_localInverseAt_target (x := e₁) hu'.2 he'_tgt ?_
  rw [hq.map_smul, hσ]

omit hq in
/-- For a free `G`-action on a nonempty `E` and a nontrivial `G`-set `X`,
`TauCeti.BalancedProduct G E X` is nontrivial. -/
theorem nontrivial_balancedProduct (X : Type*) [MulAction G X] [Nonempty E] [Nontrivial X]
    (hq : IsQuotientCoveringMap q G) :
    Nontrivial (TauCeti.BalancedProduct G E X) := by
  have : IsCancelSMul G E := hq.isCancelSMul
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hinj : Function.Injective (TauCeti.BalancedProduct.mk G e₀ : X → _) := fun x₁ x₂ h ↦ by
    obtain ⟨g, hge, rfl⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp h.symm
    rw [IsCancelSMul.eq_one_of_smul hge, one_smul]
  exact hinj.nontrivial

section WithFiber
variable (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Local trivialization of `TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)` over an
arbitrary open set `U : Set B` equipped with a continuous local section `σ : C(U, E)` of `q`. -/
noncomputable def balancedProductTrivializationOfSection {U : Set B} (hU : IsOpen U)
    (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) :
    Bundle.Trivialization X (TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)) :=
  let p := TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)
  let Φ : E × X → B × X := fun ex ↦ (q ex.1, (hq.sectionCoord σ hσ ex.1)⁻¹ • ex.2)
  have hΦ_inv : ∀ a b : E × X, MulAction.orbitRel G (E × X) a b → Φ a = Φ b := by
    rintro ⟨e₁, x₁⟩ ⟨e₂, x₂⟩ ⟨g, hg⟩; dsimp at hg; injection hg with he hx; subst he hx
    dsimp [Φ]; rw [hq.map_smul, hq.sectionCoord_smul, mul_inv_rev, mul_smul, inv_smul_smul]
  { toFun := Quotient.lift Φ hΦ_inv
    invFun := fun bx ↦ TauCeti.BalancedProduct.mk G (hq.sectionLift σ hσ bx.1 : E) bx.2
    source := p ⁻¹' U, target := U ×ˢ Set.univ
    map_source' := by
      rintro z hz; induction z using Quotient.inductionOn with | h ex =>
      rcases ex with ⟨e, x⟩
      change TauCeti.BalancedProduct.proj X _ (TauCeti.BalancedProduct.mk G e x) ∈ U at hz
      rw [TauCeti.BalancedProduct.proj_mk] at hz; exact ⟨hz, trivial⟩
    map_target' := by
      rintro ⟨b, x⟩ ⟨hb, -⟩; simp only [p, Set.mem_preimage, TauCeti.BalancedProduct.proj_mk]
      rw [hq.sectionLift_coe_of_mem σ hσ hb, hσ]; exact hb
    left_inv' := by
      rintro z _; induction z using Quotient.inductionOn with | h ex =>
      rcases ex with ⟨e, x⟩
      change TauCeti.BalancedProduct.mk G (hq.sectionLift σ hσ (q e) : E)
        ((hq.sectionCoord σ hσ e)⁻¹ • x) = TauCeti.BalancedProduct.mk G e x
      rw [← TauCeti.BalancedProduct.mk_smul_left, hq.sectionCoord_smul_sectionLift]
    right_inv' := by
      rintro ⟨b, x⟩ ⟨hb, -⟩
      change (q (hq.sectionLift σ hσ b : E),
        (hq.sectionCoord σ hσ (hq.sectionLift σ hσ b : E))⁻¹ • x) = (b, x)
      rw [hq.sectionLift_coe_of_mem σ hσ hb, hσ]
      have hc1 : hq.sectionCoord σ hσ (σ ⟨b, hb⟩) = 1 := by
        simpa using hq.sectionCoord_smul_section σ hσ 1 ⟨b, hb⟩
      rw [hc1, inv_one, one_smul]
    open_source := hU.preimage (TauCeti.BalancedProduct.continuous_proj X _ hq.continuous)
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := by
      have hp_cont : Continuous p := TauCeti.BalancedProduct.continuous_proj X _ hq.continuous
      have hΦ_cont : ContinuousOn Φ ((fun ex : E × X ↦ q ex.1) ⁻¹' U) := by
        rintro ⟨e, x⟩ (hex : q e ∈ U)
        let g₀ := hq.sectionCoord σ hσ e
        have hcont_loc : ContinuousAt (fun ex : E × X ↦ (q ex.1, g₀⁻¹ • ex.2)) (e, x) :=
          (hq.continuous.comp continuous_fst).continuousAt.prodMk
            ((continuous_const_smul g₀⁻¹).comp continuous_snd).continuousAt
        have hev : ∀ᶠ ex : E × X in 𝓝 (e, x), hq.sectionCoord σ hσ ex.1 = g₀ :=
          continuous_fst.continuousAt.eventually (hq.eventually_sectionCoord_eq hU σ hσ hex)
        refine (hcont_loc.congr (hev.mono fun ⟨e', x'⟩ hc ↦ ?_)).continuousWithinAt
        dsimp [Φ]; rw [hc]
      rw [continuousOn_open_iff (hU.preimage hp_cont)]; intro W hW
      rw [← (hq.isOpenQuotientMap_balancedProductMk X).isQuotientMap.isOpen_preimage]
      have hpre : Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹'
          (p ⁻¹' U ∩ Quotient.lift Φ hΦ_inv ⁻¹' W) =
          ((fun ex : E × X ↦ q ex.1) ⁻¹' U) ∩ Φ ⁻¹' W := by
        ext ⟨e, x⟩; simp [p, TauCeti.BalancedProduct.proj_mk]
      rw [hpre]
      exact hΦ_cont.isOpen_inter_preimage
        (hU.preimage (hq.continuous.comp continuous_fst)) hW
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      let f_sub : ↥(U ×ˢ (Set.univ : Set X)) → TauCeti.BalancedProduct G E X := fun bx ↦
        TauCeti.BalancedProduct.mk G (σ ⟨bx.val.1, bx.property.1⟩) bx.val.2
      have h_fst : Continuous (fun bx : ↥(U ×ˢ (Set.univ : Set X)) ↦ (⟨bx.val.1,
        bx.property.1⟩ : U)) :=
        Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) fun bx ↦ bx.property.1
      have hf_cont : Continuous f_sub :=
        continuous_quot_mk.comp
          ((σ.continuous.comp h_fst).prodMk (continuous_snd.comp continuous_subtypeVal))
      refine hf_cont.congr fun bx ↦ ?_
      rcases bx with ⟨⟨b, x⟩, hb, -⟩
      dsimp [f_sub]; rw [hq.sectionLift_coe_of_mem σ hσ hb]
    baseSet := U, open_baseSet := hU, source_eq := rfl, target_eq := rfl
    proj_toFun := by
      rintro z -; induction z using Quotient.inductionOn with | h ex =>
      exact (TauCeti.BalancedProduct.proj_mk X _ ex.1 ex.2).symm }

/-- The base set of `IsQuotientCoveringMap.balancedProductTrivializationOfSection` is `U`. -/
@[simp, grind =] theorem balancedProductTrivializationOfSection_baseSet {U : Set B} (hU : IsOpen U)
    (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) :
    (hq.balancedProductTrivializationOfSection X hU σ hσ).baseSet = U := by rfl

/-- Evaluating `IsQuotientCoveringMap.balancedProductTrivializationOfSection` on a point
`[σ u, x]` along the section `σ` returns `(u, x)`. -/
@[simp, grind =] theorem balancedProductTrivializationOfSection_apply_section {U : Set B}
    (hU : IsOpen U) (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) (u : U) (x : X) :
    hq.balancedProductTrivializationOfSection X hU σ hσ
      (TauCeti.BalancedProduct.mk G (σ u) x) = (u.val, x) := by
  change (q (σ u), (hq.sectionCoord σ hσ (σ u))⁻¹ • x) = (u.val, x)
  have hc1 : hq.sectionCoord σ hσ (σ u) = 1 := by
    simpa using hq.sectionCoord_smul_section σ hσ 1 u
  rw [hσ u, hc1, inv_one, one_smul]

/-- For `b ∈ U`, the inverse of `IsQuotientCoveringMap.balancedProductTrivializationOfSection`
sends `(b, x)` to `[σ ⟨b, hb⟩, x]`. -/
@[simp, grind =] theorem balancedProductTrivializationOfSection_symm_apply {U : Set B}
    (hU : IsOpen U) (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) {b : B} (hb : b ∈ U) (x : X) :
    (hq.balancedProductTrivializationOfSection X hU σ hσ).toOpenPartialHomeomorph.symm (b, x) =
      TauCeti.BalancedProduct.mk G (σ ⟨b, hb⟩) x := by
  change TauCeti.BalancedProduct.mk G (hq.sectionLift σ hσ b : E) x = _
  rw [hq.sectionLift_coe_of_mem σ hσ hb]

/-- Homeomorphism `U × X ≃ₜ π_{q, X}⁻¹(U)` over an open set `U : Set B` induced by a continuous
local section `σ : C(U, E)` of `q`, sending `(u, x) ↦ ⟨[σ u, x], ...⟩`. -/
noncomputable def balancedProductSectionHomeomorph {U : Set B} (hU : IsOpen U)
    (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) :
    U × X ≃ₜ TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) ⁻¹' U :=
  let t := hq.balancedProductTrivializationOfSection X hU σ hσ
  have hp : ∀ u : U, ∀ x : X,
      TauCeti.BalancedProduct.mk G (σ u) x ∈
        TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) ⁻¹' U := fun u x ↦ by
    change TauCeti.BalancedProduct.proj X _ (TauCeti.BalancedProduct.mk G (σ u) x) ∈ U
    rw [TauCeti.BalancedProduct.proj_mk, hσ]; exact u.property
  { toFun := fun ux ↦ ⟨TauCeti.BalancedProduct.mk G (σ ux.1) ux.2, hp ux.1 ux.2⟩
    invFun := fun z ↦ (⟨TauCeti.BalancedProduct.proj X _ z.val, z.property⟩, (t z.val).2)
    left_inv := fun ⟨u, x⟩ ↦ Prod.ext
      (Subtype.ext ((TauCeti.BalancedProduct.proj_mk X _ (σ u) x).trans (hσ u)))
      (congrArg Prod.snd
        (hq.balancedProductTrivializationOfSection_apply_section X hU σ hσ u x) :
          (t (TauCeti.BalancedProduct.mk G (σ u) x)).2 = x)
    right_inv := fun z ↦ Subtype.ext <| by
      have hz_mem : z.val ∈ t.source := t.mem_source.mpr z.property
      calc TauCeti.BalancedProduct.mk G (σ ⟨TauCeti.BalancedProduct.proj X _ z.val,
        z.property⟩) (t z.val).2
        _ = t.toOpenPartialHomeomorph.symm (TauCeti.BalancedProduct.proj X _ z.val, (t z.val).2) :=
            (hq.balancedProductTrivializationOfSection_symm_apply X hU σ hσ z.property
              (t z.val).2).symm
        _ = z.val := t.symm_apply_mk_proj hz_mem
    continuous_toFun := Continuous.subtype_mk
      (continuous_quot_mk.comp ((σ.continuous.comp continuous_fst).prodMk continuous_snd)) _
    continuous_invFun :=
      (Continuous.subtype_mk
        ((TauCeti.BalancedProduct.continuous_proj X _ hq.continuous).comp continuous_subtypeVal)
        fun z ↦ z.property).prodMk
        (continuous_snd.comp (t.toOpenPartialHomeomorph.continuousOn.comp_continuous
          continuous_subtypeVal fun z ↦ t.mem_source.mpr z.property)) }

/-- Defining formula for the underlying balanced-product point of
`IsQuotientCoveringMap.balancedProductSectionHomeomorph`. -/
lemma balancedProductSectionHomeomorph_def {U : Set B} (hU : IsOpen U) (σ : C(U, E))
    (hσ : ∀ u : U, q (σ u) = u.val) (u : U) (x : X) :
    (hq.balancedProductSectionHomeomorph X hU σ hσ (u, x) : TauCeti.BalancedProduct G E X) =
      TauCeti.BalancedProduct.mk G (σ u) x := by rfl

/-- Coercing `IsQuotientCoveringMap.balancedProductSectionHomeomorph` at `(u, x)` to
`TauCeti.BalancedProduct G E X` yields `[σ u, x]`. -/
@[simp, grind =] theorem balancedProductSectionHomeomorph_apply_coe {U : Set B} (hU : IsOpen U)
    (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) (u : U) (x : X) :
    (hq.balancedProductSectionHomeomorph X hU σ hσ (u, x) : TauCeti.BalancedProduct G E X) =
      TauCeti.BalancedProduct.mk G (σ u) x := by rfl

/-- `IsQuotientCoveringMap.balancedProductSectionHomeomorph` commutes with projection onto `B`. -/
@[simp, grind =] theorem balancedProductSectionHomeomorph_proj {U : Set B} (hU : IsOpen U)
    (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) (ux : U × X) :
    TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)
      (hq.balancedProductSectionHomeomorph X hU σ hσ ux) = ux.1.val :=
  (TauCeti.BalancedProduct.proj_mk X _ (σ ux.1) ux.2).trans (hσ ux.1)

/-- The inverse of `IsQuotientCoveringMap.balancedProductSectionHomeomorph` sends `[σ u, x]` back
to `(u, x)`. -/
@[simp, grind =] theorem balancedProductSectionHomeomorph_symm_mk {U : Set B} (hU : IsOpen U)
    (σ : C(U, E)) (hσ : ∀ u : U, q (σ u) = u.val) (u : U) (x : X) :
    (hq.balancedProductSectionHomeomorph X hU σ hσ).symm
      ⟨TauCeti.BalancedProduct.mk G (σ u) x,
        by change TauCeti.BalancedProduct.proj X _ _ ∈ U
           rw [TauCeti.BalancedProduct.proj_mk, hσ]; exact u.property⟩ = (u, x) :=
  (hq.balancedProductSectionHomeomorph X hU σ hσ).symm_apply_eq.mpr (Subtype.ext rfl)

/-- Explicit local trivialization of `TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)`
over `(hq.isLocalHomeomorph.localInverseAt e₀).source` around `q e₀`, with fiber `X`. -/
noncomputable def balancedProductTrivialization (e₀ : E) :
    Bundle.Trivialization X (TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)) :=
  let s := hq.isLocalHomeomorph.localInverseAt e₀
  let t₀ := hq.balancedProductTrivializationOfSection X s.open_source
    ⟨fun u ↦ s u.val, s.continuousOn.comp_continuous continuous_subtypeVal Subtype.prop⟩
    (fun u ↦ hq.isLocalHomeomorph.apply_localInverseAt_of_mem u.property)
  { toFun := t₀
    invFun := fun bx ↦ TauCeti.BalancedProduct.mk G (s bx.1) bx.2
    source := t₀.source
    target := t₀.target
    map_source' := t₀.map_source'
    map_target' := fun ⟨b, x⟩ ⟨hb, _⟩ ↦ by
      simp only [t₀, balancedProductTrivializationOfSection, Set.mem_preimage,
        TauCeti.BalancedProduct.proj_mk]
      rwa [hq.isLocalHomeomorph.apply_localInverseAt_of_mem hb]
    left_inv' := fun z hz ↦ by
      have hz' : TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) z ∈ s.source := hz
      have hsymm := hq.balancedProductTrivializationOfSection_symm_apply X s.open_source
        ⟨fun u ↦ s u.val, s.continuousOn.comp_continuous continuous_subtypeVal Subtype.prop⟩
        (fun u ↦ hq.isLocalHomeomorph.apply_localInverseAt_of_mem u.property) hz' (t₀ z).2
      dsimp at hsymm
      calc TauCeti.BalancedProduct.mk G (s (t₀ z).1) (t₀ z).2
        _ = TauCeti.BalancedProduct.mk G
              (s (TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) z)) (t₀ z).2 := by
            rw [t₀.coe_fst hz]
        _ = t₀.toOpenPartialHomeomorph.symm
              (TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) z, (t₀ z).2) := hsymm.symm
        _ = z := t₀.symm_apply_mk_proj hz
    right_inv' := fun ⟨b, x⟩ ⟨hb, _⟩ ↦ by
      have hsymm := hq.balancedProductTrivializationOfSection_symm_apply X s.open_source
        ⟨fun u ↦ s u.val, s.continuousOn.comp_continuous continuous_subtypeVal Subtype.prop⟩
        (fun u ↦ hq.isLocalHomeomorph.apply_localInverseAt_of_mem u.property) hb x
      dsimp at hsymm
      rw [← hsymm]
      exact t₀.apply_symm_apply' hb
    open_source := t₀.open_source
    open_target := t₀.open_target
    continuousOn_toFun := t₀.continuousOn_toFun
    continuousOn_invFun := continuous_quot_mk.comp_continuousOn
      ((s.continuousOn.comp continuousOn_fst fun (_ : B × X) hx ↦
        (Set.mem_prod.mp hx).1).prodMk continuousOn_snd)
    baseSet := s.source
    open_baseSet := s.open_source
    source_eq := rfl
    target_eq := rfl
    proj_toFun := t₀.proj_toFun }

/-- The base set of `IsQuotientCoveringMap.balancedProductTrivialization` around `e₀` is the
source of the local inverse of `q` at `e₀`. -/
@[simp, grind =] theorem balancedProductTrivialization_baseSet (e₀ : E) :
    (hq.balancedProductTrivialization X e₀).baseSet =
      (hq.isLocalHomeomorph.localInverseAt e₀).source := by rfl

/-- `q e₀` lies in the base set of `hq.balancedProductTrivialization X e₀`. -/
theorem mem_balancedProductTrivialization_baseSet_self (e₀ : E) :
    q e₀ ∈ (hq.balancedProductTrivialization X e₀).baseSet :=
  hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source

/-- Evaluating `IsQuotientCoveringMap.balancedProductTrivialization` on `[e₀, x]` yields
`(q e₀, x)`. -/
@[simp, grind =] theorem balancedProductTrivialization_apply_self (e₀ : E) (x : X) :
    hq.balancedProductTrivialization X e₀ (TauCeti.BalancedProduct.mk G e₀ x) = (q e₀, x) := by
  let s := hq.isLocalHomeomorph.localInverseAt e₀
  let σ : C(s.source, E) :=
    ⟨fun u ↦ s u.val, s.continuousOn.comp_continuous continuous_subtypeVal Subtype.prop⟩
  have hσ : ∀ u : s.source, q (σ u) = u.val :=
    fun u ↦ hq.isLocalHomeomorph.apply_localInverseAt_of_mem u.property
  have hmem : q e₀ ∈ s.source := hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have he₀ : σ ⟨q e₀, hmem⟩ = e₀ := hq.isLocalHomeomorph.localInverseAt_apply_self
  change hq.balancedProductTrivializationOfSection X s.open_source σ hσ
    (TauCeti.BalancedProduct.mk G e₀ x) = (q e₀, x)
  conv_lhs => rw [← he₀]
  exact hq.balancedProductTrivializationOfSection_apply_section X s.open_source σ hσ ⟨q e₀, hmem⟩ x

/-- The inverse of `IsQuotientCoveringMap.balancedProductTrivialization` at `(b, x)` applies the
local inverse of `q` at `e₀` to `b`. -/
@[simp, grind =] theorem balancedProductTrivialization_symm_apply (e₀ : E) (b : B) (x : X) :
    (hq.balancedProductTrivialization X e₀).toOpenPartialHomeomorph.symm (b, x) =
      TauCeti.BalancedProduct.mk G (hq.isLocalHomeomorph.localInverseAt e₀ b) x := by rfl

/-- The inverse of `IsQuotientCoveringMap.balancedProductTrivialization` at `(q e₀, x)` returns
`[e₀, x]`. -/
@[grind =] theorem balancedProductTrivialization_symm_apply_self (e₀ : E) (x : X) :
    (hq.balancedProductTrivialization X e₀).toOpenPartialHomeomorph.symm (q e₀, x) =
      TauCeti.BalancedProduct.mk G e₀ x := by
  rw [hq.balancedProductTrivialization_symm_apply, hq.isLocalHomeomorph.localInverseAt_apply_self]

/-- Every point `b : B` lies in the base set of a local trivialization of `E ×_G X → B`. -/
theorem exists_balancedProductTrivialization (b : B) :
    ∃ t : Bundle.Trivialization X (TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)),
      b ∈ t.baseSet :=
  let ⟨e₀, he₀⟩ := hq.surjective b
  ⟨hq.balancedProductTrivialization X e₀,
    he₀ ▸ hq.mem_balancedProductTrivialization_baseSet_self X e₀⟩

/-- `E ×_G X → B` satisfies the homotopy lifting property with respect to every cube `κ → I`. -/
theorem hasHomotopyLiftingProperty_balancedProductProj_cube (κ : Type*) [Finite κ] :
    TauCeti.HasHomotopyLiftingProperty
      (TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g)) (κ → unitInterval) :=
  TauCeti.hasHomotopyLiftingProperty_cube_of_exists_trivialization
    (hq.exists_balancedProductTrivialization X) κ

/-- Canonical homeomorphism `X ≃ₜ (E ×_G X)_{q e₀}` onto the fiber over `q e₀`. -/
noncomputable def balancedProductFiberHomeomorph (e₀ : E) :
    X ≃ₜ TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) ⁻¹' {q e₀} where
  toFun x := ⟨TauCeti.BalancedProduct.mk G e₀ x, TauCeti.BalancedProduct.proj_mk X _ e₀ x⟩
  invFun z := (hq.balancedProductTrivialization X e₀ z.val).2
  left_inv x := by simp
  right_inv z := by
    apply Subtype.ext; let t := hq.balancedProductTrivialization X e₀
    have hz_eq : TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) z.val = q e₀ := z.property
    have hz_mem : z.val ∈ t.source :=
      t.mem_source.mpr (hz_eq.symm ▸ hq.mem_balancedProductTrivialization_baseSet_self X e₀)
    have hpair : (q e₀, (t z.val).2) = t z.val := Prod.ext ((t.coe_fst hz_mem).trans hz_eq).symm rfl
    calc TauCeti.BalancedProduct.mk G e₀ (t z.val).2
      _ = t.toOpenPartialHomeomorph.symm (q e₀, (t z.val).2) :=
          (hq.balancedProductTrivialization_symm_apply_self X e₀ (t z.val).2).symm
      _ = t.toOpenPartialHomeomorph.symm (t z.val) := by rw [hpair]
      _ = z.val := t.toOpenPartialHomeomorph.left_inv hz_mem
  continuous_toFun :=
    Continuous.subtype_mk (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)) _
  continuous_invFun := by
    let t := hq.balancedProductTrivialization X e₀
    have hmem : ∀ z : TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) ⁻¹' {q e₀},
        (z : TauCeti.BalancedProduct G E X) ∈ t.source := fun z ↦ t.mem_source.mpr <| by
      have hz_eq : TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) z.val = q e₀ :=
        z.property
      exact hz_eq.symm ▸ hq.mem_balancedProductTrivialization_baseSet_self X e₀
    have hcomp : Continuous
        (fun z : TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g) ⁻¹' {q e₀} ↦ t z.val) :=
      t.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtypeVal hmem
    exact continuous_snd.comp hcomp

/-- Defining formula for the underlying balanced-product point of
`IsQuotientCoveringMap.balancedProductFiberHomeomorph`. -/
lemma balancedProductFiberHomeomorph_def (e₀ : E) (x : X) :
    (hq.balancedProductFiberHomeomorph X e₀ x : TauCeti.BalancedProduct G E X) =
      TauCeti.BalancedProduct.mk G e₀ x := by rfl

/-- Coercing `IsQuotientCoveringMap.balancedProductFiberHomeomorph` at `x` to
`TauCeti.BalancedProduct G E X` yields `[e₀, x]`. -/
@[simp, grind =] theorem balancedProductFiberHomeomorph_apply_coe (e₀ : E) (x : X) :
    (hq.balancedProductFiberHomeomorph X e₀ x : TauCeti.BalancedProduct G E X) =
      TauCeti.BalancedProduct.mk G e₀ x := by rfl

/-- The inverse of `IsQuotientCoveringMap.balancedProductFiberHomeomorph` sends `[e₀, x]` back to
`x`. -/
@[simp, grind =] theorem balancedProductFiberHomeomorph_symm_mk (e₀ : E) (x : X) :
    (hq.balancedProductFiberHomeomorph X e₀).symm
      ⟨TauCeti.BalancedProduct.mk G e₀ x, TauCeti.BalancedProduct.proj_mk X _ e₀ x⟩ = x :=
  (hq.balancedProductFiberHomeomorph X e₀).symm_apply_eq.mpr (Subtype.ext rfl)

end WithFiber
end BalancedProductBundle

section BalancedProductSerreFibration
universe u
/-- In `TopCat.{u}`, `E ×_G X → B` over `hq : IsQuotientCoveringMap q G` is a Serre fibration. -/
theorem mem_serreFibrations_balancedProductProj {G E B : Type u} (X : Type u)
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] [Group G]
    [MulAction G E] [MulAction G X] [ContinuousConstSMul G X] {q : E → B}
    (hq : IsQuotientCoveringMap q G) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨TauCeti.BalancedProduct.proj X (fun g _ ↦ hq.map_smul g),
        TauCeti.BalancedProduct.continuous_proj X _ hq.continuous⟩ :
          TopCat.of (TauCeti.BalancedProduct G E X) ⟶ TopCat.of B) :=
  TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
    (hq.exists_balancedProductTrivialization X)
end BalancedProductSerreFibration

end IsQuotientCoveringMap

namespace TauCeti
noncomputable section

/-- Every Serre fibration in `TopCat.{u}` with contractible fibers is a weak homotopy
equivalence. -/
theorem TopCat.isWeakHomotopyEquivalence_of_contractible_fiber.{u} {E B : _root_.TopCat.{u}}
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (hfib : ∀ b : B, ContractibleSpace (p.fiber b)) : p.hom.IsWeakHomotopyEquivalence := by
  let sq : CommSq p p (𝟙 B) (𝟙 B) := ⟨rfl⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq hp (MorphismProperty.id_mem _ B) sq
    ContinuousMap.IsWeakHomotopyEquivalence.id fun b ↦ ?_
  have : ContractibleSpace (p.fiber b) := hfib b
  have : Unique ↥((𝟙 B) ⁻¹' {(𝟙 B) b}) :=
    { default := ⟨b, rfl⟩, uniq := fun ⟨_, hb'⟩ ↦ Subtype.ext hb' }
  have : ContractibleSpace ↥(_root_.TopCat.Hom.fiber (𝟙 B) ((𝟙 B) b)) := inferInstance
  exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _

/-- Under `u • r = (u : ℤ) • r` on `ℝ`, `0` is `ℤˣ`-fixed while `1` is moved by `-1`. -/
theorem zero_mem_and_one_notMem_fixedPoints_intUnits_real :
    (0 : ℝ) ∈ MulAction.fixedPoints ℤˣ ℝ ∧ (1 : ℝ) ∉ MulAction.fixedPoints ℤˣ ℝ := by
  refine ⟨fun _ ↦ by simp, fun h1 ↦ ?_⟩
  have hneg := h1 (-1 : ℤˣ)
  rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at hneg; linarith


/-- Left action of `Multiplicative ℤ` on `ℝ` by integer translation:
`g • r = ((Multiplicative.toAdd g : ℤ) : ℝ) + r`. -/
@[instance_reducible] def intTranslationMulAction : MulAction (Multiplicative ℤ) ℝ where
  smul g r := ((Multiplicative.toAdd g : ℤ) : ℝ) + r
  one_smul r := by change ((0 : ℤ) : ℝ) + r = r; simp
  mul_smul g₁ g₂ r := by
    change (((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ : ℤ) : ℝ)) + r =
      ((Multiplicative.toAdd g₁ : ℤ) : ℝ) + (((Multiplicative.toAdd g₂ : ℤ) : ℝ) + r)
    push_cast; ring

/-- Explicit formula for scalar multiplication under `TauCeti.intTranslationMulAction`. -/
lemma intTranslationMulAction_smul (g : Multiplicative ℤ) (r : ℝ) :
    @SMul.smul (Multiplicative ℤ) ℝ intTranslationMulAction.toSMul g r =
      ((Multiplicative.toAdd g : ℤ) : ℝ) + r := by rfl

section IntTranslationScope
attribute [local instance] intTranslationMulAction

/-- Integer translations on `ℝ` are continuous. -/
scoped instance instContinuousConstSMulIntTranslation :
    ContinuousConstSMul (Multiplicative ℤ) ℝ :=
  ⟨fun _ ↦ continuous_const.add continuous_id⟩

/-- `(↑) : ℝ → AddCircle (1 : ℝ)` is a quotient covering map for `intTranslationMulAction`. -/
theorem isQuotientCoveringMap_intTranslation_addCircle :
    IsQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) (Multiplicative ℤ) := by
  have hcov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _
  refine { toIsQuotientMap := hcov.toIsQuotientMap
           continuous_const_smul := instContinuousConstSMulIntTranslation.continuous_const_smul
           apply_eq_iff_mem_orbit := fun {r₁ r₂} ↦ ?_, disjoint := fun r ↦ ?_ }
  · rw [hcov.apply_eq_iff_mem_orbit]; constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (Multiplicative.toAdd (α := AddSubgroup.zmultiples (1 : ℝ)) g).property
      refine ⟨Multiplicative.ofAdd n, ?_⟩
      change (n : ℝ) + r₂ = ((Multiplicative.toAdd (α := AddSubgroup.zmultiples (1 : ℝ)) g :
        AddSubgroup.zmultiples (1 : ℝ)) : ℝ) + r₂
      rw [← hn]; simp
    · rintro ⟨g, rfl⟩; let k : ℤ := Multiplicative.toAdd (α := ℤ) g
      refine ⟨Multiplicative.ofAdd ⟨k • (1 : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
      change (k • (1 : ℝ)) + r₂ = (k : ℝ) + r₂; simp
  · obtain ⟨U, hU, hdisj⟩ := hcov.disjoint r; refine ⟨U, hU, fun g hg ↦ ?_⟩
    let k : ℤ := Multiplicative.toAdd (α := ℤ) g
    let g' : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) :=
      Multiplicative.ofAdd ⟨k • (1 : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩
    have heq : (fun x : ℝ ↦ g • x) = (fun x : ℝ ↦ g' • x) := by
      funext x; change (k : ℝ) + x = (k • (1 : ℝ)) + x; simp
    rw [heq] at hg
    have h0 : (k : ℝ) = 0 := by
      simpa [g', k] using congrArg (fun z : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) ↦
        ((Multiplicative.toAdd (α := AddSubgroup.zmultiples (1 : ℝ)) z :
          AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) (hdisj g' hg)
    exact Multiplicative.toAdd.injective (Int.cast_eq_zero.mp h0)

/-- Free integer translation of `Multiplicative ℤ` on `ℝ` has empty fixed-point set. -/
theorem fixedPoints_intTranslation_real_eq_empty :
    MulAction.fixedPoints (Multiplicative ℤ) ℝ = ∅ := by
  ext r; simp only [Set.mem_empty_iff_false, iff_false]; intro hr
  have h1 : ((1 : ℤ) : ℝ) + r = r := hr (Multiplicative.ofAdd (1 : ℤ)); norm_num at h1

end IntTranslationScope
end
end TauCeti

namespace IsQuotientCoveringMap
section Witness
attribute [local instance] TauCeti.intTranslationMulAction
open scoped TauCeti

/-- **Nontrivial witness for balanced-product bundles and Serre fibrations**: for the free integer
translation quotient covering map `ℝ → AddCircle (1 : ℝ)` under `Multiplicative ℤ` and nontrivial
fiber `ℝ`, the balanced product `ℝ ×_{Multiplicative ℤ} ℝ` is `Nontrivial`, its quotient map from
`ℝ × ℝ` is an open quotient map, and its bundle projection to `AddCircle (1 : ℝ)` is a Serre
fibration in `TopCat`. -/
theorem balancedProduct_intTranslation_addCircle_witness :
    Nontrivial (TauCeti.BalancedProduct (Multiplicative ℤ) ℝ ℝ) ∧
      IsOpenQuotientMap
        (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (ℝ × ℝ)) :
          ℝ × ℝ → TauCeti.BalancedProduct (Multiplicative ℤ) ℝ ℝ) ∧
      TauCeti.TopCat.serreFibrations
        (TopCat.ofHom
          ⟨TauCeti.BalancedProduct.proj ℝ
              (fun g _ ↦ TauCeti.isQuotientCoveringMap_intTranslation_addCircle.map_smul g),
            TauCeti.BalancedProduct.continuous_proj ℝ _
              TauCeti.isQuotientCoveringMap_intTranslation_addCircle.continuous⟩ :
          TopCat.of (TauCeti.BalancedProduct (Multiplicative ℤ) ℝ ℝ) ⟶
            TopCat.of (AddCircle (1 : ℝ))) :=
  ⟨TauCeti.isQuotientCoveringMap_intTranslation_addCircle.nontrivial_balancedProduct ℝ,
    TauCeti.isQuotientCoveringMap_intTranslation_addCircle.isOpenQuotientMap_balancedProductMk ℝ,
    TauCeti.isQuotientCoveringMap_intTranslation_addCircle.mem_serreFibrations_balancedProductProj
      ℝ⟩

end Witness
end IsQuotientCoveringMap
