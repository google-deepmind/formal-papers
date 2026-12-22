module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Euclidean Brouwer Degree on Open Domains of Finite-Dimensional Real Normed Spaces

This module defines the universe-polymorphic integer Brouwer degree `TauCeti.brouwerDegree f Ω p`
for maps `f : E → E` on open subsets `Ω ⊆ E` of an arbitrary finite-dimensional real normed space
`E` via `TauCeti.HomologicalOrientation.localDegree` on
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` and establishes fundamental-class pushforward along
open embeddings, nonlinear homeomorphism and continuous-linear-equivalence conjugation invariance,
fiber compactness, Kronecker existence, normalization, translation invariance, domain excision,
ball stabilization, homotopy and Rouché invariance, the regular-value Jacobian determinant sign
formula, and planar benchmarks on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `TauCeti.isCompact_preimage_of_isOpenEmbedding_subset_range`,
  `TauCeti.localHomologyMap_fundamentalClassOn_comap`,
  `TauCeti.localDegree_comap_homeomorph`, `TauCeti.openDegreeWith`,
  `TauCeti.openDegreeWith_def`, `TauCeti.openDegreeWith_eq`,
  `TauCeti.openDegreeWith_conj_homeomorph`.
- `TauCeti.brouwerDegree`, `TauCeti.brouwerDegree_def`,
  `TauCeti.brouwerDegree_euclideanSpace_eq_localDegree`, `TauCeti.brouwerDegree_empty`,
  `TauCeti.brouwerDegree_of_not_isOpen`, `TauCeti.brouwerDegree_of_not_continuousOn`,
  `TauCeti.brouwerDegree_of_not_isCompact_preimage`, `TauCeti.brouwerDegree_congr_on`,
  `TauCeti.brouwerDegree_conj_homeomorph`,
  `TauCeti.brouwerDegree_conj_continuousLinearEquiv`.
- `TauCeti.zeros_eq_closure_zeros_of_notMem_image_frontier`,
  `TauCeti.isCompact_zeros_of_notMem_image_frontier`,
  `TauCeti.isCompact_subtype_zeros_of_notMem_image_frontier`,
  `TauCeti.brouwerDegree_eq_zero_of_forall_ne`,
  `TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero`,
  `TauCeti.isOpen_and_continuousOn_and_exists_of_brouwerDegree_ne_zero`.
- `TauCeti.brouwerDegree_id_of_mem`, `TauCeti.brouwerDegree_id_of_notMem`,
  `TauCeti.brouwerDegree_id_of_notMem_closure`, `TauCeti.brouwerDegree_sub_const`,
  `TauCeti.brouwerDegree_id_sub_const`.
- `TauCeti.brouwerDegree_subset_of_zeros_subset`, `TauCeti.brouwerDegree_ball_eq_of_le`,
  `TauCeti.tendsto_brouwerDegree_ball_atTop`, `TauCeti.limUnder_brouwerDegree_ball_eq`.
- `TauCeti.brouwerDegree_eq_of_homotopyOn`, `TauCeti.brouwerDegree_eq_of_segment_ne`,
  `TauCeti.brouwerDegree_eq_of_norm_sub_lt`, `TauCeti.brouwerDegree_sub_eq_one_of_norm_lt`.
- `TauCeti.finite_zeros_of_hasFDerivAt`, `TauCeti.brouwerDegree_eq_sum_sign_det`,
  `TauCeti.brouwerDegree_eq_sign_det_of_unique`, `TauCeti.brouwerDegree_neg_ball_fin_two`,
  `TauCeti.brouwerDegree_planarReflection_ball`.

## References

* Kaizhe Chen, Heng Zhang, *Existence results for Tzitzéica equation via topological degree
  method on graphs*, arXiv:2505.19704 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open CategoryTheory Filter Metric Module Set TopologicalSpace Topology

namespace TauCeti

/-! ### Local-homology helpers on `Type 0` manifolds and Euclidean spaces -/

section TypeZeroHelpers

/-- Bundled continuous map obtained by restricting `g : X → Y` to an open subset `U : Opens X`. -/
private abbrev opensRestrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Opens X) {g : X → Y} (hg : ContinuousOn g U) : C(U, Y) :=
  ⟨fun x ↦ g x.val, hg.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩

private lemma continuousOn_conj_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : X ≃ₜ Y) {Ω : Set X} {f : X → X} (hf : ContinuousOn f Ω) :
    ContinuousOn (ψ ∘ f ∘ ψ.symm) (ψ '' Ω) :=
  ψ.continuous.comp_continuousOn <| hf.comp ψ.symm.continuous.continuousOn fun _ h ↦ by
    rcases h with ⟨x, hx, hxy⟩
    rwa [← hxy, ψ.symm_apply_apply]

private lemma continuousOn_conj_cle {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) {Ω : Set E} {f : E → E}
    (hf : ContinuousOn f Ω) :
    ContinuousOn (Φ ∘ f ∘ Φ.symm) (Φ '' Ω) :=
  Φ.continuous.comp_continuousOn <| hf.comp Φ.symm.continuous.continuousOn fun _ h ↦ by
    rcases h with ⟨x, hx, hxy⟩
    rwa [← hxy, Φ.symm_apply_apply]

private abbrev cleImageOpens {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) {Ω : Set E} (hΩ : IsOpen Ω) :
    Opens F :=
  ⟨Φ '' Ω, Φ.toHomeomorph.isOpen_image.2 hΩ⟩

private abbrev imageHomeomorphOpens {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : X ≃ₜ Y) (Ω : Set X) (hU : IsOpen (ψ '' Ω)) : Ω ≃ₜ (⟨ψ '' Ω, hU⟩ : Opens Y) where
  toFun x := ⟨ψ x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨ψ.symm y.val, by rcases y.property with ⟨x, hx, hxy⟩; rwa [← hxy,
    ψ.symm_apply_apply]⟩
  left_inv x := Subtype.ext (ψ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (ψ.apply_symm_apply y.val)
  continuous_toFun :=
    (ψ.continuous.comp continuous_subtypeVal).subtype_mk fun x ↦ ⟨x.val, x.property, rfl⟩
  continuous_invFun := (ψ.symm.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ by
    rcases y.property with ⟨x, hx, hxy⟩
    change ψ.symm y.val ∈ Ω
    rwa [← hxy, ψ.symm_apply_apply]

/-- If `j : M₁ → M₂` is an open embedding and `A₂ ⊆ M₂` is a compact subset contained in
`Set.range j`, then the preimage `j ⁻¹' A₂` is compact in `M₁`. -/
theorem isCompact_preimage_of_isOpenEmbedding_subset_range {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂] {j : M₁ → M₂} (hj : IsOpenEmbedding j)
    {A₂ : Set M₂} (hA₂ : IsCompact A₂) (hrange : A₂ ⊆ range j) :
    IsCompact (j ⁻¹' A₂) :=
  hj.isEmbedding.isCompact_iff.2 (by rwa [image_preimage_eq_of_subset hrange])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

/-- Pushforward of the fundamental class along an open embedding `j : M₁ → M₂` between Hausdorff
manifolds modeled on `V` onto a compact subset `A₂ ⊆ Set.range j`, with respect to a homological
orientation `o` of `M₂` in degree `d = Module.finrank ℝ V` and its pullback `o.comap hj` on
`M₁`. -/
theorem localHomologyMap_fundamentalClassOn_comap {M₁ M₂ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace V M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace V M₂]
    (hd : finrank ℝ V = d) (o : HomologicalOrientation M₂ V d)
    (j : C(M₁, M₂)) (hj : IsOpenEmbedding j) {A₂ : Set M₂}
    (hA₂ : IsCompact A₂) (hrange : A₂ ⊆ range j) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j subset_rfl d
      ((o.comap hj).fundamentalClassOn hd
        (isCompact_preimage_of_isOpenEmbedding_subset_range hj hA₂ hrange)) =
      o.fundamentalClassOn hd hA₂ := by
  have hA₁ : IsCompact (j ⁻¹' A₂) :=
    isCompact_preimage_of_isOpenEmbedding_subset_range hj hA₂ hrange
  refine o.eq_fundamentalClassOn hd hA₂ fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hrange hy
  have hxA₁ : x ∈ j ⁻¹' A₂ := hy
  have hsing : j ⁻¹' {j x} ⊆ {x} := fun z hz ↦ hj.injective hz
  have hsub : ({x} : Set M₁) ⊆ j ⁻¹' A₂ := singleton_subset_iff.2 hxA₁
  rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      j hsub hsing d,
    ConcreteCategory.comp_apply,
    (o.comap hj).localHomologyRestriction_fundamentalClassOn hd hA₁ hxA₁,
    HomologicalOrientation.comap_apply]
  have hj_eq : j = ⟨j, hj.continuous⟩ := ContinuousMap.ext fun _ ↦ rfl
  rw [localHomologyMap_congr _ hj_eq hsing d]
  exact hj.localHomologyMap_localOrientationEquiv_symm x (o (j x)) _

private lemma localHomologyMap_fundamentalClassOn_comap_eq {M₁ M₂ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace V M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace V M₂]
    (hd : finrank ℝ V = d) (o : HomologicalOrientation M₂ V d)
    (j : C(M₁, M₂)) (hj : IsOpenEmbedding j) {A₁ : Set M₁} {A₂ : Set M₂}
    (hpre : j ⁻¹' A₂ = A₁) (hA₁ : IsCompact A₁) (hA₂ : IsCompact A₂)
    (hrange : A₂ ⊆ range j) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hpre.subset d
      ((o.comap hj).fundamentalClassOn hd hA₁) = o.fundamentalClassOn hd hA₂ := by
  subst hpre
  exact localHomologyMap_fundamentalClassOn_comap hd o j hj hA₂ hrange

/-- Transport of `TauCeti.HomologicalOrientation.localDegree` across homeomorphisms `ψ₁ : M₁ ≃ₜ M₂`
and `ψ₂ : N₁ ≃ₜ N₂` between Hausdorff manifolds modeled on `V` intertwining continuous maps
`g₁ : C(M₁, N₁)` and `g₂ : C(M₂, N₂)`. -/
theorem localDegree_comap_homeomorph {M₁ M₂ N₁ N₂ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace V M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace V M₂]
    [TopologicalSpace N₁] [T2Space N₁] [ChartedSpace V N₁]
    [TopologicalSpace N₂] [T2Space N₂] [ChartedSpace V N₂]
    (hd : finrank ℝ V = d) (oM : HomologicalOrientation M₂ V d)
    (oN : HomologicalOrientation N₂ V d) (ψ₁ : M₁ ≃ₜ M₂) (ψ₂ : N₁ ≃ₜ N₂)
    {g₁ : C(M₁, N₁)} {g₂ : C(M₂, N₂)} (hcomm : ∀ x, ψ₂ (g₁ x) = g₂ (ψ₁ x)) (q : N₁) :
    (oM.comap ψ₁.isOpenEmbedding).localDegree (oN.comap ψ₂.isOpenEmbedding) hd g₁ q =
      oM.localDegree oN hd g₂ (ψ₂ q) := by
  have hpre : g₁ ⁻¹' {q} = ψ₁ ⁻¹' (g₂ ⁻¹' {ψ₂ q}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, ← ψ₂.injective.eq_iff, hcomm]
  have hiff : IsCompact (g₁ ⁻¹' {q}) ↔ IsCompact (g₂ ⁻¹' {ψ₂ q}) := by
    rw [hpre, ψ₁.isEmbedding.isCompact_iff, image_preimage_eq _ ψ₁.surjective]
  by_cases hc₂ : IsCompact (g₂ ⁻¹' {ψ₂ q})
  · have hc₁ : IsCompact (g₁ ⁻¹' {q}) := hiff.2 hc₂
    rw [(oM.comap ψ₁.isOpenEmbedding).localDegree_eq_iff (oN.comap ψ₂.isOpenEmbedding) hd hd g₁ hc₁]
    have hm := oM.localHomologyMap_fundamentalClassOn_preimage_singleton oN hd g₂ hc₂
    have hψ₂_pre : ψ₂.toContinuousMap ⁻¹' {ψ₂ q} = {q} := by ext z; simp
    have hψ₂_iso := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ₂.toContinuousMap
      ψ₂.isOpenEmbedding hψ₂_pre isClosed_singleton (singleton_subset_iff.2 ⟨q, rfl⟩) d
    refine ((ConcreteCategory.isIso_iff_bijective _).1 hψ₂_iso).1 ?_
    have hoN : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ₂.toContinuousMap
        hψ₂_pre.subset d ((oN.comap ψ₂.isOpenEmbedding) q).val = (oN (ψ₂ q)).val := by
      rw [HomologicalOrientation.comap_apply]
      have hψ₂_eq : ψ₂.toContinuousMap = ⟨ψ₂, ψ₂.isOpenEmbedding.continuous⟩ :=
        ContinuousMap.ext fun _ ↦ rfl
      rw [localHomologyMap_congr _ hψ₂_eq hψ₂_pre.subset d]
      exact ψ₂.isOpenEmbedding.localHomologyMap_localOrientationEquiv_symm q (oN (ψ₂ q))
        hψ₂_pre.subset
    rw [map_zsmul, hoN, ← hm, ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    have hcomp₁ : ψ₂.toContinuousMap.comp g₁ = g₂.comp ψ₁.toContinuousMap := ContinuousMap.ext hcomm
    rw [localHomologyMap_congr _ hcomp₁ _ d,
      ← localHomologyMap_comp _ ψ₁.toContinuousMap g₂ hpre.symm.subset subset_rfl d,
      ConcreteCategory.comp_apply]
    congr 1
    exact localHomologyMap_fundamentalClassOn_comap_eq hd oM ψ₁.toContinuousMap ψ₁.isOpenEmbedding
      hpre.symm hc₁ hc₂ fun y _ ↦ ⟨ψ₁.symm y, ψ₁.apply_symm_apply y⟩
  · rw [HomologicalOrientation.localDegree_of_not_isCompact _ _ hd g₁ (mt hiff.1 hc₂),
      HomologicalOrientation.localDegree_of_not_isCompact _ _ hd g₂ hc₂]

/-- Local homological degree `deg_o(g, U, q) ∈ ℤ` of a map `g : V → V` continuous on an open subset
`U : Opens V` at a target point `q ∈ V`, computed via `TauCeti.HomologicalOrientation.localDegree`
with respect to a homological orientation `o` of `V` in degree `d = Module.finrank ℝ V` and its
pullback `o.comap U.isOpenEmbedding'` to `U`. -/
def openDegreeWith (hd : finrank ℝ V = d) (o : HomologicalOrientation V V d)
    (U : Opens V) (g : V → V) (hg : ContinuousOn g U) (q : V) : ℤ :=
  (o.comap U.isOpenEmbedding').localDegree o hd
    ⟨fun x : U ↦ g x.val, hg.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ q

/-- Explicit formula for `TauCeti.openDegreeWith` in terms of
`TauCeti.HomologicalOrientation.localDegree`. -/
theorem openDegreeWith_def (hd : finrank ℝ V = d) (o : HomologicalOrientation V V d)
    (U : Opens V) (g : V → V) (hg : ContinuousOn g U) (q : V) :
    openDegreeWith hd o U g hg q =
      (o.comap U.isOpenEmbedding').localDegree o hd
        ⟨fun x : U ↦ g x.val, hg.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ q := by
  rfl

private lemma openDegreeWith_congr (hd : finrank ℝ V = d) (o : HomologicalOrientation V V d)
    {U₁ U₂ : Opens V} (hU : (U₁ : Set V) = U₂) {g₁ g₂ : V → V} (hg₁ : ContinuousOn g₁ U₁)
    (hg₂ : ContinuousOn g₂ U₂) (hg : EqOn g₁ g₂ U₁) {q₁ q₂ : V} (hq : q₁ = q₂) :
    openDegreeWith hd o U₁ g₁ hg₁ q₁ = openDegreeWith hd o U₂ g₂ hg₂ q₂ := by
  obtain ⟨s₁, hs₁⟩ := U₁
  obtain ⟨s₂, hs₂⟩ := U₂
  change s₁ = s₂ at hU
  subst hU hq
  have : hs₁ = hs₂ := Subsingleton.elim _ _
  subst this
  rw [openDegreeWith_def, openDegreeWith_def]
  congr 1
  ext x
  exact hg x.property

/-- **Orientation independence**: `TauCeti.openDegreeWith` is independent of the choice of
homological orientation on `V` in degree `d = Module.finrank ℝ V`. -/
theorem openDegreeWith_eq (hd : finrank ℝ V = d) (o₁ o₂ : HomologicalOrientation V V d)
    (U : Opens V) (g : V → V) (hg : ContinuousOn g U) (q : V) :
    openDegreeWith hd o₁ U g hg q = openDegreeWith hd o₂ U g hg q := by
  rcases HomologicalOrientation.eq_or_eq_neg hd o₁ o₂ with rfl | rfl
  · rfl
  · simp only [openDegreeWith, HomologicalOrientation.comap_neg,
      HomologicalOrientation.localDegree_neg_left _ _ hd hd,
      HomologicalOrientation.localDegree_neg_right _ _ hd hd, neg_neg]

/-- **Homeomorphism conjugation invariance of `openDegreeWith`**: conjugating `(g, U, q)` by any
homeomorphism `ψ : V ≃ₜ V` preserves `TauCeti.openDegreeWith`. -/
theorem openDegreeWith_conj_homeomorph (hd : finrank ℝ V = d)
    (o : HomologicalOrientation V V d) (ψ : V ≃ₜ V) (U : Opens V)
    (g : V → V) (hg : ContinuousOn g U) (q : V) :
    openDegreeWith hd o ⟨ψ '' (U : Set V), ψ.isOpen_image.2 U.isOpen⟩ (ψ ∘ g ∘ ψ.symm)
      (ψ.continuous.comp_continuousOn <| hg.comp ψ.symm.continuous.continuousOn
        (mapsTo_image_iff.2 fun x hx ↦
          @Eq.substr _ (· ∈ (U : Set V)) _ _ (ψ.symm_apply_apply x) hx))
      (ψ q) = openDegreeWith hd o U g hg q := by
  let V_open : Opens V := ⟨ψ '' (U : Set V), ψ.isOpen_image.2 U.isOpen⟩
  let eU : U ≃ₜ V_open := imageHomeomorphOpens ψ U (ψ.isOpen_image.2 U.isOpen)
  have hcomm : ∀ x : U, ψ (opensRestrict U hg x) =
      opensRestrict V_open (continuousOn_conj_image ψ hg) (eU x) :=
    fun x ↦ by simp [opensRestrict, eU, imageHomeomorphOpens]
  have hdeg := localDegree_comap_homeomorph hd (o.comap V_open.isOpenEmbedding') o eU ψ hcomm q
  have hcomap : (o.comap V_open.isOpenEmbedding').comap eU.isOpenEmbedding =
      (o.comap ψ.isOpenEmbedding).comap U.isOpenEmbedding' := by
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
  rw [hcomap] at hdeg
  exact hdeg.symm.trans (openDegreeWith_eq hd (o.comap ψ.isOpenEmbedding) o U g hg q)

/-- Translations `Homeomorph.addRight v` preserve every homological orientation on `V`. -/
private lemma comap_addRight_eq (hd : finrank ℝ V = d) (o : HomologicalOrientation V V d) (v : V) :
    o.comap (Homeomorph.addRight v).isOpenEmbedding = o := by
  rcases HomologicalOrientation.eq_or_eq_neg hd o
      (o.comap (Homeomorph.addRight v).isOpenEmbedding) with h | h
  · exact h
  · exfalso
    have hdeg := localDegree_comap_homeomorph hd o o (Homeomorph.refl V) (Homeomorph.addRight v)
      (g₁ := ContinuousMap.id V) (g₂ := ContinuousMap.addRight v) (fun _ ↦ rfl) 0
    have hid : o.comap (Homeomorph.refl V).isOpenEmbedding = o := o.comap_id
    have hfib : (ContinuousMap.addRight v) ⁻¹' {(Homeomorph.addRight v) 0} = {0} := by ext x; simp
    have hrhs : o.localDegree o hd (ContinuousMap.addRight v) ((Homeomorph.addRight v) 0) = 1 := by
      rw [o.localDegree_eq_localIndex o hd hd _ hfib, o.localIndex_addRight hd v 0]
    rw [hid, h, HomologicalOrientation.localDegree_neg_right o o hd hd,
      HomologicalOrientation.localDegree_id o hd 0, hrhs] at hdeg
    omega

end TypeZeroHelpers

/-! ### Canonical coordinate equivalence and definition of `brouwerDegree` -/

private def toEuclideanFinrank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

private def stdEuclideanOrientation (d : ℕ) :
    HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d :=
  (HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin d)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).some

private def euclideanOpenDegree (d : ℕ) (U : Opens (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hg : ContinuousOn g U)
    (q : EuclideanSpace ℝ (Fin d)) : ℤ :=
  openDegreeWith (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) (stdEuclideanOrientation d) U g hg q

private lemma euclideanOpenDegree_conj_of_eq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (ψ : EuclideanSpace ℝ (Fin d₁) ≃L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (U : Opens (EuclideanSpace ℝ (Fin d₁)))
    (g : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)) (hg : ContinuousOn g U)
    (q : EuclideanSpace ℝ (Fin d₁)) :
    euclideanOpenDegree d₂ (cleImageOpens ψ U.isOpen) (ψ ∘ g ∘ ψ.symm)
      (continuousOn_conj_cle ψ hg) (ψ q) = euclideanOpenDegree d₁ U g hg q := by
  subst hd
  exact (openDegreeWith_congr _ _ rfl _ (continuousOn_conj_image ψ.toHomeomorph hg)
    (fun _ _ ↦ rfl) rfl).trans
    (openDegreeWith_conj_homeomorph (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d₁))
      (stdEuclideanOrientation d₁) ψ.toHomeomorph U g hg q)

/-- The **Brouwer degree** `deg(f, Ω, p) ∈ ℤ` of a map `f : E → E` on a subset `Ω ⊆ E` at a target
value `p ∈ E` in a finite-dimensional real normed space `E`.

When `Ω` is open, `f` is continuous on `Ω`, and the fiber `{x ∈ Ω | f x = p}` is compact (in
particular when `Ω` is bounded and open, `f` is continuous on `closure Ω`, and
`p ∉ f '' frontier Ω`), this integer equals the local homological degree of `L ∘ f ∘ L⁻¹` on
`L '' Ω` at `L p` for any continuous linear equivalence
`L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` and any homological orientation of
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. When `Ω` is not open, `f` is not continuous on `Ω`,
or the fiber in `Ω` is not compact, `brouwerDegree f Ω p = 0`. -/
def brouwerDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → E) (Ω : Set E) (p : E) : ℤ := by
  classical
  exact if h : IsOpen Ω ∧ ContinuousOn f Ω then
    let L := toEuclideanFinrank E
    euclideanOpenDegree (finrank ℝ E) (cleImageOpens L h.1)
      (L ∘ f ∘ L.symm) (continuousOn_conj_cle L h.2) (L p)
  else 0

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Explicit characterization of `TauCeti.brouwerDegree` via any continuous linear equivalence
`L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` and any homological orientation `o` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerDegree_def (f : E → E) (Ω : Set E) (p : E) {d : ℕ}
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d) :
    brouwerDegree f Ω p =
      @dite ℤ (IsOpen Ω ∧ ContinuousOn f Ω) (Classical.propDecidable _)
        (fun h ↦
          let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨L '' Ω, L.toHomeomorph.isOpen_image.2 h.1⟩
          (o.comap U.isOpenEmbedding').localDegree o (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
            ⟨fun y : U ↦ L (f (L.symm y.val)),
              L.continuous.comp <| h.2.comp_continuous
                (L.symm.continuous.comp continuous_subtypeVal) fun y ↦ by
                  rcases y.property with ⟨x, hx, hxy⟩
                  rwa [← hxy, L.symm_apply_apply]⟩
            (L p))
        (fun _ ↦ 0) := by
  classical
  rw [brouwerDegree]
  split_ifs with h
  · let L₀ := toEuclideanFinrank E
    let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := L₀.symm.trans L
    have hd : finrank ℝ E = d := by
      simpa [finrank_euclideanSpace_fin] using L.toLinearEquiv.finrank_eq
    have himg : (cleImageOpens ψ (cleImageOpens L₀ h.1).isOpen :
        Set (EuclideanSpace ℝ (Fin d))) = (cleImageOpens L h.1 : Set _) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [ψ]⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨L₀ x, ⟨x, hx, rfl⟩, by simp [ψ]⟩
    rw [← euclideanOpenDegree_conj_of_eq hd ψ (cleImageOpens L₀ h.1)
      (L₀ ∘ f ∘ L₀.symm) (continuousOn_conj_cle L₀ h.2) (L₀ p)]
    refine (openDegreeWith_congr _ _ himg _ (continuousOn_conj_cle L h.2)
      (fun y _ ↦ by simp [ψ]) (show ψ (L₀ p) = L p by simp [ψ])).trans ?_
    exact openDegreeWith_eq _ (stdEuclideanOrientation d) o _ _ _ _
  · rfl

private lemma brouwerDegree_eq_openDegreeWith {f : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (p : E) {d : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d) :
    brouwerDegree f Ω p =
      openDegreeWith (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) o
        (cleImageOpens L hΩ) (L ∘ f ∘ L.symm) (continuousOn_conj_cle L hf) (L p) := by
  rw [brouwerDegree_def f Ω p L o, dite_eq_left ⟨hΩ, hf⟩]
  rfl

/-- On `EuclideanSpace ℝ (Fin d)`, `TauCeti.brouwerDegree` agrees with
`TauCeti.HomologicalOrientation.localDegree` for any homological orientation `o` of
`EuclideanSpace ℝ (Fin d)`. -/
theorem brouwerDegree_euclideanSpace_eq_localDegree {d : ℕ}
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (p : EuclideanSpace ℝ (Fin d)) :
    brouwerDegree f Ω p =
      (o.comap (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin d))).isOpenEmbedding').localDegree o
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
        ⟨fun x : (⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin d))) ↦ f x.val,
          hf.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
        p := by
  rw [brouwerDegree_eq_openDegreeWith hΩ hf p (ContinuousLinearEquiv.refl ℝ _) o]
  exact openDegreeWith_congr _ o (image_id Ω) _ hf (fun _ _ ↦ rfl) rfl

/-- The Brouwer degree vanishes when `Ω` is not open. -/
theorem brouwerDegree_of_not_isOpen {f : E → E} {Ω : Set E} {p : E} (hΩ : ¬IsOpen Ω) :
    brouwerDegree f Ω p = 0 := by
  rw [brouwerDegree, dite_eq_right (fun h ↦ hΩ h.1)]

/-- The Brouwer degree vanishes when `f` is not continuous on `Ω`. -/
theorem brouwerDegree_of_not_continuousOn {f : E → E} {Ω : Set E} {p : E}
    (hf : ¬ContinuousOn f Ω) : brouwerDegree f Ω p = 0 := by
  rw [brouwerDegree, dite_eq_right (fun h ↦ hf h.2)]

/-- The Brouwer degree on the empty domain vanishes. -/
@[simp, grind =]
theorem brouwerDegree_empty (f : E → E) (p : E) : brouwerDegree f ∅ p = 0 := by
  let L := toEuclideanFinrank E
  let o := stdEuclideanOrientation (finrank ℝ E)
  rw [brouwerDegree_eq_openDegreeWith isOpen_empty (continuousOn_empty f) p L o, openDegreeWith_def]
  refine HomologicalOrientation.localDegree_eq_zero_of_notMem_range _ _ _
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)) _ ?_
  rintro ⟨⟨y, hy⟩, _⟩
  simp [cleImageOpens] at hy

/-- The Brouwer degree vanishes when the fiber `{x : ↥Ω | f x = p}` is not compact. -/
theorem brouwerDegree_of_not_isCompact_preimage {f : E → E} {Ω : Set E} {p : E}
    (hnc : ¬IsCompact ((Ω.domRestrict f) ⁻¹' {p})) :
    brouwerDegree f Ω p = 0 := by
  by_cases h : IsOpen Ω ∧ ContinuousOn f Ω
  · let L := toEuclideanFinrank E
    let o := stdEuclideanOrientation (finrank ℝ E)
    let U := cleImageOpens L h.1
    rw [brouwerDegree_eq_openDegreeWith h.1 h.2 p L o, openDegreeWith_def]
    refine HomologicalOrientation.localDegree_of_not_isCompact _ _ _
      (opensRestrict U (continuousOn_conj_cle L h.2)) fun hc ↦ hnc ?_
    let eΩ : Ω ≃ₜ U := imageHomeomorphOpens L.toHomeomorph Ω (L.toHomeomorph.isOpen_image.2 h.1)
    have hpre : (Ω.domRestrict f) ⁻¹' {p} =
        eΩ ⁻¹' (opensRestrict U (continuousOn_conj_cle L h.2) ⁻¹' {L p}) := by
      ext x; simp [eΩ, imageHomeomorphOpens, opensRestrict, L.injective.eq_iff]
    rw [hpre, eΩ.isEmbedding.isCompact_iff, image_preimage_eq _ eΩ.surjective]
    exact hc
  · rw [brouwerDegree, dite_eq_right h]

/-- **Restriction congruence**: maps agreeing on `Ω` have equal Brouwer degree on `Ω`. -/
theorem brouwerDegree_congr_on {f g : E → E} {Ω : Set E} {p : E} (hfg : EqOn f g Ω) :
    brouwerDegree f Ω p = brouwerDegree g Ω p := by
  by_cases hΩ : IsOpen Ω
  · by_cases hf : ContinuousOn f Ω
    · have hg : ContinuousOn g Ω := hf.congr hfg.symm
      let L := toEuclideanFinrank E
      let o := stdEuclideanOrientation (finrank ℝ E)
      rw [brouwerDegree_eq_openDegreeWith hΩ hf p L o,
        brouwerDegree_eq_openDegreeWith hΩ hg p L o]
      refine openDegreeWith_congr _ o rfl _ _ (fun y hy ↦ ?_) rfl
      rcases hy with ⟨x, hx, rfl⟩
      simp [hfg hx]
    · rw [brouwerDegree_of_not_continuousOn hf,
        brouwerDegree_of_not_continuousOn (fun hg ↦ hf (hg.congr hfg))]
  · rw [brouwerDegree_of_not_isOpen hΩ, brouwerDegree_of_not_isOpen hΩ]

/-- **Nonlinear homeomorphism conjugation invariance**: conjugating `(f, Ω, p)` by any homeomorphism
`ψ : E ≃ₜ F` between finite-dimensional real normed spaces preserves the Brouwer degree. -/
theorem brouwerDegree_conj_homeomorph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (ψ : E ≃ₜ F) (f : E → E) (Ω : Set E) (p : E) :
    brouwerDegree (ψ ∘ f ∘ ψ.symm) (ψ '' Ω) (ψ p) = brouwerDegree f Ω p := by
  have hopen : IsOpen (ψ '' Ω) ↔ IsOpen Ω := ψ.isOpen_image
  have hcont : ContinuousOn (ψ ∘ f ∘ ψ.symm) (ψ '' Ω) ↔ ContinuousOn f Ω := by
    refine ⟨fun h ↦ ?_, continuousOn_conj_image ψ⟩
    exact (ψ.symm.continuous.comp_continuousOn
      (h.comp ψ.continuous.continuousOn (mapsTo_image ψ Ω))).congr fun x _ ↦ by simp
  by_cases h : IsOpen Ω ∧ ContinuousOn f Ω
  · have h' : IsOpen (ψ '' Ω) ∧ ContinuousOn (ψ ∘ f ∘ ψ.symm) (ψ '' Ω) :=
      ⟨hopen.2 h.1, hcont.2 h.2⟩
    have hdim : finrank ℝ E = finrank ℝ F := IsOpenEmbedding.id.finrank_eq ψ.isOpenEmbedding
    let d := finrank ℝ E
    let LE : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := toEuclideanFinrank E
    let LF : F ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((Module.finBasisOfFinrankEq ℝ F hdim.symm).equivFun.trans
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
    let o := stdEuclideanOrientation d
    let ψ' : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      LE.toHomeomorph.symm.trans (ψ.trans LF.toHomeomorph)
    have himg : ψ' '' (LE '' Ω) = LF '' (ψ '' Ω) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨ψ x, ⟨x, hx, rfl⟩, by simp [ψ']⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨LE x, ⟨x, hx, rfl⟩, by simp [ψ']⟩
    let U' : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨ψ' '' (LE '' Ω), ψ'.isOpen_image.2 (cleImageOpens LE h.1).isOpen⟩
    rw [brouwerDegree_eq_openDegreeWith h'.1 h'.2 (ψ p) LF o,
      brouwerDegree_eq_openDegreeWith h.1 h.2 p LE o]
    refine (openDegreeWith_congr _ o (U₂ := U') himg.symm _
      (continuousOn_conj_image ψ' (continuousOn_conj_cle LE h.2))
      (fun y _ ↦ by simp [ψ']) (show LF (ψ p) = ψ' (LE p) by simp [ψ'])).trans ?_
    exact openDegreeWith_conj_homeomorph (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) o ψ'
      (cleImageOpens LE h.1) (LE ∘ f ∘ LE.symm) (continuousOn_conj_cle LE h.2) (LE p)
  · have h' : ¬(IsOpen (ψ '' Ω) ∧ ContinuousOn (ψ ∘ f ∘ ψ.symm) (ψ '' Ω)) := by rwa [hopen, hcont]
    rw [brouwerDegree, dite_eq_right h', brouwerDegree, dite_eq_right h]

/-- **Conjugation invariance**: conjugating `(f, Ω, p)` by any continuous linear equivalence
`Φ : E ≃L[ℝ] F` between finite-dimensional real normed spaces preserves the Brouwer degree. -/
theorem brouwerDegree_conj_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Φ : E ≃L[ℝ] F) (f : E → E) (Ω : Set E) (p : E) :
    brouwerDegree (Φ ∘ f ∘ Φ.symm) (Φ '' Ω) (Φ p) = brouwerDegree f Ω p :=
  brouwerDegree_conj_homeomorph Φ.toHomeomorph f Ω p

end BasicProperties

/-! ### Fiber compactness, Kronecker existence, normalization, and shifts -/

/-- On an open set `Ω` where `p ∉ f '' frontier Ω`, the fiber `{x ∈ Ω | f x = p}` coincides with
the fiber `{x ∈ closure Ω | f x = p}` on the closure. -/
theorem zeros_eq_closure_zeros_of_notMem_image_frontier {E F : Type*} [TopologicalSpace E]
    {f : E → F} {Ω : Set E} {p : F} (hΩ : IsOpen Ω) (hp : p ∉ f '' frontier Ω) :
    {x ∈ Ω | f x = p} = {x ∈ closure Ω | f x = p} := by
  ext x
  refine ⟨fun hx ↦ ⟨subset_closure hx.1, hx.2⟩, fun hx ↦ ⟨?_, hx.2⟩⟩
  by_contra hxΩ
  exact hp ⟨x, hΩ.frontier_eq ▸ ⟨hx.1, hxΩ⟩, hx.2⟩

section KroneckerAndNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a bounded open set `Ω` where `f` is continuous on `closure Ω` and avoids `p` on
`frontier Ω`, the zero set `{x ∈ Ω | f x = p}` is compact in `E`. -/
theorem isCompact_zeros_of_notMem_image_frontier {f : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω))
    (hp : p ∉ f '' frontier Ω) :
    IsCompact {x ∈ Ω | f x = p} := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hbdd.isCompact_closure
  have hc_sub : IsCompact (((closure Ω).domRestrict f) ⁻¹' {p}) :=
    (isClosed_singleton.preimage hf.domRestrict).isCompact
  have hc_cl : IsCompact {x ∈ closure Ω | f x = p} := by
    convert hc_sub.image continuous_subtypeVal using 1
    ext x; simp [and_comm]
  rwa [zeros_eq_closure_zeros_of_notMem_image_frontier hΩ hp]

/-- On a bounded open set `Ω` where `f` is continuous on `closure Ω` and avoids `p` on
`frontier Ω`, the subtype fiber `(Ω.domRestrict f) ⁻¹' {p}` is compact in `↥Ω`. -/
theorem isCompact_subtype_zeros_of_notMem_image_frontier {f : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω))
    (hp : p ∉ f '' frontier Ω) :
    IsCompact ((Ω.domRestrict f) ⁻¹' {p}) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert isCompact_zeros_of_notMem_image_frontier hΩ hbdd hf hp using 1
  ext x; simp [and_comm]

/-- If `f x ≠ p` for all `x ∈ Ω`, then `brouwerDegree f Ω p = 0`. -/
theorem brouwerDegree_eq_zero_of_forall_ne {f : E → E} {Ω : Set E} {p : E}
    (hne : ∀ x ∈ Ω, f x ≠ p) : brouwerDegree f Ω p = 0 := by
  by_cases h : IsOpen Ω ∧ ContinuousOn f Ω
  · let L := toEuclideanFinrank E
    let o := stdEuclideanOrientation (finrank ℝ E)
    rw [brouwerDegree_eq_openDegreeWith h.1 h.2 p L o, openDegreeWith_def]
    refine HomologicalOrientation.localDegree_eq_zero_of_notMem_range _ _ _
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)) _ ?_
    rintro ⟨y, hfy⟩
    rcases y.property with ⟨x, hx, hxy⟩
    simp only [ContinuousMap.coe_mk, Function.comp_apply, ← hxy,
      ContinuousLinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hfy
    exact hne x hx hfy
  · rw [brouwerDegree, dite_eq_right h]

/-- **Kronecker existence**: if `brouwerDegree f Ω p ≠ 0`, then `f x = p` has at least one solution
`x ∈ Ω`. -/
theorem exists_mem_and_eq_of_brouwerDegree_ne_zero {f : E → E} {Ω : Set E} {p : E}
    (hdeg : brouwerDegree f Ω p ≠ 0) : ∃ x ∈ Ω, f x = p := by
  by_contra! h
  exact hdeg (brouwerDegree_eq_zero_of_forall_ne h)

/-- **Combined contrapositive of vanishing and Kronecker existence**: if
`brouwerDegree f Ω p ≠ 0`, then `Ω` is open, `f` is continuous on `Ω`, and `f x = p` has at least
one solution `x ∈ Ω`. -/
theorem isOpen_and_continuousOn_and_exists_of_brouwerDegree_ne_zero {f : E → E} {Ω : Set E}
    {p : E} (hdeg : brouwerDegree f Ω p ≠ 0) :
    IsOpen Ω ∧ ContinuousOn f Ω ∧ ∃ x ∈ Ω, f x = p :=
  ⟨by_contra fun hΩ ↦ hdeg (brouwerDegree_of_not_isOpen hΩ),
    by_contra fun hf ↦ hdeg (brouwerDegree_of_not_continuousOn hf),
    exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg⟩

/-- **Normalization**: if `Ω` is open and `p ∈ Ω`, then `brouwerDegree id Ω p = 1`. -/
theorem brouwerDegree_id_of_mem {Ω : Set E} {p : E} (hΩ : IsOpen Ω) (hp : p ∈ Ω) :
    brouwerDegree id Ω p = 1 := by
  let L := toEuclideanFinrank E
  let o := stdEuclideanOrientation (finrank ℝ E)
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
  let U := cleImageOpens L hΩ
  have hLp : L p ∈ U := ⟨p, hp, rfl⟩
  rw [brouwerDegree_eq_openDegreeWith hΩ continuousOn_id p L o, openDegreeWith_def]
  have hmap : (⟨fun x : U ↦ (L ∘ id ∘ L.symm) x.val,
      (continuousOn_conj_cle L continuousOn_id).comp_continuous continuous_subtypeVal
        fun x ↦ x.property⟩ : C(U, EuclideanSpace ℝ (Fin (finrank ℝ E)))) =
      ⟨Subtype.val, continuous_subtypeVal⟩ := by
    ext y; simp
  rw [hmap]
  have hpre : (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(U, EuclideanSpace ℝ (Fin (finrank ℝ E)))) ⁻¹' {L p} = {⟨L p, hLp⟩} := by
    ext y; simp [Subtype.ext_iff]
  have hfib : IsCompact ((⟨Subtype.val, continuous_subtypeVal⟩ :
      C(U, EuclideanSpace ℝ (Fin (finrank ℝ E)))) ⁻¹' {L p}) :=
    hpre ▸ isCompact_singleton
  rw [HomologicalOrientation.localDegree_eq_iff _ o hd hd _ hfib, one_smul]
  have hfc := localHomologyMap_fundamentalClassOn_comap hd o ⟨Subtype.val, continuous_subtypeVal⟩
    U.isOpenEmbedding' (isCompact_singleton (x := L p))
    (singleton_subset_iff.2 ⟨⟨L p, hLp⟩, rfl⟩)
  exact hfc.trans (o.fundamentalClassOn_singleton hd (L p) isCompact_singleton)

/-- If `p ∉ Ω`, then `brouwerDegree id Ω p = 0`. -/
theorem brouwerDegree_id_of_notMem {Ω : Set E} {p : E} (hp : p ∉ Ω) :
    brouwerDegree id Ω p = 0 :=
  brouwerDegree_eq_zero_of_forall_ne fun _ hx hxp ↦ hp (hxp ▸ hx)

/-- If `p ∉ closure Ω`, then `brouwerDegree id Ω p = 0`. -/
theorem brouwerDegree_id_of_notMem_closure {Ω : Set E} {p : E} (hp : p ∉ closure Ω) :
    brouwerDegree id Ω p = 0 :=
  brouwerDegree_id_of_notMem fun h ↦ hp (subset_closure h)

/-- **Shift invariance**: subtracting a constant `p` shifts the target value to `0` without changing
the Brouwer degree. -/
theorem brouwerDegree_sub_const (f : E → E) (Ω : Set E) (p : E) :
    brouwerDegree (fun x ↦ f x - p) Ω 0 = brouwerDegree f Ω p := by
  have hcont : ContinuousOn (fun x ↦ f x - p) Ω ↔ ContinuousOn f Ω :=
    ⟨fun h ↦ (h.add (continuousOn_const (c := p))).congr fun x _ ↦ (sub_add_cancel (f x) p).symm,
      fun h ↦ h.sub continuousOn_const⟩
  by_cases h : IsOpen Ω ∧ ContinuousOn f Ω
  · have h' : IsOpen Ω ∧ ContinuousOn (fun x ↦ f x - p) Ω := ⟨h.1, hcont.2 h.2⟩
    let L := toEuclideanFinrank E
    let o := stdEuclideanOrientation (finrank ℝ E)
    have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
    let U := cleImageOpens L h.1
    let τ := Homeomorph.addRight (-L p)
    rw [brouwerDegree_eq_openDegreeWith h'.1 h'.2 0 L o,
      brouwerDegree_eq_openDegreeWith h.1 h.2 p L o, openDegreeWith_def, openDegreeWith_def]
    have hdeg := localDegree_comap_homeomorph hd (o.comap U.isOpenEmbedding') o
      (Homeomorph.refl U) τ
      (g₁ := opensRestrict U (continuousOn_conj_cle L h.2))
      (g₂ := opensRestrict U (continuousOn_conj_cle L h'.2))
      (fun x ↦ by simp [opensRestrict, τ, sub_eq_add_neg]) (L p)
    have hτo : o.comap τ.isOpenEmbedding = o := comap_addRight_eq hd o (-L p)
    have hUo : (o.comap U.isOpenEmbedding').comap (Homeomorph.refl U).isOpenEmbedding =
        o.comap U.isOpenEmbedding' := (o.comap U.isOpenEmbedding').comap_id
    have hτp : τ (L p) = L 0 := by simp [τ]
    rw [hτo, hUo, hτp] at hdeg
    exact hdeg.symm
  · have h' : ¬(IsOpen Ω ∧ ContinuousOn (fun x ↦ f x - p) Ω) := by rwa [hcont]
    rw [brouwerDegree, dite_eq_right h', brouwerDegree, dite_eq_right h]

/-- If `Ω` is open and `c ∈ Ω`, the translation `x ↦ x - c` has Brouwer degree `1` at `0`. -/
theorem brouwerDegree_id_sub_const {Ω : Set E} {c : E} (hΩ : IsOpen Ω) (hc : c ∈ Ω) :
    brouwerDegree (fun x ↦ x - c) Ω 0 = 1 :=
  (brouwerDegree_sub_const id Ω c).trans (brouwerDegree_id_of_mem hΩ hc)

end KroneckerAndNormalization

/-! ### Excision / domain localization and ball stabilization -/

section ExcisionAndStabilization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact-fiber excision: if `Ω₁ ⊆ Ω₂` are open, `f` is continuous on `Ω₂`, `{x ∈ Ω₂ | f x = p}`
is compact, and all zeros in `Ω₂` lie in `Ω₁`, then
`brouwerDegree f Ω₁ p = brouwerDegree f Ω₂ p`. -/
private lemma brouwerDegree_subset_of_isCompact_zeros {f : E → E} {Ω₁ Ω₂ : Set E} {p : E}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂) (hf : ContinuousOn f Ω₂)
    (hK : IsCompact {x ∈ Ω₂ | f x = p}) (hzeros : ∀ x ∈ Ω₂, f x = p → x ∈ Ω₁) :
    brouwerDegree f Ω₁ p = brouwerDegree f Ω₂ p := by
  let L := toEuclideanFinrank E
  let o := stdEuclideanOrientation (finrank ℝ E)
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
  have hf₁ : ContinuousOn f Ω₁ := hf.mono hsub
  let U₁ := cleImageOpens L hΩ₁
  let U₂ := cleImageOpens L hΩ₂
  rw [brouwerDegree_eq_openDegreeWith hΩ₁ hf₁ p L o,
    brouwerDegree_eq_openDegreeWith hΩ₂ hf p L o, openDegreeWith_def, openDegreeWith_def]
  have hU₁₂ : U₁ ≤ U₂ := image_mono hsub
  let ι : U₁ → U₂ := Opens.inclusion hU₁₂
  have hι : IsOpenEmbedding ι := Opens.isOpenEmbedding_of_le hU₁₂
  let g₂ := opensRestrict U₂ (continuousOn_conj_cle L hf)
  let g₁ := opensRestrict U₁ (continuousOn_conj_cle L hf₁)
  have hc₂ : IsCompact (g₂ ⁻¹' {L p}) := by
    rw [U₂.isOpenEmbedding'.isEmbedding.isCompact_iff]
    convert hK.image L.continuous using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases z.property with ⟨x, hx, hxy⟩
      simp only [g₂, opensRestrict, ContinuousMap.coe_mk, mem_preimage, Function.comp_apply, ← hxy,
        ContinuousLinearEquiv.symm_apply_apply, mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq] at hz
      exact ⟨x, ⟨hx, hz⟩, hxy⟩
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨⟨L x, ⟨x, hx, rfl⟩⟩, by simp [g₂, opensRestrict, hfx], rfl⟩
  have hrange : g₂ ⁻¹' {L p} ⊆ range ι := by
    rintro z hz
    rcases z.property with ⟨x, hx, hxy⟩
    simp only [g₂, opensRestrict, ContinuousMap.coe_mk, mem_preimage, Function.comp_apply, ← hxy,
      ContinuousLinearEquiv.symm_apply_apply, mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq] at hz
    exact ⟨⟨z.val, ⟨x, hzeros x hx hz, hxy⟩⟩, Subtype.ext rfl⟩
  have hcomap : (o.comap U₂.isOpenEmbedding').comap hι = o.comap U₁.isOpenEmbedding' := by
    rw [HomologicalOrientation.comap_comap]
  have hc₁ : IsCompact (g₁ ⁻¹' {L p}) :=
    isCompact_preimage_of_isOpenEmbedding_subset_range hι hc₂ hrange
  have hfc := localHomologyMap_fundamentalClassOn_comap hd (o.comap U₂.isOpenEmbedding')
    ⟨ι, hι.continuous⟩ hι hc₂ hrange
  rw [HomologicalOrientation.localDegree_eq_iff _ o hd hd g₁ hc₁,
    ← HomologicalOrientation.localHomologyMap_fundamentalClassOn_preimage_singleton
      (o.comap U₂.isOpenEmbedding') o hd g₂ hc₂]
  rw [← hfc, ← ConcreteCategory.comp_apply, localHomologyMap_comp, ← hcomap]
  congr 1

/-- **Excision / domain localization**: if `Ω₁ ⊆ Ω₂` are open sets with `Ω₂` bounded, `f` is
continuous on `closure Ω₂`, and every zero of `f x = p` in `closure Ω₂` lies in `Ω₁`, then
`brouwerDegree f Ω₁ p = brouwerDegree f Ω₂ p`. -/
theorem brouwerDegree_subset_of_zeros_subset {f : E → E} {Ω₁ Ω₂ : Set E} {p : E}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂) (hbdd : Bornology.IsBounded Ω₂)
    (hf : ContinuousOn f (closure Ω₂)) (hzeros : ∀ x ∈ closure Ω₂, f x = p → x ∈ Ω₁) :
    brouwerDegree f Ω₁ p = brouwerDegree f Ω₂ p := by
  have hp : p ∉ f '' frontier Ω₂ := by
    rintro ⟨x, hx, hfx⟩
    rw [hΩ₂.frontier_eq] at hx
    exact hx.2 (hsub (hzeros x hx.1 hfx))
  exact brouwerDegree_subset_of_isCompact_zeros hΩ₁ hΩ₂ hsub (hf.mono subset_closure)
    (isCompact_zeros_of_notMem_image_frontier hΩ₂ hbdd hf hp)
    fun x hx ↦ hzeros x (subset_closure hx)

/-- **Ball stabilization**: if `f : E → E` is continuous and all solutions of `f x = p` satisfy
`‖x‖ ≤ K`, then `brouwerDegree f (Metric.ball 0 R₁) p = brouwerDegree f (Metric.ball 0 R₂) p` for
all `R₁, R₂ > K`. -/
theorem brouwerDegree_ball_eq_of_le {f : E → E} {p : E} {K R₁ R₂ : ℝ}
    (hf : Continuous f) (hK : ∀ x, f x = p → ‖x‖ ≤ K) (hR₁ : K < R₁) (hR₂ : K < R₂) :
    brouwerDegree f (ball 0 R₁) p = brouwerDegree f (ball 0 R₂) p := by
  by_cases hex : ∃ x, f x = p
  · wlog hle : R₁ ≤ R₂ generalizing R₁ R₂
    · exact (this hR₂ hR₁ (le_of_not_ge hle)).symm
    refine brouwerDegree_subset_of_zeros_subset isOpen_ball isOpen_ball (ball_subset_ball hle)
      isBounded_ball hf.continuousOn fun x _ hfx ↦ ?_
    simp only [mem_ball, dist_zero_right]
    exact (hK x hfx).trans_lt hR₁
  · push Not at hex
    rw [brouwerDegree_eq_zero_of_forall_ne fun x _ ↦ hex x,
      brouwerDegree_eq_zero_of_forall_ne fun x _ ↦ hex x]

/-- Under an a priori zero bound `∀ x, f x = p → ‖x‖ ≤ K`, the ball degree
`r ↦ brouwerDegree f (Metric.ball 0 r) p` stabilizes and tends to
`brouwerDegree f (Metric.ball 0 R) p` along `Filter.atTop` for every `R > K`. -/
theorem tendsto_brouwerDegree_ball_atTop {f : E → E} {p : E} {K R : ℝ}
    (hf : Continuous f) (hK : ∀ x, f x = p → ‖x‖ ≤ K) (hR : K < R) :
    Tendsto (fun r : ℝ ↦ brouwerDegree f (ball 0 r) p) atTop
      (𝓝 (brouwerDegree f (ball 0 R) p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop K] with r hr
  exact (brouwerDegree_ball_eq_of_le hf hK hr hR).symm

/-- Under an a priori zero bound `∀ x, f x = p → ‖x‖ ≤ K`, the topological limit
`lim_{r → +∞} deg(f, B_r, p)` equals `deg(f, B_R, p)` for every `R > K`. -/
theorem limUnder_brouwerDegree_ball_eq {f : E → E} {p : E} {K R : ℝ}
    (hf : Continuous f) (hK : ∀ x, f x = p → ‖x‖ ≤ K) (hR : K < R) :
    limUnder atTop (fun r : ℝ ↦ brouwerDegree f (ball 0 r) p) =
      brouwerDegree f (ball 0 R) p :=
  (tendsto_brouwerDegree_ball_atTop hf hK hR).limUnder_eq

end ExcisionAndStabilization

/-! ### Homotopy invariance and Rouché / Poincaré–Bohl comparison -/

section HomotopyAndRouche

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Homotopy invariance on bounded open domains**: if `H : ℝ × E → E` is continuous on
`[0, 1] × closure Ω` and avoids `p` on `[0, 1] × frontier Ω`, then `x ↦ H(0, x)` and
`x ↦ H(1, x)` have the same Brouwer degree on `Ω` at `p`. -/
theorem brouwerDegree_eq_of_homotopyOn {H : ℝ × E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ p) :
    brouwerDegree (fun x ↦ H (0, x)) Ω p = brouwerDegree (fun x ↦ H (1, x)) Ω p := by
  let L := toEuclideanFinrank E
  let o := stdEuclideanOrientation (finrank ℝ E)
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
  have hf₀ : ContinuousOn (fun x ↦ H (0, x)) Ω :=
    hH.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx ↦ ⟨⟨le_rfl, zero_le_one⟩, subset_closure hx⟩)
  have hf₁ : ContinuousOn (fun x ↦ H (1, x)) Ω :=
    hH.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, subset_closure hx⟩)
  let M_d := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let U := cleImageOpens L hΩ
  let oU := o.comap U.isOpenEmbedding'
  rw [brouwerDegree_eq_openDegreeWith hΩ hf₀ p L o,
    brouwerDegree_eq_openDegreeWith hΩ hf₁ p L o, openDegreeWith_def, openDegreeWith_def]
  let C : Set M_d := L '' closure Ω
  have : CompactSpace C := isCompact_iff_compactSpace.1 (hbdd.isCompact_closure.image L.continuous)
  let H_bar : unitInterval × C → M_d := fun tz ↦ L (H (tz.1.val, L.symm tz.2.val))
  have hH_bar_cont : Continuous H_bar := by
    refine L.continuous.comp (hH.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (L.symm.continuous.comp (continuous_subtypeVal.comp continuous_snd))) ?_)
    rintro ⟨t, ⟨_, x, hx, rfl⟩⟩
    exact ⟨t.property, by simpa using hx⟩
  let K_prod : Set (unitInterval × C) := H_bar ⁻¹' {L p}
  have hK_prod : IsCompact K_prod := (isClosed_singleton.preimage hH_bar_cont).isCompact
  let A_amb : Set M_d := (Subtype.val ∘ Prod.snd) '' K_prod
  have hA_amb_compact : IsCompact A_amb :=
    hK_prod.image (continuous_subtypeVal.comp continuous_snd)
  have hA_amb_sub : A_amb ⊆ range (Subtype.val : U → M_d) := by
    rw [Subtype.range_coe]
    rintro _ ⟨⟨t, ⟨_, x, hxcl, rfl⟩⟩, hHx, rfl⟩
    simp only [K_prod, H_bar, mem_preimage, mem_singleton_iff,
      ContinuousLinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hHx
    refine ⟨x, ?_, rfl⟩
    by_contra hxΩ
    exact hne t.val t.property x (hΩ.frontier_eq ▸ ⟨hxcl, hxΩ⟩) hHx
  let A : Set U := Subtype.val ⁻¹' A_amb
  have hA : IsCompact A :=
    isCompact_preimage_of_isOpenEmbedding_subset_range U.isOpenEmbedding' hA_amb_compact hA_amb_sub
  let g₀ := opensRestrict U (continuousOn_conj_cle L hf₀)
  let g₁ := opensRestrict U (continuousOn_conj_cle L hf₁)
  have hg₀ : g₀ ⁻¹' {L p} ⊆ A := by
    rintro y hy
    rcases y.property with ⟨x, hx, hxy⟩
    exact ⟨((0 : unitInterval), ⟨y.val, x, subset_closure hx, hxy⟩), hy, rfl⟩
  have hg₁ : g₁ ⁻¹' {L p} ⊆ A := by
    rintro y hy
    rcases y.property with ⟨x, hx, hxy⟩
    exact ⟨((1 : unitInterval), ⟨y.val, x, subset_closure hx, hxy⟩), hy, rfl⟩
  have hdeg (g : C(U, M_d)) (hg : g ⁻¹' {L p} ⊆ A) :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg (finrank ℝ E)
        (oU.fundamentalClassOn hd hA) = oU.localDegree o hd g (L p) • (o (L p)).val := by
    have hc : IsCompact (g ⁻¹' {L p}) :=
      hA.of_isClosed_subset (isClosed_singleton.preimage g.continuous) hg
    rw [← oU.localHomologyMap_fundamentalClassOn_preimage_singleton o hd g hc,
      ← oU.localHomologyRestriction_fundamentalClassOn_of_subset hd hA hc hg,
      ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap]
  let F : g₀.Homotopy g₁ :=
    { toFun := fun ty ↦ L (H (ty.1.val, L.symm ty.2.val))
      continuous_toFun := L.continuous.comp (hH.comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (L.symm.continuous.comp (continuous_subtypeVal.comp continuous_snd)))
        fun ⟨t, y⟩ ↦ by
          rcases y.property with ⟨x, hx, hxy⟩
          exact ⟨t.property, by simpa [← hxy] using subset_closure hx⟩)
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have hmap : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g₀ hg₀ (finrank ℝ E) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g₁ hg₁ (finrank ℝ E) :=
    localHomologyMap_eq_of_homotopy (ModuleCat.of ℤ (ULift.{0} ℤ)) F
      (fun t y hyA hFty ↦ by
        rcases y.property with ⟨x, hx, hxy⟩
        exact hyA ⟨(t, ⟨y.val, x, subset_closure hx, hxy⟩), hFty, rfl⟩)
      hg₀ hg₁ (finrank ℝ E)
  have h := hdeg g₀ hg₀
  rw [hmap, hdeg g₁ hg₁] at h
  exact o.zsmul_left_injective hd (L p) h.symm

/-- **Affine (Poincaré–Bohl) homotopy invariance**: if the segment `(1 - t) • f x + t • g x` avoids
`p` on `frontier Ω` for all `t ∈ [0, 1]`, then `brouwerDegree f Ω p = brouwerDegree g Ω p`. -/
theorem brouwerDegree_eq_of_segment_ne {f g : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, (1 - t) • f x + t • g x ≠ p) :
    brouwerDegree f Ω p = brouwerDegree g Ω p := by
  have hH : ContinuousOn (fun tx : ℝ × E ↦ (1 - tx.1) • f tx.2 + tx.1 • g tx.2)
      (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
    ((continuousOn_const.sub continuousOn_fst).smul
      (hf.comp continuousOn_snd mapsTo_snd_prod)).add
      (continuousOn_fst.smul (hg.comp continuousOn_snd mapsTo_snd_prod))
  simpa using brouwerDegree_eq_of_homotopyOn hΩ hbdd hH hne

/-- **Rouché comparison**: if `‖g x - f x‖ < ‖f x - p‖` at every `x ∈ frontier Ω`, then
`brouwerDegree f Ω p = brouwerDegree g Ω p`. -/
theorem brouwerDegree_eq_of_norm_sub_lt {f g : E → E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hlt : ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - p‖) :
    brouwerDegree f Ω p = brouwerDegree g Ω p := by
  refine brouwerDegree_eq_of_segment_ne hΩ hbdd hf hg fun t ht x hx heq ↦ ?_
  have hsub : f x - p = -(t • (g x - f x)) := by
    calc
      f x - p = f x - ((1 - t) • f x + t • g x) := by rw [heq]
      _ = -(t • (g x - f x)) := by module
  have hle : ‖f x - p‖ ≤ ‖g x - f x‖ := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact (hlt x hx).not_ge hle

/-- **Radial ball perturbation**: if `0 < ρ`, `φ` is continuous on `closedBall x₀ ρ`, and
`‖φ x - x₀‖ < ρ` for all `x ∈ sphere x₀ ρ`, then
`brouwerDegree (fun x ↦ x - φ x) (ball x₀ ρ) 0 = 1`. -/
theorem brouwerDegree_sub_eq_one_of_norm_lt {φ : E → E} {x₀ : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hφ : ContinuousOn φ (closedBall x₀ ρ))
    (hlt : ∀ x ∈ sphere x₀ ρ, ‖φ x - x₀‖ < ρ) :
    brouwerDegree (fun x ↦ x - φ x) (ball x₀ ρ) 0 = 1 := by
  have hg : ContinuousOn (fun x ↦ x - φ x) (closure (ball x₀ ρ)) :=
    continuousOn_id.sub (hφ.mono closure_ball_subset_closedBall)
  have hf : ContinuousOn (fun x ↦ x - x₀) (closure (ball x₀ ρ)) :=
    (continuous_id.sub continuous_const).continuousOn
  rw [← brouwerDegree_eq_of_norm_sub_lt isOpen_ball isBounded_ball hf hg fun x hx ↦ ?_]
  · exact brouwerDegree_id_sub_const isOpen_ball (mem_ball_self hρ)
  · have hxs : x ∈ sphere x₀ ρ := frontier_ball_subset_sphere hx
    have hdiff : (x - φ x) - (x - x₀) = -(φ x - x₀) := by abel
    rw [hdiff, norm_neg, sub_zero, mem_sphere_iff_norm.1 hxs]
    exact hlt x hxs

end HomotopyAndRouche

/-! ### Regular-value Jacobian determinant sign formula -/

section RegularValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local index of `opensRestrict U hg` at a regular point `z : U` where `g` has invertible
Fréchet derivative `g'`. -/
private lemma localIndex_open_restrict_eq_sign_det {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (hd : finrank ℝ V = d)
    (o : HomologicalOrientation V V d) (U : Opens V) {g : V → V} (hg : ContinuousOn g U)
    {g' : V →L[ℝ] V} {z : U} (hderiv : HasFDerivAt g g' z.val) (hdet : g'.det ≠ 0) :
    (o.comap U.isOpenEmbedding').localIndex o (opensRestrict U hg) z = SignType.sign g'.det := by
  have hev := hderiv.eventually_ne (c := g z.val)
    ⟨_, (g'.toContinuousLinearEquivOfDetNeZero hdet).antilipschitzWith⟩
  obtain ⟨W₀, hW₀, hW₀o, hzW₀⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  let W : Set V := W₀ ∩ U
  have hWo : IsOpen W := hW₀o.inter U.isOpen
  have hzW : z.val ∈ W := ⟨hzW₀, z.property⟩
  have hWU : W ⊆ U := inter_subset_right
  have hW_iso : ∀ w ∈ W, g w = g z.val → w = z.val :=
    fun w hw hgw ↦ by_contra fun hne ↦ hW₀ w hw.1 hne hgw
  let W_U : Set U := Subtype.val ⁻¹' W
  have hW_Uo : IsOpen W_U := hWo.preimage continuous_subtypeVal
  have hzW_U : z ∈ W_U := hzW
  have hW_U_iso : ∀ w ∈ W_U, opensRestrict U hg w = g z.val → w = z :=
    fun w hw hgw ↦ Subtype.ext (hW_iso w.val hw hgw)
  rw [(o.comap U.isOpenEmbedding').localIndex_eq_iff o hd _ rfl hW_Uo hzW_U hW_U_iso]
  let eW : W_U ≃ₜ W :=
    { toFun := fun w ↦ ⟨w.val.val, w.property⟩
      invFun := fun w ↦ ⟨⟨w.val, hWU w.property⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.subtype_mk _).subtype_mk _) }
  have hcomp_emb : U.isOpenEmbedding'.comp hW_Uo.isOpenEmbedding_subtypeVal =
      hWo.isOpenEmbedding_subtypeVal.comp eW.isOpenEmbedding := rfl
  have horient : eW.isOpenEmbedding.localOrientationEquiv ⟨z, hzW_U⟩ d
      ((hW_Uo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzW_U⟩ d).symm
        ((o.comap U.isOpenEmbedding') z)) =
      (hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z.val, hzW⟩ d).symm (o z.val) := by
    change _ = (hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv (eW ⟨z,
      hzW_U⟩) d).symm (o z.val)
    apply (hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv (eW ⟨z, hzW_U⟩) d).injective
    rw [Equiv.apply_symm_apply, ← Equiv.trans_apply,
      IsOpenEmbedding.localOrientationEquiv_trans eW.isOpenEmbedding
        hWo.isOpenEmbedding_subtypeVal ⟨z, hzW_U⟩ d,
      ← hcomp_emb,
      ← IsOpenEmbedding.localOrientationEquiv_trans hW_Uo.isOpenEmbedding_subtypeVal
        U.isOpenEmbedding' ⟨z, hzW_U⟩ d,
      Equiv.trans_apply, Equiv.apply_symm_apply,
      HomologicalOrientation.localOrientationEquiv_comap_apply]
  have horient' : ((hW_Uo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzW_U⟩ d).symm
      ((o.comap U.isOpenEmbedding') z)).val =
      (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        eW.isOpenEmbedding ⟨z, hzW_U⟩ d).inv
        ((hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z.val,
          hzW⟩ d).symm (o z.val)).val := by
    rw [← horient, ← IsOpenEmbedding.coe_localOrientationEquiv_symm, Equiv.symm_apply_apply]
  have hτ := o.localIndex_addRight hd (g z.val - z.val) z.val
  rw [o.localIndex_eq_iff o hd _ (y := g z.val) (add_sub_cancel z.val (g z.val)) hWo hzW
    (fun w _ hgw ↦ by simpa using congrArg (· - (g z.val - z.val)) hgw)] at hτ
  have hderiv_map := localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (hWo.mem_nhds hzW) (hg.mono hWU) hderiv hdet hW_iso d
  have he2 : ContinuousMap.restrict W (ContinuousMap.addRight (g z.val - z.val)) =
      ⟨fun y : W ↦ g z.val + (y - z.val), by fun_prop⟩ :=
    ContinuousMap.ext fun y ↦ by
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_addRight, ContinuousMap.coe_mk]
      abel
  simp only [he2] at hτ
  rw [horient']
  have hsub_W_U : ((opensRestrict U hg).restrict W_U) ⁻¹' {g z.val} ⊆ {⟨z, hzW_U⟩} :=
    fun w hw ↦ mem_singleton_iff.2 (Subtype.ext (hW_U_iso w.val w.property
      (mem_singleton_iff.1 (by rwa [mem_preimage, ContinuousMap.restrict_apply] at hw))))
  have hw_sub : (⟨W.domRestrict g, (hg.mono hWU).domRestrict⟩ : C(W, V)) ⁻¹' {g z.val} ⊆
      {⟨z.val, hzW⟩} := fun w hw ↦ mem_singleton_iff.2 (Subtype.ext (hW_iso w.val w.property
        (mem_singleton_iff.1 (mem_preimage.1 hw))))
  have hlhs : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ((opensRestrict U hg).restrict W_U)
      hsub_W_U d
      ((localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        eW.isOpenEmbedding ⟨z, hzW_U⟩ d).inv
        ((hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z.val,
          hzW⟩ d).symm (o z.val)).val) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨W.domRestrict g, (hg.mono hWU).domRestrict⟩ : C(W, V)) hw_sub d
        ((hWo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z.val,
          hzW⟩ d).symm (o z.val)).val := by
    let jW : C(W_U, W) := ⟨eW, eW.isOpenEmbedding.continuous⟩
    have hpre_eW : jW ⁻¹' {⟨z.val, hzW⟩} ⊆ {⟨z, hzW_U⟩} := fun w hw ↦ by
      have hw0 : eW w = ⟨z.val, hzW⟩ := mem_singleton_iff.1 (mem_preimage.1 hw)
      have hw1 : w.val.val = z.val := congrArg (Subtype.val : W → V) hw0
      exact Subtype.ext (Subtype.ext hw1)
    have hg_fac : (opensRestrict U hg).restrict W_U =
        (⟨W.domRestrict g, (hg.mono hWU).domRestrict⟩ : C(W, V)).comp jW :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hg_fac _ d,
      ← localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) jW
        (⟨W.domRestrict g, (hg.mono hWU).domRestrict⟩ : C(W, V)) hpre_eW hw_sub d,
      ConcreteCategory.comp_apply]
    congr 1
    exact localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_apply
      (ModuleCat.of ℤ (ULift.{0} ℤ)) eW.isOpenEmbedding ⟨z, hzW_U⟩ hpre_eW d _
  exact hlhs.trans (by
    have hderiv_map' : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨W.domRestrict g, (hg.mono hWU).domRestrict⟩ : C(W, V)) hw_sub d = _ := hderiv_map
    simp only [hderiv_map', ModuleCat.hom_zsmul]
    exact congrArg ((SignType.sign g'.det : ℤ) • ·) (hτ.trans (one_smul _ _)))

/-- **Finiteness of regular fibers**: on a bounded open set `Ω` where `f` is continuous on
`closure Ω`, avoids `p` on `frontier Ω`, and has invertible Fréchet derivative at every zero in
`Ω`, the zero set `{x ∈ Ω | f x = p}` is finite. -/
theorem finite_zeros_of_hasFDerivAt {f : E → E} {f' : E → E →L[ℝ] E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω))
    (hp : p ∉ f '' frontier Ω)
    (hderiv : ∀ x ∈ Ω, f x = p → HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ Ω, f x = p → (f' x).det ≠ 0) :
    {x ∈ Ω | f x = p}.Finite := by
  refine (isCompact_zeros_of_notMem_image_frontier hΩ hbdd hf hp).finite
    (isDiscrete_iff_nhdsNE.2 fun x hx ↦ ?_)
  have hev := (hderiv x hx.1 hx.2).eventually_ne (c := f x)
    ⟨_, ((f' x).toContinuousLinearEquivOfDetNeZero (hdet x hx.1 hx.2)).antilipschitzWith⟩
  rw [inf_principal_eq_bot]
  filter_upwards [hev] with y hy hyZ
  exact hy (hyZ.2.trans hx.2.symm)

/-- **Regular-value Jacobian determinant sign formula**: if `Ω` is bounded and open, `f` is
continuous on `closure Ω` with `p ∉ f '' frontier Ω`, and at every `x ∈ Ω` with `f x = p` the map
`f` has Fréchet derivative `f' x` of nonzero determinant, then `brouwerDegree f Ω p` equals the sum
of `sign (det (f' x))` over `{x ∈ Ω | f x = p}`. -/
theorem brouwerDegree_eq_sum_sign_det {f : E → E} {f' : E → E →L[ℝ] E} {Ω : Set E} {p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω))
    (hp : p ∉ f '' frontier Ω)
    (hderiv : ∀ x ∈ Ω, f x = p → HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ Ω, f x = p → (f' x).det ≠ 0) :
    brouwerDegree f Ω p =
      ∑ x ∈ (finite_zeros_of_hasFDerivAt hΩ hbdd hf hp hderiv hdet).toFinset,
        (SignType.sign (f' x).det : ℤ) := by
  let L := toEuclideanFinrank E
  let o := stdEuclideanOrientation (finrank ℝ E)
  have hd := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E)
  have hfΩ : ContinuousOn f Ω := hf.mono subset_closure
  let M_d := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let U := cleImageOpens L hΩ
  let g_U := opensRestrict U (continuousOn_conj_cle L hfΩ)
  rw [brouwerDegree_eq_openDegreeWith hΩ hfΩ p L o, openDegreeWith_def]
  have hfinE := finite_zeros_of_hasFDerivAt hΩ hbdd hf hp hderiv hdet
  have hmemU (z : U) : g_U z = L p ↔ f (L.symm z.val) = p := by
    simp [g_U, opensRestrict, L.injective.eq_iff]
  have hzΩ (z : U) : L.symm z.val ∈ Ω := by
    rcases z.property with ⟨x, hx, hxy⟩
    rwa [← hxy, L.symm_apply_apply]
  have hfinU : (g_U ⁻¹' {L p}).Finite := by
    refine (hfinE.preimage (f :=
      fun z : U ↦ L.symm z.val) (fun z₁ _ z₂ _ hz ↦ Subtype.ext ?_)).subset
      fun z hz ↦ ⟨hzΩ z, (hmemU z).1 hz⟩
    simpa using congrArg L hz
  rw [(o.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex o hd hd g_U hfinU]
  refine Finset.sum_bij (fun (z : U) _ ↦ L.symm z.val) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finite.mem_toFinset] at hz ⊢
    exact ⟨hzΩ z, (hmemU z).1 hz⟩
  · intro z₁ _ z₂ _ hz
    exact Subtype.ext (by simpa using congrArg L hz)
  · intro x hx
    rw [Finite.mem_toFinset] at hx
    refine ⟨⟨L x, x, hx.1, rfl⟩, ?_, by simp⟩
    rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, hmemU]
    simpa using hx.2
  · intro z hz
    rw [Finite.mem_toFinset] at hz
    have hfz : f (L.symm z.val) = p := (hmemU z).1 hz
    have hxz : L.symm z.val ∈ Ω := hzΩ z
    let g' : M_d →L[ℝ] M_d :=
      (L : E →L[ℝ] M_d).comp ((f' (L.symm z.val)).comp (L.symm : M_d →L[ℝ] E))
    have hg'_deriv : HasFDerivAt (L ∘ f ∘ L.symm) g' z.val :=
      L.hasFDerivAt.comp z.val ((hderiv (L.symm z.val) hxz hfz).comp z.val L.symm.hasFDerivAt)
    have hg'_det : g'.det = (f' (L.symm z.val)).det :=
      LinearMap.det_conj (f' (L.symm z.val)).toLinearMap L.toLinearEquiv
    have hidx := localIndex_open_restrict_eq_sign_det hd o U
      (continuousOn_conj_cle L hfΩ) hg'_deriv (hg'_det ▸ hdet (L.symm z.val) hxz hfz)
    rwa [hg'_det] at hidx

/-- **Single regular zero formula**: if `x₀ ∈ Ω` is a zero of `f x = p`, is the unique solution of
`f x = p` in `closure Ω`, and `f` has Fréchet derivative `f'` at `x₀` with `f'.det ≠ 0`, then
`brouwerDegree f Ω p = SignType.sign f'.det`. -/
theorem brouwerDegree_eq_sign_det_of_unique {f : E → E} {f' : E →L[ℝ] E} {Ω : Set E} {x₀ p : E}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (closure Ω))
    (hx₀ : x₀ ∈ Ω) (hx₀p : f x₀ = p) (huniq : ∀ x ∈ closure Ω, f x = p → x = x₀)
    (hderiv : HasFDerivAt f f' x₀) (hdet : f'.det ≠ 0) :
    brouwerDegree f Ω p = SignType.sign f'.det := by
  have hp : p ∉ f '' frontier Ω := by
    rintro ⟨x, hx, hfx⟩
    rw [hΩ.frontier_eq] at hx
    exact hx.2 (huniq x hx.1 hfx ▸ hx₀)
  let F' : E → E →L[ℝ] E := fun _ ↦ f'
  have hderiv' : ∀ x ∈ Ω, f x = p → HasFDerivAt f (F' x) x := fun x hx hfx ↦ by
    dsimp only [F']
    rw [huniq x (subset_closure hx) hfx]
    exact hderiv
  have hdet' : ∀ x ∈ Ω, f x = p → (F' x).det ≠ 0 := fun _ _ _ ↦ hdet
  rw [brouwerDegree_eq_sum_sign_det hΩ hbdd hf hp hderiv' hdet']
  have hs : (finite_zeros_of_hasFDerivAt hΩ hbdd hf hp hderiv' hdet').toFinset = {x₀} := by
    ext x
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun hx ↦ huniq x (subset_closure hx.1) hx.2, fun h ↦ h ▸ ⟨hx₀, hx₀p⟩⟩
  rw [hs, Finset.sum_singleton]

end RegularValue

/-! ### Planar benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarBenchmarks

/-- **Planar antipodal benchmark**: on `EuclideanSpace ℝ (Fin 2)`, the antipodal map `x ↦ -x` has
Brouwer degree `1` on the unit ball `Metric.ball 0 1` at `0`. -/
theorem brouwerDegree_neg_ball_fin_two :
    brouwerDegree (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) (ball 0 1) 0 = 1 := by
  have hdet : (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 1 := by
    have hsmul : ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap) =
        (-1 : ℝ) • LinearMap.id := by
      ext x; simp
    rw [ContinuousLinearMap.det, hsmul, LinearMap.det_smul, finrank_euclideanSpace_fin,
      LinearMap.det_id]
    norm_num
  have h := brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
    continuous_neg.continuousOn (mem_ball_self zero_lt_one) neg_zero
    (fun x _ hx ↦ neg_eq_zero.1 hx) (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).neg
    (by rw [hdet]; exact one_ne_zero)
  rw [h, hdet]
  simp

/-- **Planar reflection benchmark**: on `EuclideanSpace ℝ (Fin 2)`, the coordinate reflection
`(x₀, x₁) ↦ (x₀, -x₁)` has Brouwer degree `-1` on the unit ball `Metric.ball 0 1` at `0`. -/
theorem brouwerDegree_planarReflection_ball :
    brouwerDegree (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, -x 1]) (ball 0 1) 0 =
      -1 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [v] at h1
  let r : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ℝ ∙ v)ᗮ.reflection.toContinuousLinearMap
  have hr_eq : ∀ x : EuclideanSpace ℝ (Fin 2), r x = WithLp.toLp 2 ![x 0, -x 1] := by
    intro x
    have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • v := by
      ext i
      fin_cases i <;> simp [v]
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [v, EuclideanSpace.inner_single_right]
    calc
      r x = (ℝ ∙ v)ᗮ.reflection (x 0 • EuclideanSpace.single 0 1 + x 1 • v) :=
        congrArg (ℝ ∙ v)ᗮ.reflection hx
      _ = x 0 • (ℝ ∙ v)ᗮ.reflection (EuclideanSpace.single 0 1) +
            x 1 • (ℝ ∙ v)ᗮ.reflection v := by simp [map_add, map_smul]
      _ = x 0 • EuclideanSpace.single 0 1 + x 1 • (-v) := by
        rw [Submodule.reflection_mem_subspace_eq_self h0,
          Submodule.reflection_orthogonalComplement_singleton_eq_neg v]
      _ = WithLp.toLp 2 ![x 0, -x 1] := by
        ext i
        fin_cases i <;> simp [v]
  have hdet : r.det = -1 := by
    have hr' : (r : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (ℝ ∙ v)ᗮ.reflection.toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [ContinuousLinearMap.det, hr', Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hv, pow_one]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, -x 1]) = r :=
    funext fun x ↦ (hr_eq x).symm
  rw [hfun]
  have h := brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball r.continuous.continuousOn
    (mem_ball_self zero_lt_one) (map_zero r)
    (fun x _ hx ↦ (r.toContinuousLinearEquivOfDetNeZero (by rw [hdet]; norm_num)).map_eq_zero_iff.1
      hx)
    r.hasFDerivAt (by rw [hdet]; norm_num)
  rw [h, hdet]
  simp

end PlanarBenchmarks

end TauCeti
