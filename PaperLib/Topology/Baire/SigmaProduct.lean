module

public import PaperLib.Topology.Baire.BanachCategory
public import PaperLib.Topology.Baire.StrongChoquet
public import PaperLib.Topology.Compactness.CorsonSigma
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Local-to-Global Residuality, Open Surjections, Hereditarily Baire Spaces, and $\Sigma$-Products

This module develops four pillars of infinite-dimensional Baire category theory:

1. **Local-to-global residuality and dense-$G_\delta$ gluing**
   (`mem_residual_of_forall_exists_open`, `exists_isGδ_dense_subset_of_open_cover`): via
   `isLocallyMeagre_iff_isMeagre`, open-neighborhood residuality implies global residuality, and
   locally dense $G_\delta$ subsets along an open cover of a Baire space patch into a global dense
   $G_\delta$ subset.
2. **Open continuous surjections and Hausdorff–Sierpiński $G_\delta$ selection**
   (`IsOpenMap.baireSpace`, `IsOpenMap.exists_isGδ_dense_subset_of_preimage`,
   `IsOpenMap.exists_isGδ_dense_subset_of_preimage_t0`): open continuous surjections preserve
   `BaireSpace` and push dense $G_\delta$ preimages in completely pseudometrizable domains down to
   dense $G_\delta$ subsets of `Inseparable`-saturated sets in regular targets.
3. **Hereditarily Baire spaces, Choquet products, and Chaber–Pol $\Sigma$-products**
   (`TopologicalSpace.IsHereditarilyBaireSpace`, `BaireSpace.prod_of_isChoquetSpace`,
   `TopologicalSpace.IsStrongChoquetSpace.pi`,
   `TopologicalSpace.IsStrongChoquetSpace.corsonSigmaProduct`,
   `TopologicalSpace.IsHereditarilyBaireSpace.corsonSigmaProduct_of_completelyPseudoMetrizable`):
   products of Baire spaces with Choquet spaces are Baire; products and Corson $\Sigma$-products of
   strong Choquet spaces are strong Choquet; and closed subspaces of Corson $\Sigma$-products of
   completely pseudometrizable spaces are strong Choquet (Chaber–Pol, 2005), hence Baire.
4. **Linear and locally convex $\Sigma$-products** (`Submodule.sigmaProduct`,
   `Submodule.sigmaProductProj`, `Submodule.sigmaProductSingle`): the countable-support submodule
   $\Sigma_{i \in \iota} E_i \subseteq \prod_{i \in \iota} E_i$ admits open coordinate projections,
   von Neumann bounded lifting, local convexity, and strong Choquet / hereditarily Baire
   permanence, witnessed on $\Sigma_{t \in \mathbb{R}} \mathbb{R} \subsetneq \mathbb{R}^\mathbb{R}$
   and contrasted with counterexamples on $\mathbb{Q}$ and $\mathbb{R}^2$.

## Main declarations

- `mem_residual_of_forall_exists_open`, `exists_isGδ_dense_subset_of_open_cover`,
  `IsOpenMap.baireSpace`, `IsOpenMap.exists_isGδ_dense_subset_of_preimage`,
  `IsOpenMap.exists_isGδ_dense_subset_of_preimage_t0`.
- `TopologicalSpace.IsHereditarilyBaireSpace`, `BaireSpace.prod_of_isChoquetSpace`,
  `TopologicalSpace.isStrongChoquetSpace_of_countable_diff`,
  `TopologicalSpace.IsStrongChoquetSpace.pi`,
  `TopologicalSpace.IsStrongChoquetSpace.corsonSigmaProduct`,
  `IsClosed.isStrongChoquetSpace_corsonSigmaProduct`,
  `TopologicalSpace.IsHereditarilyBaireSpace.corsonSigmaProduct_of_completelyPseudoMetrizable`.
- `Submodule.sigmaProduct`, `Submodule.sigmaProductProj`, `Submodule.sigmaProductSingle`,
  `Submodule.isOpenMap_sigmaProductProj`, `Submodule.isVonNBounded_image_sigmaProductSingle`,
  `Submodule.locallyConvexSpace_sigmaProduct`, `Submodule.instIsStrongChoquetSpaceSigmaProduct`,
  `Submodule.instIsHereditarilyBaireSpaceSigmaProduct`.

## References

* Jerzy Kakol, Arkady Leiderman, *On the product of Weak Asplund locally convex spaces*,
  arXiv:2412.10221 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped Topology Pointwise

/-! ### Local-to-global residuality and dense-$G_\delta$ localization -/

section LocalToGlobalResidual

variable {Z : Type*} [TopologicalSpace Z]

/-- **Local-to-global residuality**: if every point $z \in Z$ admits an open neighborhood $U$ in $Z$
on which $\{x : U \mid x.1 \in \Omega\}$ is residual in $U$, then $\Omega$ is residual in $Z$. -/
theorem mem_residual_of_forall_exists_open {Ω : Set Z}
    (h : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ {x : U | x.val ∈ Ω} ∈ residual U) :
    Ω ∈ residual Z := by
  have hloc : IsLocallyMeagre Ωᶜ := isLocallyMeagre_iff_exists_isOpen.mpr fun z _ ↦ by
    obtain ⟨U, hUo, hzU, hUres⟩ := h z
    let m : Set U := {x : U | x.val ∈ Ω}ᶜ
    have hm : IsMeagre m := by simpa [IsMeagre, m] using hUres
    have himg : Subtype.val '' m = U ∩ Ωᶜ := Set.ext fun w ↦
      ⟨fun ⟨⟨_, hxU⟩, hxm, rfl⟩ ↦ ⟨hxU, hxm⟩, fun ⟨hwU, hwΩ⟩ ↦ ⟨⟨w, hwU⟩, hwΩ, rfl⟩⟩
    exact ⟨U, hUo, hzU, himg ▸ hm.image_val⟩
  have hmeagre : IsMeagre Ωᶜ := isLocallyMeagre_iff_isMeagre.mp hloc
  simpa [IsMeagre] using hmeagre

/-- **Open-cover residuality**: if $\mathcal{U}$ is an open cover of $Z$ and the trace of $\Omega$
on every $U \in \mathcal{U}$ is residual in $U$, then $\Omega$ is residual in $Z$. -/
theorem mem_residual_of_open_cover {Ω : Set Z} {𝒰 : Set (Set Z)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : ⋃₀ 𝒰 = Set.univ)
    (h : ∀ U ∈ 𝒰, {x : U | x.val ∈ Ω} ∈ residual U) : Ω ∈ residual Z :=
  mem_residual_of_forall_exists_open fun z ↦
    let ⟨U, hU𝒰, hzU⟩ := mem_sUnion.mp (h𝒰_cov.symm ▸ mem_univ z)
    ⟨U, h𝒰_open U hU𝒰, hzU, h U hU𝒰⟩

/-- **Neighborhood dense-$G_\delta$ localization on Baire spaces**: if $Z$ is a Baire space and
every point $z \in Z$ admits an open neighborhood $U$ carrying a dense $G_\delta$ subset
$G \subseteq U$ mapped into $\Omega$, then $\Omega$ contains a global dense $G_\delta$ subset of
$Z$. -/
theorem exists_isGδ_dense_subset_of_forall_exists_open [BaireSpace Z] {Ω : Set Z}
    (h : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∃ G : Set U, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, x.val ∈ Ω) :
    ∃ G₀ : Set Z, IsGδ G₀ ∧ Dense G₀ ∧ G₀ ⊆ Ω := by
  have hres : Ω ∈ residual Z := mem_residual_of_forall_exists_open fun z ↦
    let ⟨U, hUo, hzU, G, hGδ, hGd, hGΩ⟩ := h z
    ⟨U, hUo, hzU, mem_of_superset (residual_of_dense_Gδ hGδ hGd) hGΩ⟩
  obtain ⟨G₀, hG₀Ω, hG₀δ, hG₀d⟩ := mem_residual.mp hres
  exact ⟨G₀, hG₀δ, hG₀d, hG₀Ω⟩

/-- **Open-cover dense-$G_\delta$ localization on Baire spaces**: if $Z$ is a Baire space,
$\mathcal{U}$ is an open cover of $Z$, and every $U \in \mathcal{U}$ carries a dense $G_\delta$
subset $G \subseteq U$ mapped into $\Omega$, then $\Omega$ contains a global dense $G_\delta$
subset of $Z$. -/
theorem exists_isGδ_dense_subset_of_open_cover [BaireSpace Z] {Ω : Set Z} {𝒰 : Set (Set Z)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : ⋃₀ 𝒰 = Set.univ)
    (h : ∀ U ∈ 𝒰, ∃ G : Set U, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, x.val ∈ Ω) :
    ∃ G₀ : Set Z, IsGδ G₀ ∧ Dense G₀ ∧ G₀ ⊆ Ω :=
  exists_isGδ_dense_subset_of_forall_exists_open fun z ↦
    let ⟨U, hU𝒰, hzU⟩ := mem_sUnion.mp (h𝒰_cov.symm ▸ mem_univ z)
    ⟨U, h𝒰_open U hU𝒰, hzU, h U hU𝒰⟩

end LocalToGlobalResidual

/-! ### Open continuous surjections and Hausdorff–Sierpiński $G_\delta$ image selection -/

section OpenSurjectionSelection

private lemma exists_tendsto_mem_closedBall_of_nested {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {c : ℕ → X} {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_le : ∀ n, r n ≤ (1 / 2 : ℝ) ^ (n + 1))
    (hnest : ∀ n, Metric.closedBall (c (n + 1)) (r (n + 1)) ⊆ Metric.ball (c n) (r n)) :
    ∃ x_star : X, Tendsto c atTop (𝓝 x_star) ∧ ∀ n, x_star ∈ Metric.closedBall (c n) (r n) := by
  have hdist : ∀ n, dist (c n) (c (n + 1)) ≤ (1 : ℝ) / 2 / 2 ^ n := fun n ↦ by
    have hmem := Metric.ball_subset_closedBall
      (hnest n (Metric.mem_closedBall_self (hr_pos (n + 1)).le))
    rw [Metric.mem_closedBall, dist_comm] at hmem
    refine hmem.trans ((hr_le n).trans ?_)
    exact (by rw [one_div_pow]; field_simp; ring : (1 / 2 : ℝ) ^ (n + 1) = (1 : ℝ) / 2 / 2 ^ n).le
  obtain ⟨x_star, hx_star⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  have hnest_le : ∀ n m, n ≤ m →
      Metric.closedBall (c m) (r m) ⊆ Metric.closedBall (c n) (r n) :=
    fun n ↦ Nat.le_induction Subset.rfl fun m _ ih ↦
      ((hnest m).trans Metric.ball_subset_closedBall).trans ih
  exact ⟨x_star, hx_star, fun n ↦ Metric.isClosed_closedBall.mem_of_tendsto hx_star <|
    (eventually_ge_atTop n).mono fun m hm ↦
      hnest_le n m hm (Metric.mem_closedBall_self (hr_pos m).le)⟩

/-- Every continuous open surjective image of a Baire space is a Baire space. -/
theorem IsOpenMap.baireSpace {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    (hf_surj : Surjective f) : BaireSpace Y :=
  IsOpenQuotientMap.baireSpace ⟨hf_surj, hf_cont, hf_open⟩

private def hsAdmissibleTile {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (f : X → Y) (V₀ : Set Y) (B₀ U : Set X) (rMax : ℝ) (V : Set Y) : Prop :=
  IsOpen V ∧ V.Nonempty ∧ V ⊆ V₀ ∧ ∃ (c : X) (r : ℝ), 0 < r ∧ r ≤ rMax ∧
    Metric.closedBall c r ⊆ B₀ ∩ U ∧ closure V ⊆ f '' Metric.ball c r

private lemma exists_disjoint_hsTile_family {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] [RegularSpace Y] {f : X → Y} (hf_open : IsOpenMap f)
    (hf_cont : Continuous f) {V₀ : Set Y} {B₀ U : Set X} (hB₀_open : IsOpen B₀)
    (hV₀_sub : V₀ ⊆ f '' B₀) (hU_open : IsOpen U)
    (hU_dense : ∀ O : Set X, IsOpen O → O.Nonempty → O ⊆ B₀ → (O ∩ U).Nonempty)
    {rMax : ℝ} (hrMax : 0 < rMax) :
    ∃ 𝒯 : Set (Set Y), (∀ V ∈ 𝒯, hsAdmissibleTile f V₀ B₀ U rMax V) ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ O : Set Y, IsOpen O → O.Nonempty → O ⊆ V₀ → (O ∩ ⋃₀ 𝒯).Nonempty) := by
  let Fam : Set (Set (Set Y)) :=
    {𝒯 | (∀ V ∈ 𝒯, hsAdmissibleTile f V₀ B₀ U rMax V) ∧ 𝒯.PairwiseDisjoint id}
  obtain ⟨𝒯, h𝒯_max⟩ := zorn_subset Fam fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨fun V ⟨t, htc, hVt⟩ ↦ (hc htc).1 V hVt, ?_⟩,
      fun t htc ↦ subset_sUnion_of_mem htc⟩
    rintro V₁ ⟨t₁, ht₁, hV₁⟩ V₂ ⟨t₂, ht₂, hV₂⟩ hne
    exact (hchain.total ht₁ ht₂).elim (fun hle ↦ (hc ht₂).2 (hle hV₁) hV₂ hne)
      fun hle ↦ (hc ht₁).2 hV₁ (hle hV₂) hne
  refine ⟨𝒯, h𝒯_max.prop.1, h𝒯_max.prop.2, fun O hO_open ⟨y₀, hy₀O⟩ hO_sub ↦ ?_⟩
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  obtain ⟨x₀, hx₀B, rfl⟩ := hV₀_sub (hO_sub hy₀O)
  have hO'_open : IsOpen (B₀ ∩ f ⁻¹' O) := hB₀_open.inter (hO_open.preimage hf_cont)
  obtain ⟨c, ⟨hcB₀, hcO⟩, hcU⟩ :=
    hU_dense (B₀ ∩ f ⁻¹' O) hO'_open ⟨x₀, hx₀B, hy₀O⟩ inter_subset_left
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO'_open.inter hU_open) c ⟨⟨hcB₀, hcO⟩, hcU⟩
  let r : ℝ := min (ε / 2) rMax
  have hr_pos : 0 < r := lt_min (half_pos hε) hrMax
  have hcball_sub : Metric.closedBall c r ⊆ B₀ ∩ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans
      (hball.trans fun _ hz ↦ ⟨hz.1.1, hz.2⟩)
  let W : Set Y := O ∩ f '' Metric.ball c r
  have hW_nhds : W ∈ 𝓝 (f c) := (hO_open.inter (hf_open _ Metric.isOpen_ball)).mem_nhds
    ⟨hcO, c, Metric.mem_ball_self hr_pos, rfl⟩
  obtain ⟨F, hF_nhds, hF_closed, hFW⟩ := exists_mem_nhds_isClosed_subset hW_nhds
  let V : Set Y := interior F
  have hclV : closure V ⊆ W :=
    (closure_mono interior_subset).trans (hF_closed.closure_eq.symm ▸ hFW)
  have hVO : V ⊆ O := subset_closure.trans (hclV.trans inter_subset_left)
  have hV_adm : hsAdmissibleTile f V₀ B₀ U rMax V :=
    ⟨isOpen_interior, ⟨f c, mem_interior_iff_mem_nhds.mpr hF_nhds⟩, hVO.trans hO_sub,
      c, r, hr_pos, min_le_right _ _, hcball_sub, hclV.trans inter_subset_right⟩
  have hV_disj : ∀ W' ∈ 𝒯, Disjoint V W' := fun W' hW'𝒯 ↦
    disjoint_iff_inter_eq_empty.mpr <| eq_empty_of_subset
      (inter_subset_inter hVO (subset_sUnion_of_mem hW'𝒯)) h_empty
  have hV_notMem : V ∉ 𝒯 := fun hV𝒯 ↦
    let ⟨y, hy⟩ := hV_adm.2.1; disjoint_left.mp (hV_disj V hV𝒯) hy hy
  have hins : insert V 𝒯 ∈ Fam :=
    ⟨fun W' hW' ↦ (mem_insert_iff.mp hW').elim (fun hEq ↦ hEq ▸ hV_adm) (h𝒯_max.prop.1 W'),
      pairwiseDisjoint_insert.mpr ⟨h𝒯_max.prop.2, fun W' hW'𝒯 _ ↦ hV_disj W' hW'𝒯⟩⟩
  exact hV_notMem (h𝒯_max.eq_of_subset hins (subset_insert V 𝒯) ▸ mem_insert V 𝒯)

private structure HSTileLevel {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (f : X → Y) (D : Set Y) (U : Set X) (rMax : ℝ) where
  tiles : Set (Set Y)
  balls : ∀ V ∈ tiles, X × ℝ
  tile_props : ∀ (V) (hV : V ∈ tiles), IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧
    0 < (balls V hV).2 ∧ (balls V hV).2 ≤ rMax ∧
    Metric.closedBall (balls V hV).1 (balls V hV).2 ⊆ f ⁻¹' D ∩ U ∧
    closure V ⊆ f '' Metric.ball (balls V hV).1 (balls V hV).2
  pairwiseDisjoint : tiles.PairwiseDisjoint id
  dense_in_D : ∀ O : Set Y, IsOpen O → O.Nonempty → O ⊆ D → (O ∩ ⋃₀ tiles).Nonempty

/-- **Hausdorff–Sierpiński dense-$G_\delta$ selection under open surjections**: let $X$ be a
completely pseudometrizable space, $Y$ be a regular space, and $f : X \to Y$ be a continuous, open,
surjective map. Let $D \subseteq Y$ be open and $\Omega \subseteq Y$ be saturated with respect to
`Inseparable` on $D$. If $\{x : f^{-1}(D) \mid f(x) \in \Omega\}$ contains a dense $G_\delta$
subset of $f^{-1}(D)$, then $\{y : D \mid y \in \Omega\}$ contains a dense $G_\delta$ subset of
$D$. -/
theorem IsOpenMap.exists_isGδ_dense_subset_of_preimage
    {X Y : Type*} [TopologicalSpace X] [IsCompletelyPseudoMetrizableSpace X]
    [TopologicalSpace Y] [RegularSpace Y] {f : X → Y}
    (hf_open : IsOpenMap f) (hf_cont : Continuous f) (hf_surj : Surjective f)
    {D Ω : Set Y} (hD_open : IsOpen D)
    (hΩ_sat : ∀ y₁ ∈ D, ∀ y₂ ∈ D, Inseparable y₁ y₂ → (y₁ ∈ Ω ↔ y₂ ∈ Ω))
    (hpre : ∃ G' : Set (f ⁻¹' D), IsGδ G' ∧ Dense G' ∧ ∀ x ∈ G', f x.val ∈ Ω) :
    ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ y ∈ G, y.val ∈ Ω := by
  classical
  let _ := upgradeIsCompletelyPseudoMetrizable X
  have _ : BaireSpace Y := hf_open.baireSpace hf_cont hf_surj
  have _ : BaireSpace D := hD_open.baireSpace
  have hpreD_open : IsOpen (f ⁻¹' D) := hD_open.preimage hf_cont
  obtain ⟨G', hG'δ, hG'd, hG'Ω⟩ := hpre
  obtain ⟨u, hu_open, hG'_eq⟩ := hG'δ.eq_iInter_nat
  let U : ℕ → Set X := fun n ↦ Subtype.val '' (u n)
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ hpreD_open.isOpenMap_subtypeVal (u n) (hu_open n)
  have hU_dense : ∀ (n : ℕ) (O : Set X),
      IsOpen O → O.Nonempty → O ⊆ f ⁻¹' D → (O ∩ U n).Nonempty := fun n O hOo ⟨x₀, hx₀O⟩ hOpre ↦ by
    obtain ⟨z, hzO, hzu⟩ := (hG'd.mono (hG'_eq ▸ iInter_subset u n)).inter_open_nonempty
      (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtypeVal) ⟨⟨x₀, hOpre hx₀O⟩, hx₀O⟩
    exact ⟨z.val, hzO, ⟨z, hzu, rfl⟩⟩
  have hBase : HSTileLevel f D (U 0) ((1 / 2 : ℝ) ^ 1) := by
    have hD_sub : D ⊆ f '' (f ⁻¹' D) := fun y hy ↦
      let ⟨x, hx⟩ := hf_surj y; ⟨x, by simpa [hx] using hy, hx⟩
    let hex := exists_disjoint_hsTile_family hf_open hf_cont hpreD_open hD_sub (hU_open 0)
      (hU_dense 0) (rMax := (1 / 2 : ℝ) ^ 1) (by positivity)
    let hA := hex.choose_spec.1
    exact { tiles := hex.choose
            balls := fun V hV ↦ ((hA V hV).2.2.2.choose, (hA V hV).2.2.2.choose_spec.choose)
            tile_props := fun V hV ↦ let hs := (hA V hV).2.2.2.choose_spec.choose_spec
              ⟨(hA V hV).1, (hA V hV).2.1, (hA V hV).2.2.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
            pairwiseDisjoint := hex.choose_spec.2.1, dense_in_D := hex.choose_spec.2.2 }
  have hStep : ∀ (n : ℕ) (L : HSTileLevel f D (U n) ((1 / 2 : ℝ) ^ (n + 1))),
      { L' : HSTileLevel f D (U (n + 1)) ((1 / 2 : ℝ) ^ (n + 2)) //
        ∀ (W) (hW : W ∈ L'.tiles), ∃ (V : Set Y) (hV : V ∈ L.tiles), W ⊆ V ∧
          Metric.closedBall (L'.balls W hW).1 (L'.balls W hW).2 ⊆
            Metric.ball (L.balls V hV).1 (L.balls V hV).2 } := fun n L ↦ by
    have href : ∀ (V : Set Y) (hV : V ∈ L.tiles), ∃ 𝒯 : Set (Set Y),
        (∀ W ∈ 𝒯, hsAdmissibleTile f V (Metric.ball (L.balls V hV).1 (L.balls V hV).2)
          (U (n + 1)) ((1 / 2 : ℝ) ^ (n + 2)) W) ∧ 𝒯.PairwiseDisjoint id ∧
        (∀ O : Set Y, IsOpen O → O.Nonempty → O ⊆ V → (O ∩ ⋃₀ 𝒯).Nonempty) := fun V hV ↦ by
      have hb_pre : Metric.ball (L.balls V hV).1 (L.balls V hV).2 ⊆ f ⁻¹' D :=
        Metric.ball_subset_closedBall.trans (((L.tile_props V hV).2.2.2.2.2.1).trans
          inter_subset_left)
      exact exists_disjoint_hsTile_family hf_open hf_cont Metric.isOpen_ball
        (subset_closure.trans (L.tile_props V hV).2.2.2.2.2.2) (hU_open (n + 1))
        (fun O hOo hOne hOB ↦ hU_dense (n + 1) O hOo hOne (hOB.trans hb_pre)) (by positivity)
    let subFam : ∀ (V : Set Y), V ∈ L.tiles → Set (Set Y) := fun V hV ↦ (href V hV).choose
    let tiles' : Set (Set Y) := ⋃ (V : Set Y) (hV : V ∈ L.tiles), subFam V hV
    have hpar : ∀ W ∈ tiles', ∃ (V : Set Y) (hV : V ∈ L.tiles), W ∈ subFam V hV :=
      fun W hW ↦ by simpa [tiles'] using hW
    let pV : ∀ W ∈ tiles', Set Y := fun W hW ↦ (hpar W hW).choose
    let pM : ∀ (W) (hW : W ∈ tiles'), pV W hW ∈ L.tiles := fun W hW ↦ (hpar W hW).choose_spec.choose
    have hadm : ∀ (W) (hW : W ∈ tiles'), hsAdmissibleTile f (pV W hW)
        (Metric.ball (L.balls (pV W hW) (pM W hW)).1 (L.balls (pV W hW) (pM W hW)).2)
        (U (n + 1)) ((1 / 2 : ℝ) ^ (n + 2)) W :=
      fun W hW ↦ (href (pV W hW) (pM W hW)).choose_spec.1 W (hpar W hW).choose_spec.choose_spec
    refine ⟨{
      tiles := tiles'
      balls := fun W hW ↦ ((hadm W hW).2.2.2.choose, (hadm W hW).2.2.2.choose_spec.choose)
      tile_props := fun W hW ↦ by
        have hs := (hadm W hW).2.2.2.choose_spec.choose_spec
        have hb_pre : Metric.ball (L.balls (pV W hW) (pM W hW)).1
            (L.balls (pV W hW) (pM W hW)).2 ⊆ f ⁻¹' D := Metric.ball_subset_closedBall.trans
          (((L.tile_props _ (pM W hW)).2.2.2.2.2.1).trans inter_subset_left)
        exact ⟨(hadm W hW).1, (hadm W hW).2.1,
          (hadm W hW).2.2.1.trans (L.tile_props _ (pM W hW)).2.2.1, hs.1, hs.2.1,
          hs.2.2.1.trans (inter_subset_inter_left _ hb_pre), hs.2.2.2⟩
      pairwiseDisjoint := fun W₁ hW₁ W₂ hW₂ hne ↦ by
        obtain ⟨V₁, hV₁, hW₁in⟩ := hpar W₁ hW₁; obtain ⟨V₂, hV₂, hW₂in⟩ := hpar W₂ hW₂
        by_cases hVV : V₁ = V₂
        · subst hVV; exact (href V₁ hV₁).choose_spec.2.1 hW₁in hW₂in hne
        · exact (L.pairwiseDisjoint hV₁ hV₂ hVV).mono
            (((href V₁ hV₁).choose_spec.1 W₁ hW₁in).2.2.1)
            (((href V₂ hV₂).choose_spec.1 W₂ hW₂in).2.2.1)
      dense_in_D := fun O hOo hOne hOD ↦ by
        obtain ⟨z, hzO, hzU⟩ := L.dense_in_D O hOo hOne hOD
        obtain ⟨V, hV, hzV⟩ := mem_sUnion.mp hzU
        obtain ⟨w, hwOV, hwSub⟩ := (href V hV).choose_spec.2.2 (O ∩ V)
          (hOo.inter (L.tile_props V hV).1) ⟨z, hzO, hzV⟩ inter_subset_right
        obtain ⟨W, hWsub, hwW⟩ := mem_sUnion.mp hwSub
        exact ⟨w, hwOV.1, mem_sUnion.mpr ⟨W, mem_iUnion₂.mpr ⟨V, hV, hWsub⟩, hwW⟩⟩
    }, fun W hW ↦ ⟨pV W hW, pM W hW, (hadm W hW).2.2.1,
      (hadm W hW).2.2.2.choose_spec.choose_spec.2.2.1.trans inter_subset_left⟩⟩
  let seqAux : ∀ n : ℕ, HSTileLevel f D (U n) ((1 / 2 : ℝ) ^ (n + 1)) :=
    Nat.rec hBase fun n L ↦ (hStep n L).val
  let w : ℕ → Set D := fun n ↦ {y : D | y.val ∈ ⋃₀ (seqAux n).tiles}
  have hw_open : ∀ n, IsOpen (w n) := fun n ↦
    (isOpen_sUnion fun V hV ↦ ((seqAux n).tile_props V hV).1).preimage continuous_subtypeVal
  have hw_dense : ∀ n, Dense (w n) := fun n ↦ dense_iff_inter_open.mpr fun o ho_open ⟨y₀, hy₀⟩ ↦ by
    obtain ⟨_, ⟨y, hyo, rfl⟩, hzU⟩ := (seqAux n).dense_in_D (Subtype.val '' o)
      (hD_open.isOpenMap_subtypeVal o ho_open) ⟨y₀.val, y₀, hy₀, rfl⟩ (Subtype.coe_image_subset D o)
    exact ⟨y, hyo, hzU⟩
  refine ⟨⋂ n, w n, IsGδ.iInter_of_isOpen hw_open, dense_iInter_of_isOpen_nat hw_open hw_dense,
    fun y hy ↦ ?_⟩
  choose V hV_mem hy_V using fun n ↦ mem_sUnion.mp (mem_iInter.mp hy n)
  let c : ℕ → X := fun n ↦ ((seqAux n).balls (V n) (hV_mem n)).1
  let r : ℕ → ℝ := fun n ↦ ((seqAux n).balls (V n) (hV_mem n)).2
  have hr_pos : ∀ n, 0 < r n := fun n ↦ ((seqAux n).tile_props (V n) (hV_mem n)).2.2.2.1
  have hr_le : ∀ n, r n ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ ((seqAux n).tile_props (V n) (hV_mem n)).2.2.2.2.1
  have hnest : ∀ n, Metric.closedBall (c (n + 1)) (r (n + 1)) ⊆ Metric.ball (c n) (r n) :=
    fun n ↦ by
      obtain ⟨V', hV'mem, hsubV, hsubBall⟩ :=
          (hStep n (seqAux n)).property (V (n + 1)) (hV_mem (n + 1))
      have hEq : V' = V n := by
        by_contra hne
        exact disjoint_left.mp ((seqAux n).pairwiseDisjoint hV'mem (hV_mem n) hne)
          (hsubV (hy_V (n + 1))) (hy_V n)
      subst hEq; exact hsubBall
  obtain ⟨x_star, _, hx_star_cball⟩ := exists_tendsto_mem_closedBall_of_nested hr_pos hr_le hnest
  have hx_star_U : ∀ n, x_star ∈ f ⁻¹' D ∩ U n := fun n ↦
    ((seqAux n).tile_props (V n) (hV_mem n)).2.2.2.2.2.1 (hx_star_cball n)
  have hx_star_D : x_star ∈ f ⁻¹' D := (hx_star_U 0).1
  have hx_star_G' : (⟨x_star, hx_star_D⟩ : f ⁻¹' D) ∈ G' := hG'_eq ▸ mem_iInter.mpr fun n ↦ by
    obtain ⟨z, hzu, hzeq⟩ := (hx_star_U n).2
    exact (Subtype.ext hzeq : z = ⟨x_star, hx_star_D⟩) ▸ hzu
  choose xn hxn_ball hfxn using fun n ↦
    ((seqAux n).tile_props (V n) (hV_mem n)).2.2.2.2.2.2 (subset_closure (hy_V n))
  have hxn_lim : Tendsto xn atTop (𝓝 x_star) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpow_lt : (1 / 2 : ℝ) ^ n < ε := by
      simpa [Real.dist_eq, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ n)] using hN n hn
    have hd1 : dist (xn n) (c n) < r n := Metric.mem_ball.mp (hxn_ball n)
    have hd2 : dist (c n) x_star ≤ r n := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hx_star_cball n)
    have h2r : 2 * r n ≤ (1 / 2 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_left (hr_le n) (by positivity)).trans
        (by ring : 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n).le
    linarith [dist_triangle (xn n) (c n) x_star]
  have hlim1 : Tendsto (fun n ↦ f (xn n)) atTop (𝓝 y.val) := by
    simpa only [hfxn] using (tendsto_const_nhds (x := y.val) (f := atTop))
  have hinsep : Inseparable y.val (f x_star) :=
    tendsto_nhds_unique_inseparable hlim1 (hf_cont.continuousAt.tendsto.comp hxn_lim)
  exact (hΩ_sat y.val y.property (f x_star) hx_star_D hinsep).mpr
      (hG'Ω ⟨x_star, hx_star_D⟩ hx_star_G')

/-- **$T_0$ regular specialization of Hausdorff–Sierpiński dense-$G_\delta$ selection**: if $X$ is
completely pseudometrizable, $Y$ is regular and $T_0$ ($T_3$), $f : X \to Y$ is continuous, open,
and surjective, $D \subseteq Y$ is open, and $\{x : f^{-1}(D) \mid f(x) \in \Omega\}$ contains a
dense $G_\delta$ subset of $f^{-1}(D)$, then $\{y : D \mid y \in \Omega\}$ contains a dense
$G_\delta$ subset of $D$. -/
theorem IsOpenMap.exists_isGδ_dense_subset_of_preimage_t0
    {X Y : Type*} [TopologicalSpace X] [IsCompletelyPseudoMetrizableSpace X]
    [TopologicalSpace Y] [RegularSpace Y] [T0Space Y] {f : X → Y}
    (hf_open : IsOpenMap f) (hf_cont : Continuous f) (hf_surj : Surjective f)
    {D Ω : Set Y} (hD_open : IsOpen D)
    (hpre : ∃ G' : Set (f ⁻¹' D), IsGδ G' ∧ Dense G' ∧ ∀ x ∈ G', f x.val ∈ Ω) :
    ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ y ∈ G, y.val ∈ Ω :=
  hf_open.exists_isGδ_dense_subset_of_preimage hf_cont hf_surj hD_open
    (fun _ _ _ _ hinsep ↦ by rw [hinsep.eq]) hpre

end OpenSurjectionSelection

/-! ### Hereditarily Baire spaces and Choquet product permanence -/

namespace TopologicalSpace

section HereditarilyBaire

/-- A topological space $X$ is *hereditarily Baire* if every closed subspace $F \subseteq X$ is a
Baire space in the subspace topology. -/
class IsHereditarilyBaireSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every closed subset of $X$ is a Baire space in the subspace topology. -/
  baireSpace_of_isClosed : ∀ F : Set X, IsClosed F → BaireSpace F

/-- Logical characterization of `TopologicalSpace.IsHereditarilyBaireSpace`. -/
@[simp, grind =]
theorem isHereditarilyBaireSpace_iff {X : Type*} [TopologicalSpace X] :
    IsHereditarilyBaireSpace X ↔ ∀ F : Set X, IsClosed F → BaireSpace F :=
  ⟨fun h ↦ h.baireSpace_of_isClosed, fun h ↦ ⟨h⟩⟩

/-- Every empty topological space is vacuously hereditarily Baire. -/
instance instIsHereditarilyBaireSpaceOfIsEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    IsHereditarilyBaireSpace X :=
  ⟨fun _ _ ↦ baire_of_finite⟩

/-- Every hereditarily Baire topological space is a Baire space. -/
instance (priority := 100) IsHereditarilyBaireSpace.toBaireSpace {X : Type*} [TopologicalSpace X]
    [IsHereditarilyBaireSpace X] : BaireSpace X := by
  have : BaireSpace (Set.univ : Set X) :=
    IsHereditarilyBaireSpace.baireSpace_of_isClosed Set.univ isClosed_univ
  exact (Homeomorph.Set.univ X).symm.isOpenEmbedding.baireSpace

/-- Every completely pseudometrizable topological space is hereditarily Baire. -/
instance (priority := 100) IsHereditarilyBaireSpace.of_completelyPseudoMetrizable
    {X : Type*} [TopologicalSpace X] [IsCompletelyPseudoMetrizableSpace X] :
    IsHereditarilyBaireSpace X := by
  let _ := upgradeIsCompletelyPseudoMetrizable X
  refine ⟨fun F hF ↦ ?_⟩
  have : CompleteSpace F := completeSpace_coe_iff_isComplete.mpr hF.isComplete
  infer_instance

end HereditarilyBaire

end TopologicalSpace

section HereditarilyBairePermanence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every closed subset of a hereditarily Baire space is a Baire space in the subspace topology. -/
theorem IsClosed.baireSpace [IsHereditarilyBaireSpace X] {F : Set X} (hF : IsClosed F) :
    BaireSpace F :=
  IsHereditarilyBaireSpace.baireSpace_of_isClosed F hF

/-- Every closed subset of a hereditarily Baire space is hereditarily Baire in the subspace
topology. -/
theorem IsClosed.isHereditarilyBaireSpace [IsHereditarilyBaireSpace X] {F : Set X}
    (hF : IsClosed F) : IsHereditarilyBaireSpace F := by
  refine ⟨fun K hK ↦ ?_⟩
  have hEmb : Topology.IsClosedEmbedding ((Subtype.val : F → X) ∘ (Subtype.val : K → F)) :=
    hF.isClosedEmbedding_subtypeVal.comp hK.isClosedEmbedding_subtypeVal
  have : BaireSpace (range ((Subtype.val : F → X) ∘ (Subtype.val : K → F))) :=
    hEmb.isClosed_range.baireSpace
  exact hEmb.isEmbedding.toHomeomorph.isOpenEmbedding.baireSpace

/-- Transfer of `TopologicalSpace.IsHereditarilyBaireSpace` along a homeomorphism
$e : X \simeq_t Y$. -/
theorem Homeomorph.isHereditarilyBaireSpace (e : X ≃ₜ Y) [IsHereditarilyBaireSpace X] :
    IsHereditarilyBaireSpace Y := by
  refine ⟨fun F hF ↦ ?_⟩
  have : BaireSpace (e ⁻¹' F) := (hF.preimage e.continuous).baireSpace
  let eF : (e ⁻¹' F) ≃ₜ F :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, by simp [y.property]⟩
      left_inv := fun x ↦ Subtype.ext (e.left_inv x.val)
      right_inv := fun y ↦ Subtype.ext (e.right_inv y.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk fun x ↦ x.property
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ by simp [y.property] }
  exact eF.symm.isOpenEmbedding.baireSpace

/-- Homeomorphism invariance of `TopologicalSpace.IsHereditarilyBaireSpace`. -/
theorem Homeomorph.isHereditarilyBaireSpace_iff (e : X ≃ₜ Y) :
    IsHereditarilyBaireSpace X ↔ IsHereditarilyBaireSpace Y :=
  ⟨fun _ ↦ e.isHereditarilyBaireSpace, fun _ ↦ e.symm.isHereditarilyBaireSpace⟩

end HereditarilyBairePermanence

section ChoquetProduct

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Baire product theorem for Choquet factors**: the Cartesian product $X \times Y$ of a Baire
space $X$ and a Choquet space $Y$ is a Baire space. -/
instance (priority := 100) BaireSpace.prod_of_isChoquetSpace [BaireSpace X] [IsChoquetSpace Y] :
    BaireSpace (X × Y) := by
  classical
  rw [baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy]
  rintro ⟨σ, hσ⟩
  obtain ⟨p₀, _⟩ := σ.move_nil_nonempty
  have : Nonempty X := ⟨p₀.1⟩
  have : Nonempty Y := ⟨p₀.2⟩
  obtain ⟨τY, hτY⟩ := IsChoquetSpace.exists_winningStrategy (X := Y)
  have hex_rect : ∀ W : Opens (X × Y), (W : Set (X × Y)).Nonempty →
      ∃ (A : Opens X) (B : Opens Y), (A : Set X).Nonempty ∧ (B : Set Y).Nonempty ∧
        (A : Set X) ×ˢ (B : Set Y) ⊆ (W : Set (X × Y)) := fun W ⟨p, hpW⟩ ↦
    let ⟨u, v, hu, hv, hpu, hpv, hsub⟩ := isOpen_prod_iff.mp W.isOpen p.1 p.2 hpW
    ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨p.1, hpu⟩, ⟨p.2, hpv⟩, hsub⟩
  choose! rectA rectB hrectA_ne hrectB_ne hrect_sub using hex_rect
  let stepFn : List (Opens (X × Y) × Opens Y) → Opens X → Opens (X × Y) × Opens Y := fun acc VX ↦
    let Bk := rectB (σ.move (acc.map Prod.fst))
    let VYk := τY.move (acc.map Prod.snd ++ [Bk])
    (⟨(VX : Set X) ×ˢ (VYk : Set Y), VX.isOpen.prod VYk.isOpen⟩, Bk)
  let rawMove : List (Opens X) → Opens X :=
    fun h ↦ rectA (σ.move ((choquetScanMoves stepFn h).map Prod.fst))
  let σX : ChoquetPlayerOneStrategy X :=
    { move := fun h ↦ match h.getLast? with
        | none => rawMove []
        | some V => if (rawMove h : Set X).Nonempty ∧ rawMove h ≤ V then rawMove h else V
      move_nil_nonempty := hrectA_ne (σ.move []) σ.move_nil_nonempty
      move_concat_nonempty := fun _ V hVne _ ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.1, hVne]
      move_concat_le := fun _ _ _ _ ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.2, le_rfl] }
  have hσX_win : σX.IsWinning := fun VX hVX ↦ by
    let S : ℕ → Opens (X × Y) × Opens Y :=
      fun n ↦ stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ VX j))) (VX n)
    have hsim : ∀ n, choquetScanMoves stepFn (List.ofFn (fun i : Fin n ↦ VX i)) =
        List.ofFn (fun i : Fin n ↦ S i) := fun n ↦ choquetScanMoves_ofFn stepFn VX n
    let VP : ℕ → Opens (X × Y) := fun n ↦ (S n).1
    let B : ℕ → Opens Y := fun n ↦ (S n).2
    have hmap_fst : ∀ n, (List.ofFn (fun i : Fin n ↦ S i)).map Prod.fst =
        List.ofFn (fun i : Fin n ↦ VP i) := fun n ↦ by rw [List.map_ofFn]; rfl
    have hmap_snd : ∀ n, (List.ofFn (fun i : Fin n ↦ S i)).map Prod.snd =
        List.ofFn (fun i : Fin n ↦ B i) := fun n ↦ by rw [List.map_ofFn]; rfl
    let W : ℕ → Opens (X × Y) := fun n ↦ σ.move (List.ofFn (fun i : Fin n ↦ VP i))
    have hB_eq : ∀ n, B n = rectB (W n) := fun n ↦ by
      dsimp only [B, S, stepFn, W]; rw [hsim n, hmap_fst n]
    let VY : ℕ → Opens Y := fun n ↦ τY.move (List.ofFn (fun i : Fin (n + 1) ↦ B i))
    have hVP_coe : ∀ n, (VP n : Set (X × Y)) = (VX n : Set X) ×ˢ (VY n : Set Y) := fun n ↦ by
      have hlist : (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ VX j))).map Prod.snd ++
          [rectB (σ.move ((choquetScanMoves stepFn
            (List.ofFn (fun j : Fin n ↦ VX j))).map Prod.fst))] =
          List.ofFn (fun i : Fin (n + 1) ↦ B i) := by
        rw [hsim n, hmap_snd n, hmap_fst n, ← hB_eq n, List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.val_castSucc, Fin.val_last]
      change ((stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ VX j))) (VX n)).1 :
        Set (X × Y)) = _
      dsimp only [stepFn, VY]; rw [hlist]; rfl
    have hraw_eq : ∀ n, rawMove (List.ofFn (fun i : Fin n ↦ VX i)) = rectA (W n) := fun n ↦ by
      dsimp only [rawMove, W]; rw [hsim n, hmap_fst n]
    have hstep_from_valid : ∀ n, (W n : Set (X × Y)).Nonempty →
        σX.move (List.ofFn (fun i : Fin n ↦ VX i)) = rectA (W n) →
        (VP n : Set (X × Y)).Nonempty ∧ VP n ≤ W n := fun n hWn hmov ↦ by
      have hBn : (B n : Set Y).Nonempty := hB_eq n ▸ hrectB_ne (W n) hWn
      have hVYn_ne : (VY n : Set Y).Nonempty := by
        dsimp only [VY]; rw [List.ofFn_succ', List.concat_eq_append]
        exact τY.move_concat_nonempty _ (B n) hBn
      have hVYn_le : VY n ≤ B n := by
        dsimp only [VY]; rw [List.ofFn_succ', List.concat_eq_append]
        exact τY.move_concat_le _ (B n) hBn
      refine ⟨by rw [hVP_coe n]; exact (hVX n).1.prod hVYn_ne, fun p hp ↦ ?_⟩
      have hp' : p ∈ (VP n : Set (X × Y)) := hp
      rw [hVP_coe n] at hp'
      exact hrect_sub (W n) hWn ⟨(hmov ▸ (hVX n).2) hp'.1, hB_eq n ▸ hVYn_le hp'.2⟩
    have hvalid : ∀ n, (W n : Set (X × Y)).Nonempty ∧
        σX.move (List.ofFn (fun i : Fin n ↦ VX i)) = rectA (W n) := by
      intro n
      induction n with
      | zero =>
        have h0 := hraw_eq 0; simp only [List.ofFn_zero] at h0
        exact ⟨σ.move_nil_nonempty, by simp [σX, h0]⟩
      | succ k ih =>
        obtain ⟨hVPk_ne, hVPk_le⟩ := hstep_from_valid k ih.1 ih.2
        have hWsucc_ne : (W (k + 1) : Set (X × Y)).Nonempty := by
          dsimp only [W]; rw [List.ofFn_succ', List.concat_eq_append]
          exact σ.move_concat_nonempty _ (VP k) hVPk_ne hVPk_le
        have hWsucc_le : W (k + 1) ≤ VP k := by
          dsimp only [W]; rw [List.ofFn_succ', List.concat_eq_append]
          exact σ.move_concat_le _ (VP k) hVPk_ne hVPk_le
        have hAsucc_ne : (rectA (W (k + 1)) : Set X).Nonempty := hrectA_ne (W (k + 1)) hWsucc_ne
        obtain ⟨yb, hyb⟩ := hrectB_ne (W (k + 1)) hWsucc_ne
        have hAsucc_le : rectA (W (k + 1)) ≤ VX k := fun xa hxa ↦ by
          have hmem : (xa, yb) ∈ (VP k : Set (X × Y)) :=
            hWsucc_le (hrect_sub (W (k + 1)) hWsucc_ne ⟨hxa, hyb⟩)
          rw [hVP_coe k] at hmem; exact hmem.1
        have hlast : (List.ofFn (fun i : Fin (k + 1) ↦ VX i)).getLast? = some (VX k) := by
          rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
        exact ⟨hWsucc_ne, by
          simp only [σX, hlast, hraw_eq (k + 1), hAsucc_ne, hAsucc_le, and_self, ↓reduceIte]⟩
    have hVP_step : ∀ n, (VP n : Set (X × Y)).Nonempty ∧
        VP n ≤ σ.move (List.ofFn (fun i : Fin n ↦ VP i)) :=
      fun n ↦ hstep_from_valid n (hvalid n).1 (hvalid n).2
    have hB0_ne : (B 0 : Set Y).Nonempty := hB_eq 0 ▸ hrectB_ne (W 0) (hvalid 0).1
    have hB_step : ∀ n, (B (n + 1) : Set Y).Nonempty ∧
        B (n + 1) ≤ τY.move (List.ofFn (fun i : Fin (n + 1) ↦ B i)) := fun n ↦ by
      refine ⟨hB_eq (n + 1) ▸ hrectB_ne (W (n + 1)) (hvalid (n + 1)).1, fun yb hyb ↦ ?_⟩
      obtain ⟨xa, hxa⟩ := hrectA_ne (W (n + 1)) (hvalid (n + 1)).1
      have hWle : W (n + 1) ≤ VP n := by
        dsimp only [W]; rw [List.ofFn_succ', List.concat_eq_append]
        exact σ.move_concat_le _ (VP n) (hVP_step n).1 (hVP_step n).2
      have hmem : (xa, yb) ∈ (VP n : Set (X × Y)) :=
        hWle (hrect_sub (W (n + 1)) (hvalid (n + 1)).1 ⟨hxa, hB_eq (n + 1) ▸ hyb⟩)
      rw [hVP_coe n] at hmem; exact hmem.2
    obtain ⟨y_star, hy_star⟩ := hτY B hB0_ne hB_step
    have hVP_empty : (⋂ n, (VP n : Set (X × Y))) = ∅ := hσ VP hVP_step
    rw [eq_empty_iff_forall_notMem] at hVP_empty ⊢
    exact fun x_star hx_star ↦ hVP_empty (x_star, y_star) (mem_iInter.mpr fun n ↦ by
      rw [hVP_coe n]; exact ⟨mem_iInter.mp hx_star n, mem_iInter.mp hy_star n⟩)
  exact baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy.mp ‹BaireSpace X› ⟨σX, hσX_win⟩

/-- The Cartesian product $X \times Y$ of a Baire space $X$ and a strong Choquet space $Y$ is a
Baire space. -/
theorem BaireSpace.prod_of_isStrongChoquetSpace [BaireSpace X] [IsStrongChoquetSpace Y] :
    BaireSpace (X × Y) := inferInstance

/-- The Cartesian product $X \times Y$ of a Baire space $X$ and a completely pseudometrizable space
$Y$ is a Baire space. -/
theorem BaireSpace.prod_of_completelyPseudoMetrizable [BaireSpace X]
    [IsCompletelyPseudoMetrizableSpace Y] : BaireSpace (X × Y) := inferInstance

end ChoquetProduct

/-! ### Strong Choquet and Chaber–Pol theorems for products and Corson $\Sigma$-products -/

private lemma exists_finset_opens_inducing_pi {Z ι : Type*} {Y : ι → Type*}
    [TopologicalSpace Z] [∀ i, TopologicalSpace (Y i)] {g : Z → ∀ i, Y i}
    (hg : Topology.IsInducing g) (z : Z) (U : Opens Z) (hzU : z ∈ U) :
    ∃ (I : Finset ι) (u : ∀ i, Opens (Y i)),
      (∀ i ∈ I, g z i ∈ u i) ∧ {w : Z | ∀ i ∈ I, g w i ∈ u i} ⊆ (U : Set Z) := by
  classical
  obtain ⟨W, hWo, hWeq⟩ := hg.isOpen_iff.mp U.isOpen
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hWo (g z) (Set.ext_iff.mp hWeq z |>.mpr hzU)
  refine ⟨I, fun i ↦ if hi : i ∈ I then ⟨u i, (hu i hi).1⟩ else ⊤,
    fun i hi ↦ by dsimp only; rw [dite_eq_left hi]; exact (hu i hi).2,
    fun w hw ↦ Set.ext_iff.mp hWeq w |>.mp (hIu fun i hi ↦ ?_)⟩
  have hwi := hw i (Finset.mem_coe.mp hi); dsimp only at hwi
  rwa [dite_eq_left (Finset.mem_coe.mp hi)] at hwi

private noncomputable def scanStrongChoquetStrategy {Z Entry : Type*} [TopologicalSpace Z]
    (stepFn : List Entry → Z × Opens Z → Entry) (openOfEntry : Entry → Opens Z) :
    StrongChoquetStrategy Z := by
  classical
  let rawMove : List (Z × Opens Z) → Opens Z := fun l ↦
    match (choquetScanMoves stepFn l).getLast? with | none => ⊥ | some e => openOfEntry e
  exact
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some (x, u) => if x ∈ rawMove l ∧ rawMove l ≤ u then rawMove l else u
      mem_move_concat := fun _ x u hxu ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.1, hxu]
      move_concat_le := fun _ _ _ _ ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.2, le_rfl] }

private lemma scanStrongChoquetStrategy_move_ofFn {Z Entry : Type*} [TopologicalSpace Z]
    (stepFn : List Entry → Z × Opens Z → Entry) (openOfEntry : Entry → Opens Z)
    (x : ℕ → Z) (u : ℕ → Opens Z) (n : ℕ)
    (hmem : x n ∈ openOfEntry
      (stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ (x j, u j)))) (x n, u n)))
    (hle : openOfEntry
      (stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ (x j, u j)))) (x n, u n)) ≤
      u n) :
    (scanStrongChoquetStrategy stepFn openOfEntry).move
        (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) =
      openOfEntry
        (stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ (x j, u j)))) (x n, u n)) := by
  classical
  have hlast : (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))).getLast? = some (x n, u n) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
  have hraw : (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i)))).getLast? =
      some (stepFn (choquetScanMoves stepFn
        (List.ofFn (fun j : Fin n ↦ (x j, u j)))) (x n, u n)) := by
    rw [List.ofFn_succ', List.concat_eq_append, choquetScanMoves_append_singleton,
      List.getLast?_concat]; rfl
  simp only [scanStrongChoquetStrategy, hlast, hraw, hmem, hle, and_self, ↓reduceIte]

namespace TopologicalSpace

section StrongChoquetSigmaProduct

private lemma list_filter_ofFn_shift {α : Type*} (f : ℕ → α) (p : α → Bool) (k₀ m : ℕ)
    (h_lt : ∀ j < k₀, p (f j) = false) (h_ge : ∀ j, k₀ ≤ j → p (f j) = true) :
    (List.ofFn (fun j : Fin (k₀ + m) ↦ f j)).filter p =
      List.ofFn (fun r : Fin m ↦ f (k₀ + r)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, List.ofFn_zero, List.filter_eq_nil_iff, List.mem_ofFn]
    rintro _ ⟨j, rfl⟩; simp [h_lt j j.isLt]
  | succ m ih =>
    rw [Nat.add_succ, List.ofFn_succ', List.concat_eq_append, List.filter_append,
      List.filter_singleton, Fin.val_last, h_ge (k₀ + m) (Nat.le_add_right k₀ m),
      List.ofFn_succ', List.concat_eq_append]
    simpa only [Fin.val_castSucc, Fin.val_last, Bool.cond_true] using congrArg (· ++ _) ih

/-- Any subspace $S \subseteq \prod_{i \in \iota} Y_i$ of a product of strong Choquet spaces that
is closed under countable coordinate modifications from any point of $S$ is a strong Choquet space
in the subspace topology. -/
theorem isStrongChoquetSpace_of_countable_diff {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, IsStrongChoquetSpace (Y i)] {S : Set (∀ i, Y i)}
    (hS : ∀ x ∈ S, ∀ y : ∀ i, Y i, {i | y i ≠ x i}.Countable → y ∈ S) :
    IsStrongChoquetSpace S := by
  classical
  by_cases hEmpty : IsEmpty S
  · infer_instance
  · have : Nonempty S := not_isEmpty_iff.mp hEmpty
    choose τ hτ using fun i : ι ↦ IsStrongChoquetSpace.exists_winningStrategy (X := Y i)
    choose! cylSet cylOpen hcyl_mem hcyl_sub using
      exists_finset_opens_inducing_pi (g := (Subtype.val : S → ∀ i, Y i))
        Topology.IsInducing.subtypeVal
    let Entry := S × Finset ι × (∀ i, Opens (Y i)) × (∀ i, Opens (Y i))
    let coordHist : List Entry → ∀ i, List (Y i × Opens (Y i)) := fun acc i ↦
      (acc.filter fun e ↦ decide (i ∈ e.2.1)).map fun e ↦ (e.1.val i, e.2.2.1 i)
    let stepFn : List Entry → S × Opens S → Entry := fun acc p ↦
      let prevF : Finset ι := match acc.getLast? with | none => ∅ | some e => e.2.1
      let prevV : ∀ i, Opens (Y i) :=
        match acc.getLast? with | none => fun _ ↦ ⊤ | some e => e.2.2.2
      let Ik : Finset ι := if p.1 ∈ p.2 then cylSet p.1 p.2 else ∅
      let slicek : ∀ i, Opens (Y i) := fun i ↦
        (if p.1 ∈ p.2 ∧ i ∈ Ik then cylOpen p.1 p.2 i else ⊤) ⊓ (if i ∈ prevF then prevV i else ⊤)
      (p.1, prevF ∪ Ik, slicek, fun i ↦ (τ i).move (coordHist acc i ++ [(p.1.val i, slicek i)]))
    let openOfEntry : Entry → Opens S := fun e ↦
      ⟨{z : S | ∀ i ∈ e.2.1, z.val i ∈ e.2.2.2 i},
        (isOpen_set_pi e.2.1.finite_toSet fun i _ ↦ (e.2.2.2 i).isOpen).preimage
          continuous_subtypeVal⟩
    let τS := scanStrongChoquetStrategy stepFn openOfEntry
    refine ⟨τS, fun x u hxu hstep ↦ ?_⟩
    let E : ℕ → Entry := fun n ↦
      stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ (x j, u j)))) (x n, u n)
    have hsim : ∀ n, choquetScanMoves stepFn (List.ofFn (fun i : Fin n ↦ (x i, u i))) =
        List.ofFn (fun i : Fin n ↦ E i) :=
      fun n ↦ choquetScanMoves_ofFn stepFn (fun m ↦ (x m, u m)) n
    have hE_eq : ∀ n, E n = stepFn (List.ofFn (fun j : Fin n ↦ E j)) (x n, u n) :=
      fun n ↦ by dsimp only [E]; rw [hsim n]
    let F : ℕ → Finset ι := fun n ↦ (E n).2.1
    let slice : ℕ → ∀ i, Opens (Y i) := fun n ↦ (E n).2.2.1
    let V : ℕ → ∀ i, Opens (Y i) := fun n ↦ (E n).2.2.2
    have hlast_E : ∀ n, (List.ofFn (fun i : Fin (n + 1) ↦ E i)).getLast? = some (E n) := fun n ↦ by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
    have hF_zero : F 0 = cylSet (x 0) (u 0) := by
      change (E 0).2.1 = _; rw [hE_eq 0]; simp [stepFn, hxu 0]
    have hF_succ : ∀ n, F (n + 1) = F n ∪ cylSet (x (n + 1)) (u (n + 1)) := fun n ↦ by
      change (E (n + 1)).2.1 = _; rw [hE_eq (n + 1)]
      simp only [stepFn, hlast_E n, hxu (n + 1), ↓reduceIte]; rfl
    have hF_mono : Monotone F :=
      monotone_nat_of_le_succ fun n ↦ by rw [hF_succ n]; exact Finset.subset_union_left
    have hF_cyl : ∀ n, cylSet (x n) (u n) ⊆ F n := fun n ↦
      Nat.casesOn n (by rw [hF_zero]) fun k ↦ by rw [hF_succ k]; exact Finset.subset_union_right
    have hslice_zero : ∀ i, slice 0 i =
        if i ∈ cylSet (x 0) (u 0) then cylOpen (x 0) (u 0) i else ⊤ := fun i ↦ by
      change (E 0).2.2.1 i = _; rw [hE_eq 0]; simp [stepFn, hxu 0]
    have hslice_succ : ∀ n i, slice (n + 1) i =
        (if i ∈ cylSet (x (n + 1)) (u (n + 1)) then cylOpen (x (n + 1)) (u (n + 1)) i else ⊤) ⊓
          (if i ∈ F n then V n i else ⊤) := fun n i ↦ by
      change (E (n + 1)).2.2.1 i = _; rw [hE_eq (n + 1)]
      simp only [stepFn, hlast_E n, hxu (n + 1), ↓reduceIte, true_and]; rfl
    have hV_eq : ∀ n i, V n i = (τ i).move
        (coordHist (List.ofFn (fun j : Fin n ↦ E j)) i ++ [((x n).val i, slice n i)]) :=
            fun n i ↦ by
      have hsl : slice n i = (stepFn (List.ofFn (fun j : Fin n ↦ E j)) (x n, u n)).2.2.1 i := by
        change (E n).2.2.1 i = _; rw [hE_eq n]
      change (E n).2.2.2 i = _; rw [hE_eq n, hsl]
    have hclose_round : ∀ n, (∀ i, (x n).val i ∈ slice n i) →
        τS.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) = openOfEntry (E n) := fun n hxs ↦ by
      have hxmem : x n ∈ openOfEntry (E n) := fun i _ ↦ by
        change (x n).val i ∈ V n i; rw [hV_eq n i]; exact (τ i).mem_move_concat _ _ _ (hxs i)
      have hslice_le : ∀ i ∈ cylSet (x n) (u n), slice n i ≤ cylOpen (x n) (u n) i := fun i hi ↦ by
        cases n with
        | zero => rw [hslice_zero i, ite_eq_left hi]
        | succ k => rw [hslice_succ k i]; exact inf_le_left.trans (by rw [ite_eq_left hi])
      have hle : openOfEntry (E n) ≤ u n := fun z hz ↦
        hcyl_sub (x n) (u n) (hxu n) fun i hi ↦ by
          have hzi : z.val i ∈ V n i := hz i (hF_cyl n hi); rw [hV_eq n i] at hzi
          exact hslice_le i hi ((τ i).move_concat_le _ _ _ (hxs i) hzi)
      exact scanStrongChoquetStrategy_move_ofFn stepFn openOfEntry x u n hxmem hle
    have hvalid : ∀ n, (∀ i, (x n).val i ∈ slice n i) ∧
        τS.move (List.ofFn (fun i : Fin (n + 1) ↦ (x i, u i))) = openOfEntry (E n) := fun n ↦ by
      induction n with
      | zero =>
        have hxs : ∀ i, (x 0).val i ∈ slice 0 i := fun i ↦ by
          rw [hslice_zero i]; split_ifs with hi; exacts [hcyl_mem _ _ (hxu 0) i hi, trivial]
        exact ⟨hxs, hclose_round 0 hxs⟩
      | succ k ih =>
        have hxs : ∀ i, (x (k + 1)).val i ∈ slice (k + 1) i := fun i ↦ by
          rw [hslice_succ k i]; refine ⟨?_, ?_⟩
          · split_ifs with hi; exacts [hcyl_mem _ _ (hxu (k + 1)) i hi, trivial]
          · split_ifs with hiF
            · exact (ih.2 ▸ hstep k (hxu (k + 1)) : x (k + 1) ∈ openOfEntry (E k)) i hiF
            · trivial
        exact ⟨hxs, hclose_round (k + 1) hxs⟩
    let F_inf : Set ι := ⋃ n : ℕ, (F n : Set ι)
    have hF_inf_cnt : F_inf.Countable := countable_iUnion fun n ↦ (F n).countable_toSet
    have hex_coord : ∀ i ∈ F_inf, ∃ yi : Y i, ∀ n, i ∈ F n → yi ∈ V n i := fun i hi ↦ by
      have hex_n : ∃ n, i ∈ F n := mem_iUnion.mp hi
      let k₀ := Nat.find hex_n
      have hge_mem : ∀ j, k₀ ≤ j → i ∈ F j := fun j hj ↦ hF_mono hj (Nat.find_spec hex_n)
      have hhist_eq : ∀ m, coordHist (List.ofFn (fun j : Fin (k₀ + m) ↦ E j)) i ++
          [((x (k₀ + m)).val i, slice (k₀ + m) i)] =
          List.ofFn (fun r : Fin (m + 1) ↦ ((x (k₀ + r)).val i, slice (k₀ + r) i)) := fun m ↦ by
        dsimp only [coordHist]
        rw [list_filter_ofFn_shift E (fun e ↦ decide (i ∈ e.2.1)) k₀ m
          (fun j hj ↦ decide_eq_false (Nat.find_min hex_n hj))
          (fun j hj ↦ decide_eq_true (hge_mem j hj)),
          List.map_ofFn, List.ofFn_succ', List.concat_eq_append]; congr 1
      have hstep_i : ∀ m, slice (k₀ + (m + 1)) i ≤
          (τ i).move (List.ofFn (fun r : Fin (m + 1) ↦ ((x (k₀ + r)).val i, slice (k₀ + r) i))) :=
        fun m ↦ by
          rw [← hhist_eq m, ← hV_eq (k₀ + m) i, ← Nat.add_assoc, hslice_succ (k₀ + m) i]
          exact inf_le_right.trans (by rw [ite_eq_left (hge_mem (k₀ + m) (Nat.le_add_right k₀ m))])
      obtain ⟨yi, hyi⟩ := hτ i (fun m ↦ (x (k₀ + m)).val i) (fun m ↦ slice (k₀ + m) i)
        (fun m ↦ (hvalid (k₀ + m)).1 i) hstep_i
      refine ⟨yi, fun n hnF ↦ ?_⟩
      have hyi_m := mem_iInter.mp hyi (n - k₀)
      rwa [← hhist_eq (n - k₀), ← hV_eq (k₀ + (n - k₀)) i,
        Nat.add_sub_of_le (Nat.find_min' hex_n hnF)] at hyi_m
    let y : ∀ i, Y i := fun i ↦ if hi : i ∈ F_inf then (hex_coord i hi).choose else (x 0).val i
    have hy_cnt : {i : ι | y i ≠ (x 0).val i}.Countable :=
      hF_inf_cnt.mono fun i hi ↦ by by_contra hnot; exact hi (dite_eq_right hnot)
    refine ⟨⟨y, hS (x 0).val (x 0).property y hy_cnt⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rw [(hvalid n).2]; intro i hiF
    have hi_inf : i ∈ F_inf := mem_iUnion.mpr ⟨n, hiF⟩
    change y i ∈ V n i; dsimp only [y]; rw [dite_eq_left hi_inf]
    exact (hex_coord i hi_inf).choose_spec n hiF

/-- Arbitrary Cartesian products of strong Choquet spaces are strong Choquet spaces. -/
instance IsStrongChoquetSpace.pi {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, IsStrongChoquetSpace (Y i)] :
    IsStrongChoquetSpace (∀ i, Y i) := by
  have : IsStrongChoquetSpace (Set.univ : Set (∀ i, Y i)) :=
    isStrongChoquetSpace_of_countable_diff fun _ _ _ _ ↦ mem_univ _
  exact (Homeomorph.Set.univ (∀ i, Y i)).isStrongChoquetSpace

/-- Every Corson $\Sigma$-product of strong Choquet spaces is a strong Choquet space in the
subspace topology. -/
instance IsStrongChoquetSpace.corsonSigmaProduct {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, IsStrongChoquetSpace (Y i)] (base : ∀ i, Y i) :
    IsStrongChoquetSpace (corsonSigmaProduct base) := by
  refine isStrongChoquetSpace_of_countable_diff fun x hx y hy ↦ ?_
  rw [mem_corsonSigmaProduct_iff] at hx ⊢
  refine (hy.union hx).mono fun i (hi : y i ≠ base i) ↦ ?_
  by_cases hyx : y i = x i
  · exact Or.inr (fun hxb ↦ hi (hyx.trans hxb))
  · exact Or.inl hyx

end StrongChoquetSigmaProduct

end TopologicalSpace

section StrongChoquetProductBaireCorollaries

variable {E ι : Type*} {Y : ι → Type*} [TopologicalSpace E] [∀ i, TopologicalSpace (Y i)]

/-- The product $E \times \prod_{i \in \iota} Y_i$ of a Baire space $E$ with an arbitrary product
of strong Choquet spaces is a Baire space. -/
theorem BaireSpace.prod_pi_of_isStrongChoquetSpace [BaireSpace E]
    [∀ i, IsStrongChoquetSpace (Y i)] : BaireSpace (E × ∀ i, Y i) := inferInstance

/-- The product $E \times \prod_{i \in \iota} Y_i$ of a Baire space $E$ with an arbitrary product
of completely pseudometrizable spaces is a Baire space. -/
theorem BaireSpace.prod_pi_of_completelyPseudoMetrizable [BaireSpace E]
    [∀ i, IsCompletelyPseudoMetrizableSpace (Y i)] : BaireSpace (E × ∀ i, Y i) := inferInstance

/-- The product $E \times \Sigma(Y, b)$ of a Baire space $E$ with a Corson $\Sigma$-product of
strong Choquet spaces is a Baire space. -/
theorem BaireSpace.prod_corsonSigmaProduct_of_isStrongChoquetSpace [BaireSpace E]
    [∀ i, IsStrongChoquetSpace (Y i)] (base : ∀ i, Y i) :
    BaireSpace (E × corsonSigmaProduct base) := inferInstance

/-- The product $E \times \Sigma(Y, b)$ of a Baire space $E$ with a Corson $\Sigma$-product of
completely pseudometrizable spaces is a Baire space. -/
theorem BaireSpace.prod_corsonSigmaProduct_of_completelyPseudoMetrizable [BaireSpace E]
    [∀ i, IsCompletelyPseudoMetrizableSpace (Y i)] (base : ∀ i, Y i) :
    BaireSpace (E × corsonSigmaProduct base) := inferInstance

end StrongChoquetProductBaireCorollaries

section ChaberPol

private lemma countable_subset_iUnion_finset {ι : Type*} {s : Set ι} (hs : s.Countable) :
    ∃ E : ℕ → Finset ι, s ⊆ ⋃ m : ℕ, (E m : Set ι) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, empty_subset _⟩
  · obtain ⟨g, rfl⟩ := hs.exists_eq_range hne
    exact ⟨fun m ↦ {g m}, fun _ ⟨m, hm⟩ ↦ mem_iUnion.mpr ⟨m, by simp [hm]⟩⟩

/-- **Chaber–Pol strong Choquet theorem for closed subsets of $\Sigma$-products**: every closed
subspace $F$ of a Corson $\Sigma$-product of completely pseudometrizable spaces is a strong Choquet
space in the subspace topology. -/
theorem IsClosed.isStrongChoquetSpace_corsonSigmaProduct {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, IsCompletelyPseudoMetrizableSpace (Y i)]
    {base : ∀ i, Y i} {F : Set (corsonSigmaProduct base)} (hF : IsClosed F) :
    IsStrongChoquetSpace F := by
  classical
  by_cases hEmpty : IsEmpty F
  · infer_instance
  · let _ := fun i ↦ upgradeIsCompletelyPseudoMetrizable (Y i)
    choose suppEnum hsuppEnum using fun z : corsonSigmaProduct base ↦
      countable_subset_iUnion_finset (mem_corsonSigmaProduct_iff.mp z.property)
    choose! cylSet cylOpen hcyl_mem hcyl_sub using
      exists_finset_opens_inducing_pi (g := fun q : F ↦ q.val.val)
        (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
    have hex_rad : ∀ (n : ℕ) (i : ι) (y : Y i) (T : Set (Y i)), IsOpen T → y ∈ T →
        ∃ r : ℝ, 0 < r ∧ r ≤ (1 / 2 : ℝ) ^ (n + 1) ∧ Metric.closedBall y r ⊆ T := by
      intro n i y T hTo hyT
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTo y hyT
      exact ⟨min (ε / 2) ((1 / 2 : ℝ) ^ (n + 1)), lt_min (half_pos hε) (by positivity),
        min_le_right _ _, (Metric.closedBall_subset_ball
          ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hball⟩
    choose! radChoice hrad_pos hrad_le hrad_sub using hex_rad
    let Entry := F × Finset ι × (ι → ℝ)
    let stepFn : List Entry → F × Opens F → Entry := fun acc pw ↦
      let k := acc.length
      let prevF : Finset ι := match acc.getLast? with | none => ∅ | some e => e.2.1
      let Ik : Finset ι := if pw.1 ∈ pw.2 then cylSet pw.1 pw.2 else ∅
      let pts : List (corsonSigmaProduct base) := acc.map (fun e ↦ e.1.val) ++ [pw.1.val]
      let suppF : Finset ι :=
        pts.foldr (fun z s ↦ s ∪ (Finset.range (k + 1)).biUnion (suppEnum z)) ∅
      let target : ∀ i, Set (Y i) := fun i ↦
        (if pw.1 ∈ pw.2 ∧ i ∈ Ik then (cylOpen pw.1 pw.2 i : Set (Y i)) else Set.univ) ∩
          (match acc.getLast? with
            | none => Set.univ
            | some e => if i ∈ e.2.1 then Metric.ball (e.1.val.val i) (e.2.2 i) else Set.univ)
      let rk : ι → ℝ := fun i ↦
        if pw.1.val.val i ∈ target i then radChoice k i (pw.1.val.val i) (target i)
        else (1 / 2 : ℝ) ^ (k + 1)
      (pw.1, prevF ∪ Ik ∪ suppF, rk)
    let openOfEntry : Entry → Opens F := fun e ↦
      ⟨{q : F | ∀ i ∈ e.2.1, q.val.val i ∈ Metric.ball (e.1.val.val i) (e.2.2 i)},
        (isOpen_set_pi e.2.1.finite_toSet fun i _ ↦ Metric.isOpen_ball).preimage
          (continuous_subtypeVal.comp continuous_subtypeVal)⟩
    let τF := scanStrongChoquetStrategy stepFn openOfEntry
    refine ⟨τF, fun p w hpw hstep ↦ ?_⟩
    let E : ℕ → Entry := fun n ↦
      stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ (p j, w j)))) (p n, w n)
    have hsim : ∀ n, choquetScanMoves stepFn (List.ofFn (fun i : Fin n ↦ (p i, w i))) =
        List.ofFn (fun i : Fin n ↦ E i) :=
      fun n ↦ choquetScanMoves_ofFn stepFn (fun m ↦ (p m, w m)) n
    have hE_eq : ∀ n, E n = stepFn (List.ofFn (fun j : Fin n ↦ E j)) (p n, w n) :=
      fun n ↦ by dsimp only [E]; rw [hsim n]
    let A : ℕ → Finset ι := fun n ↦ (E n).2.1
    let r : ℕ → ι → ℝ := fun n ↦ (E n).2.2
    have hlast_E : ∀ n, (List.ofFn (fun i : Fin (n + 1) ↦ E i)).getLast? = some (E n) := fun n ↦ by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
    have hfoldr_mem : ∀ (pts : List (corsonSigmaProduct base)) (N : ℕ)
        (z : corsonSigmaProduct base), z ∈ pts → ∀ m < N, suppEnum z m ⊆
          pts.foldr (fun z' s ↦ s ∪ (Finset.range N).biUnion (suppEnum z')) ∅ := by
      intro pts N z hz m hm
      induction pts with
      | nil => cases hz
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        exact (List.mem_cons.mp hz).elim
          (fun hEq ↦ hEq ▸ (Finset.subset_biUnion_of_mem (suppEnum z)
            (Finset.mem_range.mpr hm)).trans Finset.subset_union_right)
          fun htl ↦ (ih htl).trans Finset.subset_union_left
    have hA_mono : Monotone A := monotone_nat_of_le_succ fun n ↦ by
      change A n ⊆ (E (n + 1)).2.1; rw [hE_eq (n + 1)]; simp only [stepFn, hlast_E n, A]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    have hA_cyl : ∀ n, cylSet (p n) (w n) ⊆ A n := fun n ↦ by
      change cylSet (p n) (w n) ⊆ (E n).2.1; rw [hE_eq n]; simp only [stepFn, hpw n, ↓reduceIte]
      exact Finset.subset_union_right.trans Finset.subset_union_left
    have hA_supp : ∀ j m, suppEnum (p j).val m ⊆ A (max j m) := fun j m ↦ by
      change suppEnum (p j).val m ⊆ (E (max j m)).2.1; rw [hE_eq (max j m)]
      simp only [stepFn, List.length_ofFn]
      have hpj_mem : (p j).val ∈ (List.ofFn (fun i : Fin (max j m) ↦ E i)).map (fun e ↦ e.1.val) ++
          [(p (max j m)).val] := by
        by_cases hEq : j = max j m
        · rw [← hEq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (List.mem_map.mpr
            ⟨E j, List.mem_ofFn.mpr ⟨⟨j, lt_of_le_of_ne (le_max_left j m) hEq⟩, rfl⟩,
              by rw [hE_eq j]⟩)
      exact (hfoldr_mem _ (max j m + 1) (p j).val hpj_mem m
        (Nat.lt_succ_of_le (le_max_right j m))).trans Finset.subset_union_right
    let targetSeq : ℕ → ∀ i, Set (Y i) := fun n i ↦
      (if i ∈ cylSet (p n) (w n) then (cylOpen (p n) (w n) i : Set (Y i)) else Set.univ) ∩
        (Nat.casesOn n Set.univ fun k ↦
          if i ∈ A k then Metric.ball ((p k).val.val i) (r k i) else Set.univ)
    have htarget_open : ∀ n i, IsOpen (targetSeq n i) := fun n i ↦ by
      dsimp only [targetSeq]
      refine IsOpen.inter (by split_ifs; exacts [(cylOpen (p n) (w n) i).isOpen, isOpen_univ]) ?_
      cases n with
      | zero => exact isOpen_univ
      | succ k => dsimp only; split_ifs; exacts [Metric.isOpen_ball, isOpen_univ]
    have hr_def : ∀ n i, (p n).val.val i ∈ targetSeq n i →
        r n i = radChoice n i ((p n).val.val i) (targetSeq n i) := fun n i hmem ↦ by
      change (E n).2.2 i = _; rw [hE_eq n]
      cases n with
      | zero =>
        simp only [stepFn, List.ofFn_zero, List.length_nil, List.getLast?_nil, hpw 0, ↓reduceIte,
          true_and]; exact ite_eq_left hmem
      | succ k =>
        have hEk_pt : (E k).1 = p k := by rw [hE_eq k]
        simp only [stepFn, List.length_ofFn, hlast_E k, hpw (k + 1), ↓reduceIte, true_and, hEk_pt]
        exact ite_eq_left hmem
    have hclose_round : ∀ n, (∀ i, (p n).val.val i ∈ targetSeq n i) →
        τF.move (List.ofFn (fun i : Fin (n + 1) ↦ (p i, w i))) = openOfEntry (E n) := fun n hpt ↦ by
      have hEn_pt : (E n).1 = p n := by rw [hE_eq n]
      have hpmem : p n ∈ openOfEntry (E n) := fun i _ ↦ by
        change (p n).val.val i ∈ Metric.ball ((E n).1.val.val i) (r n i); rw [hEn_pt, hr_def n i
            (hpt i)]
        exact Metric.mem_ball_self (hrad_pos n i _ _ (htarget_open n i) (hpt i))
      have hle : openOfEntry (E n) ≤ w n := fun q hq ↦
        hcyl_sub (p n) (w n) (hpw n) fun i hi ↦ by
          have hqi : q.val.val i ∈ Metric.ball ((p n).val.val i) (r n i) := by
            simpa only [hEn_pt] using hq i (hA_cyl n hi)
          rw [hr_def n i (hpt i)] at hqi
          have hsub1 := (hrad_sub n i _ _ (htarget_open n i) (hpt i)
            (Metric.ball_subset_closedBall hqi)).1
          rwa [ite_eq_left hi] at hsub1
      exact scanStrongChoquetStrategy_move_ofFn stepFn openOfEntry p w n hpmem hle
    have hvalid : ∀ n, (∀ i, (p n).val.val i ∈ targetSeq n i) ∧
        τF.move (List.ofFn (fun i : Fin (n + 1) ↦ (p i, w i))) = openOfEntry (E n) := fun n ↦ by
      induction n with
      | zero =>
        have hpt : ∀ i, (p 0).val.val i ∈ targetSeq 0 i := fun i ↦ by
          dsimp only [targetSeq]; refine ⟨?_, trivial⟩
          split_ifs with hi; exacts [hcyl_mem _ _ (hpw 0) i hi, trivial]
        exact ⟨hpt, hclose_round 0 hpt⟩
      | succ k ih =>
        have hEk_pt : (E k).1 = p k := by rw [hE_eq k]
        have hpt : ∀ i, (p (k + 1)).val.val i ∈ targetSeq (k + 1) i := fun i ↦ by
          dsimp only [targetSeq]; refine ⟨?_, ?_⟩
          · split_ifs with hi; exacts [hcyl_mem _ _ (hpw (k + 1)) i hi, trivial]
          · split_ifs with hiA
            · simpa only [hEk_pt] using
                (ih.2 ▸ hstep k (hpw (k + 1)) : p (k + 1) ∈ openOfEntry (E k)) i hiA
            · trivial
        exact ⟨hpt, hclose_round (k + 1) hpt⟩
    have hr_pos : ∀ n i, 0 < r n i := fun n i ↦
      hr_def n i ((hvalid n).1 i) ▸ hrad_pos n i _ _ (htarget_open n i) ((hvalid n).1 i)
    have hr_le : ∀ n i, r n i ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n i ↦
      hr_def n i ((hvalid n).1 i) ▸ hrad_le n i _ _ (htarget_open n i) ((hvalid n).1 i)
    have hr_cball : ∀ n i, Metric.closedBall ((p n).val.val i) (r n i) ⊆ targetSeq n i := fun n i ↦
      hr_def n i ((hvalid n).1 i) ▸ hrad_sub n i _ _ (htarget_open n i) ((hvalid n).1 i)
    let A_inf : Set ι := ⋃ n : ℕ, (A n : Set ι)
    have hA_inf_cnt : A_inf.Countable := countable_iUnion fun n ↦ (A n).countable_toSet
    have hp_eq_base : ∀ i ∉ A_inf, ∀ n, (p n).val.val i = base i := fun i hi_not n ↦ by
      by_contra hne; obtain ⟨m, hm⟩ := mem_iUnion.mp (hsuppEnum (p n).val hne)
      exact hi_not (mem_iUnion.mpr ⟨max n m, hA_supp n m hm⟩)
    have hex_lim : ∀ i ∈ A_inf, ∃ yi : Y i, Tendsto (fun n ↦ (p n).val.val i) atTop (𝓝 yi) ∧
        ∀ n, i ∈ A n → yi ∈ Metric.ball ((p n).val.val i) (r n i) := fun i hi ↦ by
      have hex_n : ∃ n, i ∈ A n := mem_iUnion.mp hi
      let k₀ := Nat.find hex_n
      have hge_mem : ∀ m, i ∈ A (k₀ + m) :=
        fun m ↦ hA_mono (Nat.le_add_right k₀ m) (Nat.find_spec hex_n)
      have hnest : ∀ m, Metric.closedBall ((p (k₀ + (m + 1))).val.val i) (r (k₀ + (m + 1)) i) ⊆
          Metric.ball ((p (k₀ + m)).val.val i) (r (k₀ + m) i) := fun m z hz ↦ by
        have hsub := (hr_cball (k₀ + (m + 1)) i hz).2
        rw [← Nat.add_assoc] at hsub; dsimp only [targetSeq] at hsub
        rwa [ite_eq_left (hge_mem m)] at hsub
      have hr_le_shift : ∀ m, r (k₀ + m) i ≤ (1 / 2 : ℝ) ^ (m + 1) := fun m ↦
        (hr_le (k₀ + m) i).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
      obtain ⟨yi, hyi_shift, hyi_cball⟩ := exists_tendsto_mem_closedBall_of_nested
        (c := fun m ↦ (p (k₀ + m)).val.val i) (r := fun m ↦ r (k₀ + m) i)
        (fun m ↦ hr_pos (k₀ + m) i) hr_le_shift hnest
      refine ⟨yi, (tendsto_add_atTop_iff_nat k₀).mp (by simpa [Nat.add_comm k₀] using hyi_shift),
        fun n hnA ↦ ?_⟩
      have hmem_ball := hnest (n - k₀) (hyi_cball (n - k₀ + 1))
      rwa [Nat.add_sub_of_le (Nat.find_min' hex_n hnA)] at hmem_ball
    let y : ∀ i, Y i := fun i ↦ if hi : i ∈ A_inf then (hex_lim i hi).choose else base i
    have hy_sigma : y ∈ corsonSigmaProduct base :=
      hA_inf_cnt.mono fun i hi ↦ by by_contra hnot; exact hi (dite_eq_right hnot)
    have hconv_pi : Tendsto (fun n ↦ (p n).val.val) atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i ↦ by
      dsimp only [y]; split_ifs with hi
      · exact (hex_lim i hi).choose_spec.1
      · rw [funext (hp_eq_base i hi)]; exact tendsto_const_nhds
    let ySigma : corsonSigmaProduct base := ⟨y, hy_sigma⟩
    have hyF : ySigma ∈ F := hF.mem_of_tendsto
      (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hconv_pi)
      (Eventually.of_forall fun n ↦ (p n).property)
    refine ⟨⟨ySigma, hyF⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rw [(hvalid n).2]; intro i hiA
    have hi_inf : i ∈ A_inf := mem_iUnion.mpr ⟨n, hiA⟩
    have hEn_pt : (E n).1 = p n := by rw [hE_eq n]
    change y i ∈ Metric.ball ((E n).1.val.val i) (r n i)
    rw [hEn_pt]; dsimp only [y]; rw [dite_eq_left hi_inf]
    exact (hex_lim i hi_inf).choose_spec.2 n hiA

/-- **Chaber–Pol theorem** (2005): every Corson $\Sigma$-product of completely pseudometrizable
spaces is hereditarily Baire. -/
instance TopologicalSpace.IsHereditarilyBaireSpace.corsonSigmaProduct_of_completelyPseudoMetrizable
    {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsCompletelyPseudoMetrizableSpace (Y i)] (base : ∀ i, Y i) :
    IsHereditarilyBaireSpace (corsonSigmaProduct base) :=
  ⟨fun _ hF ↦ hF.isStrongChoquetSpace_corsonSigmaProduct.isChoquetSpace.baireSpace⟩

end ChaberPol

/-! ### Linear and locally convex $\Sigma$-products -/

namespace Submodule

section SigmaProductAlgebra

variable (R : Type*) {ι : Type*} (E : ι → Type*)
  [Semiring R] [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]

/-- The linear $\Sigma$-product $\Sigma_{i \in \iota} E_i$ as an $R$-submodule of the Cartesian
product $\prod_{i \in \iota} E_i$, consisting of all tuples with countable support
$\{i \in \iota \mid x_i \neq 0\}$. -/
def sigmaProduct : Submodule R (∀ i, E i) where
  carrier := corsonSigmaProduct (0 : ∀ i, E i)
  zero_mem' := self_mem_corsonSigmaProduct 0
  add_mem' {x y} hx hy := (hx.union hy).mono fun i (hi : x i + y i ≠ 0) ↦ by
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, Pi.zero_apply, not_or, not_not] at hnot
    exact hi (by simp [hnot.1, hnot.2])
  smul_mem' c {x} hx := hx.mono fun i (hi : c • x i ≠ 0) ↦ by
    by_contra hx0
    simp only [mem_ofPred_eq, Pi.zero_apply, not_not] at hx0
    exact hi (by simp [hx0])

/-- Definitional unfolding of `Submodule.sigmaProduct`. -/
theorem sigmaProduct_def :
    sigmaProduct R E =
      { carrier := corsonSigmaProduct (0 : ∀ i, E i)
        zero_mem' := (sigmaProduct R E).zero_mem'
        add_mem' := (sigmaProduct R E).add_mem'
        smul_mem' := (sigmaProduct R E).smul_mem' } := rfl

/-- The underlying set of `Submodule.sigmaProduct R E` is
`TopologicalSpace.corsonSigmaProduct (0 : ∀ i, E i)`. -/
theorem coe_sigmaProduct :
    (sigmaProduct R E : Set (∀ i, E i)) = corsonSigmaProduct (0 : ∀ i, E i) := rfl

variable {R E} in
/-- Membership characterization for `Submodule.sigmaProduct`: $x \in \Sigma_{i \in \iota} E_i$ if
and only if $\{i \in \iota \mid x_i \neq 0\}$ is countable. -/
@[simp, grind =]
theorem mem_sigmaProduct_iff {x : ∀ i, E i} :
    x ∈ sigmaProduct R E ↔ {i : ι | x i ≠ 0}.Countable := Iff.rfl

/-- Over a countable index type, `Submodule.sigmaProduct R E` equals the full product module `⊤`. -/
theorem sigmaProduct_eq_top_of_countable [Countable ι] : sigmaProduct R E = ⊤ :=
  SetLike.ext fun _ ↦ by simp [to_countable]

end SigmaProductAlgebra

section SigmaProductTopology

variable (R : Type*) {ι : Type*} (E : ι → Type*)
  [Semiring R] [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)] [∀ j, TopologicalSpace (E j)]

/-- Canonical homeomorphism between `Submodule.sigmaProduct R E` and
`TopologicalSpace.corsonSigmaProduct (0 : ∀ i, E i)`. -/
def sigmaProductHomeomorphCorsonSigma :
    sigmaProduct R E ≃ₜ corsonSigmaProduct (0 : ∀ j, E j) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- The linear $\Sigma$-product `Submodule.sigmaProduct R E` is dense in the ambient product space
$\prod_{j \in \iota} E_j$. -/
theorem dense_sigmaProduct : Dense (sigmaProduct R E : Set (∀ j, E j)) :=
  dense_corsonSigmaProduct (0 : ∀ j, E j)

/-- Continuous $R$-linear $i$-th coordinate projection
$\pi_i : \Sigma_{j \in \iota} E_j \to E_i$. -/
def sigmaProductProj (i : ι) : sigmaProduct R E →L[R] E i where
  toLinearMap := (LinearMap.proj i).comp (sigmaProduct R E).subtype
  cont := (continuous_apply i).comp continuous_subtypeVal

/-- Definitional unfolding of `Submodule.sigmaProductProj`. -/
theorem sigmaProductProj_def (i : ι) :
    sigmaProductProj R E i =
      { toLinearMap := (LinearMap.proj i).comp (sigmaProduct R E).subtype
        cont := (continuous_apply i).comp continuous_subtypeVal } := rfl

variable {R E} in
/-- Evaluation of `Submodule.sigmaProductProj` on an element of `Submodule.sigmaProduct R E`. -/
@[simp, grind =]
theorem sigmaProductProj_apply (i : ι) (x : sigmaProduct R E) :
    sigmaProductProj R E i x = (x : ∀ j, E j) i := rfl

/-- Continuous $R$-linear single-coordinate inclusion
$\eta_i : E_i \to \Sigma_{j \in \iota} E_j$ supported in $\{i\}$. -/
noncomputable def sigmaProductSingle (i : ι) : E i →L[R] sigmaProduct R E := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hmem : ∀ v : E i, Pi.single i v ∈ sigmaProduct R E := fun v ↦
    (countable_singleton i).mono fun j hj ↦ by by_contra hji; exact hj (Pi.single_eq_of_ne hji v)
  refine
    { toLinearMap :=
        { toFun := fun v ↦ ⟨Pi.single i v, hmem v⟩
          map_add' := fun u v ↦ Subtype.ext (Pi.single_add i u v)
          map_smul' := fun c v ↦ Subtype.ext (Pi.single_smul i c v) }
      cont := Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi fun j ↦ ?_) }
  by_cases hji : j = i
  · subst hji; simpa only [Function.comp_def, Pi.single_eq_same] using continuous_id'
  · simpa only [Function.comp_def, Pi.single_eq_of_ne hji] using continuous_const

variable {R E} in
/-- Evaluating `Submodule.sigmaProductSingle R E i v` at coordinate `i` recovers `v`. -/
@[simp, grind =]
theorem sigmaProductSingle_apply_same (i : ι) (v : E i) :
    (sigmaProductSingle R E i v : ∀ j, E j) i = v := by
  let _ : DecidableEq ι := Classical.decEq ι; exact Pi.single_eq_same i v

variable {R E} in
/-- Evaluating `Submodule.sigmaProductSingle R E i v` at any coordinate `j ≠ i` yields `0`. -/
theorem sigmaProductSingle_apply_of_ne {i j : ι} (hij : j ≠ i) (v : E i) :
    (sigmaProductSingle R E i v : ∀ k, E k) j = 0 := by
  let _ : DecidableEq ι := Classical.decEq ι; exact Pi.single_eq_of_ne hij v

variable {R E} in
/-- Coercion of `Submodule.sigmaProductSingle R E i v` to the ambient product coincides with
`Pi.single i v`. -/
theorem coe_sigmaProductSingle [DecidableEq ι] (i : ι) (v : E i) :
    (sigmaProductSingle R E i v : ∀ j, E j) = Pi.single i v := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · rw [sigmaProductSingle_apply_of_ne hji, Pi.single_eq_of_ne hji]

variable {R E} in
/-- `Submodule.sigmaProductProj R E i` is a left inverse to `Submodule.sigmaProductSingle R E i`. -/
@[grind =]
theorem sigmaProductProj_sigmaProductSingle_same (i : ι) (v : E i) :
    sigmaProductProj R E i (sigmaProductSingle R E i v) = v :=
  sigmaProductSingle_apply_same (R := R) i v

variable {R E} in
/-- Applying `Submodule.sigmaProductProj R E j` to `Submodule.sigmaProductSingle R E i v` for
`j ≠ i` yields `0`. -/
theorem sigmaProductProj_sigmaProductSingle_of_ne {i j : ι} (hij : j ≠ i) (v : E i) :
    sigmaProductProj R E j (sigmaProductSingle R E i v) = 0 :=
  sigmaProductSingle_apply_of_ne (R := R) hij v

/-- Composing `Submodule.sigmaProductProj R E i` with `Submodule.sigmaProductSingle R E i` yields
the identity continuous linear map on `E i`. -/
@[simp, grind =]
theorem sigmaProductProj_comp_sigmaProductSingle_same (i : ι) :
    (sigmaProductProj R E i).comp (sigmaProductSingle R E i) = ContinuousLinearMap.id R (E i) := by
  ext v; simp

/-- Every coordinate projection `Submodule.sigmaProductProj R E i` is surjective. -/
theorem surjective_sigmaProductProj (i : ι) : Surjective (sigmaProductProj R E i) :=
  fun v ↦ ⟨sigmaProductSingle R E i v, sigmaProductProj_sigmaProductSingle_same i v⟩

/-- Every coordinate projection `Submodule.sigmaProductProj R E i` from `Submodule.sigmaProduct R E`
onto `E i` is an open map. -/
theorem isOpenMap_sigmaProductProj (i : ι) : IsOpenMap (sigmaProductProj R E i) := by
  classical
  intro W hW_open
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hxW, rfl⟩
  obtain ⟨I, u, hu_mem, hu_sub⟩ :=
    exists_finset_opens_inducing_pi (g := (Subtype.val : sigmaProduct R E → ∀ j, E j))
      Topology.IsInducing.subtypeVal x ⟨W, hW_open⟩ hxW
  let V : Set (E i) := if i ∈ I then (u i : Set (E i)) else Set.univ
  have hV_open : IsOpen V := by dsimp only [V]; split_ifs; exacts [(u i).isOpen, isOpen_univ]
  have hxV : (x : ∀ j, E j) i ∈ V := by
    dsimp only [V]; split_ifs with hi; exacts [hu_mem i hi, mem_univ _]
  refine ⟨V, fun v hvV ↦ ?_, hV_open, hxV⟩
  let z : ∀ j, E j := Function.update (x : ∀ j, E j) i v
  have hz_mem : z ∈ sigmaProduct R E := (x.property.insert i).mono fun j hj ↦ by
    by_cases hji : j = i
    · exact mem_insert_iff.mpr (Or.inl hji)
    · exact mem_insert_iff.mpr (Or.inr (by simpa [z, Function.update_of_ne hji] using hj))
  have hzW : (⟨z, hz_mem⟩ : sigmaProduct R E) ∈ W := hu_sub fun j hjI ↦ by
    by_cases hji : j = i
    · subst hji; dsimp only [V] at hvV; rw [ite_eq_left hjI] at hvV; simpa [z] using hvV
    · simpa [z, Function.update_of_ne hji] using hu_mem j hjI
  exact ⟨⟨z, hz_mem⟩, hzW, by simp [z]⟩

variable {R E} in
/-- Projecting the single-coordinate lift `sigmaProductSingle R E i '' B` along
`sigmaProductProj R E i` recovers `B`. -/
@[simp, grind =]
theorem image_sigmaProductProj_image_sigmaProductSingle (i : ι) (B : Set (E i)) :
    sigmaProductProj R E i '' (sigmaProductSingle R E i '' B) = B := by ext v; simp

variable {R E} in
/-- If each factor $E_j$ is a locally convex space over an ordered semiring $R$, then
`Submodule.sigmaProduct R E` is a locally convex space over $R$. -/
theorem locallyConvexSpace_sigmaProduct [PartialOrder R] [∀ j, LocallyConvexSpace R (E j)] :
    LocallyConvexSpace R (sigmaProduct R E) := inferInstance

variable {R E} in
/-- If each factor $E_j$ is a strong Choquet space, then `Submodule.sigmaProduct R E` is a strong
Choquet space. -/
instance instIsStrongChoquetSpaceSigmaProduct [∀ j, IsStrongChoquetSpace (E j)] :
    IsStrongChoquetSpace (sigmaProduct R E) :=
  (sigmaProductHomeomorphCorsonSigma R E).symm.isStrongChoquetSpace

variable {R E} in
/-- If each factor $E_j$ is completely pseudometrizable, then `Submodule.sigmaProduct R E` is
hereditarily Baire. -/
instance instIsHereditarilyBaireSpaceSigmaProduct [∀ j, IsCompletelyPseudoMetrizableSpace (E j)] :
    IsHereditarilyBaireSpace (sigmaProduct R E) :=
  (sigmaProductHomeomorphCorsonSigma R E).symm.isHereditarilyBaireSpace

variable {R E} in
/-- The Cartesian product $X \times \Sigma_{j \in \iota} E_j$ of a Baire space $X$ with a linear
$\Sigma$-product of strong Choquet modules is a Baire space. -/
theorem baireSpace_prod_sigmaProduct {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [∀ j, IsStrongChoquetSpace (E j)] : BaireSpace (X × sigmaProduct R E) := inferInstance

variable {R E} in
/-- The Cartesian product $X \times \Sigma_{j \in \iota} E_j$ of a Baire space $X$ with a linear
$\Sigma$-product of completely pseudometrizable modules is a Baire space. -/
theorem baireSpace_prod_sigmaProduct_of_completelyPseudoMetrizable
    {X : Type*} [TopologicalSpace X] [BaireSpace X] [∀ j, IsCompletelyPseudoMetrizableSpace (E j)] :
    BaireSpace (X × sigmaProduct R E) := inferInstance

end SigmaProductTopology

section SigmaProductBounded

variable {R ι : Type*} {E : ι → Type*} [SeminormedRing R]
  [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)] [∀ j, TopologicalSpace (E j)]

/-- Single-coordinate inclusion `Submodule.sigmaProductSingle R E i` maps every von Neumann bounded
subset $B \subseteq E_i$ to a von Neumann bounded subset of `Submodule.sigmaProduct R E`. -/
theorem isVonNBounded_image_sigmaProductSingle {i : ι} {B : Set (E i)}
    (hB : Bornology.IsVonNBounded R B) :
    Bornology.IsVonNBounded R (sigmaProductSingle R E i '' B) := by
  intro V hV
  let η := sigmaProductSingle R E i
  have hη0 : η ⁻¹' V ∈ 𝓝 (0 : E i) := η.continuous.continuousAt (by simpa [η] using hV)
  refine Filter.Eventually.mono (hB hη0) fun a ha ↦ ?_
  rintro _ ⟨v, hvB, rfl⟩
  obtain ⟨w, hwV, rfl⟩ := ha hvB
  change η (a • w) ∈ a • V; rw [map_smul]; exact smul_mem_smul_set hwV

/-- Every von Neumann bounded subset $B \subseteq E_i$ lifts to a von Neumann bounded subset $B'$ of
`Submodule.sigmaProduct R E` whose image under `Submodule.sigmaProductProj R E i` equals $B$. -/
theorem exists_isVonNBounded_sigmaProduct_image_proj_eq {i : ι} {B : Set (E i)}
    (hB : Bornology.IsVonNBounded R B) :
    ∃ B' : Set (sigmaProduct R E),
      Bornology.IsVonNBounded R B' ∧ sigmaProductProj R E i '' B' = B :=
  ⟨sigmaProductSingle R E i '' B, isVonNBounded_image_sigmaProductSingle hB,
    image_sigmaProductProj_image_sigmaProductSingle i B⟩

end SigmaProductBounded

/-! ### Domain-authentic witnesses and sharpness counterexamples -/

section SigmaProductWitnesses

/-- Whenever at least one factor $E_{i_0}$ is nontrivial, `Submodule.sigmaProduct R E` is
nontrivial. -/
theorem nontrivial_sigmaProduct_of_exists_nontrivial {R ι : Type*} {E : ι → Type*}
    [Semiring R] [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)]
    (hnt : ∃ i : ι, Nontrivial (E i)) : Nontrivial (sigmaProduct R E) := by
  let _ : ∀ j, TopologicalSpace (E j) := fun _ ↦ ⊥
  obtain ⟨i₀, hi₀⟩ := hnt
  obtain ⟨v, hv⟩ := exists_ne (0 : E i₀)
  refine ⟨⟨0, sigmaProductSingle R E i₀ v, fun heq ↦ hv ?_⟩⟩
  have hval := congrArg (sigmaProductProj R E i₀) heq
  simpa using hval.symm

/-- The uncountable real linear $\Sigma$-product $\Sigma_{t \in \mathbb{R}} \mathbb{R}$ is
nontrivial. -/
theorem nontrivial_sigmaProduct_real : Nontrivial (sigmaProduct ℝ (fun _ : ℝ ↦ ℝ)) :=
  nontrivial_sigmaProduct_of_exists_nontrivial ⟨0, inferInstance⟩

/-- The constant function $t \mapsto 1$ on $\mathbb{R}$ does not belong to
`Submodule.sigmaProduct ℝ (fun _ : ℝ ↦ ℝ)` because $\mathbb{R}$ is uncountable. -/
theorem const_one_notMem_sigmaProduct_real :
    (fun _ : ℝ ↦ (1 : ℝ)) ∉ sigmaProduct ℝ (fun _ : ℝ ↦ ℝ) := fun hcnt ↦
  not_countable_iff.mpr inferInstance <| countable_univ_iff.mp <|
    (mem_sigmaProduct_iff.mp hcnt).mono fun _ _ ↦ one_ne_zero

/-- `Submodule.sigmaProduct ℝ (fun _ : ℝ ↦ ℝ)` is a proper submodule of $\mathbb{R}^\mathbb{R}$. -/
theorem sigmaProduct_real_ne_top : sigmaProduct ℝ (fun _ : ℝ ↦ ℝ) ≠ ⊤ :=
  fun htop ↦ const_one_notMem_sigmaProduct_real (htop ▸ mem_top)

/-- $\Sigma_{t \in \mathbb{R}} \mathbb{R}$ is a locally convex real topological vector space. -/
theorem locallyConvexSpace_sigmaProduct_real :
    LocallyConvexSpace ℝ (sigmaProduct ℝ (fun _ : ℝ ↦ ℝ)) := inferInstance

/-- $\Sigma_{t \in \mathbb{R}} \mathbb{R}$ is hereditarily Baire. -/
theorem isHereditarilyBaireSpace_sigmaProduct_real :
    IsHereditarilyBaireSpace (sigmaProduct ℝ (fun _ : ℝ ↦ ℝ)) := inferInstance

/-- $\mathbb{R} \times \Sigma_{t \in \mathbb{R}} \mathbb{R}$ is a Baire space. -/
theorem baireSpace_real_prod_sigmaProduct_real :
    BaireSpace (ℝ × sigmaProduct ℝ (fun _ : ℝ ↦ ℝ)) := inferInstance

end SigmaProductWitnesses

end Submodule

namespace TopologicalSpace

section HereditarilyBaireSharpness

/-- The space $\mathbb{Q}$ of rational numbers is not hereditarily Baire. -/
theorem not_isHereditarilyBaireSpace_rat : ¬ IsHereditarilyBaireSpace ℚ :=
  fun _ ↦ not_baireSpace_rat inferInstance

/-- There exists a separable metrizable subspace of $\mathbb{R}^2$ that is a Baire space yet fails
to be hereditarily Baire, confirming that `TopologicalSpace.IsHereditarilyBaireSpace` is strictly
stronger than `BaireSpace`. -/
theorem exists_baireSpace_not_isHereditarilyBaireSpace :
    ∃ S : Set (ℝ × ℝ), BaireSpace S ∧ ¬ IsHereditarilyBaireSpace S := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∨ p.2 ∈ range ((↑) : ℚ → ℝ)}
  let U_amb : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0}
  have hU_open : IsOpen U_amb := isClosed_singleton.isOpen_compl.preimage continuous_fst
  have _ : BaireSpace U_amb := hU_open.baireSpace
  let uS : Set S := {x : S | x.val.1 ≠ 0}
  have huS_open : IsOpen uS := hU_open.preimage continuous_subtypeVal
  have huS_dense : Dense uS := dense_iff_inter_open.mpr fun W hWo ⟨x₀, hx₀W⟩ ↦ by
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOo x₀.val (Set.ext_iff.mp hOeq x₀ |>.mpr hx₀W)
    by_cases hx0 : x₀.val.1 = 0
    · let p' : ℝ × ℝ := (ε / 2, x₀.val.2)
      have hp'_ne : p'.1 ≠ 0 := by dsimp [p']; linarith
      have hp'_O : p' ∈ O := hball <| by
        rw [Metric.mem_ball, Prod.dist_eq, hx0]
        refine max_lt ?_ (by simpa [p'] using hε)
        dsimp only [p']; rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      exact ⟨⟨p', Or.inl hp'_ne⟩, Set.ext_iff.mp hOeq ⟨p', Or.inl hp'_ne⟩ |>.mp hp'_O, hp'_ne⟩
    · exact ⟨x₀, hx₀W, hx0⟩
  let eU : uS ≃ₜ U_amb :=
    { toFun := fun z ↦ ⟨z.val.val, z.property⟩, invFun :=
        fun z ↦ ⟨⟨z.val, Or.inl z.property⟩, z.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have _ : BaireSpace uS := eU.isOpenEmbedding.baireSpace
  have hS_baire : BaireSpace S := ⟨fun f hfo hfd ↦ dense_iff_inter_open.mpr fun W hWo hWne ↦ by
    obtain ⟨x, hxW, hxuS⟩ := huS_dense.inter_open_nonempty W hWo hWne
    obtain ⟨z, hzW, hzf⟩ := (dense_iInter_of_isOpen_nat
      (fun n ↦ (hfo n).preimage continuous_subtypeVal : ∀ n, IsOpen (_ : Set uS))
      (fun n ↦ (hfd n).preimage huS_open.isOpenMap_subtypeVal)).inter_open_nonempty
      (Subtype.val ⁻¹' W) (hWo.preimage continuous_subtypeVal) ⟨⟨x, hxuS⟩, hxW⟩
    exact ⟨z.val, hzW, mem_iInter.mpr fun n ↦ mem_iInter.mp hzf n⟩⟩
  refine ⟨S, hS_baire, fun _ ↦ ?_⟩
  let F : Set S := {x : S | x.val.1 = 0}
  have _ : BaireSpace F := (isClosed_singleton.preimage
    (continuous_fst.comp continuous_subtypeVal) : IsClosed F).baireSpace
  let toF : ℚ → F := fun q ↦ ⟨⟨(0, (q : ℝ)), Or.inr ⟨q, rfl⟩⟩, rfl⟩
  have hIsoToF : Isometry toF := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    change dist ((0 : ℝ), (q₁ : ℝ)) ((0 : ℝ), (q₂ : ℝ)) = dist q₁ q₂
    simp [Prod.dist_eq, Rat.dist_eq]
  have hSurjToF : Surjective toF := fun z ↦ z.val.property.elim (fun hne ↦ absurd z.property hne)
    fun ⟨q, hq⟩ ↦ ⟨q, Subtype.ext (Subtype.ext (Prod.ext z.property.symm hq))⟩
  exact not_baireSpace_rat
    (hIsoToF.isEmbedding.toHomeomorphOfSurjective hSurjToF).isOpenEmbedding.baireSpace

end HereditarilyBaireSharpness

end TopologicalSpace
