module

public import PaperLib.Topology.Compactness.StablyCompact.Defs
public import PaperLib.Topology.Compactness.StablyCompact.Lifting

/-!
# Weak Hausdorffness Equivalences and Ultrafilter Strong Sobriety

This module completes the lifting permanence equivalences for
`PaperLib.TopologicalSpace.TopLift` across coherence, stable local compactness, and stable
compactness, establishes the four-way equivalence
(`PaperLib.TopologicalSpace.weaklyHausdorffSpace_tfae`) for Keimel--Lawson weak Hausdorffness
(`TopologicalSpace.WeaklyHausdorffSpace`, from
`PaperLib.Topology.DomainTopology.WeaklyHausdorff`), and develops ultrafilter limit sets
(`PaperLib.TopologicalSpace.ultrafilterLimSet`), locally strongly sober spaces
(`PaperLib.TopologicalSpace.LocallyStronglySoberSpace`), and strongly sober spaces
(`PaperLib.TopologicalSpace.StronglySoberSpace`), culminating in Goubault-Larrecq's
characterization of (locally) strongly sober spaces and the
Gierz--Hofmann--Keimel--Lawson--Mislove--Scott theorem equating stably (locally) compact spaces
with locally compact (locally) strongly sober spaces.

## Main definitions

- `PaperLib.TopologicalSpace.ultrafilterLimSet`: the set $\lim \mathcal{U}$ of limit points of an
  ultrafilter $\mathcal{U}$ on $X$.
- `PaperLib.TopologicalSpace.LocallyStronglySoberSpace`: topological spaces in which every
  convergent ultrafilter has $\lim \mathcal{U} = \overline{\{x\}}$ for a unique point $x$.
- `PaperLib.TopologicalSpace.StronglySoberSpace`: topological spaces in which every ultrafilter
  has $\lim \mathcal{U} = \overline{\{x\}}$ for a unique point $x$.

## Main results

- `PaperLib.TopologicalSpace.TopLift.isCoherentSpace_iff`,
  `PaperLib.TopologicalSpace.TopLift.stablyLocallyCompactSpace_iff`,
  `PaperLib.TopologicalSpace.TopLift.stablyCompactSpace_iff`: remaining lifting permanence
  equivalences for coherence, stable local compactness, and stable compactness on $X_\bot$.
- `PaperLib.TopologicalSpace.weaklyHausdorffSpace_tfae`,
  `PaperLib.TopologicalSpace.weaklyHausdorffSpace_iff_pointwise`: four-way equivalence between
  compact-saturated and pointwise subset/equality formulations of weak Hausdorffness.
- `PaperLib.TopologicalSpace.ultrafilterLimSet_map`,
  `PaperLib.TopologicalSpace.isClosed_ultrafilterLimSet`,
  `PaperLib.TopologicalSpace.stableUnderSpecialization_ultrafilterLimSet`,
  `PaperLib.TopologicalSpace.LocallyStronglySoberSpace.homeomorph`,
  `PaperLib.TopologicalSpace.locallyStronglySoberSpace_congr`,
  `PaperLib.TopologicalSpace.StronglySoberSpace.homeomorph`,
  `PaperLib.TopologicalSpace.stronglySoberSpace_congr`,
  `PaperLib.TopologicalSpace.stronglySoberSpace_iff_locallyStronglySober_and_compact`:
  properties of ultrafilter limit sets and (locally) strongly sober spaces.
- `PaperLib.TopologicalSpace.locallyStronglySoberSpace_iff_sober_coherent_weaklyHausdorff`,
  `PaperLib.TopologicalSpace.stronglySoberSpace_iff_compact_sober_coherent_weaklyHausdorff`:
  Goubault-Larrecq's characterizations of locally strongly sober and strongly sober spaces.
- `PaperLib.TopologicalSpace.WeaklyHausdorffSpace.of_stablyLocallyCompactSpace`,
  `PaperLib.TopologicalSpace.stablyLocallyCompactSpace_iff_locallyCompact_and_locallyStronglySober`,
  `PaperLib.TopologicalSpace.stablyCompactSpace_iff_locallyCompact_and_stronglySober`: weak
  Hausdorffness of stably locally compact spaces via well-filteredness and the characterizations
  of stably (locally) compact spaces via (local) strong sobriety.
- `PaperLib.TopologicalSpace.locallyStronglySoberSpace_real`,
  `PaperLib.TopologicalSpace.stronglySoberSpace_unitInterval`,
  `PaperLib.TopologicalSpace.weaklyHausdorffSpace_withUpperSet_nat`,
  `PaperLib.TopologicalSpace.isCoherentSpace_cofinite_nat`,
  `PaperLib.TopologicalSpace.not_locallyStronglySoberSpace_cofinite_nat`,
  `PaperLib.TopologicalSpace.exists_nontrivial_compact_t1_coherent_not_weaklyHausdorff`:
  `[Nontrivial]` positive and negative benchmark witnesses on `ℝ`, `Set.Icc (0 : ℝ) 1`,
  `WithUpperSet ℕ`, and `CofiniteTopology ℕ`.

## References

- Jean Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge University Press,
  2013, DOI: `10.1017/cbo9781139524438`.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, 1980,
  DOI: `10.1007/978-3-642-67678-9`.
- Achim Jung, *Stably Compact Spaces and the Probabilistic Powerspace Construction*, Electronic
  Notes in Theoretical Computer Science **87** (2004), 5–20,
  DOI: `10.1016/j.entcs.2004.10.001`.
- Jimmie Lawson, *Stably compact spaces*, Mathematical Structures in Computer Science **21**
  (2011), no. 1, 125–169, DOI: `10.1017/s0960129510000319`.
* Jean Goubault-Larrecq, *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*,
  arXiv:2404.18614 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### Remaining `TopLift` permanence equivalences -/

namespace TopLift

section CoherentAndStablyCompact

variable {X : Type*} [TopologicalSpace X]

/-- `TopLift X` is coherent if and only if `X` is coherent. -/
@[grind =]
theorem isCoherentSpace_iff : IsCoherentSpace (TopLift X) ↔ IsCoherentSpace X := by
  refine ⟨fun h ↦ ⟨fun Q₁ Q₂ h₁ h₂ ↦ ?_⟩, fun h ↦ ⟨fun Q₁ Q₂ h₁ h₂ ↦ ?_⟩⟩
  · have h₁' : IsCompactSaturated ((up : X → TopLift X) '' Q₁) :=
      TopLift.isCompactSaturated_iff.mpr (Or.inr ⟨Q₁, h₁, rfl⟩)
    have h₂' : IsCompactSaturated ((up : X → TopLift X) '' Q₂) :=
      TopLift.isCompactSaturated_iff.mpr (Or.inr ⟨Q₂, h₂, rfl⟩)
    have hsat := h.isCompactSaturated_inter h₁' h₂'
    rw [← Set.image_inter up_injective] at hsat
    rcases TopLift.isCompactSaturated_iff.mp hsat with huniv | ⟨K, hK, heq⟩
    · have hbot : bot ∈ (Set.univ : Set (TopLift X)) := Set.mem_univ _
      rw [← huniv] at hbot
      exact False.elim (bot_notMem_image_up hbot)
    · exact (Set.image_injective.mpr up_injective heq) ▸ hK
  · rcases TopLift.isCompactSaturated_iff.mp h₁ with rfl | ⟨K₁, hK₁, rfl⟩
    · rw [Set.univ_inter]
      exact h₂
    · rcases TopLift.isCompactSaturated_iff.mp h₂ with rfl | ⟨K₂, hK₂, rfl⟩
      · rw [Set.inter_univ]
        exact h₁
      · rw [← Set.image_inter up_injective]
        exact TopLift.isCompactSaturated_iff.mpr
          (Or.inr ⟨K₁ ∩ K₂, h.isCompactSaturated_inter hK₁ hK₂, rfl⟩)

/-- `TopLift X` is stably locally compact if and only if `X` is stably locally compact. -/
@[grind =]
theorem stablyLocallyCompactSpace_iff :
    StablyLocallyCompactSpace (TopLift X) ↔ StablyLocallyCompactSpace X := by
  rw [PaperLib.TopologicalSpace.stablyLocallyCompactSpace_iff,
    PaperLib.TopologicalSpace.stablyLocallyCompactSpace_iff,
    TopLift.quasiSober_iff, TopLift.t0Space_iff, TopLift.locallyCompactSpace_iff,
    TopLift.isCoherentSpace_iff]

/-- `TopLift X` is stably compact if and only if `X` is stably locally compact. -/
@[grind =]
theorem stablyCompactSpace_iff :
    StablyCompactSpace (TopLift X) ↔ StablyLocallyCompactSpace X := by
  rw [PaperLib.TopologicalSpace.stablyCompactSpace_iff, TopLift.stablyLocallyCompactSpace_iff,
    and_iff_left (inferInstance : CompactSpace (TopLift X))]

end CoherentAndStablyCompact

end TopLift

/-! ### Equivalent characterizations of weak Hausdorffness -/

section WeaklyHausdorffEquivalences

variable {X : Type*} [TopologicalSpace X]

private lemma nhdsKer_singleton_subset_of_isCompactSaturated {Q : Set X}
    (hQ : IsCompactSaturated Q) {x : X} (hx : x ∈ Q) : nhdsKer ({x} : Set X) ⊆ Q :=
  fun _ hz ↦ hQ.stableUnderGeneralization (mem_nhdsKer_singleton.mp hz) hx

variable (X) in
/-- Four-way equivalence between the compact-saturated subset, compact-saturated equality,
pointwise subset, and pointwise equality formulations of Keimel--Lawson weak Hausdorffness
(`TopologicalSpace.WeaklyHausdorffSpace`). -/
theorem weaklyHausdorffSpace_tfae :
    List.TFAE
      [WeaklyHausdorffSpace X,
        ∀ ⦃Q₁ Q₂ W : Set X⦄,
          IsCompactSaturated Q₁ → IsCompactSaturated Q₂ → IsOpen W → Q₁ ∩ Q₂ ⊆ W →
            ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Q₁ ⊆ U ∧ Q₂ ⊆ V ∧ U ∩ V = W,
        ∀ (x y : X) ⦃W : Set X⦄,
          IsOpen W → nhdsKer {x} ∩ nhdsKer {y} ⊆ W →
            ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V ⊆ W,
        ∀ (x y : X) ⦃W : Set X⦄,
          IsOpen W → nhdsKer {x} ∩ nhdsKer {y} ⊆ W →
            ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = W] := by
  tfae_have 1 → 2 := fun h Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦ by
    obtain ⟨U, V, hU, hV, hQ₁U, hQ₂V, hUVW⟩ :=
      h.exists_open_superset_inter_subset hQ₁ hQ₂ hW hsub
    refine ⟨U ∪ W, V ∪ W, hU.union hW, hV.union hW, hQ₁U.trans subset_union_left,
      hQ₂V.trans subset_union_left, ?_⟩
    exact Subset.antisymm
      (fun z ⟨hzU, hzV⟩ ↦ hzU.elim (fun h₁ ↦ hzV.elim (fun h₂ ↦ hUVW ⟨h₁, h₂⟩) id) id)
      (subset_inter subset_union_right subset_union_right)
  tfae_have 2 → 1 := fun h ↦
    ⟨fun Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦
      let ⟨U, V, hU, hV, hQ₁U, hQ₂V, hUVW⟩ := h hQ₁ hQ₂ hW hsub
      ⟨U, V, hU, hV, hQ₁U, hQ₂V, hUVW.subset⟩⟩
  tfae_have 1 → 3 := fun h x y W hW hsub ↦ by
    obtain ⟨U, V, hU, hV, hxU, hyV, hUVW⟩ :=
      h.exists_open_superset_inter_subset (isCompactSaturated_nhdsKer_singleton x)
        (isCompactSaturated_nhdsKer_singleton y) hW hsub
    exact ⟨U, V, hU, hV, hxU (subset_nhdsKer (mem_singleton x)),
      hyV (subset_nhdsKer (mem_singleton y)), hUVW⟩
  tfae_have 3 → 4 := fun h x y W hW hsub ↦ by
    obtain ⟨U, V, hU, hV, hxU, hyV, hUVW⟩ := h x y hW hsub
    refine ⟨U ∪ W, V ∪ W, hU.union hW, hV.union hW, Or.inl hxU, Or.inl hyV, ?_⟩
    exact Subset.antisymm
      (fun z ⟨hzU, hzV⟩ ↦ hzU.elim (fun h₁ ↦ hzV.elim (fun h₂ ↦ hUVW ⟨h₁, h₂⟩) id) id)
      (subset_inter subset_union_right subset_union_right)
  tfae_have 4 → 3 := fun h x y W hW hsub ↦
    let ⟨U, V, hU, hV, hxU, hyV, hUVW⟩ := h x y hW hsub
    ⟨U, V, hU, hV, hxU, hyV, hUVW.subset⟩
  tfae_have 3 → 1 := by
    intro hpt
    refine ⟨fun Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦ ?_⟩
    have hstep₁ : ∀ x : Q₁,
        ∃ Ux Vx : Set X, IsOpen Ux ∧ IsOpen Vx ∧ (x : X) ∈ Ux ∧ Q₂ ⊆ Vx ∧ Ux ∩ Vx ⊆ W := by
      intro x
      have hxy : ∀ y : Q₂,
          ∃ Uxy Vxy : Set X, IsOpen Uxy ∧ IsOpen Vxy ∧ (x : X) ∈ Uxy ∧ (y : X) ∈ Vxy ∧
            Uxy ∩ Vxy ⊆ W := fun y ↦
        hpt x.val y.val hW
          ((inter_subset_inter
            (nhdsKer_singleton_subset_of_isCompactSaturated hQ₁ x.property)
            (nhdsKer_singleton_subset_of_isCompactSaturated hQ₂ y.property)).trans hsub)
      choose Uxy Vxy hUxy_o hVxy_o hxUxy hyVxy hUVxy using hxy
      obtain ⟨F, hFcov⟩ := hQ₂.isCompact.elim_finite_subcover Vxy hVxy_o
        (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hyVxy ⟨z, hz⟩⟩)
      refine ⟨⋂ y ∈ F, Uxy y, ⋃ y ∈ F, Vxy y,
        F.finite_toSet.isOpen_biInter (fun y _ ↦ hUxy_o y),
        isOpen_biUnion (fun y _ ↦ hVxy_o y),
        mem_iInter₂.mpr (fun y _ ↦ hxUxy y), hFcov, ?_⟩
      rintro z ⟨hzU, hzV⟩
      obtain ⟨y, hyF, hzVy⟩ := mem_iUnion₂.mp hzV
      exact hUVxy y ⟨mem_iInter₂.mp hzU y hyF, hzVy⟩
    choose Ux Vx hUx_o hVx_o hxUx hQ₂Vx hUVx using hstep₁
    obtain ⟨E, hEcov⟩ := hQ₁.isCompact.elim_finite_subcover Ux hUx_o
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hxUx ⟨z, hz⟩⟩)
    refine ⟨⋃ x ∈ E, Ux x, ⋂ x ∈ E, Vx x,
      isOpen_biUnion (fun x _ ↦ hUx_o x),
      E.finite_toSet.isOpen_biInter (fun x _ ↦ hVx_o x),
      hEcov, subset_iInter₂ (fun x _ ↦ hQ₂Vx x), ?_⟩
    rintro z ⟨hzU, hzV⟩
    obtain ⟨x, hxE, hzUx⟩ := mem_iUnion₂.mp hzU
    exact hUVx x ⟨hzUx, mem_iInter₂.mp hzV x hxE⟩
  tfae_finish

/-- Pointwise characterization of `TopologicalSpace.WeaklyHausdorffSpace`: it suffices to check
point saturations $\uparrow x \cap \uparrow y \subseteq W$. -/
theorem weaklyHausdorffSpace_iff_pointwise :
    WeaklyHausdorffSpace X ↔
      ∀ (x y : X) ⦃W : Set X⦄,
        IsOpen W → nhdsKer {x} ∩ nhdsKer {y} ⊆ W →
          ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V ⊆ W :=
  (weaklyHausdorffSpace_tfae X).out 1 3

end WeaklyHausdorffEquivalences

/-! ### Ultrafilter limit sets and (locally) strongly sober spaces -/

section UltrafilterLimSet

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set $\lim \mathcal{U} = \{y \in X \mid \mathcal{U} \le \mathcal{N}(y)\}$ of limit points
of an ultrafilter $\mathcal{U}$ on $X$. -/
@[expose] def ultrafilterLimSet (𝒰 : Ultrafilter X) : Set X :=
  {y : X | (𝒰 : Filter X) ≤ 𝓝 y}

/-- Explicit set-builder formula for `PaperLib.TopologicalSpace.ultrafilterLimSet`. -/
theorem ultrafilterLimSet_def (𝒰 : Ultrafilter X) :
    ultrafilterLimSet 𝒰 = {y : X | (𝒰 : Filter X) ≤ 𝓝 y} :=
  rfl

/-- Membership equivalence for `PaperLib.TopologicalSpace.ultrafilterLimSet`. -/
@[simp, grind =]
theorem mem_ultrafilterLimSet_iff {𝒰 : Ultrafilter X} {y : X} :
    y ∈ ultrafilterLimSet 𝒰 ↔ (𝒰 : Filter X) ≤ 𝓝 y :=
  Iff.rfl

/-- The limit set of a principal ultrafilter `pure x` is `closure {x}`. -/
@[simp, grind =]
theorem ultrafilterLimSet_pure (x : X) :
    ultrafilterLimSet (pure x : Ultrafilter X) = closure ({x} : Set X) := by
  ext y
  rw [mem_ultrafilterLimSet_iff, Ultrafilter.coe_pure, ← specializes_iff_pure,
    specializes_iff_mem_closure]

/-- For every ultrafilter $\mathcal{U}$ on $X$, the limit set `ultrafilterLimSet 𝒰` is closed. -/
theorem isClosed_ultrafilterLimSet (𝒰 : Ultrafilter X) : IsClosed (ultrafilterLimSet 𝒰) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  rw [mem_ultrafilterLimSet_iff]
  refine (nhds_basis_opens z).ge_iff.mpr ?_
  rintro U ⟨hzU, hUo⟩
  obtain ⟨y, hyU, hylim⟩ := mem_closure_iff.mp hz U hUo hzU
  exact hylim (hUo.mem_nhds hyU)

/-- For every ultrafilter $\mathcal{U}$ on $X$, `ultrafilterLimSet 𝒰` is stable under
specialization. -/
theorem stableUnderSpecialization_ultrafilterLimSet (𝒰 : Ultrafilter X) :
    StableUnderSpecialization (ultrafilterLimSet 𝒰) :=
  (isClosed_ultrafilterLimSet 𝒰).stableUnderSpecialization

/-- Homeomorphisms commute with `PaperLib.TopologicalSpace.ultrafilterLimSet` along
`Ultrafilter.map`. -/
theorem ultrafilterLimSet_map (e : X ≃ₜ Y) (𝒰 : Ultrafilter X) :
    ultrafilterLimSet (𝒰.map e) = e '' ultrafilterLimSet 𝒰 := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_ultrafilterLimSet_iff, ← e.symm.map_nhds_eq]
    calc
      (𝒰 : Filter X) = Filter.map e.symm (Filter.map e (𝒰 : Filter X)) := by
        simp [Filter.map_map]
      _ ≤ Filter.map e.symm (𝓝 y) := Filter.map_mono hy
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ultrafilterLimSet_iff, Ultrafilter.coe_map, ← e.map_nhds_eq]
    exact Filter.map_mono hx

end UltrafilterLimSet

section StronglySober

/-- A topological space $X$ is *locally strongly sober* if every convergent ultrafilter
$\mathcal{U}$ on $X$ has $\lim \mathcal{U} = \overline{\{x\}}$ for a unique point $x \in X$. -/
class LocallyStronglySoberSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every ultrafilter with nonempty limit set has a unique generic limit point. -/
  existsUnique_closure_singleton :
    ∀ 𝒰 : Ultrafilter X, (ultrafilterLimSet 𝒰).Nonempty →
      ∃! x : X, ultrafilterLimSet 𝒰 = closure {x}

/-- A topological space $X$ is *strongly sober* if every ultrafilter $\mathcal{U}$ on $X$ has
$\lim \mathcal{U} = \overline{\{x\}}$ for a unique point $x \in X$. -/
class StronglySoberSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every ultrafilter has a unique generic limit point. -/
  existsUnique_closure_singleton :
    ∀ 𝒰 : Ultrafilter X, ∃! x : X, ultrafilterLimSet 𝒰 = closure {x}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.LocallyStronglySoberSpace`. -/
@[grind =]
theorem locallyStronglySoberSpace_iff :
    LocallyStronglySoberSpace X ↔
      ∀ 𝒰 : Ultrafilter X, (ultrafilterLimSet 𝒰).Nonempty →
        ∃! x : X, ultrafilterLimSet 𝒰 = closure {x} :=
  ⟨fun h ↦ h.existsUnique_closure_singleton, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.StronglySoberSpace`. -/
@[grind =]
theorem stronglySoberSpace_iff :
    StronglySoberSpace X ↔
      ∀ 𝒰 : Ultrafilter X, ∃! x : X, ultrafilterLimSet 𝒰 = closure {x} :=
  ⟨fun h ↦ h.existsUnique_closure_singleton, fun h ↦ ⟨h⟩⟩

private lemma existsUnique_closure_singleton_of_homeomorph (e : X ≃ₜ Y) (𝒱 : Ultrafilter Y)
    (h : ∃! x : X, ultrafilterLimSet (𝒱.map e.symm) = closure {x}) :
    ∃! y : Y, ultrafilterLimSet 𝒱 = closure {y} := by
  have hmap : (𝒱.map e.symm).map e = 𝒱 := by
    rw [Ultrafilter.map_map]
    simp
  have hlim : ultrafilterLimSet 𝒱 = e '' ultrafilterLimSet (𝒱.map e.symm) := by
    conv_lhs => rw [← hmap, ultrafilterLimSet_map e]
  obtain ⟨x, hx, huniq⟩ := h
  refine ⟨e x, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [hlim, hx, e.image_closure, image_singleton]
  · have hy' : ultrafilterLimSet (𝒱.map e.symm) = closure ({e.symm y} : Set X) := by
      have himg : e.symm '' ultrafilterLimSet 𝒱 = e.symm '' closure ({y} : Set Y) :=
        congrArg (e.symm '' ·) hy
      rw [hlim, Set.image_image, e.symm.image_closure, image_singleton] at himg
      simpa only [e.symm_apply_apply, image_id'] using himg
    exact (e.eq_symm_apply.mp (huniq (e.symm y) hy').symm).symm

/-- Local strong sobriety is transported forward along a homeomorphism. -/
theorem LocallyStronglySoberSpace.homeomorph [LocallyStronglySoberSpace X] (e : X ≃ₜ Y) :
    LocallyStronglySoberSpace Y where
  existsUnique_closure_singleton 𝒱 hne := by
    have hmap : (𝒱.map e.symm).map e = 𝒱 := by
      rw [Ultrafilter.map_map]
      simp
    have hne' : (ultrafilterLimSet (𝒱.map e.symm)).Nonempty := by
      rw [← hmap, ultrafilterLimSet_map e, image_nonempty] at hne
      exact hne
    exact existsUnique_closure_singleton_of_homeomorph e 𝒱
      (LocallyStronglySoberSpace.existsUnique_closure_singleton (𝒱.map e.symm) hne')

/-- Local strong sobriety is invariant under homeomorphisms. -/
theorem locallyStronglySoberSpace_congr (e : X ≃ₜ Y) :
    LocallyStronglySoberSpace X ↔ LocallyStronglySoberSpace Y :=
  ⟨fun h ↦ @LocallyStronglySoberSpace.homeomorph X Y _ _ h e,
    fun h ↦ @LocallyStronglySoberSpace.homeomorph Y X _ _ h e.symm⟩

/-- Strong sobriety is transported forward along a homeomorphism. -/
theorem StronglySoberSpace.homeomorph [StronglySoberSpace X] (e : X ≃ₜ Y) :
    StronglySoberSpace Y where
  existsUnique_closure_singleton 𝒱 :=
    existsUnique_closure_singleton_of_homeomorph e 𝒱
      (StronglySoberSpace.existsUnique_closure_singleton (𝒱.map e.symm))

/-- Strong sobriety is invariant under homeomorphisms. -/
theorem stronglySoberSpace_congr (e : X ≃ₜ Y) :
    StronglySoberSpace X ↔ StronglySoberSpace Y :=
  ⟨fun h ↦ @StronglySoberSpace.homeomorph X Y _ _ h e,
    fun h ↦ @StronglySoberSpace.homeomorph Y X _ _ h e.symm⟩

/-- Every strongly sober space is locally strongly sober. -/
instance StronglySoberSpace.toLocallyStronglySoberSpace [StronglySoberSpace X] :
    LocallyStronglySoberSpace X where
  existsUnique_closure_singleton 𝒰 _ := StronglySoberSpace.existsUnique_closure_singleton 𝒰

/-- Every strongly sober space is compact, since every ultrafilter converges to its generic limit
point. -/
scoped instance StronglySoberSpace.toCompactSpace [StronglySoberSpace X] : CompactSpace X :=
  ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun 𝒰 _ ↦ by
    obtain ⟨x, hx, _⟩ := StronglySoberSpace.existsUnique_closure_singleton 𝒰
    exact ⟨x, mem_univ x,
      mem_ultrafilterLimSet_iff.mp (hx.symm ▸ subset_closure (mem_singleton x))⟩⟩

/-- A topological space is strongly sober if and only if it is locally strongly sober and
compact. -/
theorem stronglySoberSpace_iff_locallyStronglySober_and_compact :
    StronglySoberSpace X ↔ LocallyStronglySoberSpace X ∧ CompactSpace X := by
  refine ⟨fun _ ↦ ⟨inferInstance, StronglySoberSpace.toCompactSpace⟩,
    fun ⟨hlss, hcomp⟩ ↦ ⟨fun 𝒰 ↦ ?_⟩⟩
  obtain ⟨y, _, hy⟩ := (@isCompact_univ X _ hcomp).ultrafilter_le_nhds' 𝒰 univ_mem
  exact hlss.existsUnique_closure_singleton 𝒰 ⟨y, hy⟩

/-! ### Goubault-Larrecq's characterization of (locally) strongly sober spaces -/

/-- Every locally strongly sober space is $T_0$, witnessed by uniqueness of generic limit points of
principal ultrafilters. -/
scoped instance LocallyStronglySoberSpace.toT0Space [LocallyStronglySoberSpace X] : T0Space X := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have hcl : closure ({x} : Set X) = closure ({y} : Set X) := by
    ext z
    simp only [← specializes_iff_mem_closure]
    exact ⟨hxy.symm.specializes.trans, hxy.specializes.trans⟩
  have hne : (ultrafilterLimSet (pure x : Ultrafilter X)).Nonempty := by
    rw [ultrafilterLimSet_pure]
    exact ⟨x, subset_closure (mem_singleton x)⟩
  obtain ⟨z, _, huniq⟩ :=
    LocallyStronglySoberSpace.existsUnique_closure_singleton (pure x) hne
  have hx : x = z := huniq x (ultrafilterLimSet_pure x)
  have hy : y = z := huniq y ((ultrafilterLimSet_pure x).trans hcl)
  exact hx.trans hy.symm

/-- Every locally strongly sober space is quasi-sober. -/
scoped instance LocallyStronglySoberSpace.toQuasiSober [LocallyStronglySoberSpace X] :
    QuasiSober X where
  sober {C} hC_irr hC_cl := by
    have hb : Filter.IsBasis (fun U : Set X ↦ IsOpen U ∧ (C ∩ U).Nonempty) (fun U ↦ C ∩ U) :=
      { nonempty := ⟨Set.univ, isOpen_univ, by simpa using hC_irr.nonempty⟩
        inter := fun {U₁ U₂} h₁ h₂ ↦
          ⟨U₁ ∩ U₂, ⟨h₁.1.inter h₂.1, hC_irr.isPreirreducible U₁ U₂ h₁.1 h₂.1 h₁.2 h₂.2⟩,
            fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, ⟨hz.1, hz.2.2⟩⟩⟩ }
    have hneBot : hb.filter.NeBot := hb.hasBasis.neBot_iff.mpr fun {_} hU ↦ hU.2
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le hb.filter
    have hsub₁ : C ⊆ ultrafilterLimSet 𝒰 := by
      intro y hyC
      rw [mem_ultrafilterLimSet_iff]
      refine (nhds_basis_opens y).ge_iff.mpr ?_
      rintro U ⟨hyU, hUo⟩
      have hCU : C ∩ U ∈ hb.filter :=
        hb.hasBasis.mem_of_mem (i := U) ⟨hUo, ⟨y, hyC, hyU⟩⟩
      exact h𝒰 (Filter.mem_of_superset hCU inter_subset_right)
    have hCmem : C ∈ (𝒰 : Filter X) := by
      have hCuniv : C ∩ Set.univ ∈ hb.filter :=
        hb.hasBasis.mem_of_mem (i := Set.univ) ⟨isOpen_univ, by simpa using hC_irr.nonempty⟩
      exact h𝒰 (by simpa using hCuniv)
    have hsub₂ : ultrafilterLimSet 𝒰 ⊆ C := by
      intro y hylim
      rw [← hC_cl.closure_eq, mem_closure_iff]
      intro U hUo hyU
      have hUmem : U ∈ (𝒰 : Filter X) := hylim (hUo.mem_nhds hyU)
      exact Filter.nonempty_of_mem (inter_mem hUmem hCmem)
    have heq : ultrafilterLimSet 𝒰 = C := Subset.antisymm hsub₂ hsub₁
    obtain ⟨x, hx, _⟩ :=
      LocallyStronglySoberSpace.existsUnique_closure_singleton 𝒰 (hC_irr.nonempty.mono hsub₁)
    exact ⟨x, (heq.symm.trans hx).symm⟩

/-- Every locally strongly sober space is coherent. -/
instance LocallyStronglySoberSpace.toIsCoherentSpace [LocallyStronglySoberSpace X] :
    IsCoherentSpace X where
  isCompactSaturated_inter Q₁ Q₂ h₁ h₂ := by
    refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun 𝒰 hQ₁₂ ↦ ?_,
      PaperLib.TopologicalSpace.StableUnderGeneralization.inter
        h₁.stableUnderGeneralization h₂.stableUnderGeneralization⟩
    obtain ⟨y₁, hy₁Q₁, hy₁lim⟩ :=
      h₁.isCompact.ultrafilter_le_nhds' 𝒰 (Filter.mem_of_superset hQ₁₂ inter_subset_left)
    obtain ⟨y₂, hy₂Q₂, hy₂lim⟩ :=
      h₂.isCompact.ultrafilter_le_nhds' 𝒰 (Filter.mem_of_superset hQ₁₂ inter_subset_right)
    obtain ⟨x, hx, _⟩ :=
      LocallyStronglySoberSpace.existsUnique_closure_singleton 𝒰 ⟨y₁, hy₁lim⟩
    have hxlim : (𝒰 : Filter X) ≤ 𝓝 x :=
      mem_ultrafilterLimSet_iff.mp (hx.symm ▸ subset_closure (mem_singleton x))
    have hxy₁ : x ⤳ y₁ := specializes_iff_mem_closure.mpr (hx ▸ hy₁lim)
    have hxy₂ : x ⤳ y₂ := specializes_iff_mem_closure.mpr (hx ▸ hy₂lim)
    exact ⟨x, ⟨h₁.stableUnderGeneralization hxy₁ hy₁Q₁,
      h₂.stableUnderGeneralization hxy₂ hy₂Q₂⟩, hxlim⟩

/-- Every locally strongly sober space is Keimel--Lawson weakly Hausdorff. -/
instance LocallyStronglySoberSpace.toWeaklyHausdorffSpace [LocallyStronglySoberSpace X] :
    WeaklyHausdorffSpace X := by
  refine weaklyHausdorffSpace_iff_pointwise.mpr fun x₁ x₂ W hW hsub ↦ ?_
  by_contra! hnot
  have hbasis := ((nhds_basis_opens x₁).inf (nhds_basis_opens x₂)).inf_principal Wᶜ
  have hneBot : ((𝓝 x₁ ⊓ 𝓝 x₂) ⊓ 𝓟 Wᶜ).NeBot := by
    refine hbasis.neBot_iff.mpr ?_
    rintro ⟨U₁, U₂⟩ ⟨⟨hx₁, hU₁⟩, hx₂, hU₂⟩
    exact Set.inter_compl_nonempty_iff.mpr (hnot U₁ U₂ hU₁ hU₂ hx₁ hx₂)
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le ((𝓝 x₁ ⊓ 𝓝 x₂) ⊓ 𝓟 Wᶜ)
  have hx₁lim : x₁ ∈ ultrafilterLimSet 𝒰 :=
    h𝒰.trans (inf_le_left.trans inf_le_left)
  have hx₂lim : x₂ ∈ ultrafilterLimSet 𝒰 :=
    h𝒰.trans (inf_le_left.trans inf_le_right)
  have hWc : Wᶜ ∈ (𝒰 : Filter X) :=
    le_principal_iff.mp (h𝒰.trans inf_le_right)
  obtain ⟨z, hz, _⟩ :=
    LocallyStronglySoberSpace.existsUnique_closure_singleton 𝒰 ⟨x₁, hx₁lim⟩
  have hzlim : (𝒰 : Filter X) ≤ 𝓝 z :=
    mem_ultrafilterLimSet_iff.mp (hz.symm ▸ subset_closure (mem_singleton z))
  have hzx₁ : z ∈ nhdsKer ({x₁} : Set X) :=
    mem_nhdsKer_singleton.mpr (specializes_iff_mem_closure.mpr (hz ▸ hx₁lim))
  have hzx₂ : z ∈ nhdsKer ({x₂} : Set X) :=
    mem_nhdsKer_singleton.mpr (specializes_iff_mem_closure.mpr (hz ▸ hx₂lim))
  have hWmem : W ∈ (𝒰 : Filter X) := hzlim (hW.mem_nhds (hsub ⟨hzx₁, hzx₂⟩))
  exact Filter.empty_notMem (𝒰 : Filter X) (by simpa using inter_mem hWmem hWc)

/-- **Goubault-Larrecq's theorem**: a topological space is locally strongly sober if and only if it
is sober (`QuasiSober` and `T0Space`), coherent, and Keimel--Lawson weakly Hausdorff. -/
theorem locallyStronglySoberSpace_iff_sober_coherent_weaklyHausdorff :
    LocallyStronglySoberSpace X ↔
      QuasiSober X ∧ T0Space X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X := by
  refine ⟨fun _ ↦
    ⟨LocallyStronglySoberSpace.toQuasiSober, LocallyStronglySoberSpace.toT0Space,
      inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨hq, ht0, hcoh, hkl⟩
  refine ⟨fun 𝒰 hne ↦ ?_⟩
  have hirr : IsIrreducible (ultrafilterLimSet 𝒰) := by
    refine ⟨hne, fun U₁ U₂ hU₁ hU₂ ⟨y₁, hy₁lim, hy₁U₁⟩ ⟨y₂, hy₂lim, hy₂U₂⟩ ↦ ?_⟩
    by_contra hdisj
    let Q : Set X := nhdsKer ({y₁} : Set X) ∩ nhdsKer ({y₂} : Set X)
    have hQ : IsCompactSaturated Q :=
      @IsCompactSaturated.inter X _ hcoh _ _
        (isCompactSaturated_nhdsKer_singleton y₁)
        (isCompactSaturated_nhdsKer_singleton y₂)
    have hQU : Q ⊆ U₁ ∩ U₂ :=
      inter_subset_inter
        (nhdsKer_minimal (singleton_subset_iff.mpr hy₁U₁) hU₁)
        (nhdsKer_minimal (singleton_subset_iff.mpr hy₂U₂) hU₂)
    have hmiss : ∀ z : Q, ∃ Wz : Set X, IsOpen Wz ∧ (z : X) ∈ Wz ∧ Wz ∉ 𝒰 := by
      intro z
      have hnotlim : ¬ ((𝒰 : Filter X) ≤ 𝓝 (z : X)) :=
        fun hzlim ↦ hdisj ⟨z.val, hzlim, hQU z.property⟩
      rw [(nhds_basis_opens (z : X)).ge_iff] at hnotlim
      push Not at hnotlim
      obtain ⟨Wz, ⟨hzWz, hWzo⟩, hWz_not⟩ := hnotlim
      exact ⟨Wz, hWzo, hzWz, hWz_not⟩
    choose Wz hWzo hzWz hWz_not using hmiss
    obtain ⟨F, hFcov⟩ := hQ.isCompact.elim_finite_subcover Wz hWzo
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzWz ⟨z, hz⟩⟩)
    let W : Set X := ⋃ z ∈ F, Wz z
    have hWo : IsOpen W := isOpen_biUnion fun z _ ↦ hWzo z
    have hWc : Wᶜ ∈ (𝒰 : Filter X) := by
      rw [compl_iUnion₂]
      exact (biInter_finset_mem F).mpr fun z _ ↦
        Ultrafilter.compl_mem_iff_notMem.mpr (hWz_not z)
    obtain ⟨V₁, V₂, hV₁o, hV₂o, hy₁V₁, hy₂V₂, hV₁₂W⟩ :=
      (weaklyHausdorffSpace_iff_pointwise.mp hkl) y₁ y₂ hWo hFcov
    have hV₁mem : V₁ ∈ (𝒰 : Filter X) := hy₁lim (hV₁o.mem_nhds hy₁V₁)
    have hV₂mem : V₂ ∈ (𝒰 : Filter X) := hy₂lim (hV₂o.mem_nhds hy₂V₂)
    have hWmem : W ∈ (𝒰 : Filter X) := Filter.mem_of_superset (inter_mem hV₁mem hV₂mem) hV₁₂W
    exact Filter.empty_notMem (𝒰 : Filter X) (by simpa using inter_mem hWmem hWc)
  obtain ⟨x, hx⟩ := @QuasiSober.sober X _ hq _ hirr (isClosed_ultrafilterLimSet 𝒰)
  exact ⟨x, hx.def.symm,
    fun y hy ↦ @IsGenericPoint.eq X _ _ _ _ ht0 (isGenericPoint_def.mpr hy.symm) hx⟩

/-- A topological space is strongly sober if and only if it is compact, sober (`QuasiSober` and
`T0Space`), coherent, and Keimel--Lawson weakly Hausdorff. -/
theorem stronglySoberSpace_iff_compact_sober_coherent_weaklyHausdorff :
    StronglySoberSpace X ↔
      CompactSpace X ∧ QuasiSober X ∧ T0Space X ∧ IsCoherentSpace X ∧ WeaklyHausdorffSpace X := by
  rw [stronglySoberSpace_iff_locallyStronglySober_and_compact, and_comm,
    locallyStronglySoberSpace_iff_sober_coherent_weaklyHausdorff]

/-! ### Gierz--Hofmann--Keimel--Lawson--Mislove--Scott theorem -/

/-- Every stably locally compact space is Keimel--Lawson weakly Hausdorff, via well-filteredness of
sober spaces applied to compact saturated neighborhood filters. -/
instance WeaklyHausdorffSpace.of_stablyLocallyCompactSpace [h : StablyLocallyCompactSpace X] :
    WeaklyHausdorffSpace X := by
  have : QuasiSober X := h.toQuasiSober
  have : LocallyCompactSpace X := h.toLocallyCompactSpace
  refine weaklyHausdorffSpace_iff_pointwise.mpr fun x₁ x₂ W hW hsub ↦ ?_
  let 𝒬 : X → Set (Set X) := fun x ↦ {Q : Set X | IsCompactSaturated Q ∧ x ∈ interior Q}
  have h𝒬_ne : ∀ x : X, (𝒬 x).Nonempty := fun x ↦ by
    obtain ⟨Q, hQ, hxQ, _⟩ :=
      (locallyCompactSpace_iff_exists_isCompactSaturated.mp inferInstance) x Set.univ isOpen_univ
        (mem_univ x)
    exact ⟨Q, hQ, hxQ⟩
  have h𝒬_inter : ∀ {x : X} {Q Q' : Set X}, Q ∈ 𝒬 x → Q' ∈ 𝒬 x → Q ∩ Q' ∈ 𝒬 x :=
    fun hQ hQ' ↦ ⟨hQ.1.inter hQ'.1, by rw [interior_inter]; exact ⟨hQ.2, hQ'.2⟩⟩
  have h𝒬_sInter : ∀ x : X, ⋂₀ (𝒬 x) ⊆ nhdsKer ({x} : Set X) := fun x z hz ↦ by
    refine mem_nhdsKer.mpr fun U hUo hxU ↦ ?_
    obtain ⟨Q, hQ, hxQ, hQU⟩ :=
      (locallyCompactSpace_iff_exists_isCompactSaturated.mp inferInstance) x U hUo
        (hxU (mem_singleton x))
    exact hQU (mem_sInter.mp hz Q ⟨hQ, hxQ⟩)
  let ℱ : Set (Set X) := {K : Set X | ∃ Q₁ ∈ 𝒬 x₁, ∃ Q₂ ∈ 𝒬 x₂, K = Q₁ ∩ Q₂}
  obtain ⟨Q₁₀, hQ₁₀⟩ := h𝒬_ne x₁
  obtain ⟨Q₂₀, hQ₂₀⟩ := h𝒬_ne x₂
  have hℱ : IsFilteredFamily ℱ := by
    refine ⟨⟨Q₁₀ ∩ Q₂₀, Q₁₀, hQ₁₀, Q₂₀, hQ₂₀, rfl⟩, ?_⟩
    rintro _ ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ _ ⟨Q₁', hQ₁', Q₂', hQ₂', rfl⟩
    refine ⟨(Q₁ ∩ Q₁') ∩ (Q₂ ∩ Q₂'),
      ⟨Q₁ ∩ Q₁', h𝒬_inter hQ₁ hQ₁', Q₂ ∩ Q₂', h𝒬_inter hQ₂ hQ₂', rfl⟩,
      inter_subset_inter inter_subset_left inter_subset_left,
      inter_subset_inter inter_subset_right inter_subset_right⟩
  have hK : ∀ K ∈ ℱ, IsCompactSaturated K := by
    rintro _ ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩
    exact hQ₁.1.inter hQ₂.1
  have hℱ_sub : ⋂₀ ℱ ⊆ W := by
    refine (show ⋂₀ ℱ ⊆ nhdsKer ({x₁} : Set X) ∩ nhdsKer ({x₂} : Set X) from
      fun z hz ↦ ⟨?_, ?_⟩).trans hsub
    · exact h𝒬_sInter x₁ (mem_sInter.mpr fun Q₁ hQ₁ ↦
        (mem_sInter.mp hz (Q₁ ∩ Q₂₀) ⟨Q₁, hQ₁, Q₂₀, hQ₂₀, rfl⟩).1)
    · exact h𝒬_sInter x₂ (mem_sInter.mpr fun Q₂ hQ₂ ↦
        (mem_sInter.mp hz (Q₁₀ ∩ Q₂) ⟨Q₁₀, hQ₁₀, Q₂, hQ₂, rfl⟩).2)
  have hWF : IsWellFilteredSpace X := IsWellFilteredSpace.of_quasiSober
  obtain ⟨_, ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩, hKW⟩ :=
    hWF.exists_subset_of_sInter_subset hℱ hK hW hℱ_sub
  exact ⟨interior Q₁, interior Q₂, isOpen_interior, isOpen_interior, hQ₁.2, hQ₂.2,
    (inter_subset_inter interior_subset interior_subset).trans hKW⟩

/-- A topological space is stably locally compact if and only if it is locally compact and locally
strongly sober. -/
theorem stablyLocallyCompactSpace_iff_locallyCompact_and_locallyStronglySober :
    StablyLocallyCompactSpace X ↔ LocallyCompactSpace X ∧ LocallyStronglySoberSpace X := by
  refine ⟨fun h ↦ ⟨h.toLocallyCompactSpace,
    locallyStronglySoberSpace_iff_sober_coherent_weaklyHausdorff.mpr
      ⟨h.toQuasiSober, h.toT0Space, h.toIsCoherentSpace, inferInstance⟩⟩, ?_⟩
  rintro ⟨hlc, _⟩
  exact ⟨LocallyStronglySoberSpace.toQuasiSober, LocallyStronglySoberSpace.toT0Space,
    hlc, inferInstance⟩

/-- A topological space is stably compact if and only if it is locally compact and strongly
sober. -/
theorem stablyCompactSpace_iff_locallyCompact_and_stronglySober :
    StablyCompactSpace X ↔ LocallyCompactSpace X ∧ StronglySoberSpace X := by
  rw [stablyCompactSpace_iff, stablyLocallyCompactSpace_iff_locallyCompact_and_locallyStronglySober,
    stronglySoberSpace_iff_locallyStronglySober_and_compact, and_assoc]

end StronglySober

/-! ### `[Nontrivial]` benchmark witnesses -/

section BenchmarkWitnesses

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is locally strongly sober. -/
theorem locallyStronglySoberSpace_real : LocallyStronglySoberSpace ℝ :=
  (stablyLocallyCompactSpace_iff_locallyCompact_and_locallyStronglySober.mp
    stablyLocallyCompactSpace_real).2

/-- Positive `[Nontrivial]` witness: the compact unit interval `Set.Icc (0 : ℝ) 1` is strongly
sober. -/
theorem stronglySoberSpace_unitInterval : StronglySoberSpace (Set.Icc (0 : ℝ) 1) :=
  (stablyCompactSpace_iff_locallyCompact_and_stronglySober.mp stablyCompactSpace_unitInterval).2

/-- Positive `[Nontrivial]` non-$T_1$ witness: `ℕ` equipped with the Alexandroff upper-set topology
`Topology.WithUpperSet ℕ` is Keimel--Lawson weakly Hausdorff. -/
theorem weaklyHausdorffSpace_withUpperSet_nat : WeaklyHausdorffSpace (Topology.WithUpperSet ℕ) :=
  WeaklyHausdorffSpace.of_alexandrovDiscrete

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is coherent (because it is Noetherian). -/
theorem isCoherentSpace_cofinite_nat : IsCoherentSpace (CofiniteTopology ℕ) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not locally strongly sober. -/
theorem not_locallyStronglySoberSpace_cofinite_nat :
    ¬ LocallyStronglySoberSpace (CofiniteTopology ℕ) :=
  fun h ↦ not_weaklyHausdorffSpace_cofinite_nat
    (@LocallyStronglySoberSpace.toWeaklyHausdorffSpace _ _ h)

/-- Combined `[Nontrivial]` separating witness: `CofiniteTopology ℕ` is compact, $T_1$, and
coherent, yet neither Keimel--Lawson weakly Hausdorff nor locally strongly sober. -/
theorem exists_nontrivial_compact_t1_coherent_not_weaklyHausdorff :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      CompactSpace X ∧ T1Space X ∧ IsCoherentSpace X ∧
        ¬ WeaklyHausdorffSpace X ∧ ¬ LocallyStronglySoberSpace X :=
  ⟨CofiniteTopology ℕ, inferInstance,
    (Equiv.nontrivial_congr CofiniteTopology.of.symm).mpr inferInstance,
    inferInstance, inferInstance, inferInstance,
    not_weaklyHausdorffSpace_cofinite_nat,
    not_locallyStronglySoberSpace_cofinite_nat⟩

end BenchmarkWitnesses

end PaperLib.TopologicalSpace
