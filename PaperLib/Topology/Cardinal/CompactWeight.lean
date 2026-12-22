module

public import PaperLib.Topology.Cardinal.CompactSneider
public import PaperLib.Topology.CompactOpen.JacksonSubbasis
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.UniformSpace.OfCompactT2

import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Engelking Weight, Compact Weight, $k$-Covering Maps, and Tightness of $C(C, K)$

This module develops the *Engelking weight* $w_{\aleph_0}(X) = \max(\aleph_0, w(X))$
(`TopologicalSpace.engelkingWeight`), the *compact weight* $kw(X) = \sup_{K \in \mathcal{K}(X)}
w_{\aleph_0}(K)$ (`TopologicalSpace.compactWeight`), uniformity bases on compact Hausdorff spaces
bounded by the Engelking weight (Engelking 8.3.13), character and tightness bounds on $C(C, K)$ for
compact $C$ and compact Hausdorff $K$ (Engelking 8.2.7), $k$-covering maps
(`Topology.IsKCoveringMap`) and weight/compact-weight monotonicity under continuous surjections and
continuous $k$-covering maps (Engelking 3.3.7), and coproduct and product bounds for compact weight
(including Engelking 2.3.13) alongside concrete witnesses on $\mathbb{R}$, discrete $\mathbb{R}$,
and $\{0, 1\}^{\omega_1}$.

## Main declarations

- `TopologicalSpace.engelkingWeight`, `TopologicalSpace.engelkingWeight_def`,
  `TopologicalSpace.aleph0_le_engelkingWeight`,
  `TopologicalSpace.topologicalWeight_le_engelkingWeight`,
  `TopologicalSpace.engelkingWeight_eq_topologicalWeight`,
  `TopologicalSpace.engelkingWeight_eq_aleph0_of_secondCountableTopology`,
  `TopologicalSpace.engelkingWeight_eq_aleph0_of_finite`,
  `TopologicalSpace.lift_engelkingWeight_le_of_isEmbedding`,
  `TopologicalSpace.engelkingWeight_le_of_isEmbedding`,
  `Homeomorph.lift_engelkingWeight_eq`, `Homeomorph.engelkingWeight_eq`: the Engelking weight
  $\max(\aleph_0, w(X))$ and its embedding and homeomorphism properties.
- `TopologicalSpace.compactWeight`, `TopologicalSpace.bddAbove_range_engelkingWeight_compacts`,
  `TopologicalSpace.compactWeight_def`, `TopologicalSpace.aleph0_le_compactWeight`,
  `TopologicalSpace.compactWeight_le_engelkingWeight`,
  `TopologicalSpace.engelkingWeight_le_compactWeight_of_isCompact`,
  `TopologicalSpace.compactWeight_le_iff`, `TopologicalSpace.lift_compactWeight_le_of_isEmbedding`,
  `TopologicalSpace.compactWeight_le_of_isEmbedding`, `Homeomorph.lift_compactWeight_eq`,
  `Homeomorph.compactWeight_eq`,
  `TopologicalSpace.compactWeight_eq_aleph0_of_secondCountableTopology`,
  `TopologicalSpace.compactWeight_le_aleph0_of_forall_isCompact_secondCountable`,
  `TopologicalSpace.compactWeight_eq_engelkingWeight_of_compactSpace`: the compact weight $kw(X)$
  and its basic characterizations.
- `UniformSpace.exists_basis_uniformity_card_le_engelkingWeight`,
  `UniformSpace.spaceCharacter_le_of_hasBasis_uniformity`,
  `ContinuousMap.spaceCharacter_le_engelkingWeight_of_compactSpace`,
  `ContinuousMap.spaceCharacter_le_engelkingWeight_of_compactSpace'`,
  `ContinuousMap.topologicalTightness_le_engelkingWeight_of_compactSpace`,
  `ContinuousMap.topologicalTightness_le_engelkingWeight_of_compactSpace'`,
  `ContinuousMap.isCountablyTight_of_compactSpace_of_secondCountableTopology`: uniformity bases
  of compact Hausdorff spaces and character/tightness bounds on $C(C, K)$.
- `Topology.IsKCoveringMap`, `Topology.isKCoveringMap_def`, `Topology.isKCoveringMap_iff`,
  `Topology.IsKCoveringMap.surjective`, `Topology.IsKCoveringMap.id`,
  `Topology.IsKCoveringMap.comp`, `Topology.IsKCoveringMap.of_isCompactCoveringMap`,
  `Topology.IsKCoveringMap.isCompactCoveringMap`,
  `Topology.IsKCoveringMap.iff_isCompactCoveringMap`, `Homeomorph.isKCoveringMap`,
  `TopologicalSpace.engelkingWeight_le_of_continuous_surjective_of_compactSpace`,
  `TopologicalSpace.engelkingWeight_le_of_continuous_surjective_of_compactSpace'`,
  `TopologicalSpace.compactWeight_le_of_isKCoveringMap`,
  `TopologicalSpace.compactWeight_le_of_isKCoveringMap'`: $k$-covering maps and image-weight
  bounds for compacta and $k$-covering maps.
- `TopologicalSpace.compactWeight_sigma`, `TopologicalSpace.compactWeight_sigma'`,
  `TopologicalSpace.topologicalWeight_pi_le`, `TopologicalSpace.topologicalWeight_pi_le'`,
  `TopologicalSpace.le_compactWeight_pi`, `TopologicalSpace.le_compactWeight_pi'`,
  `TopologicalSpace.compactWeight_pi_le`, `TopologicalSpace.compactWeight_pi_le'`,
  `TopologicalSpace.compactWeight_prod_le`, `TopologicalSpace.compactWeight_prod_le'`,
  `TopologicalSpace.le_compactWeight_prod_left`, `TopologicalSpace.le_compactWeight_prod_left'`,
  `TopologicalSpace.le_compactWeight_prod_right`, `TopologicalSpace.le_compactWeight_prod_right'`,
  `TopologicalSpace.compactWeight_prod_eq`, `TopologicalSpace.compactWeight_prod_eq'`,
  `TopologicalSpace.lift_mk_le_engelkingWeight_pi`,
  `TopologicalSpace.lift_mk_le_compactWeight_pi`: coproduct and product bounds for weight and
  compact weight.
- `TopologicalSpace.compactWeight_real`, `TopologicalSpace.compactWeight_pi_bool_omega1`,
  `TopologicalSpace.aleph0_lt_compactWeight_pi_bool_omega1`,
  `Topology.not_isKCoveringMap_discreteToReal`,
  `TopologicalSpace.compactWeight_discrete_real_lt_engelkingWeight`: concrete witnesses and
  sharpness counterexamples.

## References

* Rafael Dahmen, Gábor Lukács, *Long colimits of topological groups IV: Spaces with socks*,
  arXiv:2109.02092 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Set TopologicalSpace Topology

universe u v w

/-! ### 1. Engelking Weight and Compact Weight -/

namespace TopologicalSpace

section EngelkingWeight

/-- The *Engelking weight* $w_{\aleph_0}(X) = \max(\aleph_0, w(X))$ of a topological space $X$. -/
noncomputable def engelkingWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  max Cardinal.aleph0 (topologicalWeight X)

/-- Definitional unfolding of `TopologicalSpace.engelkingWeight`. -/
lemma engelkingWeight_def (X : Type u) [TopologicalSpace X] :
    engelkingWeight X = max Cardinal.aleph0 (topologicalWeight X) :=
  rfl

/-- The Engelking weight of any topological space is at least $\aleph_0$. -/
@[simp]
theorem aleph0_le_engelkingWeight (X : Type u) [TopologicalSpace X] :
    Cardinal.aleph0 ≤ engelkingWeight X :=
  le_max_left _ _

/-- The topological weight of any space is at most its Engelking weight. -/
theorem topologicalWeight_le_engelkingWeight (X : Type u) [TopologicalSpace X] :
    topologicalWeight X ≤ engelkingWeight X :=
  le_max_right _ _

/-- When $\aleph_0 \le w(X)$, the Engelking weight equals the topological weight $w(X)$. -/
theorem engelkingWeight_eq_topologicalWeight {X : Type u} [TopologicalSpace X]
    (h : Cardinal.aleph0 ≤ topologicalWeight X) :
    engelkingWeight X = topologicalWeight X :=
  max_eq_right h

/-- Every second-countable topological space has Engelking weight $\aleph_0$. -/
@[simp, grind =]
theorem engelkingWeight_eq_aleph0_of_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] :
    engelkingWeight X = Cardinal.aleph0 := by
  obtain ⟨ℬ, hℬcnt, -, hℬbasis⟩ := exists_countable_basis X
  have : Countable ↥ℬ := hℬcnt.to_subtype
  exact max_eq_left
    ((topologicalWeight_le_card_of_isTopologicalBasis hℬbasis).trans Cardinal.mk_le_aleph0)

/-- Every finite topological space has Engelking weight $\aleph_0$. -/
theorem engelkingWeight_eq_aleph0_of_finite (X : Type u) [TopologicalSpace X] [Finite X] :
    engelkingWeight X = Cardinal.aleph0 :=
  engelkingWeight_eq_aleph0_of_secondCountableTopology X

private lemma lift_topologicalWeight_le_of_isEmbedding {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    Cardinal.lift.{v, u} (topologicalWeight X) ≤ Cardinal.lift.{u, v} (topologicalWeight Y) := by
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
  have hℬ' : IsTopologicalBasis ((Set.preimage f) '' ℬ) := by
    rw [hf.eq_induced]
    exact hℬbasis.induced f
  calc
    Cardinal.lift.{v, u} (topologicalWeight X)
        ≤ Cardinal.lift.{v, u} #((Set.preimage f) '' ℬ) :=
      Cardinal.lift_le.mpr (topologicalWeight_le_card_of_isTopologicalBasis hℬ')
    _ ≤ Cardinal.lift.{u, v} #↥ℬ := Cardinal.mk_image_le_lift
    _ = Cardinal.lift.{u, v} (topologicalWeight Y) := by rw [hℬcard]

/-- Cross-universe embedding monotonicity of `TopologicalSpace.engelkingWeight`: if
$f : X \to Y$ is a topological embedding, then
$\mathrm{lift}(w_{\aleph_0}(X)) \le \mathrm{lift}(w_{\aleph_0}(Y))$. -/
theorem lift_engelkingWeight_le_of_isEmbedding {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    Cardinal.lift.{v, u} (engelkingWeight X) ≤ Cardinal.lift.{u, v} (engelkingWeight Y) := by
  simp only [engelkingWeight_def, Cardinal.lift_max, Cardinal.lift_aleph0]
  exact max_le (le_max_left _ _)
    ((lift_topologicalWeight_le_of_isEmbedding hf).trans (le_max_right _ _))

/-- Embedding monotonicity of `TopologicalSpace.engelkingWeight` in a fixed universe: if
$f : X \to Y$ is a topological embedding, then $w_{\aleph_0}(X) \le w_{\aleph_0}(Y)$. -/
theorem engelkingWeight_le_of_isEmbedding {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) :
    engelkingWeight X ≤ engelkingWeight Y := by
  simpa using lift_engelkingWeight_le_of_isEmbedding hf

end EngelkingWeight

end TopologicalSpace

namespace Homeomorph

/-- Cross-universe homeomorphism invariance of `TopologicalSpace.engelkingWeight`. -/
theorem lift_engelkingWeight_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v, u} (engelkingWeight X) = Cardinal.lift.{u, v} (engelkingWeight Y) :=
  le_antisymm (lift_engelkingWeight_le_of_isEmbedding e.isEmbedding)
    (lift_engelkingWeight_le_of_isEmbedding e.symm.isEmbedding)

/-- Homeomorphic topological spaces in the same universe have equal Engelking weight. -/
theorem engelkingWeight_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    engelkingWeight X = engelkingWeight Y :=
  le_antisymm (engelkingWeight_le_of_isEmbedding e.isEmbedding)
    (engelkingWeight_le_of_isEmbedding e.symm.isEmbedding)

end Homeomorph

namespace TopologicalSpace

section CompactWeight

/-- The *compact weight* $kw(X) = \sup_{K \in \mathcal{K}(X)} w_{\aleph_0}(K)$ of a topological
space $X$. -/
noncomputable def compactWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ K : Compacts X, engelkingWeight ↥K

/-- Definitional unfolding of `TopologicalSpace.compactWeight`. -/
lemma compactWeight_def (X : Type u) [TopologicalSpace X] :
    compactWeight X = ⨆ K : Compacts X, engelkingWeight ↥K :=
  rfl

/-- The range of Engelking weights of compact subsets of $X$ is bounded above by
$w_{\aleph_0}(X)$. -/
theorem bddAbove_range_engelkingWeight_compacts (X : Type u) [TopologicalSpace X] :
    BddAbove (Set.range fun K : Compacts X ↦ engelkingWeight ↥K) := by
  refine ⟨engelkingWeight X, ?_⟩
  rintro _ ⟨K, rfl⟩
  exact engelkingWeight_le_of_isEmbedding IsEmbedding.subtypeVal

/-- The compact weight of any topological space is at least $\aleph_0$. -/
@[simp]
theorem aleph0_le_compactWeight (X : Type u) [TopologicalSpace X] :
    Cardinal.aleph0 ≤ compactWeight X :=
  (aleph0_le_engelkingWeight ↥(⊥ : Compacts X)).trans
    (le_ciSup (bddAbove_range_engelkingWeight_compacts X) ⊥)

/-- The compact weight of any topological space is at most its Engelking weight. -/
theorem compactWeight_le_engelkingWeight (X : Type u) [TopologicalSpace X] :
    compactWeight X ≤ engelkingWeight X :=
  ciSup_le' fun _ ↦ engelkingWeight_le_of_isEmbedding IsEmbedding.subtypeVal

/-- For any compact subset $K \subseteq X$, $w_{\aleph_0}(K) \le kw(X)$. -/
theorem engelkingWeight_le_compactWeight_of_isCompact {X : Type u} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) :
    engelkingWeight ↥K ≤ compactWeight X :=
  le_ciSup (bddAbove_range_engelkingWeight_compacts X) ⟨K, hK⟩

/-- Threshold characterization of `TopologicalSpace.compactWeight`: $kw(X) \le \kappa$ if and only
if $w_{\aleph_0}(K) \le \kappa$ for every compact subset $K \subseteq X$. -/
theorem compactWeight_le_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    compactWeight X ≤ κ ↔ ∀ ⦃K : Set X⦄, IsCompact K → engelkingWeight ↥K ≤ κ :=
  ⟨fun h _ hK ↦ (engelkingWeight_le_compactWeight_of_isCompact hK).trans h,
    fun h ↦ ciSup_le' fun K ↦ h K.isCompact⟩

/-- Cross-universe embedding monotonicity of `TopologicalSpace.compactWeight`. -/
theorem lift_compactWeight_le_of_isEmbedding {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    Cardinal.lift.{v, u} (compactWeight X) ≤ Cardinal.lift.{u, v} (compactWeight Y) := by
  rw [compactWeight_def, Cardinal.lift_iSup (bddAbove_range_engelkingWeight_compacts X)]
  refine ciSup_le' fun K ↦ ?_
  let g : ↥K → ↥(f '' K.carrier) := fun x ↦ ⟨f x.val, mem_image_of_mem f x.property⟩
  have hg_cont : Continuous g := (hf.continuous.comp continuous_subtypeVal).subtype_mk _
  have hg_emb : IsEmbedding g := by
    refine IsEmbedding.of_comp hg_cont continuous_subtypeVal ?_
    simpa [Function.comp_def, g] using hf.comp IsEmbedding.subtypeVal
  calc
    Cardinal.lift.{v, u} (engelkingWeight ↥K)
        ≤ Cardinal.lift.{u, v} (engelkingWeight ↥(f '' K.carrier)) :=
      lift_engelkingWeight_le_of_isEmbedding hg_emb
    _ ≤ Cardinal.lift.{u, v} (compactWeight Y) :=
      Cardinal.lift_le.mpr (engelkingWeight_le_compactWeight_of_isCompact
        (K.isCompact.image hf.continuous))

/-- Embedding monotonicity of `TopologicalSpace.compactWeight` in a fixed universe. -/
theorem compactWeight_le_of_isEmbedding {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) :
    compactWeight X ≤ compactWeight Y := by
  simpa using lift_compactWeight_le_of_isEmbedding hf

/-- Every second-countable topological space has compact weight $\aleph_0$. -/
@[simp, grind =]
theorem compactWeight_eq_aleph0_of_secondCountableTopology (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] :
    compactWeight X = Cardinal.aleph0 :=
  le_antisymm
    ((compactWeight_le_engelkingWeight X).trans_eq
      (engelkingWeight_eq_aleph0_of_secondCountableTopology X))
    (aleph0_le_compactWeight X)

/-- If every compact subset of $X$ is second-countable, then $kw(X) \le \aleph_0$. -/
theorem compactWeight_le_aleph0_of_forall_isCompact_secondCountable {X : Type u}
    [TopologicalSpace X] (h : ∀ ⦃K : Set X⦄, IsCompact K → SecondCountableTopology ↥K) :
    compactWeight X ≤ Cardinal.aleph0 :=
  compactWeight_le_iff.mpr fun K hK ↦
    have : SecondCountableTopology ↥K := h hK
    (engelkingWeight_eq_aleph0_of_secondCountableTopology ↥K).le

/-- Every compact topological space satisfies $kw(X) = w_{\aleph_0}(X)$. -/
theorem compactWeight_eq_engelkingWeight_of_compactSpace (X : Type u) [TopologicalSpace X]
    [CompactSpace X] :
    compactWeight X = engelkingWeight X :=
  le_antisymm (compactWeight_le_engelkingWeight X)
    ((Homeomorph.Set.univ X).symm.engelkingWeight_eq.trans_le
      (engelkingWeight_le_compactWeight_of_isCompact isCompact_univ))

end CompactWeight

end TopologicalSpace

namespace Homeomorph

/-- Cross-universe homeomorphism invariance of `TopologicalSpace.compactWeight`. -/
theorem lift_compactWeight_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v, u} (compactWeight X) = Cardinal.lift.{u, v} (compactWeight Y) :=
  le_antisymm (lift_compactWeight_le_of_isEmbedding e.isEmbedding)
    (lift_compactWeight_le_of_isEmbedding e.symm.isEmbedding)

/-- Homeomorphic topological spaces in the same universe have equal compact weight. -/
theorem compactWeight_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    compactWeight X = compactWeight Y :=
  le_antisymm (compactWeight_le_of_isEmbedding e.isEmbedding)
    (compactWeight_le_of_isEmbedding e.symm.isEmbedding)

end Homeomorph

/-! ### 2. Uniformity Bases on Compacta and Tightness of `C(C, K)` -/

namespace UniformSpace

open scoped Uniformity

private lemma mk_finset_le_max_aleph0 (α : Type u) :
    #(Finset α) ≤ max Cardinal.aleph0 #α := by
  classical
  have hsurj : Function.Surjective (List.toFinset : List α → Finset α) := fun F ↦
    ⟨F.toList, F.toList_toFinset⟩
  exact (Cardinal.mk_le_of_surjective hsurj).trans (Cardinal.mk_list_le_max α)

/-- For any compact Hausdorff space $K$, the unique compatible uniformity
`uniformSpaceOfCompactR1` admits a uniformity basis of cardinality at most $w_{\aleph_0}(K)$,
formed by finite unions $\bigcup_{B \in \mathcal{F}} B \times B$ over finite covers
$\mathcal{F} \subseteq \mathcal{B}$ drawn from a minimal topological basis $\mathcal{B}$ of $K$.
-/
theorem exists_basis_uniformity_card_le_engelkingWeight (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    ∃ 𝒰 : Set (Set (K × K)),
      (@uniformity K uniformSpaceOfCompactR1).HasBasis (· ∈ 𝒰) id ∧
        #𝒰 ≤ engelkingWeight K := by
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight K
  let Covers : Set (Finset ↥ℬ) := {ℱ | (⋃ B ∈ ℱ, B.val) = Set.univ}
  let uOf : Finset ↥ℬ → Set (K × K) := fun ℱ ↦ ⋃ B ∈ ℱ, B.val ×ˢ B.val
  let 𝒰 : Set (Set (K × K)) := uOf '' Covers
  refine ⟨𝒰, Filter.hasBasis_iff.mpr fun W ↦ ⟨fun hW ↦ ?_, ?_⟩, ?_⟩
  · have hpt : ∀ x : K, ∃ B : ↥ℬ, x ∈ B.val ∧ B.val ×ˢ B.val ⊆ W := by
      intro x
      have hWnhds : W ∈ 𝓝 (x, x) :=
        mem_nhdsSet_iff_forall.mp hW (x, x) (Set.mem_diagonal x)
      obtain ⟨U, hUsub, hUopen, hxxU⟩ := _root_.mem_nhds_iff.mp hWnhds
      obtain ⟨V₁, V₂, hV₁o, hV₂o, hxV₁, hxV₂, hV₁₂⟩ := isOpen_prod_iff.mp hUopen x x hxxU
      obtain ⟨B, hBℬ, hxB, hBV⟩ :=
        hℬbasis.exists_subset_of_mem_open (show x ∈ V₁ ∩ V₂ from ⟨hxV₁, hxV₂⟩) (hV₁o.inter hV₂o)
      exact ⟨⟨B, hBℬ⟩, hxB,
        (Set.prod_mono (hBV.trans inter_subset_left) (hBV.trans inter_subset_right)).trans
          (hV₁₂.trans hUsub)⟩
    choose B hxB hBW using hpt
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : K ↦ (B x).val)
      (fun x ↦ hℬbasis.isOpen (B x).property) (fun x _ ↦ mem_iUnion.mpr ⟨x, hxB x⟩)
    classical
    let ℱ : Finset ↥ℬ := t.image B
    have hℱcov : ℱ ∈ Covers := by
      ext y
      simp only [mem_iUnion, exists_prop, mem_univ, iff_true, ℱ, Finset.mem_image]
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht (mem_univ y))
      exact ⟨B x, ⟨x, hxt, rfl⟩, hyx⟩
    refine ⟨uOf ℱ, mem_image_of_mem uOf hℱcov, iUnion₂_subset fun C hCℱ ↦ ?_⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hCℱ
    exact hBW x
  · rintro ⟨U, ⟨ℱ, hℱcov, rfl⟩, hUW⟩
    have hopen : IsOpen (uOf ℱ) :=
      isOpen_biUnion fun C _ ↦ (hℬbasis.isOpen C.property).prod (hℬbasis.isOpen C.property)
    have hmem : uOf ℱ ∈ (@uniformity K uniformSpaceOfCompactR1) := by
      refine hopen.mem_nhdsSet.mpr ?_
      rintro ⟨x, y⟩ (rfl : x = y)
      have hxU : x ∈ ⋃ C ∈ ℱ, C.val := hℱcov.symm ▸ mem_univ x
      obtain ⟨C, hCℱ, hxC⟩ := mem_iUnion₂.mp hxU
      exact mem_iUnion₂.mpr ⟨C, hCℱ, hxC, hxC⟩
    exact (@uniformity K uniformSpaceOfCompactR1).sets_of_superset hmem hUW
  · calc
      #𝒰 ≤ #↥Covers := Cardinal.mk_image_le
      _ ≤ #(Finset ↥ℬ) := Cardinal.mk_set_le Covers
      _ ≤ max Cardinal.aleph0 #↥ℬ := mk_finset_le_max_aleph0 ↥ℬ
      _ = engelkingWeight K := by rw [hℬcard, engelkingWeight_def]

/-- If the uniformity filter of a uniform space $Y$ admits a basis indexed by $\{i \in \iota \mid
p(i)\}$, then the lifted character of $Y$ is at most $\mathrm{lift}(\#\{i \in \iota \mid p(i)\})$.
-/
theorem spaceCharacter_le_of_hasBasis_uniformity {Y : Type w} [UniformSpace Y]
    {ι : Type v} {p : ι → Prop} {V : ι → Set (Y × Y)}
    (h : (𝓤 Y).HasBasis p V) :
    Cardinal.lift.{v, w} (spaceCharacter Y) ≤ Cardinal.lift.{w, v} #{i : ι // p i} := by
  rw [spaceCharacter_def, Cardinal.lift_iSup (bddAbove_range_pointCharacter Y)]
  refine ciSup_le' fun y ↦ ?_
  let ℱ : Set (Set Y) :=
    Set.range fun i : {i : ι // p i} ↦ interior (SetRel.ball (V i.val : SetRel Y Y) y)
  have hsub : ℱ ⊆ openNhds y := by
    rintro _ ⟨i, rfl⟩
    refine ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact SetRel.ball_mem_nhds y (h.mem_of_mem i.property)
  have hbase : ∀ U ∈ openNhds y, ∃ B ∈ ℱ, B ⊆ U := by
    intro U ⟨hUo, hyU⟩
    obtain ⟨i, hpi, hiU⟩ := (nhds_basis_uniformity h).mem_iff.mp (hUo.mem_nhds hyU)
    exact ⟨interior (SetRel.ball (V i : SetRel Y Y) y), ⟨⟨i, hpi⟩, rfl⟩,
      interior_subset.trans hiU⟩
  calc
    Cardinal.lift.{v, w} (pointCharacter y) ≤ Cardinal.lift.{v, w} #ℱ :=
      Cardinal.lift_le.mpr (pointCharacter_le_of_isBase hsub hbase)
    _ ≤ Cardinal.lift.{w, v} #{i : ι // p i} := Cardinal.mk_range_le_lift

end UniformSpace

namespace ContinuousMap

open UniformSpace
open scoped Uniformity

/-- For a compact space $C : \mathrm{Type}\,u$ and a compact Hausdorff space $K : \mathrm{Type}\,v$,
the character of $C(C, K)$ satisfies $\chi(C(C, K)) \le \mathrm{lift}(w_{\aleph_0}(K))$. -/
theorem spaceCharacter_le_engelkingWeight_of_compactSpace (C : Type u) (K : Type v)
    [TopologicalSpace C] [CompactSpace C] [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    spaceCharacter C(C, K) ≤ Cardinal.lift.{u, v} (engelkingWeight K) := by
  let : UniformSpace K := uniformSpaceOfCompactR1
  obtain ⟨𝒰, h𝒰basis, h𝒰card⟩ := exists_basis_uniformity_card_le_engelkingWeight K
  let : UniformSpace C(C, K) := compactConvergenceUniformSpace
  have hCbasis : (𝓤 C(C, K)).HasBasis (· ∈ 𝒰) fun V ↦
      {fg : C(C, K) × C(C, K) | ∀ x : C, (fg.1 x, fg.2 x) ∈ V} :=
    h𝒰basis.compactConvergenceUniformity_of_compact
  have hle := spaceCharacter_le_of_hasBasis_uniformity hCbasis
  rw [Cardinal.lift_id'.{v, max u v}, Cardinal.lift_umax] at hle
  exact hle.trans (Cardinal.lift_le.mpr h𝒰card)

/-- Same-universe specialization of
`ContinuousMap.spaceCharacter_le_engelkingWeight_of_compactSpace`: for compact $C$ and compact
Hausdorff $K$ in the same universe, $\chi(C(C, K)) \le w_{\aleph_0}(K)$. -/
theorem spaceCharacter_le_engelkingWeight_of_compactSpace' (C K : Type u)
    [TopologicalSpace C] [CompactSpace C] [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    spaceCharacter C(C, K) ≤ engelkingWeight K := by
  simpa using spaceCharacter_le_engelkingWeight_of_compactSpace C K

/-- For a compact space $C : \mathrm{Type}\,u$ and a compact Hausdorff space $K : \mathrm{Type}\,v$,
the tightness of $C(C, K)$ satisfies $t(C(C, K)) \le \mathrm{lift}(w_{\aleph_0}(K))$. -/
theorem topologicalTightness_le_engelkingWeight_of_compactSpace (C : Type u) (K : Type v)
    [TopologicalSpace C] [CompactSpace C] [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    topologicalTightness C(C, K) ≤ Cardinal.lift.{u, v} (engelkingWeight K) :=
  (topologicalTightness_le_spaceCharacter C(C, K)).trans
    (spaceCharacter_le_engelkingWeight_of_compactSpace C K)

/-- Same-universe specialization of
`ContinuousMap.topologicalTightness_le_engelkingWeight_of_compactSpace`: for compact $C$ and
compact Hausdorff $K$ in the same universe, $t(C(C, K)) \le w_{\aleph_0}(K)$. -/
theorem topologicalTightness_le_engelkingWeight_of_compactSpace' (C K : Type u)
    [TopologicalSpace C] [CompactSpace C] [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    topologicalTightness C(C, K) ≤ engelkingWeight K := by
  simpa using topologicalTightness_le_engelkingWeight_of_compactSpace C K

/-- For any compact space $C$ and any second-countable compact Hausdorff space $K$, the function
space $C(C, K)$ has countable tightness. -/
theorem isCountablyTight_of_compactSpace_of_secondCountableTopology (C : Type u) (K : Type v)
    [TopologicalSpace C] [CompactSpace C] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] :
    IsCountablyTight C(C, K) := by
  rw [isCountablyTight_iff_topologicalTightness_le_aleph0]
  have hle := topologicalTightness_le_engelkingWeight_of_compactSpace C K
  rwa [engelkingWeight_eq_aleph0_of_secondCountableTopology K, Cardinal.lift_aleph0] at hle

end ContinuousMap

/-! ### 3. $k$-Covering Maps and Engelking 3.3.7 -/

namespace Topology

section KCovering

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $f : X \to Y$ between topological spaces is *$k$-covering* if every compact subset
$C \subseteq Y$ is covered by the image $f(K)$ of some compact subset $K \subseteq X$. -/
def IsKCoveringMap (f : X → Y) : Prop :=
  ∀ ⦃C : Set Y⦄, IsCompact C → ∃ K : Set X, IsCompact K ∧ C ⊆ f '' K

/-- Definitional unfolding of `Topology.IsKCoveringMap`. -/
lemma isKCoveringMap_def (f : X → Y) :
    IsKCoveringMap f = ∀ ⦃C : Set Y⦄, IsCompact C → ∃ K : Set X, IsCompact K ∧ C ⊆ f '' K :=
  rfl

/-- Unfolding characterization of `Topology.IsKCoveringMap`. -/
@[grind =]
lemma isKCoveringMap_iff {f : X → Y} :
    IsKCoveringMap f ↔ ∀ ⦃C : Set Y⦄, IsCompact C → ∃ K : Set X, IsCompact K ∧ C ⊆ f '' K :=
  Iff.rfl

namespace IsKCoveringMap

/-- Every $k$-covering map is surjective. -/
theorem surjective {f : X → Y} (hf : IsKCoveringMap f) : Function.Surjective f := by
  intro y
  obtain ⟨K, -, hK⟩ := hf (isCompact_singleton (x := y))
  obtain ⟨x, -, hxy⟩ := hK (mem_singleton y)
  exact ⟨x, hxy⟩

/-- The identity map on any topological space is $k$-covering. -/
@[simp]
protected theorem id : IsKCoveringMap (id : X → X) :=
  fun C hC ↦ ⟨C, hC, by simp⟩

/-- $k$-covering maps are closed under composition. -/
theorem comp {g : Y → Z} {f : X → Y} (hg : IsKCoveringMap g) (hf : IsKCoveringMap f) :
    IsKCoveringMap (g ∘ f) := by
  intro C hC
  obtain ⟨M, hMc, hCM⟩ := hg hC
  obtain ⟨K, hKc, hMK⟩ := hf hMc
  refine ⟨K, hKc, hCM.trans ((Set.image_mono hMK).trans ?_)⟩
  rw [Set.image_comp]

/-- Every compact-covering map is $k$-covering. -/
theorem of_isCompactCoveringMap {f : X → Y} (hf : PaperLib.Topology.IsCompactCoveringMap f) :
    IsKCoveringMap f := by
  intro C hC
  obtain ⟨K, hKc, hKeq⟩ := hf hC
  exact ⟨K, hKc, hKeq.symm.subset⟩

/-- Every continuous $k$-covering map into a Hausdorff space is compact-covering. -/
theorem isCompactCoveringMap [T2Space Y] {f : X → Y} (hfc : Continuous f)
    (hf : IsKCoveringMap f) :
    PaperLib.Topology.IsCompactCoveringMap f := by
  intro C hC
  obtain ⟨K, hKc, hCK⟩ := hf hC
  refine ⟨K ∩ f ⁻¹' C, hKc.inter_right (hC.isClosed.preimage hfc), ?_⟩
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, ⟨-, hxC⟩, rfl⟩
    exact hxC
  · obtain ⟨x, hxK, rfl⟩ := hCK hy
    exact ⟨x, ⟨hxK, hy⟩, rfl⟩

/-- A continuous map into a Hausdorff space is $k$-covering if and only if it is
compact-covering. -/
theorem iff_isCompactCoveringMap [T2Space Y] {f : X → Y} (hfc : Continuous f) :
    IsKCoveringMap f ↔ PaperLib.Topology.IsCompactCoveringMap f :=
  ⟨fun hf ↦ hf.isCompactCoveringMap hfc, of_isCompactCoveringMap⟩

end IsKCoveringMap

end KCovering

end Topology

/-- Every homeomorphism is $k$-covering. -/
theorem Homeomorph.isKCoveringMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    IsKCoveringMap e :=
  IsKCoveringMap.of_isCompactCoveringMap (PaperLib.Homeomorph.isCompactCoveringMap e)

namespace TopologicalSpace

section ImageBounds

private lemma lift_networkWeight_le_of_continuous_surjective {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) :
    Cardinal.lift.{u, v} (networkWeight B) ≤ Cardinal.lift.{v, u} (networkWeight A) := by
  obtain ⟨𝒩, h𝒩net, h𝒩card⟩ := exists_isTopologicalNetwork_card_le A
  have himg_net : IsTopologicalNetwork ((Set.image f) '' 𝒩) := by
    rw [isTopologicalNetwork_iff]
    intro U hU b hbU
    obtain ⟨a, rfl⟩ := hf_surj b
    obtain ⟨N, hN𝒩, haN, hNU⟩ := h𝒩net.exists_mem_subset (hU.preimage hf_cont) hbU
    exact ⟨f '' N, mem_image_of_mem _ hN𝒩, mem_image_of_mem f haN, image_subset_iff.mpr hNU⟩
  calc
    Cardinal.lift.{u, v} (networkWeight B)
        ≤ Cardinal.lift.{u, v} #((Set.image f) '' 𝒩) :=
      Cardinal.lift_le.mpr (networkWeight_le_of_isTopologicalNetwork himg_net)
    _ ≤ Cardinal.lift.{v, u} #𝒩 := Cardinal.mk_image_le_lift
    _ ≤ Cardinal.lift.{v, u} (networkWeight A) := Cardinal.lift_le.mpr h𝒩card

/-- If $f : A \to B$ is a continuous surjection from a compact space $A$ onto a Hausdorff space $B$,
then $\mathrm{lift}(w_{\aleph_0}(B)) \le \mathrm{lift}(w_{\aleph_0}(A))$. -/
theorem engelkingWeight_le_of_continuous_surjective_of_compactSpace {A : Type u} {B : Type v}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B] {f : A → B}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    Cardinal.lift.{u, v} (engelkingWeight B) ≤ Cardinal.lift.{v, u} (engelkingWeight A) := by
  have : CompactSpace B := ⟨hf_surj.range_eq ▸ isCompact_range hf_cont⟩
  have hB : engelkingWeight B ≤ max Cardinal.aleph0 (networkWeight B) :=
    max_le (le_max_left _ _) (topologicalWeight_le_max_aleph0_networkWeight B)
  have hA : networkWeight A ≤ engelkingWeight A :=
    (networkWeight_le_topologicalWeight A).trans (topologicalWeight_le_engelkingWeight A)
  calc
    Cardinal.lift.{u, v} (engelkingWeight B)
        ≤ Cardinal.lift.{u, v} (max Cardinal.aleph0 (networkWeight B)) :=
      Cardinal.lift_le.mpr hB
    _ = max Cardinal.aleph0 (Cardinal.lift.{u, v} (networkWeight B)) := by
      rw [Cardinal.lift_max, Cardinal.lift_aleph0]
    _ ≤ max Cardinal.aleph0 (Cardinal.lift.{v, u} (networkWeight A)) :=
      max_le (le_max_left _ _)
        ((lift_networkWeight_le_of_continuous_surjective hf_cont hf_surj).trans (le_max_right _ _))
    _ ≤ max Cardinal.aleph0 (Cardinal.lift.{v, u} (engelkingWeight A)) :=
      max_le (le_max_left _ _) ((Cardinal.lift_le.mpr hA).trans (le_max_right _ _))
    _ = Cardinal.lift.{v, u} (engelkingWeight A) :=
      max_eq_right (Cardinal.aleph0_le_lift.mpr (aleph0_le_engelkingWeight A))

/-- Same-universe specialization of
`TopologicalSpace.engelkingWeight_le_of_continuous_surjective_of_compactSpace`: for a continuous
surjection $f : A \to B$ from a compact space $A$ onto a Hausdorff space $B$ in the same universe,
$w_{\aleph_0}(B) \le w_{\aleph_0}(A)$. -/
theorem engelkingWeight_le_of_continuous_surjective_of_compactSpace' {A B : Type u}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B] {f : A → B}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    engelkingWeight B ≤ engelkingWeight A := by
  simpa using engelkingWeight_le_of_continuous_surjective_of_compactSpace hf_cont hf_surj

/-- If $f : X \to Y$ is a continuous $k$-covering map into a Hausdorff space $Y$, then
$\mathrm{lift}(kw(Y)) \le \mathrm{lift}(kw(X))$. -/
theorem compactWeight_le_of_isKCoveringMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf_cont : Continuous f)
    (hf_cov : IsKCoveringMap f) :
    Cardinal.lift.{u, v} (compactWeight Y) ≤ Cardinal.lift.{v, u} (compactWeight X) := by
  rw [compactWeight_def, Cardinal.lift_iSup (bddAbove_range_engelkingWeight_compacts Y)]
  refine ciSup_le' fun C ↦ ?_
  obtain ⟨K, hKc, hKeq⟩ := (hf_cov.isCompactCoveringMap hf_cont) C.isCompact
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKc
  let g : ↥K → ↥C := fun x ↦
    ⟨f x.val, show f x.val ∈ (C : Set Y) by rw [← hKeq]; exact mem_image_of_mem f x.property⟩
  have hg_cont : Continuous g := (hf_cont.comp continuous_subtypeVal).subtype_mk _
  have hg_surj : Function.Surjective g := fun y ↦ by
    have hyim : y.val ∈ f '' K := hKeq.symm ▸ y.property
    obtain ⟨x, hxK, hxy⟩ := hyim
    exact ⟨⟨x, hxK⟩, Subtype.ext hxy⟩
  calc
    Cardinal.lift.{u, v} (engelkingWeight ↥C)
        ≤ Cardinal.lift.{v, u} (engelkingWeight ↥K) :=
      engelkingWeight_le_of_continuous_surjective_of_compactSpace hg_cont hg_surj
    _ ≤ Cardinal.lift.{v, u} (compactWeight X) :=
      Cardinal.lift_le.mpr (engelkingWeight_le_compactWeight_of_isCompact hKc)

/-- Same-universe specialization of `TopologicalSpace.compactWeight_le_of_isKCoveringMap`: if
$f : X \to Y$ is a continuous $k$-covering map into a Hausdorff space $Y$ in the same universe,
then $kw(Y) \le kw(X)$. -/
theorem compactWeight_le_of_isKCoveringMap' {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf_cont : Continuous f)
    (hf_cov : IsKCoveringMap f) :
    compactWeight Y ≤ compactWeight X := by
  simpa using compactWeight_le_of_isKCoveringMap hf_cont hf_cov

end ImageBounds

/-! ### 4. Coproduct and Product Bounds for Weight and Compact Weight -/

section SigmaAndProduct

/-- Compact weight of a nonempty disjoint union $\Sigma_{j \in J} X_j$ equals
$\sup_{j \in J} \mathrm{lift}(kw(X_j))$. -/
theorem compactWeight_sigma {J : Type w} [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (Σ j : J, X j) = ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j)) := by
  have hlower :
      ∀ j : J, Cardinal.lift.{w, u} (compactWeight (X j)) ≤ compactWeight (Σ j : J, X j) :=
    fun j ↦ by
      have hle := lift_compactWeight_le_of_isEmbedding (IsEmbedding.sigmaMk (σ := X) (i := j))
      rw [Cardinal.lift_umax.{u, w}, Cardinal.lift_id'.{u, w}] at hle
      exact hle
  refine le_antisymm ?_ (ciSup_le' hlower)
  rw [compactWeight_le_iff]
  intro K hK
  obtain ⟨F, hFK⟩ := hK.elim_finite_subcover (fun j : J ↦ Set.range (Sigma.mk j))
    (fun j ↦ isOpen_range_sigmaMk (σ := X) (i := j)) fun p _ ↦ mem_iUnion.mpr ⟨p.1, p.2, rfl⟩
  let S : J → Set (Σ j : J, X j) := fun j ↦ Sigma.mk j '' ((Sigma.mk j) ⁻¹' K)
  have hKsub : K ⊆ ⋃ j ∈ F, S j := fun p hp ↦ by
    obtain ⟨j, hjF, x, hx⟩ := mem_iUnion₂.mp (hFK hp)
    refine mem_iUnion₂.mpr ⟨j, hjF, x, ?_, hx⟩
    rw [mem_preimage, hx]
    exact hp
  have hKj_comp : ∀ j : J, IsCompact ((Sigma.mk j) ⁻¹' K) := fun j ↦
    IsClosedEmbedding.sigmaMk.isCompact_preimage hK
  choose ℬ hℬbasis hℬcard using fun j : J ↦
    exists_isTopologicalBasis_card_eq_topologicalWeight ↥((Sigma.mk j) ⁻¹' K)
  let mkOpen : ∀ j : J, Set ↥((Sigma.mk j) ⁻¹' K) → Set ↥K := fun j U ↦
    Subtype.val ⁻¹' (Sigma.mk j '' (Subtype.val '' U))
  let ℬK : Set (Set ↥K) := ⋃ j : ↥F, (mkOpen j.val) '' (ℬ j.val)
  have hℬK_basis : IsTopologicalBasis ℬK := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ hU
      obtain ⟨j, U₀, hU₀ℬ, rfl⟩ := mem_iUnion.mp hU
      obtain ⟨W, hWo, hUW⟩ := isOpen_induced_iff.mp ((hℬbasis j.val).isOpen hU₀ℬ)
      have heq : mkOpen j.val U₀ = Subtype.val ⁻¹' (Sigma.mk j.val '' W) := by
        ext ⟨⟨k, x⟩, hxK⟩
        constructor
        · rintro ⟨w, ⟨⟨y, hyK⟩, hyU, rfl⟩, hwk⟩
          have hj_eq : j.val = k := (Sigma.mk.inj hwk).1
          subst hj_eq
          have hyx : y = x := eq_of_heq (Sigma.mk.inj hwk).2
          subst hyx
          have hmem : (⟨y, hyK⟩ : ↥((Sigma.mk j.val) ⁻¹' K)) ∈ Subtype.val ⁻¹' W := hUW ▸ hyU
          exact ⟨y, hmem, rfl⟩
        · rintro ⟨w, hwW, hwk⟩
          have hj_eq : j.val = k := (Sigma.mk.inj hwk).1
          subst hj_eq
          have hwx : w = x := eq_of_heq (Sigma.mk.inj hwk).2
          subst hwx
          have hwK : w ∈ (Sigma.mk j.val) ⁻¹' K := hxK
          have hwU : (⟨w, hwK⟩ : ↥((Sigma.mk j.val) ⁻¹' K)) ∈ U₀ := hUW ▸ hwW
          exact ⟨w, ⟨⟨w, hwK⟩, hwU, rfl⟩, rfl⟩
      rw [heq]
      exact (isOpenMap_sigmaMk W hWo).preimage continuous_subtypeVal
    · rintro ⟨⟨j, x⟩, hxK⟩ V hxV hVopen
      obtain ⟨k, hkF, w, hwK, hwk⟩ := mem_iUnion₂.mp (hKsub hxK)
      have hkj : k = j := (Sigma.mk.inj hwk).1
      subst hkj
      have hwx : w = x := eq_of_heq (Sigma.mk.inj hwk).2
      subst hwx
      let incl : ↥((Sigma.mk k) ⁻¹' K) → ↥K := fun z ↦ ⟨⟨k, z.val⟩, z.property⟩
      have hincl_cont : Continuous incl :=
        (continuous_sigmaMk.comp continuous_subtypeVal).subtype_mk _
      have hxpre : (⟨w, hwK⟩ : ↥((Sigma.mk k) ⁻¹' K)) ∈ incl ⁻¹' V := hxV
      obtain ⟨U₀, hU₀ℬ, hwU₀, hU₀V⟩ :=
        (hℬbasis k).exists_subset_of_mem_open hxpre (hVopen.preimage hincl_cont)
      refine ⟨mkOpen k U₀, mem_iUnion.mpr ⟨⟨k, hkF⟩, mem_image_of_mem _ hU₀ℬ⟩, ?_, ?_⟩
      · exact ⟨w, ⟨⟨w, hwK⟩, hwU₀, rfl⟩, rfl⟩
      · rintro ⟨⟨k', z⟩, hzK⟩ ⟨w', ⟨⟨y, hyK⟩, hyU₀, rfl⟩, hyk⟩
        have hkk' : k = k' := (Sigma.mk.inj hyk).1
        subst hkk'
        have hyz : y = z := eq_of_heq (Sigma.mk.inj hyk).2
        subst hyz
        exact hU₀V hyU₀
  set M : Cardinal.{max w u} := ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j))
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hM_inf : Cardinal.aleph0 ≤ M :=
    (Cardinal.aleph0_le_lift.mpr (aleph0_le_compactWeight (X j₀))).trans
      (le_ciSup Cardinal.bddAbove_of_small j₀)
  have hℬK_card : #ℬK ≤ M := by
    have hbranch : ∀ j : ↥F, #((mkOpen j.val) '' (ℬ j.val)) ≤ M := fun j ↦ by
      have h1 : Cardinal.lift.{u, max w u} #((mkOpen j.val) '' (ℬ j.val)) ≤
          Cardinal.lift.{max w u, u} #↥(ℬ j.val) := Cardinal.mk_image_le_lift
      rw [Cardinal.lift_id', Cardinal.lift_umax] at h1
      have h2 : Cardinal.lift.{w, u} #↥(ℬ j.val) ≤ M := by
        rw [hℬcard j.val]
        exact (Cardinal.lift_le.mpr ((topologicalWeight_le_engelkingWeight _).trans
          (engelkingWeight_le_compactWeight_of_isCompact (hKj_comp j.val)))).trans
          (le_ciSup Cardinal.bddAbove_of_small j.val)
      exact h1.trans h2
    calc
      #ℬK = Cardinal.lift.{w, max w u} #ℬK := (Cardinal.lift_id'.{w, u} _).symm
      _ ≤ Cardinal.sum (fun j : ↥F ↦ #((mkOpen j.val) '' (ℬ j.val))) :=
        Cardinal.mk_iUnion_le_sum_mk_lift
      _ ≤ Cardinal.sum (fun _ : ↥F ↦ M) := Cardinal.sum_le_sum _ _ hbranch
      _ = Cardinal.lift.{max w u, w} #↥F * Cardinal.lift.{w, max w u} M :=
        Cardinal.sum_const ↥F M
      _ = Cardinal.lift.{u, w} #↥F * M := by
        rw [Cardinal.lift_umax.{w, u}, Cardinal.lift_id'.{w, u}]
      _ ≤ Cardinal.aleph0 * M := by
        have hF_fin : Cardinal.lift.{u, w} #↥F ≤ Cardinal.aleph0 :=
          Cardinal.lift_le_aleph0.mpr (Cardinal.mk_lt_aleph0_iff.mpr F.finite_toSet).le
        exact mul_le_mul' hF_fin le_rfl
      _ = M := Cardinal.mul_eq_right hM_inf hM_inf Cardinal.aleph0_ne_zero
  exact max_le hM_inf ((topologicalWeight_le_card_of_isTopologicalBasis hℬK_basis).trans hℬK_card)

/-- Same-universe specialization of `TopologicalSpace.compactWeight_sigma`: for a nonempty index
type $J : \mathrm{Type}\,u$ and spaces $X_j : \mathrm{Type}\,u$,
$kw(\Sigma_{j \in J} X_j) = \sup_{j \in J} kw(X_j)$. -/
theorem compactWeight_sigma' {J : Type u} [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (Σ j : J, X j) = ⨆ j : J, compactWeight (X j) := by
  simpa using compactWeight_sigma X

/-- For any family of topological spaces $(Y_j)_{j \in J}$ with $J : \mathrm{Type}\,w$ and
$Y_j : \mathrm{Type}\,u$, $w(\prod_{j \in J} Y_j) \le \max(\aleph_0, \mathrm{lift}(\#J) \cdot
\sup_{j \in J} \mathrm{lift}(w(Y_j)))$. -/
theorem topologicalWeight_pi_le {J : Type w} (Y : J → Type u)
    [∀ j, TopologicalSpace (Y j)] :
    topologicalWeight (∀ j : J, Y j) ≤
      max Cardinal.aleph0
        (Cardinal.lift.{u, w} #J * ⨆ j : J, Cardinal.lift.{w, u} (topologicalWeight (Y j))) := by
  choose ℬ hℬbasis hℬcard using fun j : J ↦
    exists_isTopologicalBasis_card_eq_topologicalWeight (Y j)
  let cyl : List (Σ j : J, ↥(ℬ j)) → Set (∀ j : J, Y j) := fun l ↦
    {y : ∀ j, Y j | ∀ p ∈ l, y p.1 ∈ p.2.val}
  have hcyl_open : ∀ l : List (Σ j : J, ↥(ℬ j)), IsOpen (cyl l) := by
    intro l
    induction l with
    | nil =>
      have heq : cyl [] = Set.univ := by ext y; simp [cyl]
      rw [heq]
      exact isOpen_univ
    | cons p l ih =>
      have heq : cyl (p :: l) = ((fun y : ∀ j, Y j ↦ y p.1) ⁻¹' p.2.val) ∩ cyl l := by
        ext y; simp [cyl, List.mem_cons, forall_eq_or_imp]
      rw [heq]
      exact (((hℬbasis p.1).isOpen p.2.property).preimage (continuous_apply p.1)).inter ih
  have hcyl_basis : IsTopologicalBasis (Set.range cyl) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨l, rfl⟩
      exact hcyl_open l
    · intro y₀ W hy₀W hWopen
      obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWopen y₀ hy₀W
      choose b hbℬ hyb hbsub using fun j : I ↦
        (hℬbasis j.val).exists_subset_of_mem_open (hU j.val j.property).2 (hU j.val j.property).1
      let l : List (Σ j : J, ↥(ℬ j)) := I.attach.toList.map fun j ↦ ⟨j.val, ⟨b j, hbℬ j⟩⟩
      refine ⟨cyl l, mem_range_self l, ?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, -, rfl⟩
        exact hyb j
      · intro y hy
        refine hsub fun j hjI ↦ ?_
        let jSub : I := ⟨j, Finset.mem_coe.mp hjI⟩
        have hmem_l : (⟨j, (⟨b jSub, hbℬ jSub⟩ : ↥(ℬ j))⟩ : Σ k : J, ↥(ℬ k)) ∈ l :=
          List.mem_map.mpr ⟨jSub, Finset.mem_toList.mpr (Finset.mem_attach I jSub), rfl⟩
        exact hbsub jSub (hy _ hmem_l)
  have hsum : #(Σ j : J, ↥(ℬ j)) ≤
      Cardinal.lift.{u, w} #J * ⨆ j : J, Cardinal.lift.{w, u} (topologicalWeight (Y j)) := by
    rw [Cardinal.mk_sigma]
    have hle := Cardinal.sum_le_lift_mk_mul_iSup_lift (fun j : J ↦ #↥(ℬ j))
    simpa [hℬcard] using hle
  calc
    topologicalWeight (∀ j : J, Y j)
        ≤ #(Set.range cyl) := topologicalWeight_le_card_of_isTopologicalBasis hcyl_basis
    _ ≤ #(List (Σ j : J, ↥(ℬ j))) := Cardinal.mk_range_le
    _ ≤ max Cardinal.aleph0 #(Σ j : J, ↥(ℬ j)) := Cardinal.mk_list_le_max _
    _ ≤ max Cardinal.aleph0
          (Cardinal.lift.{u, w} #J * ⨆ j : J, Cardinal.lift.{w, u} (topologicalWeight (Y j))) :=
      max_le (le_max_left _ _) (hsum.trans (le_max_right _ _))

/-- Same-universe specialization of `TopologicalSpace.topologicalWeight_pi_le`: for an
index type $J : \mathrm{Type}\,u$ and spaces $Y_j : \mathrm{Type}\,u$,
$w(\prod_{j \in J} Y_j) \le \max(\aleph_0, \#J \cdot \sup_{j \in J} w(Y_j))$. -/
theorem topologicalWeight_pi_le' {J : Type u} (Y : J → Type u)
    [∀ j, TopologicalSpace (Y j)] :
    topologicalWeight (∀ j : J, Y j) ≤
      max Cardinal.aleph0 (#J * ⨆ j : J, topologicalWeight (Y j)) := by
  simpa using topologicalWeight_pi_le Y

/-- Lower bound for compact weight of products: for $J : \mathrm{Type}\,w$ and nonempty
spaces $X_j : \mathrm{Type}\,u$,
$\sup_{j \in J} \mathrm{lift}(kw(X_j)) \le kw(\prod_{j \in J} X_j)$. -/
theorem le_compactWeight_pi {J : Type w} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, Nonempty (X j)] :
    (⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j))) ≤ compactWeight (∀ j : J, X j) := by
  refine ciSup_le' fun j₀ ↦ ?_
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (∀ j : J, X j))
  classical
  let ι : X j₀ → (∀ j : J, X j) := Function.update x₀ j₀
  have hcont : Continuous ι := by
    refine continuous_pi fun j ↦ ?_
    by_cases h : j = j₀
    · subst h
      change Continuous (fun x : X j ↦ Function.update x₀ j x j)
      simp only [Function.update_self]
      exact continuous_id
    · change Continuous (fun x : X j₀ ↦ Function.update x₀ j₀ x j)
      simp only [Function.update_of_ne h]
      exact continuous_const
  have hemb : IsEmbedding ι := by
    refine IsEmbedding.of_comp hcont (continuous_apply j₀) ?_
    have hcomp : (fun y : ∀ j : J, X j ↦ y j₀) ∘ ι = id := by
      ext x
      simp [ι]
    rw [hcomp]
    exact IsEmbedding.id
  have hle := lift_compactWeight_le_of_isEmbedding hemb
  rw [Cardinal.lift_umax.{u, w}, Cardinal.lift_id'.{u, w}] at hle
  exact hle

/-- Same-universe specialization of `TopologicalSpace.le_compactWeight_pi`. -/
theorem le_compactWeight_pi' {J : Type u} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, Nonempty (X j)] :
    (⨆ j : J, compactWeight (X j)) ≤ compactWeight (∀ j : J, X j) := by
  simpa using le_compactWeight_pi X

/-- Upper bound for compact weight of products: for nonempty $J : \mathrm{Type}\,w$ and spaces
$X_j : \mathrm{Type}\,u$,
$kw(\prod_{j \in J} X_j) \le \mathrm{lift}(\#J) \cdot \sup_{j \in J} \mathrm{lift}(kw(X_j))$. -/
theorem compactWeight_pi_le {J : Type w} [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (∀ j : J, X j) ≤
      Cardinal.lift.{u, w} #J * ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j)) := by
  rw [compactWeight_le_iff]
  intro K hK
  let Kproj : ∀ j : J, Set (X j) := fun j ↦ (Function.eval j) '' K
  have hKproj : ∀ j : J, IsCompact (Kproj j) := fun j ↦ hK.image (continuous_apply j)
  let ι : ↥K → ∀ j : J, ↥(Kproj j) :=
      fun y j ↦ ⟨y.val j, mem_image_of_mem (Function.eval j) y.property⟩
  have hι_emb : IsEmbedding ι := by
    let e : (∀ j : J, ↥(Kproj j)) ≃ₜ ↥(Set.univ.pi Kproj) :=
      { toFun := fun z ↦ ⟨fun j ↦ (z j).val, fun j _ ↦ (z j).property⟩
        invFun := fun z j ↦ ⟨z.val j, z.property j trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_pi fun j ↦ continuous_subtypeVal.comp
          (continuous_apply j)).subtype_mk _
        continuous_invFun := continuous_pi fun j ↦
          ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _ }
    have heι : e ∘ ι =
        Set.inclusion (show K ⊆ Set.univ.pi Kproj from
          fun y hy j _ ↦ mem_image_of_mem (Function.eval j) hy) := rfl
    rw [← e.isEmbedding.of_comp_iff, heι]
    exact IsEmbedding.inclusion _
  have hw := topologicalWeight_pi_le (fun j : J ↦ ↥(Kproj j))
  set M : Cardinal.{max w u} := ⨆ j : J, Cardinal.lift.{w, u} (compactWeight (X j))
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hM_inf : Cardinal.aleph0 ≤ M :=
    (Cardinal.aleph0_le_lift.mpr (aleph0_le_compactWeight (X j₀))).trans
      (le_ciSup Cardinal.bddAbove_of_small j₀)
  have hJ_one : (1 : Cardinal.{max w u}) ≤ Cardinal.lift.{u, w} #J := by
    simpa only [Cardinal.lift_one] using
      Cardinal.lift_le.{u, w}.mpr (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero J))
  have hprod_inf : Cardinal.aleph0 ≤ Cardinal.lift.{u, w} #J * M := by
    calc
      Cardinal.aleph0 = 1 * Cardinal.aleph0 := (one_mul _).symm
      _ ≤ Cardinal.lift.{u, w} #J * M := mul_le_mul' hJ_one hM_inf
  have hsup_le : (⨆ j : J, Cardinal.lift.{w, u} (topologicalWeight ↥(Kproj j))) ≤ M :=
    ciSup_le' fun j ↦
      (Cardinal.lift_le.mpr ((topologicalWeight_le_engelkingWeight _).trans
        (engelkingWeight_le_compactWeight_of_isCompact (hKproj j)))).trans
        (le_ciSup Cardinal.bddAbove_of_small j)
  have heng_pi : engelkingWeight (∀ j : J, ↥(Kproj j)) ≤ Cardinal.lift.{u, w} #J * M := by
    rw [engelkingWeight_def]
    refine max_le hprod_inf (hw.trans (max_le hprod_inf ?_))
    exact mul_le_mul' le_rfl hsup_le
  exact (engelkingWeight_le_of_isEmbedding hι_emb).trans heng_pi

/-- Same-universe specialization of `TopologicalSpace.compactWeight_pi_le`. -/
theorem compactWeight_pi_le' {J : Type u} [Nonempty J] (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] :
    compactWeight (∀ j : J, X j) ≤ #J * ⨆ j : J, compactWeight (X j) := by
  simpa using compactWeight_pi_le X

/-- Cross-universe binary product upper bound for `TopologicalSpace.compactWeight`. -/
theorem compactWeight_prod_le (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] :
    compactWeight (X × Y) ≤
      max (Cardinal.lift.{v, u} (compactWeight X)) (Cardinal.lift.{u, v} (compactWeight Y)) := by
  rw [compactWeight_le_iff]
  intro K hK
  let K₁ : Set X := Prod.fst '' K
  let K₂ : Set Y := Prod.snd '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  let ι : ↥K → ↥K₁ × ↥K₂ := fun p ↦
    (⟨p.val.1, mem_image_of_mem Prod.fst p.property⟩, ⟨p.val.2, mem_image_of_mem Prod.snd
        p.property⟩)
  have hι_emb : IsEmbedding ι := by
    let e : ↥K₁ × ↥K₂ ≃ₜ ↥(K₁ ×ˢ K₂) :=
      { toFun := fun q ↦ ⟨(q.1.val, q.2.val), q.1.property, q.2.property⟩
        invFun := fun q ↦ (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          ((continuous_subtypeVal.comp continuous_fst).prodMk
            (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
        continuous_invFun :=
          ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
            ((continuous_snd.comp continuous_subtypeVal).subtype_mk _) }
    have heι : e ∘ ι =
        Set.inclusion (show K ⊆ K₁ ×ˢ K₂ from
          fun _ hp ↦ ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩) :=
      rfl
    rw [← e.isEmbedding.of_comp_iff, heι]
    exact IsEmbedding.inclusion _
  obtain ⟨ℬ₁, hℬ₁basis, hℬ₁card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight ↥K₁
  obtain ⟨ℬ₂, hℬ₂basis, hℬ₂card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight ↥K₂
  have hprod_basis : IsTopologicalBasis (Set.image2 (· ×ˢ ·) ℬ₁ ℬ₂) := hℬ₁basis.prod hℬ₂basis
  set M : Cardinal.{max u v} :=
    max (Cardinal.lift.{v, u} (compactWeight X)) (Cardinal.lift.{u, v} (compactWeight Y))
  have hM_inf : Cardinal.aleph0 ≤ M :=
    (Cardinal.aleph0_le_lift.mpr (aleph0_le_compactWeight X)).trans (le_max_left _ _)
  have hB₁_le : Cardinal.lift.{v, u} #↥ℬ₁ ≤ M := by
    rw [hℬ₁card]
    exact (Cardinal.lift_le.mpr ((topologicalWeight_le_engelkingWeight _).trans
      (engelkingWeight_le_compactWeight_of_isCompact hK₁))).trans (le_max_left _ _)
  have hB₂_le : Cardinal.lift.{u, v} #↥ℬ₂ ≤ M := by
    rw [hℬ₂card]
    exact (Cardinal.lift_le.mpr ((topologicalWeight_le_engelkingWeight _).trans
      (engelkingWeight_le_compactWeight_of_isCompact hK₂))).trans (le_max_right _ _)
  have himg_le : #(Set.image2 (· ×ˢ ·) ℬ₁ ℬ₂) ≤ M := by
    have heq : Set.image2 (· ×ˢ ·) ℬ₁ ℬ₂ =
        Set.range (fun p : ↥ℬ₁ × ↥ℬ₂ ↦ p.1.val ×ˢ p.2.val) := by
      ext s
      simp [Set.mem_image2]
    rw [heq]
    calc
      #(Set.range (fun p : ↥ℬ₁ × ↥ℬ₂ ↦ p.1.val ×ˢ p.2.val)) ≤ #(↥ℬ₁ × ↥ℬ₂) := Cardinal.mk_range_le
      _ = Cardinal.lift.{v, u} #↥ℬ₁ * Cardinal.lift.{u, v} #↥ℬ₂ := by rw [Cardinal.mk_prod]
      _ ≤ M * M := mul_le_mul' hB₁_le hB₂_le
      _ = M := Cardinal.mul_eq_self hM_inf
  have heng_prod : engelkingWeight (↥K₁ × ↥K₂) ≤ M :=
    max_le hM_inf ((topologicalWeight_le_card_of_isTopologicalBasis hprod_basis).trans himg_le)
  exact (engelkingWeight_le_of_isEmbedding hι_emb).trans heng_prod

/-- Same-universe binary product upper bound for `TopologicalSpace.compactWeight`. -/
theorem compactWeight_prod_le' (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    compactWeight (X × Y) ≤ max (compactWeight X) (compactWeight Y) := by
  simpa using compactWeight_prod_le X Y

/-- Cross-universe left lower bound for binary product compact weight. -/
theorem le_compactWeight_prod_left (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Y] :
    Cardinal.lift.{v, u} (compactWeight X) ≤ compactWeight (X × Y) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hemb : IsEmbedding (fun x : X ↦ (x, y₀)) := by
    refine IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst ?_
    exact IsEmbedding.id
  have hle := lift_compactWeight_le_of_isEmbedding hemb
  rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, v}] at hle
  exact hle

/-- Same-universe left lower bound for binary product compact weight. -/
theorem le_compactWeight_prod_left' (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] :
    compactWeight X ≤ compactWeight (X × Y) := by
  simpa using le_compactWeight_prod_left X Y

/-- Cross-universe right lower bound for binary product compact weight. -/
theorem le_compactWeight_prod_right (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] :
    Cardinal.lift.{u, v} (compactWeight Y) ≤ compactWeight (X × Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hemb : IsEmbedding (fun y : Y ↦ (x₀, y)) := by
    refine IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd ?_
    exact IsEmbedding.id
  have hle := lift_compactWeight_le_of_isEmbedding hemb
  rw [Cardinal.lift_umax.{v, u}, Cardinal.lift_id'.{v, u}] at hle
  exact hle

/-- Same-universe right lower bound for binary product compact weight. -/
theorem le_compactWeight_prod_right' (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] :
    compactWeight Y ≤ compactWeight (X × Y) := by
  simpa using le_compactWeight_prod_right X Y

/-- Cross-universe binary product equality for `TopologicalSpace.compactWeight` on nonempty
spaces. -/
theorem compactWeight_prod_eq (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] :
    compactWeight (X × Y) =
      max (Cardinal.lift.{v, u} (compactWeight X)) (Cardinal.lift.{u, v} (compactWeight Y)) :=
  le_antisymm (compactWeight_prod_le X Y)
    (max_le (le_compactWeight_prod_left X Y) (le_compactWeight_prod_right X Y))

/-- Same-universe binary product equality for `TopologicalSpace.compactWeight` on nonempty
spaces. -/
theorem compactWeight_prod_eq' (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] :
    compactWeight (X × Y) = max (compactWeight X) (compactWeight Y) := by
  simpa using compactWeight_prod_eq X Y

/-- For any product $\prod_{j \in J} X_j$ of nontrivial $T_0$ spaces,
$\mathrm{lift}(\#J) \le w_{\aleph_0}(\prod_{j \in J} X_j)$. -/
theorem lift_mk_le_engelkingWeight_pi {J : Type w} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, T0Space (X j)] [∀ j, Nontrivial (X j)] :
    Cardinal.lift.{u, w} #J ≤ engelkingWeight (∀ j : J, X j) := by
  classical
  have hpt : ∀ j : J, ∃ a b : X j, ∃ U : Set (X j), IsOpen U ∧ a ∈ U ∧ b ∉ U := by
    intro j
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne (X j)
    have hnot : ¬ Inseparable x₀ x₁ := fun h ↦ hne h.eq
    obtain ⟨U, hUo, hxor⟩ := not_inseparable_iff_exists_open.mp hnot
    rcases hxor with ⟨hx₀, hx₁⟩ | ⟨hx₁, hx₀⟩
    · exact ⟨x₀, x₁, U, hUo, hx₀, hx₁⟩
    · exact ⟨x₁, x₀, U, hUo, hx₁, hx₀⟩
  choose a b U hUo haU hbU using hpt
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight (∀ j : J, X j)
  have hfin : ∀ B : {B : ↥ℬ // a ∈ B.val}, ∃ F : Finset J,
      ∀ y : ∀ j : J, X j, (∀ k ∈ F, y k = a k) → y ∈ B.val.val := by
    intro B
    obtain ⟨F, V, hV, hsub⟩ := isOpen_pi_iff.mp (hℬbasis.isOpen B.val.property) a B.property
    exact ⟨F, fun y hy ↦ hsub fun k hk ↦ (hy k (Finset.mem_coe.mp hk)).symm ▸ (hV k hk).2⟩
  choose F hF using hfin
  have hcov : ∀ j : J, ∃ B : {B : ↥ℬ // a ∈ B.val}, j ∈ F B := by
    intro j
    let W : Set (∀ k : J, X k) := (fun y ↦ y j) ⁻¹' U j
    obtain ⟨B, hBℬ, haB, hBW⟩ :=
      hℬbasis.exists_subset_of_mem_open (haU j) ((hUo j).preimage (continuous_apply j))
    let B' : {B : ↥ℬ // a ∈ B.val} := ⟨⟨B, hBℬ⟩, haB⟩
    refine ⟨B', ?_⟩
    by_contra hjF
    have hyB : Function.update a j (b j) ∈ B :=
      hF B' (Function.update a j (b j)) fun k hk ↦
        Function.update_of_ne (by rintro rfl; exact hjF hk) _ _
    have hyW : Function.update a j (b j) ∈ W := hBW hyB
    simp only [W, mem_preimage, Function.update_self] at hyW
    exact hbU j hyW
  let σ : (Σ B : {B : ↥ℬ // a ∈ B.val}, ↥(F B : Set J)) → J := fun p ↦ p.2.val
  have hσ_surj : Function.Surjective σ := fun j ↦
    let ⟨B, hjB⟩ := hcov j
    ⟨⟨B, ⟨j, hjB⟩⟩, rfl⟩
  have hle₁ : Cardinal.lift.{max w u, w} #J ≤
      Cardinal.lift.{w, max w u} #(Σ B : {B : ↥ℬ // a ∈ B.val}, ↥(F B : Set J)) :=
    Cardinal.lift_mk_le_lift_mk_of_injective (Function.injective_surjInv hσ_surj)
  rw [Cardinal.lift_umax.{w, u}, Cardinal.lift_id'.{w, u}] at hle₁
  have hle₂ : #(Σ B : {B : ↥ℬ // a ∈ B.val}, ↥(F B : Set J)) ≤
      engelkingWeight (∀ j : J, X j) := by
    rw [Cardinal.mk_sigma]
    have hfin_le : ∀ B : {B : ↥ℬ // a ∈ B.val}, #↥(F B : Set J) ≤ Cardinal.aleph0 := fun B ↦
      (Cardinal.mk_lt_aleph0_iff.mpr (F B).finite_toSet).le
    calc
      Cardinal.sum (fun B : {B : ↥ℬ // a ∈ B.val} ↦ #↥(F B : Set J))
          ≤ Cardinal.sum (fun _ : {B : ↥ℬ // a ∈ B.val} ↦ Cardinal.aleph0.{w}) :=
        Cardinal.sum_le_sum _ _ hfin_le
      _ = Cardinal.lift.{w, max w u} #{B : ↥ℬ // a ∈ B.val} *
            Cardinal.lift.{max w u, w} Cardinal.aleph0.{w} :=
        Cardinal.sum_const _ _
      _ = #{B : ↥ℬ // a ∈ B.val} * Cardinal.aleph0 := by
        rw [Cardinal.lift_id'.{w, u}, Cardinal.lift_aleph0]
      _ ≤ #↥ℬ * Cardinal.aleph0 :=
        mul_le_mul' (Cardinal.mk_subtype_le _) le_rfl
      _ ≤ engelkingWeight (∀ j : J, X j) * engelkingWeight (∀ j : J, X j) := by
        rw [hℬcard]
        exact mul_le_mul' (topologicalWeight_le_engelkingWeight _) (aleph0_le_engelkingWeight _)
      _ = engelkingWeight (∀ j : J, X j) :=
        Cardinal.mul_eq_self (aleph0_le_engelkingWeight _)
  exact hle₁.trans hle₂

/-- For any product $\prod_{j \in J} X_j$ of nontrivial $T_0$ spaces,
$\mathrm{lift}(\#J) \le kw(\prod_{j \in J} X_j)$. -/
theorem lift_mk_le_compactWeight_pi {J : Type w} (X : J → Type u)
    [∀ j, TopologicalSpace (X j)] [∀ j, T0Space (X j)] [∀ j, Nontrivial (X j)] :
    Cardinal.lift.{u, w} #J ≤ compactWeight (∀ j : J, X j) := by
  choose a b hne using fun j : J ↦ exists_pair_ne (X j)
  let Kpair : ∀ j : J, Set (X j) := fun j ↦ {a j, b j}
  let K : Set (∀ j : J, X j) := Set.univ.pi Kpair
  have hKpair_comp : ∀ j : J, IsCompact (Kpair j) := fun j ↦
    ((Set.finite_singleton (b j)).insert (a j)).isCompact
  have hK_comp : IsCompact K := isCompact_univ_pi hKpair_comp
  let e : ↥K ≃ₜ ∀ j : J, ↥(Kpair j) :=
    { toFun := fun y j ↦ ⟨y.val j, y.property j trivial⟩
      invFun := fun z ↦ ⟨fun j ↦ (z j).val, fun j _ ↦ (z j).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun j ↦
        ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_pi fun j ↦
        continuous_subtypeVal.comp (continuous_apply j)).subtype_mk _ }
  have : ∀ j : J, Nontrivial ↥(Kpair j) := fun j ↦
    ⟨⟨⟨a j, mem_insert _ _⟩, ⟨b j, mem_insert_of_mem _ rfl⟩,
      fun h ↦ hne j (congrArg Subtype.val h)⟩⟩
  have hle := lift_mk_le_engelkingWeight_pi (fun j : J ↦ ↥(Kpair j))
  rw [← e.engelkingWeight_eq] at hle
  exact hle.trans (engelkingWeight_le_compactWeight_of_isCompact hK_comp)

end SigmaAndProduct

/-! ### 5. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- The compact weight of $\mathbb{R}$ equals $\aleph_0$. -/
theorem compactWeight_real : compactWeight ℝ = Cardinal.aleph0 :=
  compactWeight_eq_aleph0_of_secondCountableTopology ℝ

/-- The compact weight of the Tychonoff cube $\{0, 1\}^{\omega_1}$ equals $\aleph_1$. -/
theorem compactWeight_pi_bool_omega1 :
    compactWeight ((Cardinal.aleph.{0} 1).ord.ToType → Bool) = Cardinal.aleph 1 := by
  let J := (Cardinal.aleph.{0} 1).ord.ToType
  have hJ : #J = Cardinal.aleph 1 := Cardinal.mk_ord_toType (Cardinal.aleph.{0} 1)
  have hJ_ne : Nonempty J := by
    rw [← Cardinal.mk_ne_zero_iff, hJ]
    exact (Cardinal.aleph0_lt_aleph_one.trans_le' (Cardinal.aleph0_pos.le)).ne'
  refine le_antisymm ?_ ?_
  · have hup := compactWeight_pi_le' (J := J) (fun _ ↦ Bool)
    have hsup : (⨆ _ : J, compactWeight Bool) = Cardinal.aleph0 := by
      simp [compactWeight_eq_aleph0_of_secondCountableTopology]
    rw [hJ, hsup] at hup
    have hmul : Cardinal.aleph 1 * Cardinal.aleph0 = Cardinal.aleph 1 :=
      Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_lt_aleph_one.le
        Cardinal.aleph0_ne_zero
    exact hup.trans_eq hmul
  · have hlow := lift_mk_le_compactWeight_pi (J := J) (fun _ ↦ Bool)
    simpa [hJ] using hlow

/-- Positive witness of uncountable compact weight: $\aleph_0 < kw(\{0, 1\}^{\omega_1})$. -/
theorem aleph0_lt_compactWeight_pi_bool_omega1 :
    Cardinal.aleph0 < compactWeight ((Cardinal.aleph.{0} 1).ord.ToType → Bool) := by
  rw [compactWeight_pi_bool_omega1]
  exact Cardinal.aleph0_lt_aleph_one

/-- Negative witness for $k$-covering maps: the continuous identity bijection from discrete
$\mathbb{R}$ (`⊥`) to Euclidean $\mathbb{R}$ is not $k$-covering. -/
theorem _root_.Topology.not_isKCoveringMap_discreteToReal :
    ¬ @IsKCoveringMap ℝ ℝ ⊥ _ id := by
  intro h
  rw [@IsKCoveringMap.iff_isCompactCoveringMap ℝ ℝ ⊥ _ _ id continuous_bot] at h
  exact PaperLib.Topology.not_isCompactCoveringMap_discreteToReal h

/-- Hypothesis-sharpness witness for `compactWeight_eq_engelkingWeight_of_compactSpace`: on
noncompact discrete $\mathbb{R}$ (`⊥`), $kw(\mathbb{R}_{\mathrm{disc}}) = \aleph_0 <
w_{\aleph_0}(\mathbb{R}_{\mathrm{disc}})$. -/
theorem compactWeight_discrete_real_lt_engelkingWeight :
    @compactWeight ℝ ⊥ < @engelkingWeight ℝ ⊥ := by
  have hkw_le : @compactWeight ℝ ⊥ ≤ Cardinal.aleph0 := by
    refine @compactWeight_le_aleph0_of_forall_isCompact_secondCountable ℝ ⊥ fun K hK ↦ ?_
    let : TopologicalSpace ℝ := ⊥
    have hfin : K.Finite := @IsCompact.finite_of_discrete ℝ ⊥ K (@DiscreteTopology.mk ℝ ⊥ rfl) hK
    have : Finite ↥K := hfin.to_subtype
    exact Finite.toSecondCountableTopology
  have hkw : @compactWeight ℝ ⊥ = Cardinal.aleph0 :=
    le_antisymm hkw_le (@aleph0_le_compactWeight ℝ ⊥)
  have hmk : #ℝ ≤ @engelkingWeight ℝ ⊥ := by
    let : TopologicalSpace ℝ := ⊥
    have : DiscreteTopology ℝ := ⟨rfl⟩
    obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight ℝ
    have hpick : ∀ x : ℝ, ∃ B ∈ ℬ, x ∈ B ∧ B ⊆ ({x} : Set ℝ) := fun x ↦
      hℬbasis.exists_subset_of_mem_open (mem_singleton x) (isOpen_discrete {x})
    let pick : ℝ → ↥ℬ := fun x ↦ ⟨Classical.choose (hpick x), (Classical.choose_spec (hpick x)).1⟩
    have hinj : Function.Injective pick := fun x₁ x₂ heq ↦ by
      have h₁ := Classical.choose_spec (hpick x₁)
      have h₂ := Classical.choose_spec (hpick x₂)
      have hB : Classical.choose (hpick x₁) = Classical.choose (hpick x₂) :=
        congrArg Subtype.val heq
      exact mem_singleton_iff.mp (h₂.2.2 (hB ▸ h₁.2.1))
    exact ((Cardinal.mk_le_of_injective hinj).trans_eq hℬcard).trans
      (topologicalWeight_le_engelkingWeight ℝ)
  have hunc : Cardinal.aleph0 < #ℝ := by
    rw [Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum
  exact hkw ▸ hunc.trans_le hmk

end Witnesses

end TopologicalSpace
