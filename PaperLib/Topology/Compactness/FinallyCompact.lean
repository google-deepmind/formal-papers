/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.ContinuousMap.SupportIdeal

/-!
# Finally $\theta$-Compact Spaces and Ideals of Finally $\theta$-Compact Closed Sets

For a cardinal $\theta$, a topological space $X$ is *finally $\theta$-compact*
(`PaperLib.TopologicalSpace.IsFinallyCompact`) if every open cover of $X$ admits a subcover of
cardinality strictly less than $\theta$ (Stephenson, *Initially $\kappa$-compact and related
spaces*). When $\theta = \aleph_0$, this specializes to compactness (`CompactSpace`); when
$\theta = \aleph_1$, it specializes to the Lindelöf property (`LindelofSpace`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.TopologicalSpace.IsFinallyCompact`: final $\theta$-compactness of a topological space
  for a cardinal $\theta$.
- `PaperLib.TopologicalSpace.ClosedSetIdeal.finallyCompact`: the ideal $\mathcal{P}_\theta(X)$
  of closed finally $\theta$-compact subsets of $X$ for $\theta \ge \aleph_0$.
- `PaperLib.TopologicalSpace.ClosedSetIdeal.lindelof`: the ideal $\alpha(X)$ of closed Lindelöf
  subsets of $X$.

## Main results

- `PaperLib.TopologicalSpace.IsFinallyCompact.mono`,
  `PaperLib.TopologicalSpace.IsFinallyCompact.of_isEmpty`,
  `PaperLib.TopologicalSpace.IsFinallyCompact.of_continuous_surjective`,
  `PaperLib.TopologicalSpace.IsFinallyCompact.homeomorph_iff`,
  `PaperLib.TopologicalSpace.isFinallyCompact_subtype_iff`,
  `PaperLib.TopologicalSpace.IsFinallyCompact.isClosed_subtype`,
  `PaperLib.TopologicalSpace.IsFinallyCompact.union_subtype`: monotonicity, subspace
  characterization, closed heredity, continuous-surjection preservation, and finite unions for
  $\theta \ge \aleph_0$.
- `PaperLib.TopologicalSpace.isFinallyCompact_aleph0_iff_compactSpace`,
  `PaperLib.TopologicalSpace.isFinallyCompact_aleph1_iff_lindelofSpace`,
  `PaperLib.TopologicalSpace.IsFinallyCompact.of_lindelofDegree_lt`: equivalence with
  `CompactSpace` at $\theta = \aleph_0$ and `LindelofSpace` at $\theta = \aleph_1$, and sufficiency
  of `lindelofDegree X < θ`.
- `PaperLib.TopologicalSpace.isFinallyCompact_iff_forall_isClosed_sInter_nonempty`: closed-family
  intersection characterization.
- `PaperLib.TopologicalSpace.ClosedSetIdeal.finallyCompact_mono`,
  `PaperLib.TopologicalSpace.ClosedSetIdeal.finallyCompact_aleph1_eq_lindelof`: monotonicity and
  identification at $\theta = \aleph_1$ of the closed-set ideals.
- `PaperLib.TopologicalSpace.isFinallyCompact_aleph0_bool`,
  `PaperLib.TopologicalSpace.not_isFinallyCompact_aleph0_nat`,
  `PaperLib.TopologicalSpace.isFinallyCompact_aleph1_nat`: concrete examples on `Bool` and `ℕ`.

## References

- D. K. Burke, *Covering Properties*, in *Handbook of Set-Theoretic Topology* (K. Kunen and
  J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 347–422,
  doi:10.1016/b978-0-444-86580-9.50012-4.
- G. Gruenhage, *Generalized Metric Spaces*, in *Handbook of Set-Theoretic Topology* (K. Kunen and
  J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 423–501,
  doi:10.1016/b978-0-444-86580-9.50013-6.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 978-3-88538-006-1.
- K. Kunen and J. E. Vaughan (eds.), *Handbook of Set-Theoretic Topology*, North-Holland,
  Amsterdam, 1984, ISBN 978-0-444-86580-9.
* Sudip Kumar Acharyya, Rakesh Bharati, Atasi Deb Ray, *Intrinsic characterizations of
  $C$-realcompact spaces*, arXiv:2007.05210 (2020) (source licensed under CC BY 4.0).

## Tags

finally compact, Lindelöf space, Lindelöf degree, closed-set ideal, compactness
-/

public section

open Cardinal Set Topology
open TopologicalSpace (ClosedSetIdeal lindelofDegree lindelofDegree_spec)

namespace PaperLib.TopologicalSpace

universe u

private lemma exists_subset_card_lt_of_subset_image {α β : Type u} {θ : Cardinal.{u}}
    {f : α → β} {s : Set α} {t : Set β} (ht : t ⊆ f '' s) (hcard : #t < θ) :
    ∃ s₀ : Set α, s₀ ⊆ s ∧ #s₀ < θ ∧ ∀ b ∈ t, ∃ a ∈ s₀, f a = b := by
  classical
  choose g hg hgeq using fun b (hb : b ∈ t) ↦ ht hb
  refine ⟨Set.range fun b : t ↦ g b.val b.property, ?_, lt_of_le_of_lt mk_range_le hcard, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hg b.val b.property
  · intro b hb
    exact ⟨g b hb, ⟨⟨b, hb⟩, rfl⟩, hgeq b hb⟩

/-- A topological space $X$ is *finally $\theta$-compact* for a cardinal $\theta$ if every open
cover of $X$ has a subcover of cardinality strictly less than $\theta$. -/
@[expose]
def IsFinallyCompact (θ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 < θ ∧ ⋃₀ 𝒱 = Set.univ

/-- Definitional unfolding of `IsFinallyCompact`. -/
lemma isFinallyCompact_def (θ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsFinallyCompact θ X =
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 < θ ∧ ⋃₀ 𝒱 = Set.univ :=
  rfl

/-- Characterization of `IsFinallyCompact` in terms of open covers and subcovers of cardinality
strictly less than $\theta$. -/
@[grind =]
theorem isFinallyCompact_iff {θ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsFinallyCompact θ X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 < θ ∧ ⋃₀ 𝒱 = Set.univ :=
  Iff.rfl

section Basic

variable {θ θ₁ θ₂ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Monotonicity of `IsFinallyCompact` in the cardinal bound $\theta$. -/
theorem IsFinallyCompact.mono (hθ : θ₁ ≤ θ₂) (hX : IsFinallyCompact θ₁ X) :
    IsFinallyCompact θ₂ X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱𝒰, hcard, hcov⟩ := hX 𝒰 h𝒰
  exact ⟨𝒱, h𝒱𝒰, lt_of_lt_of_le hcard hθ, hcov⟩

/-- Every empty topological space is finally $\theta$-compact for every nonzero cardinal
$\theta$. -/
theorem IsFinallyCompact.of_isEmpty [IsEmpty X] (hθ : 0 < θ) : IsFinallyCompact θ X := by
  intro 𝒰 _
  refine ⟨∅, empty_subset _, by simpa using hθ, Subsingleton.elim _ _⟩

/-- Continuous surjections preserve `IsFinallyCompact`. -/
theorem IsFinallyCompact.of_continuous_surjective (hX : IsFinallyCompact θ X)
    {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    IsFinallyCompact θ Y := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱'𝒰', hcard, hcov⟩ := hX ((fun U : Set Y ↦ f ⁻¹' U) '' 𝒰) (h𝒰.preimage hf)
  obtain ⟨𝒱, h𝒱𝒰, h𝒱card, h𝒱mem⟩ := exists_subset_card_lt_of_subset_image h𝒱'𝒰' hcard
  refine ⟨𝒱, h𝒱𝒰, h𝒱card, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨V, hV𝒱', hxV⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
  obtain ⟨U, hU𝒱, hpre⟩ := h𝒱mem V hV𝒱'
  exact mem_sUnion.mpr ⟨U, hU𝒱, mem_preimage.mp (hpre ▸ hxV)⟩

/-- Homeomorphic topological spaces have the same final $\theta$-compactness properties. -/
theorem IsFinallyCompact.homeomorph_iff (e : X ≃ₜ Y) :
    IsFinallyCompact θ X ↔ IsFinallyCompact θ Y :=
  ⟨fun hX ↦ hX.of_continuous_surjective e.continuous e.surjective,
    fun hY ↦ hY.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Subspace characterization of `IsFinallyCompact`: $S \subseteq X$ is finally $\theta$-compact
if and only if every cover of $S$ by open subsets of $X$ admits a subcollection of cardinality
$< \theta$ covering $S$. -/
theorem isFinallyCompact_subtype_iff {S : Set X} :
    IsFinallyCompact θ ↥S ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → S ⊆ ⋃₀ 𝒰 →
        ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 < θ ∧ S ⊆ ⋃₀ 𝒱 := by
  classical
  constructor
  · intro hS 𝒰 hUo hScov
    let 𝒰' : Set (Set ↥S) := (fun U : Set X ↦ Subtype.val ⁻¹' U) '' 𝒰
    have h𝒰' : 𝒰'.IsOpenCover := by
      refine Set.isOpenCover_iff.mpr ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
      · rintro _ ⟨U, hU, rfl⟩
        exact (hUo U hU).preimage continuous_subtypeVal
      · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hScov x.property)
        exact mem_sUnion.mpr ⟨Subtype.val ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩
    obtain ⟨𝒱', h𝒱'𝒰', hcard, hcov⟩ := hS 𝒰' h𝒰'
    obtain ⟨𝒱, h𝒱𝒰, h𝒱card, h𝒱mem⟩ := exists_subset_card_lt_of_subset_image h𝒱'𝒰' hcard
    refine ⟨𝒱, h𝒱𝒰, h𝒱card, fun x hxS ↦ ?_⟩
    obtain ⟨V, hV𝒱', hxV⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ (⟨x, hxS⟩ : ↥S))
    obtain ⟨U, hU𝒱, hpre⟩ := h𝒱mem V hV𝒱'
    exact mem_sUnion.mpr ⟨U, hU𝒱, mem_preimage.mp (hpre ▸ hxV)⟩
  · intro h 𝒰' h𝒰'
    have hex : ∀ V ∈ 𝒰', ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = V :=
      fun V hV ↦ isOpen_induced_iff.mp (h𝒰'.isOpen hV)
    choose U hU using hex
    let 𝒰 : Set (Set X) := Set.range fun V : 𝒰' ↦ U V.val V.property
    have hScov : S ⊆ ⋃₀ 𝒰 := fun x hxS ↦ by
      obtain ⟨V, hV𝒰', hxV⟩ := mem_sUnion.mp (h𝒰'.sUnion_eq_univ.symm ▸ mem_univ (⟨x, hxS⟩ : ↥S))
      exact mem_sUnion.mpr ⟨U V hV𝒰', ⟨⟨V, hV𝒰'⟩, rfl⟩, mem_preimage.mp ((hU V hV𝒰').2 ▸ hxV)⟩
    obtain ⟨𝒱, h𝒱𝒰, hcard, hScov'⟩ :=
        h 𝒰 (by rintro _ ⟨V, rfl⟩; exact (hU V.val V.property).1) hScov
    choose g hg using fun W (hW : W ∈ 𝒱) ↦ h𝒱𝒰 hW
    refine ⟨Set.range fun W : 𝒱 ↦
        (g W.val W.property).val, ?_, lt_of_le_of_lt mk_range_le hcard, ?_⟩
    · rintro _ ⟨W, rfl⟩
      exact (g W.val W.property).property
    · refine eq_univ_iff_forall.mpr fun ⟨x, hxS⟩ ↦ ?_
      obtain ⟨W, hW𝒱, hxW⟩ := mem_sUnion.mp (hScov' hxS)
      refine mem_sUnion.mpr ⟨(g W hW𝒱).val, ⟨⟨W, hW𝒱⟩, rfl⟩, ?_⟩
      have hUeq : U (g W hW𝒱).val (g W hW𝒱).property = W := hg W hW𝒱
      rw [← (hU (g W hW𝒱).val (g W hW𝒱).property).2, mem_preimage, hUeq]
      exact hxW

/-- Every closed subset of a finally $\theta$-compact space is finally $\theta$-compact. -/
theorem IsFinallyCompact.isClosed_subtype (hX : IsFinallyCompact θ X) {F : Set X}
    (hF : IsClosed F) : IsFinallyCompact θ ↥F := by
  rw [isFinallyCompact_subtype_iff]
  intro 𝒰 hUo hFcov
  let 𝒰' : Set (Set X) := insert Fᶜ 𝒰
  have h𝒰' : 𝒰'.IsOpenCover := by
    refine Set.isOpenCover_iff.mpr ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro U (rfl | hU)
      · exact hF.isOpen_compl
      · exact hUo U hU
    · by_cases hxF : x ∈ F
      · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hFcov hxF)
        exact mem_sUnion.mpr ⟨U, Or.inr hU, hxU⟩
      · exact mem_sUnion.mpr ⟨Fᶜ, Or.inl rfl, hxF⟩
  obtain ⟨𝒱', h𝒱'𝒰', hcard, hcov⟩ := hX 𝒰' h𝒰'
  refine ⟨𝒱' ∩ 𝒰, inter_subset_right,
    lt_of_le_of_lt (mk_le_mk_of_subset inter_subset_left) hcard, fun x hxF ↦ ?_⟩
  obtain ⟨U, hU𝒱', hxU⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
  rcases h𝒱'𝒰' hU𝒱' with rfl | hU𝒰
  · exact absurd hxF hxU
  · exact mem_sUnion.mpr ⟨U, ⟨hU𝒱', hU𝒰⟩, hxU⟩

/-- For an infinite cardinal $\theta$, the union of two finally $\theta$-compact subsets of $X$
is finally $\theta$-compact. -/
theorem IsFinallyCompact.union_subtype (hθ : Cardinal.aleph0 ≤ θ) {A B : Set X}
    (hA : IsFinallyCompact θ ↥A) (hB : IsFinallyCompact θ ↥B) :
    IsFinallyCompact θ ↥(A ∪ B) := by
  rw [isFinallyCompact_subtype_iff] at hA hB ⊢
  intro 𝒰 hUo hABcov
  obtain ⟨𝒱₁, h𝒱₁𝒰, hcard₁, hAcov⟩ := hA 𝒰 hUo (subset_union_left.trans hABcov)
  obtain ⟨𝒱₂, h𝒱₂𝒰, hcard₂, hBcov⟩ := hB 𝒰 hUo (subset_union_right.trans hABcov)
  refine ⟨𝒱₁ ∪ 𝒱₂, union_subset h𝒱₁𝒰 h𝒱₂𝒰,
    lt_of_le_of_lt (mk_union_le 𝒱₁ 𝒱₂) (add_lt_of_lt hθ hcard₁ hcard₂), ?_⟩
  rw [sUnion_union]
  exact union_subset_union hAcov hBcov

end Basic

section SpecialCardinals

variable {X : Type u} [TopologicalSpace X]

/-- Final $\aleph_0$-compactness coincides with compactness (`CompactSpace`). -/
theorem isFinallyCompact_aleph0_iff_compactSpace :
    IsFinallyCompact Cardinal.aleph0 X ↔ CompactSpace X := by
  constructor
  · intro h
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
    classical
    obtain ⟨𝒱, h𝒱sub, hcard, h𝒱cov⟩ := h (Set.range U)
      (Set.isOpenCover_iff.mpr ⟨by rintro _ ⟨i, rfl⟩; exact hUo i,
        by rw [sUnion_range]; exact Set.univ_subset_iff.mp hcov⟩)
    have h𝒱fin : 𝒱.Finite := mk_set_lt_aleph0_iff.mp hcard
    choose g hg using fun V (hV : V ∈ 𝒱) ↦ h𝒱sub hV
    refine ⟨h𝒱fin.toFinset.attach.image fun V ↦ g V.val
        (h𝒱fin.mem_toFinset.mp V.property), fun x _ ↦ ?_⟩
    obtain ⟨V, hV𝒱, hxV⟩ := mem_sUnion.mp (h𝒱cov.symm ▸ mem_univ x)
    refine mem_iUnion₂.mpr ⟨g V hV𝒱, ?_, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨⟨V, h𝒱fin.mem_toFinset.mpr hV𝒱⟩, Finset.mem_attach _ _, rfl⟩
    · rwa [hg V hV𝒱]
  · intro _ 𝒰 h𝒰
    classical
    obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover (fun U : 𝒰 ↦ U.val)
      (fun U ↦ h𝒰.isOpen U.property) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
    refine ⟨Subtype.val '' (t : Set 𝒰), ?_, mk_set_lt_aleph0_iff.mpr (t.finite_toSet.image _),
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, _, rfl⟩
      exact U.property
    · obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_sUnion.mpr ⟨U.val, ⟨U, hUt, rfl⟩, hxU⟩

/-- Final $\aleph_1$-compactness coincides with the Lindelöf property (`LindelofSpace`). -/
theorem isFinallyCompact_aleph1_iff_lindelofSpace :
    IsFinallyCompact (Order.succ Cardinal.aleph0) X ↔ LindelofSpace X := by
  constructor
  · intro h
    refine ⟨isLindelof_iff_countable_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
    classical
    obtain ⟨𝒱, h𝒱sub, hcard, h𝒱cov⟩ := h (Set.range U)
      (Set.isOpenCover_iff.mpr ⟨by rintro _ ⟨i, rfl⟩; exact hUo i,
        by rw [sUnion_range]; exact Set.univ_subset_iff.mp hcov⟩)
    have h𝒱cnt : 𝒱.Countable := le_aleph0_iff_set_countable.mp (Order.lt_succ_iff.mp hcard)
    choose g hg using fun V (hV : V ∈ 𝒱) ↦ h𝒱sub hV
    refine ⟨Set.range fun V : 𝒱 ↦ g V.val V.property, ?_, fun x _ ↦ ?_⟩
    · have : Countable 𝒱 := h𝒱cnt.to_subtype
      exact countable_range _
    · obtain ⟨V, hV𝒱, hxV⟩ := mem_sUnion.mp (h𝒱cov.symm ▸ mem_univ x)
      refine mem_iUnion₂.mpr ⟨g V hV𝒱, ⟨⟨V, hV𝒱⟩, rfl⟩, ?_⟩
      rwa [hg V hV𝒱]
  · intro _ 𝒰 h𝒰
    classical
    obtain ⟨t, htcnt, ht⟩ := (isLindelof_univ (X := X)).elim_countable_subcover (fun U : 𝒰 ↦ U.val)
      (fun U ↦ h𝒰.isOpen U.property) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
    refine ⟨Subtype.val '' t, ?_,
      Order.lt_succ_iff.mpr (le_aleph0_iff_set_countable.mpr (htcnt.image _)),
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨U, _, rfl⟩
      exact U.property
    · obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_sUnion.mpr ⟨U.val, ⟨U, hUt, rfl⟩, hxU⟩

/-- If `lindelofDegree X < θ`, then $X$ is finally $\theta$-compact. -/
theorem IsFinallyCompact.of_lindelofDegree_lt {θ : Cardinal.{u}} (h : lindelofDegree X < θ) :
    IsFinallyCompact θ X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱𝒰, hcard, hcov⟩ := lindelofDegree_spec h𝒰
  exact ⟨𝒱, h𝒱𝒰, lt_of_le_of_lt hcard h, hcov⟩

end SpecialCardinals

section ClosedIntersection

variable {θ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]

/-- Closed-family intersection characterization of finally $\theta$-compact spaces:
$X$ is finally $\theta$-compact if and only if every family $\mathcal{B}$ of closed subsets of
$X$ such that every subfamily $\mathcal{B}_0 \subseteq \mathcal{B}$ with $|\mathcal{B}_0| < \theta$
has $\bigcap \mathcal{B}_0 \ne \emptyset$ satisfies $\bigcap \mathcal{B} \ne \emptyset$. -/
theorem isFinallyCompact_iff_forall_isClosed_sInter_nonempty :
    IsFinallyCompact θ X ↔
      ∀ ℬ : Set (Set X), (∀ B ∈ ℬ, IsClosed B) →
        (∀ ℬ₀ : Set (Set X), ℬ₀ ⊆ ℬ → #ℬ₀ < θ → (⋂₀ ℬ₀).Nonempty) →
        (⋂₀ ℬ).Nonempty := by
  classical
  constructor
  · intro hX ℬ hBcl hsub
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h𝒰 : (compl '' ℬ).IsOpenCover := by
      refine Set.isOpenCover_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨B, hB, rfl⟩
        exact (hBcl B hB).isOpen_compl
      · rw [sUnion_image, ← compl_iInter₂, ← sInter_eq_biInter, hemp, compl_empty]
    obtain ⟨𝒱, h𝒱𝒰, hcard, hcov⟩ := hX (compl '' ℬ) h𝒰
    obtain ⟨ℬ₀, hℬ₀sub, hℬ₀card, hℬ₀mem⟩ := exists_subset_card_lt_of_subset_image h𝒱𝒰 hcard
    obtain ⟨x, hx⟩ := hsub ℬ₀ hℬ₀sub hℬ₀card
    obtain ⟨U, hU𝒱, hxU⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
    obtain ⟨B, hBℬ₀, hBU⟩ := hℬ₀mem U hU𝒱
    exact (hBU ▸ hxU) (hx B hBℬ₀)
  · intro h 𝒰 h𝒰
    by_contra hno
    push Not at hno
    let ℬ : Set (Set X) := compl '' 𝒰
    have hBcl : ∀ B ∈ ℬ, IsClosed B := by
      rintro _ ⟨U, hU, rfl⟩
      exact (h𝒰.isOpen hU).isClosed_compl
    have hinter_emp : ⋂₀ ℬ = ∅ := by
      rw [sInter_image, ← compl_iUnion₂, ← sUnion_eq_biUnion, h𝒰.sUnion_eq_univ, compl_univ]
    have hsub : ∀ ℬ₀ : Set (Set X), ℬ₀ ⊆ ℬ → #ℬ₀ < θ → (⋂₀ ℬ₀).Nonempty := by
      intro ℬ₀ hℬ₀sub hcard
      by_contra hℬ₀emp
      rw [Set.not_nonempty_iff_eq_empty] at hℬ₀emp
      obtain ⟨𝒱, h𝒱𝒰, h𝒱card, h𝒱mem⟩ := exists_subset_card_lt_of_subset_image hℬ₀sub hcard
      refine hno 𝒱 h𝒱𝒰 h𝒱card (eq_univ_iff_forall.mpr fun x ↦ ?_)
      have hxnot : x ∉ ⋂₀ ℬ₀ := by
        rw [hℬ₀emp]
        exact notMem_empty x
      simp only [mem_sInter, not_forall] at hxnot
      obtain ⟨B, hBℬ₀, hxB⟩ := hxnot
      obtain ⟨U, hU𝒱, hUB⟩ := h𝒱mem B hBℬ₀
      exact mem_sUnion.mpr ⟨U, hU𝒱, by by_contra hxU; exact hxB (hUB ▸ hxU)⟩
    obtain ⟨x, hx⟩ := h ℬ hBcl hsub
    rw [hinter_emp] at hx
    exact hx

end ClosedIntersection

section Ideals

variable (θ : Cardinal.{u}) (hθ : Cardinal.aleph0 ≤ θ) (X : Type u) [TopologicalSpace X]

/-- For an infinite cardinal $\theta$, the ideal $\mathcal{P}_\theta$ of all closed finally
$\theta$-compact subsets of $X$. -/
def ClosedSetIdeal.finallyCompact : ClosedSetIdeal X where
  carrier := {A : Set X | IsClosed A ∧ IsFinallyCompact θ ↥A}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, IsFinallyCompact.of_isEmpty (lt_of_lt_of_le aleph0_pos hθ)⟩
  union_mem' _ _ hA hB := ⟨hA.1.union hB.1, hA.2.union_subtype hθ hB.2⟩
  subset_mem' A B hA hB hBA := by
    refine ⟨hB, isFinallyCompact_subtype_iff.mpr fun 𝒰 hUo hBcov ↦ ?_⟩
    have hAcov : A ⊆ ⋃₀ insert Bᶜ 𝒰 := fun x _ ↦ by
      by_cases hxB : x ∈ B
      · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hBcov hxB)
        exact mem_sUnion.mpr ⟨U, Or.inr hU, hxU⟩
      · exact mem_sUnion.mpr ⟨Bᶜ, Or.inl rfl, hxB⟩
    obtain ⟨𝒱', h𝒱'sub, hcard, hAcov'⟩ :=
      isFinallyCompact_subtype_iff.mp hA.2 (insert Bᶜ 𝒰)
        (fun U hU ↦ hU.elim (fun h ↦ h ▸ hB.isOpen_compl) (hUo U)) hAcov
    refine ⟨𝒱' ∩ 𝒰, inter_subset_right,
      lt_of_le_of_lt (mk_le_mk_of_subset inter_subset_left) hcard, fun x hxB ↦ ?_⟩
    obtain ⟨U, hU𝒱', hxU⟩ := mem_sUnion.mp (hAcov' (hBA hxB))
    rcases h𝒱'sub hU𝒱' with rfl | hU𝒰
    · exact absurd hxB hxU
    · exact mem_sUnion.mpr ⟨U, ⟨hU𝒱', hU𝒰⟩, hxU⟩

/-- Membership characterization for `ClosedSetIdeal.finallyCompact`. -/
@[simp, grind =]
theorem ClosedSetIdeal.mem_finallyCompact_iff {A : Set X} :
    A ∈ ClosedSetIdeal.finallyCompact θ hθ X ↔ IsClosed A ∧ IsFinallyCompact θ ↥A :=
  Iff.rfl

/-- Cardinal monotonicity of the closed finally $\theta$-compact set ideal. -/
theorem ClosedSetIdeal.finallyCompact_mono {θ₁ θ₂ : Cardinal.{u}} (hθ₁ : Cardinal.aleph0 ≤ θ₁)
    (h12 : θ₁ ≤ θ₂) :
    ClosedSetIdeal.finallyCompact θ₁ hθ₁ X ≤
      ClosedSetIdeal.finallyCompact θ₂ (hθ₁.trans h12) X :=
  fun _ hA ↦ ⟨hA.1, hA.2.mono h12⟩

/-- The ideal $\alpha$ of all closed Lindelöf subsets of $X$. -/
def ClosedSetIdeal.lindelof : ClosedSetIdeal X where
  carrier := {A : Set X | IsClosed A ∧ LindelofSpace ↥A}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, inferInstance⟩
  union_mem' A B hA hB := by
    refine ⟨hA.1.union hB.1, ?_⟩
    have hA' : IsFinallyCompact (Order.succ Cardinal.aleph0) ↥A :=
      isFinallyCompact_aleph1_iff_lindelofSpace.mpr hA.2
    have hB' : IsFinallyCompact (Order.succ Cardinal.aleph0) ↥B :=
      isFinallyCompact_aleph1_iff_lindelofSpace.mpr hB.2
    exact isFinallyCompact_aleph1_iff_lindelofSpace.mp (hA'.union_subtype (Order.le_succ _) hB')
  subset_mem' A B hA hB hBA := by
    refine ⟨hB, ?_⟩
    have hA' : IsFinallyCompact (Order.succ Cardinal.aleph0) ↥A :=
      isFinallyCompact_aleph1_iff_lindelofSpace.mpr hA.2
    have hmem : B ∈ ClosedSetIdeal.finallyCompact (Order.succ Cardinal.aleph0)
        (Order.le_succ _) X :=
      (ClosedSetIdeal.finallyCompact (Order.succ Cardinal.aleph0) (Order.le_succ _) X).subset_mem
        ⟨hA.1, hA'⟩ hB hBA
    exact isFinallyCompact_aleph1_iff_lindelofSpace.mp hmem.2

/-- Membership characterization for `ClosedSetIdeal.lindelof`. -/
@[simp, grind =]
theorem ClosedSetIdeal.mem_lindelof_iff {A : Set X} :
    A ∈ ClosedSetIdeal.lindelof X ↔ IsClosed A ∧ LindelofSpace ↥A :=
  Iff.rfl

/-- The ideal of closed finally $\aleph_1$-compact subsets of $X$ coincides with
`ClosedSetIdeal.lindelof X`. -/
theorem ClosedSetIdeal.finallyCompact_aleph1_eq_lindelof :
    ClosedSetIdeal.finallyCompact (Order.succ Cardinal.aleph0) (Order.le_succ _) X =
      ClosedSetIdeal.lindelof X := by
  refine SetLike.ext fun A ↦ ?_
  simp only [ClosedSetIdeal.mem_finallyCompact_iff, ClosedSetIdeal.mem_lindelof_iff,
    isFinallyCompact_aleph1_iff_lindelofSpace]

end Ideals

section Witnesses

/-- `Bool` is finally $\aleph_0$-compact. -/
theorem isFinallyCompact_aleph0_bool : IsFinallyCompact Cardinal.aleph0 Bool :=
  isFinallyCompact_aleph0_iff_compactSpace.mpr inferInstance

/-- `ℕ` with the discrete topology is not finally $\aleph_0$-compact. -/
theorem not_isFinallyCompact_aleph0_nat : ¬ IsFinallyCompact Cardinal.aleph0 ℕ := fun h ↦
  not_compactSpace_iff.mpr inferInstance (isFinallyCompact_aleph0_iff_compactSpace.mp h)

/-- `ℕ` with the discrete topology is finally $\aleph_1$-compact. -/
theorem isFinallyCompact_aleph1_nat : IsFinallyCompact (Order.succ Cardinal.aleph0) ℕ :=
  isFinallyCompact_aleph1_iff_lindelofSpace.mpr inferInstance

end Witnesses

end PaperLib.TopologicalSpace

