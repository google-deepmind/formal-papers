module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import PaperLib.Topology.DomainTopology.Rudin

/-!
# Domain-Theoretic Relative Compactness, $\ll$-Filtered Families, and the $\ll$-Rudin Lemma

This module develops the binary domain-theoretic relative compactness relation $A \ll B$
(`TopologicalSpace.RelCompact`) on subsets of an arbitrary topological space $X$, $\ll$-filtered
families (`TopologicalSpace.IsRelCompactFilteredFamily`), descending $\ll$-chains
(`TopologicalSpace.IsRelCompactChain`), countable chain extraction for filtered and $\ll$-filtered
families, and the $\ll$-Rudin lemma producing minimal irreducible closed sets meeting every member
of a $\ll$-filtered family without any $T_0$ separation assumption.

## Main declarations

- `TopologicalSpace.RelCompact`: binary relative compactness $A \ll B$ ($A \subseteq B$ and every
  open cover of $B$ admits a finite subfamily covering $A$), with monotonicity, transitivity,
  directed-cover elimination (`TopologicalSpace.RelCompact.elim_directedOn_cover`), saturation
  stability on the left (`TopologicalSpace.RelCompact.nhdsKer_left`), open-target simplification
  (`TopologicalSpace.relCompact_iff_subcover_of_isOpen`), compact-target collapse
  (`TopologicalSpace.relCompact_iff_subset_of_isCompact`,
  `TopologicalSpace.relCompact_iff_subset_of_isCompactSaturated`), and coincidence with
  `Order.WayBelow` on `TopologicalSpace.Opens X`
  (`TopologicalSpace.Opens.wayBelow_iff_relCompact`).
- `TopologicalSpace.forall_finite_subcover_prop_true_false`,
  `TopologicalSpace.not_relCompact_prop_true_false`, `TopologicalSpace.relCompact_Icc_Ioo_real`,
  `TopologicalSpace.not_relCompact_univ_real`: sharpness witness on Sierpiński space `Prop` showing
  that the finite-subcover condition alone does not imply $A \subseteq B$, together with positive
  and negative `[Nontrivial]` benchmarks on `ℝ`.
- `TopologicalSpace.IsRelCompactFilteredFamily`: nonempty families of subsets downward-directed with
  respect to `TopologicalSpace.RelCompact`, with reduction to `TopologicalSpace.IsFilteredFamily`
  and equivalence on families of compact or compact saturated sets.
- `TopologicalSpace.IsRelCompactChain`: countable sequences $(A_n)_{n \in \mathbb{N}}$ satisfying
  $A_{n+1} \ll A_n$ for all $n$, with antitonicity, strict-index relative compactness, shift
  invariance, and range $\ll$-filteredness.
- `TopologicalSpace.IsFilteredFamily.exists_antitone_sInter_eq`,
  `TopologicalSpace.IsRelCompactFilteredFamily.exists_isRelCompactChain_sInter_eq`: extraction of
  an antitone chain (respectively, a descending $\ll$-chain) with identical intersection from any
  countable filtered (respectively, countable $\ll$-filtered) family.
- `TopologicalSpace.exists_minimalHitCloseds_subset_of_isRelCompactFilteredFamily`,
  `TopologicalSpace.exists_minimal_isIrreducible_hitCloseds_of_isRelCompactFilteredFamily`: the
  $\ll$-Rudin lemma for $\ll$-filtered families of arbitrary subsets.

## References

* Chong Shen, Xiaoyong Xi, Xiaoquan Xu, Dongsheng Zhao, *On open well-filtered spaces*,
  arXiv:2001.07397 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology

namespace TopologicalSpace

/-! ### Binary relative compactness $A \ll B$ -/

section RelCompact

variable {X : Type*} [TopologicalSpace X]

/-- For subsets $A, B \subseteq X$ of a topological space, $A$ is *relatively compact* in $B$
(written $A \ll B$ in domain-theoretic topology) if $A \subseteq B$ and every open cover of $B$
admits a finite subfamily covering $A$. -/
def RelCompact (A B : Set X) : Prop :=
  A ⊆ B ∧
    ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → B ⊆ ⋃₀ 𝒮 → ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ A ⊆ ⋃₀ ℱ

/-- Explicit conjunction formula for `TopologicalSpace.RelCompact`. -/
theorem relCompact_def (A B : Set X) :
    RelCompact A B =
      (A ⊆ B ∧
        ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → B ⊆ ⋃₀ 𝒮 → ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ A ⊆ ⋃₀ ℱ) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.RelCompact`. -/
@[grind =]
theorem relCompact_iff {A B : Set X} :
    RelCompact A B ↔
      A ⊆ B ∧
        ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → B ⊆ ⋃₀ 𝒮 → ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ A ⊆ ⋃₀ ℱ :=
  Iff.rfl

/-- Relative compactness $A \ll B$ entails set inclusion $A \subseteq B$. -/
theorem RelCompact.subset {A B : Set X} (h : RelCompact A B) : A ⊆ B :=
  h.1

/-- Elimination of a finite subcover of $A$ from an open set-family cover of $B$ when $A \ll B$. -/
theorem RelCompact.exists_finite_subcover {A B : Set X} (h : RelCompact A B) {𝒮 : Set (Set X)}
    (h𝒮 : ∀ U ∈ 𝒮, IsOpen U) (hcov : B ⊆ ⋃₀ 𝒮) :
    ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ A ⊆ ⋃₀ ℱ :=
  h.2 𝒮 h𝒮 hcov

/-- Elimination of a `Finset`-indexed subcover of $A$ from an indexed open cover of $B$ when
$A \ll B$. -/
theorem RelCompact.exists_finite_subcover_iUnion {A B : Set X} (h : RelCompact A B) {ι : Type*}
    (W : ι → Set X) (hW : ∀ i, IsOpen (W i)) (hcov : B ⊆ ⋃ i, W i) :
    ∃ F : Finset ι, A ⊆ ⋃ i ∈ F, W i := by
  classical
  have hcov' : B ⊆ ⋃₀ Set.range W := by rwa [sUnion_range]
  obtain ⟨ℱ, hℱsub, hℱfin, hAℱ⟩ :=
    h.exists_finite_subcover (by rintro _ ⟨i, rfl⟩; exact hW i) hcov'
  choose g hg using fun U : ℱ ↦ hℱsub U.property
  refine ⟨hℱfin.toFinset.attach.image (fun U ↦ g ⟨U.val, hℱfin.mem_toFinset.mp U.property⟩),
    fun x hxA ↦ ?_⟩
  obtain ⟨U, hUℱ, hxU⟩ := mem_sUnion.mp (hAℱ hxA)
  refine mem_iUnion₂.mpr ⟨g ⟨U, hUℱ⟩, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨U, hℱfin.mem_toFinset.mpr hUℱ⟩, Finset.mem_attach _ _, rfl⟩
  · rwa [hg ⟨U, hUℱ⟩]

/-- Monotonicity of `TopologicalSpace.RelCompact`: if $A' \subseteq A$, $A \ll B$, and
$B \subseteq B'$, then $A' \ll B'$. -/
theorem RelCompact.mono {A' A B B' : Set X} (hA : A' ⊆ A) (h : RelCompact A B) (hB : B ⊆ B') :
    RelCompact A' B' := by
  refine ⟨(hA.trans h.subset).trans hB, fun 𝒮 h𝒮 hcov ↦ ?_⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hAℱ⟩ := h.exists_finite_subcover h𝒮 (hB.trans hcov)
  exact ⟨ℱ, hℱsub, hℱfin, hA.trans hAℱ⟩

/-- Transitivity of `TopologicalSpace.RelCompact`. -/
theorem RelCompact.trans {A B C : Set X} (hAB : RelCompact A B) (hBC : RelCompact B C) :
    RelCompact A C :=
  hAB.mono Subset.rfl hBC.subset

/-- The empty set is relatively compact in every subset $B \subseteq X$. -/
@[simp]
theorem relCompact_empty {B : Set X} : RelCompact (∅ : Set X) B :=
  ⟨empty_subset B, fun _ _ _ ↦ ⟨∅, empty_subset _, finite_empty, empty_subset _⟩⟩

/-- Every compact subset is relatively compact in itself. -/
theorem _root_.IsCompact.relCompact_self {A : Set X} (hA : IsCompact A) : RelCompact A A := by
  refine ⟨Subset.rfl, fun 𝒮 h𝒮 hcov ↦ ?_⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun U : 𝒮 ↦ (U : Set X)) (fun U ↦ h𝒮 U.val U.property)
    (by rwa [← sUnion_eq_iUnion])
  exact ⟨Subtype.val '' (t : Set 𝒮), image_subset_iff.mpr fun U _ ↦ U.property,
    t.finite_toSet.image _, by simpa using ht⟩

/-- A subset $A \subseteq X$ is relatively compact in itself if and only if $A$ is compact. -/
theorem relCompact_self_iff {A : Set X} : RelCompact A A ↔ IsCompact A :=
  ⟨fun h ↦ isCompact_of_finite_subcover fun W hWo hcov ↦
    h.exists_finite_subcover_iUnion W hWo hcov, IsCompact.relCompact_self⟩

/-- Any compact subset $A$ contained in $B$ satisfies `RelCompact A B`. -/
theorem relCompact_of_isCompact {A B : Set X} (hAB : A ⊆ B) (hA : IsCompact A) :
    RelCompact A B :=
  hA.relCompact_self.mono Subset.rfl hAB

/-- A singleton $\{x\}$ is relatively compact in $B$ if and only if $x \in B$. -/
theorem relCompact_singleton_iff {x : X} {B : Set X} :
    RelCompact ({x} : Set X) B ↔ x ∈ B :=
  ⟨fun h ↦ singleton_subset_iff.mp h.subset,
    fun hx ↦ relCompact_of_isCompact (singleton_subset_iff.mpr hx) isCompact_singleton⟩

/-- Binary union on the left preserves `TopologicalSpace.RelCompact`. -/
theorem RelCompact.union_left {A₁ A₂ B : Set X} (h₁ : RelCompact A₁ B) (h₂ : RelCompact A₂ B) :
    RelCompact (A₁ ∪ A₂) B := by
  refine ⟨union_subset h₁.subset h₂.subset, fun 𝒮 h𝒮 hcov ↦ ?_⟩
  obtain ⟨ℱ₁, hℱ₁sub, hℱ₁fin, hA₁⟩ := h₁.exists_finite_subcover h𝒮 hcov
  obtain ⟨ℱ₂, hℱ₂sub, hℱ₂fin, hA₂⟩ := h₂.exists_finite_subcover h𝒮 hcov
  refine ⟨ℱ₁ ∪ ℱ₂, union_subset hℱ₁sub hℱ₂sub, hℱ₁fin.union hℱ₂fin, ?_⟩
  rw [sUnion_union]
  exact union_subset_union hA₁ hA₂

/-- If $A \ll B$ and $\mathcal{D}$ is a nonempty upward-directed open cover of $B$, then some
single member $U \in \mathcal{D}$ contains $A$. -/
theorem RelCompact.elim_directedOn_cover {A B : Set X} (h : RelCompact A B) {𝒟 : Set (Set X)}
    (h𝒟open : ∀ U ∈ 𝒟, IsOpen U) (h𝒟ne : 𝒟.Nonempty) (h𝒟dir : DirectedOn (· ⊆ ·) 𝒟)
    (hcov : B ⊆ ⋃₀ 𝒟) :
    ∃ U ∈ 𝒟, A ⊆ U := by
  obtain ⟨ℱ, hℱsub, hℱfin, hAℱ⟩ := h.exists_finite_subcover h𝒟open hcov
  have hℱcov : ℱ ⊆ 𝒟 → ∃ U ∈ 𝒟, ⋃₀ ℱ ⊆ U := by
    refine Set.Finite.induction_on ℱ hℱfin (fun _ ↦ ?_) (fun {V ℱ'} _ _ ih hsub ↦ ?_)
    · obtain ⟨U₀, hU₀⟩ := h𝒟ne
      exact ⟨U₀, hU₀, by simp⟩
    · obtain ⟨U₁, hU₁, hℱ'U₁⟩ := ih ((subset_insert V ℱ').trans hsub)
      obtain ⟨U₂, hU₂, hVU₂, hU₁U₂⟩ := h𝒟dir V (hsub (mem_insert V ℱ')) U₁ hU₁
      refine ⟨U₂, hU₂, ?_⟩
      rw [sUnion_insert]
      exact union_subset hVU₂ (hℱ'U₁.trans hU₁U₂)
  obtain ⟨U, hU𝒟, hℱU⟩ := hℱcov hℱsub
  exact ⟨U, hU𝒟, hAℱ.trans hℱU⟩

/-- If $A \ll B$ and $B$ is saturated (`StableUnderGeneralization B`), then `nhdsKer A` is also
relatively compact in $B$. -/
theorem RelCompact.nhdsKer_left {A B : Set X} (hAB : RelCompact A B)
    (hB : StableUnderGeneralization B) :
    RelCompact (nhdsKer A) B := by
  refine ⟨(PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff hB).mpr
      hAB.subset, fun 𝒮 h𝒮 hcov ↦ ?_⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hAℱ⟩ := hAB.exists_finite_subcover h𝒮 hcov
  have hopen : IsOpen (⋃₀ ℱ) := isOpen_sUnion fun U hU ↦ h𝒮 U (hℱsub hU)
  exact ⟨ℱ, hℱsub, hℱfin,
    (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      hopen.stableUnderGeneralization).mpr hAℱ⟩

/-- When $B$ is open, `RelCompact A B` is equivalent to the finite-subcover condition alone
(the inclusion $A \subseteq B$ follows automatically from the singleton open cover $\{B\}$). -/
theorem relCompact_iff_subcover_of_isOpen {A B : Set X} (hB : IsOpen B) :
    RelCompact A B ↔
      ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → B ⊆ ⋃₀ 𝒮 → ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ A ⊆ ⋃₀ ℱ := by
  refine ⟨fun h 𝒮 h𝒮 hcov ↦ h.exists_finite_subcover h𝒮 hcov, fun hcov_cond ↦ ⟨?_, hcov_cond⟩⟩
  obtain ⟨ℱ, hℱsub, _, hAℱ⟩ := hcov_cond {B} (by rintro U rfl; exact hB) (by simp)
  exact hAℱ.trans ((sUnion_mono hℱsub).trans (by simp))

/-- When $Q$ is compact, `RelCompact A Q` is equivalent to $A \subseteq Q$. -/
theorem relCompact_iff_subset_of_isCompact {A Q : Set X} (hQ : IsCompact Q) :
    RelCompact A Q ↔ A ⊆ Q :=
  ⟨RelCompact.subset, fun hAQ ↦ hQ.relCompact_self.mono hAQ Subset.rfl⟩

/-- When $Q$ is compact saturated (`TopologicalSpace.IsCompactSaturated`), `RelCompact A Q` is
equivalent to $A \subseteq Q$. -/
theorem relCompact_iff_subset_of_isCompactSaturated {A Q : Set X} (hQ : IsCompactSaturated Q) :
    RelCompact A Q ↔ A ⊆ Q :=
  relCompact_iff_subset_of_isCompact hQ.isCompact

end RelCompact

namespace Opens

/-- On the open-set frame `TopologicalSpace.Opens X`, the order-theoretic way-below relation
`Order.WayBelow V U` coincides with relative compactness `TopologicalSpace.RelCompact (V : Set X)
(U : Set X)` of the underlying subsets. -/
theorem wayBelow_iff_relCompact {X : Type*} [TopologicalSpace X] {V U : Opens X} :
    Order.WayBelow V U ↔ RelCompact (V : Set X) (U : Set X) := by
  refine ⟨fun hVU ↦ ⟨hVU.le, fun 𝒮 h𝒮 hcov ↦ ?_⟩, fun hrel ↦
    PaperLib.TopologicalSpace.Opens.wayBelow_iff_finite_subcover.mpr fun W hU ↦
      hrel.exists_finite_subcover_iUnion (fun i ↦ (W i : Set X)) (fun i ↦ (W i).isOpen) hU⟩
  obtain ⟨F, hVF⟩ := (PaperLib.TopologicalSpace.Opens.wayBelow_iff_finite_subcover.mp hVU)
    (fun O : 𝒮 ↦ ⟨O.val, h𝒮 O.val O.property⟩) (fun x hx ↦ by
      obtain ⟨O, hO, hxO⟩ := mem_sUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨O, hO⟩, hxO⟩)
  refine ⟨Subtype.val '' (F : Set 𝒮), image_subset_iff.mpr fun O _ ↦ O.property,
    F.finite_toSet.image _, fun x hxV ↦ ?_⟩
  obtain ⟨O, hOF, hxO⟩ := mem_iUnion₂.mp (hVF hxV)
  exact mem_sUnion.mpr ⟨O.val, ⟨O, hOF, rfl⟩, hxO⟩

end Opens

/-! ### Sharpness and `[Nontrivial]` witnesses for `TopologicalSpace.RelCompact` -/

section RelCompactWitnesses

/-- On Sierpiński space `Prop`, every open cover of `{False}` admits a finite subcover of `{True}`
(because `Set.univ` is the only open neighborhood of `False`). -/
theorem forall_finite_subcover_prop_true_false (𝒮 : Set (Set Prop))
    (h𝒮 : ∀ U ∈ 𝒮, IsOpen U) (hcov : ({False} : Set Prop) ⊆ ⋃₀ 𝒮) :
    ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ ({True} : Set Prop) ⊆ ⋃₀ ℱ := by
  obtain ⟨U, hU𝒮, hFU⟩ := mem_sUnion.mp (hcov (mem_singleton False))
  have hUuniv : U = Set.univ := Filter.mem_top.mp (nhds_false ▸ (h𝒮 U hU𝒮).mem_nhds hFU)
  refine ⟨{U}, singleton_subset_iff.mpr hU𝒮, finite_singleton U, ?_⟩
  rw [sUnion_singleton, hUuniv]
  exact subset_univ {True}

/-- On Sierpiński space `Prop`, `{True}` is not relatively compact in `{False}` because
`{True} ⊈ {False}`, demonstrating that the inclusion clause in `TopologicalSpace.RelCompact` is not
redundant. -/
theorem not_relCompact_prop_true_false : ¬ RelCompact ({True} : Set Prop) {False} := by
  intro h
  have hTF : True = False := mem_singleton_iff.mp (h.subset (mem_singleton True))
  exact top_ne_bot hTF

/-- Positive `[Nontrivial]` witness: on `ℝ`, the compact interval `Set.Icc (0 : ℝ) 1` is relatively
compact in the open interval `Set.Ioo (-1 : ℝ) 2`. -/
theorem relCompact_Icc_Ioo_real :
    RelCompact (Set.Icc (0 : ℝ) 1) (Set.Ioo (-1 : ℝ) 2) :=
  relCompact_of_isCompact
    (fun _ hx ↦ ⟨lt_of_lt_of_le neg_one_lt_zero hx.1, lt_of_le_of_lt hx.2 one_lt_two⟩)
    isCompact_Icc

/-- Negative `[Nontrivial]` witness: `Set.univ : Set ℝ` is not relatively compact in itself. -/
theorem not_relCompact_univ_real :
    ¬ RelCompact (Set.univ : Set ℝ) (Set.univ : Set ℝ) := by
  rw [relCompact_self_iff]
  exact NoncompactSpace.noncompact_univ

end RelCompactWitnesses

/-! ### $\ll$-filtered families of subsets -/

section RelCompactFilteredFamily

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{A}$ of subsets of a topological space $X$ is *$\ll$-filtered* if it is
nonempty and any two members $A_1, A_2 \in \mathcal{A}$ admit a common $\ll$-lower bound
$A_3 \in \mathcal{A}$ satisfying `RelCompact A₃ A₁` and `RelCompact A₃ A₂`. -/
def IsRelCompactFilteredFamily (𝒜 : Set (Set X)) : Prop :=
  𝒜.Nonempty ∧
    ∀ ⦃A₁ A₂ : Set X⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∃ A₃ ∈ 𝒜, RelCompact A₃ A₁ ∧ RelCompact A₃ A₂

/-- Explicit conjunction formula for `TopologicalSpace.IsRelCompactFilteredFamily`. -/
theorem isRelCompactFilteredFamily_def (𝒜 : Set (Set X)) :
    IsRelCompactFilteredFamily 𝒜 =
      (𝒜.Nonempty ∧
        ∀ ⦃A₁ A₂ : Set X⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∃ A₃ ∈ 𝒜, RelCompact A₃ A₁ ∧ RelCompact A₃ A₂) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsRelCompactFilteredFamily`. -/
@[simp, grind =]
theorem isRelCompactFilteredFamily_iff {𝒜 : Set (Set X)} :
    IsRelCompactFilteredFamily 𝒜 ↔
      𝒜.Nonempty ∧
        ∀ ⦃A₁ A₂ : Set X⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∃ A₃ ∈ 𝒜, RelCompact A₃ A₁ ∧ RelCompact A₃ A₂ :=
  Iff.rfl

/-- Every $\ll$-filtered family of subsets is nonempty. -/
theorem IsRelCompactFilteredFamily.nonempty {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) :
    𝒜.Nonempty :=
  h𝒜.1

/-- Any two members of a $\ll$-filtered family admit a common $\ll$-lower bound in the family. -/
theorem IsRelCompactFilteredFamily.exists_relCompact_pair {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) {A₁ A₂ : Set X} (h₁ : A₁ ∈ 𝒜) (h₂ : A₂ ∈ 𝒜) :
    ∃ A₃ ∈ 𝒜, RelCompact A₃ A₁ ∧ RelCompact A₃ A₂ :=
  h𝒜.2 h₁ h₂

/-- Every member of a $\ll$-filtered family admits a $\ll$-lower bound in the family. -/
theorem IsRelCompactFilteredFamily.exists_relCompact {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) {A : Set X} (hA : A ∈ 𝒜) :
    ∃ A' ∈ 𝒜, RelCompact A' A := by
  obtain ⟨A', hA', hrel, _⟩ := h𝒜.exists_relCompact_pair hA hA
  exact ⟨A', hA', hrel⟩

/-- Every $\ll$-filtered family of subsets is a downward-directed filtered family
(`TopologicalSpace.IsFilteredFamily`). -/
theorem IsRelCompactFilteredFamily.isFilteredFamily {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) :
    IsFilteredFamily 𝒜 := by
  rw [isFilteredFamily_iff]
  refine ⟨h𝒜.nonempty, fun A₁ h₁ A₂ h₂ ↦ ?_⟩
  obtain ⟨A₃, h₃, h₃₁, h₃₂⟩ := h𝒜.exists_relCompact_pair h₁ h₂
  exact ⟨A₃, h₃, h₃₁.subset, h₃₂.subset⟩

/-- On a family of compact subsets, `TopologicalSpace.IsRelCompactFilteredFamily` coincides with
`TopologicalSpace.IsFilteredFamily`. -/
theorem isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompact {𝒜 : Set (Set X)}
    (hK : ∀ K ∈ 𝒜, IsCompact K) :
    IsRelCompactFilteredFamily 𝒜 ↔ IsFilteredFamily 𝒜 := by
  refine ⟨IsRelCompactFilteredFamily.isFilteredFamily, fun hℱ ↦ ?_⟩
  rw [isFilteredFamily_iff] at hℱ
  refine ⟨hℱ.1, fun ⦃A₁ A₂⦄ h₁ h₂ ↦ ?_⟩
  obtain ⟨A₃, h₃, h₃₁, h₃₂⟩ := hℱ.2 A₁ h₁ A₂ h₂
  exact ⟨A₃, h₃, (relCompact_iff_subset_of_isCompact (hK A₁ h₁)).mpr h₃₁,
    (relCompact_iff_subset_of_isCompact (hK A₂ h₂)).mpr h₃₂⟩

/-- On a family of compact saturated subsets, `TopologicalSpace.IsRelCompactFilteredFamily`
coincides with `TopologicalSpace.IsFilteredFamily`. -/
theorem isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompactSaturated
    {𝒜 : Set (Set X)} (hQ : ∀ Q ∈ 𝒜, IsCompactSaturated Q) :
    IsRelCompactFilteredFamily 𝒜 ↔ IsFilteredFamily 𝒜 :=
  isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompact fun Q hQmem ↦
    (hQ Q hQmem).isCompact

end RelCompactFilteredFamily

/-! ### Descending $\ll$-chains and countable chain extraction -/

section RelCompactChain

variable {X : Type*} [TopologicalSpace X]

/-- A sequence $A : \mathbb{N} \to \mathcal{P}(X)$ is a *descending $\ll$-chain* if
`RelCompact (A (n + 1)) (A n)` holds for every $n \in \mathbb{N}$. -/
def IsRelCompactChain (A : ℕ → Set X) : Prop :=
  ∀ n : ℕ, RelCompact (A (n + 1)) (A n)

/-- Explicit formula for `TopologicalSpace.IsRelCompactChain`. -/
theorem isRelCompactChain_def (A : ℕ → Set X) :
    IsRelCompactChain A = ∀ n : ℕ, RelCompact (A (n + 1)) (A n) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsRelCompactChain`. -/
@[simp, grind =]
theorem isRelCompactChain_iff {A : ℕ → Set X} :
    IsRelCompactChain A ↔ ∀ n : ℕ, RelCompact (A (n + 1)) (A n) :=
  Iff.rfl

/-- One-step relative compactness `RelCompact (A (n + 1)) (A n)` along a descending $\ll$-chain. -/
theorem IsRelCompactChain.step {A : ℕ → Set X} (hA : IsRelCompactChain A) (n : ℕ) :
    RelCompact (A (n + 1)) (A n) :=
  hA n

/-- Every descending $\ll$-chain is antitone with respect to set inclusion. -/
theorem IsRelCompactChain.antitone {A : ℕ → Set X} (hA : IsRelCompactChain A) :
    Antitone A :=
  antitone_nat_of_succ_le fun n ↦ (hA.step n).subset

/-- Along a descending $\ll$-chain, `m < n` implies `RelCompact (A n) (A m)`. -/
theorem IsRelCompactChain.relCompact_of_lt {A : ℕ → Set X} (hA : IsRelCompactChain A)
    {m n : ℕ} (hmn : m < n) :
    RelCompact (A n) (A m) :=
  (hA.step m).mono (hA.antitone (Nat.succ_le_of_lt hmn)) Subset.rfl

/-- The range `Set.range A` of any descending $\ll$-chain is a $\ll$-filtered family. -/
theorem IsRelCompactChain.isRelCompactFilteredFamily_range {A : ℕ → Set X}
    (hA : IsRelCompactChain A) :
    IsRelCompactFilteredFamily (Set.range A) := by
  refine ⟨⟨A 0, 0, rfl⟩, ?_⟩
  rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨A (max m n + 1), ⟨max m n + 1, rfl⟩,
    hA.relCompact_of_lt (Nat.lt_succ_of_le (le_max_left m n)),
    hA.relCompact_of_lt (Nat.lt_succ_of_le (le_max_right m n))⟩

/-- Shifting a descending $\ll$-chain by `n : ℕ` preserves `TopologicalSpace.IsRelCompactChain`. -/
theorem IsRelCompactChain.shift {A : ℕ → Set X} (hA : IsRelCompactChain A) (n : ℕ) :
    IsRelCompactChain (fun k ↦ A (n + k)) :=
  fun k ↦ by simpa [Nat.add_assoc] using hA.step (n + k)

/-- Any antitone sequence of compact subsets is a descending $\ll$-chain. -/
theorem isRelCompactChain_of_antitone_isCompact {A : ℕ → Set X} (hanti : Antitone A)
    (hK : ∀ n : ℕ, IsCompact (A n)) :
    IsRelCompactChain A :=
  fun n ↦ (relCompact_iff_subset_of_isCompact (hK n)).mpr (hanti (Nat.le_succ n))

end RelCompactChain

section CountableChainExtraction

private lemma exists_chain_sInter_eq_of_countable {X : Type*} {𝒜 : Set (Set X)}
    {R : Set X → Set X → Prop} (hsub : ∀ ⦃A B : Set X⦄, R A B → A ⊆ B)
    (hne : 𝒜.Nonempty) (hcnt : 𝒜.Countable)
    (hpair : ∀ ⦃A₁ A₂ : Set X⦄, A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → ∃ A₃ ∈ 𝒜, R A₃ A₁ ∧ R A₃ A₂) :
    ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒜) ∧ (∀ n, R (C (n + 1)) (C n)) ∧ ⋂ n, C n = ⋂₀ 𝒜 := by
  obtain ⟨e, he⟩ := hcnt.exists_eq_range hne
  have he_mem : ∀ n, e n ∈ 𝒜 := fun n ↦ he ▸ mem_range_self n
  choose g hg_mem hg₁ hg₂ using fun (A₁ A₂ : 𝒜) ↦ hpair A₁.property A₂.property
  let seq : ℕ → 𝒜 := Nat.rec ⟨e 0, he_mem 0⟩ fun n cur ↦
    ⟨g cur ⟨e (n + 1), he_mem (n + 1)⟩, hg_mem cur ⟨e (n + 1), he_mem (n + 1)⟩⟩
  refine ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property,
    fun n ↦ hg₁ (seq n) ⟨e (n + 1), he_mem (n + 1)⟩, Subset.antisymm ?_ ?_⟩
  · intro x hx S hS
    rw [he] at hS
    obtain ⟨n, rfl⟩ := hS
    cases n with
    | zero => exact mem_iInter.mp hx 0
    | succ n => exact hsub (hg₂ (seq n) ⟨e (n + 1), he_mem (n + 1)⟩) (mem_iInter.mp hx (n + 1))
  · exact subset_iInter fun n ↦ sInter_subset_of_mem (seq n).property

/-- Every countable filtered family $\mathcal{F}$ of subsets admits an antitone sequence in
$\mathcal{F}$ with the same intersection $\bigcap_n K_n = \bigcap \mathcal{F}$. -/
theorem IsFilteredFamily.exists_antitone_sInter_eq {X : Type*} {ℱ : Set (Set X)}
    (hℱ : IsFilteredFamily ℱ) (hcnt : ℱ.Countable) :
    ∃ K : ℕ → Set X, (∀ n, K n ∈ ℱ) ∧ Antitone K ∧ ⋂ n, K n = ⋂₀ ℱ := by
  obtain ⟨hne, hdir⟩ := isFilteredFamily_iff.mp hℱ
  obtain ⟨K, hKmem, hstep, hInter⟩ := exists_chain_sInter_eq_of_countable
    (fun _ _ h ↦ h) hne hcnt (fun ⦃A₁ A₂⦄ h₁ h₂ ↦ hdir A₁ h₁ A₂ h₂)
  exact ⟨K, hKmem, antitone_nat_of_succ_le hstep, hInter⟩

/-- Every countable $\ll$-filtered family $\mathcal{A}$ of subsets admits a descending $\ll$-chain
in $\mathcal{A}$ with the same intersection $\bigcap_n C_n = \bigcap \mathcal{A}$. -/
theorem IsRelCompactFilteredFamily.exists_isRelCompactChain_sInter_eq {X : Type*}
    [TopologicalSpace X] {𝒜 : Set (Set X)} (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    (hcnt : 𝒜.Countable) :
    ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒜) ∧ IsRelCompactChain C ∧ ⋂ n, C n = ⋂₀ 𝒜 :=
  exists_chain_sInter_eq_of_countable (fun _ _ h ↦ h.subset) h𝒜.nonempty hcnt
    (fun ⦃_ _⦄ h₁ h₂ ↦ h𝒜.exists_relCompact_pair h₁ h₂)

end CountableChainExtraction

/-! ### Zorn $\ll$-Rudin Lemma -/

section RelCompactRudin

variable {X : Type*} [TopologicalSpace X]

/-- **$\ll$-Rudin Lemma (existence of minimal hitting closed subsets)**: in any topological space
$X$, if $\mathcal{A}$ is a $\ll$-filtered family of subsets and $C \in \mathcal{M}(\mathcal{A})$ is
a closed set meeting every member of $\mathcal{A}$, then $C$ contains a minimal closed hitting set
$F \in m(\mathcal{A})$. -/
theorem exists_minimalHitCloseds_subset_of_isRelCompactFilteredFamily {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) {C : Set X} (hC : C ∈ hitCloseds 𝒜) :
    ∃ F ∈ minimalHitCloseds 𝒜, F ⊆ C := by
  let 𝒮 : Set (Set X) := {D : Set X | D ∈ hitCloseds 𝒜 ∧ D ⊆ C}
  have hCmem : C ∈ 𝒮 := ⟨hC, Subset.rfl⟩
  have hzorn : ∃ F, F ⊆ C ∧ Minimal (· ∈ 𝒮) F := by
    refine zorn_superset_nonempty 𝒮 (fun ℋ hℋ𝒮 hℋchain hℋne ↦ ?_) C hCmem
    refine ⟨⋂₀ ℋ, ⟨mem_hitCloseds_iff.mpr ⟨isClosed_sInter fun D hD ↦
      (mem_hitCloseds_iff.mp (hℋ𝒮 hD).1).1, fun A₀ hA₀ ↦ ?_⟩, ?_⟩,
      fun D hD ↦ sInter_subset_of_mem hD⟩
    · by_contra hnot
      obtain ⟨A₁, hA₁, hA₁A₀⟩ := h𝒜.exists_relCompact hA₀
      let 𝒟 : Set (Set X) := compl '' ℋ
      have h𝒟open : ∀ U ∈ 𝒟, IsOpen U := by
        rintro _ ⟨D, hD, rfl⟩
        exact (mem_hitCloseds_iff.mp (hℋ𝒮 hD).1).1.isOpen_compl
      have h𝒟dir : DirectedOn (· ⊆ ·) 𝒟 := by
        rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩
        rcases hℋchain.total hD₁ hD₂ with h₁₂ | h₂₁
        · exact ⟨D₁ᶜ, ⟨D₁, hD₁, rfl⟩, Subset.rfl, compl_subset_compl.mpr h₁₂⟩
        · exact ⟨D₂ᶜ, ⟨D₂, hD₂, rfl⟩, compl_subset_compl.mpr h₂₁, Subset.rfl⟩
      have hcov : A₀ ⊆ ⋃₀ 𝒟 := fun x hxA₀ ↦ by
        have hxnot : x ∉ ⋂₀ ℋ := fun hxℋ ↦ hnot ⟨x, hxℋ, hxA₀⟩
        rw [mem_sInter, not_forall] at hxnot
        obtain ⟨D, hDnot⟩ := hxnot
        rw [not_imp] at hDnot
        exact mem_sUnion.mpr ⟨Dᶜ, ⟨D, hDnot.1, rfl⟩, hDnot.2⟩
      obtain ⟨_, ⟨D, hD, rfl⟩, hA₁Dc⟩ :=
        hA₁A₀.elim_directedOn_cover h𝒟open (hℋne.image compl) h𝒟dir hcov
      obtain ⟨x, hxD, hxA₁⟩ := (mem_hitCloseds_iff.mp (hℋ𝒮 hD).1).2 A₁ hA₁
      exact hA₁Dc hxA₁ hxD
    · obtain ⟨D₀, hD₀⟩ := hℋne
      exact (sInter_subset_of_mem hD₀).trans (hℋ𝒮 hD₀).2
  obtain ⟨F, hFC, hFmin⟩ := hzorn
  exact ⟨F, mem_minimalHitCloseds_iff.mpr ⟨hFmin.prop.1,
    fun D hD hDF ↦ hFmin.eq_of_subset ⟨hD, hDF.trans hFC⟩ hDF ▸ Subset.rfl⟩, hFC⟩

/-- **$\ll$-Rudin Lemma (minimal irreducible hitting closed subsets)**: in any topological space
$X$, if $\mathcal{A}$ is a $\ll$-filtered family of subsets and $C \in \mathcal{M}(\mathcal{A})$,
then there exists $F \in m(\mathcal{A})$ with $F \subseteq C$ such that $F$ is closed and
irreducible. -/
theorem exists_minimal_isIrreducible_hitCloseds_of_isRelCompactFilteredFamily {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) {C : Set X} (hC : C ∈ hitCloseds 𝒜) :
    ∃ F ∈ minimalHitCloseds 𝒜, F ⊆ C ∧ IsClosed F ∧ IsIrreducible F := by
  obtain ⟨F, hFmin, hFC⟩ := exists_minimalHitCloseds_subset_of_isRelCompactFilteredFamily h𝒜 hC
  exact ⟨F, hFmin, hFC, isClosed_of_mem_minimalHitCloseds hFmin,
    isIrreducible_of_mem_minimalHitCloseds h𝒜.isFilteredFamily hFmin⟩

end RelCompactRudin

end TopologicalSpace
