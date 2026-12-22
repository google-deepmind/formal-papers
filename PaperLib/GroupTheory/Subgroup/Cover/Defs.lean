module

public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Order.Atoms
public import Mathlib.Order.Minimal

/-!
# Proper Subgroup Covers, Irredundant Covers, and Cyclically Embedded Subgroups

Foundational theory of coverings of groups by proper subgroups, minimal (irredundant) and
conjugation-invariant subgroup covers, maximal cyclic subgroups, cyclically embedded subgroups,
quotient cover lifting, and coprime direct-product cover counts following Scorza, B.~H.~Neumann,
Tomkinson, and Brodie.

## Main definitions

- `PaperLib.Group.IsSubgroupCover`, `PaperLib.Group.subgroupCoveringNumber`,
  `PaperLib.Group.IsIrredundantSubgroupCover`, `PaperLib.Group.IsNormalSubgroupCover`,
  `PaperLib.Group.irredundantSubgroupCoverCount`,
  `PaperLib.Group.normalIrredundantSubgroupCoverCount`, `PaperLib.Group.maximalCyclicCover`,
  `PaperLib.Group.noncyclicCoverCandidates`, `PaperLib.Group.coverOfNoncyclicSet`,
  `PaperLib.Subgroup.IsCyclicallyEmbedded`.

## Main results

- `PaperLib.Group.not_isSubgroupCover_empty`, `PaperLib.Group.not_isSubgroupCover_singleton`,
  `PaperLib.Group.not_isSubgroupCover_pair`, `PaperLib.Group.three_le_ncard_of_isSubgroupCover`,
  `PaperLib.Group.three_le_subgroupCoveringNumber`,
  `PaperLib.Group.not_exists_isSubgroupCover_iff_isCyclic`,
  `PaperLib.Group.subgroupCoveringNumber_eq_top_iff`.
- `PaperLib.Group.isIrredundantSubgroupCover_iff_forall_sdiff_singleton`,
  `PaperLib.Group.isIrredundantSubgroupCover_iff_exists_mem_notMem`,
  `PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq`,
  `PaperLib.MulEquiv.normalIrredundantSubgroupCoverCount_eq`,
  `PaperLib.Group.irredundantSubgroupCoverCount_eq_zero_iff`,
  `PaperLib.Group.normalIrredundantSubgroupCoverCount_le`.
- `PaperLib.Group.IsMaximalCyclicSubgroup.conjAct_smul`,
  `PaperLib.Group.isMaximalCyclicSubgroup_of_isCoatom`,
  `PaperLib.Group.exists_isMaximalCyclicSubgroup_zpowers_le`,
  `PaperLib.Group.isIrredundantSubgroupCover_maximalCyclicCover`,
  `PaperLib.Group.isNormalSubgroupCover_maximalCyclicCover`,
  `PaperLib.Group.exists_isIrredundantSubgroupCover_mem_iff`,
  `PaperLib.Group.mem_of_isIrredundantSubgroupCover_of_isCoatom`,
  `PaperLib.Group.eq_coverOfNoncyclicSet_of_isIrredundantSubgroupCover`,
  `PaperLib.Group.card_noncyclicCoverCandidates_add_one_le`,
  `PaperLib.Group.irredundantSubgroupCoverCount_le_two_pow`,
  `PaperLib.Group.irredundantSubgroupCoverCount_eq_add_one_iff`,
  `PaperLib.Group.characteristic_of_irredundantSubgroupCoverCount_eq_two`,
  `PaperLib.Group.normalIrredundantSubgroupCoverCount_eq_of_le_two`.
- `PaperLib.Subgroup.IsCyclicallyEmbedded.isCyclic`,
  `PaperLib.Subgroup.IsCyclicallyEmbedded.le_center`,
  `PaperLib.Group.irredundantSubgroupCoverCount_quotient_le`,
  `PaperLib.Group.irredundantSubgroupCoverCount_eq_quotient_iff`,
  `PaperLib.Group.irredundantSubgroupCoverCount_prod_of_isCyclic`,
  `PaperLib.Group.irredundantSubgroupCoverCount_prod_zmod`,
  `PaperLib.Group.irredundantSubgroupCoverCount_prod_le`,
  `PaperLib.Group.irredundantSubgroupCoverCount_prod_eq_iff`.
- `PaperLib.Group.irredundantSubgroupCoverCount_multiplicative_zmod_six`,
  `PaperLib.Group.irredundantSubgroupCoverCount_multiplicative_zmod_two_prod`,
  `PaperLib.Group.irredundantSubgroupCoverCount_dihedralGroup_three`.

## References

- G. Scorza, *I gruppi che possono pensarsi come somma di tre loro sottogruppi*, Boll. Un. Mat.
  Ital. 5 (1926), 216–218.
- B. H. Neumann, *Groups covered by permutable subsets*, J. London Math. Soc. 29 (1954), 236–248.
- M. J. Tomkinson, *Groups as the union of proper subgroups*, Math. Scand. 81 (1997), 191–198,
  doi:10.7146/math.scand.a-12873.
- M. A. Brodie, *Irredundant coverings of finite groups by proper subgroups* (1988).
* Jonathan Cohen, Kyle Rosengartner, *Finite Groups With Two Irredundant Covers*,
  arXiv:2206.10506 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### 1. Proper Subgroup Covers, Scorza's Bound, and Covering Number -/

namespace PaperLib.Group

section CoverDefs

variable {G : Type*} [Group G]

/-- A set `𝒞` of subgroups of `G` is a *proper subgroup cover* if every `H ∈ 𝒞` is a proper
subgroup (`H < ⊤`) and every element `g : G` belongs to some `H ∈ 𝒞`. -/
@[expose] def IsSubgroupCover (𝒞 : Set (Subgroup G)) : Prop :=
  (∀ H ∈ 𝒞, H < ⊤) ∧ ∀ g : G, ∃ H ∈ 𝒞, g ∈ H

theorem isSubgroupCover_def (𝒞 : Set (Subgroup G)) :
    IsSubgroupCover 𝒞 = ((∀ H ∈ 𝒞, H < ⊤) ∧ ∀ g : G, ∃ H ∈ 𝒞, g ∈ H) := rfl

@[grind =]
theorem isSubgroupCover_iff {𝒞 : Set (Subgroup G)} :
    IsSubgroupCover 𝒞 ↔ (∀ H ∈ 𝒞, H < ⊤) ∧ ∀ g : G, ∃ H ∈ 𝒞, g ∈ H := Iff.rfl

/-- Set-theoretic union characterization of a proper subgroup cover. -/
theorem isSubgroupCover_iff_biUnion_eq_univ {𝒞 : Set (Subgroup G)} :
    IsSubgroupCover 𝒞 ↔ (∀ H ∈ 𝒞, H < ⊤) ∧ (⋃ H ∈ 𝒞, (H : Set G)) = Set.univ := by
  simp [IsSubgroupCover, Set.eq_univ_iff_forall]

/-- The empty collection of subgroups is never a proper subgroup cover. -/
theorem not_isSubgroupCover_empty : ¬ IsSubgroupCover (∅ : Set (Subgroup G)) :=
  fun ⟨_, hcov⟩ ↦ by obtain ⟨_, hmem, _⟩ := hcov 1; exact hmem

/-- A singleton `{H}` is never a proper subgroup cover of `G`. -/
theorem not_isSubgroupCover_singleton (H : Subgroup G) :
    ¬ IsSubgroupCover ({H} : Set (Subgroup G)) := fun ⟨hproper, hcov⟩ ↦
  (hproper H rfl).ne <| top_unique fun g _ ↦ by obtain ⟨_, rfl, hg⟩ := hcov g; exact hg

/-- No group is covered by a pair `{H, K}` of proper subgroups. -/
theorem not_isSubgroupCover_pair (H K : Subgroup G) :
    ¬ IsSubgroupCover ({H, K} : Set (Subgroup G)) := by
  rintro ⟨hproper, hcov⟩
  have hnot : ∀ {A B : Subgroup G}, A < ⊤ → (∀ g, g ∈ A ∨ g ∈ B) → ¬ (B : Set G) ⊆ A :=
    fun hAlt hall hsub ↦ hAlt.ne <| top_unique fun g _ ↦ (hall g).elim id fun hg ↦ hsub hg
  have hall : ∀ g : G, g ∈ H ∨ g ∈ K := fun g ↦ by
    obtain ⟨L, hL, hg⟩ := hcov g
    rcases Set.mem_insert_iff.mp hL with rfl | hLK
    · exact Or.inl hg
    · exact Or.inr ((Set.mem_singleton_iff.mp hLK) ▸ hg)
  obtain ⟨h, hhH, hhK⟩ := Set.not_subset.mp
    (hnot (hproper K (Set.mem_insert_of_mem H rfl)) fun g ↦ (hall g).symm)
  obtain ⟨k, hkK, hkH⟩ := Set.not_subset.mp (hnot (hproper H (Set.mem_insert H _)) hall)
  rcases hall (h * k) with hprod | hprod
  · exact hkH (by simpa using mul_mem (inv_mem hhH) hprod)
  · exact hhK (by simpa using mul_mem hprod (inv_mem hkK))

/-- Every proper subgroup cover has extended cardinality at least `3`. -/
theorem three_le_encard_of_isSubgroupCover {𝒞 : Set (Subgroup G)} (h𝒞 : IsSubgroupCover 𝒞) :
    3 ≤ 𝒞.encard := by
  by_contra! hlt
  have hle : 𝒞.encard ≤ 2 := Order.le_of_lt_add_one hlt
  have hfin : 𝒞.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hlt (by decide))
  have hncard : 𝒞.ncard ≤ 2 := by simpa [Set.ncard_def] using ENat.toNat_le_toNat hle (by decide)
  interval_cases hn : 𝒞.ncard
  · exact not_isSubgroupCover_empty ((Set.ncard_eq_zero hfin).mp hn ▸ h𝒞)
  · obtain ⟨H, rfl⟩ := Set.ncard_eq_one.mp hn; exact not_isSubgroupCover_singleton H h𝒞
  · obtain ⟨H, K, _, rfl⟩ := Set.ncard_eq_two.mp hn; exact not_isSubgroupCover_pair H K h𝒞

/-- Scorza--Neumann lower bound: every finite proper subgroup cover has at least `3` subgroups. -/
theorem three_le_ncard_of_isSubgroupCover {𝒞 : Set (Subgroup G)} (h𝒞 : IsSubgroupCover 𝒞)
    (hfin : 𝒞.Finite) : 3 ≤ 𝒞.ncard := by
  have henc := three_le_encard_of_isSubgroupCover h𝒞
  rw [← hfin.cast_ncard_eq] at henc; exact_mod_cast henc

variable (G) in
/-- The *subgroup covering number* $\sigma(G) \in \mathbb{N} \cup \{\infty\}$ is the minimum
extended cardinality of a proper subgroup cover of `G` (or `⊤` if none is finite). -/
@[expose] noncomputable def subgroupCoveringNumber : ℕ∞ :=
  ⨅ (𝒞 : Set (Subgroup G)) (_ : IsSubgroupCover 𝒞), 𝒞.encard

variable (G) in
theorem subgroupCoveringNumber_def :
    subgroupCoveringNumber G = ⨅ (𝒞 : Set (Subgroup G)) (_ : IsSubgroupCover 𝒞), 𝒞.encard := rfl

variable (G) in
/-- For every group `G`, `3 ≤ subgroupCoveringNumber G`. -/
theorem three_le_subgroupCoveringNumber : 3 ≤ subgroupCoveringNumber G :=
  le_iInf₂ fun _ h𝒞 ↦ three_le_encard_of_isSubgroupCover h𝒞

/-- A group `G` has `subgroupCoveringNumber G = ⊤` iff `G` admits no finite proper subgroup
cover. -/
theorem subgroupCoveringNumber_eq_top_iff_not_exists_finite :
    subgroupCoveringNumber G = ⊤ ↔ ¬ ∃ 𝒞 : Set (Subgroup G), IsSubgroupCover 𝒞 ∧ 𝒞.Finite := by
  rw [subgroupCoveringNumber]; simp only [iInf_eq_top, Set.encard_eq_top_iff, not_exists, not_and]
  rfl

/-- An arbitrary group `G` admits no proper subgroup cover at all if and only if `G` is cyclic. -/
theorem not_exists_isSubgroupCover_iff_isCyclic :
    (¬ ∃ 𝒞 : Set (Subgroup G), IsSubgroupCover 𝒞) ↔ IsCyclic G := by
  refine ⟨fun hno ↦ ?_, ?_⟩
  · by_contra hncyc
    refine hno ⟨Set.range Subgroup.zpowers, ⟨?_, fun g ↦ ⟨Subgroup.zpowers g, ⟨g, rfl⟩,
      Subgroup.mem_zpowers g⟩⟩⟩
    rintro _ ⟨g, rfl⟩
    exact lt_top_iff_ne_top.mpr fun htop ↦
      hncyc ⟨⟨g, fun x ↦ Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)⟩⟩
  · rintro ⟨⟨g, hg⟩⟩ ⟨𝒞, hproper, hcov⟩
    obtain ⟨H, hH, hgH⟩ := hcov g
    refine (hproper H hH).ne (top_unique fun x _ ↦ ?_)
    obtain ⟨k, rfl⟩ := hg x; exact H.zpow_mem hgH k

private lemma finite_subgroup_of_finite [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective _ SetLike.coe_injective

/-- For a finite group `G`, `subgroupCoveringNumber G = ⊤` iff `G` admits no proper subgroup
cover. -/
@[grind =]
theorem subgroupCoveringNumber_eq_top_iff [Finite G] :
    subgroupCoveringNumber G = ⊤ ↔ ¬ ∃ 𝒞 : Set (Subgroup G), IsSubgroupCover 𝒞 := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  rw [subgroupCoveringNumber_eq_top_iff_not_exists_finite]
  simp [Set.toFinite]

/-- For a finite group `G`, `subgroupCoveringNumber G = ⊤` iff `G` is cyclic. -/
theorem subgroupCoveringNumber_eq_top_iff_isCyclic [Finite G] :
    subgroupCoveringNumber G = ⊤ ↔ IsCyclic G :=
  subgroupCoveringNumber_eq_top_iff.trans not_exists_isSubgroupCover_iff_isCyclic

/-! ### 2. Irredundant and Normal Subgroup Covers and Cover Counts -/

/-- A proper subgroup cover `𝒞` is *irredundant* if it is minimal under inclusion among proper
subgroup covers of `G`. -/
@[expose] def IsIrredundantSubgroupCover (𝒞 : Set (Subgroup G)) : Prop :=
  Minimal IsSubgroupCover 𝒞

theorem isIrredundantSubgroupCover_def (𝒞 : Set (Subgroup G)) :
    IsIrredundantSubgroupCover 𝒞 = Minimal IsSubgroupCover 𝒞 := rfl

@[grind =]
theorem isIrredundantSubgroupCover_iff {𝒞 : Set (Subgroup G)} :
    IsIrredundantSubgroupCover 𝒞 ↔
      IsSubgroupCover 𝒞 ∧ ∀ 𝒞' : Set (Subgroup G), IsSubgroupCover 𝒞' → 𝒞' ⊆ 𝒞 → 𝒞 = 𝒞' := by
  simp [IsIrredundantSubgroupCover, minimal_iff]

/-- Every irredundant subgroup cover is a proper subgroup cover. -/
theorem IsIrredundantSubgroupCover.isSubgroupCover {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsIrredundantSubgroupCover 𝒞) : IsSubgroupCover 𝒞 := h𝒞.prop

/-- Single-removal characterization of irredundant subgroup covers. -/
theorem isIrredundantSubgroupCover_iff_forall_sdiff_singleton {𝒞 : Set (Subgroup G)} :
    IsIrredundantSubgroupCover 𝒞 ↔
      IsSubgroupCover 𝒞 ∧ ∀ H ∈ 𝒞, ¬ IsSubgroupCover (𝒞 \ {H}) := by
  rw [isIrredundantSubgroupCover_iff]
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ⟨hcov, fun H hH hcov' ↦ ?_⟩, fun ⟨hcov, hrem⟩ ↦ ⟨hcov, ?_⟩⟩
  · have hmem : H ∈ 𝒞 \ {H} := (hmin (𝒞 \ {H}) hcov' Set.sdiff_subset) ▸ hH
    exact hmem.2 rfl
  · intro 𝒞' hcov' hsub
    by_contra hne
    obtain ⟨H, hH𝒞, hH𝒞'⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hsub (Ne.symm hne))
    refine hrem H hH𝒞 ⟨fun K hK ↦ hcov.1 K hK.1, fun g ↦ ?_⟩
    obtain ⟨K, hK, hg⟩ := hcov'.2 g
    exact ⟨K, ⟨hsub hK, fun hKH ↦ hH𝒞' ((Set.mem_singleton_iff.mp hKH) ▸ hK)⟩, hg⟩

/-- Element-separation characterization of irredundant subgroup covers. -/
theorem isIrredundantSubgroupCover_iff_exists_mem_notMem {𝒞 : Set (Subgroup G)} :
    IsIrredundantSubgroupCover 𝒞 ↔
      IsSubgroupCover 𝒞 ∧ ∀ H ∈ 𝒞, ∃ g ∈ H, ∀ K ∈ 𝒞, K ≠ H → g ∉ K := by
  rw [isIrredundantSubgroupCover_iff_forall_sdiff_singleton]
  refine and_congr_right fun hcov ↦ forall₂_congr fun H _hH ↦ ⟨fun hnot ↦ ?_, ?_⟩
  · have hex : ¬ ∀ g : G, ∃ K ∈ 𝒞 \ {H}, g ∈ K := fun hall ↦
      hnot ⟨fun K hK ↦ hcov.1 K hK.1, hall⟩
    push Not at hex
    obtain ⟨g, hg⟩ := hex
    obtain ⟨L, hL, hgL⟩ := hcov.2 g
    have hLH : L = H := by by_contra hne; exact hg L ⟨hL, hne⟩ hgL
    exact ⟨g, hLH ▸ hgL, fun K hK hKH ↦ hg K ⟨hK, hKH⟩⟩
  · rintro ⟨g, _, hgnot⟩ ⟨_, hcov'⟩
    obtain ⟨K, ⟨hK𝒞, hKH⟩, hgK⟩ := hcov' g
    exact hgnot K hK𝒞 hKH hgK

/-- Every finite proper subgroup cover contains an irredundant subgroup cover. -/
theorem exists_isIrredundantSubgroupCover_subset_of_finite {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsSubgroupCover 𝒞) (hfin : 𝒞.Finite) :
    ∃ 𝒞' ⊆ 𝒞, IsIrredundantSubgroupCover 𝒞' := by
  classical
  let S : Set (Set (Subgroup G)) := {𝒟 | 𝒟 ⊆ 𝒞 ∧ IsSubgroupCover 𝒟}
  have hSfin : S.Finite := hfin.finite_subsets.subset fun _ h ↦ h.1
  obtain ⟨𝒞', hmem, hmin⟩ := Finset.exists_min_image hSfin.toFinset
    (fun 𝒟 : Set (Subgroup G) ↦ 𝒟.ncard) ⟨𝒞, hSfin.mem_toFinset.mpr ⟨Set.Subset.rfl, h𝒞⟩⟩
  obtain ⟨hsub, hcov'⟩ := hSfin.mem_toFinset.mp hmem
  refine ⟨𝒞', hsub,
    isIrredundantSubgroupCover_iff_forall_sdiff_singleton.mpr ⟨hcov', fun H hH hd ↦ ?_⟩⟩
  have hle := hmin (𝒞' \ {H}) (hSfin.mem_toFinset.mpr ⟨Set.sdiff_subset.trans hsub, hd⟩)
  exact (not_lt_of_ge hle (Set.ncard_sdiff_singleton_lt_of_mem hH (hfin.subset hsub))).elim

/-- A set `𝒞` of subgroups of `G` is *normal* (conjugation-invariant) if `g H g⁻¹ ∈ 𝒞` for all
`g : G` and `H ∈ 𝒞`. -/
@[expose] def IsNormalSubgroupCover (𝒞 : Set (Subgroup G)) : Prop :=
  ∀ g : G, ∀ H ∈ 𝒞, ConjAct.toConjAct g • H ∈ 𝒞

theorem isNormalSubgroupCover_def (𝒞 : Set (Subgroup G)) :
    IsNormalSubgroupCover 𝒞 = ∀ g : G, ∀ H ∈ 𝒞, ConjAct.toConjAct g • H ∈ 𝒞 := rfl

@[grind =]
theorem isNormalSubgroupCover_iff {𝒞 : Set (Subgroup G)} :
    IsNormalSubgroupCover 𝒞 ↔ ∀ g : G, ∀ H ∈ 𝒞, ConjAct.toConjAct g • H ∈ 𝒞 := Iff.rfl

variable (G) in
/-- The number $\beta(G) \in \mathbb{N}$ of irredundant proper subgroup covers of `G`. -/
@[expose] noncomputable def irredundantSubgroupCoverCount : ℕ :=
  Nat.card {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞}

variable (G) in
theorem irredundantSubgroupCoverCount_def :
    irredundantSubgroupCoverCount G =
      Nat.card {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := rfl

variable (G) in
/-- The number $\beta_N(G) \in \mathbb{N}$ of normal irredundant proper subgroup covers of `G`. -/
@[expose] noncomputable def normalIrredundantSubgroupCoverCount : ℕ :=
  Nat.card {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞 ∧ IsNormalSubgroupCover 𝒞}

variable (G) in
theorem normalIrredundantSubgroupCoverCount_def :
    normalIrredundantSubgroupCoverCount G =
      Nat.card {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞 ∧ IsNormalSubgroupCover 𝒞} :=
  rfl

/-- For a finite group `G`, `irredundantSubgroupCoverCount G = 0` iff `G` is cyclic. -/
@[simp, grind =]
theorem irredundantSubgroupCoverCount_eq_zero_iff [Finite G] :
    irredundantSubgroupCoverCount G = 0 ↔ IsCyclic G := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Finite {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := Set.toFinite _
  rw [irredundantSubgroupCoverCount, Nat.card_eq_zero,
    or_iff_left (not_infinite_iff_finite.mpr ‹_›),
    isEmpty_subtype, ← not_exists_isSubgroupCover_iff_isCyclic]
  refine ⟨fun h ⟨𝒞, h𝒞⟩ ↦ ?_, fun h 𝒞 h𝒞 ↦ h ⟨𝒞, h𝒞.isSubgroupCover⟩⟩
  obtain ⟨𝒞', _, h𝒞'⟩ := exists_isIrredundantSubgroupCover_subset_of_finite h𝒞 (Set.toFinite 𝒞)
  exact h 𝒞' h𝒞'

/-- For finite `G`, $\beta_N(G) \le \beta(G)$. -/
theorem normalIrredundantSubgroupCoverCount_le [Finite G] :
    normalIrredundantSubgroupCoverCount G ≤ irredundantSubgroupCoverCount G := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  exact Nat.card_mono (Set.toFinite _) fun _ h ↦ h.1

end CoverDefs

end PaperLib.Group

namespace PaperLib.MulEquiv

section Transport

variable {G H : Type*} [Group G] [Group H]

private lemma map_isSubgroupCover_iff (e : G ≃* H) {𝒞 : Set (Subgroup G)} :
    Group.IsSubgroupCover ((Subgroup.map e.toMonoidHom) '' 𝒞) ↔ Group.IsSubgroupCover 𝒞 := by
  constructor
  · rintro ⟨hproper, hcov⟩
    refine ⟨fun K hK ↦ lt_top_iff_ne_top.mpr fun htop ↦ (hproper _ ⟨K, hK, rfl⟩).ne
      (htop ▸ Subgroup.map_top_of_surjective e.toMonoidHom e.surjective), fun g ↦ ?_⟩
    obtain ⟨_, ⟨K, hK, rfl⟩, x, hx, hxe⟩ := hcov (e g)
    exact ⟨K, hK, e.injective hxe ▸ hx⟩
  · rintro ⟨hproper, hcov⟩
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro _ ⟨K, hK, rfl⟩
      refine lt_top_iff_ne_top.mpr fun htop ↦ (hproper K hK).ne (top_unique fun g _ ↦ ?_)
      obtain ⟨x, hx, hxe⟩ := (htop ▸ Subgroup.mem_top (e g) : e g ∈ K.map e.toMonoidHom)
      exact e.injective hxe ▸ hx
    · obtain ⟨K, hK, hg⟩ := hcov (e.symm h)
      exact ⟨K.map e.toMonoidHom, ⟨K, hK, rfl⟩, e.symm h, hg, e.apply_symm_apply h⟩

private def subgroupEquiv (e : G ≃* H) : Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun L := L.map e.symm.toMonoidHom
  left_inv K := by ext; simp
  right_inv L := by ext; simp

private lemma map_isIrredundantSubgroupCover_iff (e : G ≃* H) {𝒞 : Set (Subgroup G)} :
    Group.IsIrredundantSubgroupCover ((subgroupEquiv e) '' 𝒞) ↔
      Group.IsIrredundantSubgroupCover 𝒞 := by
  have hcov_iff : ∀ 𝒮 : Set (Subgroup G),
      Group.IsSubgroupCover ((subgroupEquiv e) '' 𝒮) ↔ Group.IsSubgroupCover 𝒮 :=
    fun _ ↦ map_isSubgroupCover_iff e
  simp only [Group.isIrredundantSubgroupCover_iff]
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ⟨(hcov_iff 𝒞).mp hcov, fun 𝒞' hcov' hsub ↦
      ((subgroupEquiv e).image_eq_iff_eq _ _).mp
        (hmin _ ((hcov_iff 𝒞').mpr hcov') (Set.image_mono hsub))⟩,
    fun ⟨hcov, hmin⟩ ↦ ⟨(hcov_iff 𝒞).mpr hcov, fun 𝒟 hcov' hsub ↦ ?_⟩⟩
  have himg : (subgroupEquiv e) '' ((subgroupEquiv e).symm '' 𝒟) = 𝒟 := by
    ext L; simp [Equiv.image_symm_eq_preimage]
  have hsub' : (subgroupEquiv e).symm '' 𝒟 ⊆ 𝒞 := by
    rintro _ ⟨L, hL, rfl⟩; obtain ⟨K, hK, rfl⟩ := hsub hL; simpa using hK
  rw [← himg, ← hmin _ ((hcov_iff _).mp (by rwa [himg])) hsub']

private lemma map_conjAct_smul (e : G ≃* H) (g : G) (K : Subgroup G) :
    subgroupEquiv e (ConjAct.toConjAct g • K) = ConjAct.toConjAct (e g) • subgroupEquiv e K := by
  ext y
  simp only [subgroupEquiv, Equiv.coe_fn_mk, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by simp⟩⟩

private lemma map_isNormalSubgroupCover_iff (e : G ≃* H) {𝒞 : Set (Subgroup G)} :
    Group.IsNormalSubgroupCover ((subgroupEquiv e) '' 𝒞) ↔ Group.IsNormalSubgroupCover 𝒞 := by
  refine ⟨fun hnorm g K hK ↦ ?_, ?_⟩
  · have hmem := hnorm (e g) (subgroupEquiv e K) ⟨K, hK, rfl⟩
    rw [← map_conjAct_smul] at hmem
    obtain ⟨K', hK', heq⟩ := hmem
    exact (subgroupEquiv e).injective heq ▸ hK'
  · rintro hnorm h _ ⟨K, hK, rfl⟩
    exact ⟨_, hnorm (e.symm h) K hK, by rw [map_conjAct_smul, e.apply_symm_apply]⟩

private def subgroupSetEquiv (e : G ≃* H) : Set (Subgroup G) ≃ Set (Subgroup H) where
  toFun 𝒞 := (subgroupEquiv e) '' 𝒞
  invFun 𝒟 := (subgroupEquiv e).symm '' 𝒟
  left_inv 𝒞 := by ext K; simp [Equiv.image_symm_eq_preimage]
  right_inv 𝒟 := by ext L; simp [Equiv.image_symm_eq_preimage]

/-- Group isomorphisms preserve the subgroup covering number $\sigma(G)$. -/
theorem subgroupCoveringNumber_eq (e : G ≃* H) :
    Group.subgroupCoveringNumber G = Group.subgroupCoveringNumber H := by
  rw [Group.subgroupCoveringNumber, Group.subgroupCoveringNumber]
  exact Equiv.iInf_congr (subgroupSetEquiv e) fun 𝒞 ↦
    iInf_congr_Prop (map_isSubgroupCover_iff e) fun _ ↦ (subgroupEquiv e).injective.encard_image 𝒞

/-- Group isomorphisms preserve the irredundant subgroup cover count $\beta(G)$. -/
theorem irredundantSubgroupCoverCount_eq (e : G ≃* H) :
    Group.irredundantSubgroupCoverCount G = Group.irredundantSubgroupCoverCount H :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨subgroupSetEquiv e x.val,
      (map_isIrredundantSubgroupCover_iff e).mpr x.property⟩
      invFun := fun y ↦ ⟨(subgroupSetEquiv e).symm y.val, by
        have hEy : (subgroupEquiv e) '' ((subgroupSetEquiv e).symm y.val) = y.val :=
          (subgroupSetEquiv e).apply_symm_apply y.val
        exact (map_isIrredundantSubgroupCover_iff e).mp (hEy.symm ▸ y.property)⟩
      left_inv := fun x ↦ Subtype.ext ((subgroupSetEquiv e).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((subgroupSetEquiv e).apply_symm_apply y.val) }

/-- Group isomorphisms preserve the normal irredundant subgroup cover count $\beta_N(G)$. -/
theorem normalIrredundantSubgroupCoverCount_eq (e : G ≃* H) :
    Group.normalIrredundantSubgroupCoverCount G = Group.normalIrredundantSubgroupCoverCount H :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨subgroupSetEquiv e x.val,
        (map_isIrredundantSubgroupCover_iff e).mpr x.property.1,
        (map_isNormalSubgroupCover_iff e).mpr x.property.2⟩
      invFun := fun y ↦ ⟨(subgroupSetEquiv e).symm y.val, by
        have hEy : (subgroupEquiv e) '' ((subgroupSetEquiv e).symm y.val) = y.val :=
          (subgroupSetEquiv e).apply_symm_apply y.val
        exact ⟨(map_isIrredundantSubgroupCover_iff e).mp (hEy.symm ▸ y.property.1),
          (map_isNormalSubgroupCover_iff e).mp (hEy.symm ▸ y.property.2)⟩⟩
      left_inv := fun x ↦ Subtype.ext ((subgroupSetEquiv e).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((subgroupSetEquiv e).apply_symm_apply y.val) }

end Transport

end PaperLib.MulEquiv

/-! ### 3. Maximal Cyclic Subgroups and Combinatorial Cover Parameterization -/

namespace PaperLib.Group

open _root_.Group (IsMaximalCyclicSubgroup isMaximalCyclicSubgroup_iff
  isMaximalCyclicSubgroup_map_iff exists_isMaximalCyclicSubgroup_le)

section MaximalCyclicCover

variable {G : Type*} [Group G]

/-- Conjugating a maximal cyclic subgroup yields a maximal cyclic subgroup. -/
theorem IsMaximalCyclicSubgroup.conjAct_smul {C : Subgroup G} (hC : IsMaximalCyclicSubgroup C)
    (g : G) : IsMaximalCyclicSubgroup (ConjAct.toConjAct g • C) :=
  (isMaximalCyclicSubgroup_map_iff (MulAut.conj g)).mpr hC

/-- In a noncyclic group, every cyclic maximal proper subgroup (`IsCoatom`) is maximal cyclic. -/
theorem isMaximalCyclicSubgroup_of_isCoatom (hG : ¬ IsCyclic G) {C : Subgroup G}
    (hcyc : IsCyclic C) (hcoat : IsCoatom C) : IsMaximalCyclicSubgroup C :=
  isMaximalCyclicSubgroup_iff.mpr ⟨hcyc, fun _ hK hle ↦ (hcoat.le_iff.mp hle).elim
    (fun htop ↦ (hG ((Subgroup.topEquiv (G := G)).symm.isCyclic.mpr (htop ▸ hK))).elim) Eq.symm⟩

/-- In a finite group, every cyclic subgroup `Subgroup.zpowers g` is contained in a maximal cyclic
subgroup. -/
theorem exists_isMaximalCyclicSubgroup_zpowers_le [Finite G] (g : G) :
    ∃ C : Subgroup G, IsMaximalCyclicSubgroup C ∧ Subgroup.zpowers g ≤ C :=
  exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers g)

variable (G) in
/-- The set $\mathcal{C}_{\mathrm{mc}}(G)$ of all maximal cyclic subgroups of `G`. -/
@[expose] def maximalCyclicCover : Set (Subgroup G) := {C : Subgroup G | IsMaximalCyclicSubgroup C}

variable (G) in
theorem maximalCyclicCover_def :
    maximalCyclicCover G = {C : Subgroup G | IsMaximalCyclicSubgroup C} := rfl

@[simp, grind =]
theorem mem_maximalCyclicCover_iff {C : Subgroup G} :
    C ∈ maximalCyclicCover G ↔ IsMaximalCyclicSubgroup C := Iff.rfl

/-- The set of maximal cyclic subgroups is always conjugation-invariant. -/
theorem isNormalSubgroupCover_maximalCyclicCover :
    IsNormalSubgroupCover (maximalCyclicCover G) :=
  fun g _ hC ↦ IsMaximalCyclicSubgroup.conjAct_smul hC g

private lemma exists_zpowers_eq_of_isCyclic {K : Subgroup G} (hK : IsCyclic K) :
    ∃ x : G, Subgroup.zpowers x = K := by
  obtain ⟨⟨x, hx⟩⟩ := hK
  refine ⟨x.val, le_antisymm (Subgroup.zpowers_le.mpr x.property) fun y hy ↦ ?_⟩
  obtain ⟨n, hn⟩ := hx ⟨y, hy⟩; exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩

/-- Every cyclic maximal proper subgroup (`IsCoatom`) belongs to every irredundant cover. -/
theorem mem_of_isIrredundantSubgroupCover_of_isCoatom {C : Subgroup G} (hcyc : IsCyclic C)
    (hcoat : IsCoatom C) {𝒞 : Set (Subgroup G)} (h𝒞 : IsIrredundantSubgroupCover 𝒞) : C ∈ 𝒞 := by
  obtain ⟨x, rfl⟩ := exists_zpowers_eq_of_isCyclic hcyc
  obtain ⟨K, hK, hxK⟩ := h𝒞.isSubgroupCover.2 x
  exact (hcoat.le_iff.mp (Subgroup.zpowers_le.mpr hxK)).elim
    (fun htop ↦ ((h𝒞.isSubgroupCover.1 ⊤ (htop ▸ hK)).ne rfl).elim) (· ▸ hK)

/-- For a finite noncyclic group `G`, `maximalCyclicCover G` is an irredundant subgroup cover. -/
theorem isIrredundantSubgroupCover_maximalCyclicCover [Finite G] (hG : ¬ IsCyclic G) :
    IsIrredundantSubgroupCover (maximalCyclicCover G) := by
  rw [isIrredundantSubgroupCover_iff_exists_mem_notMem]
  refine ⟨⟨fun C hC ↦ lt_top_iff_ne_top.mpr fun htop ↦ hG ?_, fun g ↦ ?_⟩, fun C hC ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hC.isCyclic
    exact ⟨⟨x, fun y ↦ Subgroup.mem_zpowers_iff.mp ((htop ▸ hx) ▸ Subgroup.mem_top y)⟩⟩
  · obtain ⟨C, hC, hle⟩ := exists_isMaximalCyclicSubgroup_zpowers_le g
    exact ⟨C, hC, hle (Subgroup.mem_zpowers g)⟩
  · obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hC.isCyclic
    refine ⟨x, hx ▸ Subgroup.mem_zpowers x, fun K hK hKC hxK ↦ hKC ?_⟩
    exact (hC.eq_of_le hK.isCyclic (hx ▸ Subgroup.zpowers_le.mpr hxK)).symm

variable (G) in
/-- The set $\mathcal{N}(G)$ of noncyclic proper subgroups of `G` that contain at least one maximal
cyclic subgroup of `G`. -/
@[expose] def noncyclicCoverCandidates : Set (Subgroup G) :=
  {H : Subgroup G | H < ⊤ ∧ ¬ IsCyclic H ∧ ∃ C, IsMaximalCyclicSubgroup C ∧ C ≤ H}

variable (G) in
theorem noncyclicCoverCandidates_def :
    noncyclicCoverCandidates G =
      {H : Subgroup G | H < ⊤ ∧ ¬ IsCyclic H ∧ ∃ C, IsMaximalCyclicSubgroup C ∧ C ≤ H} := rfl

@[grind =]
theorem mem_noncyclicCoverCandidates_iff {H : Subgroup G} :
    H ∈ noncyclicCoverCandidates G ↔
      H < ⊤ ∧ ¬ IsCyclic H ∧ ∃ C, IsMaximalCyclicSubgroup C ∧ C ≤ H :=
  Iff.rfl

/-- Canonical subgroup collection $\Phi_{\mathrm{mc}}(\mathcal{S})$ associated to a set `𝒮` of
subgroups by adjoining all maximal cyclic subgroups not contained in any member of `𝒮`. -/
@[expose] def coverOfNoncyclicSet (𝒮 : Set (Subgroup G)) : Set (Subgroup G) :=
  𝒮 ∪ {C : Subgroup G | IsMaximalCyclicSubgroup C ∧ ∀ H ∈ 𝒮, ¬ C ≤ H}

theorem coverOfNoncyclicSet_def (𝒮 : Set (Subgroup G)) :
    coverOfNoncyclicSet 𝒮 =
      𝒮 ∪ {C : Subgroup G | IsMaximalCyclicSubgroup C ∧ ∀ H ∈ 𝒮, ¬ C ≤ H} := rfl

@[grind =]
theorem mem_coverOfNoncyclicSet_iff {𝒮 : Set (Subgroup G)} {K : Subgroup G} :
    K ∈ coverOfNoncyclicSet 𝒮 ↔ K ∈ 𝒮 ∨ IsMaximalCyclicSubgroup K ∧ ∀ H ∈ 𝒮, ¬ K ≤ H := Iff.rfl

@[simp]
theorem coverOfNoncyclicSet_empty :
    coverOfNoncyclicSet (∅ : Set (Subgroup G)) = maximalCyclicCover G := by
  ext; simp [coverOfNoncyclicSet, maximalCyclicCover]

private lemma isIrredundant_coverOfNoncyclicSet_of_sep [Finite G] (hG : ¬ IsCyclic G)
    {𝒯 : Set (Subgroup G)} (hprop : ∀ H ∈ 𝒯, H < ⊤)
    (hsep : ∀ H ∈ 𝒯, ∃ C : Subgroup G,
      IsMaximalCyclicSubgroup C ∧ C ≤ H ∧ ∀ H' ∈ 𝒯, H' ≠ H → ¬ C ≤ H') :
    IsIrredundantSubgroupCover (coverOfNoncyclicSet 𝒯) := by
  have hmc := isIrredundantSubgroupCover_maximalCyclicCover hG
  refine isIrredundantSubgroupCover_iff_exists_mem_notMem.mpr
    ⟨⟨fun K hK ↦ hK.elim (hprop K) fun h ↦ hmc.isSubgroupCover.1 K h.1, fun g ↦ ?_⟩, ?_⟩
  · obtain ⟨C, hC, hgC⟩ := hmc.isSubgroupCover.2 g
    by_cases hex : ∃ H ∈ 𝒯, C ≤ H
    · obtain ⟨H, hH, hCH⟩ := hex; exact ⟨H, Or.inl hH, hCH hgC⟩
    · push Not at hex; exact ⟨C, Or.inr ⟨hC, hex⟩, hgC⟩
  · rintro K (hK | ⟨hK, hnot⟩)
    · obtain ⟨C, hC, hCK, hCnot⟩ := hsep K hK
      obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hC.isCyclic
      refine ⟨x, hCK (hx ▸ Subgroup.mem_zpowers x), ?_⟩
      rintro L (hL | ⟨hL, hLnot⟩) hLK hxL
      · exact hCnot L hL hLK (hx ▸ Subgroup.zpowers_le.mpr hxL)
      · exact hLnot K hK ((hC.eq_of_le hL.isCyclic (hx ▸ Subgroup.zpowers_le.mpr hxL)) ▸ hCK)
    · obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hK.isCyclic
      refine ⟨x, hx ▸ Subgroup.mem_zpowers x, ?_⟩
      rintro L (hL | ⟨hL, _⟩) hLK hxL
      · exact hnot L hL (hx ▸ Subgroup.zpowers_le.mpr hxL)
      · exact hLK (hK.eq_of_le hL.isCyclic (hx ▸ Subgroup.zpowers_le.mpr hxL)).symm

private lemma isIrredundantSubgroupCover_singleton_union [Finite G] (hG : ¬ IsCyclic G)
    {H : Subgroup G} (hHlt : H < ⊤) {C₀ : Subgroup G} (hC₀ : IsMaximalCyclicSubgroup C₀)
    (hC₀H : C₀ ≤ H) :
    IsIrredundantSubgroupCover (coverOfNoncyclicSet {H}) :=
  isIrredundant_coverOfNoncyclicSet_of_sep hG (by rintro _ rfl; exact hHlt)
    (by rintro _ rfl; exact ⟨C₀, hC₀, hC₀H, by rintro _ rfl hne; exact (hne rfl).elim⟩)

/-- For a finite noncyclic group `G`, a subgroup `H` belongs to some irredundant subgroup cover of
`G` iff `H < ⊤` and `H` contains a maximal cyclic subgroup of `G`. -/
theorem exists_isIrredundantSubgroupCover_mem_iff [Finite G] (hG : ¬ IsCyclic G)
    {H : Subgroup G} :
    (∃ 𝒞 : Set (Subgroup G), IsIrredundantSubgroupCover 𝒞 ∧ H ∈ 𝒞) ↔
      H < ⊤ ∧ ∃ C : Subgroup G, IsMaximalCyclicSubgroup C ∧ C ≤ H := by
  refine ⟨fun ⟨𝒞, h𝒞, hH⟩ ↦ ⟨h𝒞.isSubgroupCover.1 H hH, ?_⟩,
    fun ⟨hHlt, C, hC, hCH⟩ ↦ ⟨_, isIrredundantSubgroupCover_singleton_union hG hHlt hC hCH,
      Or.inl rfl⟩⟩
  by_contra! hno
  let 𝒞₀ : Set (Subgroup G) := {K ∈ 𝒞 | ∃ C, IsMaximalCyclicSubgroup C ∧ C ≤ K}
  have hcov₀ : IsSubgroupCover 𝒞₀ := ⟨fun K hK ↦ h𝒞.isSubgroupCover.1 K hK.1, fun g ↦ by
    obtain ⟨C, hC, hgC⟩ := exists_isMaximalCyclicSubgroup_zpowers_le g
    obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hC.isCyclic
    obtain ⟨K, hK, hxK⟩ := h𝒞.isSubgroupCover.2 x
    have hCK : C ≤ K := hx ▸ Subgroup.zpowers_le.mpr hxK
    exact ⟨K, ⟨hK, C, hC, hCK⟩, hCK (hgC (Subgroup.mem_zpowers g))⟩⟩
  have hH₀ : H ∈ 𝒞₀ := ((isIrredundantSubgroupCover_iff.mp h𝒞).2 𝒞₀ hcov₀ fun _ h ↦ h.1) ▸ hH
  obtain ⟨C, hC, hCH⟩ := hH₀.2
  exact hno C hC hCH

/-- Every irredundant subgroup cover `𝒞` of a finite noncyclic group `G` has noncyclic part
contained in `noncyclicCoverCandidates G`. -/
theorem noncyclic_subset_noncyclicCoverCandidates [Finite G] (hG : ¬ IsCyclic G)
    {𝒞 : Set (Subgroup G)} (h𝒞 : IsIrredundantSubgroupCover 𝒞) :
    {H ∈ 𝒞 | ¬ IsCyclic H} ⊆ noncyclicCoverCandidates G := fun H ⟨hH, hncyc⟩ ↦ by
  obtain ⟨hHlt, C, hC, hCH⟩ := (exists_isIrredundantSubgroupCover_mem_iff hG).mp ⟨𝒞, h𝒞, hH⟩
  exact ⟨hHlt, hncyc, C, hC, hCH⟩

/-- Every irredundant subgroup cover `𝒞` of a finite noncyclic group `G` equals
`coverOfNoncyclicSet {H ∈ 𝒞 | ¬ IsCyclic H}`. -/
theorem eq_coverOfNoncyclicSet_of_isIrredundantSubgroupCover [Finite G] (hG : ¬ IsCyclic G)
    {𝒞 : Set (Subgroup G)} (h𝒞 : IsIrredundantSubgroupCover 𝒞) :
    𝒞 = coverOfNoncyclicSet {H ∈ 𝒞 | ¬ IsCyclic H} := by
  ext K
  simp only [mem_coverOfNoncyclicSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun hK ↦ ?_, ?_⟩
  · by_cases hcyc : IsCyclic K
    · obtain ⟨_, C, hC, hCK⟩ := (exists_isIrredundantSubgroupCover_mem_iff hG).mp ⟨𝒞, h𝒞, hK⟩
      obtain rfl : C = K := hC.eq_of_le hcyc hCK
      refine Or.inr ⟨hC, fun H ⟨hH, hHnc⟩ hCH ↦ ?_⟩
      obtain ⟨g, hgC, hgnot⟩ := (isIrredundantSubgroupCover_iff_exists_mem_notMem.mp h𝒞).2 C hK
      exact hgnot H hH (fun heq ↦ hHnc (heq ▸ hcyc)) (hCH hgC)
    · exact Or.inl ⟨hK, hcyc⟩
  · rintro (⟨hK, _⟩ | ⟨hK, hnot⟩)
    · exact hK
    · obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hK.isCyclic
      obtain ⟨L, hL, hxL⟩ := h𝒞.isSubgroupCover.2 x
      have hKL : K ≤ L := hx ▸ Subgroup.zpowers_le.mpr hxL
      by_cases hLcyc : IsCyclic L
      · exact (hK.eq_of_le hLcyc hKL) ▸ hL
      · exact (hnot L ⟨hL, hLcyc⟩ hKL).elim

private lemma noncyclic_of_coverOfNoncyclicSet {𝒮 : Set (Subgroup G)}
    (h𝒮 : 𝒮 ⊆ noncyclicCoverCandidates G) :
    {H : Subgroup G | H ∈ coverOfNoncyclicSet 𝒮 ∧ ¬ IsCyclic H} = 𝒮 := by
  ext H; simp only [Set.mem_ofPred_eq, mem_coverOfNoncyclicSet_iff]
  exact ⟨fun ⟨h, hncyc⟩ ↦ h.elim id fun h' ↦ (hncyc h'.1.isCyclic).elim,
    fun hH ↦ ⟨Or.inl hH, (h𝒮 hH).2.1⟩⟩

/-- Upper bound $\beta(G) \le 2^{|\mathcal{N}(G)|}$ for a finite noncyclic group `G`. -/
theorem irredundantSubgroupCoverCount_le_two_pow [Finite G] (hG : ¬ IsCyclic G) :
    irredundantSubgroupCoverCount G ≤ 2 ^ Nat.card (noncyclicCoverCandidates G) := by
  classical
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Fintype (noncyclicCoverCandidates G) := Fintype.ofFinite _
  let f : {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} →
      Set (noncyclicCoverCandidates G) := fun x ↦ {H : noncyclicCoverCandidates G | H.val ∈ x.val}
  have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    rw [eq_coverOfNoncyclicSet_of_isIrredundantSubgroupCover hG x.property,
      eq_coverOfNoncyclicSet_of_isIrredundantSubgroupCover hG y.property]
    congr 1; ext H; refine ⟨fun ⟨hHx, hnc⟩ ↦ ?_, fun ⟨hHy, hnc⟩ ↦ ?_⟩
    · have hmem : (⟨H, noncyclic_subset_noncyclicCoverCandidates hG x.property ⟨hHx, hnc⟩⟩ :
          noncyclicCoverCandidates G) ∈ f x := hHx
      rw [hxy] at hmem; exact ⟨hmem, hnc⟩
    · have hmem : (⟨H, noncyclic_subset_noncyclicCoverCandidates hG y.property ⟨hHy, hnc⟩⟩ :
          noncyclicCoverCandidates G) ∈ f y := hHy
      rw [← hxy] at hmem; exact ⟨hmem, hnc⟩
  exact (Nat.card_le_card_of_injective f hf).trans_eq
    (by simp [Nat.card_eq_fintype_card, Fintype.card_set])

private def singleCandidateCover [Finite G] (hG : ¬ IsCyclic G) :
    Option (noncyclicCoverCandidates G) → {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞}
  | none => ⟨coverOfNoncyclicSet ∅, by simpa using isIrredundantSubgroupCover_maximalCyclicCover hG⟩
  | some H => ⟨coverOfNoncyclicSet {H.val}, by
      obtain ⟨hHlt, _, C, hC, hCH⟩ := H.property
      exact isIrredundantSubgroupCover_singleton_union hG hHlt hC hCH⟩

private lemma singleCandidateCover_injective [Finite G] (hG : ¬ IsCyclic G) :
    Function.Injective (singleCandidateCover hG) := by
  rintro (_ | H₁) (_ | H₂) heq
  · rfl
  · have hnc := congrArg (fun x ↦ {K : Subgroup G | K ∈ x.val ∧ ¬ IsCyclic K}) heq
    rw [singleCandidateCover, singleCandidateCover,
      noncyclic_of_coverOfNoncyclicSet (Set.empty_subset _),
      noncyclic_of_coverOfNoncyclicSet (Set.singleton_subset_iff.mpr H₂.property)] at hnc
    exact ((Set.singleton_nonempty H₂.val).ne_empty hnc.symm).elim
  · have hnc := congrArg (fun x ↦ {K : Subgroup G | K ∈ x.val ∧ ¬ IsCyclic K}) heq
    rw [singleCandidateCover, singleCandidateCover,
      noncyclic_of_coverOfNoncyclicSet (Set.singleton_subset_iff.mpr H₁.property),
      noncyclic_of_coverOfNoncyclicSet (Set.empty_subset _)] at hnc
    exact ((Set.singleton_nonempty H₁.val).ne_empty hnc).elim
  · have hnc := congrArg (fun x ↦ {K : Subgroup G | K ∈ x.val ∧ ¬ IsCyclic K}) heq
    rw [singleCandidateCover, singleCandidateCover,
      noncyclic_of_coverOfNoncyclicSet (Set.singleton_subset_iff.mpr H₁.property),
      noncyclic_of_coverOfNoncyclicSet (Set.singleton_subset_iff.mpr H₂.property)] at hnc
    exact congrArg some (Subtype.ext (Set.singleton_eq_singleton_iff.mp hnc))

/-- Lower bound $|\mathcal{N}(G)| + 1 \le \beta(G)$ for a finite noncyclic group `G`. -/
theorem card_noncyclicCoverCandidates_add_one_le [Finite G] (hG : ¬ IsCyclic G) :
    Nat.card (noncyclicCoverCandidates G) + 1 ≤ irredundantSubgroupCoverCount G := by
  classical
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Fintype {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
  have : Fintype (noncyclicCoverCandidates G) := Fintype.ofFinite _
  exact (by simp [Nat.card_eq_fintype_card] :
      Nat.card (noncyclicCoverCandidates G) + 1 = Nat.card (Option (noncyclicCoverCandidates G)))
    ▸ Nat.card_le_card_of_injective _ (singleCandidateCover_injective hG)

private lemma isIrredundant_pair_of_isIrredundant_coverOfNoncyclicSet [Finite G]
    (hG : ¬ IsCyclic G) {𝒮 : Set (Subgroup G)} (h𝒮 : 𝒮 ⊆ noncyclicCoverCandidates G)
    (hirr : IsIrredundantSubgroupCover (coverOfNoncyclicSet 𝒮))
    {H₁ H₂ : Subgroup G} (hH₁ : H₁ ∈ 𝒮) (hH₂ : H₂ ∈ 𝒮) (hne : H₁ ≠ H₂) :
    IsIrredundantSubgroupCover (coverOfNoncyclicSet {H₁, H₂}) := by
  obtain ⟨_, hsep⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp hirr
  have hexC : ∀ {A B : Subgroup G}, A ∈ 𝒮 → B ∈ 𝒮 → A ≠ B →
      ∃ C : Subgroup G, IsMaximalCyclicSubgroup C ∧ C ≤ A ∧ ¬ C ≤ B := fun {A B} hA hB hAB ↦ by
    obtain ⟨g, _, hgnot⟩ := hsep A (Or.inl hA)
    obtain ⟨C, hC, hgC⟩ := exists_isMaximalCyclicSubgroup_zpowers_le g
    have hexH : ∃ H ∈ 𝒮, C ≤ H := by
      by_contra! hall
      exact hgnot C (Or.inr ⟨hC, hall⟩) (fun heq ↦ (h𝒮 hA).2.1 (heq ▸ hC.isCyclic))
        (hgC (Subgroup.mem_zpowers g))
    obtain ⟨H, hH, hCH⟩ := hexH
    have rflH : H = A := by
      by_contra hne'; exact hgnot H (Or.inl hH) hne' (hCH (hgC (Subgroup.mem_zpowers g)))
    subst rflH
    exact ⟨C, hC, hCH, fun hCB ↦ hgnot B (Or.inl hB) hAB.symm (hCB (hgC (Subgroup.mem_zpowers g)))⟩
  refine isIrredundant_coverOfNoncyclicSet_of_sep hG
    (fun K hK ↦ (Set.mem_insert_iff.mp hK).elim (fun h ↦ h ▸ (h𝒮 hH₁).1)
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ (h𝒮 hH₂).1) ?_
  rintro K (rfl | hK)
  · obtain ⟨C₁, hC₁, h11, h12⟩ := hexC hH₁ hH₂ hne
    refine ⟨C₁, hC₁, h11, fun L hL hLK ↦ ?_⟩
    exact (Set.mem_insert_iff.mp hL).elim (fun h ↦ (hLK h).elim)
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ h12
  · rw [Set.mem_singleton_iff.mp hK]
    obtain ⟨C₂, hC₂, h22, h21⟩ := hexC hH₂ hH₁ hne.symm
    refine ⟨C₂, hC₂, h22, fun L hL hLK ↦ ?_⟩
    exact (Set.mem_insert_iff.mp hL).elim (fun h ↦ h ▸ h21)
      fun h ↦ (hLK (Set.mem_singleton_iff.mp h)).elim

/-- For a finite noncyclic group `G`, $\beta(G) = |\mathcal{N}(G)| + 1$ holds iff no distinct pair
`H₁, H₂ ∈ noncyclicCoverCandidates G` produces an irredundant `coverOfNoncyclicSet {H₁, H₂}`. -/
theorem irredundantSubgroupCoverCount_eq_add_one_iff [Finite G] (hG : ¬ IsCyclic G) :
    irredundantSubgroupCoverCount G = Nat.card (noncyclicCoverCandidates G) + 1 ↔
      ∀ H₁ ∈ noncyclicCoverCandidates G, ∀ H₂ ∈ noncyclicCoverCandidates G, H₁ ≠ H₂ →
        ¬ IsIrredundantSubgroupCover (coverOfNoncyclicSet {H₁, H₂}) := by
  classical
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Fintype {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
  have : Fintype (noncyclicCoverCandidates G) := Fintype.ofFinite _
  have hg_inj := singleCandidateCover_injective hG
  refine ⟨fun hcard H₁ hH₁ H₂ hH₂ hne hirr ↦ ?_, fun hnopair ↦ ?_⟩
  · have hsurj : Function.Surjective (singleCandidateCover hG) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg_inj,
        by simpa [irredundantSubgroupCoverCount, Nat.card_eq_fintype_card] using hcard.symm⟩).2
    have hsub : ({H₁, H₂} : Set (Subgroup G)) ⊆ noncyclicCoverCandidates G := fun K hK ↦
      (Set.mem_insert_iff.mp hK).elim (· ▸ hH₁) fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hH₂
    obtain ⟨_ | H₀, ho⟩ := hsurj ⟨coverOfNoncyclicSet {H₁, H₂}, hirr⟩
    · have hnc := congrArg (fun x ↦ {K : Subgroup G | K ∈ x.val ∧ ¬ IsCyclic K}) ho
      rw [singleCandidateCover, noncyclic_of_coverOfNoncyclicSet (Set.empty_subset _),
        noncyclic_of_coverOfNoncyclicSet hsub] at hnc
      exact (hnc.symm ▸ Set.mem_insert H₁ _ : H₁ ∈ (∅ : Set (Subgroup G)))
    · have hnc := congrArg (fun x ↦ {K : Subgroup G | K ∈ x.val ∧ ¬ IsCyclic K}) ho
      rw [singleCandidateCover,
        noncyclic_of_coverOfNoncyclicSet (Set.singleton_subset_iff.mpr H₀.property),
        noncyclic_of_coverOfNoncyclicSet hsub] at hnc
      exact hne ((Set.mem_singleton_iff.mp (hnc ▸ Set.mem_insert H₁ _)).trans
        (Set.mem_singleton_iff.mp (hnc ▸ Set.mem_insert_of_mem H₁ rfl)).symm)
  · have hsurj : Function.Surjective (singleCandidateCover hG) := fun ⟨𝒞, h𝒞⟩ ↦ by
      let 𝒮 := {K : Subgroup G | K ∈ 𝒞 ∧ ¬ IsCyclic K}
      have h𝒮 := noncyclic_subset_noncyclicCoverCandidates hG h𝒞
      have h𝒞eq : 𝒞 = coverOfNoncyclicSet 𝒮 :=
        eq_coverOfNoncyclicSet_of_isIrredundantSubgroupCover hG h𝒞
      by_cases hemp : 𝒮 = ∅
      · exact ⟨none, Subtype.ext (hemp ▸ h𝒞eq).symm⟩
      · obtain ⟨H₁, hH₁⟩ := Set.ne_empty_iff_nonempty.mp hemp
        by_cases hsing : 𝒮 = {H₁}
        · exact ⟨some ⟨H₁, h𝒮 hH₁⟩, Subtype.ext (hsing ▸ h𝒞eq).symm⟩
        · have hex2 : ∃ H₂ ∈ 𝒮, H₂ ≠ H₁ := by
            by_contra! hall
            exact hsing (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
              (Set.singleton_subset_iff.mpr hH₁))
          obtain ⟨H₂, hH₂, hne⟩ := hex2
          exact (hnopair H₁ (h𝒮 hH₁) H₂ (h𝒮 hH₂) hne.symm
            (isIrredundant_pair_of_isIrredundant_coverOfNoncyclicSet hG h𝒮 (h𝒞eq ▸ h𝒞)
              hH₁ hH₂ hne.symm)).elim
    simpa [irredundantSubgroupCoverCount, Nat.card_eq_fintype_card] using
      (Fintype.card_of_bijective ⟨hg_inj, hsurj⟩).symm

/-- For a finite group `G`, $\beta(G) = 2$ holds iff `G` is noncyclic and
`Nat.card (noncyclicCoverCandidates G) = 1`. -/
theorem irredundantSubgroupCoverCount_eq_two_iff [Finite G] :
    irredundantSubgroupCoverCount G = 2 ↔
      ¬ IsCyclic G ∧ Nat.card (noncyclicCoverCandidates G) = 1 := by
  refine ⟨fun h2 ↦ ?_, fun ⟨hG, h1⟩ ↦ ?_⟩
  · have hG : ¬ IsCyclic G := fun hcyc ↦ by
      rw [irredundantSubgroupCoverCount_eq_zero_iff.mpr hcyc] at h2; omega
    have hlo := card_noncyclicCoverCandidates_add_one_le hG
    have hhi := irredundantSubgroupCoverCount_le_two_pow hG
    rw [h2] at hlo hhi
    refine ⟨hG, ?_⟩
    by_contra hne
    have h0 : Nat.card (noncyclicCoverCandidates G) = 0 := by omega
    rw [h0] at hhi; omega
  · have hlo := card_noncyclicCoverCandidates_add_one_le hG
    have hhi := irredundantSubgroupCoverCount_le_two_pow hG
    rw [h1] at hlo hhi; omega

/-- When $\beta(G) = 2$, the unique `H ∈ noncyclicCoverCandidates G` is characteristic (hence
normal), is a maximal proper subgroup of prime index, and `G` possesses a cyclic maximal proper
subgroup not contained in `H`. -/
theorem characteristic_of_irredundantSubgroupCoverCount_eq_two [Finite G]
    (hβ : irredundantSubgroupCoverCount G = 2) :
    ∃! H : Subgroup G, H ∈ noncyclicCoverCandidates G ∧
      H.Characteristic ∧ H.Normal ∧ IsCoatom H ∧ H.index.Prime ∧
      ∃ C : Subgroup G, IsCyclic C ∧ IsCoatom C ∧ ¬ C ≤ H := by
  obtain ⟨hG, hcard1⟩ := irredundantSubgroupCoverCount_eq_two_iff.mp hβ
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  obtain ⟨⟨H, hH⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp hcard1
  have huniq_mem : ∀ K ∈ noncyclicCoverCandidates G, K = H :=
    fun K hK ↦ congrArg Subtype.val (huniq ⟨K, hK⟩)
  have hchar : H.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦ by
    obtain ⟨hHlt, hHnc, C, hC, hCH⟩ := hH
    refine huniq_mem _ ⟨lt_top_iff_ne_top.mpr fun htop ↦ hHlt.ne (top_unique fun g _ ↦ ?_),
      fun hcyc ↦ hHnc ((ϕ.subgroupMap H).isCyclic.mpr hcyc),
      C.map ϕ.toMonoidHom, (isMaximalCyclicSubgroup_map_iff ϕ).mpr hC, Subgroup.map_mono hCH⟩
    obtain ⟨x, hx, hxe⟩ := (htop ▸ Subgroup.mem_top (ϕ g) : ϕ g ∈ H.map ϕ.toMonoidHom)
    exact ϕ.injective hxe ▸ hx
  have hnorm : H.Normal := @Subgroup.normal_of_characteristic _ _ H hchar
  have hcoat : IsCoatom H := ⟨hH.1.ne, fun K hHK ↦ by
    by_contra hKtop
    obtain ⟨C, hC, hCH⟩ := hH.2.2
    exact hHK.ne' (huniq_mem K ⟨lt_top_iff_ne_top.mpr hKtop,
      fun _ ↦ hH.2.1 (Subgroup.isCyclic_of_le hHK.le), C, hC, hCH.trans hHK.le⟩)⟩
  have hexC : ∃ C : Subgroup G, IsCyclic C ∧ IsCoatom C ∧ ¬ C ≤ H := by
    obtain ⟨g, _, hgH⟩ := Set.not_subset.mp fun hle ↦ hH.1.ne (top_unique hle)
    obtain ⟨C, hC, hgC⟩ := exists_isMaximalCyclicSubgroup_zpowers_le g
    have hnotCH : ¬ C ≤ H := fun hCH ↦ hgH (hCH (hgC (Subgroup.mem_zpowers g)))
    have hClt : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hG <| by
      obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hC.isCyclic
      exact ⟨⟨x, fun y ↦ Subgroup.mem_zpowers_iff.mp ((htop ▸ hx) ▸ Subgroup.mem_top y)⟩⟩
    exact ⟨C, hC.isCyclic, ⟨hClt.ne, fun K hCK ↦ by
      by_contra hKtop
      exact hnotCH ((huniq_mem K ⟨lt_top_iff_ne_top.mpr hKtop,
        fun hKcyc ↦ hCK.ne (hC.eq_of_le hKcyc hCK.le), C, hC, hCK.le⟩) ▸ hCK.le)⟩, hnotCH⟩
  have hprime : H.index.Prime := by
    have : Fintype G := Fintype.ofFinite G
    have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    have hgt1 : 1 < H.index := by
      have := Subgroup.index_pos (H := H)
      have : H.index ≠ 1 := fun h1 ↦ hH.1.ne (Subgroup.index_eq_one.mp h1)
      omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : H.index ≠ 1)
    by_cases heq : H.index = p
    · exact heq ▸ hp
    · exfalso
      have hcardQ : Nat.card (G ⧸ H) = H.index := H.index_eq_card.symm
      have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp (hcardQ ▸ hgt1)
      obtain ⟨q, hq1⟩ := exists_ne (1 : G ⧸ H)
      have htopQ : ∀ u : G ⧸ H, u ≠ 1 → Subgroup.zpowers u = ⊤ := fun u hu1 ↦ by
        by_contra hne_top
        let L : Subgroup G := (Subgroup.zpowers u).comap (QuotientGroup.mk' H)
        have hHL : H < L := lt_of_le_of_ne
          (fun x hx ↦ by simp [L, (QuotientGroup.eq_one_iff x).mpr hx]) fun heqL ↦ by
            obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H u
            exact hu1 ((QuotientGroup.eq_one_iff y).mpr (heqL ▸ Subgroup.mem_zpowers _))
        refine hne_top (top_unique fun v _ ↦ ?_)
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H v
        exact (hcoat.2 L hHL ▸ Subgroup.mem_top y : y ∈ L)
      have hord : orderOf q = H.index := by
        rw [← Nat.card_zpowers, htopQ q hq1]; simpa using hcardQ
      have hplt : p < H.index := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (Ne.symm heq)
      have hqp_ne1 : q ^ p ≠ 1 := fun h1 ↦
        not_le_of_gt hplt (hord ▸ orderOf_le_of_pow_eq_one hp.pos h1)
      have hord_qp : orderOf (q ^ p) = H.index := by
        rw [← Nat.card_zpowers, htopQ (q ^ p) hqp_ne1]; simpa using hcardQ
      rw [orderOf_pow' q hp.ne_zero, hord, Nat.gcd_eq_right hdvd] at hord_qp
      exact (ne_of_lt (Nat.div_lt_self (by omega) hp.one_lt)) hord_qp
  exact ⟨H, ⟨hH, hchar, hnorm, hcoat, hprime, hexC⟩, fun K hK ↦ huniq_mem K hK.1⟩

/-- Whenever $\beta(G) \le 2$ for a finite group `G`, every irredundant subgroup cover of `G` is
normal, so $\beta_N(G) = \beta(G)$. -/
theorem normalIrredundantSubgroupCoverCount_eq_of_le_two [Finite G]
    (hβ : irredundantSubgroupCoverCount G ≤ 2) :
    normalIrredundantSubgroupCoverCount G = irredundantSubgroupCoverCount G := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have hle := normalIrredundantSubgroupCoverCount_le (G := G)
  interval_cases hval : irredundantSubgroupCoverCount G
  · omega
  · have hG : ¬ IsCyclic G := fun hcyc ↦ by
      rw [irredundantSubgroupCoverCount_eq_zero_iff.mpr hcyc] at hval; omega
    have : Nonempty {𝒞 : Set (Subgroup G) |
        IsIrredundantSubgroupCover 𝒞 ∧ IsNormalSubgroupCover 𝒞} :=
      ⟨⟨maximalCyclicCover G, isIrredundantSubgroupCover_maximalCyclicCover hG,
        isNormalSubgroupCover_maximalCyclicCover⟩⟩
    have : Finite {𝒞 : Set (Subgroup G) |
        IsIrredundantSubgroupCover 𝒞 ∧ IsNormalSubgroupCover 𝒞} := Set.toFinite _
    have hpos : 1 ≤ normalIrredundantSubgroupCoverCount G := Nat.card_pos
    omega
  · obtain ⟨hG, hcard1⟩ := irredundantSubgroupCoverCount_eq_two_iff.mp hval
    obtain ⟨H, ⟨hH, _, hnorm, _, _, _⟩, _⟩ :=
      characteristic_of_irredundantSubgroupCoverCount_eq_two hval
    obtain ⟨⟨H', _⟩, huniq'⟩ := Nat.card_eq_one_iff_exists.mp hcard1
    have hHH' : H = H' := congrArg Subtype.val (huniq' ⟨H, hH⟩)
    have huniq_cand : ∀ K ∈ noncyclicCoverCandidates G, K = H :=
      fun K hK ↦ (congrArg Subtype.val (huniq' ⟨K, hK⟩)).trans hHH'.symm
    suffices hall : ∀ 𝒞 : Set (Subgroup G), IsIrredundantSubgroupCover 𝒞 →
        IsNormalSubgroupCover 𝒞 from
      (Nat.card_congr (Equiv.subtypeEquivRight fun 𝒞 ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall 𝒞 h⟩⟩)).trans hval
    intro 𝒞 h𝒞 g K hK
    have hsub := noncyclic_subset_noncyclicCoverCandidates hG h𝒞
    rw [eq_coverOfNoncyclicSet_of_isIrredundantSubgroupCover hG h𝒞] at hK ⊢
    rcases hK with ⟨hK𝒞, hKnc⟩ | ⟨hKmc, hKnot⟩
    · obtain rfl : K = H := huniq_cand K (hsub ⟨hK𝒞, hKnc⟩)
      rw [hnorm.conjAct (ConjAct.toConjAct g)]; exact Or.inl ⟨hK𝒞, hKnc⟩
    · refine Or.inr ⟨IsMaximalCyclicSubgroup.conjAct_smul hKmc g, fun L ⟨hL𝒞, hLnc⟩ hle ↦ ?_⟩
      obtain rfl : L = H := huniq_cand L (hsub ⟨hL𝒞, hLnc⟩)
      have hle' := (Subgroup.pointwise_smul_subset_iff (a := ConjAct.toConjAct g)).mp hle
      exact hKnot L ⟨hL𝒞, hLnc⟩ (by rwa [hnorm.conjAct (ConjAct.toConjAct g)⁻¹] at hle')

end MaximalCyclicCover

end PaperLib.Group

/-! ### 4. Cyclically Embedded Subgroups, Quotients, and Coprime Products -/

namespace PaperLib.Subgroup

section CyclicallyEmbedded

variable {G : Type*} [Group G]

/-- A subgroup `N ≤ G` is *cyclically embedded* in `G` if `N ⊔ Subgroup.zpowers x` is cyclic for
every `x : G`. -/
@[expose] def IsCyclicallyEmbedded (N : _root_.Subgroup G) : Prop :=
  ∀ x : G, IsCyclic ↥(N ⊔ _root_.Subgroup.zpowers x)

theorem isCyclicallyEmbedded_def (N : _root_.Subgroup G) :
    IsCyclicallyEmbedded N = ∀ x : G, IsCyclic ↥(N ⊔ _root_.Subgroup.zpowers x) :=
  rfl

@[grind =]
theorem isCyclicallyEmbedded_iff {N : _root_.Subgroup G} :
    IsCyclicallyEmbedded N ↔ ∀ x : G, IsCyclic ↥(N ⊔ _root_.Subgroup.zpowers x) :=
  Iff.rfl

/-- Every cyclically embedded subgroup of `G` is cyclic. -/
theorem IsCyclicallyEmbedded.isCyclic {N : _root_.Subgroup G} (hN : IsCyclicallyEmbedded N) :
    IsCyclic N := by
  have h1 := hN 1
  rw [_root_.Subgroup.zpowers_one_eq_bot, sup_bot_eq] at h1
  exact h1

/-- Every cyclically embedded subgroup of `G` is central (`N ≤ Subgroup.center G`). -/
theorem IsCyclicallyEmbedded.le_center {N : _root_.Subgroup G} (hN : IsCyclicallyEmbedded N) :
    N ≤ _root_.Subgroup.center G := by
  intro n hn
  rw [_root_.Subgroup.mem_center_iff]
  intro g
  obtain ⟨⟨z, hz⟩⟩ := hN g
  obtain ⟨i, hi⟩ := hz ⟨g, _root_.Subgroup.mem_sup_right (_root_.Subgroup.mem_zpowers g)⟩
  obtain ⟨j, hj⟩ := hz ⟨n, _root_.Subgroup.mem_sup_left hn⟩
  have hgi : (z.val : G) ^ i = g := congrArg Subtype.val hi
  have hnj : (z.val : G) ^ j = n := congrArg Subtype.val hj
  rw [← hgi, ← hnj, ← zpow_add, add_comm, zpow_add]

end CyclicallyEmbedded

end PaperLib.Subgroup

namespace PaperLib.Group

open _root_.Group (IsMaximalCyclicSubgroup isMaximalCyclicSubgroup_iff
  isMaximalCyclicSubgroup_map_iff exists_isMaximalCyclicSubgroup_le)

section QuotientAndProduct

private lemma comap_mk_isIrredundantSubgroupCover_iff {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {𝒞 : Set (Subgroup (G ⧸ N))} :
    IsIrredundantSubgroupCover ((Subgroup.comap (QuotientGroup.mk' N)) '' 𝒞) ↔
      IsIrredundantSubgroupCover 𝒞 := by
  have hcov_iff : ∀ 𝒟 : Set (Subgroup (G ⧸ N)),
      IsSubgroupCover ((Subgroup.comap (QuotientGroup.mk' N)) '' 𝒟) ↔ IsSubgroupCover 𝒟 := by
    intro 𝒟
    constructor
    · rintro ⟨hproper, hcov⟩
      refine ⟨fun K hK ↦ lt_top_iff_ne_top.mpr fun htop ↦
        (hproper _ ⟨K, hK, rfl⟩).ne (htop ▸ Subgroup.comap_top _), fun q ↦ ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨_, ⟨K, hK, rfl⟩, hg⟩ := hcov g
      exact ⟨K, hK, hg⟩
    · rintro ⟨hproper, hcov⟩
      refine ⟨?_, fun g ↦ ?_⟩
      · rintro _ ⟨K, hK, rfl⟩
        refine lt_top_iff_ne_top.mpr fun htop ↦ (hproper K hK).ne (top_unique fun q _ ↦ ?_)
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact (htop ▸ Subgroup.mem_top g : g ∈ K.comap (QuotientGroup.mk' N))
      · obtain ⟨K, hK, hg⟩ := hcov (QuotientGroup.mk' N g)
        exact ⟨K.comap (QuotientGroup.mk' N), ⟨K, hK, rfl⟩, hg⟩
  have hcomap_inj : Function.Injective (Subgroup.comap (QuotientGroup.mk' N)) :=
    Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  simp only [isIrredundantSubgroupCover_iff]
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ⟨(hcov_iff 𝒞).mp hcov, fun 𝒞' hcov' hsub ↦
      Set.image_injective.mpr hcomap_inj (hmin _ ((hcov_iff 𝒞').mpr hcov') (Set.image_mono hsub))⟩,
    fun ⟨hcov, hmin⟩ ↦ ⟨(hcov_iff 𝒞).mpr hcov, fun 𝒟 hcov' hsub ↦ ?_⟩⟩
  let 𝒞' : Set (Subgroup (G ⧸ N)) := {K | K.comap (QuotientGroup.mk' N) ∈ 𝒟}
  have himg : (Subgroup.comap (QuotientGroup.mk' N)) '' 𝒞' = 𝒟 := by
    ext L; refine ⟨by rintro ⟨K, hK, rfl⟩; exact hK, fun hL ↦ ?_⟩
    obtain ⟨K, _, rfl⟩ := hsub hL; exact ⟨K, hL, rfl⟩
  have hsub' : 𝒞' ⊆ 𝒞 := fun K hK ↦ by
    obtain ⟨K', hK', heq⟩ := hsub hK; exact hcomap_inj heq ▸ hK'
  rw [← himg, ← hmin 𝒞' ((hcov_iff 𝒞').mp (himg ▸ hcov')) hsub']

/-- For any finite group `G` and normal subgroup `N ⊴ G`, $\beta(G / N) \le \beta(G)$. -/
theorem irredundantSubgroupCoverCount_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    irredundantSubgroupCoverCount (G ⧸ N) ≤ irredundantSubgroupCoverCount G := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Finite {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := Set.toFinite _
  have hcomap_inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  exact Nat.card_le_card_of_injective
    (fun x ↦ ⟨(Subgroup.comap (QuotientGroup.mk' N)) '' x.val,
      (comap_mk_isIrredundantSubgroupCover_iff N).mpr x.property⟩) fun x y hxy ↦
    Subtype.ext (Set.image_injective.mpr hcomap_inj (congrArg Subtype.val hxy))

/-- For a finite noncyclic group `G` and normal subgroup `N ⊴ G`,
$\beta(G) = \beta(G / N)$ holds if and only if `N` is cyclically embedded in `G`. -/
theorem irredundantSubgroupCoverCount_eq_quotient_iff {G : Type*} [Group G] [Finite G]
    (hG : ¬ IsCyclic G) (N : Subgroup G) [N.Normal] :
    irredundantSubgroupCoverCount G = irredundantSubgroupCoverCount (G ⧸ N) ↔
      PaperLib.Subgroup.IsCyclicallyEmbedded N := by
  classical
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Finite (Subgroup (G ⧸ N)) := finite_subgroup_of_finite
  have : Fintype {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
  have : Fintype {𝒞 : Set (Subgroup (G ⧸ N)) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
  have hcomap_inj := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  let pull : {𝒞 : Set (Subgroup (G ⧸ N)) | IsIrredundantSubgroupCover 𝒞} →
      {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞} := fun x ↦
    ⟨(Subgroup.comap (QuotientGroup.mk' N)) '' x.val,
      (comap_mk_isIrredundantSubgroupCover_iff N).mpr x.property⟩
  have hpull_inj : Function.Injective pull := fun x y hxy ↦
    Subtype.ext (Set.image_injective.mpr hcomap_inj (congrArg Subtype.val hxy))
  refine ⟨fun hcard x ↦ ?_, fun hce ↦ ?_⟩
  · have hsurj : Function.Surjective pull :=
      ((Fintype.bijective_iff_injective_and_card pull).mpr ⟨hpull_inj,
        by simpa [irredundantSubgroupCoverCount, Nat.card_eq_fintype_card] using hcard.symm⟩).2
    obtain ⟨y, hy⟩ := hsurj ⟨maximalCyclicCover G, isIrredundantSubgroupCover_maximalCyclicCover hG⟩
    obtain ⟨C, hC, hxC⟩ := exists_isMaximalCyclicSubgroup_zpowers_le x
    have hval : (Subgroup.comap (QuotientGroup.mk' N)) '' y.val = maximalCyclicCover G :=
      congrArg Subtype.val hy
    obtain ⟨K, _, rfl⟩ := hval.symm ▸ mem_maximalCyclicCover_iff.mpr hC
    have hNC : N ≤ K.comap (QuotientGroup.mk' N) := fun n hn ↦ by
      simp [(QuotientGroup.eq_one_iff n).mpr hn]
    have : IsCyclic ↥(K.comap (QuotientGroup.mk' N)) := hC.isCyclic
    exact Subgroup.isCyclic_of_le (sup_le hNC hxC)
  · have hN_le_mc : ∀ C : Subgroup G, IsMaximalCyclicSubgroup C → N ≤ C := fun C hC ↦ by
      obtain ⟨x, hx⟩ := exists_zpowers_eq_of_isCyclic hC.isCyclic
      exact (hC.eq_of_le (hce x) (hx ▸ le_sup_right)) ▸ le_sup_left
    have hsurj : Function.Surjective pull := fun ⟨𝒞, h𝒞⟩ ↦ by
      let 𝒞Q : Set (Subgroup (G ⧸ N)) := (Subgroup.map (QuotientGroup.mk' N)) '' 𝒞
      have himg : (Subgroup.comap (QuotientGroup.mk' N)) '' 𝒞Q = 𝒞 := by
        ext K; simp only [𝒞Q, Set.mem_image, exists_exists_and_eq_and]
        refine ⟨?_, fun hK ↦ ?_⟩
        · rintro ⟨L, hL, rfl⟩
          obtain ⟨_, C, hC, hCL⟩ := (exists_isIrredundantSubgroupCover_mem_iff hG).mp ⟨𝒞, h𝒞, hL⟩
          rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
            sup_of_le_left ((hN_le_mc C hC).trans hCL)]
        · obtain ⟨_, C, hC, hCK⟩ := (exists_isIrredundantSubgroupCover_mem_iff hG).mp ⟨𝒞, h𝒞, hK⟩
          exact ⟨K, hK, by rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
            sup_of_le_left ((hN_le_mc C hC).trans hCK)]⟩
      exact ⟨⟨𝒞Q, (comap_mk_isIrredundantSubgroupCover_iff N).mp (himg ▸ h𝒞)⟩, Subtype.ext himg⟩
    simpa [irredundantSubgroupCoverCount, Nat.card_eq_fintype_card] using
      (Fintype.card_of_bijective ⟨hpull_inj, hsurj⟩).symm

private lemma isCyclic_prod_of_coprime {A B : Type*} [Group A] [Finite A] [IsCyclic A]
    [Group B] [Finite B] [IsCyclic B] (hcop : (Nat.card A).Coprime (Nat.card B)) :
    IsCyclic (A × B) := by
  have : Fintype A := Fintype.ofFinite A; have : Fintype B := Fintype.ofFinite B
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := B)
  have hordA : orderOf a = Nat.card A := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers a = ⊤ from top_unique fun x _ ↦ ha x]; simp
  have hordB : orderOf b = Nat.card B := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers b = ⊤ from top_unique fun y _ ↦ hb y]; simp
  have hcard : Nat.card (Subgroup.zpowers (a, b)) = Nat.card (A × B) := by
    rw [Nat.card_zpowers, Prod.orderOf, hordA, hordB, hcop.lcm_eq_mul, Nat.card_prod]
  have htopAB : Subgroup.zpowers (a, b) = ⊤ := SetLike.coe_injective <|
    Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Set.subset_univ _)
      (by simpa [Nat.card_eq_fintype_card] using hcard.ge)
  exact ⟨⟨(a, b), fun p ↦ Subgroup.mem_zpowers_iff.mp (htopAB ▸ Subgroup.mem_top p)⟩⟩

/-- Coprime cyclic factor invariance: for finite groups `G` and `H` with `H` cyclic and
`(Nat.card G).Coprime (Nat.card H)`, $\beta(G \times H) = \beta(G)$. -/
theorem irredundantSubgroupCoverCount_prod_of_isCyclic {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] [IsCyclic H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    irredundantSubgroupCoverCount (G × H) = irredundantSubgroupCoverCount G := by
  by_cases hG : IsCyclic G
  · have : IsCyclic (G × H) := isCyclic_prod_of_coprime hcop
    rw [irredundantSubgroupCoverCount_eq_zero_iff.mpr this,
      irredundantSubgroupCoverCount_eq_zero_iff.mpr hG]
  · have hGH : ¬ IsCyclic (G × H) := fun _ ↦
      hG (isCyclic_of_surjective (MonoidHom.fst G H) Prod.fst_surjective)
    let N : Subgroup (G × H) := (⊥ : Subgroup G).prod (⊤ : Subgroup H)
    have : N.Normal := ⟨by
      rintro ⟨a, b⟩ hab ⟨x, y⟩
      simp only [N, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top, and_true] at hab ⊢
      simp [hab]⟩
    have hce : PaperLib.Subgroup.IsCyclicallyEmbedded N := fun ⟨x, y⟩ ↦ by
      let L : Subgroup (G × H) := (Subgroup.zpowers x).prod (⊤ : Subgroup H)
      have hle : N ⊔ Subgroup.zpowers (x, y) ≤ L := sup_le
        (fun ⟨a, _⟩ hab ↦ ⟨(Subgroup.mem_bot.mp hab.1) ▸ one_mem _, trivial⟩)
        (Subgroup.zpowers_le.mpr ⟨Subgroup.mem_zpowers x, trivial⟩)
      have hcopL : (Nat.card ↥(Subgroup.zpowers x)).Coprime (Nat.card ↥(⊤ : Subgroup H)) := by
        rw [show Nat.card ↥(⊤ : Subgroup H) = Nat.card H by simp]
        exact hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card _)
      have : IsCyclic ↥(⊤ : Subgroup H) := Subgroup.topEquiv.isCyclic.mpr inferInstance
      have : IsCyclic ↥L := (Subgroup.prodEquiv _ _).isCyclic.mpr (isCyclic_prod_of_coprime hcopL)
      exact Subgroup.isCyclic_of_le hle
    have eQ : (G × H) ⧸ N ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq (by ext ⟨a, b⟩; simp [N])).trans
        (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H) Prod.fst_surjective)
    exact ((irredundantSubgroupCoverCount_eq_quotient_iff hGH N).mpr hce).trans
      (PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq eQ)

/-- For a finite noncyclic group `G` and `n : ℕ` coprime to `Nat.card G`,
$\beta(G \times \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})) = \beta(G)$. -/
theorem irredundantSubgroupCoverCount_prod_zmod {G : Type*} [Group G] [Finite G]
    (hG : ¬ IsCyclic G) {n : ℕ} (hcop : (Nat.card G).Coprime n) :
    irredundantSubgroupCoverCount (G × Multiplicative (ZMod n)) =
      irredundantSubgroupCoverCount G := by
  have hn : n ≠ 0 := by
    rintro rfl; rw [Nat.coprime_zero_right] at hcop
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcop.le
    exact hG isCyclic_of_subsingleton
  have : NeZero n := ⟨hn⟩
  have : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  have : IsCyclic (Multiplicative (ZMod n)) := ⟨⟨Multiplicative.ofAdd 1, fun x ↦
    ⟨(Multiplicative.toAdd x).val, by
      change Multiplicative.ofAdd 1 ^ ((Multiplicative.toAdd x).val : ℤ) = x
      rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩⟩⟩
  have hcardZ : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [← hcardZ] at hcop
  exact irredundantSubgroupCoverCount_prod_of_isCyclic hcop

private lemma map_fst_prod {H K : Type*} [Group H] [Group K] (A : Subgroup H) (B : Subgroup K) :
    (A.prod B).map (MonoidHom.fst H K) = A := by
  ext a; exact ⟨by rintro ⟨⟨_, _⟩, ⟨ha, _⟩, rfl⟩; exact ha, fun ha ↦ ⟨(a, 1), ⟨ha, one_mem B⟩, rfl⟩⟩

private lemma map_snd_prod {H K : Type*} [Group H] [Group K] (A : Subgroup H) (B : Subgroup K) :
    (A.prod B).map (MonoidHom.snd H K) = B := by
  ext b; exact ⟨by rintro ⟨⟨_, _⟩, ⟨_, hb⟩, rfl⟩; exact hb, fun hb ↦ ⟨(1, b), ⟨one_mem A, hb⟩, rfl⟩⟩

private lemma prod_lt_top_left {H K : Type*} [Group H] [Group K] {A : Subgroup H} (hA : A < ⊤)
    (B : Subgroup K) : A.prod B < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hA.ne <| (map_fst_prod A B).symm.trans
    (htop ▸ Subgroup.map_top_of_surjective (MonoidHom.fst H K) Prod.fst_surjective)

private lemma prod_lt_top_right {H K : Type*} [Group H] [Group K] (A : Subgroup H) {B : Subgroup K}
    (hB : B < ⊤) : A.prod B < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hB.ne <| (map_snd_prod A B).symm.trans
    (htop ▸ Subgroup.map_top_of_surjective (MonoidHom.snd H K) Prod.snd_surjective)

private def unmixedProdCover {H K : Type*} [Group H] [Group K] :
    ({𝒞 : Set (Subgroup H) | IsIrredundantSubgroupCover 𝒞} ⊕
      {𝒞 : Set (Subgroup K) | IsIrredundantSubgroupCover 𝒞}) ⊕
      ({𝒞 : Set (Subgroup H) | IsIrredundantSubgroupCover 𝒞} ×
        {𝒞 : Set (Subgroup K) | IsIrredundantSubgroupCover 𝒞}) →
      {𝒟 : Set (Subgroup (H × K)) | IsIrredundantSubgroupCover 𝒟}
  | Sum.inl (Sum.inl x) => ⟨(fun A : Subgroup H ↦ A.prod ⊤) '' x.val, by
      obtain ⟨⟨hprop, hcov⟩, hsep⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp x.property
      refine isIrredundantSubgroupCover_iff_exists_mem_notMem.mpr ⟨⟨?_, fun ⟨h, _⟩ ↦ ?_⟩, ?_⟩
      · rintro _ ⟨A, hA, rfl⟩; exact prod_lt_top_left (hprop A hA) ⊤
      · obtain ⟨A, hA, hhA⟩ := hcov h; exact ⟨A.prod ⊤, ⟨A, hA, rfl⟩, hhA, trivial⟩
      · rintro _ ⟨A, hA, rfl⟩; obtain ⟨h, hhA, hnot⟩ := hsep A hA
        refine ⟨(h, 1), ⟨hhA, trivial⟩, ?_⟩
        rintro _ ⟨A', hA', rfl⟩ hne ⟨hhA', _⟩
        exact hnot A' hA' (fun heq ↦ hne (heq ▸ rfl)) hhA'⟩
  | Sum.inl (Sum.inr y) => ⟨(fun B : Subgroup K ↦ (⊤ : Subgroup H).prod B) '' y.val, by
      obtain ⟨⟨hprop, hcov⟩, hsep⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp y.property
      refine isIrredundantSubgroupCover_iff_exists_mem_notMem.mpr ⟨⟨?_, fun ⟨_, k⟩ ↦ ?_⟩, ?_⟩
      · rintro _ ⟨B, hB, rfl⟩; exact prod_lt_top_right ⊤ (hprop B hB)
      · obtain ⟨B, hB, hkB⟩ := hcov k; exact ⟨(⊤ : Subgroup H).prod B, ⟨B, hB, rfl⟩, trivial, hkB⟩
      · rintro _ ⟨B, hB, rfl⟩; obtain ⟨k, hkB, hnot⟩ := hsep B hB
        refine ⟨(1, k), ⟨trivial, hkB⟩, ?_⟩
        rintro _ ⟨B', hB', rfl⟩ hne ⟨_, hkB'⟩
        exact hnot B' hB' (fun heq ↦ hne (heq ▸ rfl)) hkB'⟩
  | Sum.inr ⟨x, y⟩ => ⟨{L | ∃ A ∈ x.val, ∃ B ∈ y.val, L = A.prod B}, by
      obtain ⟨⟨hpH, hcH⟩, hsH⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp x.property
      obtain ⟨⟨_, hcK⟩, hsK⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp y.property
      refine isIrredundantSubgroupCover_iff_exists_mem_notMem.mpr ⟨⟨?_, fun ⟨h, k⟩ ↦ ?_⟩, ?_⟩
      · rintro _ ⟨A, hA, B, _, rfl⟩; exact prod_lt_top_left (hpH A hA) B
      · obtain ⟨A, hA, hhA⟩ := hcH h; obtain ⟨B, hB, hkB⟩ := hcK k
        exact ⟨A.prod B, ⟨A, hA, B, hB, rfl⟩, hhA, hkB⟩
      · rintro _ ⟨A, hA, B, hB, rfl⟩
        obtain ⟨h, hhA, hnH⟩ := hsH A hA; obtain ⟨k, hkB, hnK⟩ := hsK B hB
        refine ⟨(h, k), ⟨hhA, hkB⟩, ?_⟩
        rintro _ ⟨A', hA', B', hB', rfl⟩ hne ⟨hhA', hkB'⟩
        by_cases hAA : A' = A
        · exact hnK B' hB' (fun hBB ↦ hne (by rw [hAA, hBB])) hkB'
        · exact hnH A' hA' hAA hhA'⟩

private lemma irredundantCover_nonempty {G : Type*} [Group G]
    (z : {𝒞 : Set (Subgroup G) | IsIrredundantSubgroupCover 𝒞}) : z.val.Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun he ↦ not_isSubgroupCover_empty (he ▸ z.property.isSubgroupCover)

private lemma unmixedProdCover_injective {H K : Type*} [Group H] [Group K] :
    Function.Injective (unmixedProdCover (H := H) (K := K)) := by
  have hfst_inr : ∀ (u : {𝒞 : Set (Subgroup H) | IsIrredundantSubgroupCover 𝒞})
      (v : {𝒞 : Set (Subgroup K) | IsIrredundantSubgroupCover 𝒞}),
      (Subgroup.map (MonoidHom.fst H K)) '' (unmixedProdCover (Sum.inr (u, v))).val = u.val := by
    intro u v; obtain ⟨B, hB⟩ := irredundantCover_nonempty v; ext A
    simp only [unmixedProdCover, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨_, ⟨A', hA', B', _, rfl⟩, rfl⟩; simpa [map_fst_prod] using hA',
      fun hA ↦ ⟨A.prod B, ⟨A, hA, B, hB, rfl⟩, map_fst_prod A B⟩⟩
  have hsnd_inr : ∀ (u : {𝒞 : Set (Subgroup H) | IsIrredundantSubgroupCover 𝒞})
      (v : {𝒞 : Set (Subgroup K) | IsIrredundantSubgroupCover 𝒞}),
      (Subgroup.map (MonoidHom.snd H K)) '' (unmixedProdCover (Sum.inr (u, v))).val = v.val := by
    intro u v; obtain ⟨A, hA⟩ := irredundantCover_nonempty u; ext B
    simp only [unmixedProdCover, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨_, ⟨A', _, B', hB', rfl⟩, rfl⟩; simpa [map_snd_prod] using hB',
      fun hB ↦ ⟨A.prod B, ⟨A, hA, B, hB, rfl⟩, map_snd_prod A B⟩⟩
  have hbad1 : ∀ x y, unmixedProdCover (Sum.inl (Sum.inl x)) ≠
      unmixedProdCover (H := H) (K := K) (Sum.inl (Sum.inr y)) := fun x y h ↦ by
    obtain ⟨A, hA⟩ := irredundantCover_nonempty x
    obtain ⟨B, _, heq⟩ : A.prod ⊤ ∈ (unmixedProdCover (Sum.inl (Sum.inr y))).val :=
      congrArg Subtype.val h ▸ ⟨A, hA, rfl⟩
    have := congrArg (Subgroup.map (MonoidHom.fst H K)) heq
    rw [map_fst_prod, map_fst_prod] at this; exact (x.property.isSubgroupCover.1 A hA).ne this.symm
  have hbad2 : ∀ x u v, unmixedProdCover (Sum.inl (Sum.inl x)) ≠
      unmixedProdCover (H := H) (K := K) (Sum.inr (u, v)) := fun x u v h ↦ by
    obtain ⟨A, hA⟩ := irredundantCover_nonempty x
    obtain ⟨_, _, B, hB, heq⟩ : A.prod ⊤ ∈ (unmixedProdCover (Sum.inr (u, v))).val :=
      congrArg Subtype.val h ▸ ⟨A, hA, rfl⟩
    have := congrArg (Subgroup.map (MonoidHom.snd H K)) heq
    rw [map_snd_prod, map_snd_prod] at this; exact (v.property.isSubgroupCover.1 B hB).ne this.symm
  have hbad3 : ∀ y v u, unmixedProdCover (Sum.inl (Sum.inr y)) ≠
      unmixedProdCover (H := H) (K := K) (Sum.inr (u, v)) := fun y v u h ↦ by
    obtain ⟨B, hB⟩ := irredundantCover_nonempty y
    obtain ⟨A, hA, _, _, heq⟩ : (⊤ : Subgroup H).prod B ∈ (unmixedProdCover (Sum.inr (u, v))).val :=
      congrArg Subtype.val h ▸ ⟨B, hB, rfl⟩
    have := congrArg (Subgroup.map (MonoidHom.fst H K)) heq
    rw [map_fst_prod, map_fst_prod] at this; exact (u.property.isSubgroupCover.1 A hA).ne this.symm
  rintro ((x₁ | y₁) | ⟨x₁, y₁⟩) ((x₂ | y₂) | ⟨x₂, y₂⟩) heq
  · congr 2; apply Subtype.ext
    simpa [unmixedProdCover, Set.image_image, map_fst_prod] using
      congrArg (fun z ↦ (Subgroup.map (MonoidHom.fst H K)) '' z.val) heq
  · exact (hbad1 x₁ y₂ heq).elim
  · exact (hbad2 x₁ x₂ y₂ heq).elim
  · exact (hbad1 x₂ y₁ heq.symm).elim
  · congr 2; apply Subtype.ext
    simpa [unmixedProdCover, Set.image_image, map_snd_prod] using
      congrArg (fun z ↦ (Subgroup.map (MonoidHom.snd H K)) '' z.val) heq
  · exact (hbad3 y₁ y₂ x₂ heq).elim
  · exact (hbad2 x₂ x₁ y₁ heq.symm).elim
  · exact (hbad3 y₂ y₁ x₁ heq.symm).elim
  · exact congrArg Sum.inr (Prod.ext
      (Subtype.ext (by rw [← hfst_inr x₁ y₁, ← hfst_inr x₂ y₂, heq]))
      (Subtype.ext (by rw [← hsnd_inr x₁ y₁, ← hsnd_inr x₂ y₂, heq])))

/-- Universal direct-product lower bound: for any finite groups `H` and `K`,
$\beta(H) + \beta(K) + \beta(H)\beta(K) \le \beta(H \times K)$. -/
theorem irredundantSubgroupCoverCount_prod_le {H K : Type*} [Group H] [Finite H]
    [Group K] [Finite K] :
    irredundantSubgroupCoverCount H + irredundantSubgroupCoverCount K +
        irredundantSubgroupCoverCount H * irredundantSubgroupCoverCount K ≤
      irredundantSubgroupCoverCount (H × K) := by
  classical
  have : Finite (Subgroup H) := finite_subgroup_of_finite
  have : Finite (Subgroup K) := finite_subgroup_of_finite
  have : Finite (Subgroup (H × K)) := finite_subgroup_of_finite
  have : Fintype {𝒞 : Set (Subgroup H) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
  have : Fintype {𝒞 : Set (Subgroup K) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
  have : Fintype {𝒟 : Set (Subgroup (H × K)) | IsIrredundantSubgroupCover 𝒟} := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective (unmixedProdCover (H := H) (K := K))
    unmixedProdCover_injective
  simpa [irredundantSubgroupCoverCount, Nat.card_eq_fintype_card] using hle

/-- For finite coprime groups `H` and `K`, equality
$\beta(H \times K) = \beta(H) + \beta(K) + \beta(H)\beta(K)$ holds if and only if `H` is cyclic or
`K` is cyclic. -/
theorem irredundantSubgroupCoverCount_prod_eq_iff {H K : Type*} [Group H] [Finite H]
    [Group K] [Finite K] (hcop : (Nat.card H).Coprime (Nat.card K)) :
    irredundantSubgroupCoverCount (H × K) =
        irredundantSubgroupCoverCount H + irredundantSubgroupCoverCount K +
          irredundantSubgroupCoverCount H * irredundantSubgroupCoverCount K ↔
      IsCyclic H ∨ IsCyclic K := by
  classical
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra! hnot
    obtain ⟨hH, hK⟩ := hnot
    have : Finite (Subgroup H) := finite_subgroup_of_finite
    have : Finite (Subgroup K) := finite_subgroup_of_finite
    have : Finite (Subgroup (H × K)) := finite_subgroup_of_finite
    have : Fintype {𝒞 : Set (Subgroup H) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
    have : Fintype {𝒞 : Set (Subgroup K) | IsIrredundantSubgroupCover 𝒞} := Fintype.ofFinite _
    have : Fintype {𝒟 : Set (Subgroup (H × K)) | IsIrredundantSubgroupCover 𝒟} := Fintype.ofFinite _
    have hsurj : Function.Surjective (unmixedProdCover (H := H) (K := K)) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨unmixedProdCover_injective, by
        simpa [irredundantSubgroupCoverCount, Nat.card_eq_fintype_card] using heq.symm⟩).2
    have hmcH := isIrredundantSubgroupCover_maximalCyclicCover hH
    have hmcK := isIrredundantSubgroupCover_maximalCyclicCover hK
    obtain ⟨A₁, hA₁, _⟩ := hmcH.isSubgroupCover.2 1
    have hexA₂ : ∃ A₂ ∈ maximalCyclicCover H, A₂ ≠ A₁ := by
      by_contra! hall
      exact not_isSubgroupCover_singleton A₁ ((Set.Subset.antisymm
        (fun A hA ↦ Set.mem_singleton_iff.mpr (hall A hA))
        (Set.singleton_subset_iff.mpr hA₁)) ▸ hmcH.isSubgroupCover)
    obtain ⟨A₂, hA₂, hA₂ne⟩ := hexA₂
    obtain ⟨B₂, hB₂, _⟩ := hmcK.isSubgroupCover.2 1
    let ℳ : Set (Subgroup (H × K)) := {A₁.prod ⊤} ∪
      {L | ∃ A ∈ maximalCyclicCover H, A ≠ A₁ ∧ ∃ B ∈ maximalCyclicCover K, L = A.prod B}
    have hℳ : IsIrredundantSubgroupCover ℳ := by
      obtain ⟨⟨hpH, hcH⟩, hsH⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp hmcH
      obtain ⟨⟨_, hcK⟩, hsK⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp hmcK
      refine isIrredundantSubgroupCover_iff_exists_mem_notMem.mpr ⟨⟨?_, fun ⟨h, k⟩ ↦ ?_⟩, ?_⟩
      · exact fun L hL ↦ hL.elim (fun h ↦ h ▸ prod_lt_top_left (hpH A₁ hA₁) ⊤)
          fun ⟨A, hA, _, B, _, h⟩ ↦ h ▸ prod_lt_top_left (hpH A hA) B
      · by_cases hh1 : h ∈ A₁
        · exact ⟨A₁.prod ⊤, Or.inl rfl, hh1, trivial⟩
        · obtain ⟨A, hA, hhA⟩ := hcH h; obtain ⟨B, hB, hkB⟩ := hcK k
          exact ⟨A.prod B, Or.inr ⟨A, hA, fun he ↦ hh1 (he ▸ hhA), B, hB, rfl⟩, hhA, hkB⟩
      · rintro L (rfl | ⟨A, hA, hAne, B, hB, rfl⟩)
        · obtain ⟨h₁, hh₁, hn₁⟩ := hsH A₁ hA₁
          refine ⟨(h₁, 1), ⟨hh₁, trivial⟩, ?_⟩
          rintro _ (rfl | ⟨A', hA', hA'ne, _, _, rfl⟩) hne ⟨hhA', _⟩
          · exact hne rfl
          · exact hn₁ A' hA' hA'ne hhA'
        · obtain ⟨h, hhA, hnH⟩ := hsH A hA; obtain ⟨k, hkB, hnK⟩ := hsK B hB
          refine ⟨(h, k), ⟨hhA, hkB⟩, ?_⟩
          rintro _ (rfl | ⟨A', hA', _, B', hB', rfl⟩) hne ⟨hhA', hkB'⟩
          · exact hnH A₁ hA₁ hAne.symm hhA'
          · exact if hAA : A' = A then hnK B' hB' (fun hBB ↦ hne (by rw [hAA, hBB])) hkB'
              else hnH A' hA' hAA hhA'
    obtain ⟨(x | y) | ⟨x, y⟩, hs⟩ := hsurj ⟨ℳ, hℳ⟩
    · obtain ⟨A', _, heq2⟩ : A₂.prod B₂ ∈ (unmixedProdCover (Sum.inl (Sum.inl x))).val :=
        hs ▸ Or.inr ⟨A₂, hA₂, hA₂ne, B₂, hB₂, rfl⟩
      have := congrArg (Subgroup.map (MonoidHom.snd H K)) heq2
      rw [map_snd_prod, map_snd_prod] at this; exact (hmcK.isSubgroupCover.1 B₂ hB₂).ne this.symm
    · obtain ⟨B', _, heq1⟩ : A₁.prod ⊤ ∈ (unmixedProdCover (Sum.inl (Sum.inr y))).val :=
        hs ▸ Or.inl rfl
      have := congrArg (Subgroup.map (MonoidHom.fst H K)) heq1
      rw [map_fst_prod, map_fst_prod] at this; exact (hmcH.isSubgroupCover.1 A₁ hA₁).ne this.symm
    · obtain ⟨A', _, B', hB', heq1⟩ : A₁.prod ⊤ ∈ (unmixedProdCover (Sum.inr (x, y))).val :=
        hs ▸ Or.inl rfl
      have := congrArg (Subgroup.map (MonoidHom.snd H K)) heq1
      rw [map_snd_prod,
        map_snd_prod] at this; exact (y.property.isSubgroupCover.1 B' hB').ne this.symm
  · rintro (hH | hK)
    · have : IsCyclic H := hH
      rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq (@_root_.MulEquiv.prodComm H K _ _),
        irredundantSubgroupCoverCount_prod_of_isCyclic hcop.symm,
        irredundantSubgroupCoverCount_eq_zero_iff.mpr hH]; omega
    · have : IsCyclic K := hK
      rw [irredundantSubgroupCoverCount_prod_of_isCyclic hcop,
        irredundantSubgroupCoverCount_eq_zero_iff.mpr hK]; omega

end QuotientAndProduct

/-! ### 5. Concrete Benchmark Cover-Count Witnesses -/

section BenchmarkWitnesses

private lemma irredundantSubgroupCoverCount_eq_one_of_forall_isCyclic {G : Type*} [Group G]
    [Finite G] (hG : ¬ IsCyclic G) (hall : ∀ H : Subgroup G, H < ⊤ → IsCyclic H) :
    irredundantSubgroupCoverCount G = 1 := by
  have hemp : noncyclicCoverCandidates G = ∅ := by
    ext H; simp only [mem_noncyclicCoverCandidates_iff, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hHlt, hnc, _⟩ ↦ hnc (hall H hHlt)
  have hlo := card_noncyclicCoverCandidates_add_one_le hG
  have hhi := irredundantSubgroupCoverCount_le_two_pow hG
  have hcard0 : Nat.card (noncyclicCoverCandidates G) = 0 := by simp [hemp]
  rw [hcard0] at hlo hhi; omega

/-- The cyclic group $\mathbb{Z}/6\mathbb{Z}$ has `0` irredundant subgroup covers. -/
theorem irredundantSubgroupCoverCount_multiplicative_zmod_six :
    irredundantSubgroupCoverCount (Multiplicative (ZMod 6)) = 0 := by
  have : Finite (Multiplicative (ZMod 6)) := Finite.of_equiv (ZMod 6) Multiplicative.ofAdd
  refine irredundantSubgroupCoverCount_eq_zero_iff.mpr ⟨⟨Multiplicative.ofAdd 1, fun x ↦
    ⟨(Multiplicative.toAdd x).val, ?_⟩⟩⟩
  change Multiplicative.ofAdd 1 ^ ((Multiplicative.toAdd x).val : ℤ) = x
  rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma isCyclic_of_lt_top_of_card_le_six {G : Type*} [Group G] [Finite G]
    (h6 : Nat.card G ≤ 6) {H : Subgroup G} (hHlt : H < ⊤) : IsCyclic H := by
  have hdvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have hlt : Nat.card H < Nat.card G := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd)
    fun heq ↦ hHlt.ne (Subgroup.eq_top_of_card_eq H heq)
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra! hlt2
    interval_cases k
    · have : 0 < Nat.card G := Nat.card_pos; omega
    · simp only [mul_one] at hk; omega
  have h2 : Nat.card H * 2 ≤ Nat.card H * k := Nat.mul_le_mul_left _ hk2
  have hle3 : Nat.card H ≤ 3 := by omega
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases hn : Nat.card H
  · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hn.le
    exact isCyclic_of_subsingleton
  · have : Fact (Nat.Prime (Nat.card H)) := ⟨hn.symm ▸ Nat.prime_two⟩
    exact isCyclic_of_prime_card rfl
  · have : Fact (Nat.Prime (Nat.card H)) := ⟨hn.symm ▸ Nat.prime_three⟩
    exact isCyclic_of_prime_card rfl

/-- The Klein four-group $(\mathbb{Z}/2\mathbb{Z})^2$ has `1` irredundant subgroup cover. -/
theorem irredundantSubgroupCoverCount_multiplicative_zmod_two_prod :
    irredundantSubgroupCoverCount (Multiplicative (ZMod 2 × ZMod 2)) = 1 := by
  let V := Multiplicative (ZMod 2 × ZMod 2)
  have : Finite V := Finite.of_equiv (ZMod 2 × ZMod 2) Multiplicative.ofAdd
  have hcardV : Nat.card V = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have h2z : ∀ z : ZMod 2 × ZMod 2, z + z = 0 := by decide
  have hncyc : ¬ IsCyclic V := by
    rintro ⟨⟨g, hg⟩⟩
    have hsq : g ^ 2 = 1 := by
      rw [sq]; exact Multiplicative.toAdd.injective (h2z (Multiplicative.toAdd g))
    have hle : Nat.card (Subgroup.zpowers g) ≤ 2 := by
      rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one (by decide) hsq
    have htop : Subgroup.zpowers g = ⊤ := top_unique fun x _ ↦ hg x
    rw [htop, Subgroup.card_top, hcardV] at hle; omega
  exact irredundantSubgroupCoverCount_eq_one_of_forall_isCyclic hncyc fun _ ↦
    isCyclic_of_lt_top_of_card_le_six (hcardV ▸ by decide)

/-- The dihedral group $D_6$ (`DihedralGroup 3`) has `1` irredundant subgroup cover. -/
theorem irredundantSubgroupCoverCount_dihedralGroup_three :
    irredundantSubgroupCoverCount (DihedralGroup 3) = 1 := by
  have hcardD : Nat.card (DihedralGroup 3) = 6 := by simp [DihedralGroup.card]
  have hncyc : ¬ IsCyclic (DihedralGroup 3) := by
    rintro ⟨⟨g, hg⟩⟩
    obtain ⟨i, hi⟩ := hg (DihedralGroup.sr 0); obtain ⟨j, hj⟩ := hg (DihedralGroup.r 1)
    have hcomm : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 =
        DihedralGroup.r 1 * DihedralGroup.sr 0 := by
      rw [← hi, ← hj, ← zpow_add, add_comm, zpow_add]
    revert hcomm; decide
  exact irredundantSubgroupCoverCount_eq_one_of_forall_isCyclic hncyc fun _ ↦
    isCyclic_of_lt_top_of_card_le_six hcardD.le

end BenchmarkWitnesses

end PaperLib.Group
