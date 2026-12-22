module

public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Power Graph Complements, the Cycle of a Group, and Generalized Quaternion Non-Isolated Vertices

For a group `G`, this module studies the complements `(Group.powerGraph G)ᶜ` and
`(Group.enhancedPowerGraph G)ᶜ`, their induced subgraphs on non-isolated vertices, the cycle
`Group.cyc G` (O'Bryant–Patrick–Smithline–Wepsic, 1992), $p$-group graph coincidence, and the
non-isolated complement structure of generalized quaternion groups `QuaternionGroup (2 ^ k)`:

1. **The cycle and maximal cyclic subgroups**: `Group.cyc G`, power/inverse closure,
   `Group.enhancedPowerGraph_adj_iff_isCyclic_closure`, `MulEquiv.mem_cyc_map_iff`,
   `Group.maximalCyclicSubgroups G`, `Group.maximalCyclicSubgroupsContaining S`, and finite-group
   characterizations `Group.ncard_maximalCyclicSubgroups_eq_one_iff_isCyclic`,
   `Group.mem_cyc_iff_forall_isMaximalCyclicSubgroup`, and `Group.cyc_eq_univ_iff_isCyclic`.
2. **Non-isolated power graph complement**: `Group.IsNonIsolatedInPowerGraphCompl`,
   `Group.nonIsolatedPowerGraphCompl G`, `Group.nonIsolatedPowerGraphComplInduceIso G`, functorial
   `MulEquiv` invariance, and finite-group completeness/nonemptiness/nontriviality via cyclic
   $p$-groups.
3. **Non-isolated enhanced power graph complement**:
   `Group.IsNonIsolatedInEnhancedPowerGraphCompl`, `Group.nonIsolatedEnhancedPowerGraphCompl G`,
   `Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc`, induced-subgraph isomorphisms on
   non-isolated vertices and on `(Group.cyc G)ᶜ`, `MulEquiv` invariance, and finite-group
   nonemptiness/nontriviality via non-cyclicity.
4. **$p$-group coincidence and generalized quaternion groups**:
   `enhancedPowerGraph G = powerGraph G` and
   `nonIsolatedEnhancedPowerGraphCompl G ≃g nonIsolatedPowerGraphCompl G` for any $p$-group `G`
   (`p` prime, finite or infinite); on `QuaternionGroup (2 ^ k)` (`1 ≤ k`), element order `4` on
   `xa i`, exact non-isolated characterization `q ≠ 1 ∧ q ≠ a (2 ^ k)`, existence of an order-`4`
   element outside any cyclic subgroup `C ≤ G`, and witnesses on `Multiplicative (ZMod 6)`,
   `QuaternionGroup 2`, and `QuaternionGroup 1`.

## Main declarations

- `Group.cyc`, `Group.mem_cyc_iff`, `Group.one_mem_cyc`, `Group.zpow_mem_cyc`, `Group.pow_mem_cyc`,
  `Group.inv_mem_cyc`, `Group.inv_mem_cyc_iff`, `Group.enhancedPowerGraph_adj_iff_isCyclic_closure`,
  `MulEquiv.mem_cyc_map_iff`, `Group.maximalCyclicSubgroups`,
  `Group.ncard_maximalCyclicSubgroups_eq_one_iff_isCyclic`,
  `Group.maximalCyclicSubgroupsContaining`, `Group.mem_cyc_iff_forall_isMaximalCyclicSubgroup`,
  `Group.cyc_eq_univ_iff_isCyclic`.
- `Group.IsNonIsolatedInPowerGraphCompl`, `Group.nonIsolatedPowerGraphCompl`,
  `Group.nonIsolatedPowerGraphComplInduceIso`, `MulEquiv.nonIsolatedPowerGraphComplIso`,
  `Group.exists_prime_isPGroup_iff_subsingleton_or_isPrimePow`,
  `Group.powerGraph_eq_top_iff_isCyclic_and_exists_isPGroup`,
  `Group.nonempty_nonIsolatedPowerGraphCompl_iff`,
  `Group.nontrivial_nonIsolatedPowerGraphCompl_iff`.
- `Group.IsNonIsolatedInEnhancedPowerGraphCompl`,
  `Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc`,
  `Group.nonIsolatedEnhancedPowerGraphCompl`, `Group.nonIsolatedEnhancedPowerGraphComplInduceIso`,
  `Group.nonIsolatedEnhancedPowerGraphComplCycComplIso`,
  `MulEquiv.nonIsolatedEnhancedPowerGraphComplIso`,
  `Group.nonempty_nonIsolatedEnhancedPowerGraphCompl_iff`,
  `Group.nontrivial_nonIsolatedEnhancedPowerGraphCompl_iff`.
- `Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup`,
  `Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup`,
  `Group.nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup`,
  `Group.ediam_nonIsolatedEnhancedPowerGraphCompl_eq_of_isPGroup`,
  `Group.diam_nonIsolatedEnhancedPowerGraphCompl_eq_of_isPGroup`,
  `QuaternionGroup.orderOf_xa_two_pow`,
  `QuaternionGroup.isNonIsolatedInPowerGraphCompl_two_pow_iff`,
  `QuaternionGroup.exists_orderOf_eq_four_notMem_of_isCyclic`.

## References

* Xuanlong Ma, Alireza Doostabadi, Kaishun Wang, *Notes on the diameter of the complement of the
  power graph of a finite group*, arXiv:2112.13499 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Private Graph-Isomorphism and Complement Helpers -/

section GraphHelpers

private lemma iso_ediam_eq {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (iso : Γ₁ ≃g Γ₂) : Γ₁.ediam = Γ₂.ediam := by
  rw [SimpleGraph.ediam_eq_iSup_iSup_edist, SimpleGraph.ediam_eq_iSup_iSup_edist,
    ← iso.surjective.iSup_comp]
  exact iSup_congr fun u ↦ by
    rw [← iso.surjective.iSup_comp]; exact iSup_congr fun v ↦ (iso.edist_eq u v).symm

private lemma iso_diam_eq {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (iso : Γ₁ ≃g Γ₂) : Γ₁.diam = Γ₂.diam :=
  congr_arg ENat.toNat (iso_ediam_eq iso)

private lemma iso_preconnected_iff {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (iso : Γ₁ ≃g Γ₂) : Γ₁.Preconnected ↔ Γ₂.Preconnected :=
  ⟨fun h u v ↦ by simpa using (h (iso.symm u) (iso.symm v)).map iso.toHom,
   fun h u v ↦ by simpa using (h (iso u) (iso v)).map iso.symm.toHom⟩

private lemma iso_connected_iff {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (iso : Γ₁ ≃g Γ₂) : Γ₁.Connected ↔ Γ₂.Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff, iso_preconnected_iff iso]
  exact and_congr_right fun _ ↦ iso.toEquiv.nonempty_congr

private lemma exists_compl_adj_iff_ne_top {V : Type*} (Γ : SimpleGraph V) :
    (∃ u v : V, (Γᶜ).Adj u v) ↔ Γ ≠ ⊤ := by
  refine ⟨fun ⟨u, v, huv⟩ htop ↦ ?_, fun hne ↦ ?_⟩
  · subst htop; have h := ((⊤ : SimpleGraph V).compl_adj u v).mp huv; exact h.2 h.1
  · by_contra! hall; apply hne; ext u v
    exact ⟨Γ.ne_of_adj, fun huv ↦ by
      by_contra hnadj; exact hall u v ((Γ.compl_adj u v).mpr ⟨huv, hnadj⟩)⟩

private lemma nontrivial_subtype_compl_adj_iff_ne_top {V : Type*} (Γ : SimpleGraph V) :
    Nontrivial {u : V // ∃ v : V, (Γᶜ).Adj u v} ↔ Γ ≠ ⊤ := by
  rw [← exists_compl_adj_iff_ne_top Γ]
  refine ⟨fun ⟨⟨u, v, huv⟩, _, _⟩ ↦ ⟨u, v, huv⟩, fun ⟨u, v, huv⟩ ↦ ?_⟩
  exact ⟨⟨u, v, huv⟩, ⟨v, u, huv.symm⟩, fun h ↦ huv.ne (congr_arg Subtype.val h)⟩

end GraphHelpers

/-! ### 1. The Cycle of a Group and Maximal Cyclic Subgroups -/

namespace Group
section Cycle
variable {G : Type*} [Group G]

variable (G) in
/-- The **cycle** of a group `G` (O'Bryant–Patrick–Smithline–Wepsic, 1992): the set of elements
`g : G` such that `Subgroup.closure ({g, x} : Set G)` is cyclic for every `x : G`. -/
def cyc : Set G := {g : G | ∀ x : G, IsCyclic (Subgroup.closure ({g, x} : Set G))}

variable (G) in
lemma cyc_def : cyc G = {g : G | ∀ x : G, IsCyclic (Subgroup.closure ({g, x} : Set G))} := rfl

@[simp, grind =] theorem mem_cyc_iff {g : G} :
    g ∈ cyc G ↔ ∀ x : G, IsCyclic (Subgroup.closure ({g, x} : Set G)) := Iff.rfl

/-- The identity element `1` belongs to `Group.cyc G`. -/
theorem one_mem_cyc : (1 : G) ∈ cyc G := by
  rw [mem_cyc_iff]; intro x
  have heq : Subgroup.closure ({(1 : G), x} : Set G) = Subgroup.zpowers x :=
    le_antisymm ((Subgroup.closure_le _).mpr (Set.pair_subset (one_mem _) (Subgroup.mem_zpowers x)))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
  exact heq ▸ Subgroup.isCyclic_zpowers x

/-- Any integer power of an element of `Group.cyc G` belongs to `Group.cyc G`. -/
theorem zpow_mem_cyc {g : G} (hg : g ∈ cyc G) (k : ℤ) : g ^ k ∈ cyc G := by
  rw [mem_cyc_iff] at hg ⊢; intro x
  have hle : Subgroup.closure ({g ^ k, x} : Set G) ≤ Subgroup.closure ({g, x} : Set G) :=
    (Subgroup.closure_le _).mpr (Set.pair_subset
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k)
      (Subgroup.subset_closure (by simp)))
  have : IsCyclic (Subgroup.closure ({g, x} : Set G)) := hg x
  exact Subgroup.isCyclic_of_le hle

/-- Any natural-number power of an element of `Group.cyc G` belongs to `Group.cyc G`. -/
theorem pow_mem_cyc {g : G} (hg : g ∈ cyc G) (n : ℕ) : g ^ n ∈ cyc G := by
  simpa using zpow_mem_cyc hg (n : ℤ)

/-- The inverse of an element of `Group.cyc G` belongs to `Group.cyc G`. -/
theorem inv_mem_cyc {g : G} (hg : g ∈ cyc G) : g⁻¹ ∈ cyc G := by
  simpa using zpow_mem_cyc hg (-1)

/-- An element `g⁻¹` belongs to `Group.cyc G` if and only if `g` belongs to `Group.cyc G`. -/
theorem inv_mem_cyc_iff {g : G} : g⁻¹ ∈ cyc G ↔ g ∈ cyc G :=
  ⟨fun h ↦ inv_inv g ▸ inv_mem_cyc h, inv_mem_cyc⟩

/-- Two elements `u, v : G` are adjacent in `Group.enhancedPowerGraph G` if and only if they are
distinct and generate a cyclic subgroup `Subgroup.closure ({u, v} : Set G)`. -/
theorem enhancedPowerGraph_adj_iff_isCyclic_closure {u v : G} :
    (enhancedPowerGraph G).Adj u v ↔ u ≠ v ∧ IsCyclic (Subgroup.closure ({u, v} : Set G)) := by
  rw [enhancedPowerGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨z, hu, hv⟩ ↦
    Subgroup.isCyclic_of_le ((Subgroup.closure_le _).mpr (Set.pair_subset hu hv)), fun hcyc ↦ ?_⟩
  obtain ⟨z, hz⟩ := (Subgroup.closure ({u, v} : Set G)).isCyclic_iff_exists_zpowers_eq.mp hcyc
  exact ⟨z, hz.symm ▸ Subgroup.subset_closure (by simp),
    hz.symm ▸ Subgroup.subset_closure (by simp)⟩

end Cycle
end Group

namespace MulEquiv
section CycleIso
variable {G H : Type*} [Group G] [Group H]

private lemma isCyclic_closure_pair_map_iff (e : G ≃* H) (a b : G) :
    IsCyclic (Subgroup.closure ({e a, e b} : Set H)) ↔
      IsCyclic (Subgroup.closure ({a, b} : Set G)) := by
  have hmap : Subgroup.closure ({e a, e b} : Set H) =
      (Subgroup.closure ({a, b} : Set G)).map e.toMonoidHom := by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl
  rw [hmap]
  exact (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).symm.isCyclic

/-- Group isomorphisms preserve and reflect membership in `Group.cyc`. -/
theorem mem_cyc_map_iff (e : G ≃* H) {g : G} :
    e g ∈ Group.cyc H ↔ g ∈ Group.cyc G := by
  simp only [Group.mem_cyc_iff]
  refine ⟨fun h x ↦ (isCyclic_closure_pair_map_iff e g x).mp (h (e x)), fun h y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (isCyclic_closure_pair_map_iff e g x).mpr (h x)

end CycleIso
end MulEquiv

namespace Group
section MaximalCyclicSubgroupsSet
variable {G : Type*} [Group G]

variable (G) in
/-- The set of all maximal cyclic subgroups of a group `G`. -/
def maximalCyclicSubgroups : Set (Subgroup G) := {M : Subgroup G | IsMaximalCyclicSubgroup M}

variable (G) in
lemma maximalCyclicSubgroups_def :
    maximalCyclicSubgroups G = {M : Subgroup G | IsMaximalCyclicSubgroup M} := rfl

@[simp, grind =] theorem mem_maximalCyclicSubgroups_iff {M : Subgroup G} :
    M ∈ maximalCyclicSubgroups G ↔ IsMaximalCyclicSubgroup M := Iff.rfl

private lemma maximalCyclicSubgroups_eq_singleton_top_of_isCyclic [IsCyclic G] :
    maximalCyclicSubgroups G = {⊤} := by
  ext M; rw [mem_maximalCyclicSubgroups_iff, Set.mem_singleton_iff,
    isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic]

/-- For any finite group `G`, `(Group.maximalCyclicSubgroups G).ncard = 1` if and only if `G` is
cyclic. -/
theorem ncard_maximalCyclicSubgroups_eq_one_iff_isCyclic [Finite G] :
    (maximalCyclicSubgroups G).ncard = 1 ↔ IsCyclic G := by
  refine ⟨fun hcard ↦ ?_, fun _ ↦ by
    rw [maximalCyclicSubgroups_eq_singleton_top_of_isCyclic, Set.ncard_singleton]⟩
  obtain ⟨M, hMset⟩ := Set.ncard_eq_one.mp hcard
  have hM : IsMaximalCyclicSubgroup M :=
    mem_maximalCyclicSubgroups_iff.mp (hMset ▸ Set.mem_singleton M)
  have htop : M = ⊤ := (Subgroup.eq_top_iff' M).mpr fun x ↦ by
    obtain ⟨M', hM', hle⟩ := exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers x)
    have hM'eq : M' = M := Set.mem_singleton_iff.mp
      (hMset ▸ mem_maximalCyclicSubgroups_iff.mpr hM')
    exact hM'eq ▸ hle (Subgroup.mem_zpowers x)
  obtain ⟨z, hz⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨z, hz.trans htop⟩

/-- The set of all maximal cyclic subgroups of `G` whose underlying carrier contains `S`. -/
def maximalCyclicSubgroupsContaining (S : Set G) : Set (Subgroup G) :=
  {M : Subgroup G | IsMaximalCyclicSubgroup M ∧ S ⊆ (M : Set G)}

lemma maximalCyclicSubgroupsContaining_def (S : Set G) :
    maximalCyclicSubgroupsContaining S =
      {M : Subgroup G | IsMaximalCyclicSubgroup M ∧ S ⊆ (M : Set G)} := rfl

@[simp, grind =] theorem mem_maximalCyclicSubgroupsContaining_iff {S : Set G} {M : Subgroup G} :
    M ∈ maximalCyclicSubgroupsContaining S ↔ IsMaximalCyclicSubgroup M ∧ S ⊆ (M : Set G) := Iff.rfl

/-- In a finite group `G`, an element `g : G` belongs to `Group.cyc G` if and only if `g` belongs
to every maximal cyclic subgroup of `G`. -/
theorem mem_cyc_iff_forall_isMaximalCyclicSubgroup [Finite G] {g : G} :
    g ∈ cyc G ↔ ∀ M : Subgroup G, IsMaximalCyclicSubgroup M → g ∈ M := by
  refine ⟨fun hg M hM ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
    have heq := hM.eq_of_le (mem_cyc_iff.mp hg x)
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
    exact heq.symm ▸ Subgroup.subset_closure (by simp)
  · rw [mem_cyc_iff]; intro x
    obtain ⟨M, hM, hle⟩ := exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers x)
    have : IsCyclic M := hM.isCyclic
    exact Subgroup.isCyclic_of_le ((Subgroup.closure_le _).mpr
      (Set.pair_subset (hall M hM) (hle (Subgroup.mem_zpowers x))))

/-- In any cyclic group `G`, `Group.cyc G = Set.univ`. -/
theorem cyc_eq_univ_of_isCyclic [IsCyclic G] : cyc G = Set.univ := by
  ext g; simp only [mem_cyc_iff, Set.mem_univ, iff_true]; intro _; infer_instance

/-- For any finite group `G`, `Group.cyc G = Set.univ` if and only if `G` is cyclic. -/
theorem cyc_eq_univ_iff_isCyclic [Finite G] : cyc G = Set.univ ↔ IsCyclic G := by
  refine ⟨fun huniv ↦ ?_, fun _ ↦ cyc_eq_univ_of_isCyclic⟩
  obtain ⟨M, hM, -⟩ := exists_isMaximalCyclicSubgroup_le (Bot.isCyclic (α := G))
  have htop : M = ⊤ := (Subgroup.eq_top_iff' M).mpr fun g ↦
    mem_cyc_iff_forall_isMaximalCyclicSubgroup.mp (huniv ▸ Set.mem_univ g) M hM
  obtain ⟨z, hz⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨z, hz.trans htop⟩

end MaximalCyclicSubgroupsSet

/-! ### 2. Non-Isolated Power Graph Complement -/

section NonIsolatedPowerGraphCompl
variable {G : Type*} [Group G]

/-- An element `g : G` is **non-isolated in the power graph complement** `(Group.powerGraph G)ᶜ`
if there exists `h : G` adjacent to `g` in `(Group.powerGraph G)ᶜ`. -/
def IsNonIsolatedInPowerGraphCompl (g : G) : Prop := ∃ h : G, ((powerGraph G)ᶜ).Adj g h

lemma isNonIsolatedInPowerGraphCompl_def {g : G} :
    IsNonIsolatedInPowerGraphCompl g ↔ ∃ h : G, ((powerGraph G)ᶜ).Adj g h := Iff.rfl

@[simp, grind =] theorem isNonIsolatedInPowerGraphCompl_iff {g : G} :
    IsNonIsolatedInPowerGraphCompl g ↔
      ∃ h : G, g ≠ h ∧ g ∉ Subgroup.zpowers h ∧ h ∉ Subgroup.zpowers g := by
  simp only [isNonIsolatedInPowerGraphCompl_def, SimpleGraph.compl_adj, powerGraph_adj,
    not_and, not_or]
  exact exists_congr fun _ ↦
    ⟨fun ⟨hne, himp⟩ ↦ ⟨hne, himp hne⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne, fun _ ↦ ⟨h1, h2⟩⟩⟩

/-- An element `g : G` is non-isolated in `(Group.powerGraph G)ᶜ` if and only if its open
neighborhood in `(Group.powerGraph G)ᶜ` is nonempty. -/
theorem isNonIsolatedInPowerGraphCompl_iff_neighborSet_nonempty {g : G} :
    IsNonIsolatedInPowerGraphCompl g ↔ (((powerGraph G)ᶜ).neighborSet g).Nonempty := Iff.rfl

/-- Every non-isolated vertex of `(Group.powerGraph G)ᶜ` is distinct from `1`. -/
theorem IsNonIsolatedInPowerGraphCompl.ne_one {g : G}
    (hg : IsNonIsolatedInPowerGraphCompl g) : g ≠ 1 := by
  obtain ⟨_, -, hg_not, -⟩ := isNonIsolatedInPowerGraphCompl_iff.mp hg
  rintro rfl; exact hg_not (one_mem _)

/-- Non-isolatedness in `(Group.powerGraph G)ᶜ` is closed under group inversion. -/
theorem IsNonIsolatedInPowerGraphCompl.inv {g : G}
    (hg : IsNonIsolatedInPowerGraphCompl g) : IsNonIsolatedInPowerGraphCompl g⁻¹ := by
  obtain ⟨h, hne, hg_not, hh_not⟩ := isNonIsolatedInPowerGraphCompl_iff.mp hg
  rw [isNonIsolatedInPowerGraphCompl_iff]
  refine ⟨h⁻¹, inv_injective.ne hne, ?_, ?_⟩ <;> rwa [Subgroup.zpowers_inv, inv_mem_iff]

/-- An element `g⁻¹` is non-isolated in `(Group.powerGraph G)ᶜ` if and only if `g` is. -/
theorem isNonIsolatedInPowerGraphCompl_inv_iff {g : G} :
    IsNonIsolatedInPowerGraphCompl g⁻¹ ↔ IsNonIsolatedInPowerGraphCompl g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsNonIsolatedInPowerGraphCompl.inv⟩

/-- In a finite group `G`, any non-isolated vertex `g` of `(Group.powerGraph G)ᶜ` has order not
equal to `Nat.card G`. -/
theorem IsNonIsolatedInPowerGraphCompl.orderOf_ne_natCard [Finite G] {g : G}
    (hg : IsNonIsolatedInPowerGraphCompl g) : orderOf g ≠ Nat.card G := by
  obtain ⟨h, -, -, hh_not⟩ := isNonIsolatedInPowerGraphCompl_iff.mp hg
  intro hord
  have htop : Subgroup.zpowers g = ⊤ :=
    (Subgroup.zpowers g).card_eq_iff_eq_top.mp ((Nat.card_zpowers g).trans hord)
  exact hh_not (htop.symm ▸ Subgroup.mem_top h)

variable (G) in
/-- The **non-isolated power graph complement** of a group `G`: the simple graph on
`{g : G // IsNonIsolatedInPowerGraphCompl g}` where `x` and `y` are adjacent iff `x.1 ≠ y.1`,
`x.1 ∉ Subgroup.zpowers y.1`, and `y.1 ∉ Subgroup.zpowers x.1`. -/
def nonIsolatedPowerGraphCompl : SimpleGraph {g : G // IsNonIsolatedInPowerGraphCompl g} where
  Adj x y := x.val ≠ y.val ∧ x.val ∉ Subgroup.zpowers y.val ∧ y.val ∉ Subgroup.zpowers x.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (G) in
lemma nonIsolatedPowerGraphCompl_def :
    nonIsolatedPowerGraphCompl G =
      { Adj := fun x y ↦ x.val ≠ y.val ∧ x.val ∉ Subgroup.zpowers y.val ∧
          y.val ∉ Subgroup.zpowers x.val
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem nonIsolatedPowerGraphCompl_adj
    {x y : {g : G // IsNonIsolatedInPowerGraphCompl g}} :
    (nonIsolatedPowerGraphCompl G).Adj x y ↔
      x.val ≠ y.val ∧ x.val ∉ Subgroup.zpowers y.val ∧ y.val ∉ Subgroup.zpowers x.val := Iff.rfl

variable (G) in
/-- Canonical graph isomorphism identifying `Group.nonIsolatedPowerGraphCompl G` with the induced
subgraph of `(Group.powerGraph G)ᶜ` on `{g : G | IsNonIsolatedInPowerGraphCompl g}`. -/
def nonIsolatedPowerGraphComplInduceIso :
    nonIsolatedPowerGraphCompl G ≃g
      ((powerGraph G)ᶜ).induce {g : G | IsNonIsolatedInPowerGraphCompl g} where
  toFun x := ⟨x.val, x.property⟩
  invFun y := ⟨y.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change ((powerGraph G)ᶜ).Adj x.val y.val ↔ (nonIsolatedPowerGraphCompl G).Adj x y
    simp only [SimpleGraph.compl_adj, powerGraph_adj, nonIsolatedPowerGraphCompl_adj,
      not_and, not_or]
    exact ⟨fun ⟨hne, himp⟩ ↦ ⟨hne, himp hne⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne, fun _ ↦ ⟨h1, h2⟩⟩⟩

@[simp, grind =] theorem nonIsolatedPowerGraphComplInduceIso_apply_val
    (x : {g : G // IsNonIsolatedInPowerGraphCompl g}) :
    ((nonIsolatedPowerGraphComplInduceIso G x :
      {g : G | IsNonIsolatedInPowerGraphCompl g}) : G) = x.val := rfl

@[simp, grind =] theorem nonIsolatedPowerGraphComplInduceIso_symm_apply_val
    (y : {g : G | IsNonIsolatedInPowerGraphCompl g}) :
    ((nonIsolatedPowerGraphComplInduceIso G).symm y : G) = y.val := rfl

end NonIsolatedPowerGraphCompl
end Group

namespace MulEquiv
section NonIsolatedPowerGraphComplIso
variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma mem_zpowers_map_iff' (e : G ≃* H) {x y : G} :
    e x ∈ Subgroup.zpowers (e y) ↔ x ∈ Subgroup.zpowers y := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by simpa [map_zpow] using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by simp [← hk, map_zpow]⟩⟩

/-- Group isomorphisms preserve and reflect `Group.IsNonIsolatedInPowerGraphCompl`. -/
theorem isNonIsolatedInPowerGraphCompl_map_iff (e : G ≃* H) {g : G} :
    Group.IsNonIsolatedInPowerGraphCompl (e g) ↔ Group.IsNonIsolatedInPowerGraphCompl g := by
  simp only [Group.isNonIsolatedInPowerGraphCompl_iff]
  refine ⟨fun ⟨y, hne, hg_not, hy_not⟩ ↦ ?_, fun ⟨h, hne, hg_not, hh_not⟩ ↦
    ⟨e h, fun heq ↦ hne (e.injective heq),
      mt (mem_zpowers_map_iff' e).mp hg_not, mt (mem_zpowers_map_iff' e).mp hh_not⟩⟩
  obtain ⟨h, rfl⟩ := e.surjective y
  exact ⟨h, fun heq ↦ hne (congr_arg e heq),
    mt (mem_zpowers_map_iff' e).mpr hg_not, mt (mem_zpowers_map_iff' e).mpr hy_not⟩

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.nonIsolatedPowerGraphCompl G` and `Group.nonIsolatedPowerGraphCompl H`. -/
def nonIsolatedPowerGraphComplIso (e : G ≃* H) :
    Group.nonIsolatedPowerGraphCompl G ≃g Group.nonIsolatedPowerGraphCompl H where
  toFun x := ⟨e x.val, e.isNonIsolatedInPowerGraphCompl_map_iff.mpr x.property⟩
  invFun y := ⟨e.symm y.val, e.symm.isNonIsolatedInPowerGraphCompl_map_iff.mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := by
    intro x y
    simp [Group.nonIsolatedPowerGraphCompl_adj, e.injective.eq_iff, mem_zpowers_map_iff']

lemma nonIsolatedPowerGraphComplIso_def (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInPowerGraphCompl g}) :
    (e.nonIsolatedPowerGraphComplIso x : H) = e x.val := rfl

@[simp, grind =] theorem nonIsolatedPowerGraphComplIso_apply_val (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInPowerGraphCompl g}) :
    (e.nonIsolatedPowerGraphComplIso x : H) = e x.val := rfl

@[simp, grind =] theorem nonIsolatedPowerGraphComplIso_symm_apply_val (e : G ≃* H)
    (y : {h : H // Group.IsNonIsolatedInPowerGraphCompl h}) :
    (e.nonIsolatedPowerGraphComplIso.symm y : G) = e.symm y.val := rfl

@[simp] theorem nonIsolatedPowerGraphComplIso_refl :
    (MulEquiv.refl G).nonIsolatedPowerGraphComplIso = SimpleGraph.Iso.refl := rfl

@[simp] theorem nonIsolatedPowerGraphComplIso_symm (e : G ≃* H) :
    e.symm.nonIsolatedPowerGraphComplIso = e.nonIsolatedPowerGraphComplIso.symm := rfl

@[simp] theorem nonIsolatedPowerGraphComplIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).nonIsolatedPowerGraphComplIso =
      e₁.nonIsolatedPowerGraphComplIso.trans e₂.nonIsolatedPowerGraphComplIso := rfl

/-- Isomorphic groups have equal extended diameter on `Group.nonIsolatedPowerGraphCompl`. -/
theorem ediam_nonIsolatedPowerGraphCompl (e : G ≃* H) :
    (Group.nonIsolatedPowerGraphCompl G).ediam = (Group.nonIsolatedPowerGraphCompl H).ediam :=
  iso_ediam_eq e.nonIsolatedPowerGraphComplIso

/-- Isomorphic groups have equal integer diameter on `Group.nonIsolatedPowerGraphCompl`. -/
theorem diam_nonIsolatedPowerGraphCompl (e : G ≃* H) :
    (Group.nonIsolatedPowerGraphCompl G).diam = (Group.nonIsolatedPowerGraphCompl H).diam :=
  iso_diam_eq e.nonIsolatedPowerGraphComplIso

/-- Isomorphic groups have equivalent connectedness on `Group.nonIsolatedPowerGraphCompl`. -/
theorem connected_nonIsolatedPowerGraphCompl_iff (e : G ≃* H) :
    (Group.nonIsolatedPowerGraphCompl G).Connected ↔
      (Group.nonIsolatedPowerGraphCompl H).Connected :=
  iso_connected_iff e.nonIsolatedPowerGraphComplIso

end NonIsolatedPowerGraphComplIso
end MulEquiv

namespace Group
section PowerGraphComplNonempty
variable {G : Type*} [Group G]

/-- A finite group `G` is a `p`-group for some prime `p` if and only if either `G` is trivial
(`Subsingleton G`) or `Nat.card G` is a prime power. -/
theorem exists_prime_isPGroup_iff_subsingleton_or_isPrimePow [Finite G] :
    (∃ p : ℕ, p.Prime ∧ IsPGroup p G) ↔ Subsingleton G ∨ IsPrimePow (Nat.card G) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hG⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero] at hn; exact Or.inl (Nat.card_eq_one_iff_unique.mp hn).1
    · exact Or.inr ((isPrimePow_nat_iff _).mpr ⟨p, n, hp, Nat.pos_of_ne_zero hn0, hn.symm⟩)
  · rintro (hsub | hpp)
    · exact ⟨2, Nat.prime_two, IsPGroup.of_subsingleton 2 G⟩
    · obtain ⟨p, k, hp, _, hk⟩ := (isPrimePow_nat_iff _).mp hpp
      exact ⟨p, hp, IsPGroup.of_card hk.symm⟩

/-- For any finite group `G`, `Group.powerGraph G` is complete if and only if `G` is cyclic and a
`p`-group for some prime `p`. -/
theorem powerGraph_eq_top_iff_isCyclic_and_exists_isPGroup [Finite G] :
    powerGraph G = ⊤ ↔ IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  rw [powerGraph_eq_top_iff, exists_prime_isPGroup_iff_subsingleton_or_isPrimePow]

/-- For any finite group `G`, the vertex type of `Group.nonIsolatedPowerGraphCompl G` is nonempty
if and only if `G` is not a cyclic `p`-group (for any prime `p`). -/
theorem nonempty_nonIsolatedPowerGraphCompl_iff [Finite G] :
    Nonempty {g : G // IsNonIsolatedInPowerGraphCompl g} ↔
      ¬ (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) := by
  rw [nonempty_subtype, ← powerGraph_eq_top_iff_isCyclic_and_exists_isPGroup]
  exact exists_compl_adj_iff_ne_top (powerGraph G)

/-- For any finite group `G`, the vertex type of `Group.nonIsolatedPowerGraphCompl G` has at least
two distinct elements (`Nontrivial`) if and only if `G` is not a cyclic `p`-group. -/
theorem nontrivial_nonIsolatedPowerGraphCompl_iff [Finite G] :
    Nontrivial {g : G // IsNonIsolatedInPowerGraphCompl g} ↔
      ¬ (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) := by
  rw [← powerGraph_eq_top_iff_isCyclic_and_exists_isPGroup]
  exact nontrivial_subtype_compl_adj_iff_ne_top (powerGraph G)

end PowerGraphComplNonempty

/-! ### 3. Non-Isolated Enhanced Power Graph Complement -/

section NonIsolatedEnhancedPowerGraphCompl
variable {G : Type*} [Group G]

/-- An element `g : G` is **non-isolated in the enhanced power graph complement**
`(Group.enhancedPowerGraph G)ᶜ` if there exists `h : G` adjacent to `g` in
`(Group.enhancedPowerGraph G)ᶜ`. -/
def IsNonIsolatedInEnhancedPowerGraphCompl (g : G) : Prop :=
  ∃ h : G, ((enhancedPowerGraph G)ᶜ).Adj g h

lemma isNonIsolatedInEnhancedPowerGraphCompl_def {g : G} :
    IsNonIsolatedInEnhancedPowerGraphCompl g ↔ ∃ h : G, ((enhancedPowerGraph G)ᶜ).Adj g h := Iff.rfl

@[simp, grind =] theorem isNonIsolatedInEnhancedPowerGraphCompl_iff {g : G} :
    IsNonIsolatedInEnhancedPowerGraphCompl g ↔
      ∃ h : G, g ≠ h ∧ ¬ ∃ z : G, g ∈ Subgroup.zpowers z ∧ h ∈ Subgroup.zpowers z := by
  simp only [isNonIsolatedInEnhancedPowerGraphCompl_def, SimpleGraph.compl_adj,
    enhancedPowerGraph_adj, not_and]
  exact exists_congr fun _ ↦
    ⟨fun ⟨hne, himp⟩ ↦ ⟨hne, himp hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

/-- An element `g : G` is non-isolated in `(Group.enhancedPowerGraph G)ᶜ` if and only if its open
neighborhood in `(Group.enhancedPowerGraph G)ᶜ` is nonempty. -/
theorem isNonIsolatedInEnhancedPowerGraphCompl_iff_neighborSet_nonempty {g : G} :
    IsNonIsolatedInEnhancedPowerGraphCompl g ↔
      (((enhancedPowerGraph G)ᶜ).neighborSet g).Nonempty := Iff.rfl

/-- An element `g : G` is non-isolated in `(Group.enhancedPowerGraph G)ᶜ` if and only if
`g ∉ Group.cyc G`. -/
theorem isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc {g : G} :
    IsNonIsolatedInEnhancedPowerGraphCompl g ↔ g ∉ cyc G := by
  rw [isNonIsolatedInEnhancedPowerGraphCompl_def, mem_cyc_iff]; push Not
  refine exists_congr fun h ↦ ?_
  rw [SimpleGraph.compl_adj, enhancedPowerGraph_adj_iff_isCyclic_closure, not_and]
  refine ⟨fun ⟨hne, himp⟩ ↦ himp hne, fun hnc ↦ ⟨?_, fun _ ↦ hnc⟩⟩
  rintro rfl; refine hnc ?_
  rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure]; exact Subgroup.isCyclic_zpowers g

/-- Every non-isolated vertex of `(Group.enhancedPowerGraph G)ᶜ` is distinct from `1`. -/
theorem IsNonIsolatedInEnhancedPowerGraphCompl.ne_one {g : G}
    (hg : IsNonIsolatedInEnhancedPowerGraphCompl g) : g ≠ 1 := by
  rintro rfl; exact isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.mp hg one_mem_cyc

/-- Non-isolatedness in `(Group.enhancedPowerGraph G)ᶜ` is closed under group inversion. -/
theorem IsNonIsolatedInEnhancedPowerGraphCompl.inv {g : G}
    (hg : IsNonIsolatedInEnhancedPowerGraphCompl g) :
    IsNonIsolatedInEnhancedPowerGraphCompl g⁻¹ := by
  rw [isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc] at hg ⊢
  exact mt inv_mem_cyc_iff.mp hg

/-- An element `g⁻¹` is non-isolated in `(Group.enhancedPowerGraph G)ᶜ` if and only if `g` is. -/
theorem isNonIsolatedInEnhancedPowerGraphCompl_inv_iff {g : G} :
    IsNonIsolatedInEnhancedPowerGraphCompl g⁻¹ ↔ IsNonIsolatedInEnhancedPowerGraphCompl g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsNonIsolatedInEnhancedPowerGraphCompl.inv⟩

/-- Every non-isolated vertex of `(Group.enhancedPowerGraph G)ᶜ` is also non-isolated in
`(Group.powerGraph G)ᶜ`. -/
theorem IsNonIsolatedInEnhancedPowerGraphCompl.isNonIsolatedInPowerGraphCompl {g : G}
    (hg : IsNonIsolatedInEnhancedPowerGraphCompl g) : IsNonIsolatedInPowerGraphCompl g := by
  obtain ⟨h, hne, hnadj⟩ := hg
  exact ⟨h, hne, fun hadj ↦ hnadj (powerGraph_le_enhancedPowerGraph G hadj)⟩

variable (G) in
/-- The **non-isolated enhanced power graph complement** of a group `G`: the simple graph on
`{g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}` where `x` and `y` are adjacent iff
`x.1 ≠ y.1` and no cyclic subgroup `Subgroup.zpowers z` contains both `x.1` and `y.1`. -/
def nonIsolatedEnhancedPowerGraphCompl :
    SimpleGraph {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g} where
  Adj x y := x.val ≠ y.val ∧ ¬ ∃ z : G, x.val ∈ Subgroup.zpowers z ∧ y.val ∈ Subgroup.zpowers z
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨z, hy, hx⟩ ↦ h ⟨z, hx, hy⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (G) in
lemma nonIsolatedEnhancedPowerGraphCompl_def :
    nonIsolatedEnhancedPowerGraphCompl G =
      { Adj := fun x y ↦
          x.val ≠ y.val ∧ ¬ ∃ z : G, x.val ∈ Subgroup.zpowers z ∧ y.val ∈ Subgroup.zpowers z
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨z, hy, hx⟩ ↦ h ⟨z, hx, hy⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphCompl_adj
    {x y : {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}} :
    (nonIsolatedEnhancedPowerGraphCompl G).Adj x y ↔
      x.val ≠ y.val ∧ ¬ ∃ z : G, x.val ∈ Subgroup.zpowers z ∧ y.val ∈ Subgroup.zpowers z := Iff.rfl

/-- Two vertices `x, y` of `Group.nonIsolatedEnhancedPowerGraphCompl G` are adjacent if and only
if `Subgroup.closure ({x.1, y.1} : Set G)` is not cyclic. -/
theorem nonIsolatedEnhancedPowerGraphCompl_adj_iff_not_isCyclic_closure
    {x y : {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}} :
    (nonIsolatedEnhancedPowerGraphCompl G).Adj x y ↔
      ¬ IsCyclic (Subgroup.closure ({x.val, y.val} : Set G)) := by
  have hcompl : (nonIsolatedEnhancedPowerGraphCompl G).Adj x y ↔
      ((enhancedPowerGraph G)ᶜ).Adj x.val y.val := by
    simp only [nonIsolatedEnhancedPowerGraphCompl_adj, SimpleGraph.compl_adj,
      enhancedPowerGraph_adj, not_and]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩⟩
  rw [hcompl, SimpleGraph.compl_adj, enhancedPowerGraph_adj_iff_isCyclic_closure, not_and]
  refine ⟨fun ⟨hne, h⟩ ↦ h hne, fun hnc ↦ ⟨fun heq ↦ hnc ?_, fun _ ↦ hnc⟩⟩
  rw [heq, Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure]
  exact Subgroup.isCyclic_zpowers y.val

variable (G) in
/-- Canonical graph isomorphism identifying `Group.nonIsolatedEnhancedPowerGraphCompl G` with the
induced subgraph of `(Group.enhancedPowerGraph G)ᶜ` on
`{g : G | IsNonIsolatedInEnhancedPowerGraphCompl g}`. -/
def nonIsolatedEnhancedPowerGraphComplInduceIso :
    nonIsolatedEnhancedPowerGraphCompl G ≃g
      ((enhancedPowerGraph G)ᶜ).induce {g : G | IsNonIsolatedInEnhancedPowerGraphCompl g} where
  toFun x := ⟨x.val, x.property⟩
  invFun y := ⟨y.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change ((enhancedPowerGraph G)ᶜ).Adj x.val y.val ↔
        (nonIsolatedEnhancedPowerGraphCompl G).Adj x y
    simp only [SimpleGraph.compl_adj, enhancedPowerGraph_adj,
      nonIsolatedEnhancedPowerGraphCompl_adj, not_and]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplInduceIso_apply_val
    (x : {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    ((nonIsolatedEnhancedPowerGraphComplInduceIso G x :
      {g : G | IsNonIsolatedInEnhancedPowerGraphCompl g}) : G) = x.val := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplInduceIso_symm_apply_val
    (y : {g : G | IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    ((nonIsolatedEnhancedPowerGraphComplInduceIso G).symm y : G) = y.val := rfl

variable (G) in
/-- Canonical graph isomorphism identifying `Group.nonIsolatedEnhancedPowerGraphCompl G` with the
induced subgraph of `(Group.enhancedPowerGraph G)ᶜ` on `(Group.cyc G)ᶜ`. -/
def nonIsolatedEnhancedPowerGraphComplCycComplIso :
    nonIsolatedEnhancedPowerGraphCompl G ≃g ((enhancedPowerGraph G)ᶜ).induce (cyc G)ᶜ where
  toFun x := ⟨x.val, isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.mp x.property⟩
  invFun y := ⟨y.val, isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc.mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change ((enhancedPowerGraph G)ᶜ).Adj x.val y.val ↔
        (nonIsolatedEnhancedPowerGraphCompl G).Adj x y
    simp only [SimpleGraph.compl_adj, enhancedPowerGraph_adj,
      nonIsolatedEnhancedPowerGraphCompl_adj, not_and]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplCycComplIso_apply_val
    (x : {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    ((nonIsolatedEnhancedPowerGraphComplCycComplIso G x : ↑(cyc G)ᶜ) : G) = x.val := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplCycComplIso_symm_apply_val
    (y : ↑(cyc G)ᶜ) :
    ((nonIsolatedEnhancedPowerGraphComplCycComplIso G).symm y : G) = y.val := rfl

end NonIsolatedEnhancedPowerGraphCompl
end Group

namespace MulEquiv
section NonIsolatedEnhancedPowerGraphComplIso
variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Group isomorphisms preserve and reflect `Group.IsNonIsolatedInEnhancedPowerGraphCompl`. -/
theorem isNonIsolatedInEnhancedPowerGraphCompl_map_iff (e : G ≃* H) {g : G} :
    Group.IsNonIsolatedInEnhancedPowerGraphCompl (e g) ↔
      Group.IsNonIsolatedInEnhancedPowerGraphCompl g := by
  rw [Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc,
    Group.isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc, e.mem_cyc_map_iff]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.nonIsolatedEnhancedPowerGraphCompl G` and `Group.nonIsolatedEnhancedPowerGraphCompl H`. -/
def nonIsolatedEnhancedPowerGraphComplIso (e : G ≃* H) :
    Group.nonIsolatedEnhancedPowerGraphCompl G ≃g Group.nonIsolatedEnhancedPowerGraphCompl H where
  toFun x := ⟨e x.val, e.isNonIsolatedInEnhancedPowerGraphCompl_map_iff.mpr x.property⟩
  invFun y := ⟨e.symm y.val, e.symm.isNonIsolatedInEnhancedPowerGraphCompl_map_iff.mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := by
    intro x y
    rw [Group.nonIsolatedEnhancedPowerGraphCompl_adj_iff_not_isCyclic_closure,
      Group.nonIsolatedEnhancedPowerGraphCompl_adj_iff_not_isCyclic_closure]
    exact not_congr (isCyclic_closure_pair_map_iff e x.val y.val)

lemma nonIsolatedEnhancedPowerGraphComplIso_def (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    (e.nonIsolatedEnhancedPowerGraphComplIso x : H) = e x.val := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplIso_apply_val (e : G ≃* H)
    (x : {g : G // Group.IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    (e.nonIsolatedEnhancedPowerGraphComplIso x : H) = e x.val := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplIso_symm_apply_val (e : G ≃* H)
    (y : {h : H // Group.IsNonIsolatedInEnhancedPowerGraphCompl h}) :
    (e.nonIsolatedEnhancedPowerGraphComplIso.symm y : G) = e.symm y.val := rfl

@[simp] theorem nonIsolatedEnhancedPowerGraphComplIso_refl :
    (MulEquiv.refl G).nonIsolatedEnhancedPowerGraphComplIso = SimpleGraph.Iso.refl := rfl

@[simp] theorem nonIsolatedEnhancedPowerGraphComplIso_symm (e : G ≃* H) :
    e.symm.nonIsolatedEnhancedPowerGraphComplIso =
      e.nonIsolatedEnhancedPowerGraphComplIso.symm := rfl

@[simp] theorem nonIsolatedEnhancedPowerGraphComplIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).nonIsolatedEnhancedPowerGraphComplIso =
      e₁.nonIsolatedEnhancedPowerGraphComplIso.trans
        e₂.nonIsolatedEnhancedPowerGraphComplIso := rfl

/-- Isomorphic groups have equal extended diameter on `Group.nonIsolatedEnhancedPowerGraphCompl`. -/
theorem ediam_nonIsolatedEnhancedPowerGraphCompl (e : G ≃* H) :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).ediam =
      (Group.nonIsolatedEnhancedPowerGraphCompl H).ediam :=
  iso_ediam_eq e.nonIsolatedEnhancedPowerGraphComplIso

/-- Isomorphic groups have equal integer diameter on `Group.nonIsolatedEnhancedPowerGraphCompl`. -/
theorem diam_nonIsolatedEnhancedPowerGraphCompl (e : G ≃* H) :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).diam =
      (Group.nonIsolatedEnhancedPowerGraphCompl H).diam :=
  iso_diam_eq e.nonIsolatedEnhancedPowerGraphComplIso

/-- Isomorphic groups have equivalent connectedness on
`Group.nonIsolatedEnhancedPowerGraphCompl`. -/
theorem connected_nonIsolatedEnhancedPowerGraphCompl_iff (e : G ≃* H) :
    (Group.nonIsolatedEnhancedPowerGraphCompl G).Connected ↔
      (Group.nonIsolatedEnhancedPowerGraphCompl H).Connected :=
  iso_connected_iff e.nonIsolatedEnhancedPowerGraphComplIso

end NonIsolatedEnhancedPowerGraphComplIso
end MulEquiv

namespace Group
section EnhancedPowerGraphComplNonempty
variable {G : Type*} [Group G]

/-- For any finite group `G`, the vertex type of `Group.nonIsolatedEnhancedPowerGraphCompl G` is
nonempty if and only if `G` is not cyclic. -/
theorem nonempty_nonIsolatedEnhancedPowerGraphCompl_iff [Finite G] :
    Nonempty {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g} ↔ ¬ IsCyclic G := by
  rw [nonempty_subtype, ← enhancedPowerGraph_eq_top_iff]
  exact exists_compl_adj_iff_ne_top (enhancedPowerGraph G)

/-- For any finite group `G`, the vertex type of `Group.nonIsolatedEnhancedPowerGraphCompl G` has
at least two distinct elements (`Nontrivial`) if and only if `G` is not cyclic. -/
theorem nontrivial_nonIsolatedEnhancedPowerGraphCompl_iff [Finite G] :
    Nontrivial {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g} ↔ ¬ IsCyclic G := by
  rw [← enhancedPowerGraph_eq_top_iff]
  exact nontrivial_subtype_compl_adj_iff_ne_top (enhancedPowerGraph G)

end EnhancedPowerGraphComplNonempty

/-! ### 4. $p$-Group Coincidence and Generalized Quaternion Non-Isolated Vertices -/

section PGroupCoincidence
variable {G : Type*} [Group G] {p : ℕ}

/-- For any prime `p` and any `p`-group `G` (`IsPGroup p G`, finite or infinite), the enhanced
power graph and the power graph of `G` coincide (`enhancedPowerGraph G = powerGraph G`). -/
theorem enhancedPowerGraph_eq_powerGraph_of_isPGroup (hp : p.Prime) (hG : IsPGroup p G) :
    enhancedPowerGraph G = powerGraph G := by
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ (powerGraph_le_enhancedPowerGraph G)
  intro u v hadj
  obtain ⟨hne, z, hu, hv⟩ := enhancedPowerGraph_adj.mp hadj
  refine powerGraph_adj.mpr ⟨hne, ?_⟩
  let Z := Subgroup.zpowers z
  obtain ⟨kz, hkz⟩ := hG.exists_orderOf_eq_pow z
  have hZcard : Nat.card Z = p ^ kz := (Nat.card_zpowers z).trans hkz
  have : Finite Z := Nat.finite_of_card_ne_zero (hZcard ▸ pow_ne_zero kz hp.ne_zero)
  let uZ : Z := ⟨u, hu⟩; let vZ : Z := ⟨v, hv⟩
  have hZP : IsPGroup p Z := hG.to_subgroup Z
  obtain ⟨a, ha⟩ := hZP.exists_orderOf_eq_pow uZ
  obtain ⟨b, hb⟩ := hZP.exists_orderOf_eq_pow vZ
  rcases le_total a b with hab | hba
  · left
    have hle : Subgroup.zpowers uZ ≤ Subgroup.zpowers vZ :=
      IsCyclic.subgroup_le_iff_card_dvd.mpr
        (by rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]; exact Nat.pow_dvd_pow p hab)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers uZ))
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, congr_arg Subtype.val hm⟩
  · right
    have hle : Subgroup.zpowers vZ ≤ Subgroup.zpowers uZ :=
      IsCyclic.subgroup_le_iff_card_dvd.mpr
        (by rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]; exact Nat.pow_dvd_pow p hba)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers vZ))
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, congr_arg Subtype.val hm⟩

/-- In any `p`-group `G` (`p` prime), non-isolatedness in `(enhancedPowerGraph G)ᶜ` and in
`(powerGraph G)ᶜ` are equivalent. -/
theorem isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup (hp : p.Prime) (hG : IsPGroup p G)
    {g : G} :
    IsNonIsolatedInEnhancedPowerGraphCompl g ↔ IsNonIsolatedInPowerGraphCompl g := by
  simp only [isNonIsolatedInEnhancedPowerGraphCompl_def, isNonIsolatedInPowerGraphCompl_def,
    enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]

/-- Canonical identity-on-vertices graph isomorphism between
`Group.nonIsolatedEnhancedPowerGraphCompl G` and `Group.nonIsolatedPowerGraphCompl G` for any
`p`-group `G` (`p` prime). -/
def nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup (hp : p.Prime) (hG : IsPGroup p G) :
    nonIsolatedEnhancedPowerGraphCompl G ≃g nonIsolatedPowerGraphCompl G where
  toFun x := ⟨x.val, (isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup hp hG).mp x.property⟩
  invFun y := ⟨y.val, (isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup hp hG).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    have h1 : (nonIsolatedEnhancedPowerGraphCompl G).Adj x y ↔
        ((enhancedPowerGraph G)ᶜ).Adj x.val y.val := by
      simp only [nonIsolatedEnhancedPowerGraphCompl_adj, SimpleGraph.compl_adj,
        enhancedPowerGraph_adj, not_and]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩⟩
    have h2 : (nonIsolatedPowerGraphCompl G).Adj
        ⟨x.val, (isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup hp hG).mp x.property⟩
        ⟨y.val, (isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup hp hG).mp y.property⟩ ↔
        ((powerGraph G)ᶜ).Adj x.val y.val := by
      simp only [nonIsolatedPowerGraphCompl_adj, SimpleGraph.compl_adj, powerGraph_adj,
        not_and, not_or]
      exact ⟨fun ⟨hne, h1', h2'⟩ ↦ ⟨hne, fun _ ↦ ⟨h1', h2'⟩⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩⟩
    rw [Equiv.coe_fn_mk, h2, h1, enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]

lemma nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup_def (hp : p.Prime) (hG : IsPGroup p G)
    (x : {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    (nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup hp hG x : G) = x.val := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup_apply_val (hp : p.Prime)
    (hG : IsPGroup p G) (x : {g : G // IsNonIsolatedInEnhancedPowerGraphCompl g}) :
    (nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup hp hG x : G) = x.val := rfl

@[simp, grind =] theorem nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup_symm_apply_val
    (hp : p.Prime) (hG : IsPGroup p G) (y : {g : G // IsNonIsolatedInPowerGraphCompl g}) :
    ((nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup hp hG).symm y : G) = y.val := rfl

/-- In any `p`-group `G` (`p` prime), `nonIsolatedEnhancedPowerGraphCompl G` and
`nonIsolatedPowerGraphCompl G` have equal extended diameter. -/
theorem ediam_nonIsolatedEnhancedPowerGraphCompl_eq_of_isPGroup (hp : p.Prime)
    (hG : IsPGroup p G) :
    (nonIsolatedEnhancedPowerGraphCompl G).ediam = (nonIsolatedPowerGraphCompl G).ediam :=
  iso_ediam_eq (nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup hp hG)

/-- In any `p`-group `G` (`p` prime), `nonIsolatedEnhancedPowerGraphCompl G` and
`nonIsolatedPowerGraphCompl G` have equal integer diameter. -/
theorem diam_nonIsolatedEnhancedPowerGraphCompl_eq_of_isPGroup (hp : p.Prime)
    (hG : IsPGroup p G) :
    (nonIsolatedEnhancedPowerGraphCompl G).diam = (nonIsolatedPowerGraphCompl G).diam :=
  iso_diam_eq (nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup hp hG)

/-- In any `p`-group `G` (`p` prime), `nonIsolatedEnhancedPowerGraphCompl G` is connected if and
only if `nonIsolatedPowerGraphCompl G` is connected. -/
theorem connected_nonIsolatedEnhancedPowerGraphCompl_iff_of_isPGroup (hp : p.Prime)
    (hG : IsPGroup p G) :
    (nonIsolatedEnhancedPowerGraphCompl G).Connected ↔
      (nonIsolatedPowerGraphCompl G).Connected :=
  iso_connected_iff (nonIsolatedEnhancedPowerGraphComplIsoOfIsPGroup hp hG)

end PGroupCoincidence
end Group

namespace QuaternionGroup
section GeneralizedQuaternion

private lemma two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)

private lemma two_ne_zero_zmod_two_mul_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (2 : ZMod (2 * 2 ^ k)) ≠ 0 := by
  intro h0
  have hdvd : 2 * 2 ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * 2 ^ k)).mp h0
  have hle : 2 * 2 ^ k ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have hge : 2 ≤ 2 ^ k := two_le_two_pow hk
  omega

/-- In the generalized quaternion group `QuaternionGroup (2 ^ k)` (`1 ≤ k`, of order `2 ^ (k + 2)`),
every non-rotation element `QuaternionGroup.xa i` has order `4`. -/
theorem orderOf_xa_two_pow {k : ℕ} (hk : 1 ≤ k) (i : ZMod (2 * 2 ^ k)) :
    orderOf (QuaternionGroup.xa i) = 4 :=
  @orderOf_xa (2 ^ k) ⟨by have := two_le_two_pow hk; omega⟩ i

/-- In `QuaternionGroup (2 ^ k)` with `1 ≤ k`, an element `q` is non-isolated in the power graph
complement `(Group.powerGraph (QuaternionGroup (2 ^ k)))ᶜ` if and only if `q ≠ 1` and `q` is not
the unique central involution `QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))`. -/
theorem isNonIsolatedInPowerGraphCompl_two_pow_iff {k : ℕ} (hk : 1 ≤ k)
    {q : QuaternionGroup (2 ^ k)} :
    Group.IsNonIsolatedInPowerGraphCompl q ↔
      q ≠ 1 ∧ q ≠ QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) := by
  have hn0 : 2 ^ k ≠ 0 := by have := two_le_two_pow hk; omega
  refine ⟨fun hq ↦ ⟨hq.ne_one, ?_⟩, ?_⟩
  · rintro rfl
    obtain ⟨h, hne, hq_not, hh_not⟩ := Group.isNonIsolatedInPowerGraphCompl_iff.mp hq
    have hh1 : h ≠ 1 := fun h1 ↦ hh_not (h1 ▸ one_mem _)
    have hP : IsPGroup 2 (QuaternionGroup (2 ^ k)) := IsPGroup.of_card (nat_card_two_pow k)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨m, hm⟩ := hP.exists_orderOf_eq_pow h
    have hm_ne_zero : m ≠ 0 := fun hm0 ↦ hh1 (orderOf_eq_one_iff.mp (by simpa [hm0] using hm))
    have hm_ne_one : m ≠ 1 := fun hm1 ↦
      hne ((orderOf_eq_two_iff hn0).mp (by simpa [hm1] using hm)).symm
    have hpow_ord : orderOf (h ^ (2 ^ (m - 1))) = 2 := by
      rw [orderOf_pow h, hm, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega : m - 1 ≤ m)),
        Nat.pow_div (by omega : m - 1 ≤ m) (by decide : 0 < 2),
        show m - (m - 1) = 1 by omega, pow_one]
    have hpow_eq : h ^ (2 ^ (m - 1)) = a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) :=
      (orderOf_eq_two_iff hn0).mp hpow_ord
    exact hq_not (hpow_eq ▸ Subgroup.npow_mem_zpowers h (2 ^ (m - 1)))
  · rintro ⟨hq1, hqz⟩
    rw [Group.isNonIsolatedInPowerGraphCompl_iff]
    rcases q with i | i
    · refine ⟨xa 0, by simp, ?_, fun hmem ↦ TauCeti.xa_notMem_quaternionRotations 0
        (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations i) hmem)⟩
      intro hmem
      have hcomm : Commute (xa 0) (a i) := by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
        rw [← hm]; exact (Commute.refl (xa 0)).zpow_right m
      have heq : xa (0 + i) = xa (0 - i) := hcomm.eq
      rw [zero_add, zero_sub] at heq
      have hi2 : i + i = 0 := add_eq_zero_iff_eq_neg.mpr (xa.inj heq)
      have hsq : (a i : QuaternionGroup (2 ^ k)) ^ 2 = 1 := by rw [sq, a_mul_a, hi2, a_zero]
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
      · exact hq1 (orderOf_eq_one_iff.mp h1)
      · exact hqz ((orderOf_eq_two_iff hn0).mp h2)
    · refine ⟨a 1, by simp, fun hmem ↦ TauCeti.xa_notMem_quaternionRotations i
        (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 1) hmem), ?_⟩
      intro hmem
      have hcomm : Commute (xa i) (a 1) := by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
        rw [← hm]; exact (Commute.refl (xa i)).zpow_right m
      have heq : xa (i + 1) = xa (i - 1) := hcomm.eq
      have h2 : (2 : ZMod (2 * 2 ^ k)) = 0 := by
        have hsub := congr_arg (fun t ↦ t - i + 1) (xa.inj heq)
        simpa [sub_eq_add_neg, add_assoc, one_add_one_eq_two] using hsub
      exact two_ne_zero_zmod_two_mul_two_pow hk h2

/-- If a subgroup `P ≤ G` is isomorphic to a generalized quaternion group `QuaternionGroup (2 ^ k)`
(`1 ≤ k`) and `C ≤ G` is any cyclic subgroup, then `P` contains an element `v` of order `4` with
`v ∉ C`. -/
theorem exists_orderOf_eq_four_notMem_of_isCyclic {G : Type*} [Group G] {P C : Subgroup G}
    {k : ℕ} (hk : 1 ≤ k) (e : P ≃* QuaternionGroup (2 ^ k)) (hC : IsCyclic C) :
    ∃ v ∈ P, orderOf v = 4 ∧ v ∉ C := by
  let x₀ : P := e.symm (xa 0); let x₁ : P := e.symm (xa 1)
  have hord₀ : orderOf (x₀ : G) = 4 := by
    rw [Subgroup.orderOf_coe, ← e.orderOf_eq, e.apply_symm_apply, orderOf_xa_two_pow hk 0]
  have hord₁ : orderOf (x₁ : G) = 4 := by
    rw [Subgroup.orderOf_coe, ← e.orderOf_eq, e.apply_symm_apply, orderOf_xa_two_pow hk 1]
  by_cases hx₀C : (x₀ : G) ∈ C
  · by_cases hx₁C : (x₁ : G) ∈ C
    · exfalso
      let c₀ : C := ⟨x₀.val, hx₀C⟩; let c₁ : C := ⟨x₁.val, hx₁C⟩
      have hc₀_card : Nat.card (Subgroup.zpowers c₀) = 4 := by
        rw [Nat.card_zpowers, ← Subgroup.orderOf_coe c₀]; exact hord₀
      have hc₁_card : Nat.card (Subgroup.zpowers c₁) = 4 := by
        rw [Nat.card_zpowers, ← Subgroup.orderOf_coe c₁]; exact hord₁
      have : Finite (Subgroup.zpowers c₀) := Nat.finite_of_card_ne_zero (hc₀_card ▸ by decide)
      have : Finite (Subgroup.zpowers c₁) := Nat.finite_of_card_ne_zero (hc₁_card ▸ by decide)
      have hsub_eq : Subgroup.zpowers c₀ = Subgroup.zpowers c₁ :=
        IsCyclic.subgroup_eq_iff_card_eq.mpr (hc₀_card.trans hc₁_card.symm)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hsub_eq ▸ Subgroup.mem_zpowers c₁)
      have hmP : x₀ ^ m = x₁ := Subtype.ext (by simpa [c₀, c₁] using congr_arg Subtype.val hm)
      have hmQ : (xa 0 : QuaternionGroup (2 ^ k)) ^ m = xa 1 := by
        simpa [x₀, x₁, map_zpow] using congr_arg e hmP
      have hcomm : Commute (xa (0 : ZMod (2 * 2 ^ k))) (xa 1) :=
        hmQ ▸ (Commute.refl (xa 0)).zpow_right m
      have heq := hcomm.eq; rw [xa_mul_xa, xa_mul_xa] at heq
      have h2 : (2 : ZMod (2 * 2 ^ k)) = 0 := by
        have hsub := congr_arg
          (fun t ↦ t - ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) + 1) (a.inj heq)
        simpa [sub_eq_add_neg, add_assoc, one_add_one_eq_two] using hsub
      exact two_ne_zero_zmod_two_mul_two_pow hk h2
    · exact ⟨x₁.val, x₁.property, hord₁, hx₁C⟩
  · exact ⟨x₀.val, x₀.property, hord₀, hx₀C⟩

end GeneralizedQuaternion
end QuaternionGroup

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace Group
section Witnesses

private lemma zmod_six_isCyclic : IsCyclic (Multiplicative (ZMod 6)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod 6), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod 6)) = x
  simp

/-- In the cyclic group `Multiplicative (ZMod 6)` of composite order `6`, the cycle is the whole
group (`Group.cyc (Multiplicative (ZMod 6)) = Set.univ`), so `(enhancedPowerGraph)ᶜ` has no
non-isolated vertices. -/
theorem cyc_zmod_six : cyc (Multiplicative (ZMod 6)) = Set.univ := by
  have : IsCyclic (Multiplicative (ZMod 6)) := zmod_six_isCyclic
  exact cyc_eq_univ_of_isCyclic

/-- In `Multiplicative (ZMod 6)`, `Group.nonIsolatedPowerGraphCompl (Multiplicative (ZMod 6))` is
nontrivial (sharpness of the prime-power / $p$-group hypothesis in completeness of the power graph
and in $p$-group graph coincidence). -/
theorem nontrivial_nonIsolatedPowerGraphCompl_zmod_six :
    Nontrivial {g : Multiplicative (ZMod 6) // IsNonIsolatedInPowerGraphCompl g} := by
  rw [nontrivial_nonIsolatedPowerGraphCompl_iff,
    exists_prime_isPGroup_iff_subsingleton_or_isPrimePow]
  rintro ⟨-, hsub | hpp⟩
  · have h01 : (Multiplicative.ofAdd (0 : ZMod 6)) = Multiplicative.ofAdd 1 :=
      Subsingleton.elim _ _
    exact absurd (Multiplicative.ofAdd.injective h01) (by decide)
  · have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hcard] at hpp; exact absurd hpp (by decide)

/-- In the classical quaternion group `QuaternionGroup 2` ($Q_8$, of order `8 = 2 ^ 3`), the
enhanced power graph coincides with the power graph. -/
theorem enhancedPowerGraph_eq_powerGraph_quaternionGroup_two :
    enhancedPowerGraph (QuaternionGroup 2) = powerGraph (QuaternionGroup 2) :=
  enhancedPowerGraph_eq_powerGraph_of_isPGroup Nat.prime_two
    (IsPGroup.of_card (n := 3) (QuaternionGroup.nat_card_two_pow 1))

/-- The cycle of the classical quaternion group `QuaternionGroup 2` ($Q_8$) equals its two-element
center `{1, QuaternionGroup.a 2}`. -/
theorem cyc_quaternionGroup_two :
    cyc (QuaternionGroup 2) = {1, QuaternionGroup.a 2} := by
  have hP : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (n := 3) (QuaternionGroup.nat_card_two_pow 1)
  ext q
  have hq : IsNonIsolatedInPowerGraphCompl q ↔
      q ≠ 1 ∧ q ≠ QuaternionGroup.a ((2 ^ 1 : ℕ) : ZMod (2 * 2 ^ 1)) :=
    QuaternionGroup.isNonIsolatedInPowerGraphCompl_two_pow_iff (k := 1) le_rfl (q := q)
  rw [← not_iff_not, ← isNonIsolatedInEnhancedPowerGraphCompl_iff_notMem_cyc,
    isNonIsolatedInEnhancedPowerGraphCompl_iff_of_isPGroup Nat.prime_two hP, hq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  rfl

end Witnesses
end Group

namespace QuaternionGroup
section Witnesses

/-- Positive witness on `QuaternionGroup 2` ($Q_8$): the generator `xa 0` of order `4` is
non-isolated in `(Group.powerGraph (QuaternionGroup 2))ᶜ`. -/
theorem isNonIsolatedInPowerGraphCompl_xa_zero_two :
    Group.IsNonIsolatedInPowerGraphCompl (xa (0 : ZMod 4) : QuaternionGroup 2) := by
  have h := isNonIsolatedInPowerGraphCompl_two_pow_iff (k := 1) le_rfl
    (q := (xa (0 : ZMod (2 * 2 ^ 1)) : QuaternionGroup (2 ^ 1)))
  exact h.mpr ⟨by decide, by decide⟩

/-- Negative witness on `QuaternionGroup 2` ($Q_8$): the unique central involution `a 2` is
isolated in `(Group.powerGraph (QuaternionGroup 2))ᶜ` despite being non-identity. -/
theorem not_isNonIsolatedInPowerGraphCompl_a_two :
    ¬ Group.IsNonIsolatedInPowerGraphCompl (a (2 : ZMod 4) : QuaternionGroup 2) := by
  have h := isNonIsolatedInPowerGraphCompl_two_pow_iff (k := 1) le_rfl
    (q := (a (2 : ZMod (2 * 2 ^ 1)) : QuaternionGroup (2 ^ 1)))
  exact fun hni ↦ (h.mp hni).2 rfl

/-- Boundary sharpness witness at `k = 0`: in `QuaternionGroup 1` (cyclic of order `4`), `xa 0` is
distinct from both `1` and `a 1` yet is isolated in `(Group.powerGraph (QuaternionGroup 1))ᶜ`,
showing that `1 ≤ k` is indispensable in `isNonIsolatedInPowerGraphCompl_two_pow_iff`. -/
theorem not_isNonIsolatedInPowerGraphCompl_xa_zero_one :
    ¬ Group.IsNonIsolatedInPowerGraphCompl (xa (0 : ZMod 2) : QuaternionGroup 1) := by
  intro hni
  have hne : Nonempty {g : QuaternionGroup 1 // Group.IsNonIsolatedInPowerGraphCompl g} :=
    ⟨⟨xa 0, hni⟩⟩
  rw [Group.nonempty_nonIsolatedPowerGraphCompl_iff] at hne
  exact hne ⟨quaternionGroup_one_isCyclic, 2, Nat.prime_two,
    IsPGroup.of_card (n := 2) (nat_card_two_pow 0)⟩

end Witnesses
end QuaternionGroup
