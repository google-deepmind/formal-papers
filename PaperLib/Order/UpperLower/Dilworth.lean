module

public import PaperLib.Order.UpperLower.CompactPoset

import TauCeti.Order.Chain

/-!
# Dilworth's Chain-Partition Theorem, Antichain-Width Duality, and Hitting Sets

Chain covers, chain partitions, minimum chain-cover number (`Order.minChainCover`), weak
antichain--chain-cover duality, Galvin's (1995) inductive proof of Dilworth's chain-partition
theorem on arbitrary finite subsets of a partially ordered set, global antichain-width duality on
finite partial orders bridged to `Order.antichainWidth` and `Order.HasBoundedAntichainWidth`, and
the hitting-set corollary for families of nonempty finite sets.

## Main declarations

- `Order.IsChainCover`, `Order.IsChainPartition`, `Order.HasChainCover`,
  `Order.HasChainPartition`, `Order.minChainCover`: finite chain covers, pairwise-disjoint nonempty
  chain partitions, bounded chain-cover/partition predicates, and minimum chain-cover cardinality.
- `Order.IsChainCover.exists_isChainPartition`, `Order.hasChainCover_iff_hasChainPartition`,
  `OrderIso.hasChainCover_iff`, `OrderIso.hasChainPartition_iff`, `OrderIso.minChainCover_eq`,
  `Order.card_le_card_of_isChainCover`, `Order.antichainWidth_le_card_of_isChainCover`,
  `Order.antichainWidth_le_minChainCover`: cover-to-partition refinement, order-isomorphism
  invariance, and weak duality.
- `Finset.exists_chain_partition_of_forall_antichain_le`: Dilworth's chain-partition theorem on
  any finite subset `s : Finset P` of an arbitrary partial order (no `[Fintype P]` assumption),
  proved by Galvin's induction on `s.card`.
- `Order.exists_chain_partition_of_hasBoundedAntichainWidth`,
  `Order.exists_chain_partition_card_eq_antichainWidth`,
  `Order.hasChainCover_iff_antichainWidth_le`, `Order.hasChainPartition_iff_antichainWidth_le`,
  `Order.minChainCover_eq_antichainWidth`: global Dilworth duality on finite partial orders.
- `Finset.exists_hitting_set_of_forall_antichain_le`,
  `Finset.exists_subset_hitting_set_of_forall_antichain_le`: hitting-set corollaries for finite
  families of nonempty finite sets with bounded inclusion-antichain cardinality.

## References

* Sean McGuinness, *Skew circuits and circumference in a binary matroid*, arXiv:2406.13861
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-! ### Chain covers, chain partitions, and weak duality -/

section ChainCoverDefs

variable (P : Type*) [LE P]

/-- A finite family `𝒞` of finite subsets of `P` is a *chain cover* of `P` if every `C ∈ 𝒞` is a
chain and every element of `P` belongs to at least one `C ∈ 𝒞`. -/
def IsChainCover (𝒞 : Finset (Finset P)) : Prop :=
  (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧ ∀ x : P, ∃ C ∈ 𝒞, x ∈ C

/-- Definitional characterization of `Order.IsChainCover`. -/
theorem isChainCover_def (𝒞 : Finset (Finset P)) :
    IsChainCover P 𝒞 ↔
      (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧ ∀ x : P, ∃ C ∈ 𝒞, x ∈ C := Iff.rfl

@[simp, grind =] lemma isChainCover_iff (𝒞 : Finset (Finset P)) :
    IsChainCover P 𝒞 ↔
      (∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P)) ∧ ∀ x : P, ∃ C ∈ 𝒞, x ∈ C := Iff.rfl

/-- A finite family `𝒞` of finite subsets of `P` is a *chain partition* of `P` if every `C ∈ 𝒞` is
a nonempty chain, distinct members of `𝒞` are disjoint, and `𝒞` covers `P`. -/
def IsChainPartition (𝒞 : Finset (Finset P)) : Prop :=
  (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set P)) ∧
    (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ C ∈ 𝒞, x ∈ C

/-- Definitional characterization of `Order.IsChainPartition`. -/
theorem isChainPartition_def (𝒞 : Finset (Finset P)) :
    IsChainPartition P 𝒞 ↔
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set P)) ∧
        (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ C ∈ 𝒞, x ∈ C := Iff.rfl

@[simp, grind =] lemma isChainPartition_iff (𝒞 : Finset (Finset P)) :
    IsChainPartition P 𝒞 ↔
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set P)) ∧
        (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ C ∈ 𝒞, x ∈ C := Iff.rfl

/-- `P` admits a chain cover of cardinality at most `k`. -/
def HasChainCover (k : ℕ) : Prop :=
  ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ k ∧ IsChainCover P 𝒞

/-- Definitional characterization of `Order.HasChainCover`. -/
theorem hasChainCover_def (k : ℕ) :
    HasChainCover P k ↔ ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ k ∧ IsChainCover P 𝒞 := Iff.rfl

@[simp, grind =] lemma hasChainCover_iff (k : ℕ) :
    HasChainCover P k ↔ ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ k ∧ IsChainCover P 𝒞 := Iff.rfl

/-- `P` admits a chain partition of cardinality at most `k`. -/
def HasChainPartition (k : ℕ) : Prop :=
  ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ k ∧ IsChainPartition P 𝒞

/-- Definitional characterization of `Order.HasChainPartition`. -/
theorem hasChainPartition_def (k : ℕ) :
    HasChainPartition P k ↔ ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ k ∧ IsChainPartition P 𝒞 := Iff.rfl

@[simp, grind =] lemma hasChainPartition_iff (k : ℕ) :
    HasChainPartition P k ↔ ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ k ∧ IsChainPartition P 𝒞 := Iff.rfl

/-- The minimum cardinality of a finite chain cover of `P` (defaulting to `0` if no finite chain
cover exists). -/
noncomputable def minChainCover : ℕ :=
  sInf {k : ℕ | HasChainCover P k}

/-- Definitional characterization of `Order.minChainCover`. -/
theorem minChainCover_def : minChainCover P = sInf {k : ℕ | HasChainCover P k} := rfl

end ChainCoverDefs

section ChainCoverAPI

variable {P Q : Type*} [LE P] [LE Q]

/-- Every chain partition is a chain cover. -/
theorem IsChainPartition.isChainCover {𝒞 : Finset (Finset P)} (h : IsChainPartition P 𝒞) :
    IsChainCover P 𝒞 :=
  ⟨fun C hC ↦ (h.1 C hC).2, h.2.2⟩

/-- In a chain partition of `P`, every element `x : P` belongs to a unique chain in `𝒞`. -/
theorem IsChainPartition.exists_unique_mem {𝒞 : Finset (Finset P)} (h : IsChainPartition P 𝒞)
    (x : P) : ∃! C : Finset P, C ∈ 𝒞 ∧ x ∈ C := by
  obtain ⟨C, hC, hxC⟩ := h.2.2 x
  refine ⟨C, ⟨hC, hxC⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.2.1 hD hC hne) hxD hxC

/-- `Order.HasChainCover` is monotone in the cardinality bound. -/
theorem HasChainCover.mono {k m : ℕ} (h : HasChainCover P k) (hkm : k ≤ m) :
    HasChainCover P m :=
  let ⟨𝒞, hcard, hcov⟩ := h
  ⟨𝒞, hcard.trans hkm, hcov⟩

/-- `Order.HasChainPartition` is monotone in the cardinality bound. -/
theorem HasChainPartition.mono {k m : ℕ} (h : HasChainPartition P k) (hkm : k ≤ m) :
    HasChainPartition P m :=
  let ⟨𝒞, hcard, hpart⟩ := h
  ⟨𝒞, hcard.trans hkm, hpart⟩

/-- Every bounded chain partition yields a bounded chain cover of the same size. -/
theorem HasChainPartition.hasChainCover {k : ℕ} (h : HasChainPartition P k) :
    HasChainCover P k :=
  let ⟨𝒞, hcard, hpart⟩ := h
  ⟨𝒞, hcard, hpart.isChainCover⟩

private lemma isChain_image_orderIso (e : P ≃o Q) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) :
    IsChain (· ≤ ·) ((by classical exact C.image e : Finset Q) : Set Q) := by
  classical
  rw [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  rcases hC ha hb (fun h ↦ hne (congrArg e h)) with hle | hle
  · exact Or.inl (e.map_rel_iff.mpr hle)
  · exact Or.inr (e.map_rel_iff.mpr hle)

private lemma hasChainCover_of_orderIso (e : P ≃o Q) {k : ℕ} (h : HasChainCover P k) :
    HasChainCover Q k := by
  classical
  obtain ⟨𝒞, hcard, hchain, hcov⟩ := h
  refine ⟨𝒞.image (fun C ↦ C.image e), Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro D hD
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    exact isChain_image_orderIso e (hchain C hC)
  · intro y
    obtain ⟨C, hC, hy⟩ := hcov (e.symm y)
    refine ⟨C.image e, Finset.mem_image_of_mem _ hC, Finset.mem_image.mpr ⟨e.symm y, hy, ?_⟩⟩
    exact e.apply_symm_apply y

/-- Existence of a chain cover of size at most `k` is invariant under order isomorphism. -/
theorem _root_.OrderIso.hasChainCover_iff (e : P ≃o Q) (k : ℕ) :
    HasChainCover P k ↔ HasChainCover Q k :=
  ⟨hasChainCover_of_orderIso e, hasChainCover_of_orderIso e.symm⟩

private lemma hasChainPartition_of_orderIso (e : P ≃o Q) {k : ℕ} (h : HasChainPartition P k) :
    HasChainPartition Q k := by
  classical
  obtain ⟨𝒞, hcard, hmem, hdisj, hcov⟩ := h
  refine ⟨𝒞.image (fun C ↦ C.image e), Finset.card_image_le.trans hcard, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    exact ⟨(hmem C hC).1.image e, isChain_image_orderIso e (hmem C hC).2⟩
  · intro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hD₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hD₂
    have hCne : C₁ ≠ C₂ := fun heq ↦ hne (heq ▸ rfl)
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy₂
    exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hCne) ha (e.injective hab ▸ hb)
  · intro y
    obtain ⟨C, hC, hy⟩ := hcov (e.symm y)
    refine ⟨C.image e, Finset.mem_image_of_mem _ hC, Finset.mem_image.mpr ⟨e.symm y, hy, ?_⟩⟩
    exact e.apply_symm_apply y

/-- Existence of a chain partition of size at most `k` is invariant under order isomorphism. -/
theorem _root_.OrderIso.hasChainPartition_iff (e : P ≃o Q) (k : ℕ) :
    HasChainPartition P k ↔ HasChainPartition Q k :=
  ⟨hasChainPartition_of_orderIso e, hasChainPartition_of_orderIso e.symm⟩

/-- `Order.minChainCover` is invariant under order isomorphism. -/
theorem _root_.OrderIso.minChainCover_eq (e : P ≃o Q) : minChainCover P = minChainCover Q := by
  simp only [minChainCover_def]
  congr 1
  ext k
  exact e.hasChainCover_iff k

/-- Every finite chain cover of `P` can be refined, by trimming overlaps and discarding empty
chains, into a chain partition of `P` of at most the same cardinality. -/
theorem IsChainCover.exists_isChainPartition {𝒞 : Finset (Finset P)} (h𝒞 : IsChainCover P 𝒞) :
    ∃ 𝒟 : Finset (Finset P), 𝒟.card ≤ 𝒞.card ∧ IsChainPartition P 𝒟 := by
  classical
  obtain ⟨hchain, hcov⟩ := h𝒞
  let e : Fin 𝒞.card ≃ {C : Finset P // C ∈ 𝒞} :=
    (Fin.castOrderIso (Fintype.card_coe 𝒞).symm).toEquiv.trans
      (Fintype.equivFin {C : Finset P // C ∈ 𝒞}).symm
  let f : Fin 𝒞.card → Finset P := fun i ↦ (e i).val
  let D : Fin 𝒞.card → Finset P := fun i ↦
    f i \ (Finset.univ.filter (· < i)).biUnion f
  have hD_sub : ∀ i, D i ⊆ f i := fun _ ↦ Finset.sdiff_subset
  have hD_disj : ∀ {i j : Fin 𝒞.card}, i ≠ j → Disjoint (D i) (D j) := by
    have hlt : ∀ {i j : Fin 𝒞.card}, i < j → Disjoint (D i) (D j) := fun {i j} hij ↦ by
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hxf : x ∈ f i := hD_sub i hxi
      have hnot : x ∉ (Finset.univ.filter (· < j)).biUnion f := (Finset.mem_sdiff.mp hxj).2
      exact hnot (Finset.mem_biUnion.mpr ⟨i, by simp [hij], hxf⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  let 𝒟 : Finset (Finset P) := (Finset.univ.image D).filter Finset.Nonempty
  refine ⟨𝒟, ?_, ?_, ?_, ?_⟩
  · calc 𝒟.card ≤ (Finset.univ.image D).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin 𝒞.card)).card := Finset.card_image_le
      _ = 𝒞.card := by simp
  · intro C hC
    obtain ⟨hCimg, hCne⟩ := Finset.mem_filter.mp hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hCimg
    exact ⟨hCne, (hchain (f i) (e i).property).mono (Finset.coe_subset.mpr (hD_sub i))⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1
    exact hD_disj fun hij ↦ hne (hij ▸ rfl)
  · intro x
    obtain ⟨C, hC, hxC⟩ := hcov x
    let S : Finset (Fin 𝒞.card) := Finset.univ.filter (fun i ↦ x ∈ f i)
    have hSne : S.Nonempty := ⟨e.symm ⟨C, hC⟩, by simp [S, f, hxC]⟩
    let i₀ : Fin 𝒞.card := S.min' hSne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
    have hxD : x ∈ D i₀ := by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi₀_mem).2, fun hmem ↦ ?_⟩
      obtain ⟨j, hjlt, hxj⟩ := Finset.mem_biUnion.mp hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      exact not_lt_of_ge (Finset.min'_le S j hjS) (Finset.mem_filter.mp hjlt).2
    refine ⟨D i₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem D (Finset.mem_univ i₀), ⟨x, hxD⟩⟩,
      hxD⟩

/-- `P` admits a chain cover of size at most `k` if and only if `P` admits a chain partition of
size at most `k`. -/
theorem hasChainCover_iff_hasChainPartition (P : Type*) [LE P] (k : ℕ) :
    HasChainCover P k ↔ HasChainPartition P k :=
  ⟨fun ⟨_, hcard, hcov⟩ ↦
    let ⟨𝒟, h𝒟card, h𝒟part⟩ := hcov.exists_isChainPartition
    ⟨𝒟, h𝒟card.trans hcard, h𝒟part⟩,
   HasChainPartition.hasChainCover⟩

private lemma card_le_card_of_subset_chain_cover {s A : Finset P} {𝒞 : Finset (Finset P)}
    (hAs : A ⊆ s) (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hchain : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P))
    (hcov : ∀ x ∈ s, ∃ C ∈ 𝒞, x ∈ C) : A.card ≤ 𝒞.card := by
  classical
  let pick : {x : P // x ∈ A} → Finset P := fun x ↦ (hcov x.val (hAs x.property)).choose
  have hpick_mem : ∀ x : {x : P // x ∈ A}, pick x ∈ 𝒞 :=
    fun x ↦ (hcov x.val (hAs x.property)).choose_spec.1
  have hpick_in : ∀ x : {x : P // x ∈ A}, x.val ∈ pick x :=
    fun x ↦ (hcov x.val (hAs x.property)).choose_spec.2
  have hinj : Function.Injective pick := fun x y hxy ↦ by
    by_contra hne
    have hne' : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have hch := hchain (pick x) (hpick_mem x)
    have hyin : y.val ∈ pick x := hxy ▸ hpick_in y
    rcases hch (hpick_in x) hyin hne' with hle | hle
    · exact hA x.property y.property hne' hle
    · exact hA y.property x.property hne'.symm hle
  have hsub : (Finset.univ.image pick) ⊆ 𝒞 := fun C hC ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    exact hpick_mem x
  calc A.card = Fintype.card {x : P // x ∈ A} := (Fintype.card_coe A).symm
    _ = (Finset.univ.image pick).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ 𝒞.card := Finset.card_le_card hsub

/-- Weak duality: every finite antichain in `P` has cardinality at most the size of any chain
cover of `P`. -/
theorem card_le_card_of_isChainCover {A : Finset P} {𝒞 : Finset (Finset P)}
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (h𝒞 : IsChainCover P 𝒞) : A.card ≤ 𝒞.card :=
  card_le_card_of_subset_chain_cover (Finset.Subset.refl A) hA h𝒞.1 (fun x _ ↦ h𝒞.2 x)

end ChainCoverAPI

section MinChainCoverFinite

variable (P : Type*) [LE P]

/-- Every finite carrier `P` is partitioned into singletons, giving
`Order.HasChainPartition P (Fintype.card P)`. -/
theorem hasChainPartition_card [Fintype P] : HasChainPartition P (Fintype.card P) := by
  classical
  refine ⟨Finset.univ.image (fun x : P ↦ ({x} : Finset P)), ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro C hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨Finset.singleton_nonempty x, by simp⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hC₂
    exact Finset.disjoint_singleton.mpr fun hxy ↦ hne (hxy ▸ rfl)
  · intro x
    exact ⟨{x}, Finset.mem_image_of_mem _ (Finset.mem_univ x), Finset.mem_singleton_self x⟩

/-- Every finite carrier `P` admits a chain cover of cardinality at most `Fintype.card P`. -/
theorem hasChainCover_card [Fintype P] : HasChainCover P (Fintype.card P) :=
  (hasChainPartition_card P).hasChainCover

/-- On a finite carrier `P`, `Order.minChainCover P` is achieved by an actual chain cover of `P`. -/
theorem hasChainCover_minChainCover [Finite P] : HasChainCover P (minChainCover P) := by
  have := Fintype.ofFinite P
  exact Nat.sInf_mem (s := {k : ℕ | HasChainCover P k}) ⟨Fintype.card P, hasChainCover_card P⟩

/-- On a finite carrier `P`, `Order.minChainCover P ≤ k` iff `Order.HasChainCover P k`. -/
theorem minChainCover_le_iff [Finite P] (k : ℕ) : minChainCover P ≤ k ↔ HasChainCover P k :=
  ⟨fun h ↦ (hasChainCover_minChainCover P).mono h, fun h ↦ Nat.sInf_le h⟩

/-- `Order.minChainCover P` is bounded above by `Fintype.card P`. -/
theorem minChainCover_le_card [Fintype P] : minChainCover P ≤ Fintype.card P :=
  (minChainCover_le_iff P _).mpr (hasChainCover_card P)

end MinChainCoverFinite

section WeakDualityWidth

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Weak duality for `Order.antichainWidth`: any chain cover of `P` has cardinality at least
`Order.antichainWidth P`. -/
theorem antichainWidth_le_card_of_isChainCover {𝒞 : Finset (Finset P)} (h𝒞 : IsChainCover P 𝒞) :
    antichainWidth P ≤ 𝒞.card := by
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth P
  rw [← hcard]
  exact card_le_card_of_isChainCover hA h𝒞

variable (P) in
/-- Weak duality: `Order.antichainWidth P ≤ Order.minChainCover P`. -/
theorem antichainWidth_le_minChainCover : antichainWidth P ≤ minChainCover P := by
  obtain ⟨𝒞, hcard, hcov⟩ := hasChainCover_minChainCover P
  exact (antichainWidth_le_card_of_isChainCover hcov).trans hcard

end WeakDualityWidth

end Order

/-! ### Dilworth's chain-partition theorem on arbitrary finite subsets (Galvin 1995) -/

section DilworthFinset

private lemma exists_mem_of_tight_antichain {P : Type*} [LE P] {s A : Finset P}
    {𝒞 : Finset (Finset P)} (hAs : A ⊆ s) (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hchain : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set P))
    (hcov : ∀ x ∈ s, ∃ C ∈ 𝒞, x ∈ C) (hcard : A.card = 𝒞.card) :
    ∀ C ∈ 𝒞, ∃ a ∈ A, a ∈ C := by
  classical
  let pick : {x : P // x ∈ A} → Finset P := fun x ↦ (hcov x.val (hAs x.property)).choose
  have hpick_mem : ∀ x : {x : P // x ∈ A}, pick x ∈ 𝒞 :=
    fun x ↦ (hcov x.val (hAs x.property)).choose_spec.1
  have hpick_in : ∀ x : {x : P // x ∈ A}, x.val ∈ pick x :=
    fun x ↦ (hcov x.val (hAs x.property)).choose_spec.2
  have hinj : Function.Injective pick := fun x y hxy ↦ by
    by_contra hne
    have hne' : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have hch := hchain (pick x) (hpick_mem x)
    have hyin : y.val ∈ pick x := hxy ▸ hpick_in y
    rcases hch (hpick_in x) hyin hne' with hle | hle
    · exact hA x.property y.property hne' hle
    · exact hA y.property x.property hne'.symm hle
  have hsub : (Finset.univ.image pick) ⊆ 𝒞 := fun C hC ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    exact hpick_mem x
  have hcard_img : (Finset.univ.image pick).card = 𝒞.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
  have heq : Finset.univ.image pick = 𝒞 := Finset.eq_of_subset_of_card_le hsub hcard_img.ge
  intro C hC
  rw [← heq] at hC
  obtain ⟨⟨x, hxA⟩, -, rfl⟩ := Finset.mem_image.mp hC
  exact ⟨x, hxA, hpick_in ⟨x, hxA⟩⟩

private lemma isChain_insert_filter_le {P : Type*} [PartialOrder P] [DecidableEq P]
    {C : Finset P} {m a : P} [DecidablePred (· ≤ m)]
    (hC : IsChain (· ≤ ·) (C : Set P)) (hma : m ≤ a) :
    IsChain (· ≤ ·) ((insert a (C.filter (· ≤ m)) : Finset P) : Set P) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter] at hx hy
  rcases hx with rfl | ⟨hxC, hxm⟩ <;> rcases hy with rfl | ⟨hyC, hym⟩
  · exact (hxy rfl).elim
  · exact Or.inr (hym.trans hma)
  · exact Or.inl (hxm.trans hma)
  · exact hC hxC hyC hxy

private lemma isAntichain_image_greatest {P : Type*} [PartialOrder P] [DecidableEq P]
    {s' : Finset P} {𝒞' : Finset (Finset P)} {k : ℕ} {m : Finset P → P}
    (h𝒞'_disj : (𝒞' : Set (Finset P)).PairwiseDisjoint id)
    (hmeet : ∀ {A : Finset P}, A ⊆ s' → IsAntichain (· ≤ ·) (A : Set P) → A.card = k →
      ∀ C ∈ 𝒞', ∃ x ∈ A, x ∈ C)
    (hm_mem : ∀ {C : Finset P}, C ∈ 𝒞' → m C ∈ C)
    (hm_anti : ∀ {C : Finset P}, C ∈ 𝒞' →
      ∃ A : Finset P, A ⊆ s' ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = k ∧ m C ∈ A)
    (hm_ge : ∀ {C : Finset P}, C ∈ 𝒞' → ∀ {x : P}, x ∈ C →
      (∃ A : Finset P, A ⊆ s' ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = k ∧ x ∈ A) →
        x ≤ m C) :
    IsAntichain (· ≤ ·) ((𝒞'.image m : Finset P) : Set P) := by
  intro x hx y hy hxy hle
  obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have hCne : C₁ ≠ C₂ := fun h ↦ hxy (h ▸ rfl)
  obtain ⟨A, hAs', hA, hAcard, hm₂A⟩ := hm_anti hC₂
  obtain ⟨z, hzA, hzC₁⟩ := hmeet hAs' hA hAcard C₁ hC₁
  have hz_le : z ≤ m C₂ := (hm_ge hC₁ hzC₁ ⟨A, hAs', hA, hAcard, hzA⟩).trans hle
  have hzeq : z = m C₂ := by
    by_contra hzne
    exact hA hzA hm₂A hzne hz_le
  exact Finset.disjoint_left.mp (h𝒞'_disj hC₁ hC₂ hCne) (hzeq ▸ hzC₁) (hm_mem hC₂)

/-- **Dilworth's chain-partition theorem** on an arbitrary finite subset `s` of a partially ordered
set `P` (Galvin's 1995 inductive proof): if every antichain `A ⊆ s` has cardinality at most `w`,
then `s` can be partitioned into at most `w` nonempty pairwise-disjoint chains. -/
theorem Finset.exists_chain_partition_of_forall_antichain_le {P : Type*} [PartialOrder P]
    [DecidableEq P] (s : Finset P) {w : ℕ}
    (hw : ∀ A : Finset P, A ⊆ s → IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) :
    ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ w ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
      (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧
      𝒞.biUnion id = s := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s w with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Nat.zero_le w, by simp, by simp, by simp⟩
    obtain ⟨a, ha_max⟩ := s.finite_toSet.exists_maximal (Finset.coe_nonempty.mpr hs)
    have ha : a ∈ s := ha_max.prop
    let s' : Finset P := s.erase a
    have hs'_sub : s' ⊆ s := Finset.erase_subset a s
    have hs'_lt : s'.card < n := hn ▸ Finset.card_erase_lt_of_mem ha
    let 𝒜s' : Finset (Finset P) := s'.powerset.filter (fun A ↦ IsAntichain (· ≤ ·) (A : Set P))
    have h𝒜_ne : 𝒜s'.Nonempty := ⟨∅, by simp [𝒜s']⟩
    obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := 𝒜s'.exists_max_image Finset.card h𝒜_ne
    let k : ℕ := A₀.card
    have hA₀_sub : A₀ ⊆ s' := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₀_mem).1
    have hA₀_anti : IsAntichain (· ≤ ·) (A₀ : Set P) := (Finset.mem_filter.mp hA₀_mem).2
    have hk_bound : ∀ A : Finset P, A ⊆ s' → IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ k :=
      fun A hAs' hA ↦ hA₀_max A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAs', hA⟩)
    have hk_le_w : k ≤ w := hw A₀ (hA₀_sub.trans hs'_sub) hA₀_anti
    obtain ⟨𝒞', h𝒞'_card_le, h𝒞'_mem, h𝒞'_disj, h𝒞'_union⟩ :=
      ih s'.card hs'_lt s' hk_bound rfl
    have h𝒞'_cov : ∀ x ∈ s', ∃ C ∈ 𝒞', x ∈ C := fun x hx ↦ by
      rw [← h𝒞'_union, Finset.mem_biUnion] at hx
      exact hx
    have h𝒞'_card : 𝒞'.card = k := le_antisymm h𝒞'_card_le
      (Order.card_le_card_of_subset_chain_cover hA₀_sub hA₀_anti
        (fun C hC ↦ (h𝒞'_mem C hC).2.2) h𝒞'_cov)
    have hmeet : ∀ {A : Finset P}, A ⊆ s' → IsAntichain (· ≤ ·) (A : Set P) → A.card = k →
        ∀ C ∈ 𝒞', ∃ x ∈ A, x ∈ C := fun hAs' hA hAcard ↦
      exists_mem_of_tight_antichain hAs' hA (fun C hC ↦ (h𝒞'_mem C hC).2.2) h𝒞'_cov
        (hAcard.trans h𝒞'_card.symm)
    let inMaxAnti (x : P) : Prop :=
      ∃ A : Finset P, A ⊆ s' ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = k ∧ x ∈ A
    have hm_exists : ∀ C ∈ 𝒞', ∃ x : P, IsGreatest ((C.filter inMaxAnti : Finset P) : Set P) x := by
      intro C hC
      obtain ⟨x₀, hx₀A, hx₀C⟩ := hmeet hA₀_sub hA₀_anti rfl C hC
      have hTne : ((C.filter inMaxAnti : Finset P) : Set P).Nonempty :=
        ⟨x₀, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx₀C, A₀, hA₀_sub, hA₀_anti, rfl, hx₀A⟩)⟩
      have hTch : IsChain (· ≤ ·) ((C.filter inMaxAnti : Finset P) : Set P) :=
        (h𝒞'_mem C hC).2.2.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      exact hTch.exists_isGreatest (C.filter inMaxAnti).finite_toSet hTne
    let m : Finset P → P := fun C ↦ if hC : C ∈ 𝒞' then (hm_exists C hC).choose else a
    have hm_spec : ∀ {C : Finset P} (hC : C ∈ 𝒞'),
        IsGreatest ((C.filter inMaxAnti : Finset P) : Set P) (m C) := fun {C} hC ↦ by
      simpa only [m, dite_eq_left hC] using (hm_exists C hC).choose_spec
    have hm_mem : ∀ {C : Finset P}, C ∈ 𝒞' → m C ∈ C := fun hC ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp (hm_spec hC).1)).1
    have hm_anti : ∀ {C : Finset P}, C ∈ 𝒞' → inMaxAnti (m C) := fun hC ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp (hm_spec hC).1)).2
    have hm_ge : ∀ {C : Finset P}, C ∈ 𝒞' → ∀ {x : P}, x ∈ C → inMaxAnti x → x ≤ m C :=
      fun {_} hC {_} hxC hxi ↦
        (hm_spec hC).2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxC, hxi⟩))
    by_cases hcmp : ∃ C₀ ∈ 𝒞', m C₀ ≤ a
    · obtain ⟨C₀, hC₀, hmC₀_le⟩ := hcmp
      have hk_pos : 1 ≤ k := by
        rw [← h𝒞'_card]; exact Finset.card_pos.mpr ⟨C₀, hC₀⟩
      let K : Finset P := insert a (C₀.filter (· ≤ m C₀))
      have hK_sub : K ⊆ s := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha
        · exact hs'_sub ((h𝒞'_mem C₀ hC₀).2.1 (Finset.mem_filter.mp hx').1)
      let s'' : Finset P := s \ K
      have hs''_sub_s' : s'' ⊆ s' := fun x hx ↦ by
        obtain ⟨hxs, hxK⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_erase.mpr ⟨fun hxa ↦ hxK (hxa ▸ Finset.mem_insert_self a _), hxs⟩
      have hs''_lt : s''.card < n := lt_of_le_of_lt (Finset.card_le_card hs''_sub_s') hs'_lt
      have hs''_bound : ∀ A : Finset P, A ⊆ s'' → IsAntichain (· ≤ ·) (A : Set P) →
          A.card ≤ k - 1 := by
        intro A hAs'' hA
        have hAs' : A ⊆ s' := hAs''.trans hs''_sub_s'
        have hAle : A.card ≤ k := hk_bound A hAs' hA
        by_contra hgt
        have hAeq : A.card = k := by omega
        obtain ⟨x, hxA, hxC₀⟩ := hmeet hAs' hA hAeq C₀ hC₀
        have hxK : x ∈ K := Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hxC₀, hm_ge hC₀ hxC₀ ⟨A, hAs', hA, hAeq, hxA⟩⟩)
        exact (Finset.mem_sdiff.mp (hAs'' hxA)).2 hxK
      obtain ⟨𝒞'', h𝒞''_card, h𝒞''_mem, h𝒞''_disj, h𝒞''_union⟩ :=
        ih s''.card hs''_lt s'' hs''_bound rfl
      have hK_not_mem : K ∉ 𝒞'' := fun hKmem ↦
        (Finset.mem_sdiff.mp ((h𝒞''_mem K hKmem).2.1 (Finset.mem_insert_self a _))).2
          (Finset.mem_insert_self a _)
      refine ⟨insert K 𝒞'', ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hK_not_mem]; omega
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC''
        · exact ⟨⟨a, Finset.mem_insert_self a _⟩, hK_sub,
            isChain_insert_filter_le (h𝒞'_mem C₀ hC₀).2.2 hmC₀_le⟩
        · obtain ⟨hne, hsub, hch⟩ := h𝒞''_mem C hC''
          exact ⟨hne, hsub.trans Finset.sdiff_subset, hch⟩
      · rw [Finset.coe_insert]
        refine h𝒞''_disj.insert fun C hC _ ↦ Finset.disjoint_left.mpr fun x hxK hxC ↦
          (Finset.mem_sdiff.mp ((h𝒞''_mem C hC).2.1 hxC)).2 hxK
      · rw [Finset.biUnion_insert, id_eq, h𝒞''_union, Finset.union_sdiff_of_subset hK_sub]
    · push Not at hcmp
      let M : Finset P := 𝒞'.image m
      have hm_injOn : Set.InjOn m (𝒞' : Set (Finset P)) := fun C₁ hC₁ C₂ hC₂ heq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (h𝒞'_disj hC₁ hC₂ hne) (hm_mem hC₁) (heq ▸ hm_mem hC₂)
      have hM_card : M.card = k := by
        rw [Finset.card_image_of_injOn hm_injOn, h𝒞'_card]
      have hM_sub_s' : M ⊆ s' := fun x hx ↦ by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
        exact (h𝒞'_mem C hC).2.1 (hm_mem hC)
      have hM_anti : IsAntichain (· ≤ ·) (M : Set P) :=
        isAntichain_image_greatest h𝒞'_disj hmeet hm_mem hm_anti hm_ge
      have ha_not_M : a ∉ M := fun haM ↦ (Finset.mem_erase.mp (hM_sub_s' haM)).1 rfl
      have haM_anti : IsAntichain (· ≤ ·) ((insert a M : Finset P) : Set P) := by
        intro x hx y hy hxy hle
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxM <;> rcases hy with hy_eq | hyM
        · exact hxy hy_eq.symm
        · exact hxy (le_antisymm hle (ha_max.le_of_ge (hs'_sub (hM_sub_s' hyM)) hle))
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hxM
          exact hcmp C hC (hy_eq ▸ hle)
        · exact hM_anti hxM hyM hxy hle
      have hk1_le_w : k + 1 ≤ w := by
        have hcard_le := hw (insert a M)
          (Finset.insert_subset ha (hM_sub_s'.trans hs'_sub)) haM_anti
        rw [Finset.card_insert_of_notMem ha_not_M, hM_card] at hcard_le
        exact hcard_le
      have hsing_not_mem : ({a} : Finset P) ∉ 𝒞' := fun hmem ↦
        (Finset.mem_erase.mp ((h𝒞'_mem {a} hmem).2.1 (Finset.mem_singleton_self a))).1 rfl
      refine ⟨insert {a} 𝒞', ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hsing_not_mem, h𝒞'_card]; exact hk1_le_w
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr ha, by simp⟩
        · obtain ⟨hne, hsub, hch⟩ := h𝒞'_mem C hC'
          exact ⟨hne, hsub.trans hs'_sub, hch⟩
      · rw [Finset.coe_insert]
        refine h𝒞'_disj.insert fun C hC _ ↦ Finset.disjoint_singleton_left.mpr fun haC ↦
          (Finset.mem_erase.mp ((h𝒞'_mem C hC).2.1 haC)).1 rfl
      · rw [Finset.biUnion_insert, id_eq, h𝒞'_union, Finset.singleton_union,
          Finset.insert_erase ha]

end DilworthFinset

/-! ### Global Dilworth duality on finite partial orders -/

namespace Order

section DilworthFinite

/-- **Dilworth's theorem** (bounded-width form): if a finite partial order `P` satisfies
`Order.HasBoundedAntichainWidth P w`, then `P` admits a chain partition of size at most `w`. -/
theorem exists_chain_partition_of_hasBoundedAntichainWidth {P : Type*} [PartialOrder P] [Finite P]
    {w : ℕ} (hw : HasBoundedAntichainWidth P w) :
    ∃ 𝒞 : Finset (Finset P), 𝒞.card ≤ w ∧ IsChainPartition P 𝒞 := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨𝒞, hcard, hmem, hdisj, hunion⟩ :=
    Finset.exists_chain_partition_of_forall_antichain_le (Finset.univ : Finset P)
      (fun A _ hA ↦ hw A hA)
  refine ⟨𝒞, hcard, fun C hC ↦ ⟨(hmem C hC).1, (hmem C hC).2.2⟩, hdisj, fun x ↦ ?_⟩
  have hx : x ∈ 𝒞.biUnion id := hunion.symm ▸ Finset.mem_univ x
  exact Finset.mem_biUnion.mp hx

end DilworthFinite

section DilworthFinitePoset

variable {P : Type*} [PartialOrder P] [Fintype P]

variable (P) in
/-- **Dilworth's theorem** (exact-width form): every finite partial order `P` admits a chain
partition of cardinality exactly `Order.antichainWidth P`. -/
theorem exists_chain_partition_card_eq_antichainWidth :
    ∃ 𝒞 : Finset (Finset P), 𝒞.card = antichainWidth P ∧ IsChainPartition P 𝒞 := by
  obtain ⟨𝒞, hcard, hpart⟩ :=
    exists_chain_partition_of_hasBoundedAntichainWidth
      ((antichainWidth_le_iff (P := P) _).mp le_rfl)
  exact ⟨𝒞, le_antisymm hcard (antichainWidth_le_card_of_isChainCover hpart.isChainCover), hpart⟩

variable (P) in
/-- `Order.HasChainCover P w` holds if and only if `Order.antichainWidth P ≤ w`. -/
theorem hasChainCover_iff_antichainWidth_le (w : ℕ) :
    HasChainCover P w ↔ antichainWidth P ≤ w :=
  ⟨fun ⟨_, hcard, hcov⟩ ↦ (antichainWidth_le_card_of_isChainCover hcov).trans hcard,
   fun hw ↦
    let ⟨𝒞, hcard, hpart⟩ :=
      exists_chain_partition_of_hasBoundedAntichainWidth ((antichainWidth_le_iff w).mp hw)
    ⟨𝒞, hcard, hpart.isChainCover⟩⟩

variable (P) in
/-- `Order.HasChainPartition P w` holds if and only if `Order.antichainWidth P ≤ w`. -/
theorem hasChainPartition_iff_antichainWidth_le (w : ℕ) :
    HasChainPartition P w ↔ antichainWidth P ≤ w :=
  (hasChainCover_iff_hasChainPartition P w).symm.trans (hasChainCover_iff_antichainWidth_le P w)

variable (P) in
/-- **Dilworth's min--max duality**: the minimum cardinality of a chain cover of a finite partial
order equals its antichain width. -/
theorem minChainCover_eq_antichainWidth : minChainCover P = antichainWidth P :=
  le_antisymm
    ((minChainCover_le_iff P _).mpr ((hasChainCover_iff_antichainWidth_le P _).mpr le_rfl))
    (antichainWidth_le_minChainCover P)

end DilworthFinitePoset

end Order

/-! ### Hitting-set corollary for finite families of nonempty finite sets -/

section HittingSetCorollary

/-- **Hitting-set corollary of Dilworth's theorem**: if `ℱ` is a finite family of nonempty finite
sets whose inclusion-antichains all have cardinality at most `w`, then there exists a hitting set
`S` of cardinality at most `w`, supported in `⋃ A ∈ ℱ, A`, meeting every `A ∈ ℱ`. -/
theorem Finset.exists_hitting_set_of_forall_antichain_le {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (hne : ∀ A ∈ ℱ, A.Nonempty) {w : ℕ}
    (hw : ∀ 𝒜 : Finset (Finset α), 𝒜 ⊆ ℱ → IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)) →
      𝒜.card ≤ w) :
    ∃ S : Finset α, S.card ≤ w ∧ (∀ x ∈ S, ∃ A ∈ ℱ, x ∈ A) ∧ ∀ A ∈ ℱ, (A ∩ S).Nonempty := by
  obtain ⟨𝒞, hcard, hmem, -, hunion⟩ :=
    Finset.exists_chain_partition_of_forall_antichain_le ℱ hw
  have hleast : ∀ C ∈ 𝒞, ∃ B : Finset α, IsLeast (C : Set (Finset α)) B := fun C hC ↦
    (hmem C hC).2.2.exists_isLeast C.finite_toSet (Finset.coe_nonempty.mpr (hmem C hC).1)
  let minSet : {C : Finset (Finset α) // C ∈ 𝒞} → Finset α :=
      fun C ↦ (hleast C.val C.property).choose
  have hminSet_spec : ∀ C : {C : Finset (Finset α) // C ∈ 𝒞},
      IsLeast (C.val : Set (Finset α)) (minSet C) := fun C ↦ (hleast C.val C.property).choose_spec
  have hminSet_ne : ∀ C : {C : Finset (Finset α) // C ∈ 𝒞}, (minSet C).Nonempty := fun C ↦
    hne (minSet C) ((hmem C.val C.property).2.1 (Finset.mem_coe.mp (hminSet_spec C).1))
  let pick : {C : Finset (Finset α) // C ∈ 𝒞} → α := fun C ↦ (hminSet_ne C).choose
  have hpick_mem : ∀ C : {C : Finset (Finset α) // C ∈ 𝒞}, pick C ∈ minSet C :=
    fun C ↦ (hminSet_ne C).choose_spec
  let S : Finset α := 𝒞.attach.image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · calc S.card ≤ 𝒞.attach.card := Finset.card_image_le
      _ = 𝒞.card := Finset.card_attach
      _ ≤ w := hcard
  · intro x hx
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨minSet C, (hmem C.val C.property).2.1 (Finset.mem_coe.mp
        (hminSet_spec C).1), hpick_mem C⟩
  · intro A hA
    rw [← hunion, Finset.mem_biUnion] at hA
    obtain ⟨C, hC, hAC⟩ := hA
    let C' : {C : Finset (Finset α) // C ∈ 𝒞} := ⟨C, hC⟩
    have hxA : pick C' ∈ A := (hminSet_spec C').2 hAC (hpick_mem C')
    have hxS : pick C' ∈ S := Finset.mem_image_of_mem pick (Finset.mem_attach 𝒞 C')
    exact ⟨pick C', Finset.mem_inter.mpr ⟨hxA, hxS⟩⟩

/-- Subset-constrained hitting-set corollary: if `ℱ` is a finite family of nonempty subsets of `X`
whose inclusion-antichains all have cardinality at most `w`, then there exists `S ⊆ X` with
`S.card ≤ w` meeting every `A ∈ ℱ`. -/
theorem Finset.exists_subset_hitting_set_of_forall_antichain_le {α : Type*} [DecidableEq α]
    {X : Finset α} (ℱ : Finset (Finset α)) (hsub : ∀ A ∈ ℱ, A ⊆ X) (hne : ∀ A ∈ ℱ, A.Nonempty)
    {w : ℕ}
    (hw : ∀ 𝒜 : Finset (Finset α), 𝒜 ⊆ ℱ → IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)) →
      𝒜.card ≤ w) :
    ∃ S : Finset α, S.card ≤ w ∧ S ⊆ X ∧ ∀ A ∈ ℱ, (A ∩ S).Nonempty := by
  obtain ⟨S, hcard, hsupp, hhit⟩ := Finset.exists_hitting_set_of_forall_antichain_le ℱ hne hw
  refine ⟨S, hcard, fun x hx ↦ ?_, hhit⟩
  obtain ⟨A, hA, hxA⟩ := hsupp x hx
  exact hsub A hA hxA

end HittingSetCorollary

/-! ### Non-vacuity, negative, separation, and sharpness witnesses -/

namespace Order

section NonVacuityWitnesses

/-- Positive witness: `{Finset.univ}` is a chain partition of the nontrivial chain `Fin 3`. -/
theorem isChainPartition_fin_three_univ : IsChainPartition (Fin 3) {Finset.univ} := by
  refine ⟨?_, by simp, fun x ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ x⟩⟩
  intro C hC
  rw [Finset.mem_singleton.mp hC]
  exact ⟨⟨0, Finset.mem_univ 0⟩, fun x _ y _ _ ↦ le_total x y⟩

/-- Separation witness: `{∅, Finset.univ}` is a chain cover of `Fin 3` but not a chain
partition (it contains the empty chain). -/
theorem isChainCover_fin_three_empty_insert :
    IsChainCover (Fin 3) {∅, Finset.univ} := by
  refine ⟨?_, fun x ↦ ⟨Finset.univ, by simp, Finset.mem_univ x⟩⟩
  intro C hC
  rcases Finset.mem_insert.mp hC with rfl | hC'
  · simp
  · rw [Finset.mem_singleton.mp hC']
    exact fun x _ y _ _ ↦ le_total x y

/-- Negative witness for `Order.IsChainPartition`: `{∅, Finset.univ}` is not a chain partition of
`Fin 3`. -/
theorem not_isChainPartition_fin_three_empty_insert :
    ¬ IsChainPartition (Fin 3) {∅, Finset.univ} := fun h ↦
  Finset.not_nonempty_empty (h.1 ∅ (Finset.mem_insert_self ∅ _)).1

/-- Negative witness for `Order.IsChainCover`: `{Finset.univ}` is not a chain cover of
`Bool × Bool`. -/
theorem not_isChainCover_bool_prod_univ : ¬ IsChainCover (Bool × Bool) {Finset.univ} := fun h ↦ by
  have hch := h.1 Finset.univ (Finset.mem_singleton_self _)
  rcases hch (Finset.mem_coe.mpr (Finset.mem_univ (true, false)))
      (Finset.mem_coe.mpr (Finset.mem_univ (false, true))) (by decide) with hle | hle
  · exact absurd hle.1 (by decide)
  · exact absurd hle.2 (by decide)

/-- Negative witness for `Order.HasChainCover` and `Order.HasChainPartition`: `Bool × Bool` cannot
be covered by a single chain. -/
theorem not_hasChainCover_bool_prod_one : ¬ HasChainCover (Bool × Bool) 1 := by
  rw [hasChainCover_iff_antichainWidth_le, antichainWidth_bool_prod]
  omega

/-- Concrete evaluation: `Order.minChainCover (Fin 3) = 1`. -/
theorem minChainCover_fin_three : minChainCover (Fin 3) = 1 := by
  rw [minChainCover_eq_antichainWidth, antichainWidth_fin_three]

/-- Concrete evaluation: `Order.minChainCover (Bool × Bool) = 2`. -/
theorem minChainCover_bool_prod : minChainCover (Bool × Bool) = 2 := by
  rw [minChainCover_eq_antichainWidth, antichainWidth_bool_prod]

/-- Sharpness witness for `Finset.exists_hitting_set_of_forall_antichain_le`: dropping the
nonemptiness hypothesis allows `ℱ = {∅}`, which has antichain width `1` yet admits no hitting
set. -/
theorem not_exists_hitting_set_empty_mem :
    ¬ ∃ S : Finset (Fin 2), ∀ A ∈ ({∅} : Finset (Finset (Fin 2))), (A ∩ S).Nonempty := by
  rintro ⟨S, hS⟩
  have hne := hS ∅ (Finset.mem_singleton_self ∅)
  simp at hne

end NonVacuityWitnesses

end Order
