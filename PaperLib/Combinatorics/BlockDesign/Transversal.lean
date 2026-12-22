module

public import PaperLib.Combinatorics.BlockDesign.SetGroupDivisible
import Mathlib.Algebra.Field.ZMod

/-!
# Transversal Designs, Counting Identities, and Index-One Parameter Bounds

Simple set-theoretic transversal designs $\mathrm{TD}_\lambda(k, n)$
(`BlockDesign.IsTransversalDesign`) on arbitrary ground types without `[DecidableEq]` binders in
`Prop` signatures, building on parallel classes (`BlockDesign.IsParallelClass`) and
set-theoretic group divisible designs (`BlockDesign.IsSetGDD`, `BlockDesign.IsUniformSetGDD`).

We establish pairwise point characterizations, bidirectional bridges with uniform set-theoretic
group divisible designs and exponential group types at $\lambda = 1$, bijection invariance along
`X ≃ Y`, simple block-disjoint index additivity, exact block-group intersection, point-replication,
and block-count identities, the classical $\lambda = 1$ bound $k \le n + 1$ for $n \ge 2$ together
with sharpness at $n = 1$, the general finite-field affine line-graph construction of
$\mathrm{TD}_1(q, q)$ on `F × F`, an explicit $\mathrm{TD}_1(3, 3)$ on `ZMod 3 × ZMod 3`, and
nonexistence of $\mathrm{TD}_1(5, 3)$ on `ZMod 15`.

## Main declarations

- `BlockDesign.IsTransversalDesign`, `BlockDesign.isTransversalDesign_def`,
  `BlockDesign.isTransversalDesign_iff`, `BlockDesign.isTransversalDesign_iff_forall_pair`:
  transversal designs $\mathrm{TD}_\lambda(k, n)$ and their subset and pairwise characterizations.
- `BlockDesign.isTransversalDesign_one_iff_isUniformSetGDD`,
  `BlockDesign.IsTransversalDesign.isUniformSetGDD`, `BlockDesign.IsTransversalDesign.isSetGDD`,
  `BlockDesign.isTransversalDesign_two_one_iff`, `BlockDesign.IsTransversalDesign.map`,
  `BlockDesign.isTransversalDesign_map_iff`, `BlockDesign.IsTransversalDesign.union`: bridges with
  set-theoretic GDDs, equivalence transport, and disjoint block-union additivity.
- `BlockDesign.IsTransversalDesign.one_le_group_size`,
  `BlockDesign.IsTransversalDesign.card_ground`,
  `BlockDesign.IsTransversalDesign.card_inter_eq_one`,
  `BlockDesign.IsTransversalDesign.existsUnique_mem_inter`,
  `BlockDesign.IsTransversalDesign.disjoint_pair_of_mem_group`,
  `BlockDesign.IsTransversalDesign.card_filter_mem`,
  `BlockDesign.IsTransversalDesign.card_blocks`: structural and counting identities.
- `BlockDesign.IsTransversalDesign.le_succ_of_index_one`,
  `BlockDesign.not_exists_isTransversalDesign_index_one_of_gt`,
  `BlockDesign.exists_isTransversalDesign_one_one`: classical $\lambda = 1$ bound $k \le n + 1$
  for $n \ge 2$ and sharpness at $n = 1$.
- `BlockDesign.affineTDGroups`, `BlockDesign.affineTDBlocks`,
  `BlockDesign.isTransversalDesign_affineTD`, `BlockDesign.tdThreeThreeGroups`,
  `BlockDesign.tdThreeThreeBlocks`, `BlockDesign.isTransversalDesign_tdThreeThree`,
  `BlockDesign.exists_isTransversalDesign_three_three_one`,
  `BlockDesign.not_exists_isTransversalDesign_five_three_one`: finite-field affine realizations and
  concrete positive and negative witnesses.

## References

* S. Karthik, Peter J. Cameron, Krishnan Paramasivam, *On modular balanced partition designs*,
  arXiv:2607.18087 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Definition, Pairwise Characterization, GDD Bridges, and Transport -/

section DefsAndBridges

variable {X Y : Type*} {k n lam : ℕ} {groups blocks : Finset (Finset X)}

/-- A pair `(groups, blocks)` of finite subset families on `X` is a (simple) *transversal design*
$\mathrm{TD}_\lambda(k, n)$ (`BlockDesign.IsTransversalDesign`) if `groups` is a parallel class of
`k` groups each of cardinality `n`, every block in `blocks` has cardinality `k` and meets every
group in at most one point, and every `2`-subset transverse to `groups` is contained in exactly
`lam` blocks. Because `blocks : Finset (Finset X)` forbids repeated blocks, this models simple
transversal designs (which coincide with general $\mathrm{TD}_\lambda(k, n)$ whenever
$\lambda = 1$ and $k \ge 2$). -/
def IsTransversalDesign (k n lam : ℕ) (groups blocks : Finset (Finset X)) : Prop :=
  IsParallelClass groups ∧ #groups = k ∧ (∀ G ∈ groups, #G = n) ∧
    (∀ B ∈ blocks, #B = k) ∧
    (∀ B ∈ blocks, ∀ G ∈ groups, (by classical exact #(B ∩ G)) ≤ 1) ∧
    ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
      (by classical exact #(blocks.filter (S ⊆ ·))) = lam

/-- Definitional unfolding of `BlockDesign.IsTransversalDesign`. -/
lemma isTransversalDesign_def (k n lam : ℕ) (groups blocks : Finset (Finset X)) :
    IsTransversalDesign k n lam groups blocks ↔
      IsParallelClass groups ∧ #groups = k ∧ (∀ G ∈ groups, #G = n) ∧
        (∀ B ∈ blocks, #B = k) ∧
        (∀ B ∈ blocks, ∀ G ∈ groups, (by classical exact #(B ∩ G)) ≤ 1) ∧
        ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
          (by classical exact #(blocks.filter (S ⊆ ·))) = lam := Iff.rfl

/-- Decidable-equality characterization of `BlockDesign.IsTransversalDesign`. -/
lemma isTransversalDesign_iff [DecidableEq X] :
    IsTransversalDesign k n lam groups blocks ↔
      IsParallelClass groups ∧ #groups = k ∧ (∀ G ∈ groups, #G = n) ∧
        (∀ B ∈ blocks, #B = k) ∧
        (∀ B ∈ blocks, ∀ G ∈ groups, #(B ∩ G) ≤ 1) ∧
        ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
          #(blocks.filter (S ⊆ ·)) = lam := by
  rw [isTransversalDesign_def]; congr!

/-- The group family of a transversal design forms a parallel class on `X`. -/
lemma IsTransversalDesign.isParallelClass (h : IsTransversalDesign k n lam groups blocks) :
    IsParallelClass groups := h.1

/-- The number of groups in a $\mathrm{TD}_\lambda(k, n)$ equals `k`. -/
lemma IsTransversalDesign.card_groups (h : IsTransversalDesign k n lam groups blocks) :
    #groups = k := h.2.1

/-- Every group in a $\mathrm{TD}_\lambda(k, n)$ has cardinality `n`. -/
lemma IsTransversalDesign.card_group (h : IsTransversalDesign k n lam groups blocks)
    {G : Finset X} (hG : G ∈ groups) : #G = n := h.2.2.1 G hG

/-- Every block in a $\mathrm{TD}_\lambda(k, n)$ has cardinality `k`. -/
lemma IsTransversalDesign.card_block (h : IsTransversalDesign k n lam groups blocks)
    {B : Finset X} (hB : B ∈ blocks) : #B = k := h.2.2.2.1 B hB

/-- Every block of a transversal design meets every group in at most one point. -/
lemma IsTransversalDesign.card_inter_le_one [DecidableEq X]
    (h : IsTransversalDesign k n lam groups blocks) {B G : Finset X} (hB : B ∈ blocks)
    (hG : G ∈ groups) : #(B ∩ G) ≤ 1 := by
  convert h.2.2.2.2.1 B hB G hG

/-- Every `2`-subset transverse to `groups` is contained in `lam` blocks. -/
lemma IsTransversalDesign.card_filter_subset_eq [DecidableEq X]
    (h : IsTransversalDesign k n lam groups blocks) {S : Finset X} (hS : #S = 2)
    (hG : ∀ G ∈ groups, ¬ S ⊆ G) : #(blocks.filter (S ⊆ ·)) = lam := by
  convert h.2.2.2.2.2 S hS hG

/-- Pairwise point characterization of `BlockDesign.IsTransversalDesign` over distinct points
`x ≠ y`: pairs in a common group lie in no block, while pairs in no common group lie in `lam`
blocks. -/
theorem isTransversalDesign_iff_forall_pair [DecidableEq X] :
    IsTransversalDesign k n lam groups blocks ↔
      IsParallelClass groups ∧ #groups = k ∧ (∀ G ∈ groups, #G = n) ∧
        (∀ B ∈ blocks, #B = k) ∧
        ∀ x y : X, x ≠ y →
          ((∃ G ∈ groups, x ∈ G ∧ y ∈ G) → ∀ B ∈ blocks, ¬ (x ∈ B ∧ y ∈ B)) ∧
            ((∀ G ∈ groups, ¬ (x ∈ G ∧ y ∈ G)) → #{B ∈ blocks | x ∈ B ∧ y ∈ B} = lam) := by
  rw [isTransversalDesign_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨hinter, hsub⟩ x y hxy ↦ ⟨?_, ?_⟩, fun hpair ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨G, hG, hxG, hyG⟩ B hB ⟨hxB, hyB⟩
    have h2 : 2 ≤ #(B ∩ G) := by
      simpa [card_pair hxy] using card_le_card
        (subset_inter (insert_subset hxB (singleton_subset_iff.mpr hyB))
          (insert_subset hxG (singleton_subset_iff.mpr hyG)))
    have h1 := hinter B hB G hG
    omega
  · intro hG
    have hfeq : blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B) = blocks.filter ({x, y} ⊆ ·) := by
      ext B; simp [insert_subset_iff]
    rw [hfeq]
    exact hsub {x, y} (card_pair hxy) fun G hGm hs ↦
      hG G hGm ⟨hs (mem_insert_self x {y}), hs (mem_insert_of_mem (mem_singleton_self y))⟩
  · intro B hB G hG
    by_contra! hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
    obtain ⟨hxB, hxG⟩ := mem_inter.mp hx
    obtain ⟨hyB, hyG⟩ := mem_inter.mp hy
    exact (hpair x y hxy).1 ⟨G, hG, hxG, hyG⟩ B hB ⟨hxB, hyB⟩
  · intro S hS hG
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
    have hfeq : blocks.filter ({x, y} ⊆ ·) = blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B) := by
      ext B; simp [insert_subset_iff]
    rw [hfeq]
    exact (hpair x y hxy).2 fun G hGm ⟨hxG, hyG⟩ ↦
      hG G hGm (insert_subset hxG (singleton_subset_iff.mpr hyG))

/-- The group-type multiset of a $\mathrm{TD}_\lambda(k, n)$ equals `Multiset.replicate k n`. -/
theorem IsTransversalDesign.groupType_eq (h : IsTransversalDesign k n lam groups blocks) :
    groupType groups = Multiset.replicate k n := by
  rw [Multiset.eq_replicate, card_groupType]
  refine ⟨h.card_groups, fun m hm ↦ ?_⟩
  rcases Multiset.mem_map.mp hm with ⟨G, hG, rfl⟩
  exact h.card_group (mem_val.mp hG)

/-- An index-`1` transversal design $\mathrm{TD}_1(k, n)$ is equivalently a uniform $k$-GDD with
`k` groups of cardinality `n`. -/
theorem isTransversalDesign_one_iff_isUniformSetGDD :
    IsTransversalDesign k n 1 groups blocks ↔
      IsUniformSetGDD k groups blocks ∧ #groups = k ∧ ∀ G ∈ groups, #G = n := by
  classical
  rw [isTransversalDesign_iff, isUniformSetGDD_iff, isSetGDD_iff]
  tauto

/-- Every index-`1` transversal design $\mathrm{TD}_1(k, n)$ is a uniform $k$-GDD. -/
theorem IsTransversalDesign.isUniformSetGDD (h : IsTransversalDesign k n 1 groups blocks) :
    IsUniformSetGDD k groups blocks :=
  (isTransversalDesign_one_iff_isUniformSetGDD.mp h).1

/-- Every index-`1` transversal design $\mathrm{TD}_1(k, n)$ is a set-theoretic GDD. -/
theorem IsTransversalDesign.isSetGDD (h : IsTransversalDesign k n 1 groups blocks) :
    IsSetGDD groups blocks :=
  h.isUniformSetGDD.1

/-- A $\mathrm{TD}_1(k, 2)$ is equivalently a uniform $k$-GDD of exponential group type $2^k$. -/
theorem isTransversalDesign_two_one_iff :
    IsTransversalDesign k 2 1 groups blocks ↔
      IsUniformSetGDD k groups blocks ∧ HasGroupTypeTwoPow k groups := by
  rw [isTransversalDesign_one_iff_isUniformSetGDD, hasGroupTypeTwoPow_def]

private lemma map_finsetCongr_symm_map_td (e : X ≃ Y) (P : Finset (Finset X)) :
    (P.map e.finsetCongr.toEmbedding).map e.symm.finsetCongr.toEmbedding = P := by
  ext B; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, e.finsetCongr.symm_apply_apply B⟩⟩
  rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hB₀

/-- Transporting a $\mathrm{TD}_\lambda(k, n)$ along `e : X ≃ Y` yields a
$\mathrm{TD}_\lambda(k, n)$ on `Y`. -/
theorem IsTransversalDesign.map (e : X ≃ Y) (h : IsTransversalDesign k n lam groups blocks) :
    IsTransversalDesign k n lam (groups.map e.finsetCongr.toEmbedding)
      (blocks.map e.finsetCongr.toEmbedding) := by
  classical
  rw [isTransversalDesign_iff] at h ⊢
  refine ⟨h.1.map e, by simpa using h.2.1, ?_, ?_, ?_, ?_⟩
  · intro _ hG; rcases mem_map.mp hG with ⟨G₀, hG₀, rfl⟩; simpa using h.2.2.1 G₀ hG₀
  · intro _ hB; rcases mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; simpa using h.2.2.2.1 B₀ hB₀
  · intro _ hB _ hG
    rcases mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
    rcases mem_map.mp hG with ⟨G₀, hG₀, rfl⟩
    change #(B₀.map e.toEmbedding ∩ G₀.map e.toEmbedding) ≤ 1
    rw [← map_inter, card_map]
    exact h.2.2.2.2.1 B₀ hB₀ G₀ hG₀
  · intro S hS hG
    have hG₀ (G₀ : Finset X) (hG₀ : G₀ ∈ groups) : ¬ e.symm.finsetCongr S ⊆ G₀ := fun hsub ↦
      hG (e.finsetCongr G₀) (mem_map_of_mem e.finsetCongr.toEmbedding hG₀) fun y hy ↦ by
        simpa using mem_map_of_mem e.toEmbedding (hsub (mem_map.mpr ⟨y, hy, rfl⟩))
    have hbij : #(blocks.map e.finsetCongr.toEmbedding |>.filter (S ⊆ ·)) =
        #(blocks.filter (e.symm.finsetCongr S ⊆ ·)) := by
      rw [filter_map, card_map]; congr 1; ext B; rw [mem_filter, mem_filter]
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      refine and_congr_right fun _ ↦ ⟨fun hs x hx ↦ ?_, fun hs y hy ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases mem_map.mp (hs hy) with ⟨z, hz, rfl⟩
        simpa using hz
      · simpa using mem_map_of_mem e.toEmbedding (hs (mem_map_of_mem e.symm.toEmbedding hy))
    rw [hbij]
    exact h.2.2.2.2.2 _ (by simpa using hS) hG₀

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsTransversalDesign`. -/
@[simp, grind =]
theorem isTransversalDesign_map_iff (e : X ≃ Y) :
    IsTransversalDesign k n lam (groups.map e.finsetCongr.toEmbedding)
      (blocks.map e.finsetCongr.toEmbedding) ↔
      IsTransversalDesign k n lam groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map_td] using h.map e.symm, fun h ↦ h.map e⟩

/-- Taking the union of two block-disjoint transversal designs on the same group family adds their
indices. -/
theorem IsTransversalDesign.union [DecidableEq X] {lam₁ lam₂ : ℕ}
    {blocks₁ blocks₂ : Finset (Finset X)}
    (h₁ : IsTransversalDesign k n lam₁ groups blocks₁)
    (h₂ : IsTransversalDesign k n lam₂ groups blocks₂) (hd : Disjoint blocks₁ blocks₂) :
    IsTransversalDesign k n (lam₁ + lam₂) groups (blocks₁ ∪ blocks₂) := by
  rw [isTransversalDesign_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1, h₁.2.2.1, ?_, ?_, ?_⟩
  · intro B hB; rcases mem_union.mp hB with hB₁ | hB₂
    · exact h₁.2.2.2.1 B hB₁
    · exact h₂.2.2.2.1 B hB₂
  · intro B hB G hG; rcases mem_union.mp hB with hB₁ | hB₂
    · exact h₁.2.2.2.2.1 B hB₁ G hG
    · exact h₂.2.2.2.2.1 B hB₂ G hG
  · intro S hS hG
    rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
      h₁.2.2.2.2.2 S hS hG, h₂.2.2.2.2.2 S hS hG]

end DefsAndBridges

/-! ### Section 2: Structural and Counting Identities -/

section CountingIdentities

variable {X : Type*} {k n lam : ℕ} {groups blocks : Finset (Finset X)}

/-- Any transversal design $\mathrm{TD}_\lambda(k, n)$ with `1 ≤ k` has `1 ≤ n`. -/
theorem IsTransversalDesign.one_le_group_size (h : IsTransversalDesign k n lam groups blocks)
    (hk : 1 ≤ k) : 1 ≤ n := by
  obtain ⟨G, hG⟩ := card_pos.mp (by rw [h.card_groups]; omega)
  exact card_pos.mpr (h.isParallelClass.1 G hG) |>.trans_eq (h.card_group hG)

/-- The ground set of a $\mathrm{TD}_\lambda(k, n)$ on finite `X` has cardinality `k * n`. -/
theorem IsTransversalDesign.card_ground [Fintype X]
    (h : IsTransversalDesign k n lam groups blocks) : Fintype.card X = k * n := by
  rw [h.isParallelClass.card_ground_eq_mul h.2.2.1, h.card_groups, Nat.mul_comm]

/-- Every block of a transversal design meets every group in a unique point (`#(B ∩ G) = 1`). -/
theorem IsTransversalDesign.card_inter_eq_one [DecidableEq X]
    (h : IsTransversalDesign k n lam groups blocks) {B G : Finset X} (hB : B ∈ blocks)
    (hG : G ∈ groups) : #(B ∩ G) = 1 := by
  have hcov : groups.biUnion (fun G' ↦ B ∩ G') = B := by
    ext x; simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, hxB, _⟩ ↦ hxB, fun hxB ↦
      let ⟨G', hG', hxG'⟩ := h.isParallelClass.2.2 x
      ⟨G', hG', hxB, hxG'⟩⟩
  have hdisj : (groups : Set (Finset X)).PairwiseDisjoint (fun G' ↦ B ∩ G') :=
    fun _ hG₁ _ hG₂ hne ↦
      (h.isParallelClass.2.1 hG₁ hG₂ hne).mono inter_subset_right inter_subset_right
  have hsum : ∑ G' ∈ groups, #(B ∩ G') = ∑ _ ∈ groups, 1 := by
    rw [← card_biUnion hdisj, hcov, h.card_block hB, sum_const, smul_eq_mul, mul_one,
      h.card_groups]
  by_contra hne
  have hlt : #(B ∩ G) < 1 := lt_of_le_of_ne (h.card_inter_le_one hB hG) hne
  have hsum_lt : ∑ G' ∈ groups, #(B ∩ G') < ∑ _ ∈ groups, 1 :=
    sum_lt_sum (fun G' hG' ↦ h.card_inter_le_one hB hG') ⟨G, hG, hlt⟩
  omega

/-- Every block `B ∈ blocks` and group `G ∈ groups` share a unique point `x : X`. -/
theorem IsTransversalDesign.existsUnique_mem_inter
    (h : IsTransversalDesign k n lam groups blocks) {B G : Finset X} (hB : B ∈ blocks)
    (hG : G ∈ groups) : ∃! x, x ∈ B ∧ x ∈ G := by
  classical
  obtain ⟨x, hx⟩ := card_eq_one.mp (h.card_inter_eq_one hB hG)
  refine ⟨x, mem_inter.mp (hx ▸ mem_singleton_self x), fun y hy ↦ ?_⟩
  exact mem_singleton.mp (hx ▸ mem_inter.mpr hy)

/-- Distinct points lying in the same group never lie in a common block. -/
theorem IsTransversalDesign.disjoint_pair_of_mem_group
    (h : IsTransversalDesign k n lam groups blocks) {G : Finset X} (hG : G ∈ groups) {x y : X}
    (hxy : x ≠ y) (hxG : x ∈ G) (hyG : y ∈ G) {B : Finset X} (hB : B ∈ blocks) :
    ¬ (x ∈ B ∧ y ∈ B) := by
  classical
  exact ((isTransversalDesign_iff_forall_pair.mp h).2.2.2.2 x y hxy).1 ⟨G, hG, hxG, hyG⟩ B hB

/-- Distinct points lying in no common group belong to `lam` blocks. -/
theorem IsTransversalDesign.card_filter_pair_eq [DecidableEq X]
    (h : IsTransversalDesign k n lam groups blocks) {x y : X} (hxy : x ≠ y)
    (hG : ∀ G ∈ groups, ¬ (x ∈ G ∧ y ∈ G)) :
    #{B ∈ blocks | x ∈ B ∧ y ∈ B} = lam :=
  ((isTransversalDesign_iff_forall_pair.mp h).2.2.2.2 x y hxy).2 hG

/-- Point-replication identity: when `2 ≤ k`, every point `x : X` belongs to `lam * n` blocks. -/
theorem IsTransversalDesign.card_filter_mem [DecidableEq X]
    (h : IsTransversalDesign k n lam groups blocks) (hk : 2 ≤ k) (x : X) :
    #{B ∈ blocks | x ∈ B} = lam * n := by
  obtain ⟨G₀, hG₀, hx₀⟩ := h.isParallelClass.2.2 x
  have her : 0 < #(groups.erase G₀) := by rw [card_erase_of_mem hG₀, h.card_groups]; omega
  obtain ⟨G₁, hG₁_er⟩ := card_pos.mp her
  obtain ⟨hne₁₀, hG₁⟩ := mem_erase.mp hG₁_er
  let P := blocks.filter (x ∈ ·)
  have hlhs : ∑ B ∈ P, #(B ∩ G₁) = #P := by
    rw [sum_const_nat fun B hB ↦ h.card_inter_eq_one (mem_filter.mp hB).1 hG₁, mul_one]
  have hswap : ∑ B ∈ P, #(B ∩ G₁) = ∑ y ∈ G₁, #{B ∈ P | y ∈ B} := by
    have hB_eq (B : Finset X) (_ : B ∈ P) :
        #(B ∩ G₁) = ∑ y ∈ G₁, (if y ∈ B then 1 else 0) := by
      rw [← card_filter, inter_comm, filter_mem_eq_inter]
    rw [sum_congr rfl hB_eq, sum_comm]
    exact sum_congr rfl fun y _ ↦ (card_filter (y ∈ ·) P).symm
  have hy_eq (y : X) (hy : y ∈ G₁) : #{B ∈ P | y ∈ B} = lam := by
    have hxy : x ≠ y := fun heq ↦
      hne₁₀ (h.isParallelClass.eq_of_mem hG₁ hG₀ (heq ▸ hy) hx₀)
    have hnoG (G : Finset X) (hG : G ∈ groups) : ¬ (x ∈ G ∧ y ∈ G) := fun ⟨hxG, hyG⟩ ↦
      hne₁₀ ((h.isParallelClass.eq_of_mem hG₁ hG hy hyG).trans
        (h.isParallelClass.eq_of_mem hG hG₀ hxG hx₀))
    have hfeq : P.filter (y ∈ ·) = blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B) := by
      ext B; simp [P, and_assoc]
    rw [hfeq]
    exact h.card_filter_pair_eq hxy hnoG
  rw [← hlhs, hswap, sum_const_nat hy_eq, h.card_group hG₁, Nat.mul_comm]

/-- Block-count identity: when `2 ≤ k`, a $\mathrm{TD}_\lambda(k, n)$ has `lam * n ^ 2` blocks. -/
theorem IsTransversalDesign.card_blocks (h : IsTransversalDesign k n lam groups blocks)
    (hk : 2 ≤ k) : #blocks = lam * n ^ 2 := by
  classical
  obtain ⟨G₀, hG₀⟩ := card_pos.mp (by rw [h.card_groups]; omega : 0 < #groups)
  have hlhs : ∑ B ∈ blocks, #(B ∩ G₀) = #blocks := by
    rw [sum_const_nat fun B hB ↦ h.card_inter_eq_one hB hG₀, mul_one]
  have hswap : ∑ B ∈ blocks, #(B ∩ G₀) = ∑ x ∈ G₀, #{B ∈ blocks | x ∈ B} := by
    have hB_eq (B : Finset X) (_ : B ∈ blocks) :
        #(B ∩ G₀) = ∑ x ∈ G₀, (if x ∈ B then 1 else 0) := by
      rw [← card_filter, inter_comm, filter_mem_eq_inter]
    rw [sum_congr rfl hB_eq, sum_comm]
    exact sum_congr rfl fun x _ ↦ (card_filter (x ∈ ·) blocks).symm
  rw [← hlhs, hswap, sum_const_nat fun x _ ↦ h.card_filter_mem hk x, h.card_group hG₀]
  ring

end CountingIdentities

/-! ### Section 3: Classical Index-One Bound `k ≤ n + 1` and Group-Size-One Sharpness -/

section IndexOneBound

variable {X : Type*} {k n : ℕ} {groups blocks : Finset (Finset X)}

/-- Classical parameter bound for index-`1` transversal designs: any $\mathrm{TD}_1(k, n)$ with
`2 ≤ n` satisfies `k ≤ n + 1`. -/
theorem IsTransversalDesign.le_succ_of_index_one (h : IsTransversalDesign k n 1 groups blocks)
    (hn : 2 ≤ n) : k ≤ n + 1 := by
  classical
  rcases le_or_gt k 1 with hk1 | hk2
  · omega
  · have hb : #blocks = n ^ 2 := by simpa using h.card_blocks hk2
    have hb_pos : 0 < #blocks := by
      have hn4 : 4 ≤ n ^ 2 := by nlinarith
      omega
    obtain ⟨B₀, hB₀⟩ := card_pos.mp hb_pos
    obtain ⟨G₀, hG₀⟩ := card_pos.mp (by rw [h.card_groups]; omega : 0 < #groups)
    have hBG₀ : #(B₀ ∩ G₀) = 1 := h.card_inter_eq_one hB₀ hG₀
    have hG₀B₀ : #(G₀ \ B₀) = n - 1 := by
      have hadd := card_sdiff_add_card_inter G₀ B₀
      rw [inter_comm, hBG₀, h.card_group hG₀] at hadd
      omega
    obtain ⟨x, hx_sdiff⟩ := card_pos.mp (by omega : 0 < #(G₀ \ B₀))
    obtain ⟨hxG₀, hxB₀⟩ := mem_sdiff.mp hx_sdiff
    let S₀ := B₀ \ G₀
    have hS₀_card : #S₀ = k - 1 := by
      have hadd := card_sdiff_add_card_inter B₀ G₀
      rw [hBG₀, h.card_block hB₀] at hadd
      dsimp only [S₀]
      omega
    let Px := blocks.filter (x ∈ ·)
    have hPx_card : #Px = n := by simpa using h.card_filter_mem hk2 x
    have hy_cnt (y : X) (hy : y ∈ S₀) : #{B ∈ Px | y ∈ B} = 1 := by
      obtain ⟨_, hyG₀⟩ := mem_sdiff.mp hy
      have hxy : x ≠ y := fun heq ↦ hyG₀ (heq ▸ hxG₀)
      have hnoG (G : Finset X) (hG : G ∈ groups) : ¬ (x ∈ G ∧ y ∈ G) := fun ⟨hxG, hyG⟩ ↦
        hyG₀ (h.isParallelClass.eq_of_mem hG₀ hG hxG₀ hxG ▸ hyG)
      have hfeq : Px.filter (y ∈ ·) = blocks.filter (fun B ↦ x ∈ B ∧ y ∈ B) := by
        ext B; simp [Px, and_assoc]
      rw [hfeq]
      exact h.card_filter_pair_eq hxy hnoG
    have hswap : ∑ B ∈ Px, #(B ∩ S₀) = k - 1 := by
      have hB_eq (B : Finset X) (_ : B ∈ Px) :
          #(B ∩ S₀) = ∑ y ∈ S₀, (if y ∈ B then 1 else 0) := by
        rw [← card_filter, inter_comm, filter_mem_eq_inter]
      rw [sum_congr rfl hB_eq, sum_comm]
      have hsum_y : ∑ y ∈ S₀, ∑ B ∈ Px, (if y ∈ B then 1 else 0) = ∑ y ∈ S₀, #{B ∈ Px | y ∈ B} :=
        sum_congr rfl fun y _ ↦ (card_filter (y ∈ ·) Px).symm
      rw [hsum_y, sum_const_nat hy_cnt, mul_one, hS₀_card]
    have hB_le (B : Finset X) (hB : B ∈ Px) : #(B ∩ S₀) ≤ 1 := by
      by_contra! hgt
      obtain ⟨hB_mem, hxB⟩ := mem_filter.mp hB
      obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := one_lt_card.mp hgt
      obtain ⟨hy₁B, hy₁S₀⟩ := mem_inter.mp hy₁
      obtain ⟨hy₂B, hy₂S₀⟩ := mem_inter.mp hy₂
      have hy₁B₀ : y₁ ∈ B₀ := (mem_sdiff.mp hy₁S₀).1
      have hy₂B₀ : y₂ ∈ B₀ := (mem_sdiff.mp hy₂S₀).1
      have hnoG (G : Finset X) (hG : G ∈ groups) : ¬ (y₁ ∈ G ∧ y₂ ∈ G) := fun ⟨hg₁, hg₂⟩ ↦
        h.disjoint_pair_of_mem_group hG hy₁₂ hg₁ hg₂ hB₀ ⟨hy₁B₀, hy₂B₀⟩
      have huniq := h.card_filter_pair_eq hy₁₂ hnoG
      have hBB₀_ne : B ≠ B₀ := fun heq ↦ hxB₀ (heq ▸ hxB)
      have hsub : ({B, B₀} : Finset (Finset X)) ⊆
          blocks.filter (fun C ↦ y₁ ∈ C ∧ y₂ ∈ C) := fun C hC ↦ by
        rcases mem_insert.mp hC with rfl | hCB₀
        · exact mem_filter.mpr ⟨hB_mem, hy₁B, hy₂B⟩
        · rw [mem_singleton.mp hCB₀]
          exact mem_filter.mpr ⟨hB₀, hy₁B₀, hy₂B₀⟩
      have h2 : 2 ≤ #{C ∈ blocks | y₁ ∈ C ∧ y₂ ∈ C} := by
        simpa [card_pair hBB₀_ne] using card_le_card hsub
      omega
    have hsum_le : ∑ B ∈ Px, #(B ∩ S₀) ≤ n :=
      (sum_le_sum hB_le).trans (by rw [sum_const, smul_eq_mul, mul_one, hPx_card])
    omega

/-- Nonexistence of an index-`1` transversal design $\mathrm{TD}_1(k, n)$ whenever `2 ≤ n` and
`n + 1 < k`. -/
theorem not_exists_isTransversalDesign_index_one_of_gt (hn : 2 ≤ n) (hkn : n + 1 < k) :
    ¬ ∃ groups blocks : Finset (Finset X), IsTransversalDesign k n 1 groups blocks := by
  rintro ⟨groups, blocks, h⟩
  have hle := h.le_succ_of_index_one hn
  omega

/-- Sharpness of `2 ≤ n` in `IsTransversalDesign.le_succ_of_index_one`: on any finite type `X`,
singleton groups and `{univ}` form a $\mathrm{TD}_1(|X|, 1)$ for arbitrarily large `|X|`. -/
theorem exists_isTransversalDesign_one_one [Fintype X] :
    ∃ groups blocks : Finset (Finset X),
      IsTransversalDesign (Fintype.card X) 1 1 groups blocks := by
  classical
  refine ⟨univ.image singleton, {univ}, isTransversalDesign_iff.mpr
    ⟨isParallelClass_iff_forall.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro G hG; rcases mem_image.mp hG with ⟨x, -, rfl⟩; exact singleton_nonempty x
  · intro G₁ hG₁ G₂ hG₂ hne
    rcases mem_image.mp hG₁ with ⟨x₁, -, rfl⟩
    rcases mem_image.mp hG₂ with ⟨x₂, -, rfl⟩
    exact disjoint_singleton.mpr fun h ↦ hne (congrArg singleton h)
  · exact fun x ↦ ⟨{x}, mem_image_of_mem _ (mem_univ x), mem_singleton_self x⟩
  · rw [card_image_of_injective _ singleton_injective, card_univ]
  · intro G hG; rcases mem_image.mp hG with ⟨x, -, rfl⟩; exact card_singleton x
  · intro B hB; rw [mem_singleton.mp hB, card_univ]
  · intro B hB G hG
    rw [mem_singleton.mp hB, univ_inter]
    rcases mem_image.mp hG with ⟨x, -, rfl⟩
    exact (card_singleton x).le
  · intro S _ _
    have hfeq : ({univ} : Finset (Finset X)).filter (S ⊆ ·) = {univ} := by
      ext B
      simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact subset_univ S
    rw [hfeq, card_singleton]

end IndexOneBound

/-! ### Section 4: Finite-Field Affine Realization and Concrete Witnesses -/

section AffineAndWitnesses

/-- Vertical fiber groups `{i} × R` (`i : R`) on `R × R`. -/
def affineTDGroups (R : Type*) [Fintype R] [DecidableEq R] : Finset (Finset (R × R)) :=
  univ.image fun i : R ↦ univ.image fun y : R ↦ (i, y)

/-- Affine line-graph blocks `{(x, a * x + b) | x : R}` (`a, b : R`) on `R × R`. -/
def affineTDBlocks (R : Type*) [Semiring R] [Fintype R] [DecidableEq R] :
    Finset (Finset (R × R)) :=
  (univ : Finset (R × R)).image fun ab ↦ univ.image fun x : R ↦ (x, ab.1 * x + ab.2)

private lemma mem_affineVertical {R : Type*} [Fintype R] [DecidableEq R] (i : R) (p : R × R) :
    p ∈ (univ.image fun y : R ↦ (i, y)) ↔ p.1 = i := by
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ (congrArg Prod.fst h).symm, fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩⟩

private lemma affineVertical_inj {R : Type*} [Fintype R] [DecidableEq R] :
    Function.Injective (fun i : R ↦ univ.image fun y : R ↦ (i, y)) := by
  intro i₁ i₂ h
  dsimp only at h
  have hp : (i₁, i₁) ∈ (univ.image fun y : R ↦ (i₂, y)) := by
    rw [← h]; exact (mem_affineVertical i₁ (i₁, i₁)).mpr rfl
  exact (mem_affineVertical i₂ (i₁, i₁)).mp hp

private lemma mem_affineGraph {R : Type*} [Semiring R] [Fintype R] [DecidableEq R] (ab : R × R)
    (p : R × R) :
    p ∈ (univ.image fun x : R ↦ (x, ab.1 * x + ab.2)) ↔ p.2 = ab.1 * p.1 + ab.2 := by
  simp only [mem_image, mem_univ, true_and]
  refine ⟨?_, fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩⟩
  rintro ⟨x, h⟩
  have hx : x = p.1 := congrArg Prod.fst h
  have hy : ab.1 * x + ab.2 = p.2 := congrArg Prod.snd h
  rw [← hy, hx]

private lemma affineGraph_inj {R : Type*} [Ring R] [Fintype R] [DecidableEq R] :
    Function.Injective (fun ab : R × R ↦ univ.image fun x : R ↦ (x, ab.1 * x + ab.2)) := by
  intro ab cd h
  dsimp only at h
  have h0 : (0, ab.2) ∈ (univ.image fun x : R ↦ (x, cd.1 * x + cd.2)) := by
    rw [← h, mem_affineGraph]; simp
  have hb : ab.2 = cd.2 := by simpa using (mem_affineGraph cd (0, ab.2)).mp h0
  have h1 : (1, ab.1 + ab.2) ∈ (univ.image fun x : R ↦ (x, cd.1 * x + cd.2)) := by
    rw [← h, mem_affineGraph]; simp
  have ha1 : ab.1 + ab.2 = cd.1 + cd.2 := by
    simpa using (mem_affineGraph cd (1, ab.1 + ab.2)).mp h1
  exact Prod.ext (add_right_cancel (hb ▸ ha1)) hb

/-- For any finite type `R`, `BlockDesign.affineTDGroups R` has cardinality `Fintype.card R`. -/
@[simp, grind =]
theorem card_affineTDGroups (R : Type*) [Fintype R] [DecidableEq R] :
    #(affineTDGroups R) = Fintype.card R := by
  rw [affineTDGroups, card_image_of_injective _ affineVertical_inj, card_univ]

/-- For any finite ring `R`, `BlockDesign.affineTDBlocks R` has cardinality
`Fintype.card R ^ 2`. -/
@[simp, grind =]
theorem card_affineTDBlocks (R : Type*) [Ring R] [Fintype R] [DecidableEq R] :
    #(affineTDBlocks R) = Fintype.card R ^ 2 := by
  rw [affineTDBlocks, card_image_of_injective _ affineGraph_inj, card_univ, Fintype.card_prod, sq]

/-- Over any finite field `F` of order `q = Fintype.card F`, the vertical fibers and affine line
graphs on `F × F` form an index-`1` transversal design $\mathrm{TD}_1(q, q)$. -/
theorem isTransversalDesign_affineTD (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsTransversalDesign (Fintype.card F) (Fintype.card F) 1
      (affineTDGroups F) (affineTDBlocks F) := by
  rw [isTransversalDesign_iff_forall_pair]
  refine ⟨isParallelClass_iff_forall.mpr ⟨?_, ?_, ?_⟩, card_affineTDGroups F, ?_, ?_, ?_⟩
  · intro G hG
    rcases mem_image.mp hG with ⟨i, -, rfl⟩
    exact ⟨(i, 0), (mem_affineVertical i (i, 0)).mpr rfl⟩
  · intro G₁ hG₁ G₂ hG₂ hne
    rcases mem_image.mp hG₁ with ⟨i₁, -, rfl⟩
    rcases mem_image.mp hG₂ with ⟨i₂, -, rfl⟩
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rw [← (mem_affineVertical i₁ p).mp hp₁, ← (mem_affineVertical i₂ p).mp hp₂]
  · exact fun p ↦ ⟨_, mem_image_of_mem _ (mem_univ p.1), (mem_affineVertical p.1 p).mpr rfl⟩
  · intro G hG
    rcases mem_image.mp hG with ⟨i, -, rfl⟩
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_univ]
  · intro B hB
    rcases mem_image.mp hB with ⟨ab, -, rfl⟩
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, card_univ]
  · intro p q hpq
    refine ⟨?_, ?_⟩
    · rintro ⟨G, hG, hpG, hqG⟩ B hB ⟨hpB, hqB⟩
      rcases mem_image.mp hG with ⟨i, -, rfl⟩
      rcases mem_image.mp hB with ⟨ab, -, rfl⟩
      have hp1 : p.1 = i := (mem_affineVertical i p).mp hpG
      have hq1 : q.1 = i := (mem_affineVertical i q).mp hqG
      have hp2 : p.2 = ab.1 * p.1 + ab.2 := (mem_affineGraph ab p).mp hpB
      have hq2 : q.2 = ab.1 * q.1 + ab.2 := (mem_affineGraph ab q).mp hqB
      have hfst : p.1 = q.1 := hp1.trans hq1.symm
      exact hpq (Prod.ext hfst (hp2.trans (hfst ▸ hq2.symm)))
    · intro hnoG
      have hpq1 : p.1 ≠ q.1 := fun hfst ↦ hnoG _ (mem_image_of_mem _ (mem_univ p.1))
        ⟨(mem_affineVertical p.1 p).mpr rfl, (mem_affineVertical p.1 q).mpr hfst.symm⟩
      have hsub_ne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq1.symm
      let a₀ : F := (q.2 - p.2) / (q.1 - p.1)
      let b₀ : F := p.2 - a₀ * p.1
      let B₀ : Finset (F × F) := univ.image fun x : F ↦ (x, a₀ * x + b₀)
      have hfeq : (affineTDBlocks F).filter (fun B ↦ p ∈ B ∧ q ∈ B) = {B₀} := by
        ext B
        simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hB, hpB, hqB⟩ ↦ ?_, fun hB ↦ ?_⟩
        · rcases mem_image.mp hB with ⟨ab, -, rfl⟩
          have hp2 : p.2 = ab.1 * p.1 + ab.2 := (mem_affineGraph ab p).mp hpB
          have hq2 : q.2 = ab.1 * q.1 + ab.2 := (mem_affineGraph ab q).mp hqB
          have hdiff : q.2 - p.2 = ab.1 * (q.1 - p.1) := by rw [hp2, hq2]; ring
          have ha : ab.1 = a₀ := by
            dsimp only [a₀]
            rw [eq_div_iff hsub_ne, hdiff]
          have hb : ab.2 = b₀ := by
            dsimp only [b₀]
            rw [← ha, hp2]
            ring
          have hab : ab = (a₀, b₀) := Prod.ext ha hb
          simp only [B₀, hab]
        · subst hB
          refine ⟨mem_image_of_mem _ (mem_univ (a₀, b₀)),
            (mem_affineGraph (a₀, b₀) p).mpr ?_, (mem_affineGraph (a₀, b₀) q).mpr ?_⟩
          · dsimp only [b₀]; ring
          · have hmul : a₀ * (q.1 - p.1) = q.2 - p.2 := div_mul_cancel₀ (q.2 - p.2) hsub_ne
            calc q.2 = (q.2 - p.2) + p.2 := (sub_add_cancel q.2 p.2).symm
              _ = a₀ * (q.1 - p.1) + p.2 := by rw [hmul]
              _ = a₀ * q.1 + b₀ := by dsimp only [b₀]; ring
      rw [hfeq, card_singleton]

/-- Explicit `3` vertical line groups `{i} × ZMod 3` (`i : ZMod 3`) on `ZMod 3 × ZMod 3`. -/
def tdThreeThreeGroups : Finset (Finset (ZMod 3 × ZMod 3)) :=
  univ.image fun i : ZMod 3 ↦ univ.image fun y : ZMod 3 ↦ (i, y)

/-- Explicit `9` affine line-graph blocks `{(x, a * x + b) | x : ZMod 3}` (`a, b : ZMod 3`) on
`ZMod 3 × ZMod 3`. -/
def tdThreeThreeBlocks : Finset (Finset (ZMod 3 × ZMod 3)) :=
  (univ : Finset (ZMod 3 × ZMod 3)).image fun ab ↦
    univ.image fun x : ZMod 3 ↦ (x, ab.1 * x + ab.2)

/-- `BlockDesign.tdThreeThreeGroups` consists of `3` groups. -/
@[simp, grind =]
theorem card_tdThreeThreeGroups : #tdThreeThreeGroups = 3 := by
  simpa [tdThreeThreeGroups, affineTDGroups] using card_affineTDGroups (ZMod 3)

/-- `BlockDesign.tdThreeThreeBlocks` consists of `9` blocks. -/
@[simp, grind =]
theorem card_tdThreeThreeBlocks : #tdThreeThreeBlocks = 9 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [tdThreeThreeBlocks, affineTDBlocks] using card_affineTDBlocks (ZMod 3)

/-- `(tdThreeThreeGroups, tdThreeThreeBlocks)` is an explicit $\mathrm{TD}_1(3, 3)$ on
`ZMod 3 × ZMod 3`. -/
theorem isTransversalDesign_tdThreeThree :
    IsTransversalDesign 3 3 1 tdThreeThreeGroups tdThreeThreeBlocks := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [tdThreeThreeGroups, tdThreeThreeBlocks, affineTDGroups, affineTDBlocks] using
    isTransversalDesign_affineTD (ZMod 3)

/-- Existence of a $\mathrm{TD}_1(3, 3)$ on every finite type `X` of cardinality `9`. -/
theorem exists_isTransversalDesign_three_three_one {X : Type*} [Fintype X]
    (hX : Fintype.card X = 9) :
    ∃ groups blocks : Finset (Finset X), IsTransversalDesign 3 3 1 groups blocks := by
  let e : ZMod 3 × ZMod 3 ≃ X := Fintype.equivOfCardEq (by rw [hX]; decide)
  exact ⟨tdThreeThreeGroups.map e.finsetCongr.toEmbedding,
    tdThreeThreeBlocks.map e.finsetCongr.toEmbedding,
    isTransversalDesign_tdThreeThree.map e⟩

/-- Nonexistence of an index-`1` transversal design $\mathrm{TD}_1(5, 3)$ on `ZMod 15`. -/
theorem not_exists_isTransversalDesign_five_three_one :
    ¬ ∃ groups blocks : Finset (Finset (ZMod 15)), IsTransversalDesign 5 3 1 groups blocks :=
  not_exists_isTransversalDesign_index_one_of_gt (by decide) (by decide)

end AffineAndWitnesses

end BlockDesign
