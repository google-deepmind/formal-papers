module

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import Mathlib.Data.ZMod.Basic

/-!
# Set-Theoretic Group Divisible Designs, Type Multisets, and Counting

Set-theoretic group divisible designs (`BlockDesign.IsSetGDD`), $K$-GDDs (`BlockDesign.IsKSetGDD`),
uniform $k$-GDDs (`BlockDesign.IsUniformSetGDD`), group-type multisets (`BlockDesign.groupType`,
`BlockDesign.gddType`), same-group equivalence (`BlockDesign.sameGroup`), fiber partitions
(`BlockDesign.fibersFinset`), uniform exponential group types $2^u$
(`BlockDesign.HasGroupTypeTwoPow`), mixed exponential group types $2^u m^1$
(`BlockDesign.HasGroupTypeTwoPowOne`), and admissible Ge–Ling $4$-GDD parameter pairs
(`BlockDesign.IsAdmissibleFourGDDParam`) without `[DecidableEq]` binders in `Prop` definitions.

We establish bijection invariance along `X ≃ Y`, general-$k$ double-counting identities and
disjoint-pair characterizations (`BlockDesign.crossGroupPairs`,
`BlockDesign.IsUniformSetGDD.card_filter_mem_mul_eq`,
`BlockDesign.IsUniformSetGDD.card_blocks_mul_choose_two`, `BlockDesign.isUniformSetGDD_of_card_eq`,
`BlockDesign.isUniformSetGDD_of_pairMap_inj`), unconditional point-pencil, block-count, and
`3 ∣ u` divisibility laws for $4$-GDDs of type $2^u m^1$, congruence `m % 3 = 2`, upper bound
`m ≤ u - 1`, nonexistence of type $2^4$, lower bound `6 ≤ u` whenever `1 ≤ u` (with sharpness at
`u = 0`), an explicit `14`-block $4$-GDD of type $2^7 = 2^6 2^1$ on `ZMod 7 × ZMod 2`, and infinite
admissible parameter families for `m = 2` and `m = 17`.

## Main declarations

- `BlockDesign.IsSetGDD`, `BlockDesign.isSetGDD_iff_forall_pair`,
  `BlockDesign.isSetGDD_iff_sameGroup`, `BlockDesign.IsKSetGDD`, `BlockDesign.IsUniformSetGDD`,
  `BlockDesign.isUniformSetGDD_iff_isKSetGDD_singleton`,
  `BlockDesign.isUniformSetGDD_iff_sameGroup`: set-theoretic GDDs.
- `BlockDesign.sameGroup`, `BlockDesign.fibersFinset`, `BlockDesign.isParallelClass_fibersFinset`,
  `BlockDesign.groupType`, `BlockDesign.gddType`, `BlockDesign.HasGroupTypeTwoPow`,
  `BlockDesign.HasGroupTypeTwoPowOne`, `BlockDesign.hasGroupTypeTwoPowOne_two_iff`,
  `BlockDesign.IsAdmissibleFourGDDParam`: partitions and group types.
- `BlockDesign.crossGroupPairs`, `BlockDesign.IsParallelClass.two_mul_card_crossGroupPairs`,
  `BlockDesign.IsUniformSetGDD.card_filter_mem_mul_eq`,
  `BlockDesign.IsUniformSetGDD.card_blocks_mul_choose_two`,
  `BlockDesign.IsUniformSetGDD.two_mul_card_blocks_mul_choose_two`,
  `BlockDesign.isUniformSetGDD_of_card_eq`, `BlockDesign.isUniformSetGDD_of_pairMap_inj`:
  general-$k$ counting and disjoint-pair characterizations.
- `BlockDesign.IsUniformSetGDD.isBIBD_of_replicate_one`,
  `BlockDesign.IsUniformSetGDD.isSteinerTriple_of_replicate_one`,
  `BlockDesign.isUniformSetGDD_replicate_one_of_isBIBD`: bridges with $(v, k, 1)$-BIBDs and
  Steiner triple systems.
- `BlockDesign.IsUniformSetGDD.three_mul_card_filter_mem`,
  `BlockDesign.IsUniformSetGDD.three_dvd_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.IsUniformSetGDD.six_mul_card_blocks_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.IsUniformSetGDD.mod_three_eq_two_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.IsUniformSetGDD.le_sub_one_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.not_exists_isUniformSetGDD_four_two_pow_four`,
  `BlockDesign.IsUniformSetGDD.six_le_of_hasGroupTypeTwoPowOne`: $4$-GDD necessary conditions.
- `BlockDesign.gddTwoPowSevenGroups`, `BlockDesign.gddTwoPowSevenBlocks`,
  `BlockDesign.isUniformSetGDD_gddTwoPowSeven`, `BlockDesign.isAdmissibleFourGDDParam_two_of_odd`,
  `BlockDesign.isAdmissibleFourGDDParam_seventeen_of_even`: $2^7$ realization and families.
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Set-Theoretic GDDs, Group Types, and Bijection Invariance -/

section DefsAndMap

variable {X Y : Type*}

/-- A pair `(groups, blocks)` of finite subset families on `X` is a *set-theoretic group divisible
design* (`BlockDesign.IsSetGDD`) if `groups` is a parallel class on `X`, every block meets every
group in at most one point, and every `2`-subset transverse to `groups` lies in a unique block. -/
@[expose] def IsSetGDD (groups blocks : Finset (Finset X)) : Prop :=
  IsParallelClass groups ∧
    (∀ A ∈ blocks, ∀ G ∈ groups, (by classical exact #(A ∩ G)) ≤ 1) ∧
    ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
      (by classical exact #(blocks.filter (S ⊆ ·))) = 1

lemma isSetGDD_def (groups blocks : Finset (Finset X)) :
    IsSetGDD groups blocks ↔ IsParallelClass groups ∧
      (∀ A ∈ blocks, ∀ G ∈ groups, (by classical exact #(A ∩ G)) ≤ 1) ∧
      ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
        (by classical exact #(blocks.filter (S ⊆ ·))) = 1 := Iff.rfl

@[simp, grind =] lemma isSetGDD_iff [DecidableEq X] {groups blocks : Finset (Finset X)} :
    IsSetGDD groups blocks ↔ IsParallelClass groups ∧ (∀ A ∈ blocks, ∀ G ∈ groups, #(A ∩ G) ≤ 1) ∧
      ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) → #(blocks.filter (S ⊆ ·)) = 1 := by
  rw [isSetGDD_def]; congr!

/-- Pairwise point characterization of `BlockDesign.IsSetGDD` over distinct points `x ≠ y`. -/
theorem isSetGDD_iff_forall_pair [DecidableEq X] {groups blocks : Finset (Finset X)} :
    IsSetGDD groups blocks ↔ IsParallelClass groups ∧ (∀ A ∈ blocks, ∀ G ∈ groups, #(A ∩ G) ≤ 1) ∧
      ∀ x y : X, x ≠ y → (∀ G ∈ groups, ¬ (x ∈ G ∧ y ∈ G)) →
        #(blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A)) = 1 := by
  rw [isSetGDD_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y hxy hG ↦ ?_, fun h S hS hG ↦ ?_⟩
  · have hsub : blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A) = blocks.filter ({x, y} ⊆ ·) := by
      ext A; simp [insert_subset_iff]
    rw [hsub]; exact h {x, y} (card_pair hxy) fun G hGm hs ↦
      hG G hGm ⟨hs (mem_insert_self x {y}), hs (mem_insert_of_mem (mem_singleton_self y))⟩
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
    have hsub : blocks.filter ({x, y} ⊆ ·) = blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A) := by
      ext A; simp [insert_subset_iff]
    rw [hsub]; exact h x y hxy fun G hGm hxyG ↦
      hG G hGm (insert_subset hxyG.1 (singleton_subset_iff.mpr hxyG.2))

/-- Two points `x, y : X` lie in the *same group* of `groups` when some `G ∈ groups` contains
both `x` and `y`. -/
@[expose] def sameGroup (groups : Finset (Finset X)) (x y : X) : Prop :=
  ∃ G ∈ groups, x ∈ G ∧ y ∈ G

/-- Definitional unfolding of `BlockDesign.sameGroup`. -/
lemma sameGroup_def (groups : Finset (Finset X)) (x y : X) :
    sameGroup groups x y = (∃ G ∈ groups, x ∈ G ∧ y ∈ G) := rfl

/-- Characterization of `BlockDesign.sameGroup`. -/
@[grind =]
lemma sameGroup_iff (groups : Finset (Finset X)) (x y : X) :
    sameGroup groups x y ↔ ∃ G ∈ groups, x ∈ G ∧ y ∈ G := Iff.rfl

/-- Decidability of `BlockDesign.sameGroup` on types with decidable equality. -/
instance instDecidableRelSameGroup [DecidableEq X] (groups : Finset (Finset X)) :
    DecidableRel (sameGroup groups) :=
  fun x y ↦ decidable_of_iff (∃ G ∈ groups, x ∈ G ∧ y ∈ G) (sameGroup_iff groups x y).symm

lemma sameGroup_symm {groups : Finset (Finset X)} {x y : X}
    (h : sameGroup groups x y) : sameGroup groups y x := by
  rcases h with ⟨G, hG, hx, hy⟩; exact ⟨G, hG, hy, hx⟩

lemma IsParallelClass.sameGroup_refl {groups : Finset (Finset X)}
    (hp : IsParallelClass groups) (x : X) : sameGroup groups x x := by
  obtain ⟨G, hG, hx⟩ := hp.2.2 x
  exact ⟨G, hG, hx, hx⟩

lemma IsParallelClass.sameGroup_trans {groups : Finset (Finset X)}
    (hp : IsParallelClass groups) {x y z : X}
    (hxy : sameGroup groups x y) (hyz : sameGroup groups y z) : sameGroup groups x z := by
  rcases hxy with ⟨G₁, hG₁, hx₁, hy₁⟩
  rcases hyz with ⟨G₂, hG₂, hy₂, hz₂⟩
  exact ⟨G₁, hG₁, hx₁, hp.eq_of_mem hG₁ hG₂ hy₁ hy₂ ▸ hz₂⟩

/-- Same-group characterization of `BlockDesign.IsSetGDD` without `[DecidableEq]`. -/
theorem isSetGDD_iff_sameGroup {groups blocks : Finset (Finset X)} :
    IsSetGDD groups blocks ↔
      IsParallelClass groups ∧
        (∀ ⦃x y : X⦄, sameGroup groups x y → x ≠ y → ∀ A ∈ blocks, ¬ (x ∈ A ∧ y ∈ A)) ∧
        (∀ ⦃x y : X⦄, ¬ sameGroup groups x y → ∃! A, A ∈ blocks ∧ x ∈ A ∧ y ∈ A) := by
  classical
  rw [isSetGDD_iff_forall_pair]
  refine and_congr_right fun hp ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro x y ⟨G, hG, hxG, hyG⟩ hne A hA ⟨hxA, hyA⟩
    have h2le : 2 ≤ #(A ∩ G) := by
      simpa [card_pair hne] using card_le_card
        (insert_subset (mem_inter.mpr ⟨hxA, hxG⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyA, hyG⟩)))
    have h1le := h1 A hA G hG; omega
  · intro x y hnsg
    have hxy : x ≠ y := fun heq ↦ hnsg (heq ▸ hp.sameGroup_refl x)
    have hG : ∀ G ∈ groups, ¬ (x ∈ G ∧ y ∈ G) := fun G hG hxyG ↦ hnsg ⟨G, hG, hxyG⟩
    obtain ⟨A₀, hA₀⟩ := card_eq_one.mp (h2 x y hxy hG)
    have hmem := mem_filter.mp (hA₀ ▸ mem_singleton_self A₀)
    exact ⟨A₀, hmem, fun A hA ↦ mem_singleton.mp (hA₀ ▸ mem_filter.mpr hA)⟩
  · intro A hA G hG
    by_contra! hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
    obtain ⟨hxA, hxG⟩ := mem_inter.mp hx; obtain ⟨hyA, hyG⟩ := mem_inter.mp hy
    exact h1 ⟨G, hG, hxG, hyG⟩ hxy A hA ⟨hxA, hyA⟩
  · intro x y _ hG
    have hnsg : ¬ sameGroup groups x y := fun ⟨G, hGm, hxyG⟩ ↦ hG G hGm hxyG
    obtain ⟨A₀, hA₀, huniq⟩ := h2 hnsg
    refine card_eq_one.mpr ⟨A₀, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr hA₀, fun A hA ↦ ?_⟩⟩
    exact huniq A (mem_filter.mp hA)

/-- Distinct points in the same group of a set-theoretic GDD never lie in a common block. -/
lemma IsSetGDD.no_sameGroup_pair {groups blocks : Finset (Finset X)} (h : IsSetGDD groups blocks) :
    ∀ ⦃x y : X⦄, sameGroup groups x y → x ≠ y → ∀ A ∈ blocks, ¬ (x ∈ A ∧ y ∈ A) :=
  (isSetGDD_iff_sameGroup.mp h).2.1

/-- Any two points from distinct groups of a set-theoretic GDD lie in a unique block. -/
lemma IsSetGDD.existsUnique_block {groups blocks : Finset (Finset X)} (h : IsSetGDD groups blocks) :
    ∀ ⦃x y : X⦄, ¬ sameGroup groups x y → ∃! A, A ∈ blocks ∧ x ∈ A ∧ y ∈ A :=
  (isSetGDD_iff_sameGroup.mp h).2.2

/-- A set-theoretic GDD `(groups, blocks)` is a *$K$-GDD* (`BlockDesign.IsKSetGDD`) if `#A ∈ K`
for every block `A ∈ blocks`. -/
@[expose] def IsKSetGDD (K : Set ℕ) (groups blocks : Finset (Finset X)) : Prop :=
  IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A ∈ K

lemma isKSetGDD_def (K : Set ℕ) (groups blocks : Finset (Finset X)) :
    IsKSetGDD K groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A ∈ K := Iff.rfl

@[simp, grind =] lemma isKSetGDD_iff {K : Set ℕ} {groups blocks : Finset (Finset X)} :
    IsKSetGDD K groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A ∈ K := Iff.rfl

/-- A set-theoretic GDD `(groups, blocks)` is a *uniform $k$-GDD* (`BlockDesign.IsUniformSetGDD`)
if `#A = k` for every block `A ∈ blocks`. -/
@[expose] def IsUniformSetGDD (k : ℕ) (groups blocks : Finset (Finset X)) : Prop :=
  IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k

lemma isUniformSetGDD_def (k : ℕ) (groups blocks : Finset (Finset X)) :
    IsUniformSetGDD k groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k := Iff.rfl

@[simp, grind =] lemma isUniformSetGDD_iff {k : ℕ} {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k := Iff.rfl

/-- A uniform $k$-GDD is equivalently a `{k}`-GDD (`BlockDesign.IsKSetGDD {k}`). -/
theorem isUniformSetGDD_iff_isKSetGDD_singleton {k : ℕ} {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k groups blocks ↔ IsKSetGDD {k} groups blocks := by simp

/-- Same-group characterization of `BlockDesign.IsUniformSetGDD`. -/
theorem isUniformSetGDD_iff_sameGroup {k : ℕ} {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k groups blocks ↔
      IsParallelClass groups ∧ (∀ A ∈ blocks, #A = k) ∧
        (∀ ⦃x y : X⦄, sameGroup groups x y → x ≠ y → ∀ A ∈ blocks, ¬ (x ∈ A ∧ y ∈ A)) ∧
        (∀ ⦃x y : X⦄, ¬ sameGroup groups x y → ∃! A, A ∈ blocks ∧ x ∈ A ∧ y ∈ A) := by
  rw [isUniformSetGDD_iff, isSetGDD_iff_sameGroup]; tauto

/-- Fibers of a map `f : X → ι` as a finite family of subsets of `X`. -/
@[expose] def fibersFinset {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (f : X → ι) : Finset (Finset X) :=
  Finset.univ.image fun i : ι ↦ Finset.univ.filter fun x : X ↦ f x = i

lemma fibersFinset_def {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (f : X → ι) :
    fibersFinset f = Finset.univ.image fun i : ι ↦ Finset.univ.filter fun x : X ↦ f x = i := rfl

@[grind =]
lemma mem_fibersFinset_iff {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    {f : X → ι} {G : Finset X} :
    G ∈ fibersFinset f ↔ ∃ i : ι, Finset.univ.filter (fun x : X ↦ f x = i) = G := by
  simp [fibersFinset_def]

lemma isParallelClass_fibersFinset {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X]
    [DecidableEq ι] {f : X → ι} (hsurj : Function.Surjective f) :
    IsParallelClass (fibersFinset f) := by
  rw [isParallelClass_iff_forall]
  refine ⟨fun G hG ↦ ?_, fun G₁ hG₁ G₂ hG₂ hne ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_fibersFinset_iff.mp hG
    obtain ⟨x, hx⟩ := hsurj i
    exact ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
  · obtain ⟨i₁, rfl⟩ := mem_fibersFinset_iff.mp hG₁
    obtain ⟨i₂, rfl⟩ := mem_fibersFinset_iff.mp hG₂
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hne (by rw [← (mem_filter.mp hx₁).2, ← (mem_filter.mp hx₂).2])
  · exact ⟨Finset.univ.filter (fun y ↦ f y = f x),
      mem_fibersFinset_iff.mpr ⟨f x, rfl⟩, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩

@[simp, grind =]
lemma sameGroup_fibersFinset_iff {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    {f : X → ι} (x y : X) :
    sameGroup (fibersFinset f) x y ↔ f x = f y := by
  constructor
  · rintro ⟨G, hG, hx, hy⟩
    obtain ⟨i, rfl⟩ := mem_fibersFinset_iff.mp hG
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro hxy
    refine ⟨Finset.univ.filter (fun z ↦ f z = f x),
      mem_fibersFinset_iff.mpr ⟨f x, rfl⟩,
      mem_filter.mpr ⟨mem_univ x, rfl⟩,
      mem_filter.mpr ⟨mem_univ y, hxy.symm⟩⟩

lemma fibersFinset_map_card {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    {f : X → ι} (hsurj : Function.Surjective f) :
    (fibersFinset f).val.map Finset.card =
      Finset.univ.val.map fun i : ι ↦ #(Finset.univ.filter fun x : X ↦ f x = i) := by
  have hinj : Function.Injective (fun i : ι ↦ Finset.univ.filter fun x : X ↦ f x = i) := by
    intro i₁ i₂ h
    obtain ⟨x, hx⟩ := hsurj i₁
    have h' : Finset.univ.filter (fun x : X ↦ f x = i₁) =
        Finset.univ.filter (fun x : X ↦ f x = i₂) := h
    have hx₂ : x ∈ Finset.univ.filter (fun y ↦ f y = i₂) :=
      h' ▸ mem_filter.mpr ⟨mem_univ x, hx⟩
    exact hx.symm.trans (mem_filter.mp hx₂).2
  rw [fibersFinset_def, Finset.image_val_of_injOn (fun _ _ _ _ h ↦ hinj h), Multiset.map_map]
  rfl

/-- The *group-type multiset* (`BlockDesign.groupType`) of `groups : Finset (Finset X)`. -/
@[expose] def groupType (groups : Finset (Finset X)) : Multiset ℕ := groups.val.map Finset.card

lemma groupType_def (groups : Finset (Finset X)) : groupType groups = groups.val.map Finset.card :=
  rfl

@[simp, grind =] lemma card_groupType (groups : Finset (Finset X)) :
    (groupType groups).card = #groups := by simp [groupType]

@[simp, grind =] lemma sum_groupType (groups : Finset (Finset X)) :
    (groupType groups).sum = ∑ G ∈ groups, #G := rfl

/-- When `groups` is a parallel class on `X`, `(groupType groups).sum = Fintype.card X`. -/
theorem IsParallelClass.sum_groupType_eq_card [Fintype X] {groups : Finset (Finset X)}
    (h : IsParallelClass groups) : (groupType groups).sum = Fintype.card X :=
  (sum_groupType groups).trans h.sum_card_eq

/-- Group-type multiset of the fiber partition of a surjective map `f : X → ι`. -/
lemma groupType_fibersFinset {ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    {f : X → ι} (hsurj : Function.Surjective f) :
    groupType (fibersFinset f) =
      Finset.univ.val.map fun i : ι ↦ #(Finset.univ.filter fun x : X ↦ f x = i) :=
  fibersFinset_map_card hsurj

/-- Type multiset $g_1^{u_1} \cdots g_r^{u_r}$ constructed from a list of `(size, multiplicity)`
pairs. -/
@[expose] def gddType (spec : List (ℕ × ℕ)) : Multiset ℕ :=
  Multiset.ofList (spec.flatMap fun p ↦ List.replicate p.2 p.1)

lemma gddType_def (spec : List (ℕ × ℕ)) :
    gddType spec = Multiset.ofList (spec.flatMap fun p ↦ List.replicate p.2 p.1) := rfl

@[simp, grind =]
lemma gddType_nil : gddType [] = 0 := rfl

@[simp, grind =]
lemma gddType_cons (g u : ℕ) (rest : List (ℕ × ℕ)) :
    gddType ((g, u) :: rest) = Multiset.replicate u g + gddType rest := by
  rw [gddType_def, List.flatMap_cons, gddType_def, ← Multiset.coe_add, Multiset.coe_replicate]

@[simp, grind =]
lemma gddType_append (s₁ s₂ : List (ℕ × ℕ)) :
    gddType (s₁ ++ s₂) = gddType s₁ + gddType s₂ := by
  simp [gddType_def, List.flatMap_append]

lemma gddType_sum (spec : List (ℕ × ℕ)) :
    (gddType spec).sum = (spec.map fun p ↦ p.1 * p.2).sum := by
  induction spec with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨g, u⟩
    simp [ih, Nat.mul_comm]

/-- A group family `groups` has *uniform exponential type $2^u$* (`BlockDesign.HasGroupTypeTwoPow`)
if `#groups = u` and every `G ∈ groups` has `#G = 2`. -/
@[expose] def HasGroupTypeTwoPow (u : ℕ) (groups : Finset (Finset X)) : Prop :=
  #groups = u ∧ ∀ G ∈ groups, #G = 2

lemma hasGroupTypeTwoPow_def (u : ℕ) (groups : Finset (Finset X)) :
    HasGroupTypeTwoPow u groups ↔ #groups = u ∧ ∀ G ∈ groups, #G = 2 := Iff.rfl

@[simp, grind =] lemma hasGroupTypeTwoPow_iff {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u groups ↔ #groups = u ∧ ∀ G ∈ groups, #G = 2 := Iff.rfl

/-- `BlockDesign.HasGroupTypeTwoPow u groups` holds iff `groupType groups = Multiset.replicate u 2`.
-/
theorem hasGroupTypeTwoPow_iff_groupType_eq {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u groups ↔ groupType groups = Multiset.replicate u 2 := by
  rw [hasGroupTypeTwoPow_def, Multiset.eq_replicate, card_groupType]
  refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h G hG ↦
    h #G (Multiset.mem_map_of_mem Finset.card (mem_val.mpr hG))⟩
  rcases Multiset.mem_map.mp hn with ⟨G, hG, rfl⟩; exact h G (mem_val.mp hG)

/-- `BlockDesign.HasGroupTypeTwoPow u groups` holds iff `groupType groups = gddType [(2, u)]`. -/
theorem hasGroupTypeTwoPow_iff_groupType_eq_gddType {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u groups ↔ groupType groups = gddType [(2, u)] := by
  rw [hasGroupTypeTwoPow_iff_groupType_eq, gddType_cons, gddType_nil, add_zero]

/-- If `groups` is a parallel class on `X` of type $2^u$, then `Fintype.card X = 2 * u`. -/
theorem IsParallelClass.card_eq_of_hasGroupTypeTwoPow [Fintype X] {u : ℕ}
    {groups : Finset (Finset X)} (hp : IsParallelClass groups) (ht : HasGroupTypeTwoPow u groups) :
    Fintype.card X = 2 * u := (hp.card_ground_eq_mul ht.2).trans (ht.1 ▸ rfl)

/-- A group family `groups` has *mixed exponential type $2^u m^1$*
(`BlockDesign.HasGroupTypeTwoPowOne`) if there exists `G₀ ∈ groups` with `#G₀ = m` such that
`groups.erase G₀` has uniform exponential type $2^u$. -/
@[expose] def HasGroupTypeTwoPowOne (u m : ℕ) (groups : Finset (Finset X)) : Prop :=
  ∃ G₀ ∈ groups, #G₀ = m ∧ @HasGroupTypeTwoPow X u (by classical exact groups.erase G₀)

lemma hasGroupTypeTwoPowOne_def (u m : ℕ) (groups : Finset (Finset X)) :
    HasGroupTypeTwoPowOne u m groups ↔
      ∃ G₀ ∈ groups, #G₀ = m ∧ @HasGroupTypeTwoPow X u (by classical exact groups.erase G₀) :=
  Iff.rfl

@[simp, grind =] lemma hasGroupTypeTwoPowOne_iff [DecidableEq X] {u m : ℕ}
    {groups : Finset (Finset X)} : HasGroupTypeTwoPowOne u m groups ↔
      ∃ G₀ ∈ groups, #G₀ = m ∧ HasGroupTypeTwoPow u (groups.erase G₀) := by
  rw [hasGroupTypeTwoPowOne_def]; congr!

/-- `BlockDesign.HasGroupTypeTwoPowOne u m groups` holds iff
`groupType groups = m ::ₘ Multiset.replicate u 2`. -/
theorem hasGroupTypeTwoPowOne_iff_groupType_eq {u m : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u m groups ↔ groupType groups = m ::ₘ Multiset.replicate u 2 := by
  classical
  rw [hasGroupTypeTwoPowOne_iff]; refine ⟨fun ⟨G₀, hG₀, hm, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← hm, groupType_def, ← Multiset.cons_erase (mem_val.mpr hG₀), ← erase_val,
      Multiset.map_cons, ← groupType_def, hasGroupTypeTwoPow_iff_groupType_eq.mp hu]
  · rcases Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self m _) with ⟨G₀, hG₀v, rfl⟩
    refine ⟨G₀, mem_val.mp hG₀v, rfl, hasGroupTypeTwoPow_iff_groupType_eq.mpr ?_⟩
    rw [groupType_def, ← Multiset.cons_erase hG₀v, ← erase_val, Multiset.map_cons,
      ← groupType_def] at h
    exact (Multiset.cons_inj_right _).mp h

/-- `BlockDesign.HasGroupTypeTwoPowOne u m groups` holds iff
`groupType groups = gddType [(m, 1), (2, u)]`. -/
theorem hasGroupTypeTwoPowOne_iff_groupType_eq_gddType {u m : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u m groups ↔ groupType groups = gddType [(m, 1), (2, u)] := by
  rw [hasGroupTypeTwoPowOne_iff_groupType_eq, gddType_cons, gddType_cons, gddType_nil, add_zero,
    Multiset.replicate_one, Multiset.singleton_add]

/-- Exponential type $2^u 2^1$ is equivalent to uniform exponential type $2^{u + 1}$. -/
@[simp, grind =] theorem hasGroupTypeTwoPowOne_two_iff {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u 2 groups ↔ HasGroupTypeTwoPow (u + 1) groups := by
  rw [hasGroupTypeTwoPowOne_iff_groupType_eq, hasGroupTypeTwoPow_iff_groupType_eq,
    Multiset.replicate_succ]

/-- If `groups` is a parallel class on `X` of type $2^u m^1$, then `Fintype.card X = 2 * u + m`. -/
theorem IsParallelClass.card_eq_of_hasGroupTypeTwoPowOne [Fintype X] {u m : ℕ}
    {groups : Finset (Finset X)} (hp : IsParallelClass groups)
    (ht : HasGroupTypeTwoPowOne u m groups) : Fintype.card X = 2 * u + m := by
  rw [← hp.sum_groupType_eq_card, hasGroupTypeTwoPowOne_iff_groupType_eq.mp ht, Multiset.sum_cons,
    Multiset.sum_replicate, smul_eq_mul]; omega

/-- If `groups` is a parallel class of type $2^u m^1$, then `1 ≤ m`. -/
theorem IsParallelClass.one_le_of_hasGroupTypeTwoPowOne {u m : ℕ} {groups : Finset (Finset X)}
    (hp : IsParallelClass groups) (ht : HasGroupTypeTwoPowOne u m groups) : 1 ≤ m := by
  obtain ⟨G₀, hG₀, rfl, -⟩ := ht; exact card_pos.mpr (hp.1 G₀ hG₀)

/-- Any ground type admitting a parallel class of finite subsets is finite. -/
theorem IsParallelClass.nonempty_fintype {P : Finset (Finset X)} (hP : IsParallelClass P) :
    Nonempty (Fintype X) := by
  classical exact ⟨⟨P.biUnion id, fun x ↦ mem_biUnion.mpr (hP.2.2 x)⟩⟩

/-- Admissible Ge–Ling parameter pairs `(u, m)` for $4$-GDDs of exponential type $2^u m^1$. -/
@[expose] def IsAdmissibleFourGDDParam (u m : ℕ) : Prop :=
  6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
    (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
    (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44)

lemma isAdmissibleFourGDDParam_def (u m : ℕ) :
    IsAdmissibleFourGDDParam u m ↔ 6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
      (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
      (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44) := Iff.rfl

@[simp, grind =] lemma isAdmissibleFourGDDParam_iff {u m : ℕ} :
    IsAdmissibleFourGDDParam u m ↔ 6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
      (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
      (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44) := Iff.rfl

private lemma map_finsetCongr_symm_map' (e : X ≃ Y) (P : Finset (Finset X)) :
    (P.map e.finsetCongr.toEmbedding).map e.symm.finsetCongr.toEmbedding = P := by
  ext B; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, e.finsetCongr.symm_apply_apply B⟩⟩
  rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hB₀

/-- Transporting a set-theoretic GDD along `e : X ≃ Y` yields a set-theoretic GDD on `Y`. -/
theorem IsSetGDD.map (e : X ≃ Y) {groups blocks : Finset (Finset X)} (h : IsSetGDD groups blocks) :
    IsSetGDD (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) := by
  classical
  rw [isSetGDD_iff] at h ⊢
  refine ⟨h.1.map e, fun _ hA _ hG ↦ ?_, fun S hS hG ↦ ?_⟩
  · rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩; rcases mem_map.mp hG with ⟨G₀, hG₀, rfl⟩
    change #(A₀.map e.toEmbedding ∩ G₀.map e.toEmbedding) ≤ 1
    rw [← map_inter, card_map]; exact h.2.1 A₀ hA₀ G₀ hG₀
  · have hG₀ (G₀ : Finset X) (hG₀ : G₀ ∈ groups) : ¬ e.symm.finsetCongr S ⊆ G₀ := fun hsub ↦
      hG (e.finsetCongr G₀) (mem_map_of_mem e.finsetCongr.toEmbedding hG₀) fun y hy ↦ by
        simpa using mem_map_of_mem e.toEmbedding (hsub (mem_map.mpr ⟨y, hy, rfl⟩))
    have hbij : #(blocks.map e.finsetCongr.toEmbedding |>.filter (S ⊆ ·)) =
        #(blocks.filter (e.symm.finsetCongr S ⊆ ·)) := by
      rw [filter_map, card_map]; congr 1; ext A; rw [mem_filter, mem_filter]
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      refine and_congr_right fun _ ↦ ⟨fun hs x hx ↦ ?_, fun hs y hy ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨y, hy, rfl⟩; rcases mem_map.mp (hs hy) with ⟨z, hz, rfl⟩
        simpa using hz
      · simpa using mem_map_of_mem e.toEmbedding (hs (mem_map_of_mem e.symm.toEmbedding hy))
    rw [hbij]; exact h.2.2 _ (by simpa using hS) hG₀

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsSetGDD`. -/
@[simp, grind =] theorem isSetGDD_map_iff (e : X ≃ Y) {groups blocks : Finset (Finset X)} :
    IsSetGDD (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) ↔
      IsSetGDD groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map'] using h.map e.symm, fun h ↦ h.map e⟩

/-- Transporting a $K$-GDD along `e : X ≃ Y` yields a $K$-GDD on `Y`. -/
theorem IsKSetGDD.map (e : X ≃ Y) {K : Set ℕ} {groups blocks : Finset (Finset X)}
    (h : IsKSetGDD K groups blocks) :
    IsKSetGDD K (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) :=
  ⟨h.1.map e, fun _ hA ↦ by rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩; simpa using h.2 A₀ hA₀⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsKSetGDD`. -/
@[grind =] theorem isKSetGDD_map_iff (e : X ≃ Y) {K : Set ℕ} {groups blocks : Finset (Finset X)} :
    IsKSetGDD K (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) ↔
      IsKSetGDD K groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map'] using h.map e.symm, fun h ↦ h.map e⟩

/-- Transporting a uniform $k$-GDD along `e : X ≃ Y` yields a uniform $k$-GDD on `Y`. -/
theorem IsUniformSetGDD.map (e : X ≃ Y) {k : ℕ} {groups blocks : Finset (Finset X)}
    (h : IsUniformSetGDD k groups blocks) :
    IsUniformSetGDD k (groups.map e.finsetCongr.toEmbedding)
      (blocks.map e.finsetCongr.toEmbedding) :=
  ⟨h.1.map e, fun _ hA ↦ by rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩; simpa using h.2 A₀ hA₀⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsUniformSetGDD`. -/
@[grind =] theorem isUniformSetGDD_map_iff (e : X ≃ Y) {k : ℕ}
    {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k (groups.map e.finsetCongr.toEmbedding)
      (blocks.map e.finsetCongr.toEmbedding) ↔ IsUniformSetGDD k groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map'] using h.map e.symm, fun h ↦ h.map e⟩

/-- Transport along `e : X ≃ Y` preserves `BlockDesign.groupType`. -/
@[simp, grind =] theorem groupType_map (e : X ≃ Y) (groups : Finset (Finset X)) :
    groupType (groups.map e.finsetCongr.toEmbedding) = groupType groups := by
  rw [groupType_def, groupType_def, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ by simp

/-- Transporting a group family of type $2^u$ along `e : X ≃ Y` preserves type $2^u$. -/
theorem HasGroupTypeTwoPow.map (e : X ≃ Y) {u : ℕ} {groups : Finset (Finset X)}
    (h : HasGroupTypeTwoPow u groups) :
    HasGroupTypeTwoPow u (groups.map e.finsetCongr.toEmbedding) := by
  rwa [hasGroupTypeTwoPow_iff_groupType_eq, groupType_map, ← hasGroupTypeTwoPow_iff_groupType_eq]

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.HasGroupTypeTwoPow`. -/
@[grind =] theorem hasGroupTypeTwoPow_map_iff (e : X ≃ Y) {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u (groups.map e.finsetCongr.toEmbedding) ↔ HasGroupTypeTwoPow u groups := by
  rw [hasGroupTypeTwoPow_iff_groupType_eq, groupType_map, ← hasGroupTypeTwoPow_iff_groupType_eq]

/-- Transporting a group family of type $2^u m^1$ along `e : X ≃ Y` preserves type $2^u m^1$. -/
theorem HasGroupTypeTwoPowOne.map (e : X ≃ Y) {u m : ℕ} {groups : Finset (Finset X)}
    (h : HasGroupTypeTwoPowOne u m groups) :
    HasGroupTypeTwoPowOne u m (groups.map e.finsetCongr.toEmbedding) := by
  rwa [hasGroupTypeTwoPowOne_iff_groupType_eq, groupType_map,
    ← hasGroupTypeTwoPowOne_iff_groupType_eq]

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.HasGroupTypeTwoPowOne`. -/
@[simp, grind =] theorem hasGroupTypeTwoPowOne_map_iff (e : X ≃ Y) {u m : ℕ}
    {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u m (groups.map e.finsetCongr.toEmbedding) ↔
      HasGroupTypeTwoPowOne u m groups := by
  rw [hasGroupTypeTwoPowOne_iff_groupType_eq, groupType_map,
    ← hasGroupTypeTwoPowOne_iff_groupType_eq]

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.sameGroup`. -/
@[simp, grind =]
theorem sameGroup_map (e : X ≃ Y) {groups : Finset (Finset X)} (x y : X) :
    sameGroup (groups.map e.finsetCongr.toEmbedding) (e x) (e y) ↔ sameGroup groups x y := by
  simp only [sameGroup_iff, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨_, ⟨G, hG, rfl⟩, hx, hy⟩
    simp only [mem_map, Equiv.coe_toEmbedding, e.apply_eq_iff_eq, exists_eq_right] at hx hy
    exact ⟨G, hG, hx, hy⟩
  · rintro ⟨G, hG, hx, hy⟩
    exact ⟨G.map e.toEmbedding, ⟨G, hG, rfl⟩, by simp [hx], by simp [hy]⟩

end DefsAndMap

/-! ### Section 2: General-`k` Counting Identities and Disjoint-Pair Characterizations -/

section GeneralCountingAndCharacterizations

variable {X : Type*}

/-- The finite set of $2$-element subsets `{x, y} ⊆ X` whose endpoints lie in distinct groups
of `groups`. -/
@[expose] def crossGroupPairs [Fintype X] [DecidableEq X] (groups : Finset (Finset X)) :
    Finset (Finset X) :=
  ((Finset.univ : Finset X).powersetCard 2).filter
    fun e ↦ ∀ x ∈ e, ∀ y ∈ e, sameGroup groups x y → x = y

lemma crossGroupPairs_def [Fintype X] [DecidableEq X] (groups : Finset (Finset X)) :
    crossGroupPairs groups =
      ((Finset.univ : Finset X).powersetCard 2).filter
        fun e ↦ ∀ x ∈ e, ∀ y ∈ e, sameGroup groups x y → x = y := rfl

@[simp, grind =]
lemma mem_crossGroupPairs_iff [Fintype X] [DecidableEq X] {groups : Finset (Finset X)}
    {e : Finset X} :
    e ∈ crossGroupPairs groups ↔
      #e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, sameGroup groups x y → x = y := by
  simp [crossGroupPairs_def]

lemma pair_mem_crossGroupPairs_iff [Fintype X] [DecidableEq X] {groups : Finset (Finset X)}
    {x y : X} (hxy : x ≠ y) :
    ({x, y} : Finset X) ∈ crossGroupPairs groups ↔ ¬ sameGroup groups x y := by
  rw [mem_crossGroupPairs_iff]
  refine ⟨fun h hsg ↦ hxy (h.2 x (by simp) y (by simp) hsg), fun hnsg ↦ ?_⟩
  refine ⟨Finset.card_pair hxy, fun a ha b hb hsg ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact False.elim (hnsg hsg)
  · exact False.elim (hnsg (sameGroup_symm hsg))
  · rfl

/-- Twice the number of cross-group pairs of a parallel class equals
`|X|^2 - ∑ G ∈ groups, |G|^2`. -/
theorem IsParallelClass.two_mul_card_crossGroupPairs [Fintype X] [DecidableEq X]
    {groups : Finset (Finset X)} (hp : IsParallelClass groups) :
    2 * #(crossGroupPairs groups) = (Fintype.card X) ^ 2 - ∑ G ∈ groups, (#G) ^ 2 := by
  let orderedCross : Finset (X × X) :=
    Finset.univ.filter fun p : X × X ↦ ¬ sameGroup groups p.1 p.2
  have hord_pair : #orderedCross = 2 * #(crossGroupPairs groups) := by
    have hmap : orderedCross = (crossGroupPairs groups).biUnion fun e ↦ e.offDiag := by
      ext ⟨x, y⟩
      simp only [orderedCross, mem_filter, mem_univ, true_and, mem_biUnion, mem_offDiag,
        mem_crossGroupPairs_iff]
      constructor
      · intro hnsg
        have hxy : x ≠ y := fun h ↦ hnsg (h ▸ hp.sameGroup_refl x)
        refine ⟨{x, y}, ⟨Finset.card_pair hxy, ?_⟩, by simp, by simp, hxy⟩
        intro a ha b hb hsg
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact False.elim (hnsg hsg)
        · exact False.elim (hnsg (sameGroup_symm hsg))
        · rfl
      · rintro ⟨e, ⟨_, hediff⟩, hx, hy, hxy⟩ hsg; exact hxy (hediff x hx y hy hsg)
    rw [hmap, Finset.card_biUnion]
    · have hterm : ∀ e ∈ crossGroupPairs groups, #(e.offDiag) = 2 := fun e he ↦ by
        rw [Finset.offDiag_card, (mem_crossGroupPairs_iff.mp he).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ hxy₁ hxy₂; simp only [mem_offDiag] at hxy₁ hxy₂
      obtain ⟨a₁, b₁, _, rfl⟩ := Finset.card_eq_two.mp (mem_crossGroupPairs_iff.mp he₁).1
      obtain ⟨a₂, b₂, _, rfl⟩ := Finset.card_eq_two.mp (mem_crossGroupPairs_iff.mp he₂).1
      have h1 : ({x, y} : Finset X) = {a₁, b₁} := by
        ext z; simp only [mem_insert, mem_singleton] at hxy₁ ⊢
        rcases hxy₁ with ⟨rfl | rfl, rfl | rfl, _⟩ <;> tauto
      have h2 : ({x, y} : Finset X) = {a₂, b₂} := by
        ext z; simp only [mem_insert, mem_singleton] at hxy₂ ⊢
        rcases hxy₂ with ⟨rfl | rfl, rfl | rfl, _⟩ <;> tauto
      exact hne (h1.symm.trans h2)
  have hsame_set : (Finset.univ.filter fun p : X × X ↦ sameGroup groups p.1 p.2) =
      groups.biUnion fun G ↦ G ×ˢ G := by ext ⟨x, y⟩; simp [sameGroup_iff]
  have hsame_card : #(Finset.univ.filter fun p : X × X ↦ sameGroup groups p.1 p.2) =
      ∑ G ∈ groups, (#G) ^ 2 := by
    rw [hsame_set, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun G _ ↦ by rw [Finset.card_product, sq]
    · intro G₁ hG₁ G₂ hG₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2; simp only [mem_product] at h1 h2
      exact hne (hp.eq_of_mem hG₁ hG₂ h1.1 h2.1)
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (X × X))) (p := fun p ↦ sameGroup groups p.1 p.2)
  rw [hsame_card, Finset.card_univ, Fintype.card_prod, ← sq] at hcompl
  have hord_eq : #orderedCross =
      #(Finset.univ.filter fun p : X × X ↦ ¬ sameGroup groups p.1 p.2) := rfl
  rw [← hord_eq, hord_pair] at hcompl; omega

/-- Point degree identity for any uniform $k$-GDD: a point `x` in group `G` lies in
`(|X| - |G|) / (k - 1)` blocks (`#(blocks.filter (x ∈ ·)) * (k - 1) = Fintype.card X - #G`). -/
theorem IsUniformSetGDD.card_filter_mem_mul_eq [Fintype X] [DecidableEq X] {k : ℕ}
    {groups blocks : Finset (Finset X)} (h : IsUniformSetGDD k groups blocks)
    {G : Finset X} (hG : G ∈ groups) {x : X} (hx : x ∈ G) :
    #(blocks.filter (x ∈ ·)) * (k - 1) = Fintype.card X - #G := by
  have hgdd := isSetGDD_iff_sameGroup.mp h.1
  have hLHS : #((Finset.univ : Finset X) \ G) = Fintype.card X - #G := by
    rw [card_sdiff_of_subset (subset_univ G), card_univ]
  have h1 : ∀ y ∈ (Finset.univ : Finset X) \ G,
      #(blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A)) = 1 := by
    intro y hy
    have hyG : y ∉ G := (mem_sdiff.mp hy).2
    have hnsg : ¬ sameGroup groups x y := by
      rintro ⟨G', hG', hx', hy'⟩
      exact hyG (hgdd.1.eq_of_mem hG hG' hx hx' ▸ hy')
    obtain ⟨A₀, hA₀, huniq⟩ := hgdd.2.2 hnsg
    refine Finset.card_eq_one.mpr ⟨A₀, eq_singleton_iff_unique_mem.mpr ⟨?_, fun A hA ↦ ?_⟩⟩
    · rw [mem_filter]; exact hA₀
    · rw [mem_filter] at hA; exact huniq A hA
  have hcount1 : ∑ y ∈ (Finset.univ : Finset X) \ G,
      #(blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A)) = Fintype.card X - #G := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hLHS]
  have hcount2 : ∑ y ∈ (Finset.univ : Finset X) \ G,
      #(blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A)) =
      ∑ A ∈ blocks.filter (x ∈ ·), #(A.erase x) := by
    calc
      ∑ y ∈ (Finset.univ : Finset X) \ G, #(blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A))
        = ∑ y ∈ (Finset.univ : Finset X) \ G,
            ∑ A ∈ blocks.filter (x ∈ ·), if y ∈ A then 1 else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.card_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA]
      _ = ∑ A ∈ blocks.filter (x ∈ ·), ∑ y ∈ (Finset.univ : Finset X) \ G,
            if y ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ A ∈ blocks.filter (x ∈ ·), #(A.erase x) := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hxA : x ∈ A := (mem_filter.mp hA).2
          have hAmem : A ∈ blocks := (mem_filter.mp hA).1
          rw [← Finset.card_filter]; congr 1; ext y
          simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_erase, ne_eq]
          constructor
          · rintro ⟨hyG, hyA⟩; exact ⟨fun hyx ↦ hyG (hyx ▸ hx), hyA⟩
          · rintro ⟨hyx, hyA⟩
            exact ⟨fun hyG ↦ hgdd.2.1 ⟨G, hG, hx, hyG⟩ (Ne.symm hyx) A hAmem ⟨hxA, hyA⟩, hyA⟩
  have hcard_erase : ∀ A ∈ blocks.filter (x ∈ ·), #(A.erase x) = k - 1 := fun A hA ↦ by
    rw [card_erase_of_mem (mem_filter.mp hA).2, h.2 A (mem_filter.mp hA).1]
  rw [hcount1, Finset.sum_congr rfl hcard_erase, Finset.sum_const, smul_eq_mul] at hcount2
  exact hcount2.symm

/-- Total block-pair identity for any uniform $k$-GDD:
`#blocks * k.choose 2 = #(crossGroupPairs groups)`. -/
theorem IsUniformSetGDD.card_blocks_mul_choose_two [Fintype X] [DecidableEq X] {k : ℕ}
    {groups blocks : Finset (Finset X)} (h : IsUniformSetGDD k groups blocks) :
    #blocks * k.choose 2 = #(crossGroupPairs groups) := by
  have hmap : #(crossGroupPairs groups) = #blocks * k.choose 2 := by
    symm
    have hsum : #blocks * k.choose 2 = ∑ A ∈ blocks, #(A.powersetCard 2) := by
      have hterm : ∀ A ∈ blocks, #(A.powersetCard 2) = k.choose 2 := fun A hA ↦ by
        rw [card_powersetCard, h.2 A hA]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hsum, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨A, e⟩ hp
      rw [mem_sigma, mem_powersetCard] at hp
      rw [mem_crossGroupPairs_iff]
      refine ⟨hp.2.2, fun x hx y hy hsg ↦ ?_⟩
      by_contra hne
      exact h.1.no_sameGroup_pair hsg hne A hp.1 ⟨hp.2.1 hx, hp.2.1 hy⟩
    · rintro ⟨A₁, e₁⟩ hp₁ ⟨A₂, e₂⟩ hp₂ heq
      dsimp only at heq; subst heq
      rw [mem_sigma, mem_powersetCard] at hp₁ hp₂
      obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hp₁.2.2
      have hx₁ : x ∈ A₁ := hp₁.2.1 (he ▸ by simp)
      have hy₁ : y ∈ A₁ := hp₁.2.1 (he ▸ by simp)
      have hx₂ : x ∈ A₂ := hp₂.2.1 (he ▸ by simp)
      have hy₂ : y ∈ A₂ := hp₂.2.1 (he ▸ by simp)
      have hnsg : ¬ sameGroup groups x y := fun hsg ↦
        h.1.no_sameGroup_pair hsg hxy A₁ hp₁.1 ⟨hx₁, hy₁⟩
      have hA : A₁ = A₂ := (h.1.existsUnique_block hnsg).unique ⟨hp₁.1, hx₁, hy₁⟩ ⟨hp₂.1, hx₂, hy₂⟩
      subst hA; rfl
    · intro e he
      rw [mem_crossGroupPairs_iff] at he
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he.1
      have hnsg : ¬ sameGroup groups x y := fun hsg ↦ hxy (he.2 x (by simp) y (by simp) hsg)
      obtain ⟨A, ⟨hA, hxA, hyA⟩, _⟩ := h.1.existsUnique_block hnsg
      refine ⟨⟨A, {x, y}⟩, mem_sigma.mpr ⟨hA, mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩⟩, rfl⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  exact hmap.symm

/-- Squared group-size block-pair identity for any uniform $k$-GDD:
`2 * (#blocks * k.choose 2) = |X|^2 - ∑ G ∈ groups, |G|^2`. -/
theorem IsUniformSetGDD.two_mul_card_blocks_mul_choose_two [Fintype X] {k : ℕ}
    {groups blocks : Finset (Finset X)} (h : IsUniformSetGDD k groups blocks) :
    2 * (#blocks * k.choose 2) = (Fintype.card X) ^ 2 - ∑ G ∈ groups, (#G) ^ 2 := by
  classical
  rw [h.card_blocks_mul_choose_two, h.1.1.two_mul_card_crossGroupPairs]

/-- Disjoint-pair pigeonhole characterization of `BlockDesign.IsUniformSetGDD`: a family of
`k`-blocks with no same-group pair, pairwise intersections of size at most `1`, and total pair count
`#blocks * k.choose 2 = #(crossGroupPairs groups)` is a uniform `k`-GDD. -/
theorem isUniformSetGDD_of_card_eq [Fintype X] [DecidableEq X] {k : ℕ}
    {groups blocks : Finset (Finset X)}
    (hpart : IsParallelClass groups) (hk : ∀ A ∈ blocks, #A = k)
    (hno : ∀ A ∈ blocks, ∀ x ∈ A, ∀ y ∈ A, sameGroup groups x y → x = y)
    (hinter : ∀ A₁ ∈ blocks, ∀ A₂ ∈ blocks, A₁ ≠ A₂ → #(A₁ ∩ A₂) ≤ 1)
    (hcount : #blocks * k.choose 2 = #(crossGroupPairs groups)) :
    IsUniformSetGDD k groups blocks := by
  let dom : Finset (Σ A : blocks, Finset X) :=
    (Finset.univ : Finset blocks).sigma fun A ↦ A.val.powersetCard 2
  have hdom_card : #dom = #blocks * k.choose 2 := by
    rw [Finset.card_sigma]
    have hterm : ∀ A : blocks, #(A.val.powersetCard 2) = k.choose 2 := fun A ↦ by
      rw [card_powersetCard, hk A.val A.property]
    rw [Finset.sum_congr rfl fun A _ ↦ hterm A, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
  have hmaps : ∀ p ∈ dom, p.2 ∈ crossGroupPairs groups := by
    rintro ⟨⟨A, hA⟩, e⟩ hp
    rw [mem_sigma, mem_powersetCard] at hp; rw [mem_crossGroupPairs_iff]
    exact ⟨hp.2.2, fun x hx y hy hsg ↦ hno A hA x (hp.2.1 hx) y (hp.2.1 hy) hsg⟩
  have hinj : ∀ p₁ ∈ dom, ∀ p₂ ∈ dom, p₁.2 = p₂.2 → p₁ = p₂ := by
    rintro ⟨⟨A₁, hA₁⟩, e₁⟩ hp₁ ⟨⟨A₂, hA₂⟩, e₂⟩ hp₂ heq
    dsimp only at heq; subst heq
    rw [mem_sigma, mem_powersetCard] at hp₁ hp₂
    have hsub : e₁ ⊆ A₁ ∩ A₂ := subset_inter hp₁.2.1 hp₂.2.1
    have hle : 2 ≤ #(A₁ ∩ A₂) := hp₁.2.2 ▸ card_le_card hsub
    have hAeq : A₁ = A₂ := by by_contra hneA; have := hinter A₁ hA₁ A₂ hA₂ hneA; omega
    subst hAeq; rfl
  have himg_eq : dom.image (fun p ↦ p.2) = crossGroupPairs groups := by
    apply eq_of_subset_of_card_le
    · intro e he; rcases mem_image.mp he with ⟨p, hp, rfl⟩; exact hmaps p hp
    · rw [card_image_of_injOn hinj, hdom_card, hcount]
  rw [isUniformSetGDD_iff_sameGroup]
  refine ⟨hpart, hk, ?_, ?_⟩
  · intro x y hsg hxy A hA ⟨hxA, hyA⟩; exact hxy (hno A hA x hxA y hyA hsg)
  · intro x y hnsg
    have hxy : x ≠ y := fun hxy ↦ hnsg (hxy ▸ hpart.sameGroup_refl x)
    have he_mem : ({x, y} : Finset X) ∈ dom.image (fun p ↦ p.2) := by
      rw [himg_eq, pair_mem_crossGroupPairs_iff hxy]; exact hnsg
    rcases mem_image.mp he_mem with ⟨⟨⟨A₀, hA₀⟩, e₀⟩, hp₀, he₀⟩
    dsimp only at he₀; rw [mem_sigma, mem_powersetCard] at hp₀
    have hx₀ : x ∈ A₀ := hp₀.2.1 (he₀ ▸ by simp)
    have hy₀ : y ∈ A₀ := hp₀.2.1 (he₀ ▸ by simp)
    refine ⟨A₀, ⟨hA₀, hx₀, hy₀⟩, fun A ⟨hA, hxA, hyA⟩ ↦ ?_⟩
    have hpA : (⟨⟨A, hA⟩, {x, y}⟩ : Σ A : blocks, Finset X) ∈ dom :=
      mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩, card_pair hxy⟩⟩
    have hp₀' : (⟨⟨A₀, hA₀⟩, {x, y}⟩ : Σ A : blocks, Finset X) ∈ dom :=
      mem_sigma.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hx₀, singleton_subset_iff.mpr hy₀⟩, card_pair hxy⟩⟩
    exact congrArg (fun p : Σ A : blocks, Finset X ↦ p.1.val) (hinj _ hpA _ hp₀' rfl)

/-- Indexed-block characterization of `BlockDesign.IsUniformSetGDD`: when `mkBlock : ι → Finset X`
produces `k`-blocks (`k ≥ 2`) with no same-group pair, the map `(i, e) ↦ e` on pairs inside
`mkBlock i` is injective, and `Fintype.card ι * k.choose 2 = #(crossGroupPairs groups)`,
`Finset.univ.image mkBlock` is a uniform `k`-GDD with `Fintype.card ι` distinct blocks. -/
theorem isUniformSetGDD_of_pairMap_inj [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]
    {k : ℕ} {groups : Finset (Finset X)} (mkBlock : ι → Finset X)
    (hk2 : 2 ≤ k) (hpart : IsParallelClass groups) (hcard : ∀ i : ι, #(mkBlock i) = k)
    (hno : ∀ i : ι, ∀ x ∈ mkBlock i, ∀ y ∈ mkBlock i, sameGroup groups x y → x = y)
    (hinj : ∀ i₁ i₂ : ι, ∀ e₁ ∈ (mkBlock i₁).powersetCard 2,
      ∀ e₂ ∈ (mkBlock i₂).powersetCard 2, e₁ = e₂ → i₁ = i₂)
    (hcount : Fintype.card ι * k.choose 2 = #(crossGroupPairs groups)) :
    IsUniformSetGDD k groups (Finset.univ.image mkBlock) := by
  have hmk_inj : Function.Injective mkBlock := fun i₁ i₂ heq ↦ by
    have h2 : 2 ≤ #(mkBlock i₁) := by rw [hcard i₁]; exact hk2
    obtain ⟨e, he⟩ := Finset.exists_subset_card_eq h2
    have he₁ : e ∈ (mkBlock i₁).powersetCard 2 := mem_powersetCard.mpr he
    have he₂ : e ∈ (mkBlock i₂).powersetCard 2 := by rw [← heq]; exact he₁
    exact hinj i₁ i₂ e he₁ e he₂ rfl
  have hblocks_card : #(Finset.univ.image mkBlock) = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
  refine isUniformSetGDD_of_card_eq hpart ?_ ?_ ?_ (by rw [hblocks_card, hcount])
  · intro A hA; rcases mem_image.mp hA with ⟨i, _, rfl⟩; exact hcard i
  · intro A hA; rcases mem_image.mp hA with ⟨i, _, rfl⟩; exact hno i
  · intro A₁ hA₁ A₂ hA₂ hne
    rcases mem_image.mp hA₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hA₂ with ⟨i₂, _, rfl⟩
    by_contra hgt
    have h2 : 2 ≤ #(mkBlock i₁ ∩ mkBlock i₂) := by omega
    obtain ⟨e, he⟩ := Finset.exists_subset_card_eq h2
    have he₁ : e ∈ (mkBlock i₁).powersetCard 2 :=
      mem_powersetCard.mpr ⟨(he.1.trans inter_subset_left), he.2⟩
    have he₂ : e ∈ (mkBlock i₂).powersetCard 2 :=
      mem_powersetCard.mpr ⟨(he.1.trans inter_subset_right), he.2⟩
    have hi : i₁ = i₂ := hinj i₁ i₂ e he₁ e he₂ rfl
    exact hne (congrArg mkBlock hi)

end GeneralCountingAndCharacterizations

section BIBDBridges

variable {X : Type*}

private lemma sameGroup_iff_eq_of_replicate_one {v : ℕ} {groups : Finset (Finset X)}
    (hp : IsParallelClass groups) (ht : groupType groups = Multiset.replicate v 1)
    (x y : X) : sameGroup groups x y ↔ x = y := by
  constructor
  · rintro ⟨G, hG, hx, hy⟩
    have hcard1 : #G = 1 := by
      have hmem : #G ∈ groupType groups := Multiset.mem_map.mpr ⟨G, hG, rfl⟩
      rw [ht] at hmem
      exact Multiset.eq_of_mem_replicate hmem
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    rw [ha, mem_singleton] at hx hy
    exact hx.trans hy.symm
  · rintro rfl
    exact hp.sameGroup_refl x

/-- Group-type multiset of the singleton partition `(Finset.univ : Finset X).image singleton`. -/
lemma groupType_image_singleton [Fintype X] [DecidableEq X] :
    groupType ((Finset.univ : Finset X).image singleton) =
      Multiset.replicate (Fintype.card X) 1 := by
  rw [groupType_def, Finset.image_val_of_injOn (fun x _ y _ hxy ↦ singleton_injective hxy),
    Multiset.map_map]
  have hmap1 : ((Finset.univ : Finset X).val.map (Finset.card ∘ singleton)) =
      (Finset.univ : Finset X).val.map (fun _ ↦ 1) :=
    Multiset.map_congr rfl fun _ _ ↦ by simp
  rw [hmap1, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- A uniform `k`-GDD of type `1^v` is a `(v, k, 1)`-BIBD. -/
theorem IsUniformSetGDD.isBIBD_of_replicate_one [Fintype X] {v k : ℕ}
    {groups blocks : Finset (Finset X)} (h : IsUniformSetGDD k groups blocks)
    (ht : groupType groups = Multiset.replicate v 1) : blocks.IsBIBD v k 1 := by
  classical
  have hv : Fintype.card X = v := by
    rw [← h.1.1.sum_groupType_eq_card, ht, Multiset.sum_replicate, smul_eq_mul, mul_one]
  rw [Finset.isBIBD_iff]
  refine ⟨hv, Nat.one_pos, fun B hB ↦ h.2 B hB, fun T hT ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  have hnsg : ¬ sameGroup groups x y := fun hsg ↦
    hxy ((sameGroup_iff_eq_of_replicate_one h.1.1 ht x y).mp hsg)
  obtain ⟨B₀, ⟨hB₀, hx₀, hy₀⟩, huniq⟩ := h.1.existsUnique_block hnsg
  refine Finset.card_eq_one.mpr ⟨B₀, eq_singleton_iff_unique_mem.mpr ⟨?_, fun B hB ↦ ?_⟩⟩
  · rw [mem_filter, insert_subset_iff, singleton_subset_iff]; exact ⟨hB₀, hx₀, hy₀⟩
  · rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hB
    exact huniq B ⟨hB.1, hB.2.1, hB.2.2⟩

/-- A uniform `3`-GDD of type `1^v` is a Steiner triple system. -/
theorem IsUniformSetGDD.isSteinerTriple_of_replicate_one [Finite X] {v : ℕ}
    {groups blocks : Finset (Finset X)} (h : IsUniformSetGDD 3 groups blocks)
    (ht : groupType groups = Multiset.replicate v 1) : IsSteinerTriple blocks := by
  let _ : Fintype X := Fintype.ofFinite X
  exact SteinerTriple.ofIsBIBD (h.isBIBD_of_replicate_one ht)

/-- Every `(v, k, 1)`-BIBD forms a uniform `k`-GDD of type `1^v` via singleton groups. -/
theorem isUniformSetGDD_replicate_one_of_isBIBD [Fintype X] [DecidableEq X] {v k : ℕ}
    {blocks : Finset (Finset X)} (hB : blocks.IsBIBD v k 1) :
    IsUniformSetGDD k (Finset.univ.image singleton) blocks := by
  let groups : Finset (Finset X) := Finset.univ.image singleton
  have hpart : IsParallelClass groups := by
    rw [isParallelClass_iff_forall]
    refine ⟨?_, ?_, ?_⟩
    · intro G hG; rcases mem_image.mp hG with ⟨x, _, rfl⟩; exact ⟨x, mem_singleton_self x⟩
    · intro G₁ hG₁ G₂ hG₂ hne
      rcases mem_image.mp hG₁ with ⟨x₁, _, rfl⟩; rcases mem_image.mp hG₂ with ⟨x₂, _, rfl⟩
      rw [disjoint_singleton]; exact fun heq ↦ hne (congrArg singleton heq)
    · intro x; exact ⟨{x}, mem_image_of_mem _ (mem_univ x), mem_singleton_self x⟩
  have hsg : ∀ x y : X, sameGroup groups x y ↔ x = y := fun x y ↦ by
    constructor
    · rintro ⟨G, hG, hx, hy⟩; rcases mem_image.mp hG with ⟨z, _, rfl⟩
      rw [mem_singleton] at hx hy; exact hx.trans hy.symm
    · rintro rfl; exact hpart.sameGroup_refl x
  rw [isUniformSetGDD_iff_sameGroup]
  refine ⟨hpart, fun B hBmem ↦ hB.card_block hBmem, ?_, ?_⟩
  · intro x y hsame hne; exact False.elim (hne ((hsg x y).mp hsame))
  · intro x y hnsg
    have hne : x ≠ y := fun hxy ↦ hnsg ((hsg x y).mpr hxy)
    obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.mp (hB.card_filter_subset_eq (Finset.card_pair hne))
    have hmem : B₀ ∈ blocks.filter ({x, y} ⊆ ·) := hB₀ ▸ mem_singleton_self B₀
    rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hmem
    refine ⟨B₀, ⟨hmem.1, hmem.2.1, hmem.2.2⟩, fun B ⟨hBmem, hxB, hyB⟩ ↦ ?_⟩
    have hBmem' : B ∈ blocks.filter ({x, y} ⊆ ·) := by
      rw [mem_filter, insert_subset_iff, singleton_subset_iff]; exact ⟨hBmem, hxB, hyB⟩
    rwa [hB₀, mem_singleton] at hBmem'

end BIBDBridges

/-! ### Section 3: Necessary Conditions for $4$-GDDs and Sharpness at `u = 0` -/

section NecessaryConditions

variable {X : Type*} {u m : ℕ} {groups blocks : Finset (Finset X)}

/-- Point-pencil identity for a uniform $4$-GDD: for `G ∈ groups` and `x ∈ G`,
`3 * #{A ∈ blocks | x ∈ A} = Fintype.card X - #G`. -/
theorem IsUniformSetGDD.three_mul_card_filter_mem [Fintype X] [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G : Finset X} (hG : G ∈ groups) {x : X} (hx : x ∈ G) :
    3 * #{A ∈ blocks | x ∈ A} = Fintype.card X - #G := by
  simpa [Nat.mul_comm] using h.card_filter_mem_mul_eq hG hx

/-- For `x ∈ G₀` in the distinguished `m`-element group of a $4$-GDD of type $2^u m^1$,
`3 * #{A ∈ blocks | x ∈ A} = 2 * u`. -/
theorem IsUniformSetGDD.three_mul_card_filter_mem_eq_two_mul [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G₀ : Finset X} (hG₀ : G₀ ∈ groups) (hm : #G₀ = m)
    (hu : HasGroupTypeTwoPow u (groups.erase G₀)) {x : X} (hx : x ∈ G₀) :
    3 * #{A ∈ blocks | x ∈ A} = 2 * u := by
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have ht : HasGroupTypeTwoPowOne u m groups := hasGroupTypeTwoPowOne_iff.mpr ⟨G₀, hG₀, hm, hu⟩
  rw [h.three_mul_card_filter_mem hG₀ hx, h.1.1.card_eq_of_hasGroupTypeTwoPowOne ht, hm]; omega

/-- For `G₁ ∈ groups.erase G₀` and `x ∈ G₁` in a $4$-GDD of type $2^u m^1$,
`3 * #{A ∈ blocks | x ∈ A} = 2 * u + m - 2`. -/
theorem IsUniformSetGDD.three_mul_card_filter_mem_eq_sub_two [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G₀ G₁ : Finset X} (hG₀ : G₀ ∈ groups) (hm : #G₀ = m)
    (hu : HasGroupTypeTwoPow u (groups.erase G₀)) (hG₁ : G₁ ∈ groups.erase G₀) {x : X}
    (hx : x ∈ G₁) : 3 * #{A ∈ blocks | x ∈ A} = 2 * u + m - 2 := by
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have ht : HasGroupTypeTwoPowOne u m groups := hasGroupTypeTwoPowOne_iff.mpr ⟨G₀, hG₀, hm, hu⟩
  rw [h.three_mul_card_filter_mem (mem_of_mem_erase hG₁) hx,
    h.1.1.card_eq_of_hasGroupTypeTwoPowOne ht, hu.2 G₁ hG₁]

/-- Unconditional group-count divisibility `3 ∣ u` for any uniform $4$-GDD of type $2^u m^1$. -/
theorem IsUniformSetGDD.three_dvd_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) : 3 ∣ u := by
  classical
  obtain ⟨G₀, hG₀, hm, hu⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  obtain ⟨x, hx⟩ := h.1.1.1 G₀ hG₀
  have hp := h.three_mul_card_filter_mem_eq_two_mul hG₀ hm hu hx; omega

/-- Unconditional block-count identity `6 * #blocks = 2 * u * (u - 1) + 2 * u * m`. -/
theorem IsUniformSetGDD.six_mul_card_blocks_of_hasGroupTypeTwoPowOne
    (h : IsUniformSetGDD 4 groups blocks) (ht : HasGroupTypeTwoPowOne u m groups) :
    6 * #blocks = 2 * u * (u - 1) + 2 * u * m := by
  classical
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have h2 := h.two_mul_card_blocks_mul_choose_two
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hchoose, h.1.1.card_eq_of_hasGroupTypeTwoPowOne ht] at h2
  have hsq : ∑ G ∈ groups, (#G) ^ 2 = m ^ 2 + 4 * u := by
    have hsum_eq : ∑ G ∈ groups, (#G) ^ 2 = ((groupType groups).map (· ^ 2)).sum := by
      rw [groupType_def, Multiset.map_map]; rfl
    rw [hsum_eq, hasGroupTypeTwoPowOne_iff_groupType_eq.mp ht, Multiset.map_cons,
      Multiset.map_replicate, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    ring
  rw [hsq] at h2
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [mul_zero, zero_add, add_zero, Nat.sub_self] at h2; omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    have hid : (2 * (u' + 1) + m) ^ 2 =
        (m ^ 2 + 4 * (u' + 1)) + 2 * (2 * (u' + 1) * u' + 2 * (u' + 1) * m) := by ring
    rw [hid, Nat.add_sub_cancel_left] at h2
    have hsub : u' + 1 - 1 = u' := by omega
    rw [hsub]; omega

/-- Unconditional block-count identity `3 * #blocks = u * (u - 1 + m)`. -/
theorem IsUniformSetGDD.three_mul_card_blocks_of_hasGroupTypeTwoPowOne
    (h : IsUniformSetGDD 4 groups blocks) (ht : HasGroupTypeTwoPowOne u m groups) :
    3 * #blocks = u * (u - 1 + m) := by
  have h6 := h.six_mul_card_blocks_of_hasGroupTypeTwoPowOne ht
  have hring : 2 * u * (u - 1) + 2 * u * m = 2 * (u * (u - 1 + m)) := by ring
  rw [hring] at h6; omega

/-- Congruence condition `m % 3 = 2` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.mod_three_eq_two_of_hasGroupTypeTwoPowOne
    (h : IsUniformSetGDD 4 groups blocks) (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) :
    m % 3 = 2 := by
  classical
  obtain ⟨G₀, hG₀, hm, htwo⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  obtain ⟨G₁, hG₁⟩ := card_pos.mp (by rw [htwo.1]; omega : 0 < #(groups.erase G₀))
  obtain ⟨x, hx⟩ := h.1.1.1 G₁ (mem_of_mem_erase hG₁)
  have hp := h.three_mul_card_filter_mem_eq_sub_two hG₀ hm htwo hG₁ hx
  have hdvd := h.three_dvd_of_hasGroupTypeTwoPowOne ht; omega

/-- Lower bound `2 ≤ m` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.two_le_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) : 2 ≤ m := by
  have hmod := h.mod_three_eq_two_of_hasGroupTypeTwoPowOne ht hu; omega

/-- Exact count `3 * #{A ∈ blocks | (A ∩ G₀).Nonempty} = 2 * u * m` of blocks meeting `G₀`. -/
theorem IsUniformSetGDD.three_mul_card_filter_inter_nonempty [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G₀ : Finset X} (hG₀ : G₀ ∈ groups) (hm : #G₀ = m)
    (hu : HasGroupTypeTwoPow u (groups.erase G₀)) :
    3 * #{A ∈ blocks | (A ∩ G₀).Nonempty} = 2 * u * m := by
  have hgdd := isSetGDD_iff.mp h.1
  have hsum_inter : #{A ∈ blocks | (A ∩ G₀).Nonempty} = ∑ A ∈ blocks, #(A ∩ G₀) := by
    rw [card_filter]; refine sum_congr rfl fun A hA ↦ ?_
    have hle := hgdd.2.1 A hA G₀ hG₀
    split_ifs with hne
    · have hpos := card_pos.mpr hne; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
  have hswap : ∑ A ∈ blocks, #(A ∩ G₀) = ∑ x ∈ G₀, #{A ∈ blocks | x ∈ A} := by
    have hA (A : Finset X) (_ : A ∈ blocks) :
        #(A ∩ G₀) = ∑ x ∈ G₀, (if x ∈ A then 1 else 0) := by
      rw [← card_filter, inter_comm, filter_mem_eq_inter]
    rw [sum_congr rfl hA, sum_comm]
    exact sum_congr rfl fun x _ ↦ (card_filter (x ∈ ·) blocks).symm
  rw [hsum_inter, hswap, mul_sum,
    sum_const_nat fun x hx ↦ h.three_mul_card_filter_mem_eq_two_mul hG₀ hm hu hx, hm, Nat.mul_comm]

/-- Upper bound `m ≤ u - 1` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.le_sub_one_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) : m ≤ u - 1 := by
  classical
  obtain ⟨G₀, hG₀, hm, htwo⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  have hmeet := h.three_mul_card_filter_inter_nonempty hG₀ hm htwo
  have htot := h.six_mul_card_blocks_of_hasGroupTypeTwoPowOne ht
  have hle : #{A ∈ blocks | (A ∩ G₀).Nonempty} ≤ #blocks := card_filter_le _ _
  exact Nat.le_of_mul_le_mul_left (c := 2 * u) (by linarith) (by omega)

/-- Nonexistence of a uniform $4$-GDD of exponential type $2^4$ (equivalently $2^3 2^1$). -/
theorem not_exists_isUniformSetGDD_four_two_pow_four :
    ¬ ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 4 groups := by
  classical
  rintro ⟨groups, blocks, h, ht4⟩
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have hgdd := isSetGDD_iff.mp h.1
  have h6 := h.six_mul_card_blocks_of_hasGroupTypeTwoPowOne (hasGroupTypeTwoPowOne_two_iff.mpr ht4)
  have hb4 : #blocks = 4 := by omega
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < #blocks)
  have hcardX : Fintype.card X = 8 := h.1.1.card_eq_of_hasGroupTypeTwoPow ht4
  have hx_er (x : X) (hx : x ∈ A₀) : #{B ∈ blocks.erase A₀ | x ∈ B} = 1 := by
    obtain ⟨G, hG, hxG⟩ := h.1.1.2.2 x
    have hp := h.three_mul_card_filter_mem hG hxG
    rw [hcardX, ht4.2 G hG] at hp
    have hfeq : (blocks.erase A₀).filter (x ∈ ·) = (blocks.filter (x ∈ ·)).erase A₀ := by
      ext B; simp [mem_erase, and_assoc]
    rw [hfeq, card_erase_of_mem (mem_filter.mpr ⟨hA₀, hx⟩)]; omega
  have hB_le (B : Finset X) (hB : B ∈ blocks.erase A₀) : #(B ∩ A₀) ≤ 1 := by
    by_contra! hgt
    obtain ⟨hBA₀, hB_mem⟩ := mem_erase.mp hB
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
    obtain ⟨hxB, hxA₀⟩ := mem_inter.mp hx; obtain ⟨hyB, hyA₀⟩ := mem_inter.mp hy
    have hnotG (G : Finset X) (hG : G ∈ groups) : ¬ ({x, y} : Finset X) ⊆ G := fun hsub ↦ by
      have h2 : 2 ≤ #(A₀ ∩ G) := by
        simpa [card_pair hxy] using card_le_card
          (subset_inter (insert_subset hxA₀ (singleton_subset_iff.mpr hyA₀)) hsub)
      have h1 := hgdd.2.1 A₀ hA₀ G hG; omega
    have huniq := hgdd.2.2 {x, y} (card_pair hxy) hnotG
    have hpair_sub : ({B, A₀} : Finset (Finset X)) ⊆ blocks.filter ({x, y} ⊆ ·) := fun C hC ↦ by
      rcases mem_insert.mp hC with rfl | hCA₀
      · exact mem_filter.mpr ⟨hB_mem, insert_subset hxB (singleton_subset_iff.mpr hyB)⟩
      · rw [mem_singleton.mp hCA₀]
        exact mem_filter.mpr ⟨hA₀, insert_subset hxA₀ (singleton_subset_iff.mpr hyA₀)⟩
    have h2 : 2 ≤ #(blocks.filter ({x, y} ⊆ ·)) := by
      simpa [card_pair hBA₀] using card_le_card hpair_sub
    omega
  have hlhs : ∑ x ∈ A₀, #{B ∈ blocks.erase A₀ | x ∈ B} = 4 := by
    rw [sum_const_nat hx_er, h.2 A₀ hA₀, mul_one]
  have hswap : ∑ x ∈ A₀, #{B ∈ blocks.erase A₀ | x ∈ B} = ∑ B ∈ blocks.erase A₀, #(B ∩ A₀) := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun B _ ↦ by rw [← card_filter, inter_comm, filter_mem_eq_inter]
  have hrhs : ∑ B ∈ blocks.erase A₀, #(B ∩ A₀) ≤ 3 :=
    (sum_le_sum hB_le).trans (by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hA₀, hb4])
  omega

/-- Minimum group-count bound `6 ≤ u` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.six_le_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) : 6 ≤ u := by
  have hdvd := h.three_dvd_of_hasGroupTypeTwoPowOne ht
  have hm2 := h.two_le_of_hasGroupTypeTwoPowOne ht hu
  have hmle := h.le_sub_one_of_hasGroupTypeTwoPowOne ht hu
  by_contra! hlt
  have hu3 : u = 3 := by omega
  have hm_eq : m = 2 := by omega
  subst hu3 hm_eq
  exact not_exists_isUniformSetGDD_four_two_pow_four
    ⟨groups, blocks, h, hasGroupTypeTwoPowOne_two_iff.mp ht⟩

/-- Sharpness at `u = 0`: for `1 ≤ m` and `Fintype.card X = m`, `({univ}, ∅)` is a $4$-GDD of type
$2^0 m^1$. -/
theorem exists_isUniformSetGDD_four_zero_one [Fintype X] (hm : 1 ≤ m) (hX : Fintype.card X = m) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne 0 m groups := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact ⟨{univ}, ∅, ⟨isSetGDD_iff.mpr ⟨isParallelClass_singleton_univ, by simp,
    fun S _ hG ↦ False.elim (hG univ (mem_singleton_self _) (subset_univ S))⟩, by simp⟩,
    hasGroupTypeTwoPowOne_iff.mpr ⟨univ, mem_singleton_self _, by simpa using hX, by simp⟩⟩

/-- Empty realization at `u = 0`: when `Fintype.card X = 0`, `(∅, ∅)` is a $4$-GDD of type $2^0$. -/
theorem exists_isUniformSetGDD_four_two_pow_zero [Fintype X] (hX : Fintype.card X = 0) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 0 groups := by
  classical
  have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
  refine ⟨∅, ∅, ⟨isSetGDD_iff.mpr ⟨isParallelClass_empty_of_isEmpty, by simp, fun S hS _ ↦ ?_⟩,
    by simp⟩, by simp⟩
  have hle : #S ≤ Fintype.card X := card_le_univ S; omega

end NecessaryConditions

/-! ### Section 4: Explicit $2^7 = 2^6 2^1$ Realization and Admissible Parameter Families -/

section RealizationAndFamilies

/-- The `7` size-`2` vertical fiber groups `{(i, 0), (i, 1)}` (`i : ZMod 7`) on `ZMod 7 × ZMod 2`.
-/
@[expose] def gddTwoPowSevenGroups : Finset (Finset (ZMod 7 × ZMod 2)) :=
  univ.image fun i : ZMod 7 ↦ {(i, 0), (i, 1)}

lemma gddTwoPowSevenGroups_def :
    gddTwoPowSevenGroups = univ.image fun i : ZMod 7 ↦ {(i, 0), (i, 1)} := rfl

@[simp, grind =] lemma card_gddTwoPowSevenGroups : #gddTwoPowSevenGroups = 7 := by decide

private def gddBlockA (s : ZMod 7) : Finset (ZMod 7 × ZMod 2) :=
  {(s + 1, 0), (s + 2, 0), (s + 4, 0), (s, 1)}

private def gddBlockB (s : ZMod 7) : Finset (ZMod 7 × ZMod 2) :=
  {(s, 0), (s + 1, 1), (s + 2, 1), (s + 4, 1)}

/-- The `14` size-`4` difference-set blocks on `ZMod 7 × ZMod 2` generated by `{1, 2, 4} ⊆ ZMod 7`.
-/
@[expose] def gddTwoPowSevenBlocks : Finset (Finset (ZMod 7 × ZMod 2)) :=
  (univ.image fun s : ZMod 7 ↦ {(s + 1, 0), (s + 2, 0), (s + 4, 0), (s, 1)}) ∪
    univ.image fun s : ZMod 7 ↦ {(s, 0), (s + 1, 1), (s + 2, 1), (s + 4, 1)}

lemma gddTwoPowSevenBlocks_def :
    gddTwoPowSevenBlocks =
      (univ.image fun s : ZMod 7 ↦ {(s + 1, 0), (s + 2, 0), (s + 4, 0), (s, 1)}) ∪
        univ.image fun s : ZMod 7 ↦ {(s, 0), (s + 1, 1), (s + 2, 1), (s + 4, 1)} := rfl

/-- `BlockDesign.gddTwoPowSevenGroups` has uniform exponential type $2^7$. -/
theorem hasGroupTypeTwoPow_gddTwoPowSeven : HasGroupTypeTwoPow 7 gddTwoPowSevenGroups := by
  refine ⟨card_gddTwoPowSevenGroups, fun G hG ↦ ?_⟩
  rcases mem_image.mp hG with ⟨i, -, rfl⟩; revert i; decide

/-- `BlockDesign.gddTwoPowSevenGroups` has mixed exponential type $2^6 2^1$. -/
theorem hasGroupTypeTwoPowOne_gddTwoPowSeven : HasGroupTypeTwoPowOne 6 2 gddTwoPowSevenGroups :=
  hasGroupTypeTwoPowOne_two_iff.mpr hasGroupTypeTwoPow_gddTwoPowSeven

private def predA (s : ZMod 7) (p : ZMod 7 × ZMod 2) : Bool :=
  p == (s + 1, 0) || p == (s + 2, 0) || p == (s + 4, 0) || p == (s, 1)

private def predB (s : ZMod 7) (p : ZMod 7 × ZMod 2) : Bool :=
  p == (s, 0) || p == (s + 1, 1) || p == (s + 2, 1) || p == (s + 4, 1)

private lemma mem_gddBlockA_iff (s : ZMod 7) (p : ZMod 7 × ZMod 2) :
    p ∈ gddBlockA s ↔ predA s p = true := by
  simp only [gddBlockA, predA, mem_insert, mem_singleton, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma mem_gddBlockB_iff (s : ZMod 7) (p : ZMod 7 × ZMod 2) :
    p ∈ gddBlockB s ↔ predB s p = true := by
  simp only [gddBlockB, predB, mem_insert, mem_singleton, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma gddBlockA_inj : Function.Injective gddBlockA := fun s t hst ↦ by
  have hp := (mem_gddBlockA_iff t (s, 1)).mp (hst ▸ by simp [gddBlockA]); revert s t hp; decide

private lemma gddBlockB_inj : Function.Injective gddBlockB := fun s t hst ↦ by
  have hp := (mem_gddBlockB_iff t (s, 0)).mp (hst ▸ by simp [gddBlockB]); revert s t hp; decide

private lemma disjoint_image_gddBlock : Disjoint (univ.image gddBlockA) (univ.image gddBlockB) := by
  rw [disjoint_left]; rintro _ hA₁ hA₂
  rcases mem_image.mp hA₁ with ⟨s, -, rfl⟩; rcases mem_image.mp hA₂ with ⟨t, -, hst⟩
  have h1 := (mem_gddBlockB_iff t (s + 1, 0)).mp (hst ▸ by simp [gddBlockA])
  have h2 := (mem_gddBlockB_iff t (s + 2, 0)).mp (hst ▸ by simp [gddBlockA])
  revert s t h1 h2; decide

@[simp, grind =] lemma card_gddTwoPowSevenBlocks : #gddTwoPowSevenBlocks = 14 := by
  change #(univ.image gddBlockA ∪ univ.image gddBlockB) = 14
  rw [card_union_of_disjoint disjoint_image_gddBlock,
    card_image_of_injective _ gddBlockA_inj, card_image_of_injective _ gddBlockB_inj]; decide

private lemma mem_fiber_pair (p : ZMod 7 × ZMod 2) :
    p ∈ ({(p.1, 0), (p.1, 1)} : Finset (ZMod 7 × ZMod 2)) := by revert p; decide

/-- `(gddTwoPowSevenGroups, gddTwoPowSevenBlocks)` is a uniform $4$-GDD on `ZMod 7 × ZMod 2`. -/
theorem isUniformSetGDD_gddTwoPowSeven :
    IsUniformSetGDD 4 gddTwoPowSevenGroups gddTwoPowSevenBlocks := by
  rw [isUniformSetGDD_iff, isSetGDD_iff_forall_pair, isParallelClass_iff_forall]
  refine ⟨⟨⟨?_, ?_, fun p ↦ ⟨_, mem_image_of_mem _ (mem_univ p.1), mem_fiber_pair p⟩⟩,
    ?_, fun x y _ hG ↦ ?_⟩, ?_⟩
  · intro G hG; rcases mem_image.mp hG with ⟨i, -, rfl⟩; exact ⟨(i, 0), by simp⟩
  · intro G₁ hG₁ G₂ hG₂ hne
    rcases mem_image.mp hG₁ with ⟨i₁, -, rfl⟩; rcases mem_image.mp hG₂ with ⟨i₂, -, rfl⟩
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    have hi₁ : p.1 = i₁ := by
      simp only [mem_insert, mem_singleton] at hp₁; rcases hp₁ with rfl | rfl <;> rfl
    have hi₂ : p.1 = i₂ := by
      simp only [mem_insert, mem_singleton] at hp₂; rcases hp₂ with rfl | rfl <;> rfl
    rw [← hi₁, ← hi₂]
  · intro A hA G hG; rcases mem_image.mp hG with ⟨i, -, rfl⟩
    rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_image.mp ‹_› with ⟨s, -, rfl⟩
    · change #(gddBlockA s ∩ {(i, 0), (i, 1)}) ≤ 1; revert s i; decide
    · change #(gddBlockB s ∩ {(i, 0), (i, 1)}) ≤ 1; revert s i; decide
  · have hx1y1 : x.1 ≠ y.1 := fun heq ↦ hG {(x.1, 0), (x.1, 1)}
      (mem_image_of_mem _ (mem_univ x.1)) ⟨mem_fiber_pair x, heq ▸ mem_fiber_pair y⟩
    change #((univ.image gddBlockA ∪ univ.image gddBlockB).filter (fun A ↦ x ∈ A ∧ y ∈ A)) = 1
    rw [filter_union, card_union_of_disjoint
      (disjoint_image_gddBlock.mono (filter_subset _ _) (filter_subset _ _)),
      filter_image, filter_image, card_image_of_injective _ gddBlockA_inj,
      card_image_of_injective _ gddBlockB_inj]
    simp_rw [mem_gddBlockA_iff, mem_gddBlockB_iff, ← Bool.and_eq_true]
    clear * - hx1y1; revert x y hx1y1; decide
  · intro A hA
    rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_image.mp ‹_› with ⟨s, -, rfl⟩
    · change #(gddBlockA s) = 4; revert s; decide
    · change #(gddBlockB s) = 4; revert s; decide

/-- Standard Lean axioms existence of a uniform $4$-GDD of type $2^7$ on any `14`-element type `X`.
-/
theorem exists_isUniformSetGDD_four_two_pow_seven {X : Type*} [Fintype X]
    (hX : Fintype.card X = 14) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 7 groups := by
  let e : ZMod 7 × ZMod 2 ≃ X := Fintype.equivOfCardEq (by rw [hX]; decide)
  exact ⟨gddTwoPowSevenGroups.map e.finsetCongr.toEmbedding,
    gddTwoPowSevenBlocks.map e.finsetCongr.toEmbedding,
    isUniformSetGDD_gddTwoPowSeven.map e, hasGroupTypeTwoPow_gddTwoPowSeven.map e⟩

/-- Standard Lean axioms existence of a uniform $4$-GDD of type $2^6 2^1$ on any `14`-element type
  `X`. -/
theorem exists_isUniformSetGDD_four_six_two {X : Type*} [Fintype X] (hX : Fintype.card X = 14) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne 6 2 groups := by
  obtain ⟨groups, blocks, h, ht⟩ := exists_isUniformSetGDD_four_two_pow_seven hX
  exact ⟨groups, blocks, h, hasGroupTypeTwoPowOne_two_iff.mpr ht⟩

/-- `[Nontrivial]` witness of a uniform $4$-GDD of type $2^7$ on `ZMod 7 × ZMod 2`. -/
theorem exists_nontrivial_isUniformSetGDD_four_two_pow_seven :
    ∃ (X : Type) (_ : Nontrivial X) (_ : Fintype X) (groups blocks : Finset (Finset X)),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 7 groups :=
  ⟨ZMod 7 × ZMod 2, inferInstance, inferInstance, gddTwoPowSevenGroups, gddTwoPowSevenBlocks,
    isUniformSetGDD_gddTwoPowSeven, hasGroupTypeTwoPow_gddTwoPowSeven⟩

/-- For every odd integer `5 ≤ q`, `((3 * q - 1) / 2 - 1, 2)` is an admissible Ge–Ling $4$-GDD
parameter pair. -/
theorem isAdmissibleFourGDDParam_two_of_odd {q : ℕ} (hq : 5 ≤ q) (hodd : Odd q) :
    IsAdmissibleFourGDDParam ((3 * q - 1) / 2 - 1) 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : (3 * (2 * k + 1) - 1) / 2 - 1 = 3 * k := by omega
  rw [hk, isAdmissibleFourGDDParam_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- For every even integer `18 ≤ q` with `q ≠ 20`, `((3 * q - 18) / 2, 17)` is an admissible
Ge–Ling $4$-GDD parameter pair. -/
theorem isAdmissibleFourGDDParam_seventeen_of_even {q : ℕ} (hq : 18 ≤ q) (heven : Even q)
    (hne : q ≠ 20) : IsAdmissibleFourGDDParam ((3 * q - 18) / 2) 17 := by
  obtain ⟨k, rfl⟩ := heven
  have hk : (3 * (k + k) - 18) / 2 = 3 * k - 9 := by omega
  rw [hk, isAdmissibleFourGDDParam_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    by simp, ?_, by simp, by simp, by simp, by simp⟩
  rw [ne_eq, Prod.mk.injEq]; omega

/-- The parameter pair `(6, 2)` (type $2^6 2^1 = 2^7$) is admissible. -/
theorem isAdmissibleFourGDDParam_six_two : IsAdmissibleFourGDDParam 6 2 := by
  rw [isAdmissibleFourGDDParam_iff]; simp

/-- The parameter pair `(6, 5)` (type $2^6 5^1$) is excluded from admissible Ge–Ling parameters. -/
theorem not_isAdmissibleFourGDDParam_six_five : ¬ IsAdmissibleFourGDDParam 6 5 := by
  simp [isAdmissibleFourGDDParam_iff]

end RealizationAndFamilies


end BlockDesign
