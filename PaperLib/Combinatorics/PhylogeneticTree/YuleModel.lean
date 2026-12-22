module

public import PaperLib.Combinatorics.PhylogeneticTree.PathDistance
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Yule (Equal-Rate Markov) Distribution, Sackin Index, and Path-Distance Expectations

This module develops the Yule (Equal-Rate Markov) probability distribution $P_Y$ on canonical
nonplanar phylogenetic trees `PhylogeneticTree n` with $N = n + 1$ leaves labelled
$1, \dots, n + 1$, together with the Sackin imbalance index $S(T)$ and total pairwise path
distance $D(T)$. It establishes invariance under nonplanar child swaps and relabellings, proves the
cherry-split factorization and master expectation recurrence, proves normalization
$\sum_{T \in \mathcal{P}_n} P_Y(T) = 1$ and leaf-pair exchangeability of expected path distance,
and evaluates the closed-form Yule expectations $\mathbb{E}_Y[S] = 2 N (H_N - 1)$ and
$\mathbb{E}_Y[D] = 2 N (N + 1) H_N - 4 N^2$.

## Main declarations

- `BinaryTreeShape.yuleInternalProd`, `BinaryTreeShape.yuleInternalProd_pos`,
  `BinaryTreeShape.SameNonplanarTree.yuleInternalProd_eq`,
  `BinaryTreeShape.yuleInternalProd_symmBranch`, `BinaryTreeShape.yuleInternalProd_canonicalize`:
  product of subtree leaf counts over internal branch vertices and its nonplanar invariance.
- `BinaryTreeShape.sackinIndex`, `BinaryTreeShape.sackinIndex_branch`,
  `BinaryTreeShape.SameNonplanarTree.sackinIndex_eq`, `BinaryTreeShape.sackinIndex_symmBranch`,
  `BinaryTreeShape.sackinIndex_canonicalize`: Sackin imbalance index and its branch recurrence.
- `BinaryTreeShape.totalLeafDist`, `BinaryTreeShape.totalLeafDist_branch`,
  `BinaryTreeShape.SameNonplanarTree.totalLeafDist_eq`,
  `BinaryTreeShape.totalLeafDist_symmBranch`, `BinaryTreeShape.totalLeafDist_canonicalize`:
  total pairwise leaf-to-leaf path distance and its branch decomposition.
- `BinaryTreeShape.mapLabels`, `BinaryTreeShape.leafDepth_mapLabels`,
  `BinaryTreeShape.leafDist_mapLabels`, `BinaryTreeShape.IsCanonical.mapLabels`,
  `BinaryTreeShape.mapLabels_symmBranch`: leaf relabelling functoriality and order preservation.
- `PhylogeneticTree.SubPhylogeneticTree`, `PhylogeneticTree.relabelToSub`,
  `PhylogeneticTree.yuleProb`, `PhylogeneticTree.yuleProb_symmBranch_sub`,
  `PhylogeneticTree.two_mul_sum_succ`, `PhylogeneticTree.sum_yuleProb_mul_split`:
  subset-labelled canonical trees, Yule probabilities, and the cherry-split expectation formula.
- `PhylogeneticTree.sum_yuleProb_eq_one`, `PhylogeneticTree.sum_leafDist_yuleProb_eq`,
  `PhylogeneticTree.sackinIndex`, `PhylogeneticTree.expectedSackinIndex`,
  `PhylogeneticTree.totalLeafDist`, `PhylogeneticTree.expectedTotalLeafDist`:
  Yule normalization, leaf-pair symmetry, and expected Sackin and total path-distance formulas.

## References

* Gabriel Cardona, Arnau Mir, Francesc Rossello, *The expected value under the Yule model of the
  squared path-difference distance*, arXiv:1203.2503 (2012) (source licensed under CC-PDDC).
-/

public section

namespace BinaryTreeShape

/-! ### 1. Internal-Subtree Size Product, Sackin Index, and Total Path Distance -/

section YuleProd

variable {α : Type*}

/-- Product of `(b(v) + 1)` over all internal branch vertices `v` of a binary tree shape, where
`b(v)` is the number of internal branches in the subtree rooted at `v`. -/
@[expose] def yuleInternalProd : BinaryTreeShape α → ℕ
  | .leaf _ => 1
  | .branch l r => (l.numBranches + r.numBranches + 1) * l.yuleInternalProd * r.yuleInternalProd

@[simp, grind =]
theorem yuleInternalProd_leaf (a : α) : (.leaf a : BinaryTreeShape α).yuleInternalProd = 1 := rfl

@[simp, grind =]
theorem yuleInternalProd_branch (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).yuleInternalProd =
      (l.numBranches + r.numBranches + 1) * l.yuleInternalProd * r.yuleInternalProd := rfl

/-- The internal-subtree size product of every binary tree shape is strictly positive. -/
theorem yuleInternalProd_pos (t : BinaryTreeShape α) : 0 < t.yuleInternalProd := by
  induction t with
  | leaf _ => simp
  | branch _ _ ihl ihr => simp [ihl, ihr]

/-- Nonplanar-equivalent binary tree shapes have the same internal-subtree size product. -/
theorem SameNonplanarTree.yuleInternalProd_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) : t₁.yuleInternalProd = t₂.yuleInternalProd := by
  induction h with
  | leaf _ => rfl
  | branch hl hr ihl ihr => simp [hl.numBranches_eq, hr.numBranches_eq, ihl, ihr]
  | branch_swap h1 h2 ih1 ih2 =>
    simp only [yuleInternalProd_branch, h1.numBranches_eq, h2.numBranches_eq, ih1, ih2]; ring

end YuleProd

section YuleProdLinear

variable {α : Type*} [LinearOrder α]

@[simp, grind =]
theorem yuleInternalProd_symmBranch (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).yuleInternalProd =
      (t₁.numBranches + t₂.numBranches + 1) * t₁.yuleInternalProd * t₂.yuleInternalProd := by
  rw [(sameNonplanarTree_symmBranch t₁ t₂).yuleInternalProd_eq, yuleInternalProd_branch]

@[simp]
theorem yuleInternalProd_canonicalize (t : BinaryTreeShape α) :
    t.canonicalize.yuleInternalProd = t.yuleInternalProd :=
  (sameNonplanarTree_canonicalize t).symm.yuleInternalProd_eq

end YuleProdLinear

section Sackin

private theorem sum_map_add_one {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x ↦ f x + 1).sum = (l.map f).sum + l.length := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

variable {α : Type*} [DecidableEq α]

/-- Sackin imbalance index $S(t) = \sum_{a \in L(t)} \delta_t(a)$ of a binary tree shape. -/
@[expose] def sackinIndex (t : BinaryTreeShape α) : ℕ :=
  (t.leafLabels.map t.leafDepth).sum

/-- Definitional unfolding of `BinaryTreeShape.sackinIndex`. -/
theorem sackinIndex_def (t : BinaryTreeShape α) :
    t.sackinIndex = (t.leafLabels.map t.leafDepth).sum := rfl

@[simp, grind =]
theorem sackinIndex_leaf (a : α) : (.leaf a : BinaryTreeShape α).sackinIndex = 0 := rfl

/-- Branch decomposition of the Sackin index on a duplicate-free binary tree shape. -/
theorem sackinIndex_branch {l r : BinaryTreeShape α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) :
    (.branch l r : BinaryTreeShape α).sackinIndex =
      l.sackinIndex + r.sackinIndex + l.numBranches + r.numBranches + 2 := by
  have hl : l.leafLabels.map (.branch l r : BinaryTreeShape α).leafDepth =
      l.leafLabels.map (fun x ↦ l.leafDepth x + 1) :=
    List.map_congr_left fun x hx ↦ leafDepth_branch_of_mem_left hx
  have hr : r.leafLabels.map (.branch l r : BinaryTreeShape α).leafDepth =
      r.leafLabels.map (fun x ↦ r.leafDepth x + 1) :=
    List.map_congr_left fun x hx ↦ leafDepth_branch_of_mem_right hd hx
  rw [sackinIndex_def, leafLabels_branch, List.map_append, List.sum_append, hl, hr,
    sum_map_add_one, sum_map_add_one, length_leafLabels_eq_numBranches_add_one,
    length_leafLabels_eq_numBranches_add_one, ← sackinIndex_def, ← sackinIndex_def]
  omega

/-- Nonplanar-equivalent duplicate-free binary tree shapes have the same Sackin index. -/
theorem SameNonplanarTree.sackinIndex_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup) :
    t₁.sackinIndex = t₂.sackinIndex := by
  have hperm : (t₁.leafLabels.map t₁.leafDepth).Perm (t₂.leafLabels.map t₁.leafDepth) :=
    h.leafLabels_perm.map t₁.leafDepth
  have hcongr : t₂.leafLabels.map t₁.leafDepth = t₂.leafLabels.map t₂.leafDepth :=
    List.map_congr_left fun x hx ↦ h.leafDepth_eq hd (h.leafLabels_perm.mem_iff.mpr hx)
  rw [sackinIndex_def, sackinIndex_def, hperm.sum_eq, hcongr]

end Sackin

section SackinLinear

variable {α : Type*} [LinearOrder α]

/-- Branch decomposition of the Sackin index on `symmBranch t₁ t₂`. -/
theorem sackinIndex_symmBranch {t₁ t₂ : BinaryTreeShape α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) :
    (symmBranch t₁ t₂).sackinIndex =
      t₁.sackinIndex + t₂.sackinIndex + t₁.numBranches + t₂.numBranches + 2 := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  rw [hs.sackinIndex_eq hd, sackinIndex_branch (hs.nodup_leafLabels_iff.mp hd)]

@[simp]
theorem sackinIndex_canonicalize {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    t.canonicalize.sackinIndex = t.sackinIndex :=
  ((sameNonplanarTree_canonicalize t).sackinIndex_eq hd).symm

end SackinLinear

section TotalDist

variable {α : Type*} [LinearOrder α]

/-- Total pairwise path distance $D(t) = \sum_{a < b \in \mathrm{supp}(t)} d_t(a, b)$ of a binary
tree shape. -/
@[expose] def totalLeafDist (t : BinaryTreeShape α) : ℕ :=
  ∑ a ∈ t.leafLabels.toFinset, ∑ b ∈ t.leafLabels.toFinset.filter (a < ·), t.leafDist a b

/-- Definitional unfolding of `BinaryTreeShape.totalLeafDist`. -/
theorem totalLeafDist_def (t : BinaryTreeShape α) :
    t.totalLeafDist =
      ∑ a ∈ t.leafLabels.toFinset, ∑ b ∈ t.leafLabels.toFinset.filter (a < ·), t.leafDist a b :=
  rfl

@[simp, grind =]
theorem totalLeafDist_leaf (a : α) : (.leaf a : BinaryTreeShape α).totalLeafDist = 0 := by
  simp [totalLeafDist_def]

private theorem sum_toFinset_eq_sackin {α : Type*} [DecidableEq α] {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) :
    ∑ a ∈ t.leafLabels.toFinset, t.leafDepth a = t.sackinIndex := by
  rw [sackinIndex_def, ← List.sum_toFinset _ hd]

private theorem cross_pair_sum_eq (L R : Finset α) (hdisj : Disjoint L R) (f : α → α → ℕ) :
    (∑ a ∈ L, ∑ b ∈ R.filter (a < ·), f a b) + (∑ a ∈ R, ∑ b ∈ L.filter (a < ·), f b a) =
      ∑ a ∈ L, ∑ b ∈ R, f a b := by
  classical
  have hswap : ∑ a ∈ R, ∑ b ∈ L.filter (a < ·), f b a =
      ∑ a ∈ L, ∑ b ∈ R.filter (· < a), f a b := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hpart : R.filter (a < ·) ∪ R.filter (· < a) = R := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · have hne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl ⟨hb, hlt⟩
      · exact absurd heq hne
      · exact Or.inr ⟨hb, hgt⟩
  have hdisj' : Disjoint (R.filter (a < ·)) (R.filter (· < a)) :=
    Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      simp only [Finset.mem_filter] at hb1 hb2; exact lt_asymm hb1.2 hb2.2
  rw [← Finset.sum_union hdisj', hpart]

/-- Branch decomposition of the total pairwise path distance on a duplicate-free binary tree
shape. -/
theorem totalLeafDist_branch {l r : BinaryTreeShape α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) :
    (.branch l r : BinaryTreeShape α).totalLeafDist =
      l.totalLeafDist + r.totalLeafDist +
        (r.numBranches + 1) * l.sackinIndex +
        (l.numBranches + 1) * r.sackinIndex +
        2 * (l.numBranches + 1) * (r.numBranches + 1) := by
  rcases List.nodup_append.mp hd with ⟨hdl, hdr, hdisj_list⟩
  let L := l.leafLabels.toFinset
  let R := r.leafLabels.toFinset
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun a ha hb ↦
    hdisj_list a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
  have hLcard : L.card = l.numBranches + 1 := by
    rw [List.toFinset_card_of_nodup hdl, length_leafLabels_eq_numBranches_add_one]
  have hRcard : R.card = r.numBranches + 1 := by
    rw [List.toFinset_card_of_nodup hdr, length_leafLabels_eq_numBranches_add_one]
  have hLR : (.branch l r : BinaryTreeShape α).leafLabels.toFinset = L ∪ R := by
    ext x; simp [L, R]
  rw [totalLeafDist_def, hLR, Finset.sum_union hdisj]
  have hsumL : ∑ a ∈ L, ∑ b ∈ (L ∪ R).filter (a < ·),
      (.branch l r : BinaryTreeShape α).leafDist a b =
      l.totalLeafDist + ∑ a ∈ L, ∑ b ∈ R.filter (a < ·), (l.leafDepth a + r.leafDepth b + 2) := by
    rw [totalLeafDist_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
    congr 1
    · exact Finset.sum_congr rfl fun b hb ↦ leafDist_branch_left_left
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))
    · exact Finset.sum_congr rfl fun b hb ↦ leafDist_branch_left_right hd
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))
  have hsumR : ∑ a ∈ R, ∑ b ∈ (L ∪ R).filter (a < ·),
      (.branch l r : BinaryTreeShape α).leafDist a b =
      (∑ a ∈ R, ∑ b ∈ L.filter (a < ·), (l.leafDepth b + r.leafDepth a + 2)) + r.totalLeafDist := by
    rw [totalLeafDist_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
    congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [leafDist_branch_right_left hd (List.mem_toFinset.mp ha)
        (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))]; omega
    · exact Finset.sum_congr rfl fun b hb ↦ leafDist_branch_right_right hd
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))
  rw [hsumL, hsumR]
  have hcross := cross_pair_sum_eq L R hdisj (fun a b ↦ l.leafDepth a + r.leafDepth b + 2)
  have hcross_eval : ∑ a ∈ L, ∑ b ∈ R, (l.leafDepth a + r.leafDepth b + 2) =
      R.card * l.sackinIndex + L.card * r.sackinIndex + 2 * L.card * R.card := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    have hLsum : ∑ i ∈ L, l.leafDepth i = l.sackinIndex := sum_toFinset_eq_sackin hdl
    have hRsum : ∑ x ∈ R, r.leafDepth x = r.sackinIndex := sum_toFinset_eq_sackin hdr
    rw [hLsum, hRsum]; ring
  rw [hLcard, hRcard] at hcross_eval; omega

/-- Nonplanar-equivalent duplicate-free binary tree shapes have the same total pairwise path
distance. -/
theorem SameNonplanarTree.totalLeafDist_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup) :
    t₁.totalLeafDist = t₂.totalLeafDist := by
  have hset : t₁.leafLabels.toFinset = t₂.leafLabels.toFinset := by
    ext x; simp [h.leafLabels_perm.mem_iff]
  rw [totalLeafDist_def, totalLeafDist_def, ← hset]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  exact h.leafDist_eq hd (List.mem_toFinset.mp ha)
    (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))

/-- Branch decomposition of the total pairwise path distance on `symmBranch t₁ t₂`. -/
theorem totalLeafDist_symmBranch {t₁ t₂ : BinaryTreeShape α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) :
    (symmBranch t₁ t₂).totalLeafDist =
      t₁.totalLeafDist + t₂.totalLeafDist +
        (t₂.numBranches + 1) * t₁.sackinIndex +
        (t₁.numBranches + 1) * t₂.sackinIndex +
        2 * (t₁.numBranches + 1) * (t₂.numBranches + 1) := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  rw [hs.totalLeafDist_eq hd, totalLeafDist_branch (hs.nodup_leafLabels_iff.mp hd)]

@[simp]
theorem totalLeafDist_canonicalize {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    t.canonicalize.totalLeafDist = t.totalLeafDist :=
  ((sameNonplanarTree_canonicalize t).totalLeafDist_eq hd).symm

end TotalDist

/-! ### 2. Leaf Relabelling Functoriality -/

section MapLabels

variable {α β : Type*}

/-- Relabel the leaves of a binary tree shape along a function `f : α → β`. -/
@[expose] def mapLabels (f : α → β) : BinaryTreeShape α → BinaryTreeShape β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (l.mapLabels f) (r.mapLabels f)

@[simp, grind =]
theorem mapLabels_leaf (f : α → β) (a : α) :
    (.leaf a : BinaryTreeShape α).mapLabels f = .leaf (f a) := rfl

@[simp, grind =]
theorem mapLabels_branch (f : α → β) (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).mapLabels f = .branch (l.mapLabels f) (r.mapLabels f) := rfl

@[simp]
theorem mapLabels_id (t : BinaryTreeShape α) : t.mapLabels id = t := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

theorem mapLabels_comp {γ : Type*} (g : β → γ) (f : α → β) (t : BinaryTreeShape α) :
    t.mapLabels (g ∘ f) = (t.mapLabels f).mapLabels g := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

theorem mapLabels_congr {f g : α → β} {t : BinaryTreeShape α}
    (h : ∀ a ∈ t.leafLabels, f a = g a) : t.mapLabels f = t.mapLabels g := by
  induction t with
  | leaf a => exact congrArg BinaryTreeShape.leaf (h a (by simp))
  | branch _ _ ihl ihr =>
    simp only [mapLabels_branch]
    rw [ihl fun a ha ↦ h a (by simp [ha]), ihr fun a ha ↦ h a (by simp [ha])]

@[simp]
theorem leafLabels_mapLabels (f : α → β) (t : BinaryTreeShape α) :
    (t.mapLabels f).leafLabels = t.leafLabels.map f := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

@[simp]
theorem numBranches_mapLabels (f : α → β) (t : BinaryTreeShape α) :
    (t.mapLabels f).numBranches = t.numBranches := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

@[simp]
theorem yuleInternalProd_mapLabels (f : α → β) (t : BinaryTreeShape α) :
    (t.mapLabels f).yuleInternalProd = t.yuleInternalProd := by
  induction t with | leaf _ => rfl | branch _ _ ihl ihr => simp [ihl, ihr]

theorem SameNonplanarTree.mapLabels (f : α → β) {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) : SameNonplanarTree (t₁.mapLabels f) (t₂.mapLabels f) := by
  induction h with
  | leaf a => exact .leaf (f a)
  | branch _ _ ihl ihr => exact .branch ihl ihr
  | branch_swap _ _ ih1 ih2 => exact .branch_swap ih1 ih2

theorem nodup_leafLabels_mapLabels {f : α → β} (hf : Function.Injective f)
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) : (t.mapLabels f).leafLabels.Nodup := by
  rw [leafLabels_mapLabels]; exact hd.map hf

private theorem leafDepth_mapLabels_of_injOn [DecidableEq α] [DecidableEq β] {f : α → β}
    {t : BinaryTreeShape α} (hf : ∀ a ∈ t.leafLabels, ∀ b ∈ t.leafLabels, f a = f b → a = b)
    {a : α} (ha : a ∈ t.leafLabels) : (t.mapLabels f).leafDepth (f a) = t.leafDepth a := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    have hmem : f a ∈ (l.mapLabels f).leafLabels ↔ a ∈ l.leafLabels := by
      simp only [leafLabels_mapLabels, List.mem_map]
      exact ⟨fun ⟨b, hb, heq⟩ ↦ hf b (by simp [hb]) a ha heq ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩
    simp only [mapLabels_branch, leafDepth_branch, hmem]
    split_ifs with h
    · rw [ihl (fun x hx y hy ↦ hf x (by simp [hx]) y (by simp [hy])) h]
    · rw [ihr (fun x hx y hy ↦ hf x (by simp [hx]) y (by simp [hy]))
        ((List.mem_append.mp ha).resolve_left h)]

theorem leafDepth_mapLabels [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (t : BinaryTreeShape α) (a : α) :
    (t.mapLabels f).leafDepth (f a) = t.leafDepth a := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp only [mapLabels_branch, leafDepth_branch, leafLabels_mapLabels, List.mem_map,
      hf.eq_iff, exists_eq_right, ihl, ihr]

private theorem leafDist_mapLabels_of_injOn [DecidableEq α] [DecidableEq β] {f : α → β}
    {t : BinaryTreeShape α} (hf : ∀ a ∈ t.leafLabels, ∀ b ∈ t.leafLabels, f a = f b → a = b)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    (t.mapLabels f).leafDist (f a) (f b) = t.leafDist a b := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    have hfL : ∀ x ∈ l.leafLabels, ∀ y ∈ l.leafLabels, f x = f y → x = y :=
      fun x hx y hy ↦ hf x (by simp [hx]) y (by simp [hy])
    have hfR : ∀ x ∈ r.leafLabels, ∀ y ∈ r.leafLabels, f x = f y → x = y :=
      fun x hx y hy ↦ hf x (by simp [hx]) y (by simp [hy])
    have hin {s : BinaryTreeShape α}
        (hs : ∀ x ∈ s.leafLabels, x ∈ (BinaryTreeShape.branch l r).leafLabels)
        {x : α} (hx : x ∈ (BinaryTreeShape.branch l r).leafLabels) :
        f x ∈ (s.mapLabels f).leafLabels ↔ x ∈ s.leafLabels := by
      simp only [leafLabels_mapLabels, List.mem_map]
      exact ⟨fun ⟨z, hz, heq⟩ ↦ hf z (hs z hz) x hx heq ▸ hz, fun h ↦ ⟨x, h, rfl⟩⟩
    have hsL : ∀ x ∈ l.leafLabels, x ∈ (BinaryTreeShape.branch l r).leafLabels :=
      fun _ h ↦ by simp [h]
    have hsR : ∀ x ∈ r.leafLabels, x ∈ (BinaryTreeShape.branch l r).leafLabels :=
      fun _ h ↦ by simp [h]
    simp only [mapLabels_branch, leafDist_branch, hin hsL ha, hin hsL hb, hin hsR ha, hin hsR hb]
    split_ifs with h1 h2 h3
    · exact ihl hfL h1.1 h1.2
    · exact ihr hfR h2.1 h2.2
    · rw [leafDepth_mapLabels_of_injOn hfL h3,
        leafDepth_mapLabels_of_injOn hfR
          ((List.mem_append.mp hb).resolve_left (fun h ↦ h1 ⟨h3, h⟩))]
    · have har : a ∈ r.leafLabels := (List.mem_append.mp ha).resolve_left h3
      rw [leafDepth_mapLabels_of_injOn hfR har, leafDepth_mapLabels_of_injOn hfL
        ((List.mem_append.mp hb).resolve_right (fun h ↦ h2 ⟨har, h⟩))]

theorem leafDist_mapLabels [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (t : BinaryTreeShape α) (a b : α) :
    (t.mapLabels f).leafDist (f a) (f b) = t.leafDist a b := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp only [mapLabels_branch, leafDist_branch, leafLabels_mapLabels, List.mem_map,
      hf.eq_iff, exists_eq_right, leafDepth_mapLabels hf, ihl, ihr]

theorem sackinIndex_mapLabels [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (t : BinaryTreeShape α) :
    (t.mapLabels f).sackinIndex = t.sackinIndex := by
  simp [sackinIndex_def, leafLabels_mapLabels, Function.comp_def, leafDepth_mapLabels hf]

private theorem minLabel_mapLabels_of_monotoneOn [LinearOrder α] [LinearOrder β] {f : α → β}
    {t : BinaryTreeShape α} (hf : ∀ a ∈ t.leafLabels, ∀ b ∈ t.leafLabels, a ≤ b → f a ≤ f b) :
    (t.mapLabels f).minLabel = f t.minLabel := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    rw [mapLabels_branch, minLabel_branch, minLabel_branch,
      ihl fun a ha b hb ↦ hf a (by simp [ha]) b (by simp [hb]),
      ihr fun a ha b hb ↦ hf a (by simp [ha]) b (by simp [hb])]
    rcases le_total l.minLabel r.minLabel with hle | hge
    · rw [min_eq_left hle, min_eq_left (hf l.minLabel (by simp [minLabel_mem_leafLabels])
        r.minLabel (by simp [minLabel_mem_leafLabels]) hle)]
    · rw [min_eq_right hge, min_eq_right (hf r.minLabel (by simp [minLabel_mem_leafLabels])
        l.minLabel (by simp [minLabel_mem_leafLabels]) hge)]

theorem minLabel_mapLabels [LinearOrder α] [LinearOrder β] {f : α → β} (hf : Monotone f)
    (t : BinaryTreeShape α) : (t.mapLabels f).minLabel = f t.minLabel :=
  minLabel_mapLabels_of_monotoneOn fun _ _ _ _ h ↦ hf h

private theorem isCanonical_mapLabels_of_strictMonoOn [LinearOrder α] [LinearOrder β] {f : α → β}
    {t : BinaryTreeShape α} (hf : ∀ a ∈ t.leafLabels, ∀ b ∈ t.leafLabels, a < b → f a < f b)
    (hc : t.IsCanonical) : (t.mapLabels f).IsCanonical := by
  induction t with
  | leaf _ => trivial
  | branch l r ihl ihr =>
    rcases (isCanonical_branch_iff l r).mp hc with ⟨hlt, hcl, hcr⟩
    have hmon (s : BinaryTreeShape α)
        (hs : ∀ x ∈ s.leafLabels, x ∈ (BinaryTreeShape.branch l r).leafLabels) :
        ∀ a ∈ s.leafLabels, ∀ b ∈ s.leafLabels, a ≤ b → f a ≤ f b := fun a ha b hb h ↦
      (lt_or_eq_of_le h).elim (fun h' ↦ le_of_lt (hf a (hs a ha) b (hs b hb) h')) (· ▸ le_rfl)
    rw [mapLabels_branch, isCanonical_branch_iff,
      minLabel_mapLabels_of_monotoneOn (hmon l fun _ h ↦ by simp [h]),
      minLabel_mapLabels_of_monotoneOn (hmon r fun _ h ↦ by simp [h])]
    exact ⟨hf l.minLabel (by simp [minLabel_mem_leafLabels])
      r.minLabel (by simp [minLabel_mem_leafLabels]) hlt,
      ihl (fun a ha b hb ↦ hf a (by simp [ha]) b (by simp [hb])) hcl,
      ihr (fun a ha b hb ↦ hf a (by simp [ha]) b (by simp [hb])) hcr⟩

/-- Strictly monotone relabelling preserves canonical binary tree shapes. -/
theorem IsCanonical.mapLabels [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f)
    {t : BinaryTreeShape α} (hc : t.IsCanonical) : (t.mapLabels f).IsCanonical :=
  isCanonical_mapLabels_of_strictMonoOn (fun _ _ _ _ h ↦ hf h) hc

/-- Strictly monotone relabelling commutes with `symmBranch`. -/
theorem mapLabels_symmBranch [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).mapLabels f = symmBranch (t₁.mapLabels f) (t₂.mapLabels f) := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · rw [symmBranch_of_le hle, mapLabels_branch, symmBranch_of_le]
    simpa [minLabel_mapLabels hf.monotone] using hf.monotone hle
  · have hgt : t₂.minLabel < t₁.minLabel := lt_of_not_ge hle
    rw [symmBranch_of_gt hgt, mapLabels_branch, symmBranch_of_gt]
    simpa [minLabel_mapLabels hf.monotone] using hf hgt

end MapLabels

end BinaryTreeShape

/-! ### 3. Subset-Labelled Phylogenetic Trees and the Yule Distribution -/

namespace PhylogeneticTree

/-- Canonical duplicate-free binary tree shapes whose set of leaf labels equals `S`. -/
@[expose] def SubPhylogeneticTree (S : Finset ℕ) : Type :=
  {t : BinaryTreeShape ℕ // t.IsCanonical ∧ t.leafLabels.Nodup ∧ t.leafLabels.toFinset = S}

instance instDecidableEqSubPhylogeneticTree (S : Finset ℕ) :
    DecidableEq (SubPhylogeneticTree S) :=
  inferInstanceAs (DecidableEq
    {t : BinaryTreeShape ℕ // t.IsCanonical ∧ t.leafLabels.Nodup ∧ t.leafLabels.toFinset = S})

@[ext]
theorem subPhylogeneticTree_ext {S : Finset ℕ} {T₁ T₂ : SubPhylogeneticTree S} (h : T₁.val =
    T₂.val) :
    T₁ = T₂ := Subtype.ext h

instance instFintypeSubPhylogeneticTree (S : Finset ℕ) : Fintype (SubPhylogeneticTree S) :=
  Fintype.subtype
    ((BinaryTreeShape.treesOfFuel (S.sort (· ≤ ·)) S.card).toFinset.filter fun t ↦
      t.IsCanonical ∧ t.leafLabels.Nodup ∧ t.leafLabels.toFinset = S)
    fun _ ↦ by
      simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
      rintro ⟨_, hnodup, hset⟩
      refine BinaryTreeShape.mem_treesOfFuel (fun a ha ↦ ?_) ?_
      · rw [Finset.mem_sort, ← hset]; exact List.mem_toFinset.mpr ha
      · have hlen := List.toFinset_card_of_nodup hnodup
        rw [hset, BinaryTreeShape.length_leafLabels_eq_numBranches_add_one] at hlen; omega

/-- Order-embedding map from `{1, ..., m + 1}` into an `(m + 1)`-element subset `S ⊆ ℕ`. -/
@[expose] def embedToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) (x : ℕ) : ℕ :=
  if hx : 1 ≤ x ∧ x ≤ m + 1 then S.orderEmbOfFin hS ⟨x - 1, by omega⟩ else 0

/-- Inverse order-projection map from an `(m + 1)`-element subset `S ⊆ ℕ` onto `{1, ..., m + 1}`. -/
@[expose] def projectFromSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) (y : ℕ) : ℕ :=
  if hy : y ∈ S then ((S.orderIsoOfFin hS).symm ⟨y, hy⟩ : ℕ) + 1 else 0

private theorem embedToSub_mem (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) {x : ℕ}
    (hx : 1 ≤ x ∧ x ≤ m + 1) : embedToSub S hS x ∈ S := by
  simp only [embedToSub, hx, and_self, ↓reduceDIte]; exact S.orderEmbOfFin_mem hS _

private theorem projectFromSub_embedToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) {x : ℕ}
    (hx : 1 ≤ x ∧ x ≤ m + 1) : projectFromSub S hS (embedToSub S hS x) = x := by
  have hmem := embedToSub_mem S hS hx
  simp only [projectFromSub, hmem, ↓reduceDIte]
  have heq : (⟨embedToSub S hS x, hmem⟩ : S) = S.orderIsoOfFin hS ⟨x - 1, by omega⟩ :=
    Subtype.ext (by simp [embedToSub, hx, S.coe_orderIsoOfFin_apply])
  rw [heq, OrderIso.symm_apply_apply]; dsimp only; omega

private theorem embedToSub_projectFromSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) {y : ℕ}
    (hy : y ∈ S) : embedToSub S hS (projectFromSub S hS y) = y := by
  let i : Fin (m + 1) := (S.orderIsoOfFin hS).symm ⟨y, hy⟩
  have hproj : projectFromSub S hS y = i.val + 1 := by simp [projectFromSub, hy, i]
  have hb : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m + 1 := ⟨by omega, by omega⟩
  rw [hproj]; simp only [embedToSub, hb, and_self, ↓reduceDIte]
  have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i := by ext; simp
  rw [hi, ← S.coe_orderIsoOfFin_apply hS i]; simp [i]

private theorem embedToSub_injOn (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) {x y : ℕ}
    (hx : 1 ≤ x ∧ x ≤ m + 1) (hy : 1 ≤ y ∧ y ≤ m + 1)
    (heq : embedToSub S hS x = embedToSub S hS y) : x = y := by
  have h1 := projectFromSub_embedToSub S hS hx
  rw [heq, projectFromSub_embedToSub S hS hy] at h1; exact h1.symm

private theorem embedToSub_strictMonoOn (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ m + 1) (hy : 1 ≤ y ∧ y ≤ m + 1) (hlt : x < y) :
    embedToSub S hS x < embedToSub S hS y := by
  simp only [embedToSub, hx, hy, and_self, ↓reduceDIte]
  exact (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr (by omega))

private theorem projectFromSub_strictMonoOn (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y) :
    projectFromSub S hS x < projectFromSub S hS y := by
  simp only [projectFromSub, hx, hy, ↓reduceDIte]
  exact Nat.add_lt_add_right
    ((S.orderIsoOfFin hS).symm.strictMono (Subtype.mk_lt_mk.mpr hlt)) 1

/-- Order-preserving bijection between `PhylogeneticTree m` and canonical trees on any `(m + 1)`-
element subset `S ⊆ ℕ`. -/
@[expose] def relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1) :
    PhylogeneticTree m ≃ SubPhylogeneticTree S where
  toFun T :=
    ⟨T.val.mapLabels (embedToSub S hS), by
      have hsub : ∀ a ∈ T.val.leafLabels, 1 ≤ a ∧ a ≤ m + 1 := fun _ ha ↦ T.mem_leafLabels_iff.mp ha
      have hnodup : (T.val.mapLabels (embedToSub S hS)).leafLabels.Nodup := by
        rw [BinaryTreeShape.leafLabels_mapLabels]
        exact T.nodup_leafLabels.map_on
          fun a ha b hb ↦ embedToSub_injOn S hS (hsub a ha) (hsub b hb)
      refine ⟨BinaryTreeShape.isCanonical_mapLabels_of_strictMonoOn
        (fun a ha b hb ↦ embedToSub_strictMonoOn S hS (hsub a ha) (hsub b hb)) T.isCanonical,
        hnodup, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_⟩
      · rw [BinaryTreeShape.leafLabels_mapLabels, List.mem_toFinset, List.mem_map] at hy
        rcases hy with ⟨a, ha, rfl⟩; exact embedToSub_mem S hS (hsub a ha)
      · rw [List.toFinset_card_of_nodup hnodup, BinaryTreeShape.leafLabels_mapLabels,
          List.length_map, T.length_leafLabels, hS]⟩
  invFun U :=
    ⟨U.val.mapLabels (projectFromSub S hS), by
      rcases U.property with ⟨hcanU, hnodupU, hsetU⟩
      have hsubU : ∀ y ∈ U.val.leafLabels, y ∈ S := fun _ hy ↦ hsetU ▸ List.mem_toFinset.mpr hy
      have hnodup : (U.val.mapLabels (projectFromSub S hS)).leafLabels.Nodup := by
        rw [BinaryTreeShape.leafLabels_mapLabels]
        refine hnodupU.map_on fun a ha b hb heq ↦ ?_
        have h1 := embedToSub_projectFromSub S hS (hsubU a ha)
        rw [heq, embedToSub_projectFromSub S hS (hsubU b hb)] at h1; exact h1.symm
      have hset : (U.val.mapLabels (projectFromSub S hS)).leafLabels.toFinset =
          Finset.Icc 1 (m + 1) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [BinaryTreeShape.leafLabels_mapLabels, List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hyS := hsubU y hy
          simp only [projectFromSub, hyS, ↓reduceDIte, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
        · have hlenU : U.val.leafLabels.length = m + 1 := by
            rw [← List.toFinset_card_of_nodup hnodupU, hsetU, hS]
          rw [List.toFinset_card_of_nodup hnodup, BinaryTreeShape.leafLabels_mapLabels,
            List.length_map, hlenU, Nat.card_Icc]; omega
      refine ⟨BinaryTreeShape.isCanonical_mapLabels_of_strictMonoOn
        (fun a ha b hb ↦ projectFromSub_strictMonoOn S hS (hsubU a ha) (hsubU b hb)) hcanU, ?_⟩
      rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range']
      intro x; rw [← List.mem_toFinset, hset, Finset.mem_Icc, List.mem_range'_1]; omega⟩
  left_inv T := by
    ext; dsimp only
    rw [← BinaryTreeShape.mapLabels_comp]
    exact (BinaryTreeShape.mapLabels_congr fun a ha ↦
      projectFromSub_embedToSub S hS (T.mem_leafLabels_iff.mp ha)).trans
      (BinaryTreeShape.mapLabels_id _)
  right_inv U := by
    ext; dsimp only
    rw [← BinaryTreeShape.mapLabels_comp]
    exact (BinaryTreeShape.mapLabels_congr fun y hy ↦
      embedToSub_projectFromSub S hS (U.property.2.2 ▸ List.mem_toFinset.mpr hy)).trans
      (BinaryTreeShape.mapLabels_id _)

@[simp]
theorem relabelToSub_apply_val (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) :
    (relabelToSub S hS T).val =
      T.val.mapLabels (fun x ↦
        if hx : 1 ≤ x ∧ x ≤ m + 1 then S.orderEmbOfFin hS ⟨x - 1, by omega⟩ else 0) := rfl

theorem yuleInternalProd_relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) :
    (relabelToSub S hS T).val.yuleInternalProd = T.val.yuleInternalProd := by
  simp

@[simp]
theorem yuleInternalProd_relabelToSub_symm (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (U : SubPhylogeneticTree S) :
    ((relabelToSub S hS).symm U).val.yuleInternalProd = U.val.yuleInternalProd := by
  simpa using (yuleInternalProd_relabelToSub S hS ((relabelToSub S hS).symm U)).symm

theorem numBranches_relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) : (relabelToSub S hS T).val.numBranches = m := by
  simp

theorem numBranches_relabelToSub_symm (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (U : SubPhylogeneticTree S) : ((relabelToSub S hS).symm U).val.numBranches = m :=
  ((relabelToSub S hS).symm U).numBranches_eq

theorem leafDepth_relabelToSub_orderEmbOfFin (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) (i : Fin (m + 1)) :
    (relabelToSub S hS T).val.leafDepth (S.orderEmbOfFin hS i) = T.leafDepth ((i : ℕ) + 1) := by
  have hb : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ m + 1 := ⟨by omega, by omega⟩
  have hemb : embedToSub S hS ((i : ℕ) + 1) = S.orderEmbOfFin hS i := by simp [embedToSub, hb]
  change (T.val.mapLabels (embedToSub S hS)).leafDepth (S.orderEmbOfFin hS i) = _
  rw [← hemb, leafDepth_def]
  exact BinaryTreeShape.leafDepth_mapLabels_of_injOn
    (fun a ha b hb' ↦ embedToSub_injOn S hS (T.mem_leafLabels_iff.mp ha)
      (T.mem_leafLabels_iff.mp hb')) (T.mem_leafLabels_iff.mpr hb)

theorem leafDist_relabelToSub_orderEmbOfFin (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) (i j : Fin (m + 1)) :
    (relabelToSub S hS T).val.leafDist (S.orderEmbOfFin hS i) (S.orderEmbOfFin hS j) =
      T.leafDist ((i : ℕ) + 1) ((j : ℕ) + 1) := by
  have hbi : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ m + 1 := ⟨by omega, by omega⟩
  have hbj : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ m + 1 := ⟨by omega, by omega⟩
  have hembi : embedToSub S hS ((i : ℕ) + 1) = S.orderEmbOfFin hS i := by simp [embedToSub, hbi]
  have hembj : embedToSub S hS ((j : ℕ) + 1) = S.orderEmbOfFin hS j := by simp [embedToSub, hbj]
  change (T.val.mapLabels (embedToSub S hS)).leafDist (S.orderEmbOfFin hS i)
    (S.orderEmbOfFin hS j) = _
  rw [← hembi, ← hembj, leafDist_def]
  exact BinaryTreeShape.leafDist_mapLabels_of_injOn
    (fun a ha b hb' ↦ embedToSub_injOn S hS (T.mem_leafLabels_iff.mp ha)
      (T.mem_leafLabels_iff.mp hb')) (T.mem_leafLabels_iff.mpr hbi) (T.mem_leafLabels_iff.mpr hbj)

theorem sackinIndex_relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) : (relabelToSub S hS T).val.sackinIndex = T.val.sackinIndex := by
  change (T.val.mapLabels (embedToSub S hS)).sackinIndex = _
  simp only [BinaryTreeShape.sackinIndex_def, BinaryTreeShape.leafLabels_mapLabels, List.map_map]
  congr 1; refine List.map_congr_left fun a ha ↦ ?_
  exact BinaryTreeShape.leafDepth_mapLabels_of_injOn
    (fun x hx y hy ↦ embedToSub_injOn S hS (T.mem_leafLabels_iff.mp hx)
      (T.mem_leafLabels_iff.mp hy)) ha

theorem totalLeafDist_relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) : (relabelToSub S hS T).val.totalLeafDist = T.val.totalLeafDist := by
  have hset : (relabelToSub S hS T).val.leafLabels.toFinset = S :=
      (relabelToSub S hS T).property.2.2
  rw [BinaryTreeShape.totalLeafDist_def, BinaryTreeShape.totalLeafDist_def, hset,
    T.toFinset_leafLabels]
  refine (Finset.sum_bij (fun a _ ↦ embedToSub S hS a)
    (fun _ ha ↦ embedToSub_mem S hS (Finset.mem_Icc.mp ha))
    (fun _ ha _ hb ↦ embedToSub_injOn S hS (Finset.mem_Icc.mp ha) (Finset.mem_Icc.mp hb))
    (fun y hy ↦ ⟨projectFromSub S hS y, by
      simp only [projectFromSub, hy, ↓reduceDIte, Finset.mem_Icc]; exact ⟨by omega, by omega⟩,
      embedToSub_projectFromSub S hS hy⟩)
    (fun a ha ↦ ?_)).symm
  have ha' := Finset.mem_Icc.mp ha
  refine Finset.sum_bij (fun b _ ↦ embedToSub S hS b)
    (fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, hab⟩
      exact Finset.mem_filter.mpr ⟨embedToSub_mem S hS (Finset.mem_Icc.mp hbIcc),
        embedToSub_strictMonoOn S hS ha' (Finset.mem_Icc.mp hbIcc) hab⟩)
    (fun b₁ hb₁ b₂ hb₂ ↦ embedToSub_injOn S hS
      (Finset.mem_Icc.mp (Finset.mem_of_mem_filter b₁ hb₁))
      (Finset.mem_Icc.mp (Finset.mem_of_mem_filter b₂ hb₂)))
    (fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hyS, hlt⟩
      have hp : 1 ≤ projectFromSub S hS y ∧ projectFromSub S hS y ≤ m + 1 := by
        simp only [projectFromSub, hyS, ↓reduceDIte]; exact ⟨by omega, by omega⟩
      refine ⟨projectFromSub S hS y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp, ?_⟩,
        embedToSub_projectFromSub S hS hyS⟩
      by_contra hle
      rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt' | heq'
      · exact lt_asymm hlt (by
          simpa [embedToSub_projectFromSub S hS hyS] using embedToSub_strictMonoOn S hS hp ha' hlt')
      · have hya : embedToSub S hS a = y := heq' ▸ embedToSub_projectFromSub S hS hyS
        rw [hya] at hlt; exact lt_irrefl _ hlt)
    (fun b hb ↦ by
      have hb' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter b hb)
      change _ = (T.val.mapLabels (embedToSub S hS)).leafDist _ _
      exact (BinaryTreeShape.leafDist_mapLabels_of_injOn
        (fun x hx y hy ↦ embedToSub_injOn S hS (T.mem_leafLabels_iff.mp hx)
          (T.mem_leafLabels_iff.mp hy))
        (T.mem_leafLabels_iff.mpr ha') (T.mem_leafLabels_iff.mpr hb')).symm)

/-- Yule (Equal-Rate Markov) probability $P_Y(T) = \frac{2^n}{(n + 1)! \prod_v (b(v) + 1)}$ of a
phylogenetic tree $T$ of order $n$. -/
@[expose] def yuleProb {n : ℕ} (T : PhylogeneticTree n) : ℚ :=
  (2 ^ n : ℚ) / (((n + 1).factorial : ℚ) * (T.val.yuleInternalProd : ℚ))

/-- Definitional unfolding of `PhylogeneticTree.yuleProb`. -/
theorem yuleProb_def {n : ℕ} (T : PhylogeneticTree n) :
    T.yuleProb = (2 ^ n : ℚ) / (((n + 1).factorial : ℚ) * (T.val.yuleInternalProd : ℚ)) := rfl

/-- Every phylogenetic tree has strictly positive Yule probability. -/
theorem yuleProb_pos {n : ℕ} (T : PhylogeneticTree n) : 0 < T.yuleProb := by
  rw [yuleProb_def]
  have h1 : (0 : ℚ) < ((n + 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < (T.val.yuleInternalProd : ℚ) := Nat.cast_pos.mpr T.val.yuleInternalProd_pos
  positivity

@[simp]
theorem yuleProb_zero (T : PhylogeneticTree 0) : T.yuleProb = 1 := by
  rw [Subsingleton.elim T default, yuleProb_def, val_default_zero]; norm_num

@[simp]
theorem yuleProb_one (T : PhylogeneticTree 1) : T.yuleProb = 1 := by
  rw [Subsingleton.elim T default, yuleProb_def, val_default_one]; norm_num

/-- Combining two complementary subset-labelled canonical trees via `symmBranch` yields a
phylogenetic tree of order `n + 1`. -/
theorem isPhylogeneticTree_symmBranch_sub {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n + 2))
    (T₁ : SubPhylogeneticTree S) (T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S)) :
    IsPhylogeneticTree (n + 1) (BinaryTreeShape.symmBranch T₁.val T₂.val) := by
  rcases T₁.property with ⟨hc₁, hd₁, hs₁⟩
  rcases T₂.property with ⟨hc₂, hd₂, hs₂⟩
  have hdisj : Disjoint T₁.val.leafLabels.toFinset T₂.val.leafLabels.toFinset := by
    rw [hs₁, hs₂]; exact disjoint_sdiff_self_right
  have hne : T₁.val.minLabel ≠ T₂.val.minLabel := fun h ↦ Finset.disjoint_left.mp hdisj
    (List.mem_toFinset.mpr T₁.val.minLabel_mem_leafLabels)
    (h ▸ List.mem_toFinset.mpr T₂.val.minLabel_mem_leafLabels)
  have hnodup : (BinaryTreeShape.symmBranch T₁.val T₂.val).leafLabels.Nodup := by
    rw [(BinaryTreeShape.sameNonplanarTree_symmBranch T₁.val T₂.val).nodup_leafLabels_iff,
      BinaryTreeShape.leafLabels_branch, List.nodup_append]
    exact ⟨hd₁, hd₂, fun a ha b hb hab ↦
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (hab ▸ List.mem_toFinset.mpr hb)⟩
  have hset : (BinaryTreeShape.symmBranch T₁.val T₂.val).leafLabels.toFinset =
      Finset.Icc 1 (n + 2) := by
    rw [BinaryTreeShape.toFinset_leafLabels_symmBranch, hs₁, hs₂]
    exact Finset.union_sdiff_of_subset hS
  refine ⟨BinaryTreeShape.isCanonical_symmBranch hne hc₁ hc₂, ?_⟩
  rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range']
  intro x; rw [← List.mem_toFinset, hset, Finset.mem_Icc, List.mem_range'_1]; omega

/-- Cardinality of a `k`-element subset `S` written as `(k - 1) + 1`. -/
theorem card_sub_eq_pred_add_one {n k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1)) {S : Finset ℕ}
    (hS : S ∈ (Finset.Icc 1 (n + 2)).powersetCard k) : S.card = (k - 1) + 1 := by
  have hk' := Finset.mem_Icc.mp hk; have hSc := (Finset.mem_powersetCard.mp hS).2; omega

/-- Cardinality of the complement `Finset.Icc 1 (n + 2) \ S` written as `(n + 1 - k) + 1`. -/
theorem card_sdiff_sub_eq_pred_add_one {n k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1)) {S : Finset ℕ}
    (hS : S ∈ (Finset.Icc 1 (n + 2)).powersetCard k) :
    (Finset.Icc 1 (n + 2) \ S).card = (n + 1 - k) + 1 := by
  have hk' := Finset.mem_Icc.mp hk
  rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hSc⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc, hSc]; omega

/-- Factorization of the Yule probability along a root split into complementary leaf subsets. -/
theorem yuleProb_symmBranch_sub {n k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1))
    {S : Finset ℕ} (hS : S ∈ (Finset.Icc 1 (n + 2)).powersetCard k)
    (T₁ : SubPhylogeneticTree S) (T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S)) :
    (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
      (isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp hS).1 T₁ T₂)).yuleProb =
      (2 / (((n + 1 : ℚ)) * ((Nat.choose (n + 2) k : ℚ)))) *
        ((relabelToSub S (card_sub_eq_pred_add_one hk hS)).symm T₁).yuleProb *
        ((relabelToSub (Finset.Icc 1 (n + 2) \ S)
          (card_sdiff_sub_eq_pred_add_one hk hS)).symm T₂).yuleProb := by
  have hk' := Finset.mem_Icc.mp hk
  set hL := card_sub_eq_pred_add_one hk hS
  set hR := card_sdiff_sub_eq_pred_add_one hk hS
  set U₁ := (relabelToSub S hL).symm T₁
  set U₂ := (relabelToSub (Finset.Icc 1 (n + 2) \ S) hR).symm T₂
  have hP₁ : T₁.val.yuleInternalProd = U₁.val.yuleInternalProd :=
    (yuleInternalProd_relabelToSub_symm S hL T₁).symm
  have hP₂ : T₂.val.yuleInternalProd = U₂.val.yuleInternalProd :=
    (yuleInternalProd_relabelToSub_symm _ hR T₂).symm
  have hb₁ : T₁.val.numBranches = k - 1 := by
    have h := numBranches_relabelToSub S hL ((relabelToSub S hL).symm T₁)
    rwa [Equiv.apply_symm_apply] at h
  have hb₂ : T₂.val.numBranches = n + 1 - k := by
    have h := numBranches_relabelToSub (Finset.Icc 1 (n + 2) \ S) hR
      ((relabelToSub (Finset.Icc 1 (n + 2) \ S) hR).symm T₂)
    rwa [Equiv.apply_symm_apply] at h
  have hprod : (BinaryTreeShape.symmBranch T₁.val T₂.val).yuleInternalProd =
      (n + 1) * U₁.val.yuleInternalProd * U₂.val.yuleInternalProd := by
    rw [BinaryTreeShape.yuleInternalProd_symmBranch, hb₁, hb₂, hP₁, hP₂]
    have hsum : (k - 1) + (n + 1 - k) + 1 = n + 1 := by omega
    rw [hsum]
  have hchoose : (Nat.choose (n + 2) k : ℚ) * (k.factorial : ℚ) * ((n + 2 - k).factorial : ℚ) =
      ((n + 2).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 2)
  have hpow : (2 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (n + 1 - k) = (2 : ℚ) ^ n := by
    rw [← pow_add]; congr 1; omega
  have hk_add : (k - 1) + 1 = k := by omega
  have hnk_add : (n + 1 - k) + 1 = n + 2 - k := by omega
  simp only [yuleProb_def, val_mk, hprod, hk_add, hnk_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne1 : ((n + 1 : ℚ)) ≠ 0 := by positivity
  have hne2 : ((Nat.choose (n + 2) k : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hne3 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : ((n + 2 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne5 : (U₁.val.yuleInternalProd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt U₁.val.yuleInternalProd_pos)
  have hne6 : (U₂.val.yuleInternalProd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt U₂.val.yuleInternalProd_pos)
  have hpow2 : (2 : ℚ) ^ (n + 1) = (2 : ℚ) ^ n * 2 := pow_succ (2 : ℚ) n
  rw [← hchoose, hpow2, ← hpow]
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6]

/-! ### 4. Cherry-Split Summation, Normalization, Symmetry, and Closed-Form Expectations -/

/-- Double-counting root splits of phylogenetic trees of order `n + 1`: every tree arises from
exactly two complementary subset splits `(S, T₁, T₂)`. -/
theorem two_mul_sum_succ {n : ℕ} (F : PhylogeneticTree (n + 1) → ℚ) :
    2 * ∑ T : PhylogeneticTree (n + 1), F T =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ∑ S ∈ ((Finset.Icc 1 (n + 2)).powersetCard k).attach,
          ∑ T₁ : SubPhylogeneticTree S.val,
            ∑ T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val),
              F (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
                (isPhylogeneticTree_symmBranch_sub
                    (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)) := by
  let Ω := Σ k : Finset.Icc 1 (n + 1), Σ S : ((Finset.Icc 1 (n + 2)).powersetCard k.val),
    SubPhylogeneticTree S.val × SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val)
  let π : Ω → PhylogeneticTree (n + 1) := fun ω ↦
    mk (BinaryTreeShape.symmBranch ω.2.2.1.val ω.2.2.2.val)
      (isPhylogeneticTree_symmBranch_sub
          (Finset.mem_powersetCard.mp ω.2.1.property).1 ω.2.2.1 ω.2.2.2)
  have hsumΩ : ∑ ω : Ω, F (π ω) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ∑ S ∈ ((Finset.Icc 1 (n + 2)).powersetCard k).attach,
          ∑ T₁ : SubPhylogeneticTree S.val,
            ∑ T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val),
              F (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
                (isPhylogeneticTree_symmBranch_sub
                    (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)) := by
    dsimp only [Ω, π]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
      ∑ S ∈ ((Finset.Icc 1 (n + 2)).powersetCard k).attach,
        ∑ T₁ : SubPhylogeneticTree S.val,
          ∑ T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val),
            F (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
              (isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp S.property).1 T₁ T₂))
  rw [← hsumΩ, ← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.sum_congr rfl (fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  have hbr : T.val.numBranches = n + 1 := T.numBranches_eq
  cases hval : T.val with
  | leaf a => rw [hval, BinaryTreeShape.numBranches_leaf] at hbr; omega
  | branch l r =>
    have hcan := T.isCanonical
    have hnodup := T.nodup_leafLabels
    have htoF := T.toFinset_leafLabels
    rw [hval] at hcan hnodup htoF
    rcases (BinaryTreeShape.isCanonical_branch_iff l r).mp hcan with ⟨hlt, hcl, hcr⟩
    rcases List.nodup_append.mp hnodup with ⟨hdl, hdr, hdisj_list⟩
    let L := l.leafLabels.toFinset; let R := r.leafLabels.toFinset
    have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun a ha hb ↦
      hdisj_list a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
    have hLR : L ∪ R = Finset.Icc 1 (n + 2) := by
      simpa [L, R, BinaryTreeShape.leafLabels_branch] using htoF
    have hR_eq : R = Finset.Icc 1 (n + 2) \ L := by rw [← hLR, Finset.union_sdiff_cancel_left hdisj]
    have hL_eq : L = Finset.Icc 1 (n + 2) \ R := by
      rw [← hLR, Finset.union_sdiff_cancel_right hdisj]
    have hL_pos : 1 ≤ L.card := by
      rw [List.toFinset_card_of_nodup hdl, BinaryTreeShape.length_leafLabels_eq_numBranches_add_one]
      omega
    have hR_pos : 1 ≤ R.card := by
      rw [List.toFinset_card_of_nodup hdr, BinaryTreeShape.length_leafLabels_eq_numBranches_add_one]
      omega
    have hcard_sum : L.card + R.card = n + 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, hLR, Nat.card_Icc]; omega
    let ω₁ : Ω := ⟨⟨L.card, Finset.mem_Icc.mpr ⟨hL_pos, by omega⟩⟩,
      ⟨L, Finset.mem_powersetCard.mpr ⟨hLR ▸ Finset.subset_union_left, rfl⟩⟩,
      ⟨l, hcl, hdl, rfl⟩, ⟨r, hcr, hdr, hR_eq⟩⟩
    let ω₂ : Ω := ⟨⟨R.card, Finset.mem_Icc.mpr ⟨hR_pos, by omega⟩⟩,
      ⟨R, Finset.mem_powersetCard.mpr ⟨hLR ▸ Finset.subset_union_right, rfl⟩⟩,
      ⟨r, hcr, hdr, rfl⟩, ⟨l, hcl, hdl, hL_eq⟩⟩
    have hne : ω₁ ≠ ω₂ := fun h ↦ Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr l.minLabel_mem_leafLabels)
      ((by simpa [ω₁, ω₂] using congrArg (fun x : Ω ↦ x.2.1.val) h : L = R) ▸
        List.mem_toFinset.mpr l.minLabel_mem_leafLabels)
    have hfib : Finset.univ.filter (fun ω : Ω ↦ π ω = T) = {ω₁, ω₂} := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hπ ↦ ?_, ?_⟩
      · have hv : BinaryTreeShape.symmBranch ω.2.2.1.val ω.2.2.2.val = .branch l r := by
          simpa [π, hval] using congrArg Subtype.val hπ
        rcases ω with ⟨⟨k, hk⟩, ⟨S, hS⟩, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
        by_cases hle : t₁.minLabel ≤ t₂.minLabel
        · rw [BinaryTreeShape.symmBranch_of_le hle] at hv; injection hv with hl' hr'
          cases hl'; cases hr'; left
          have hS' : S = L := ht₁.2.2.symm
          have hk' : k = L.card := by
            have hcard := (Finset.mem_powersetCard.mp hS).2
            simpa [hS'] using hcard.symm
          cases hk'; cases hS'; rfl
        · rw [BinaryTreeShape.symmBranch_of_gt (lt_of_not_ge hle)] at hv; injection hv with hr' hl'
          cases hl'; cases hr'; right
          have hS' : S = R := ht₁.2.2.symm
          have hk' : k = R.card := by
            have hcard := (Finset.mem_powersetCard.mp hS).2
            simpa [hS'] using hcard.symm
          cases hk'; cases hS'; rfl
      · rintro (rfl | rfl)
        · ext; simp [π, ω₁, hval, BinaryTreeShape.symmBranch_of_le (le_of_lt hlt)]
        · ext; simp [π, ω₂, hval, BinaryTreeShape.symmBranch_of_gt hlt]
    rw [hfib, Finset.card_pair hne]; norm_num

/-- Master cherry-split expectation formula under the Yule distribution. -/
theorem sum_yuleProb_mul_split {n : ℕ} (G : PhylogeneticTree (n + 1) → ℚ)
    (G_split : ∀ k ∈ Finset.Icc 1 (n + 1),
      PhylogeneticTree (k - 1) → PhylogeneticTree (n + 1 - k) → ℚ)
    (hG : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 (n + 1))
      (S : Finset ℕ) (hS : S ∈ (Finset.Icc 1 (n + 2)).powersetCard k)
      (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (n + 1 - k)),
      G (mk (BinaryTreeShape.symmBranch
          (relabelToSub S (card_sub_eq_pred_add_one hk hS) T₁).val
          (relabelToSub (Finset.Icc 1 (n + 2) \ S)
            (card_sdiff_sub_eq_pred_add_one hk hS) T₂).val)
        (isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp hS).1
          (relabelToSub S (card_sub_eq_pred_add_one hk hS) T₁)
          (relabelToSub (Finset.Icc 1 (n + 2) \ S)
            (card_sdiff_sub_eq_pred_add_one hk hS) T₂))) =
      G_split k hk T₁ T₂) :
    ∑ T : PhylogeneticTree (n + 1), G T * T.yuleProb =
      ((n + 1 : ℚ))⁻¹ * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        ∑ T₁ : PhylogeneticTree (k.val - 1),
          ∑ T₂ : PhylogeneticTree (n + 1 - k.val),
            G_split k.val k.property T₁ T₂ * T₁.yuleProb * T₂.yuleProb := by
  have h2 := two_mul_sum_succ (fun T ↦ G T * T.yuleProb)
  have hrhs : ∑ k ∈ Finset.Icc 1 (n + 1),
      ∑ S ∈ ((Finset.Icc 1 (n + 2)).powersetCard k).attach,
        ∑ T₁ : SubPhylogeneticTree S.val,
          ∑ T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val),
            G (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
              (isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)) *
            (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
              (isPhylogeneticTree_symmBranch_sub
                (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)).yuleProb =
      2 * (((n + 1 : ℚ))⁻¹ * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        ∑ T₁ : PhylogeneticTree (k.val - 1),
          ∑ T₂ : PhylogeneticTree (n + 1 - k.val),
            G_split k.val k.property T₁ T₂ * T₁.yuleProb * T₂.yuleProb) := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 (n + 1)), Finset.univ_eq_attach]
    have hmul2 : 2 * (((n + 1 : ℚ))⁻¹ * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        ∑ T₁ : PhylogeneticTree (k.val - 1),
          ∑ T₂ : PhylogeneticTree (n + 1 - k.val),
            G_split k.val k.property T₁ T₂ * T₁.yuleProb * T₂.yuleProb) =
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        (2 * ((n + 1 : ℚ))⁻¹) *
          ∑ T₁ : PhylogeneticTree (k.val - 1),
            ∑ T₂ : PhylogeneticTree (n + 1 - k.val),
              G_split k.val k.property T₁ T₂ * T₁.yuleProb * T₂.yuleProb := by
      rw [← mul_assoc, Finset.mul_sum]
    rw [hmul2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk' := Finset.mem_Icc.mp k.property
    have hconst : ∀ S ∈ ((Finset.Icc 1 (n + 2)).powersetCard k.val).attach,
        (∑ T₁ : SubPhylogeneticTree S.val,
          ∑ T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val),
            G (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
              (isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)) *
            (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
              (isPhylogeneticTree_symmBranch_sub
                (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)).yuleProb) =
        (2 / (((n + 1 : ℚ)) * ((Nat.choose (n + 2) k.val : ℚ)))) *
          ∑ T₁ : PhylogeneticTree (k.val - 1),
            ∑ T₂ : PhylogeneticTree (n + 1 - k.val),
              G_split k.val k.property T₁ T₂ * T₁.yuleProb * T₂.yuleProb := by
      intro S _
      let e₁ := relabelToSub S.val (card_sub_eq_pred_add_one k.property S.property)
      let e₂ := relabelToSub (Finset.Icc 1 (n + 2) \ S.val)
        (card_sdiff_sub_eq_pred_add_one k.property S.property)
      rw [← Equiv.sum_comp e₁ (g := fun T₁ ↦
        ∑ T₂ : SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S.val),
          G (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
            (isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)) *
          (mk (BinaryTreeShape.symmBranch T₁.val T₂.val)
            (isPhylogeneticTree_symmBranch_sub
              (Finset.mem_powersetCard.mp S.property).1 T₁ T₂)).yuleProb)]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
      rw [← Equiv.sum_comp e₂ (g := fun T₂ ↦
        G (mk (BinaryTreeShape.symmBranch (e₁ T₁).val T₂.val)
          (isPhylogeneticTree_symmBranch_sub
            (Finset.mem_powersetCard.mp S.property).1 (e₁ T₁) T₂)) *
        (mk (BinaryTreeShape.symmBranch (e₁ T₁).val T₂.val)
          (isPhylogeneticTree_symmBranch_sub
            (Finset.mem_powersetCard.mp S.property).1 (e₁ T₁) T₂)).yuleProb)]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
      rw [yuleProb_symmBranch_sub k.property S.property (e₁ T₁) (e₂ T₂),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hG k.val k.property S.val S.property]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
      Nat.card_Icc, nsmul_eq_mul]
    have hsub : n + 2 + 1 - 1 = n + 2 := by omega
    rw [hsub]
    have hch : ((Nat.choose (n + 2) k.val : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    field_simp [hch]
  linarith

/-- The Yule distribution is a probability distribution: $\sum_{T \in \mathcal{P}_n} P_Y(T) = 1$. -/
theorem sum_yuleProb_eq_one (n : ℕ) : ∑ T : PhylogeneticTree n, T.yuleProb = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [Finset.univ_unique, Finset.sum_singleton, yuleProb_zero]
    | succ m =>
      have hsplit := sum_yuleProb_mul_split (n := m) (fun _ ↦ 1) (fun _ _ _ _ ↦ 1)
        (fun _ _ _ _ _ _ ↦ rfl)
      simp only [one_mul] at hsplit; rw [hsplit]
      have hterm : ∀ k ∈ (Finset.Icc 1 (m + 1)).attach,
          (∑ T₁ : PhylogeneticTree (k.val - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k.val),
            T₁.yuleProb * T₂.yuleProb) = 1 := fun k _ ↦ by
        have hk' := Finset.mem_Icc.mp k.property
        simp_rw [← Finset.mul_sum, ih (m +
            1 - k.val) (by omega), mul_one, ih (k.val - 1) (by omega)]
      have hcard : (Finset.Icc 1 (m + 1)).attach.card = m + 1 := by simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hne]

/-- Leaf-pair exchangeability: under the Yule distribution, the expected path distance between any
two distinct leaves $1 \le i < j \le n + 1$ equals that between leaves $1$ and $2$. -/
theorem sum_leafDist_yuleProb_eq (n : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n + 1) :
    ∑ T : PhylogeneticTree n, (T.leafDist i j : ℚ) * T.yuleProb =
      ∑ T : PhylogeneticTree n, (T.leafDist 1 2 : ℚ) * T.yuleProb := by
  let σ : Equiv.Perm ℕ := (Equiv.swap 2 j).trans (Equiv.swap 1 i)
  have hσ1 : σ 1 = i := by
    change Equiv.swap 1 i (Equiv.swap 2 j 1) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by omega : (1 : ℕ) ≠ 2) (by omega : (1 : ℕ) ≠ j),
      Equiv.swap_apply_left]
  have hσ2 : σ 2 = j := by
    change Equiv.swap 1 i (Equiv.swap 2 j 2) = j
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ 1) (by omega : j ≠ i)]
  have hσ_mem : ∀ x, σ x ∈ Finset.Icc 1 (n + 1) ↔ x ∈ Finset.Icc 1 (n + 1) := by
    intro x
    have h1 : Equiv.swap 2 j x ∈ Finset.Icc 1 (n + 1) ↔ x ∈ Finset.Icc 1 (n + 1) := by
      rcases eq_or_ne x 2 with rfl | h2'
      · simp only [Equiv.swap_apply_left, Finset.mem_Icc]; omega
      · rcases eq_or_ne x j with rfl | hj'
        · simp only [Equiv.swap_apply_right, Finset.mem_Icc]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h2' hj']
    have h2 : Equiv.swap 1 i (Equiv.swap 2 j x) ∈ Finset.Icc 1 (n + 1) ↔
        Equiv.swap 2 j x ∈ Finset.Icc 1 (n + 1) := by
      rcases eq_or_ne (Equiv.swap 2 j x) 1 with h1' | h1'
      · rw [h1', Equiv.swap_apply_left]; simp only [Finset.mem_Icc]; omega
      · rcases eq_or_ne (Equiv.swap 2 j x) i with hi' | hi'
        · rw [hi', Equiv.swap_apply_right]; simp only [Finset.mem_Icc]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1' hi']
    exact h2.trans h1
  let act (τ : Equiv.Perm ℕ) (hτ : ∀ x, τ x ∈ Finset.Icc 1 (n + 1) ↔ x ∈ Finset.Icc 1 (n + 1))
      (T : PhylogeneticTree n) : PhylogeneticTree n :=
    mk (T.val.mapLabels τ).canonicalize (by
      have hnodup := BinaryTreeShape.nodup_leafLabels_mapLabels τ.injective T.nodup_leafLabels
      have hnodup' :=
        ((BinaryTreeShape.sameNonplanarTree_canonicalize _).nodup_leafLabels_iff).mp hnodup
      refine ⟨BinaryTreeShape.isCanonical_canonicalize hnodup, ?_⟩
      rw [List.perm_ext_iff_of_nodup hnodup' List.nodup_range']
      intro y
      rw [(BinaryTreeShape.sameNonplanarTree_canonicalize _).leafLabels_perm.symm.mem_iff,
        BinaryTreeShape.leafLabels_mapLabels, List.mem_map, List.mem_range'_1]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        have hy' :=
          Finset.mem_Icc.mp ((hτ x).mpr (T.toFinset_leafLabels ▸ List.mem_toFinset.mpr hx))
        omega
      · have hy' := (hτ (τ.symm y)).mp (by simpa using Finset.mem_Icc.mpr ⟨hy.1, by omega⟩)
        exact ⟨τ.symm y, T.mem_leafLabels_iff.mpr (Finset.mem_Icc.mp hy'), by simp⟩)
  have hσ_symm_mem : ∀ x, σ.symm x ∈ Finset.Icc 1 (n + 1) ↔ x ∈ Finset.Icc 1 (n + 1) := fun x ↦ by
    simpa using (hσ_mem (σ.symm x)).symm
  let e : PhylogeneticTree n ≃ PhylogeneticTree n :=
    { toFun := act σ hσ_mem, invFun := act σ.symm hσ_symm_mem
      left_inv := fun T ↦ by
        ext
        have hd1 := BinaryTreeShape.nodup_leafLabels_mapLabels σ.injective T.nodup_leafLabels
        have hd1' :=
          ((BinaryTreeShape.sameNonplanarTree_canonicalize _).nodup_leafLabels_iff).mp hd1
        have hd2 := BinaryTreeShape.nodup_leafLabels_mapLabels σ.symm.injective hd1'
        have h1 := BinaryTreeShape.sameNonplanarTree_canonicalize
          ((T.val.mapLabels σ).canonicalize.mapLabels σ.symm)
        have h2 :=
          (BinaryTreeShape.sameNonplanarTree_canonicalize (T.val.mapLabels σ)).mapLabels σ.symm
        have h3 : (T.val.mapLabels σ).mapLabels σ.symm = T.val := by
          rw [← BinaryTreeShape.mapLabels_comp]; simp
        exact BinaryTreeShape.eq_of_sameNonplanarTree_of_isCanonical
          (h1.symm.trans
            (h2.symm.trans (by rw [h3]; exact BinaryTreeShape.SameNonplanarTree.refl _)))
          (BinaryTreeShape.isCanonical_canonicalize hd2) T.isCanonical
      right_inv := fun T ↦ by
        ext
        have hd1 := BinaryTreeShape.nodup_leafLabels_mapLabels σ.symm.injective T.nodup_leafLabels
        have hd1' :=
          ((BinaryTreeShape.sameNonplanarTree_canonicalize _).nodup_leafLabels_iff).mp hd1
        have hd2 := BinaryTreeShape.nodup_leafLabels_mapLabels σ.injective hd1'
        have h1 := BinaryTreeShape.sameNonplanarTree_canonicalize
          ((T.val.mapLabels σ.symm).canonicalize.mapLabels σ)
        have h2 :=
          (BinaryTreeShape.sameNonplanarTree_canonicalize (T.val.mapLabels σ.symm)).mapLabels σ
        have h3 : (T.val.mapLabels σ.symm).mapLabels σ = T.val := by
          rw [← BinaryTreeShape.mapLabels_comp]; simp
        exact BinaryTreeShape.eq_of_sameNonplanarTree_of_isCanonical
          (h1.symm.trans
            (h2.symm.trans (by rw [h3]; exact BinaryTreeShape.SameNonplanarTree.refl _)))
          (BinaryTreeShape.isCanonical_canonicalize hd2) T.isCanonical }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hyule : (e T).yuleProb = T.yuleProb := by
    have hval_e : (e T).val = (T.val.mapLabels σ).canonicalize := rfl
    rw [yuleProb_def, yuleProb_def, hval_e, BinaryTreeShape.yuleInternalProd_canonicalize,
      BinaryTreeShape.yuleInternalProd_mapLabels]
  have hnodup := BinaryTreeShape.nodup_leafLabels_mapLabels σ.injective T.nodup_leafLabels
  have h1m : σ 1 ∈ (T.val.mapLabels σ).leafLabels := by
    rw [BinaryTreeShape.leafLabels_mapLabels, List.mem_map]
    exact ⟨1, T.mem_leafLabels_iff.mpr ⟨by omega, by omega⟩, rfl⟩
  have h2m : σ 2 ∈ (T.val.mapLabels σ).leafLabels := by
    rw [BinaryTreeShape.leafLabels_mapLabels, List.mem_map]
    exact ⟨2, T.mem_leafLabels_iff.mpr ⟨by omega, by omega⟩, rfl⟩
  have hdist : (e T).leafDist i j = T.leafDist 1 2 := by
    rw [← hσ1, ← hσ2]
    change (T.val.mapLabels σ).canonicalize.leafDist (σ 1) (σ 2) = T.val.leafDist 1 2
    rw [BinaryTreeShape.leafDist_canonicalize hnodup h1m h2m,
      BinaryTreeShape.leafDist_mapLabels σ.injective]
  rw [hyule, hdist]

/-- Sackin imbalance index $S(T) = \sum_{i = 1}^{n + 1} \delta_T(i)$ of a phylogenetic tree. -/
@[expose] def sackinIndex {n : ℕ} (T : PhylogeneticTree n) : ℕ := T.val.sackinIndex

/-- Definitional unfolding of `PhylogeneticTree.sackinIndex`. -/
theorem sackinIndex_def {n : ℕ} (T : PhylogeneticTree n) : T.sackinIndex = T.val.sackinIndex := rfl

private theorem sum_yule_prod_left {m₁ m₂ : ℕ} (f : PhylogeneticTree m₁ → ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂, f T₁ * T₁.yuleProb * T₂.yuleProb =
      ∑ T₁ : PhylogeneticTree m₁, f T₁ * T₁.yuleProb := by
  simp_rw [← Finset.mul_sum, sum_yuleProb_eq_one, mul_one]

private theorem sum_yule_prod_right {m₁ m₂ : ℕ} (g : PhylogeneticTree m₂ → ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂, g T₂ * T₁.yuleProb * T₂.yuleProb =
      ∑ T₂ : PhylogeneticTree m₂, g T₂ * T₂.yuleProb := by
  have hswap : ∀ (T₁ : PhylogeneticTree m₁) (T₂ : PhylogeneticTree m₂),
      g T₂ * T₁.yuleProb * T₂.yuleProb = T₁.yuleProb * (g T₂ * T₂.yuleProb) := fun _ _ ↦ by ring
  simp_rw [hswap, ← Finset.mul_sum, ← Finset.sum_mul, sum_yuleProb_eq_one, one_mul]

private theorem sum_yule_prod_const {m₁ m₂ : ℕ} (c : ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂, c * T₁.yuleProb * T₂.yuleProb = c := by
  rw [sum_yule_prod_left, ← Finset.mul_sum, sum_yuleProb_eq_one, mul_one]

private theorem sum_Icc_symm_pair (N : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 N, (f k + f (N + 1 - k)) = 2 * ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ N + 1 - k)
    (fun _ hk ↦ by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ ha _ hb heq ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
    (fun y hy ↦ by
      have := Finset.mem_Icc.mp hy
      exact ⟨N + 1 - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_id_rat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℚ) = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private theorem sum_Icc_sq_rat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℚ) ^ 2 = (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private theorem sum_Icc_mul_harmonic (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℚ) * harmonic k =
      (N : ℚ) * ((N : ℚ) + 1) / 2 * harmonic N - (N : ℚ) * ((N : ℚ) - 1) / 4 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring

/-- Under the Yule distribution on $N = n + 1$ leaves, the expected Sackin index equals
$2 N (H_N - 1)$. -/
theorem expectedSackinIndex (n : ℕ) :
    ∑ T : PhylogeneticTree n, (T.sackinIndex : ℚ) * T.yuleProb =
      2 * ((n + 1 : ℚ)) * (harmonic (n + 1) - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Finset.univ_unique, Finset.sum_singleton, yuleProb_zero, sackinIndex_def,
        val_default_zero, BinaryTreeShape.sackinIndex_leaf]; norm_num
    | succ m =>
      rw [sum_yuleProb_mul_split (n := m) (fun T ↦ (T.sackinIndex : ℚ))
        (fun k _ T₁ T₂ ↦ (T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ) + ((m + 2 : ℚ)))
        (fun k hk S hS T₁ T₂ ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have hnodup := ((isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp hS).1
            (relabelToSub S (card_sub_eq_pred_add_one hk hS) T₁)
            (relabelToSub (Finset.Icc 1 (m + 2) \ S)
              (card_sdiff_sub_eq_pred_add_one hk hS) T₂)).2.nodup_iff.mpr List.nodup_range')
          rw [sackinIndex_def, val_mk, BinaryTreeShape.sackinIndex_symmBranch hnodup,
            sackinIndex_relabelToSub, sackinIndex_relabelToSub,
            numBranches_relabelToSub, numBranches_relabelToSub,
            ← sackinIndex_def, ← sackinIndex_def]
          have hkm : (k - 1) + (m + 1 - k) = m := by omega
          have hcast : ((k - 1 : ℕ) : ℚ) + ((m + 1 - k : ℕ) : ℚ) = (m : ℚ) := by
            exact_mod_cast hkm
          push_cast; linarith)]
      rw [Finset.sum_attach (Finset.Icc 1 (m + 1)) (fun k ↦
        ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
          ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ) + ((m + 2 : ℚ))) *
            T₁.yuleProb * T₂.yuleProb)]
      have hinner : ∀ k ∈ Finset.Icc 1 (m + 1),
          (∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
            ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ) + ((m + 2 : ℚ))) *
              T₁.yuleProb * T₂.yuleProb) =
          (2 * (k : ℚ) * (harmonic k - 1) +
            2 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1)) + ((m + 2 : ℚ)) := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hk1 : k - 1 + 1 = k := by omega
        have hk2 : m + 1 - k + 1 = m + 2 - k := by omega
        have hcast1 : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
        have hcast2 : ((m + 1 - k : ℕ) : ℚ) + 1 = ((m + 2 - k : ℕ) : ℚ) := by
          exact_mod_cast hk2
        have hsplit3 : ∀ (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (m + 1 - k)),
            ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ) + ((m + 2 : ℚ))) *
              T₁.yuleProb * T₂.yuleProb =
            (T₁.sackinIndex : ℚ) * T₁.yuleProb * T₂.yuleProb +
              (T₂.sackinIndex : ℚ) * T₁.yuleProb * T₂.yuleProb +
              ((m + 2 : ℚ)) * T₁.yuleProb * T₂.yuleProb := fun _ _ ↦ by ring
        simp_rw [hsplit3, Finset.sum_add_distrib]
        rw [sum_yule_prod_left, sum_yule_prod_right, sum_yule_prod_const]
        have hs1 : ∑ T₁ : PhylogeneticTree (k - 1), (T₁.sackinIndex : ℚ) * T₁.yuleProb =
            2 * (k : ℚ) * (harmonic k - 1) := by simpa [hk1, hcast1] using ih (k - 1) (by omega)
        have hs2 : ∑ T₂ : PhylogeneticTree (m + 1 - k), (T₂.sackinIndex : ℚ) * T₂.yuleProb =
            2 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1) := by
          simpa [hk2, hcast2] using ih (m + 1 - k) (by omega)
        rw [hs1, hs2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hsym : ∑ k ∈ Finset.Icc 1 (m + 1),
          (2 * (k : ℚ) * (harmonic k - 1) +
            2 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1)) =
          2 * ∑ k ∈ Finset.Icc 1 (m + 1), 2 * (k : ℚ) * (harmonic k - 1) := by
        simpa [show m + 1 + 1 = m + 2 by omega] using
          sum_Icc_symm_pair (m + 1) (fun k ↦ 2 * (k : ℚ) * (harmonic k - 1))
      have hcard : (Finset.Icc 1 (m + 1)).card = m + 1 := by simp
      have hconst : ∑ _k ∈ Finset.Icc 1 (m + 1), ((m + 2 : ℚ)) =
          ((m + 1 : ℚ)) * ((m + 2 : ℚ)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      have hhalf : ∑ k ∈ Finset.Icc 1 (m + 1), 2 * (k : ℚ) * (harmonic k - 1) =
          2 * ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * harmonic k -
            2 * ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsym, hconst, hhalf, sum_Icc_mul_harmonic, sum_Icc_id_rat,
        show m + 1 + 1 = (m + 1) + 1 by omega, harmonic_succ (m + 1)]
      have hne1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hne2 : ((m : ℚ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring

/-- Total pairwise path distance $D(T) = \sum_{1 \le i < j \le n + 1} d_T(i, j)$ of a
phylogenetic tree. -/
@[expose] def totalLeafDist {n : ℕ} (T : PhylogeneticTree n) : ℕ := T.val.totalLeafDist

/-- Definitional unfolding of `PhylogeneticTree.totalLeafDist`. -/
theorem totalLeafDist_def {n : ℕ} (T : PhylogeneticTree n) :
    T.totalLeafDist = T.val.totalLeafDist := rfl

/-- Under the Yule distribution on $N = n + 1$ leaves, the expected total pairwise path distance
equals $2 N (N + 1) H_N - 4 N^2$. -/
theorem expectedTotalLeafDist (n : ℕ) :
    ∑ T : PhylogeneticTree n, (T.totalLeafDist : ℚ) * T.yuleProb =
      2 * ((n + 1 : ℚ)) * ((n + 2 : ℚ)) * harmonic (n + 1) - 4 * ((n + 1 : ℚ)) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Finset.univ_unique, Finset.sum_singleton, yuleProb_zero, totalLeafDist_def,
        val_default_zero, BinaryTreeShape.totalLeafDist_leaf]; norm_num
    | succ m =>
      rw [sum_yuleProb_mul_split (n := m) (fun T ↦ (T.totalLeafDist : ℚ))
        (fun k _ T₁ T₂ ↦
          (T₁.totalLeafDist : ℚ) + (T₂.totalLeafDist : ℚ) +
            ((m + 2 - k : ℕ) : ℚ) * (T₁.sackinIndex : ℚ) +
            (k : ℚ) * (T₂.sackinIndex : ℚ) +
            2 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ))
        (fun k hk S hS T₁ T₂ ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have hsub1 : k - 1 + 1 = k := by omega
          have hsub2 : m + 1 - k + 1 = m + 2 - k := by omega
          have hnodup := ((isPhylogeneticTree_symmBranch_sub (Finset.mem_powersetCard.mp hS).1
            (relabelToSub S (card_sub_eq_pred_add_one hk hS) T₁)
            (relabelToSub (Finset.Icc 1 (m + 2) \ S)
              (card_sdiff_sub_eq_pred_add_one hk hS) T₂)).2.nodup_iff.mpr List.nodup_range')
          rw [totalLeafDist_def, val_mk, BinaryTreeShape.totalLeafDist_symmBranch hnodup,
            totalLeafDist_relabelToSub, totalLeafDist_relabelToSub,
            sackinIndex_relabelToSub, sackinIndex_relabelToSub,
            numBranches_relabelToSub, numBranches_relabelToSub,
            ← totalLeafDist_def, ← totalLeafDist_def,
            ← sackinIndex_def, ← sackinIndex_def, hsub1, hsub2]
          push_cast; ring)]
      rw [Finset.sum_attach (Finset.Icc 1 (m + 1)) (fun k ↦
        ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
          ((T₁.totalLeafDist : ℚ) + (T₂.totalLeafDist : ℚ) +
            ((m + 2 - k : ℕ) : ℚ) * (T₁.sackinIndex : ℚ) +
            (k : ℚ) * (T₂.sackinIndex : ℚ) +
            2 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)) * T₁.yuleProb * T₂.yuleProb)]
      let f : ℕ → ℚ := fun k ↦
        2 * (k : ℚ) * ((k : ℚ) + 1) * harmonic k - 4 * (k : ℚ) ^ 2 +
          ((m + 2 - k : ℕ) : ℚ) * (2 * (k : ℚ) * (harmonic k - 1)) +
          (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)
      have hinner : ∀ k ∈ Finset.Icc 1 (m + 1),
          (∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
            ((T₁.totalLeafDist : ℚ) + (T₂.totalLeafDist : ℚ) +
              ((m + 2 - k : ℕ) : ℚ) * (T₁.sackinIndex : ℚ) +
              (k : ℚ) * (T₂.sackinIndex : ℚ) +
              2 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)) * T₁.yuleProb * T₂.yuleProb) =
          f k + f (m + 2 - k) := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hk1 : k - 1 + 1 = k := by omega
        have hk2 : m + 1 - k + 1 = m + 2 - k := by omega
        have hcast1 : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
        have hcast1' : ((k - 1 : ℕ) : ℚ) + 2 = (k : ℚ) + 1 := by linarith
        have hcast2 : ((m + 1 - k : ℕ) : ℚ) + 1 = ((m + 2 - k : ℕ) : ℚ) := by
          exact_mod_cast hk2
        have hcast2' : ((m + 1 - k : ℕ) : ℚ) + 2 = ((m + 2 - k : ℕ) : ℚ) + 1 := by linarith
        have h3 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
            ((m + 2 - k : ℕ) : ℚ) * (T₁.sackinIndex : ℚ) * T₁.yuleProb * T₂.yuleProb =
            ((m + 2 - k : ℕ) : ℚ) * ∑ T₁ : PhylogeneticTree (k - 1),
              (T₁.sackinIndex : ℚ) * T₁.yuleProb := by
          simpa [mul_assoc, Finset.mul_sum] using sum_yule_prod_left
            (fun T₁ : PhylogeneticTree (k - 1) ↦ ((m + 2 - k : ℕ) : ℚ) * (T₁.sackinIndex : ℚ))
        have h4 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
            (k : ℚ) * (T₂.sackinIndex : ℚ) * T₁.yuleProb * T₂.yuleProb =
            (k : ℚ) * ∑ T₂ : PhylogeneticTree (m + 1 - k),
              (T₂.sackinIndex : ℚ) * T₂.yuleProb := by
          simpa [mul_assoc, Finset.mul_sum] using sum_yule_prod_right
            (fun T₂ : PhylogeneticTree (m + 1 - k) ↦ (k : ℚ) * (T₂.sackinIndex : ℚ))
        have h5 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
            2 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ) * T₁.yuleProb * T₂.yuleProb =
            2 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ) := sum_yule_prod_const _
        simp only [add_mul, Finset.sum_add_distrib, sum_yule_prod_left, sum_yule_prod_right,
          h3, h4, h5]
        have hd1 : ∑ T₁ : PhylogeneticTree (k - 1), (T₁.totalLeafDist : ℚ) * T₁.yuleProb =
            2 * (k : ℚ) * ((k : ℚ) + 1) * harmonic k - 4 * (k : ℚ) ^ 2 := by
          simpa [hk1, hcast1, hcast1'] using ih (k - 1) (by omega)
        have hd2 : ∑ T₂ : PhylogeneticTree (m + 1 - k), (T₂.totalLeafDist : ℚ) * T₂.yuleProb =
            2 * ((m + 2 - k : ℕ) : ℚ) * (((m + 2 - k : ℕ) : ℚ) + 1) * harmonic (m + 2 - k) -
              4 * ((m + 2 - k : ℕ) : ℚ) ^ 2 := by
          simpa [hk2, hcast2, hcast2'] using ih (m + 1 - k) (by omega)
        have hs1 : ∑ T₁ : PhylogeneticTree (k - 1), (T₁.sackinIndex : ℚ) * T₁.yuleProb =
            2 * (k : ℚ) * (harmonic k - 1) := by
          simpa [hk1, hcast1] using expectedSackinIndex (k - 1)
        have hs2 : ∑ T₂ : PhylogeneticTree (m + 1 - k), (T₂.sackinIndex : ℚ) * T₂.yuleProb =
            2 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1) := by
          simpa [hk2, hcast2] using expectedSackinIndex (m + 1 - k)
        rw [hd1, hd2, hs1, hs2]
        have hsub_idem : m + 2 - (m + 2 - k) = k := by omega
        simp only [f, hsub_idem]; ring
      rw [Finset.sum_congr rfl hinner]
      have hsym : ∑ k ∈ Finset.Icc 1 (m + 1), (f k + f (m + 2 - k)) =
          2 * ∑ k ∈ Finset.Icc 1 (m + 1), f k := by
        simpa [show m + 1 + 1 = m + 2 by omega] using sum_Icc_symm_pair (m + 1) f
      have hhalf : ∑ k ∈ Finset.Icc 1 (m + 1), f k =
          2 * ((m : ℚ) + 3) * (∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * harmonic k) -
            3 * (∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) ^ 2) -
            ((m : ℚ) + 2) * (∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ)) := by
        simp only [f, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.mp hk
        have hcast : ((m + 2 - k : ℕ) : ℚ) = (m : ℚ) + 2 - (k : ℚ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]; ring
      rw [hsym, hhalf, sum_Icc_mul_harmonic, sum_Icc_sq_rat, sum_Icc_id_rat,
        show m + 1 + 1 = (m + 1) + 1 by omega, harmonic_succ (m + 1)]
      have hne1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hne2 : ((m : ℚ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring

end PhylogeneticTree
