module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodBalanced.Families
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.SimpleGraph.AdditiveColoring
public import PaperLib.Combinatorics.SimpleGraph.DistanceMagic
public import PaperLib.Combinatorics.SimpleGraph.LexProduct
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Local Distance Antimagic Labelings and Chromatic Number

Reusable theory of local distance antimagic vertex labelings and the local distance antimagic
chromatic number $\chi_{\mathrm{ld}}(G)$ on canonical Mathlib `SimpleGraph` carriers, reusing
open-neighborhood sums `SimpleGraph.neighborSum` and proper neighbor-sum predicates
`SimpleGraph.IsProperNeighborSum` from `PaperLib.Combinatorics.SimpleGraph.AdditiveColoring`.

## Main declarations

- **Local distance weight sets**: `SimpleGraph.localDistanceWeightSet`,
  `SimpleGraph.localDistanceWeightSet_def`, `SimpleGraph.mem_localDistanceWeightSet_iff`,
  `SimpleGraph.localDistanceWeightSet_congr_decidable`,
  `SimpleGraph.ncard_localDistanceWeightSet_le_card`,
  `SimpleGraph.Iso.localDistanceWeightSet_comp`.
- **Local distance antimagic labelings and graphs**:
  `SimpleGraph.IsLocalDistanceAntimagicLabeling`,
  `SimpleGraph.isLocalDistanceAntimagicLabeling_def`,
  `SimpleGraph.isLocalDistanceAntimagicLabeling_iff`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.bijOn`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.one_le`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.pos`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.le_card`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.injective`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.surjOn`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.exists_eq_of_mem_Icc`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.isProperNeighborSum`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.neighborSum_ne`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.two_mul_sum_eq`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.toColoring`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.toColoring_apply`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.colorable_ncard`,
  `SimpleGraph.isLocalDistanceAntimagicLabeling_congr_decidable`,
  `SimpleGraph.Iso.isLocalDistanceAntimagicLabeling_iff`,
  `SimpleGraph.isLocalDistanceAntimagicLabeling_bot_iff`,
  `SimpleGraph.isLocalDistanceAntimagicLabeling_top_iff`,
  `SimpleGraph.neighborSum_ne_of_card_symmDiff_mem`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.neighborSum_ne_of_card_symmDiff_mem`,
  `SimpleGraph.IsLocalDistanceAntimagic`, `SimpleGraph.isLocalDistanceAntimagic_def`,
  `SimpleGraph.isLocalDistanceAntimagic_iff`,
  `SimpleGraph.IsLocalDistanceAntimagicLabeling.isLocalDistanceAntimagic`,
  `SimpleGraph.isLocalDistanceAntimagic_of_isEmpty`,
  `SimpleGraph.isLocalDistanceAntimagic_of_subsingleton`,
  `SimpleGraph.isLocalDistanceAntimagic_bot`, `SimpleGraph.isLocalDistanceAntimagic_top`,
  `SimpleGraph.Iso.isLocalDistanceAntimagic_iff`.
- **Local distance antimagic chromatic number $\chi_{\mathrm{ld}}(G)$**:
  `SimpleGraph.localDistanceAntimagicChromaticNumber`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_def`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_le_of_labeling`,
  `SimpleGraph.le_localDistanceAntimagicChromaticNumber_iff`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_eq_top_iff`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_lt_top_iff`,
  `SimpleGraph.IsLocalDistanceAntimagic.exists_labeling_ncard_eq`,
  `SimpleGraph.IsLocalDistanceAntimagic.localDistanceAntimagicChromaticNumber_le_card`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_eq_zero_iff`,
  `SimpleGraph.one_le_localDistanceAntimagicChromaticNumber`,
  `SimpleGraph.chromaticNumber_le_localDistanceAntimagicChromaticNumber`,
  `SimpleGraph.Iso.localDistanceAntimagicChromaticNumber_eq`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_bot_of_nonempty`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_top`.
- **Join and lexicographic product bridges**: `SimpleGraph.neighborSum_join_inl`,
  `SimpleGraph.neighborSum_join_inr`, `SimpleGraph.neighborSum_lexProd`,
  `SimpleGraph.neighborSum_lexProd_bot`, `SimpleGraph.Colorable.lexProd_bot`,
  `SimpleGraph.chromaticNumber_lexProd_bot`.
- **Lower bounds and classic families**:
  `SimpleGraph.IsTree.ncard_supportVertex_add_one_le_localDistanceAntimagicChromaticNumber`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_completeMultipartiteGraphFin`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_friendshipGraph`,
  `SimpleGraph.localDistanceAntimagicChromaticNumber_bistar`.
- **Concrete `[Nontrivial]` witnesses**: positive, optimal, separation, negative, and complete
  graph witnesses on `pathGraph 3`, `pathGraph 4`, and `⊤ : SimpleGraph (Fin 3)`.

## References

* Maurice Genevieva Almeida, Tarkeshwar Singh, *Some Results on Local Distance Antimagic
  Chromatic Number of Graphs*, arXiv:2410.19674 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph (bistar bistarCommIso bistar_adj_inl bistar_adj_leafLeft_inl
  bistar_adj_leafRight_inl neighborFinset_bistar_center_false neighborFinset_bistar_center_true
  neighborFinset_bistar_leaf_left neighborFinset_bistar_leaf_right)

/-! ### 1. Local Distance Weight Sets -/

section WeightSet

variable {V W : Type*}

/-- The set of realized open-neighborhood sums `G.neighborSum f v` across all vertices
`v : V` of a finite simple graph `G` under a vertex labeling `f : V → ℕ`. -/
def localDistanceWeightSet (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : V → ℕ) : Set ℕ :=
  Set.range (G.neighborSum f)

/-- Definitional expansion of `SimpleGraph.localDistanceWeightSet`. -/
lemma localDistanceWeightSet_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : V → ℕ) :
    G.localDistanceWeightSet f = Set.range (G.neighborSum f) := by rfl

@[simp, grind =]
lemma mem_localDistanceWeightSet_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {f : V → ℕ} {c : ℕ} :
    c ∈ G.localDistanceWeightSet f ↔ ∃ v : V, G.neighborSum f v = c := Iff.rfl

/-- `SimpleGraph.localDistanceWeightSet` is independent of the `DecidableRel G.Adj`
instance. -/
theorem localDistanceWeightSet_congr_decidable (G : SimpleGraph V) [Fintype V] (f : V → ℕ)
    (d₁ d₂ : DecidableRel G.Adj) :
    @localDistanceWeightSet V G _ d₁ f = @localDistanceWeightSet V G _ d₂ f := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma localDistanceWeightSet_congr_inst (G : SimpleGraph V) (f : V → ℕ)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @localDistanceWeightSet V G f₁ d₁ f = @localDistanceWeightSet V G f₂ d₂ f := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- The number of distinct realized open-neighborhood sums is at most `Fintype.card V`. -/
theorem ncard_localDistanceWeightSet_le_card (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (f : V → ℕ) :
    (G.localDistanceWeightSet f).ncard ≤ Fintype.card V := by
  rw [localDistanceWeightSet_def, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Graph isomorphisms preserve the realized local distance weight set under pullback. -/
theorem Iso.localDistanceWeightSet_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (f : W → ℕ) :
    G.localDistanceWeightSet (f ∘ e) = H.localDistanceWeightSet f := by
  ext c
  simp only [mem_localDistanceWeightSet_iff, e.neighborSum_comp]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa using hw⟩⟩

end WeightSet

/-! ### 2. Local Distance Antimagic Labelings and Graphs -/

section LocalDistanceAntimagicDefs

variable {V W : Type*}

/-- A vertex labeling `f : V → ℕ` is a **local distance antimagic labeling** of a finite
simple graph `G` if `f` bijects `V` onto `{1, ..., |V|}` and every pair of adjacent vertices
has distinct open-neighborhood sums `G.neighborSum f`. -/
def IsLocalDistanceAntimagicLabeling (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (f : V → ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧ G.IsProperNeighborSum f

/-- Definitional expansion of `SimpleGraph.IsLocalDistanceAntimagicLabeling`. -/
lemma isLocalDistanceAntimagicLabeling_def (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (f : V → ℕ) :
    G.IsLocalDistanceAntimagicLabeling f =
      (Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧ G.IsProperNeighborSum f) := by rfl

@[simp, grind =]
lemma isLocalDistanceAntimagicLabeling_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} :
    G.IsLocalDistanceAntimagicLabeling f ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧ G.IsProperNeighborSum f := Iff.rfl

/-- Bijectivity projection from a local distance antimagic labeling. -/
lemma IsLocalDistanceAntimagicLabeling.bijOn {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := hf.1

/-- Every vertex label in a local distance antimagic labeling is at least `1`. -/
lemma IsLocalDistanceAntimagicLabeling.one_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) (v : V) :
    1 ≤ f v :=
  (hf.1.mapsTo (Set.mem_univ v)).1

/-- Every vertex label in a local distance antimagic labeling is strictly positive. -/
lemma IsLocalDistanceAntimagicLabeling.pos {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) (v : V) :
    0 < f v :=
  hf.one_le v

/-- Every vertex label in a local distance antimagic labeling is at most `Fintype.card V`. -/
lemma IsLocalDistanceAntimagicLabeling.le_card {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) (v : V) :
    f v ≤ Fintype.card V :=
  (hf.1.mapsTo (Set.mem_univ v)).2

/-- A local distance antimagic labeling is injective on vertices. -/
lemma IsLocalDistanceAntimagicLabeling.injective {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    Function.Injective f :=
  Set.injOn_univ.mp hf.1.injOn

/-- A local distance antimagic labeling maps `Set.univ` surjectively onto
`Set.Icc 1 (Fintype.card V)`. -/
lemma IsLocalDistanceAntimagicLabeling.surjOn {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    Set.SurjOn f Set.univ (Set.Icc 1 (Fintype.card V)) :=
  hf.1.surjOn

/-- Every integer `c` in `[1, Fintype.card V]` is attained by a local distance antimagic
labeling. -/
lemma IsLocalDistanceAntimagicLabeling.exists_eq_of_mem_Icc {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) {c : ℕ}
    (hc : c ∈ Set.Icc 1 (Fintype.card V)) : ∃ v : V, f v = c := by
  obtain ⟨v, _, hv⟩ := hf.surjOn hc
  exact ⟨v, hv⟩

/-- Proper neighbor-sum projection from a local distance antimagic labeling. -/
lemma IsLocalDistanceAntimagicLabeling.isProperNeighborSum {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    G.IsProperNeighborSum f := hf.2

/-- Adjacent vertices receive distinct open-neighborhood sums under a local distance antimagic
labeling. -/
lemma IsLocalDistanceAntimagicLabeling.neighborSum_ne {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) {u v : V}
    (huv : G.Adj u v) : G.neighborSum f u ≠ G.neighborSum f v :=
  hf.2 huv

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ih]
    ring

/-- Twice the sum of all vertex labels in a local distance antimagic labeling equals
`|V| * (|V| + 1)`. -/
theorem IsLocalDistanceAntimagicLabeling.two_mul_sum_eq {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    2 * ∑ v : V, f v = Fintype.card V * (Fintype.card V + 1) := by
  have hsum : ∑ v : V, f v = ∑ i ∈ Finset.Icc 1 (Fintype.card V), i := by
    refine Finset.sum_bij (fun v _ ↦ f v)
      (fun v _ ↦ Finset.mem_Icc.mpr ⟨hf.one_le v, hf.le_card v⟩)
      (fun _ _ _ _ h ↦ hf.injective h)
      (fun c hc ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨v, hv⟩ := hf.exists_eq_of_mem_Icc (Finset.mem_Icc.mp hc)
    exact ⟨v, Finset.mem_univ v, hv⟩
  rw [hsum, two_mul_sum_Icc_one]

/-- The proper vertex coloring of `G` with palette `G.localDistanceWeightSet f` induced by a
local distance antimagic labeling `f`. -/
def IsLocalDistanceAntimagicLabeling.toColoring {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    G.Coloring (G.localDistanceWeightSet f) :=
  Coloring.mk (fun v ↦ ⟨G.neighborSum f v, mem_localDistanceWeightSet_iff.mpr ⟨v, rfl⟩⟩)
    fun huv h ↦ hf.neighborSum_ne huv (congrArg Subtype.val h)

@[simp]
lemma IsLocalDistanceAntimagicLabeling.toColoring_apply {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) (v : V) :
    (hf.toColoring v).val = G.neighborSum f v := by rfl

/-- Any local distance antimagic labeling `f` witnesses `(G.localDistanceWeightSet f).ncard`-
colorability of `G`. -/
theorem IsLocalDistanceAntimagicLabeling.colorable_ncard {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    G.Colorable (G.localDistanceWeightSet f).ncard := by
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  have : Finite (G.localDistanceWeightSet f) := hfin.to_subtype
  let e : (G.localDistanceWeightSet f) ≃ Fin (G.localDistanceWeightSet f).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  exact ⟨Coloring.mk (fun v ↦ e (hf.toColoring v)) fun huv h ↦
    hf.neighborSum_ne huv (congrArg Subtype.val (e.injective h))⟩

/-- `SimpleGraph.IsLocalDistanceAntimagicLabeling` is independent of the `DecidableRel G.Adj`
instance. -/
theorem isLocalDistanceAntimagicLabeling_congr_decidable (G : SimpleGraph V) [Fintype V]
    (f : V → ℕ) (d₁ d₂ : DecidableRel G.Adj) :
    @IsLocalDistanceAntimagicLabeling V G _ d₁ f ↔
      @IsLocalDistanceAntimagicLabeling V G _ d₂ f := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma isLocalDistanceAntimagicLabeling_congr_inst (G : SimpleGraph V) (f : V → ℕ)
    (f₁ f₂ : Fintype V) (d₁ d₂ : DecidableRel G.Adj) :
    @IsLocalDistanceAntimagicLabeling V G f₁ d₁ f ↔
      @IsLocalDistanceAntimagicLabeling V G f₂ d₂ f := by
  cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsLocalDistanceAntimagicLabeling`. -/
theorem Iso.isLocalDistanceAntimagicLabeling_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (f : W → ℕ) :
    G.IsLocalDistanceAntimagicLabeling (f ∘ e) ↔ H.IsLocalDistanceAntimagicLabeling f := by
  rw [SimpleGraph.isLocalDistanceAntimagicLabeling_iff,
    SimpleGraph.isLocalDistanceAntimagicLabeling_iff,
    Fintype.card_congr e.toEquiv, e.isProperNeighborSum_iff]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ h.comp e.toEquiv.bijective.bijOn_univ⟩
  have h' := h.comp e.toEquiv.symm.bijective.bijOn_univ
  rwa [show (f ∘ e) ∘ e.toEquiv.symm = f from
    funext fun w ↦ congrArg f (e.apply_symm_apply w)] at h'

/-- On the edgeless graph `⊥`, a vertex labeling is local distance antimagic if and only if it
bijects `V` onto `{1, ..., Fintype.card V}`. -/
theorem isLocalDistanceAntimagicLabeling_bot_iff [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] {f : V → ℕ} :
    (⊥ : SimpleGraph V).IsLocalDistanceAntimagicLabeling f ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  rw [isLocalDistanceAntimagicLabeling_iff]
  exact and_iff_left (isProperNeighborSum_bot f)

/-- On the complete graph `⊤`, a vertex labeling is local distance antimagic if and only if it
bijects `V` onto `{1, ..., Fintype.card V}`. -/
theorem isLocalDistanceAntimagicLabeling_top_iff [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {f : V → ℕ} :
    (⊤ : SimpleGraph V).IsLocalDistanceAntimagicLabeling f ↔
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  rw [isLocalDistanceAntimagicLabeling_iff, isProperNeighborSum_top_iff_injective]
  exact and_iff_left_of_imp fun hbij ↦ Set.injOn_univ.mp hbij.injOn

private lemma neighborSum_eq_iff_sdiff_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (f : V → ℕ) (u v : V) :
    G.neighborSum f u = G.neighborSum f v ↔
      ∑ w ∈ G.neighborFinset u \ G.neighborFinset v, f w =
        ∑ w ∈ G.neighborFinset v \ G.neighborFinset u, f w := by
  have hu : G.neighborSum f u =
      ∑ w ∈ G.neighborFinset u \ G.neighborFinset v, f w +
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, f w := by
    rw [neighborSum_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hv : G.neighborSum f v =
      ∑ w ∈ G.neighborFinset v \ G.neighborFinset u, f w +
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, f w := by
    rw [neighborSum_def, Finset.inter_comm (G.neighborFinset u),
      ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hu, hv]; exact add_left_inj _

private lemma false_of_sum_eq_of_pos_of_zero {A B : Finset V} {f : V → ℕ}
    (hpos : ∀ v : V, 1 ≤ f v) (hsum : ∑ w ∈ A, f w = ∑ w ∈ B, f w)
    (hA : 0 < A.card) (hB : B.card = 0) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hA
  rw [Finset.card_eq_zero.mp hB, Finset.sum_empty] at hsum
  have hle : f a ≤ ∑ w ∈ A, f w := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
  have ha1 := hpos a
  omega

private lemma false_of_sum_sdiff_eq_of_card_add {A B : Finset V} {f : V → ℕ}
    (hdisj : Disjoint A B) (hinj : Function.Injective f) (hpos : ∀ v : V, 1 ≤ f v)
    (hsum : ∑ w ∈ A, f w = ∑ w ∈ B, f w) (hcard : A.card + B.card = 1 ∨ A.card + B.card = 2) :
    False := by
  by_cases hB0 : B.card = 0
  · exact false_of_sum_eq_of_pos_of_zero hpos hsum (by omega) hB0
  · by_cases hA0 : A.card = 0
    · exact false_of_sum_eq_of_pos_of_zero hpos hsum.symm (by omega) hA0
    · have hA1 : A.card = 1 := by omega
      have hB1 : B.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB1
      rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton] at hsum
      have hab : a = b := hinj hsum
      have haA : a ∈ A := ha ▸ Finset.mem_singleton_self a
      have haB : a ∈ B := hab ▸ hb ▸ Finset.mem_singleton_self b
      exact Finset.disjoint_left.mp hdisj haA haB

/-- **Handa--Godbole--Premalatha--Arumugam symmetric-difference separation**: for any injective
positive vertex labeling `f : V → ℕ`, if the symmetric difference of the open neighborhoods of
`u` and `v` has cardinality `1` or `2`, then `G.neighborSum f u ≠ G.neighborSum f v`. -/
theorem neighborSum_ne_of_card_symmDiff_mem {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {f : V → ℕ} (hinj : Function.Injective f) (hpos : ∀ w, 1 ≤ f w)
    {u v : V}
    (hcard : (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card = 1 ∨
      (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card = 2) :
    G.neighborSum f u ≠ G.neighborSum f v := by
  intro heq
  have hsum := (neighborSum_eq_iff_sdiff_eq f u v).mp heq
  have hsd : (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card =
      (G.neighborFinset u \ G.neighborFinset v).card +
        (G.neighborFinset v \ G.neighborFinset u).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [hsd] at hcard
  exact false_of_sum_sdiff_eq_of_card_add disjoint_sdiff_sdiff hinj hpos hsum hcard

/-- Under any local distance antimagic labeling `f`, two vertices whose open neighborhoods have
symmetric difference of cardinality `1` or `2` receive distinct weights. -/
theorem IsLocalDistanceAntimagicLabeling.neighborSum_ne_of_card_symmDiff_mem {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {f : V → ℕ}
    (hf : G.IsLocalDistanceAntimagicLabeling f) {u v : V}
    (hcard : (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card = 1 ∨
      (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card = 2) :
    G.neighborSum f u ≠ G.neighborSum f v :=
  SimpleGraph.neighborSum_ne_of_card_symmDiff_mem hf.injective hf.one_le hcard

/-- A finite simple graph `G` is **local distance antimagic** if it admits a local distance
antimagic labeling (independent of `Fintype` and `DecidableRel` instances). -/
def IsLocalDistanceAntimagic (G : SimpleGraph V) [Finite V] : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f

/-- Definitional expansion of `SimpleGraph.IsLocalDistanceAntimagic`. -/
lemma isLocalDistanceAntimagic_def (G : SimpleGraph V) [Finite V] :
    G.IsLocalDistanceAntimagic = (let _ : Fintype V := Fintype.ofFinite V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∃ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f) := by rfl

/-- Characterization of `SimpleGraph.IsLocalDistanceAntimagic` with respect to any `Fintype V`
and `DecidableRel G.Adj`. -/
theorem isLocalDistanceAntimagic_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.IsLocalDistanceAntimagic ↔ ∃ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f := by
  rw [isLocalDistanceAntimagic_def]
  exact exists_congr fun f ↦ isLocalDistanceAntimagicLabeling_congr_inst G f _ _ _ _

/-- Any local distance antimagic labeling of `G` witnesses that `G` is local distance
antimagic. -/
theorem IsLocalDistanceAntimagicLabeling.isLocalDistanceAntimagic {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {f : V → ℕ}
    (hf : G.IsLocalDistanceAntimagicLabeling f) : G.IsLocalDistanceAntimagic :=
  isLocalDistanceAntimagic_iff.mpr ⟨f, hf⟩

private lemma bijOn_Icc_of_injective {V : Type*} [Fintype V] {f : V → ℕ}
    (hbnd : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ hbnd v, hinj.injOn, fun c hc ↦ ?_⟩
  have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hbnd v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]
      omega
  have hmem : c ∈ Finset.univ.image f := himg ▸ Finset.mem_Icc.mpr hc
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Set.mem_univ v, hv⟩

/-- Every simple graph on an empty vertex type is vacuously local distance antimagic. -/
theorem isLocalDistanceAntimagic_of_isEmpty (G : SimpleGraph V) [Finite V] [IsEmpty V] :
    G.IsLocalDistanceAntimagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  refine isLocalDistanceAntimagic_iff.mpr
    ⟨isEmptyElim, ⟨?_, fun u ↦ isEmptyElim u⟩⟩
  rw [Fintype.card_eq_zero]
  exact ⟨fun v _ ↦ isEmptyElim v, fun u _ ↦ isEmptyElim u, fun x hx ↦ by simp at hx⟩

/-- Every simple graph on a subsingleton finite vertex type is local distance antimagic. -/
theorem isLocalDistanceAntimagic_of_subsingleton (G : SimpleGraph V) [Finite V]
    [Subsingleton V] : G.IsLocalDistanceAntimagic := by
  by_cases hV : IsEmpty V
  · exact isLocalDistanceAntimagic_of_isEmpty G
  · have hne : Nonempty V := not_isEmpty_iff.mp hV
    let _ : Fintype V := Fintype.ofFinite V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    refine isLocalDistanceAntimagic_iff.mpr ⟨fun _ ↦ 1,
      ⟨bijOn_Icc_of_injective (fun _ ↦ ⟨le_rfl, Fintype.card_pos⟩)
        (fun _ _ _ ↦ Subsingleton.elim _ _), fun u v huv ↦ ?_⟩⟩
    exact absurd (Subsingleton.elim u v) (G.ne_of_adj huv)

private lemma bijOn_equivFin_add_one (V : Type*) [Fintype V] :
    Set.BijOn (fun v : V ↦ (Fintype.equivFin V v).val + 1) Set.univ
      (Set.Icc 1 (Fintype.card V)) :=
  bijOn_Icc_of_injective (fun v ↦ ⟨by omega, (Fintype.equivFin V v).isLt⟩)
    fun u v huv ↦ (Fintype.equivFin V).injective (Fin.ext (by omega))

/-- Every finite edgeless graph `⊥` is local distance antimagic. -/
theorem isLocalDistanceAntimagic_bot [Finite V] :
    (⊥ : SimpleGraph V).IsLocalDistanceAntimagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  exact isLocalDistanceAntimagic_iff.mpr
    ⟨fun v ↦ (Fintype.equivFin V v).val + 1,
      isLocalDistanceAntimagicLabeling_bot_iff.mpr (bijOn_equivFin_add_one V)⟩

/-- Every finite complete graph `⊤` is local distance antimagic. -/
theorem isLocalDistanceAntimagic_top [Finite V] :
    (⊤ : SimpleGraph V).IsLocalDistanceAntimagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊤ : SimpleGraph V).Adj := Classical.decRel _
  exact isLocalDistanceAntimagic_iff.mpr
    ⟨fun v ↦ (Fintype.equivFin V v).val + 1,
      isLocalDistanceAntimagicLabeling_top_iff.mpr (bijOn_equivFin_add_one V)⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsLocalDistanceAntimagic`. -/
theorem Iso.isLocalDistanceAntimagic_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) :
    G.IsLocalDistanceAntimagic ↔ H.IsLocalDistanceAntimagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [G.isLocalDistanceAntimagic_iff, H.isLocalDistanceAntimagic_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, (e.isLocalDistanceAntimagicLabeling_iff (f ∘ e.symm)).mp ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, (e.isLocalDistanceAntimagicLabeling_iff f).mpr hf⟩⟩
  convert hf using 1; ext v; simp

end LocalDistanceAntimagicDefs

/-! ### 3. Local Distance Antimagic Chromatic Number $\chi_{ld}(G)$ -/

section ChromaticNumber

variable {V W : Type*}

/-- The **local distance antimagic chromatic number** $\chi_{\mathrm{ld}}(G) \in
\mathbb{N} \cup \{\infty\}$ of a finite simple graph `G`: the infimum of
`(G.localDistanceWeightSet f).ncard` over all local distance antimagic labelings `f` of `G`,
equal to `⊤` if `G` admits no local distance antimagic labeling. -/
noncomputable def localDistanceAntimagicChromaticNumber (G : SimpleGraph V) [Finite V] : ℕ∞ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ⨅ f : {f : V → ℕ // G.IsLocalDistanceAntimagicLabeling f},
    ((G.localDistanceWeightSet f.val).ncard : ℕ∞)

/-- Definitional expansion of `SimpleGraph.localDistanceAntimagicChromaticNumber`. -/
lemma localDistanceAntimagicChromaticNumber_def (G : SimpleGraph V) [Finite V] :
    G.localDistanceAntimagicChromaticNumber =
      (let _ : Fintype V := Fintype.ofFinite V
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        ⨅ f : {f : V → ℕ // G.IsLocalDistanceAntimagicLabeling f},
          ((G.localDistanceWeightSet f.val).ncard : ℕ∞)) := by rfl

/-- Any local distance antimagic labeling `f` gives an upper bound on
`G.localDistanceAntimagicChromaticNumber`. -/
theorem localDistanceAntimagicChromaticNumber_le_of_labeling {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) :
    G.localDistanceAntimagicChromaticNumber ≤ ((G.localDistanceWeightSet f).ncard : ℕ∞) := by
  rw [localDistanceAntimagicChromaticNumber_def]
  have hf' : @IsLocalDistanceAntimagicLabeling V G (Fintype.ofFinite V)
      (Classical.decRel G.Adj) f :=
    (isLocalDistanceAntimagicLabeling_congr_inst G f _ _ _ _).mp hf
  have hle := iInf_le (fun g : {g : V → ℕ // @IsLocalDistanceAntimagicLabeling V G
      (Fintype.ofFinite V) (Classical.decRel G.Adj) g} ↦
    ((@localDistanceWeightSet V G (Fintype.ofFinite V) (Classical.decRel G.Adj)
      g.val).ncard : ℕ∞)) ⟨f, hf'⟩
  simpa only [localDistanceWeightSet_congr_inst G f (Fintype.ofFinite V) _
    (Classical.decRel G.Adj) _] using hle

/-- Lower-bound characterization of `G.localDistanceAntimagicChromaticNumber`. -/
theorem le_localDistanceAntimagicChromaticNumber_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ∞} :
    k ≤ G.localDistanceAntimagicChromaticNumber ↔
      ∀ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f →
        k ≤ ((G.localDistanceWeightSet f).ncard : ℕ∞) := by
  rw [localDistanceAntimagicChromaticNumber_def, le_iInf_iff]
  constructor
  · intro h f hf
    have hf' : @IsLocalDistanceAntimagicLabeling V G (Fintype.ofFinite V)
        (Classical.decRel G.Adj) f :=
      (isLocalDistanceAntimagicLabeling_congr_inst G f _ _ _ _).mp hf
    have h' := h ⟨f, hf'⟩
    simpa only [localDistanceWeightSet_congr_inst G f (Fintype.ofFinite V) _
      (Classical.decRel G.Adj) _] using h'
  · rintro h ⟨f, hf'⟩
    have hf : G.IsLocalDistanceAntimagicLabeling f :=
      (isLocalDistanceAntimagicLabeling_congr_inst G f _ _ _ _).mpr hf'
    simpa only [localDistanceWeightSet_congr_inst G f (Fintype.ofFinite V) _
      (Classical.decRel G.Adj) _] using h f hf

/-- `G.localDistanceAntimagicChromaticNumber = ⊤` if and only if `G` is not local distance
antimagic. -/
theorem localDistanceAntimagicChromaticNumber_eq_top_iff (G : SimpleGraph V) [Finite V] :
    G.localDistanceAntimagicChromaticNumber = ⊤ ↔ ¬ G.IsLocalDistanceAntimagic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [G.isLocalDistanceAntimagic_iff]
  refine ⟨fun h ⟨f, hf⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := localDistanceAntimagicChromaticNumber_le_of_labeling hf
    rw [h] at hle
    exact not_lt.mpr hle (ENat.natCast_lt_top _)
  · rw [eq_top_iff, le_localDistanceAntimagicChromaticNumber_iff]
    exact fun f hf ↦ absurd ⟨f, hf⟩ h

/-- `G.localDistanceAntimagicChromaticNumber < ⊤` if and only if `G` is local distance
antimagic. -/
theorem localDistanceAntimagicChromaticNumber_lt_top_iff (G : SimpleGraph V) [Finite V] :
    G.localDistanceAntimagicChromaticNumber < ⊤ ↔ G.IsLocalDistanceAntimagic := by
  rw [lt_top_iff_ne_top, ne_eq, localDistanceAntimagicChromaticNumber_eq_top_iff, not_not]

/-- Every finite local distance antimagic graph admits an optimal local distance antimagic
labeling attaining `G.localDistanceAntimagicChromaticNumber`. -/
theorem IsLocalDistanceAntimagic.exists_labeling_ncard_eq {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : G.IsLocalDistanceAntimagic) :
    ∃ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f ∧
      ((G.localDistanceWeightSet f).ncard : ℕ∞) = G.localDistanceAntimagicChromaticNumber := by
  let S : Set ℕ := {n | ∃ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f ∧
    (G.localDistanceWeightSet f).ncard = n}
  have hne : S.Nonempty :=
    let ⟨f, hf⟩ := isLocalDistanceAntimagic_iff.mp h
    ⟨(G.localDistanceWeightSet f).ncard, f, hf, rfl⟩
  obtain ⟨f, hf, hcard⟩ := Nat.sInf_mem hne
  refine ⟨f, hf, le_antisymm ?_ (localDistanceAntimagicChromaticNumber_le_of_labeling hf)⟩
  rw [hcard, le_localDistanceAntimagicChromaticNumber_iff]
  exact fun g hg ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨g, hg, rfl⟩)

/-- For any finite local distance antimagic graph `G`,
`G.localDistanceAntimagicChromaticNumber ≤ Fintype.card V`. -/
theorem IsLocalDistanceAntimagic.localDistanceAntimagicChromaticNumber_le_card
    {G : SimpleGraph V} [Fintype V] (h : G.IsLocalDistanceAntimagic) :
    G.localDistanceAntimagicChromaticNumber ≤ (Fintype.card V : ℕ∞) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨f, hf⟩ := isLocalDistanceAntimagic_iff.mp h
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf).trans
    (Nat.cast_le.mpr (ncard_localDistanceWeightSet_le_card G f))

/-- On any nonempty finite vertex type, `1 ≤ G.localDistanceAntimagicChromaticNumber`. -/
theorem one_le_localDistanceAntimagicChromaticNumber (G : SimpleGraph V) [Finite V]
    [Nonempty V] : 1 ≤ G.localDistanceAntimagicChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  intro f _
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  have hne : (G.localDistanceWeightSet f).Nonempty :=
    ⟨G.neighborSum f v₀, mem_localDistanceWeightSet_iff.mpr ⟨v₀, rfl⟩⟩
  exact Nat.one_le_cast.mpr ((Set.ncard_pos hfin).mpr hne)

/-- `G.localDistanceAntimagicChromaticNumber = 0` if and only if the vertex type `V` is
empty. -/
theorem localDistanceAntimagicChromaticNumber_eq_zero_iff (G : SimpleGraph V) [Finite V] :
    G.localDistanceAntimagicChromaticNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ le_antisymm ?_ zero_le⟩
  · by_contra hne
    have : Nonempty V := not_isEmpty_iff.mp hne
    have h1 := one_le_localDistanceAntimagicChromaticNumber G
    rw [h0] at h1
    exact absurd h1 (by decide)
  · let _ : Fintype V := Fintype.ofFinite V
    have hle :=
      (isLocalDistanceAntimagic_of_isEmpty G).localDistanceAntimagicChromaticNumber_le_card
    simpa [Fintype.card_eq_zero] using hle

/-- On every finite graph, the ordinary chromatic number never exceeds the local distance
antimagic chromatic number: `χ(G) ≤ χ_{ld}(G)`. -/
theorem chromaticNumber_le_localDistanceAntimagicChromaticNumber (G : SimpleGraph V)
    [Finite V] : G.chromaticNumber ≤ G.localDistanceAntimagicChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  exact fun _ hf ↦ hf.colorable_ncard.chromaticNumber_le

/-- Graph isomorphisms preserve `SimpleGraph.localDistanceAntimagicChromaticNumber`. -/
theorem Iso.localDistanceAntimagicChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (e : G ≃g H) :
    G.localDistanceAntimagicChromaticNumber = H.localDistanceAntimagicChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  refine le_antisymm ?_ ?_
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    rw [← e.localDistanceWeightSet_comp f]
    exact localDistanceAntimagicChromaticNumber_le_of_labeling
      ((e.isLocalDistanceAntimagicLabeling_iff f).mpr hf)
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    rw [← e.symm.localDistanceWeightSet_comp f]
    exact localDistanceAntimagicChromaticNumber_le_of_labeling
      ((e.symm.isLocalDistanceAntimagicLabeling_iff f).mpr hf)

/-- The edgeless graph `⊥` on any nonempty finite vertex type has local distance antimagic
chromatic number `1`. -/
theorem localDistanceAntimagicChromaticNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).localDistanceAntimagicChromaticNumber = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := Classical.decRel _
  refine le_antisymm ?_ (one_le_localDistanceAntimagicChromaticNumber ⊥)
  let f : V → ℕ := fun v ↦ (Fintype.equivFin V v).val + 1
  have hf : (⊥ : SimpleGraph V).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_bot_iff.mpr (bijOn_equivFin_add_one V)
  have hw : (⊥ : SimpleGraph V).localDistanceWeightSet f ⊆ {0} := by
    rintro c ⟨v, rfl⟩
    simp
  have hnc : ((⊥ : SimpleGraph V).localDistanceWeightSet f).ncard ≤ 1 :=
    (Set.ncard_le_ncard hw (Set.finite_singleton 0)).trans (by simp)
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf).trans
    (Nat.cast_le.mpr hnc)

/-- The complete graph `⊤` on a finite type `V` has local distance antimagic chromatic number
`Fintype.card V`. -/
theorem localDistanceAntimagicChromaticNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).localDistanceAntimagicChromaticNumber = Fintype.card V := by
  refine le_antisymm
    (isLocalDistanceAntimagic_top.localDistanceAntimagicChromaticNumber_le_card) ?_
  calc (Fintype.card V : ℕ∞)
      = (⊤ : SimpleGraph V).chromaticNumber := chromaticNumber_top.symm
    _ ≤ (⊤ : SimpleGraph V).localDistanceAntimagicChromaticNumber :=
        chromaticNumber_le_localDistanceAntimagicChromaticNumber ⊤

end ChromaticNumber

/-! ### 4. Join and Lexicographic Product Bridges -/

section Products

variable {V W : Type*}

/-- Neighborhood sum of a left-factor vertex `.inl u` in the complete join `G.join H`. -/
theorem neighborSum_join_inl (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel (G.join H).Adj]
    {M : Type*} [AddCommMonoid M] (f : V ⊕ W → M) (u : V) :
    (G.join H).neighborSum f (.inl u) =
      G.neighborSum (f ∘ Sum.inl) u + ∑ w : W, f (.inr w) := by
  classical
  have hN : (G.join H).neighborFinset (.inl u) =
      (G.neighborFinset u).map Function.Embedding.inl ∪
        (Finset.univ : Finset W).map Function.Embedding.inr := by
    ext (v | w) <;> simp [mem_neighborFinset]
  have hdisj : Disjoint ((G.neighborFinset u).map Function.Embedding.inl)
      ((Finset.univ : Finset W).map Function.Embedding.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact Sum.inl_ne_inr heq.symm
  rw [neighborSum_def, hN, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- Neighborhood sum of a right-factor vertex `.inr w` in the complete join `G.join H`. -/
theorem neighborSum_join_inr (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableRel H.Adj] [DecidableRel (G.join H).Adj]
    {M : Type*} [AddCommMonoid M] (f : V ⊕ W → M) (w : W) :
    (G.join H).neighborSum f (.inr w) =
      H.neighborSum (f ∘ Sum.inr) w + ∑ u : V, f (.inl u) := by
  classical
  have hN : (G.join H).neighborFinset (.inr w) =
      (H.neighborFinset w).map Function.Embedding.inr ∪
        (Finset.univ : Finset V).map Function.Embedding.inl := by
    ext (u | z) <;> simp [mem_neighborFinset]
  have hdisj : Disjoint ((H.neighborFinset w).map Function.Embedding.inr)
      ((Finset.univ : Finset V).map Function.Embedding.inl) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact Sum.inr_ne_inl heq.symm
  rw [neighborSum_def, hN, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- Neighborhood sum of a vertex `p : V × W` in the lexicographic product `G.lexProd H`. -/
theorem neighborSum_lexProd (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.lexProd H).Adj]
    {M : Type*} [AddCommMonoid M] (f : V × W → M) (p : V × W) :
    (G.lexProd H).neighborSum f p =
      (∑ u ∈ G.neighborFinset p.1, ∑ w : W, f (u, w)) +
        ∑ w ∈ H.neighborFinset p.2, f (p.1, w) := by
  classical
  let S₁ : Finset (V × W) := (G.neighborFinset p.1) ×ˢ (Finset.univ : Finset W)
  let emb : W ↪ V × W := ⟨fun w ↦ (p.1, w), Prod.mk_right_injective p.1⟩
  let S₂ : Finset (V × W) := (H.neighborFinset p.2).map emb
  have hN : (G.lexProd H).neighborFinset p = S₁ ∪ S₂ := by
    ext ⟨u, w⟩
    simp only [mem_neighborFinset, lexProd_adj, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_map, emb, Function.Embedding.coeFn_mk, Prod.ext_iff,
      S₁, S₂]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, h, rfl, rfl⟩
    · rintro (h | ⟨w', hw', rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, hw'⟩
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun ⟨u, w⟩ h1 h2 ↦ by
      have hu : G.Adj p.1 u := (G.mem_neighborFinset p.1 u).mp (Finset.mem_product.mp h1).1
      obtain ⟨w', _, heq⟩ := Finset.mem_map.mp h2
      exact G.ne_of_adj hu (congrArg Prod.fst heq)
  rw [neighborSum_def, hN, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_product]
  · rw [Finset.sum_map]; rfl

/-- Neighborhood sum of a vertex `p : V × W` in the lexicographic product
`G.lexProd (⊥ : SimpleGraph W)` with edgeless fibers. -/
theorem neighborSum_lexProd_bot (G : SimpleGraph V) [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj]
    {M : Type*} [AddCommMonoid M] (f : V × W → M) (p : V × W) :
    (G.lexProd (⊥ : SimpleGraph W)).neighborSum f p =
      ∑ u ∈ G.neighborFinset p.1, ∑ w : W, f (u, w) := by
  let _ : DecidableRel (⊥ : SimpleGraph W).Adj := fun _ _ ↦ isFalse id
  let _ : DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj :=
    Classical.decRel _
  rw [neighborSum_congr_decidable _ f p _ (Classical.decRel _),
    neighborSum_lexProd G (⊥ : SimpleGraph W) f p]
  simp

/-- Lifting a `k`-coloring of `G` along the first coordinate yields a `k`-coloring of
`G.lexProd (⊥ : SimpleGraph W)`. -/
theorem Colorable.lexProd_bot {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k) (W : Type*) :
    (G.lexProd (⊥ : SimpleGraph W)).Colorable k := by
  obtain ⟨c⟩ := hG
  exact ⟨Coloring.mk (fun p ↦ c p.1) fun {p q} hpq ↦ c.valid (lexProd_bot_adj.mp hpq)⟩

/-- Whenever `W` is nonempty, `(G.lexProd (⊥ : SimpleGraph W)).chromaticNumber` coincides with
`G.chromaticNumber`. -/
theorem chromaticNumber_lexProd_bot (G : SimpleGraph V) (W : Type*) [Nonempty W] :
    (G.lexProd (⊥ : SimpleGraph W)).chromaticNumber = G.chromaticNumber := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine le_antisymm ?_
    (chromaticNumber_mono_of_hom (Embedding.lexProdBase G (⊥ : SimpleGraph W) w₀).toHom)
  by_cases hG : G.chromaticNumber = ⊤
  · simp [hG]
  · have hc : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top hG
    have hle := (hc.lexProd_bot W).chromaticNumber_le
    rwa [ENat.natCast_toNat hG] at hle

end Products

/-! ### 5. Support-Vertex Tree Bound and Exact Classic Families -/

section Families

private lemma reachable_eq_or_adj_of_neighbors_isLeaf {V : Type*} {G : SimpleGraph V} {u : V}
    (hleaf : ∀ v, G.Adj u v → G.IsLeaf v) {a b : V} (p : G.Walk a b)
    (ha : a = u ∨ G.Adj u a) : b = u ∨ G.Adj u b := by
  induction p with
  | nil => exact ha
  | @cons x y z hxy q ih =>
    apply ih
    rcases ha with rfl | hux
    · exact Or.inr hxy
    · exact Or.inl ((hleaf x hux).eq_of_adj hxy hux.symm)

private lemma ncard_supportVertex_add_one_le_weightSet {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Nat.card V)
    {f : V → ℕ} (hf : T.IsLocalDistanceAntimagicLabeling f) :
    {s : V | T.IsSupportVertex s}.ncard + 1 ≤ (T.localDistanceWeightSet f).ncard := by
  classical
  let S : Set V := {s : V | T.IsSupportVertex s}
  have hn : 3 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  have hS_sub : f '' S ⊆ T.localDistanceWeightSet f := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨l, hsl, hl⟩ := isSupportVertex_iff.mp hs
    have hNl : T.neighborFinset l = {s} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hlw ↦ hl.eq_of_adj hlw hsl.symm, fun hw ↦ hw ▸ hsl.symm⟩
    refine mem_localDistanceWeightSet_iff.mpr ⟨l, ?_⟩
    rw [neighborSum_def, hNl, Finset.sum_singleton]
  have hS_le : ∀ y ∈ f '' S, y ≤ Fintype.card V := by
    rintro _ ⟨s, _, rfl⟩
    exact hf.le_card s
  have hfinW : (T.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  obtain ⟨u, hu⟩ := hf.exists_eq_of_mem_Icc (c := Fintype.card V) ⟨by omega, le_rfl⟩
  by_cases hadj_nl : ∃ v : V, T.Adj u v ∧ T.IsNonLeaf v
  · obtain ⟨v, huv, hv_nl⟩ := hadj_nl
    obtain ⟨a, ha, b, hb, hab⟩ := hv_nl
    obtain ⟨w, hvw, hwu⟩ : ∃ w : V, T.Adj v w ∧ w ≠ u :=
      if hau : a = u then ⟨b, hb, hau ▸ hab.symm⟩ else ⟨a, ha, hau⟩
    have hpair : ({u, w} : Finset V) ⊆ T.neighborFinset v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzu | hzw
      · rw [hzu]; exact (T.mem_neighborFinset v u).mpr huv.symm
      · rw [Finset.mem_singleton.mp hzw]
        exact (T.mem_neighborFinset v w).mpr hvw
    have hgt : Fintype.card V < T.neighborSum f v := by
      have hsum : f u + f w ≤ T.neighborSum f v := by
        rw [neighborSum_def, ← Finset.sum_pair hwu.symm]
        exact Finset.sum_le_sum_of_subset hpair
      have hw1 : 1 ≤ f w := hf.one_le w
      omega
    have hnot : T.neighborSum f v ∉ f '' S := fun hmem ↦ by
      have := hS_le _ hmem; omega
    have hins : insert (T.neighborSum f v) (f '' S) ⊆ T.localDistanceWeightSet f := by
      rintro y (rfl | hy)
      · exact mem_localDistanceWeightSet_iff.mpr ⟨v, rfl⟩
      · exact hS_sub hy
    calc S.ncard + 1
        = (f '' S).ncard + 1 := by rw [Set.ncard_image_of_injective _ hf.injective]
      _ = (insert (T.neighborSum f v) (f '' S)).ncard := by
          rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
      _ ≤ (T.localDistanceWeightSet f).ncard := Set.ncard_le_ncard hins hfinW
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hleaf_nbr : ∀ v : V, T.Adj u v → T.IsLeaf v := fun v huv ↦ by
      by_contra hnl
      exact hadj_nl ⟨v, huv, (isNonLeaf_iff_not_isLeaf hT.connected).mpr hnl⟩
    have hu_nleaf : ¬ T.IsLeaf u := fun hlu ↦ by
      have ⟨v, huv, _⟩ := hlu
      exact (hT.connected.isNonLeaf_of_adj_isLeaf hcard huv.symm hlu).not_isLeaf (hleaf_nbr v huv)
    have hu_nl : T.IsNonLeaf u := (isNonLeaf_iff_not_isLeaf hT.connected).mpr hu_nleaf
    have hS_sub_u : S ⊆ {u} := fun x hx ↦ by
      by_contra hxu
      obtain ⟨p⟩ := hT.connected.preconnected u x
      have hx_adj : T.Adj u x :=
        (reachable_eq_or_adj_of_neighbors_isLeaf hleaf_nbr p (Or.inl rfl)).resolve_left hxu
      exact (IsSupportVertex.isNonLeaf_of_three_le_card hT.connected hcard hx).not_isLeaf
        (hleaf_nbr x hx_adj)
    have hS_le_one : S.ncard ≤ 1 :=
      (Set.ncard_le_ncard hS_sub_u (Set.finite_singleton u)).trans (by simp)
    obtain ⟨l, hul, _⟩ := hu_nl
    have hne : T.neighborSum f u ≠ T.neighborSum f l := hf.neighborSum_ne hul
    have hpair_sub : ({T.neighborSum f u, T.neighborSum f l} : Set ℕ) ⊆
        T.localDistanceWeightSet f := by
      rintro y (rfl | rfl)
      · exact mem_localDistanceWeightSet_iff.mpr ⟨u, rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨l, rfl⟩
    have htwo : 2 ≤ (T.localDistanceWeightSet f).ncard := by
      have hle := Set.ncard_le_ncard hpair_sub hfinW
      rwa [Set.ncard_pair hne] at hle
    dsimp only [S] at hS_le_one
    omega

/-- **Support-vertex lower bound for trees**: for every finite tree `T` on at least `3`
vertices, `{s : V | T.IsSupportVertex s}.ncard + 1 ≤ T.localDistanceAntimagicChromaticNumber`. -/
theorem IsTree.ncard_supportVertex_add_one_le_localDistanceAntimagicChromaticNumber
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) :
    (({s : V | T.IsSupportVertex s}.ncard + 1 : ℕ) : ℕ∞) ≤
      T.localDistanceAntimagicChromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  exact fun _ hf ↦ Nat.cast_le.mpr (ncard_supportVertex_add_one_le_weightSet hT hcard hf)

private lemma two_mul_sum_fin_add (m c : ℕ) :
    2 * ∑ b : Fin m, (c + b.val + 1) = m * (2 * c + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    ring

private lemma strictMono_block_sum {r : ℕ} (q : Fin r → ℕ) (hq_pos : ∀ i, 1 ≤ q i)
    (hq_mono : Monotone q) :
    let pref : ℕ → ℕ := fun k ↦ ∑ j : Fin r, if j.val < k then q j else 0
    StrictMono (fun k : Fin r ↦ ∑ b : Fin (q k), (pref k.val + b.val + 1)) := by
  intro pref k l hkl
  have hpref_succ : ∀ i : Fin r, pref (i.val + 1) = pref i.val + q i := fun i ↦ by
    have hsplit : ∀ j : Fin r, (if j.val < i.val + 1 then q j else 0) =
        (if j.val < i.val then q j else 0) + (if j = i then q j else 0) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        split_ifs <;> omega
    simp only [pref, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hpref_mono : ∀ {a b : ℕ}, a ≤ b → pref a ≤ pref b := fun hab ↦
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
  have hpref_step : pref k.val + q k ≤ pref l.val := by
    rw [← hpref_succ k]
    exact hpref_mono (Nat.succ_le_of_lt (Fin.lt_def.mp hkl))
  have hql : q k ≤ q l := hq_mono hkl.le
  have hqk1 : 1 ≤ q k := hq_pos k
  have hql1 : 1 ≤ q l := hq_pos l
  have h1 : 2 * ∑ b : Fin (q k), (pref k.val + b.val + 1) =
      q k * (2 * pref k.val + q k + 1) := two_mul_sum_fin_add (q k) (pref k.val)
  have h2 : 2 * ∑ b : Fin (q l), (pref l.val + b.val + 1) =
      q l * (2 * pref l.val + q l + 1) := two_mul_sum_fin_add (q l) (pref l.val)
  have hlt_fac : 2 * pref k.val + q k + 1 < 2 * pref l.val + q l + 1 := by omega
  have hmul : q k * (2 * pref k.val + q k + 1) < q l * (2 * pref l.val + q l + 1) := by
    nlinarith
  dsimp only
  omega

/-- Every complete multipartite graph `completeMultipartiteGraphFin p` with nonempty parts
(`∀ i, 1 ≤ p i`) has local distance antimagic chromatic number equal to the number of parts `r`.
-/
theorem localDistanceAntimagicChromaticNumber_completeMultipartiteGraphFin {r : ℕ}
    (p : Fin r → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).localDistanceAntimagicChromaticNumber = r := by
  classical
  refine le_antisymm ?_ ?_
  · let σ : Equiv.Perm (Fin r) := Tuple.sort p
    let q : Fin r → ℕ := p ∘ σ
    have hq_mono : Monotone q := Tuple.monotone_sort p
    have hq_pos : ∀ k : Fin r, 1 ≤ q k := fun k ↦ hp (σ k)
    let pref : ℕ → ℕ := fun k ↦ ∑ j : Fin r, if j.val < k then q j else 0
    have hpref_succ : ∀ k : Fin r, pref (k.val + 1) = pref k.val + q k := fun k ↦ by
      have hsplit : ∀ j : Fin r, (if j.val < k.val + 1 then q j else 0) =
          (if j.val < k.val then q j else 0) + (if j = k then q j else 0) := fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
          split_ifs <;> omega
      simp only [pref, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hpref_mono : ∀ {a b : ℕ}, a ≤ b → pref a ≤ pref b := fun hab ↦
      Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
    have hpref_r : pref r = Fintype.card (Σ i : Fin r, Fin (p i)) := by
      have h1 : pref r = ∑ j : Fin r, q j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      have h2 : ∑ j : Fin r, q j = ∑ i : Fin r, p i := Equiv.sum_comp σ p
      rw [h1, h2, Fintype.card_sigma]
      simp [Fintype.card_fin]
    let f : (Σ i : Fin r, Fin (p i)) → ℕ := fun v ↦ pref (σ.symm v.1).val + v.2.val + 1
    have hf_bnd : ∀ v, 1 ≤ f v ∧ f v ≤ Fintype.card (Σ i : Fin r, Fin (p i)) := fun ⟨i, a⟩ ↦ by
      refine ⟨by simp [f], ?_⟩
      have ha : a.val + 1 ≤ q (σ.symm i) := by
        have := a.isLt
        dsimp [q]
        simp only [Equiv.apply_symm_apply]
        omega
      calc f ⟨i, a⟩ = pref (σ.symm i).val + (a.val + 1) := by dsimp [f]; omega
        _ ≤ pref (σ.symm i).val + q (σ.symm i) := Nat.add_le_add_left ha _
        _ = pref ((σ.symm i).val + 1) := (hpref_succ (σ.symm i)).symm
        _ ≤ pref r := hpref_mono (σ.symm i).isLt
        _ = Fintype.card (Σ i : Fin r, Fin (p i)) := hpref_r
    have hf_inj : Function.Injective f := fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq ↦ by
      have hord : ∀ {x y : Fin r} {ax : Fin (p x)} {ay : Fin (p y)},
          (σ.symm x).val < (σ.symm y).val → f ⟨x, ax⟩ < f ⟨y, ay⟩ := fun {x y ax ay} hxy ↦ by
        have hax : ax.val + 1 ≤ q (σ.symm x) := by
          have := ax.isLt; dsimp [q]; simp only [Equiv.apply_symm_apply]; omega
        calc f ⟨x, ax⟩ = pref (σ.symm x).val + (ax.val + 1) := by dsimp [f]; omega
          _ ≤ pref (σ.symm x).val + q (σ.symm x) := Nat.add_le_add_left hax _
          _ = pref ((σ.symm x).val + 1) := (hpref_succ (σ.symm x)).symm
          _ ≤ pref (σ.symm y).val := hpref_mono (Nat.succ_le_of_lt hxy)
          _ < f ⟨y, ay⟩ := by dsimp [f]; omega
      rcases lt_trichotomy (σ.symm i₁).val (σ.symm i₂).val with hlt | hveq | hgt
      · exact absurd heq (hord hlt).ne
      · have hi : i₁ = i₂ := σ.symm.injective (Fin.ext hveq)
        subst hi
        have ha : a₁ = a₂ := Fin.ext (by dsimp [f] at heq; omega)
        subst ha; rfl
      · exact absurd heq.symm (hord hgt).ne
    let S : Fin r → ℕ := fun k ↦ ∑ b : Fin (q k), (pref k.val + b.val + 1)
    have hS_strict : StrictMono S := strictMono_block_sum q hq_pos hq_mono
    have hblock : ∀ i : Fin r, ∑ b : Fin (p i), f ⟨i, b⟩ = S (σ.symm i) := fun i ↦ by
      have hpi : p i = q (σ.symm i) := by simp [q]
      refine Finset.sum_bij (fun b _ ↦ Fin.cast hpi b) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ ↦ ⟨Fin.cast hpi.symm b, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    let total : ℕ := ∑ v : (Σ i : Fin r, Fin (p i)), f v
    have hw_add : ∀ u : Σ i : Fin r, Fin (p i),
        (completeMultipartiteGraphFin p).neighborSum f u + S (σ.symm u.1) = total := fun u ↦ by
      rw [neighborSum_def, neighborFinset_completeMultipartiteGraphFin, Finset.sum_sigma,
        ← hblock u.1]
      have htot : total = ∑ i : Fin r, ∑ b : Fin (p i), f ⟨i, b⟩ := Fintype.sum_sigma _
      rw [htot, Finset.sum_erase_add _ (fun i ↦ ∑ b : Fin (p i), f ⟨i, b⟩) (Finset.mem_univ u.1)]
    have hf_proper : (completeMultipartiteGraphFin p).IsProperNeighborSum f := fun u v huv heq ↦ by
      have hne : u.1 ≠ v.1 := completeMultipartiteGraphFin_adj.mp huv
      have hSne : S (σ.symm u.1) ≠ S (σ.symm v.1) :=
        hS_strict.injective.ne (σ.symm.injective.ne hne)
      have hu := hw_add u
      have hv := hw_add v
      omega
    have hf_lda : (completeMultipartiteGraphFin p).IsLocalDistanceAntimagicLabeling f :=
      isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective hf_bnd hf_inj, hf_proper⟩
    have hw_sub : (completeMultipartiteGraphFin p).localDistanceWeightSet f ⊆
        Set.range (fun i : Fin r ↦ total - S (σ.symm i)) := by
      rintro c ⟨u, rfl⟩
      exact ⟨u.1, (Nat.eq_sub_of_add_eq (hw_add u)).symm⟩
    have hnc : ((completeMultipartiteGraphFin p).localDistanceWeightSet f).ncard ≤ r := by
      calc ((completeMultipartiteGraphFin p).localDistanceWeightSet f).ncard
          ≤ (Set.range (fun i : Fin r ↦ total - S (σ.symm i))).ncard :=
            Set.ncard_le_ncard hw_sub (Set.finite_range _)
        _ ≤ r := by
            rw [← Set.image_univ]
            exact (Set.ncard_image_le (Set.toFinite _)).trans
              (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf_lda).trans
      (Nat.cast_le.mpr hnc)
  · let φ : (⊤ : SimpleGraph (Fin r)) →g completeMultipartiteGraphFin p :=
      { toFun := fun i ↦ ⟨i, ⟨0, hp i⟩⟩
        map_rel' := fun {i j} hij ↦ completeMultipartiteGraphFin_adj.mpr hij }
    calc (r : ℕ∞)
        = (⊤ : SimpleGraph (Fin r)).chromaticNumber := by simp
      _ ≤ (completeMultipartiteGraphFin p).chromaticNumber := chromaticNumber_mono_of_hom φ
      _ ≤ (completeMultipartiteGraphFin p).localDistanceAntimagicChromaticNumber :=
          chromaticNumber_le_localDistanceAntimagicChromaticNumber _

private lemma neighborSum_friendshipGraph_inr (l : ℕ) (f : (Fin 1 ⊕ Σ _ : Fin l, Fin 2) → ℕ)
    (i : Fin l) (a : Fin 2) :
    (friendshipGraph l).neighborSum f (.inr ⟨i, a⟩) =
      f (.inl 0) + f (.inr ⟨i, 1 - a⟩) := by
  have h1a : 1 - a ≠ a := by fin_cases a <;> decide
  have hN : (friendshipGraph l).neighborFinset (.inr ⟨i, a⟩) =
      {.inl 0, .inr ⟨i, 1 - a⟩} := by
    ext x
    rcases x with u | ⟨j, b⟩
    · simp [Subsingleton.elim u 0]
    · simp only [mem_neighborFinset, friendshipGraph_adj_inr, ne_eq, Sigma.mk.inj_iff,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or]
      constructor
      · rintro ⟨hne, rfl⟩
        have hba : b ≠ a := fun h ↦ hne ⟨rfl, heq_of_eq h.symm⟩
        fin_cases a <;> fin_cases b <;> simp_all
      · rintro heq
        rcases heq with ⟨rfl, h⟩
        have hb : b = 1 - a := eq_of_heq h
        refine ⟨fun h' ↦ h1a ?_, rfl⟩
        rw [← hb]; exact (eq_of_heq h'.2).symm
  rw [neighborSum_def, hN, Finset.sum_pair (by simp)]

private lemma neighborSum_friendshipGraph_inl (l : ℕ) (f : (Fin 1 ⊕ Σ _ : Fin l, Fin 2) → ℕ)
    (u : Fin 1) :
    (friendshipGraph l).neighborSum f (.inl u) = ∑ p : Σ _ : Fin l, Fin 2, f (.inr p) := by
  have hN : (friendshipGraph l).neighborFinset (.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with v | p <;> simp [mem_neighborFinset]
  rw [neighborSum_def, hN, Finset.sum_map]
  rfl

/-- Every friendship graph `friendshipGraph l` has local distance antimagic chromatic number
`2 * l + 1`. -/
theorem localDistanceAntimagicChromaticNumber_friendshipGraph (l : ℕ) :
    (friendshipGraph l).localDistanceAntimagicChromaticNumber = ((2 * l + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · let f : (Fin 1 ⊕ Σ _ : Fin l, Fin 2) → ℕ := fun
      | .inl _ => 1
      | .inr ⟨i, b⟩ => 2 * i.val + b.val + 2
    have hcard : Fintype.card (Fin 1 ⊕ Σ _ : Fin l, Fin 2) = 2 * l + 1 :=
      card_friendshipGraph_verts l
    have hbnd : ∀ x, 1 ≤ f x ∧ f x ≤ Fintype.card (Fin 1 ⊕ Σ _ : Fin l, Fin 2) := fun x ↦ by
      rw [hcard]
      rcases x with _ | ⟨i, b⟩
      · dsimp [f]; omega
      · dsimp [f]; have := i.isLt; have := b.isLt; omega
    have hinj : Function.Injective f := fun x y h ↦ by
      rcases x with ux | ⟨ix, bx⟩ <;> rcases y with uy | ⟨iy, by_⟩
      · exact congrArg Sum.inl (Subsingleton.elim ux uy)
      · dsimp [f] at h; omega
      · dsimp [f] at h; omega
      · dsimp [f] at h
        have hbx := bx.isLt; have hby := by_.isLt
        have hi : ix = iy := Fin.ext (by omega)
        have hb : bx = by_ := Fin.ext (by omega)
        subst hi; subst hb; rfl
    have hproper : (friendshipGraph l).IsProperNeighborSum f := by
      have hub_gt : ∀ (u : Fin 1) (i : Fin l) (b : Fin 2),
          (friendshipGraph l).neighborSum f (.inr ⟨i, b⟩) <
            (friendshipGraph l).neighborSum f (.inl u) := fun u i b ↦ by
        rw [neighborSum_friendshipGraph_inr, neighborSum_friendshipGraph_inl]
        have hpair : ({⟨i, 0⟩, ⟨i, 1⟩} : Finset (Σ _ : Fin l, Fin 2)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hne01 : (⟨i, 0⟩ : Σ _ : Fin l, Fin 2) ≠ ⟨i, 1⟩ := by simp
        have hsum_ge : f (.inr ⟨i, 0⟩) + f (.inr ⟨i, 1⟩) ≤
            ∑ p : Σ _ : Fin l, Fin 2, f (.inr p) := by
          rw [← Finset.sum_pair (f := fun p ↦ f (.inr p)) hne01]
          exact Finset.sum_le_sum_of_subset hpair
        dsimp [f] at hsum_ge ⊢
        fin_cases b <;> omega
      intro x y hxy
      rcases x with ux | ⟨ix, bx⟩ <;> rcases y with uy | ⟨iy, by_⟩
      · exact absurd hxy (by simp)
      · exact (hub_gt ux iy by_).ne'
      · exact (hub_gt uy ix bx).ne
      · obtain ⟨hne, rfl⟩ := friendshipGraph_adj_inr.mp hxy
        rw [neighborSum_friendshipGraph_inr, neighborSum_friendshipGraph_inr]
        have hne_b : bx ≠ by_ := fun h ↦ hne (by subst h; rfl)
        fin_cases bx <;> fin_cases by_ <;> simp_all [f]
    have hf : (friendshipGraph l).IsLocalDistanceAntimagicLabeling f :=
      isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective hbnd hinj, hproper⟩
    simpa [hcard] using hf.isLocalDistanceAntimagic.localDistanceAntimagicChromaticNumber_le_card
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    have hwinj : Function.Injective ((friendshipGraph l).neighborSum f) := by
      intro x y heq
      rcases x with ux | ⟨ix, bx⟩ <;> rcases y with uy | ⟨iy, by_⟩
      · exact congrArg Sum.inl (Subsingleton.elim ux uy)
      · exact absurd heq (hf.neighborSum_ne (friendshipGraph_adj_inl_inr ux ⟨iy, by_⟩))
      · exact absurd heq (hf.neighborSum_ne (friendshipGraph_adj_inr_inl ⟨ix, bx⟩ uy))
      · by_cases hij : ix = iy
        · subst hij
          by_cases hbb : bx = by_
          · subst hbb; rfl
          · have hadj : (friendshipGraph l).Adj (.inr ⟨ix, bx⟩) (.inr ⟨ix, by_⟩) :=
              friendshipGraph_adj_inr.mpr ⟨fun h ↦ hbb (eq_of_heq (Sigma.mk.inj h).2), rfl⟩
            exact absurd heq (hf.neighborSum_ne hadj)
        · rw [neighborSum_friendshipGraph_inr, neighborSum_friendshipGraph_inr] at heq
          have heq' : f (.inr ⟨ix, 1 - bx⟩) = f (.inr ⟨iy, 1 - by_⟩) :=
            Nat.add_left_cancel heq
          have hinj := hf.injective heq'
          exact absurd (congrArg Sigma.fst (Sum.inr.inj hinj)) hij
    have hnc : ((friendshipGraph l).localDistanceWeightSet f).ncard = 2 * l + 1 := by
      rw [localDistanceWeightSet_def, ← Set.image_univ, Set.ncard_image_of_injective _ hwinj,
        Set.ncard_univ, Nat.card_eq_fintype_card, card_friendshipGraph_verts]
    rw [hnc]

private lemma neighborSum_bistar_leaf_left (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ)
    (i : Fin m) :
    (bistar m n).neighborSum f (Sum.inr (Sum.inl i)) = f (Sum.inl false) := by
  rw [neighborSum_def, neighborFinset_bistar_leaf_left, Finset.sum_singleton]

private lemma neighborSum_bistar_leaf_right (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ)
    (j : Fin n) :
    (bistar m n).neighborSum f (Sum.inr (Sum.inr j)) = f (Sum.inl true) := by
  rw [neighborSum_def, neighborFinset_bistar_leaf_right, Finset.sum_singleton]

private lemma neighborSum_bistar_center_false (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ) :
    (bistar m n).neighborSum f (Sum.inl false) =
      f (Sum.inl true) + ∑ i : Fin m, f (Sum.inr (Sum.inl i)) := by
  rw [neighborSum_def, neighborFinset_bistar_center_false,
    Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective (Sum.inr_injective h))]

private lemma neighborSum_bistar_center_true (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ) :
    (bistar m n).neighborSum f (Sum.inl true) =
      f (Sum.inl false) + ∑ j : Fin n, f (Sum.inr (Sum.inr j)) := by
  rw [neighborSum_def, neighborFinset_bistar_center_true,
    Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective (Sum.inr_injective h))]

private lemma bistar_localDistanceAntimagicChromaticNumber_le_of_le {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (bistar m n).localDistanceAntimagicChromaticNumber ≤ 4 := by
  let f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ := fun
    | .inl false => 2
    | .inl true => 1
    | .inr (.inl i) => i.val + 3
    | .inr (.inr j) => m + j.val + 3
  have hcard : Fintype.card (Bool ⊕ (Fin m ⊕ Fin n)) = m + n + 2 := by
    simp [Fintype.card_sum]; omega
  have hbnd : ∀ x, 1 ≤ f x ∧ f x ≤ Fintype.card (Bool ⊕ (Fin m ⊕ Fin n)) := fun x ↦ by
    rw [hcard]
    rcases x with (_ | _) | (i | j)
    · dsimp [f]; omega
    · dsimp [f]; omega
    · dsimp [f]; have := i.isLt; omega
    · dsimp [f]; have := j.isLt; omega
  have hinj : Function.Injective f := by
    rintro (ax | (ix | jx)) (ay | (iy | jy)) h
    · cases ax <;> cases ay <;> simp_all [f]
    · cases ax <;> dsimp [f] at h <;> omega
    · cases ax <;> dsimp [f] at h <;> omega
    · cases ay <;> dsimp [f] at h <;> omega
    · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Fin.ext (by dsimp [f] at h; omega))
    · dsimp [f] at h; have := ix.isLt; omega
    · cases ay <;> dsimp [f] at h <;> omega
    · dsimp [f] at h; have := iy.isLt; omega
    · exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Fin.ext (by dsimp [f] at h; omega))
  have hwf_gt : 2 < (bistar m n).neighborSum f (Sum.inl false) := by
    rw [neighborSum_bistar_center_false]
    have hle : f (Sum.inr (Sum.inl ⟨0, hm⟩)) ≤ ∑ i : Fin m, f (Sum.inr (Sum.inl i)) :=
      Finset.single_le_sum (f := fun i : Fin m ↦ f (Sum.inr (Sum.inl i)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    dsimp [f] at hle ⊢
    omega
  have hwf_lt_wt : (bistar m n).neighborSum f (Sum.inl false) <
      (bistar m n).neighborSum f (Sum.inl true) := by
    rw [neighborSum_bistar_center_false, neighborSum_bistar_center_true]
    have hsum_le : ∑ i : Fin m, f (Sum.inr (Sum.inl i)) ≤
        ∑ j : Fin n, f (Sum.inr (Sum.inr j)) := by
      have h1 : ∑ i : Fin m, f (Sum.inr (Sum.inl i)) ≤
          ∑ i : Fin m, f (Sum.inr (Sum.inr (Fin.castLE hmn i))) :=
        Finset.sum_le_sum fun i _ ↦ by dsimp [f]; simp
      have h2 : ∑ i : Fin m, f (Sum.inr (Sum.inr (Fin.castLE hmn i))) ≤
          ∑ j : Fin n, f (Sum.inr (Sum.inr j)) := by
        rw [← Finset.sum_image (f := fun j ↦ f (Sum.inr (Sum.inr j)))
          (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      exact h1.trans h2
    dsimp [f] at hsum_le ⊢
    omega
  have hwt_gt : f (Sum.inl true) < (bistar m n).neighborSum f (Sum.inl true) :=
    (show f (Sum.inl true) < 2 by dsimp [f]; omega).trans (hwf_gt.trans hwf_lt_wt)
  have hproper : (bistar m n).IsProperNeighborSum f := by
    intro x y hxy
    rcases x with (ax | (ix | jx)) <;> rcases y with (ay | (iy | jy))
    · cases ax <;> cases ay
      · exact absurd hxy (by simp)
      · exact hwf_lt_wt.ne
      · exact hwf_lt_wt.ne'
      · exact absurd hxy (by simp)
    · cases ax
      · rw [neighborSum_bistar_leaf_left]; exact hwf_gt.ne'
      · exact absurd hxy (by simp)
    · cases ax
      · exact absurd hxy (by simp)
      · rw [neighborSum_bistar_leaf_right]; exact hwt_gt.ne'
    · cases ay
      · rw [neighborSum_bistar_leaf_left]; exact hwf_gt.ne
      · exact absurd hxy (by simp)
    · exact absurd hxy (by simp)
    · exact absurd hxy (by simp)
    · cases ay
      · exact absurd hxy (by simp)
      · rw [neighborSum_bistar_leaf_right]; exact hwt_gt.ne
    · exact absurd hxy (by simp)
    · exact absurd hxy (by simp)
  have hf : (bistar m n).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective hbnd hinj, hproper⟩
  have hw_sub : (bistar m n).localDistanceWeightSet f ⊆
      {1, 2, (bistar m n).neighborSum f (Sum.inl false),
        (bistar m n).neighborSum f (Sum.inl true)} := by
    rintro c ⟨v, rfl⟩
    rcases v with (a | (i | j))
    · cases a <;> simp
    · rw [neighborSum_bistar_leaf_left]; simp [f]
    · rw [neighborSum_bistar_leaf_right]; simp [f]
  have hnc : ((bistar m n).localDistanceWeightSet f).ncard ≤ 4 := by
    have h4 : ({1, 2, (bistar m n).neighborSum f (Sum.inl false),
        (bistar m n).neighborSum f (Sum.inl true)} : Set ℕ).ncard ≤ 4 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))))
    exact (Set.ncard_le_ncard hw_sub (Set.toFinite _)).trans h4
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf).trans
    (Nat.cast_le.mpr hnc)

/-- Every bistar graph `bistar m n` with `1 ≤ m` and `1 ≤ n` has local distance antimagic
chromatic number `4`. -/
theorem localDistanceAntimagicChromaticNumber_bistar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bistar m n).localDistanceAntimagicChromaticNumber = 4 := by
  refine le_antisymm ?_ ?_
  · rcases le_total m n with hmn | hnm
    · exact bistar_localDistanceAntimagicChromaticNumber_le_of_le hm hmn
    · rw [(bistarCommIso m n).localDistanceAntimagicChromaticNumber_eq]
      exact bistar_localDistanceAntimagicChromaticNumber_le_of_le hn hnm
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    let i₀ : Fin m := ⟨0, hm⟩
    let j₀ : Fin n := ⟨0, hn⟩
    let w := (bistar m n).neighborSum f
    let a₁ : ℕ := w (Sum.inr (Sum.inl i₀))
    let a₂ : ℕ := w (Sum.inr (Sum.inr j₀))
    let b₁ : ℕ := w (Sum.inl false)
    let b₂ : ℕ := w (Sum.inl true)
    have ha₁_eq : a₁ = f (Sum.inl false) := neighborSum_bistar_leaf_left m n f i₀
    have ha₂_eq : a₂ = f (Sum.inl true) := neighborSum_bistar_leaf_right m n f j₀
    have ha12 : a₁ ≠ a₂ := fun h ↦ by
      rw [ha₁_eq, ha₂_eq] at h
      exact Bool.false_ne_true (Sum.inl.inj (hf.injective h))
    have ha1b1 : a₁ ≠ b₁ := hf.neighborSum_ne (bistar_adj_leafLeft_inl m n i₀ false |>.mpr rfl)
    have ha2b2 : a₂ ≠ b₂ := hf.neighborSum_ne (bistar_adj_leafRight_inl m n j₀ true |>.mpr rfl)
    have hb12 : b₁ ≠ b₂ :=
      hf.neighborSum_ne (bistar_adj_inl m n false true |>.mpr Bool.false_ne_true)
    have ha1b2 : a₁ ≠ b₂ := by
      have hlt : f (Sum.inl false) < b₂ := by
        dsimp [b₂, w]
        rw [neighborSum_bistar_center_true]
        have hj : 1 ≤ f (Sum.inr (Sum.inr j₀)) := hf.one_le _
        have hle : f (Sum.inr (Sum.inr j₀)) ≤ ∑ j : Fin n, f (Sum.inr (Sum.inr j)) :=
          Finset.single_le_sum (f := fun j : Fin n ↦ f (Sum.inr (Sum.inr j)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
        omega
      rw [ha₁_eq]; exact hlt.ne
    have ha2b1 : a₂ ≠ b₁ := by
      have hlt : f (Sum.inl true) < b₁ := by
        dsimp [b₁, w]
        rw [neighborSum_bistar_center_false]
        have hi : 1 ≤ f (Sum.inr (Sum.inl i₀)) := hf.one_le _
        have hle : f (Sum.inr (Sum.inl i₀)) ≤ ∑ i : Fin m, f (Sum.inr (Sum.inl i)) :=
          Finset.single_le_sum (f := fun i : Fin m ↦ f (Sum.inr (Sum.inl i)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      rw [ha₂_eq]; exact hlt.ne
    have hsub : ({a₁, a₂, b₁, b₂} : Set ℕ) ⊆ (bistar m n).localDistanceWeightSet f := by
      rintro c (rfl | rfl | rfl | rfl)
      · exact mem_localDistanceWeightSet_iff.mpr ⟨Sum.inr (Sum.inl i₀), rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨Sum.inr (Sum.inr j₀), rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨Sum.inl false, rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨Sum.inl true, rfl⟩
    have hfin : ((bistar m n).localDistanceWeightSet f).Finite := by
      rw [localDistanceWeightSet_def]; exact Set.finite_range _
    have h4 : ({a₁, a₂, b₁, b₂} : Set ℕ).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [ha2b2, ha2b1]) (Set.toFinite _),
        Set.ncard_pair hb12]
    exact Nat.cast_le.mpr (h4.symm.trans_le (Set.ncard_le_ncard hsub hfin))

end Families

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma neighborSum_pathGraph_three (f : Fin 3 → ℕ) (v : Fin 3) :
    (pathGraph 3).neighborSum f v = match v with
      | 0 => f 1
      | 1 => f 0 + f 2
      | 2 => f 1 := by
  have hsum : (pathGraph 3).neighborSum f v =
      ∑ w : Fin 3, if (pathGraph 3).Adj v w then f w else 0 := by
    rw [neighborSum_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext w; simp [mem_neighborFinset]
  rw [hsum]
  fin_cases v <;> simp [Fin.sum_univ_three, pathGraph_adj]

/-- Positive witness on `pathGraph 3`: `![2, 1, 3]` is a local distance antimagic labeling with
vertex weights `1, 5, 1`. -/
theorem pathGraph_three_isLocalDistanceAntimagicLabeling :
    (pathGraph 3).IsLocalDistanceAntimagicLabeling ![2, 1, 3] := by
  rw [isLocalDistanceAntimagicLabeling_iff]
  refine ⟨bijOn_Icc_of_injective ?_ ?_, fun u v huv ↦ ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all
  · rw [neighborSum_pathGraph_three, neighborSum_pathGraph_three]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

/-- Exact optimal witness on `pathGraph 3`: `(pathGraph 3).localDistanceAntimagicChromaticNumber`
equals `2`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_three :
    (pathGraph 3).localDistanceAntimagicChromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hw : (pathGraph 3).localDistanceWeightSet ![2, 1, 3] ⊆ {1, 5} := by
      rintro c ⟨v, rfl⟩
      rw [neighborSum_pathGraph_three]
      fin_cases v <;> simp
    have hnc : ((pathGraph 3).localDistanceWeightSet ![2, 1, 3]).ncard ≤ 2 :=
      (Set.ncard_le_ncard hw (Set.toFinite _)).trans (Set.ncard_pair (by decide : 1 ≠ 5)).le
    exact (localDistanceAntimagicChromaticNumber_le_of_labeling
      pathGraph_three_isLocalDistanceAntimagicLabeling).trans (Nat.cast_le.mpr hnc)
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro f hf
    have hne : (pathGraph 3).neighborSum f 0 ≠ (pathGraph 3).neighborSum f 1 :=
      hf.neighborSum_ne (by decide)
    have hsub : ({(pathGraph 3).neighborSum f 0, (pathGraph 3).neighborSum f 1} : Set ℕ) ⊆
        (pathGraph 3).localDistanceWeightSet f := by
      rintro c (rfl | rfl)
      · exact mem_localDistanceWeightSet_iff.mpr ⟨0, rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨1, rfl⟩
    have hfin : ((pathGraph 3).localDistanceWeightSet f).Finite := by
      rw [localDistanceWeightSet_def]; exact Set.finite_range _
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair hne] at hle
    exact Nat.cast_le.mpr hle

/-- Separation witness on `pathGraph 3`: `![1, 3, 2]` is a distance magic labeling (all weights
equal `3`), hence not a local distance antimagic labeling. -/
theorem pathGraph_three_distanceMagic_not_localDistanceAntimagic :
    (pathGraph 3).IsDistanceMagicLabeling ![1, 3, 2] ∧
      ¬ (pathGraph 3).IsLocalDistanceAntimagicLabeling ![1, 3, 2] := by
  refine ⟨pathGraph_three_isDistanceMagicLabeling, fun hf ↦ ?_⟩
  have hne : (pathGraph 3).neighborSum ![1, 3, 2] 0 ≠
      (pathGraph 3).neighborSum ![1, 3, 2] 1 :=
    hf.neighborSum_ne (by decide)
  rw [neighborSum_pathGraph_three, neighborSum_pathGraph_three] at hne
  exact hne (by decide)

/-- Negative witness on `pathGraph 4`: `![1, 3, 2, 4]` is not a local distance antimagic labeling
since adjacent vertices `0` and `1` both receive weight `3`. -/
theorem not_isLocalDistanceAntimagicLabeling_pathGraph_four :
    ¬ (pathGraph 4).IsLocalDistanceAntimagicLabeling ![1, 3, 2, 4] := by
  intro hf
  have hsum : ∀ v : Fin 4, (pathGraph 4).neighborSum ![1, 3, 2, 4] v =
      ∑ w : Fin 4, if (pathGraph 4).Adj v w then ![1, 3, 2, 4] w else 0 := fun v ↦ by
    rw [neighborSum_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext w; simp [mem_neighborFinset]
  have hne := hf.neighborSum_ne (by decide : (pathGraph 4).Adj 0 1)
  rw [hsum 0, hsum 1] at hne
  revert hne
  simp [Fin.sum_univ_four, pathGraph_adj]

/-- Exact value witness on `⊤ : SimpleGraph (Fin 3)`:
`(⊤ : SimpleGraph (Fin 3)).localDistanceAntimagicChromaticNumber = 3`. -/
theorem localDistanceAntimagicChromaticNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).localDistanceAntimagicChromaticNumber = 3 := by
  simpa using localDistanceAntimagicChromaticNumber_top (V := Fin 3)

end Witnesses

end SimpleGraph
