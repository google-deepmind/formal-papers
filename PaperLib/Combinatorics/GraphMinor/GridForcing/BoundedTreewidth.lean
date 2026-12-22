module

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking

/-!
# Grid Packing, Bounded-Treewidth Minor Erdős–Pósa Theorem, and Conditional Assembly

This module establishes the (under standard Lean axioms) bounded-treewidth Minor Erdős–Pósa theorem
for arbitrary
(connected or disconnected) finite pattern graphs `H`, together with explicit rectangular-grid
minor packing and conditional assembly from any excluded-grid treewidth bound:

1. **Rectangular-grid minor packing (`SimpleGraph.hasMinorPacking_rectGridGraph_mul`,
   `SimpleGraph.hasMinorPacking_of_isMinor_rectGridGraph`)**: partitioning the `k * r` rows of
   `Combinatorics.Grid.rectGridGraph (k * r) r` into `k` disjoint horizontal strips of `r` rows
   yields `k` vertex-disjoint copies of `rectGridGraph r r`, lifting any `H`-minor of
   `rectGridGraph r r` to a `k`-packing in any graph containing `rectGridGraph (k * r) (k * r)`.
2. **Connected bounded-treewidth Erdős–Pósa theorem
   (`SimpleGraph.hasMinorPacking_or_exists_hitting_of_connected_of_treewidth_le`)**: by induction
   on `k`, choosing a deepest rooted subtree of a width-`≤ w` tree decomposition containing an
   `H`-minor yields either a `k`-packing of `H` or a hitting set of cardinality at most
   `(k - 1) * (w + 1)`.
3. **General bounded-treewidth Erdős–Pósa theorem
   (`SimpleGraph.exists_hitting_bound_of_treewidth_le`)**: for every finite pattern graph `H`
   (not necessarily connected) and treewidth bound `w`, using Robertson–Seymour weighted balanced
   separators
   (`PaperLib.SimpleGraph.Bramble.exists_isWeightedBalancedSeparator_le_treewidth_add_one`) to
   recurse over connected components of `H` produces a bounding function `f : ℕ → ℕ` for
   packing-covering duality on all finite host graphs of treewidth at most `w`.
4. **Conditional Erdős–Pósa assembly
   (`SimpleGraph.hasMinorErdosPosaProperty_of_isMinor_rectGridGraph_of_excludedGrid`)**: any
   finite minor `H` of a square grid satisfies `SimpleGraph.HasMinorErdosPosaProperty.{0} H`
   conditionally on an excluded-grid treewidth bound.

## Main declarations

* `SimpleGraph.hasMinorPacking_rectGridGraph_mul`
* `SimpleGraph.hasMinorPacking_of_isMinor_rectGridGraph`
* `SimpleGraph.hasMinorPacking_or_exists_hitting_of_connected_of_treewidth_le`
* `SimpleGraph.exists_hitting_bound_of_treewidth_le`
* `SimpleGraph.hasMinorErdosPosaProperty_of_isMinor_rectGridGraph_of_excludedGrid`
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph.Bramble

/-! ### Grid packing lemmas -/

section GridPacking

private lemma isMinorModel_singleton_of_injective_of_adj {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : Function.Injective f)
    (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsMinorModel H G (fun u ↦ {f u}) := by
  refine (isMinorModel_iff H G _).mpr ⟨fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_, ?_, ?_⟩
  · exact (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩
  · intro u v hne
    exact Set.disjoint_singleton.mpr (hf.ne hne)
  · intro u v huv
    exact ⟨f u, Set.mem_singleton (f u), f v, Set.mem_singleton (f v), hadj huv⟩

/-- Partitioning `k * r` rows into `k` disjoint horizontal strips of `r` rows produces a
`k`-packing of `r × r` rectangular grid minors inside the `(k * r) × r` rectangular grid. -/
theorem hasMinorPacking_rectGridGraph_mul (r k : ℕ) :
    HasMinorPacking (Combinatorics.Grid.rectGridGraph r r)
      (Combinatorics.Grid.rectGridGraph (k * r) r) k := by
  let emb (i : Fin k) (u : Fin r × Fin r) : Fin (k * r) × Fin r :=
    (⟨i.val * r + u.1.val, by
      have h1 : i.val * r + u.1.val < (i.val + 1) * r := by
        rw [Nat.add_one_mul]
        exact Nat.add_lt_add_left u.1.isLt (i.val * r)
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right r i.isLt)⟩, u.2)
  have hemb_inj : ∀ {i₁ i₂ : Fin k} {u₁ u₂ : Fin r × Fin r},
      emb i₁ u₁ = emb i₂ u₂ → i₁ = i₂ ∧ u₁ = u₂ := by
    intro i₁ i₂ u₁ u₂ heq
    have hrow : i₁.val * r + u₁.1.val = i₂.val * r + u₂.1.val :=
      congrArg (fun p : Fin (k * r) × Fin r ↦ p.1.val) heq
    have hcol : u₁.2 = u₂.2 := congrArg (fun p : Fin (k * r) × Fin r ↦ p.2) heq
    have hi_eq : i₁.val = i₂.val := by
      rcases lt_trichotomy i₁.val i₂.val with hlt | he | hgt
      · have h1 : (i₁.val + 1) * r ≤ i₂.val * r := Nat.mul_le_mul_right r hlt
        have h2 : i₁.val * r + u₁.1.val < (i₁.val + 1) * r := by
          rw [Nat.add_one_mul]
          exact Nat.add_lt_add_left u₁.1.isLt _
        omega
      · exact he
      · have h1 : (i₂.val + 1) * r ≤ i₁.val * r := Nat.mul_le_mul_right r hgt
        have h2 : i₂.val * r + u₂.1.val < (i₂.val + 1) * r := by
          rw [Nat.add_one_mul]
          exact Nat.add_lt_add_left u₂.1.isLt _
        omega
    have hu1 : u₁.1 = u₂.1 := Fin.ext (by rw [hi_eq] at hrow; omega)
    exact ⟨Fin.ext hi_eq, Prod.ext hu1 hcol⟩
  refine (hasMinorPacking_iff _ _ _).mpr ⟨fun i u ↦ {emb i u}, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine isMinorModel_singleton_of_injective_of_adj
      (fun u₁ u₂ h ↦ (hemb_inj h).2) fun u v hadj ↦ ?_
    rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def] at hadj ⊢
    have hsub : ((emb i u).1.val : ℤ) - ((emb i v).1.val : ℤ) = (u.1.val : ℤ) - (v.1.val : ℤ) := by
      dsimp [emb]; omega
    simpa [emb, hsub] using hadj
  · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨u₁, hu₁⟩ := mem_minorModelSupp_iff.mp hv₁
    obtain ⟨u₂, hu₂⟩ := mem_minorModelSupp_iff.mp hv₂
    exact hij
      (hemb_inj ((Set.mem_singleton_iff.mp hu₁).symm.trans (Set.mem_singleton_iff.mp hu₂))).1

/-- If `H` is a minor of the `r × r` square grid and `G` contains the `(k * r) × (k * r)` square
grid as a minor, then `G` admits a `k`-packing of `H`-minors. -/
theorem hasMinorPacking_of_isMinor_rectGridGraph {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {r k : ℕ}
    (hH : IsMinor H (Combinatorics.Grid.rectGridGraph r r))
    (hG : IsMinor (Combinatorics.Grid.rectGridGraph (k * r) (k * r)) G) :
    HasMinorPacking H G k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact HasMinorPacking.zero H G
  · exact ((hasMinorPacking_rectGridGraph_mul r k).of_isMinor_left hH).of_isMinor_right
      ((rectGridGraph_isMinor_of_le le_rfl (Nat.le_mul_of_pos_left r hk)).trans hG)

end GridPacking

/-! ### Minor-model and induced-subgraph separation helpers -/

section MinorInduceHelpers

variable {W V : Type*}

private def isoInduceUniv (G : SimpleGraph V) : G ≃g G.induce Set.univ where
  toFun v := ⟨v, trivial⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def isoInduceImage {U : Set V} (G : SimpleGraph V) (S : Set U) :
    (G.induce U).induce S ≃g G.induce (Subtype.val '' S) where
  toEquiv := Equiv.Set.image Subtype.val S Subtype.val_injective
  map_rel_iff' := Iff.rfl

private lemma isMinorModel_of_induce {H : SimpleGraph W} {G : SimpleGraph V} {U : Set V}
    {B : W → Set U} (hB : IsMinorModel H (G.induce U) B) :
    IsMinorModel H G (fun w ↦ Subtype.val '' B w) ∧
      minorModelSupp (fun w ↦ Subtype.val '' B w) ⊆ U := by
  refine ⟨(isMinorModel_iff H G _).mpr ⟨fun w ↦ (hB.nonempty w).image Subtype.val,
    fun w ↦ (isoInduceImage G (B w)).connected_iff.mp (hB.connected w),
    fun u v hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (hB.disjoint hne),
    fun {u v} hadj ↦ ?_⟩, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    exact ⟨x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩
  · rintro _ hv
    obtain ⟨w, x, -, rfl⟩ := mem_minorModelSupp_iff.mp hv
    exact x.property

private lemma isMinorModel_induce_of_subset {H : SimpleGraph W} {G : SimpleGraph V} {U : Set V}
    {B : W → Set V} (hB : IsMinorModel H G B) (hsub : minorModelSupp B ⊆ U) :
    IsMinorModel H (G.induce U) (fun w ↦ Subtype.val ⁻¹' B w) := by
  have hBsub (w : W) : B w ⊆ U := (Set.subset_iUnion B w).trans hsub
  have himg (w : W) : Subtype.val '' (Subtype.val ⁻¹' B w : Set U) = B w := by
    ext v
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hBsub w hv⟩, hv, rfl⟩⟩
  refine (isMinorModel_iff H (G.induce U) _).mpr ⟨fun w ↦ ?_, fun w ↦ ?_, fun u v hne ↦ ?_,
    fun {u v} hadj ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hB.nonempty w
    exact ⟨⟨x, hBsub w hx⟩, hx⟩
  · exact (isoInduceImage G (Subtype.val ⁻¹' B w)).connected_iff.mpr
      (by rw [himg w]; exact hB.connected w)
  · refine Set.disjoint_left.mpr fun x hxu hxv ↦ Set.disjoint_left.mp (hB.disjoint hne) hxu hxv
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    exact ⟨⟨x, hBsub u hx⟩, hx, ⟨y, hBsub v hy⟩, hy, hxy⟩

private lemma connected_minorModelSupp {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (hB : IsMinorModel H G B) (hH : H.Connected) :
    (G.induce (minorModelSupp B)).Connected := by
  have huniv : (H.induce Set.univ).Connected := (isoInduceUniv H).connected_iff.mp hH
  have hconn := hB.connected_biUnion huniv
  have heq : (⋃ w ∈ (Set.univ : Set W), B w) = minorModelSupp B := by
    ext v; simp [mem_minorModelSupp_iff]
  rwa [heq] at hconn

private lemma subset_left_or_right_of_connected_of_no_adj {G : SimpleGraph V} {S U₁ U₂ : Set V}
    (hsub : S ⊆ U₁ ∪ U₂)
    (hno : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v) (hconn : (G.induce S).Connected) :
    S ⊆ U₁ ∨ S ⊆ U₂ := by
  have walk_stay {A B : Set V} (hAB : S ⊆ A ∪ B) (hnoAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
      ∀ {a b : S} (_ : (G.induce S).Walk a b), a.val ∈ A → b.val ∈ A := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y _ hadj _ ih =>
      have hy : y.val ∈ A := (hAB y.property).resolve_right fun hyB ↦ hnoAB x.val ha y.val hyB hadj
      exact ih hy
  obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
  rcases hsub hv₀ with hv₁ | hv₂
  · left
    intro v hv
    obtain ⟨p⟩ := hconn.preconnected ⟨v₀, hv₀⟩ ⟨v, hv⟩
    exact walk_stay hsub hno p hv₁
  · right
    intro v hv
    obtain ⟨p⟩ := hconn.preconnected ⟨v₀, hv₀⟩ ⟨v, hv⟩
    have hsub' : S ⊆ U₂ ∪ U₁ := by simpa [Set.union_comm] using hsub
    have hno' : ∀ u ∈ U₂, ∀ v ∈ U₁, ¬ G.Adj u v := fun u hu v hv hadj ↦ hno v hv u hu hadj.symm
    exact walk_stay hsub' hno' p hv₂

private lemma isMinor_induce_left_or_right_of_connected {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : H.Connected) {U₁ U₂ : Set V}
    (hno : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v) (hmin : IsMinor H (G.induce (U₁ ∪ U₂))) :
    IsMinor H (G.induce U₁) ∨ IsMinor H (G.induce U₂) := by
  obtain ⟨B, hB⟩ := (isMinor_iff H _).mp hmin
  obtain ⟨hB', hsub⟩ := isMinorModel_of_induce hB
  rcases subset_left_or_right_of_connected_of_no_adj hsub hno
    (connected_minorModelSupp hB' hH) with h₁ | h₂
  · exact Or.inl ⟨_, isMinorModel_induce_of_subset hB' h₁⟩
  · exact Or.inr ⟨_, isMinorModel_induce_of_subset hB' h₂⟩

private lemma hasMinorPacking_add_of_disjoint {H : SimpleGraph W} {G : SimpleGraph V}
    {U₁ U₂ : Set V} {k₁ k₂ : ℕ} (hdisj : Disjoint U₁ U₂)
    (h₁ : HasMinorPacking H (G.induce U₁) k₁) (h₂ : HasMinorPacking H (G.induce U₂) k₂) :
    HasMinorPacking H G (k₁ + k₂) := by
  obtain ⟨B₁, hB₁, hd₁⟩ := (hasMinorPacking_iff _ _ _).mp h₁
  obtain ⟨B₂, hB₂, hd₂⟩ := (hasMinorPacking_iff _ _ _).mp h₂
  let M : Fin (k₁ + k₂) → W → Set V :=
    Fin.addCases (fun i w ↦ Subtype.val '' B₁ i w) (fun j w ↦ Subtype.val '' B₂ j w)
  have hM_left (i : Fin k₁) : M (Fin.castAdd k₂ i) = fun w ↦ Subtype.val '' B₁ i w :=
    Fin.addCases_left i
  have hM_right (j : Fin k₂) : M (Fin.natAdd k₁ j) = fun w ↦ Subtype.val '' B₂ j w :=
    Fin.addCases_right j
  have hsupp_left (i : Fin k₁) :
      minorModelSupp (fun w ↦ Subtype.val '' B₁ i w) = Subtype.val '' minorModelSupp (B₁ i) := by
    ext v
    simp only [mem_minorModelSupp_iff, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact exists_comm
  have hsupp_right (j : Fin k₂) :
      minorModelSupp (fun w ↦ Subtype.val '' B₂ j w) = Subtype.val '' minorModelSupp (B₂ j) := by
    ext v
    simp only [mem_minorModelSupp_iff, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact exists_comm
  refine (hasMinorPacking_iff _ _ _).mpr ⟨M, fun idx ↦ ?_, fun a b hab ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [hM_left i]; exact (isMinorModel_of_induce (hB₁ i)).1
    · rw [hM_right j]; exact (isMinorModel_of_induce (hB₂ j)).1
  · refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b) a hab
    · intro hne
      rw [hM_left i₁, hM_left i₂, hsupp_left i₁, hsupp_left i₂]
      exact Set.disjoint_image_of_injective Subtype.val_injective
        (hd₁ fun h ↦ hne (congrArg (Fin.castAdd k₂) h))
    · intro _
      rw [hM_left i₁, hM_right j₂]
      exact hdisj.mono (isMinorModel_of_induce (hB₁ i₁)).2 (isMinorModel_of_induce (hB₂ j₂)).2
    · intro _
      rw [hM_right j₁, hM_left i₂]
      exact hdisj.symm.mono (isMinorModel_of_induce (hB₂ j₁)).2 (isMinorModel_of_induce (hB₁ i₂)).2
    · intro hne
      rw [hM_right j₁, hM_right j₂, hsupp_right j₁, hsupp_right j₂]
      exact Set.disjoint_image_of_injective Subtype.val_injective
        (hd₂ fun h ↦ hne (congrArg (Fin.natAdd k₁) h))

end MinorInduceHelpers

/-! ### Connected bounded-treewidth Erdős–Pósa theorem -/

section ConnectedBoundedTreewidth

variable {I W V : Type*}

private noncomputable def treePath {T : SimpleGraph I} (hT : T.IsTree) (u v : I) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma treePath_isPath {T : SimpleGraph I} (hT : T.IsTree) (u v : I) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma eq_treePath {T : SimpleGraph I} (hT : T.IsTree) {u v : I} {p : T.Walk u v}
    (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).unique hp (treePath_isPath hT u v)

private def rootedSubtree {T : SimpleGraph I} (hT : T.IsTree) (r t : I) : Set I :=
  {s : I | t ∈ (treePath hT r s).support}

private noncomputable def treeDepth {T : SimpleGraph I} (hT : T.IsTree) (r t : I) : ℕ :=
  (treePath hT r t).length

private lemma mem_treePath_of_mem_rootedSubtree_of_notMem {T : SimpleGraph I} (hT : T.IsTree)
    {r t a b : I} (ha : a ∈ rootedSubtree hT r t) (hb : b ∉ rootedSubtree hT r t) :
    t ∈ (treePath hT a b).support := by
  classical
  by_contra hnot
  let w : T.Walk r a := (treePath hT r b).append (treePath hT a b).reverse
  have heq : w.toPath.val = treePath hT r a := eq_treePath hT w.toPath.property
  have ht_mem : t ∈ w.support := w.support_toPath_subset_support (heq.symm ▸ ha)
  rcases (Walk.mem_support_append_iff _ _).mp ht_mem with h1 | h2
  · exact hb h1
  · rw [Walk.support_reverse, List.mem_reverse] at h2
    exact hnot h2

private lemma isPath_concat_of_notMem {G : SimpleGraph I} {u v c : I} {p : G.Walk u v}
    (hp : p.IsPath) (hadj : G.Adj v c) (hc : c ∉ p.support) :
    (p.concat hadj).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
  refine ⟨hp.support_nodup, List.nodup_singleton c, fun a ha b hb ↦ ?_⟩
  rintro rfl
  exact hc (List.mem_singleton.mp hb ▸ ha)

private lemma exists_child_of_mem_rootedSubtree_ne {T : SimpleGraph I} (hT : T.IsTree)
    {r t s : I} (hs : s ∈ rootedSubtree hT r t) (hne : s ≠ t) :
    ∃ (c : I) (hadj : T.Adj t c),
      treePath hT r c = (treePath hT r t).concat hadj ∧
      treeDepth hT r c = treeDepth hT r t + 1 ∧
      s ∈ rootedSubtree hT r c := by
  classical
  let p := treePath hT r s
  have hp : p.IsPath := treePath_isPath hT r s
  have ht : t ∈ p.support := hs
  cases hdrop : p.dropUntil t ht with
  | nil => exact (hne rfl).elim
  | @cons _ c _ hadj q =>
    have htake : p.takeUntil t ht = treePath hT r t := eq_treePath hT (hp.takeUntil ht)
    have hc_drop : c ∈ (p.dropUntil t ht).support := by
      rw [hdrop, Walk.support_cons]
      exact List.mem_cons_of_mem _ q.start_mem_support
    have hc_not_take : c ∉ (p.takeUntil t ht).support := fun hc_take ↦ by
      have hwa : ((p.takeUntil t ht).append (p.dropUntil t ht)).IsPath :=
        (p.take_spec ht).symm ▸ hp
      exact hwa.ne_of_mem_support_of_append hadj.ne.symm hc_take hc_drop rfl
    have hc_not_rt : c ∉ (treePath hT r t).support := htake ▸ hc_not_take
    have hrc : treePath hT r c = (treePath hT r t).concat hadj :=
      (eq_treePath hT (isPath_concat_of_notMem (treePath_isPath hT r t) hadj hc_not_rt)).symm
    refine ⟨c, hadj, hrc, ?_, p.support_dropUntil_subset_support ht hc_drop⟩
    simp only [treeDepth, hrc, Walk.length_concat]

private lemma mem_rootedSubtree_child_of_adj {T : SimpleGraph I} (hT : T.IsTree)
    {r t c : I} {hadj_tc : T.Adj t c} (hrc : treePath hT r c = (treePath hT r t).concat hadj_tc)
    {a b : I} (ha : a ∈ rootedSubtree hT r c) (hab : T.Adj a b) (hbt : b ≠ t) :
    b ∈ rootedSubtree hT r c := by
  classical
  let p := treePath hT r a
  have hp : p.IsPath := treePath_isPath hT r a
  by_cases hb : b ∈ p.support
  · have htake : p.takeUntil b hb = treePath hT r b := eq_treePath hT (hp.takeUntil hb)
    have hstep_path : (Walk.cons hab.symm Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by
        rw [Walk.support_nil, List.mem_singleton]
        exact hab.ne.symm)
    have hdrop_eq : p.dropUntil b hb = Walk.cons hab.symm Walk.nil :=
      (hT.existsUnique_path b a).unique (hp.dropUntil hb) hstep_path
    have hp_eq : p = (p.takeUntil b hb).concat hab.symm := by
      have hspec := p.take_spec hb
      rw [hdrop_eq, ← Walk.concat_eq_append] at hspec
      exact hspec.symm
    have hc_mem : c ∈ ((p.takeUntil b hb).concat hab.symm).support := hp_eq ▸ ha
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hc_mem
    rcases hc_mem with hc_take | rfl
    · change c ∈ (treePath hT r b).support
      rwa [← htake]
    · have hsupp : (p.takeUntil b hb).support ++ [c] = (treePath hT r t).support ++ [c] := by
        have hpeq : (p.takeUntil b hb).concat hab.symm = (treePath hT r t).concat hadj_tc :=
          hp_eq.symm.trans hrc
        simpa [Walk.support_concat] using congrArg Walk.support hpeq
      have hsupp' : (p.takeUntil b hb).support = (treePath hT r t).support :=
        List.append_cancel_right hsupp
      have hlast1 := (p.takeUntil b hb).getLast_support
      have hlast2 := (treePath hT r t).getLast_support
      have hbt_eq : b = t := by
        rw [← hlast1, ← hlast2]
        congr 1
      exact (hbt hbt_eq).elim
  · have hrb : treePath hT r b = p.concat hab :=
      (eq_treePath hT (isPath_concat_of_notMem hp hab hb)).symm
    change c ∈ (treePath hT r b).support
    rw [hrb, Walk.support_concat]
    exact List.mem_append_left _ ha

private lemma mem_rootedSubtree_child_of_walk {T : SimpleGraph I} (hT : T.IsTree)
    {r t c : I} {hadj_tc : T.Adj t c} (hrc : treePath hT r c = (treePath hT r t).concat hadj_tc)
    {a b : I} (q : T.Walk a b) (ha : a ∈ rootedSubtree hT r c) (ht : t ∉ q.support) :
    b ∈ rootedSubtree hT r c := by
  induction q with
  | nil => exact ha
  | @cons x y _ hxy q' ih =>
    have hy_ne : y ≠ t := fun h ↦
      ht (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x (h ▸ q'.start_mem_support))
    have ht' : t ∉ q'.support := fun h ↦
      ht (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x h)
    exact ih (mem_rootedSubtree_child_of_adj hT hrc ha hxy hy_ne) ht'

private lemma hasMinorPacking_or_exists_hitting_of_connected_aux
    {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (w : ℕ) :
    ∀ k : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V), G.treewidth ≤ w →
      HasMinorPacking H G (k + 1) ∨
        ∃ X : Set V, X.ncard ≤ k * (w + 1) ∧ ¬ IsMinor H (G.induce Xᶜ) := by
  intro k
  induction k with
  | zero =>
    intro V _ G _
    by_cases hm : IsMinor H G
    · exact Or.inl ((hasMinorPacking_one_iff H G).mpr hm)
    · exact Or.inr ⟨∅, by simp, fun h ↦ hm (h.trans (isMinor_induce G ∅ᶜ))⟩
  | succ k ih =>
    intro V _ G htw
    classical
    by_cases hm : IsMinor H G
    · obtain ⟨n, T, Xbag, hTD, hbags⟩ := treewidth_le_iff_hasTreewidthLe.mp htw
      have hT : T.IsTree := hTD.isTree
      obtain ⟨r⟩ := hT.connected.nonempty
      let Vsub (s : Fin n) : Set V := ⋃ a ∈ rootedSubtree hT r s, Xbag a
      have hVr : Vsub r = Set.univ := by
        ext v
        simp only [Vsub, rootedSubtree, Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨a, ha⟩ := hTD.exists_mem_of_vertex v
        exact ⟨a, (treePath hT r a).start_mem_support, ha⟩
      have hm_r : IsMinor H (G.induce (Vsub r)) := by
        rw [hVr]
        exact (isoInduceUniv G).isMinor_congr_right.mp hm
      let P : Finset (Fin n) := Finset.univ.filter (fun s ↦ IsMinor H (G.induce (Vsub s)))
      have hrP : r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hm_r⟩
      obtain ⟨t, htP, htmax⟩ := Finset.exists_max_image P (treeDepth hT r) ⟨r, hrP⟩
      have ht_minor : IsMinor H (G.induce (Vsub t)) := (Finset.mem_filter.mp htP).2
      let S : Set V := Xbag t
      let U : Set V := Vsub t \ S
      let R : Set V := (Vsub t)ᶜ
      have hS_sub : S ⊆ Vsub t := fun v hv ↦
        Set.mem_biUnion (show t ∈ rootedSubtree hT r t from (treePath hT r t).end_mem_support) hv
      have hno_edge : ∀ u ∈ U, ∀ v ∈ R, ¬ G.Adj u v := by
        intro u hu v hv hadj
        obtain ⟨s, hus, hvs⟩ := hTD.exists_bag_of_adj hadj
        by_cases hs : s ∈ rootedSubtree hT r t
        · exact hv (Set.mem_biUnion hs hvs)
        · obtain ⟨s', hs', hus'⟩ := Set.mem_iUnion₂.mp hu.1
          have ht_on : t ∈ (treePath hT s' s).support :=
            mem_treePath_of_mem_rootedSubtree_of_notMem hT hs' hs
          have huS : u ∈ Xbag t :=
            (hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber u))
              hus' hus (treePath_isPath hT s' s) ht_on
          exact hu.2 huS
      have hno_minor_U : ¬ IsMinor H (G.induce U) := by
        intro hminU
        obtain ⟨B, hB⟩ := (isMinor_iff H _).mp hminU
        obtain ⟨hB', hBsub⟩ := isMinorModel_of_induce hB
        let M : Set V := minorModelSupp (fun w ↦ Subtype.val '' B w)
        have hMconn : (G.induce M).Connected := connected_minorModelSupp hB' hH
        let F : Set (Fin n) := bagFiber Xbag M
        have hFconn : (T.induce F).Connected := hTD.connected_bagFiber hMconn
        have ht_notF : t ∉ F := by
          rintro ⟨v, hvS, hvM⟩
          exact (hBsub hvM).2 hvS
        have hF_sub : F ⊆ rootedSubtree hT r t := by
          rintro s ⟨v, hvs, hvM⟩
          by_contra hs_not
          obtain ⟨s', hs', hvs'⟩ := Set.mem_iUnion₂.mp (hBsub hvM).1
          have ht_on : t ∈ (treePath hT s' s).support :=
            mem_treePath_of_mem_rootedSubtree_of_notMem hT hs' hs_not
          have hvS : v ∈ Xbag t :=
            (hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
              hvs' hvs (treePath_isPath hT s' s) ht_on
          exact (hBsub hvM).2 hvS
        obtain ⟨⟨s₀, hs₀F⟩⟩ := hFconn.nonempty
        have hs₀_ne : s₀ ≠ t := fun heq ↦ ht_notF (heq ▸ hs₀F)
        obtain ⟨c, hadj_tc, hrc, hdepth_c, hs₀_c⟩ :=
          exists_child_of_mem_rootedSubtree_ne hT (hF_sub hs₀F) hs₀_ne
        have hF_sub_c : F ⊆ rootedSubtree hT r c := by
          intro s hsF
          obtain ⟨q⟩ := hFconn.preconnected ⟨s₀, hs₀F⟩ ⟨s, hsF⟩
          let ι : T.induce F →g T := { toFun := Subtype.val, map_rel' := fun h ↦ h }
          have ht_not_q : t ∉ (q.map ι).support := by
            intro hmem
            rw [Walk.support_map] at hmem
            obtain ⟨z, -, hzt⟩ := List.mem_map.mp hmem
            exact ht_notF (hzt ▸ z.property)
          exact mem_rootedSubtree_child_of_walk hT hrc (q.map ι) hs₀_c ht_not_q
        have hM_sub_Vc : M ⊆ Vsub c := by
          intro v hvM
          obtain ⟨s, hvs⟩ := hTD.exists_mem_of_vertex v
          have hsF : s ∈ F := ⟨v, hvs, hvM⟩
          exact Set.mem_biUnion (hF_sub_c hsF) hvs
        have hc_minor : IsMinor H (G.induce (Vsub c)) :=
          ⟨_, isMinorModel_induce_of_subset hB' hM_sub_Vc⟩
        have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_minor⟩
        have hle := htmax c hcP
        omega
      have htwR : (G.induce R).treewidth ≤ w := (isMinor_induce G R).treewidth_le.trans htw
      rcases ih (G.induce R) htwR with hpackR | ⟨Y, hYcard, hYfree⟩
      · left
        have hpack_t : HasMinorPacking H (G.induce (Vsub t)) 1 :=
          (hasMinorPacking_one_iff H _).mpr ht_minor
        have hcomb := hasMinorPacking_add_of_disjoint (disjoint_compl_right : Disjoint (Vsub t) R)
          hpack_t hpackR
        rwa [Nat.add_comm] at hcomb
      · right
        let X : Set V := S ∪ Subtype.val '' Y
        have hXcard : X.ncard ≤ (k + 1) * (w + 1) := by
          have h1 : X.ncard ≤ S.ncard + (Subtype.val '' Y).ncard := Set.ncard_union_le S _
          have h2 : (Subtype.val '' Y).ncard = Y.ncard :=
            Set.ncard_image_of_injective Y Subtype.val_injective
          have h3 : S.ncard ≤ w + 1 := (hbags t).2
          rw [h2] at h1
          nlinarith
        have hXcompl : Xᶜ = U ∪ (R \ Subtype.val '' Y) := by
          ext v
          by_cases hv : v ∈ Vsub t
          · have hvR : v ∉ R := fun h ↦ h hv
            have hvY : v ∉ Subtype.val '' Y := fun ⟨x, _, hx⟩ ↦ hvR (hx ▸ x.property)
            simp [X, U, hv, hvR, hvY]
          · have hvR : v ∈ R := hv
            have hvS : v ∉ S := fun h ↦ hv (hS_sub h)
            have hvU : v ∉ U := fun h ↦ hv h.1
            simp [X, hvR, hvS, hvU]
        have hXfree : ¬ IsMinor H (G.induce Xᶜ) := by
          intro hminX
          rw [hXcompl] at hminX
          have hnoUR : ∀ u ∈ U, ∀ v ∈ R \ Subtype.val '' Y, ¬ G.Adj u v :=
            fun u hu v hv ↦ hno_edge u hu v hv.1
          rcases isMinor_induce_left_or_right_of_connected hH hnoUR hminX with hU | hRY
          · exact hno_minor_U hU
          · let φ : G.induce (R \ Subtype.val '' Y) ≃g (G.induce R).induce Yᶜ :=
              { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, fun hxY ↦ x.property.2 ⟨⟨x.val,
                  x.property.1⟩, hxY, rfl⟩⟩
                invFun := fun y ↦ ⟨y.val.val, y.val.property, fun ⟨z, hzY, hzy⟩ ↦
                  y.property (by have : z = y.val := Subtype.ext hzy; exact this ▸ hzY)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            exact hYfree (φ.isMinor_congr_right.mp hRY)
        exact ⟨X, hXcard, hXfree⟩
    · exact Or.inr ⟨∅, by simp, fun h ↦ hm (h.trans (isMinor_induce G ∅ᶜ))⟩

/-- **Connected Bounded-Treewidth Minor Erdős–Pósa Theorem**: if `H` is a connected finite simple
graph and `G` is a finite simple graph with `G.treewidth ≤ w`, then for every `k ≥ 1`, either
`G` contains `k` pairwise vertex-disjoint `H`-minor models or there exists a vertex set `X` of
cardinality at most `(k - 1) * (w + 1)` hitting every `H`-minor of `G`. -/
@[nolint unusedArguments]
theorem hasMinorPacking_or_exists_hitting_of_connected_of_treewidth_le
    {W V : Type*} [Finite W] [Finite V] {H : SimpleGraph W} (hH : H.Connected)
    {G : SimpleGraph V} {w : ℕ} (htw : G.treewidth ≤ w) (k : ℕ) (hk : 1 ≤ k) :
    HasMinorPacking H G k ∨
      ∃ X : Set V, X.ncard ≤ (k - 1) * (w + 1) ∧ ¬ IsMinor H (G.induce Xᶜ) := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simpa only [hk_eq] using hasMinorPacking_or_exists_hitting_of_connected_aux hH w (k - 1) G htw

end ConnectedBoundedTreewidth

/-! ### Disconnected bounded-treewidth Erdős–Pósa theorem -/

section DisconnectedBoundedTreewidth

private def packThreshold (w k : ℕ) : ℕ → ℕ
  | 0 => k
  | 1 => k
  | c + 2 => 3 * packThreshold w k (c + 1) + 6 * (w + 1) + 6

private lemma le_packThreshold (w k : ℕ) : ∀ c : ℕ, k ≤ packThreshold w k c
  | 0 => le_rfl
  | 1 => le_rfl
  | c + 2 => by
    have ih := le_packThreshold w k (c + 1)
    simp only [packThreshold]
    omega

private lemma packThreshold_mono (w k : ℕ) {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂) :
    packThreshold w k c₁ ≤ packThreshold w k c₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    cases m with
    | zero => exact le_rfl
    | succ d =>
      simp only [packThreshold]
      omega

private lemma exists_subset_balanced_partition {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α → ℕ) (m : ℕ) (hmax : ∀ x ∈ s, 2 * a x ≤ m) :
    ∃ s₁ ⊆ s,
      s.sum a ≤ 3 * s₁.sum a ∧
      (s.sum a ≤ 3 * (s \ s₁).sum a ∨ 2 * s.sum a ≤ 2 * (s \ s₁).sum a + m) := by
  by_cases hbig : ∃ x ∈ s, s.sum a ≤ 3 * a x
  · obtain ⟨x, hxs, hxa⟩ := hbig
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hxs, by simpa using hxa, Or.inr ?_⟩
    have hsum : (s \ {x}).sum a + a x = s.sum a := by
      rw [← Finset.sum_singleton a x, Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hxs)]
    have hxle := hmax x hxs
    omega
  · push Not at hbig
    let ℱ : Finset (Finset α) := s.powerset.filter (fun u ↦ s.sum a ≤ 3 * u.sum a)
    have hsℱ : s ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self s, by omega⟩
    obtain ⟨s₁, hs₁ℱ, hmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨s, hsℱ⟩
    obtain ⟨hs₁_sub, hs₁_ge⟩ := Finset.mem_filter.mp hs₁ℱ
    rw [Finset.mem_powerset] at hs₁_sub
    refine ⟨s₁, hs₁_sub, hs₁_ge, Or.inl ?_⟩
    have hsplit : (s \ s₁).sum a + s₁.sum a = s.sum a := Finset.sum_sdiff hs₁_sub
    rcases s₁.eq_empty_or_nonempty with rfl | ⟨x, hxs₁⟩
    · simp only [Finset.sdiff_empty, Finset.sum_empty, mul_zero, Nat.le_zero] at hs₁_ge ⊢
      omega
    · have hnotℱ : s₁.erase x ∉ ℱ := fun hmem ↦ by
        have hcard_le := hmin (s₁.erase x) hmem
        have hcard_lt : (s₁.erase x).card < s₁.card := Finset.card_erase_lt_of_mem hxs₁
        omega
      have hlt_erase : 3 * (s₁.erase x).sum a < s.sum a := by
        by_contra hge
        push Not at hge
        exact hnotℱ (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x s₁).trans hs₁_sub), hge⟩)
      have hlt_x : 3 * a x < s.sum a := hbig x (hs₁_sub hxs₁)
      have hsum_s₁ : (s₁.erase x).sum a + a x = s₁.sum a := Finset.sum_erase_add s₁ a hxs₁
      omega

private lemma vertexWeightSum_indicator_eq_ncard_inter {V : Type*} [Finite V]
    (A B : Set V) [DecidablePred (· ∈ A)] :
    vertexWeightSum (fun v : V ↦ if v ∈ A then (1 : ℝ) else 0) B = ((B ∩ A).ncard : ℝ) := by
  classical
  rw [vertexWeightSum_def, Finset.sum_boole]
  congr 1
  have hcoe : (((Set.toFinite B).toFinset.filter (· ∈ A) : Finset V) : Set V) = B ∩ A := by
    ext v
    simp [Set.Finite.mem_toFinset]
  rw [← Set.ncard_coe_finset, hcoe]

private lemma connected_induce_connectedComponent_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected := by
  obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
  refine (connected_iff _).mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨w₀, hw₀⟩⟩⟩
  have hreach : H.Reachable u v :=
    ConnectedComponent.exact (((C.mem_supp_iff u).mp hu).trans ((C.mem_supp_iff v).mp hv).symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : W} (q : H.Walk a b) (ha : a ∈ C.supp),
      ∃ hb : b ∈ C.supp, (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q ha
    induction q with
    | nil => exact ⟨ha, .refl _⟩
    | @cons x y _ hadj _ ih =>
      have hy : y ∈ C.supp := by
        rw [C.mem_supp_iff] at ha ⊢
        exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans ha
      obtain ⟨hb, hrb⟩ := ih hy
      exact ⟨hb, (show (H.induce C.supp).Adj ⟨x, ha⟩ ⟨y, hy⟩ from hadj).reachable.trans hrb⟩
  exact (hwalk p hu).2

private lemma ncard_filter_hitting_le {U V : Type*} [Finite V] {m : ℕ}
    {B : Fin m → U → Set V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j))))
    (S : Set V) [DecidablePred fun j : Fin m ↦ (minorModelSupp (B j) ∩ S).Nonempty] :
    (Finset.univ.filter (fun j : Fin m ↦ (minorModelSupp (B j) ∩ S).Nonempty)).card ≤ S.ncard := by
  classical
  let J := Finset.univ.filter (fun j : Fin m ↦ (minorModelSupp (B j) ∩ S).Nonempty)
  rcases J.eq_empty_or_nonempty with hE | ⟨j₀, hj₀⟩
  · simp [J, hE]
  · have hv₀ : (minorModelSupp (B j₀) ∩ S).Nonempty := (Finset.mem_filter.mp hj₀).2
    let pick (j : Fin m) : V :=
      if h : (minorModelSupp (B j) ∩ S).Nonempty then h.some else hv₀.some
    have hpick {j : Fin m} (h : (minorModelSupp (B j) ∩ S).Nonempty) : pick j = h.some := by
      simp only [pick, h, ↓reduceDIte]
    have hmaps : ∀ j ∈ (J : Set (Fin m)), pick j ∈ S := by
      intro j hj
      have h : (minorModelSupp (B j) ∩ S).Nonempty := (Finset.mem_filter.mp hj).2
      rw [hpick h]
      exact h.some_mem.2
    have hinj : Set.InjOn pick (J : Set (Fin m)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have h₁ : (minorModelSupp (B j₁) ∩ S).Nonempty := (Finset.mem_filter.mp hj₁).2
      have h₂ : (minorModelSupp (B j₂) ∩ S).Nonempty := (Finset.mem_filter.mp hj₂).2
      have hm₁ : pick j₁ ∈ minorModelSupp (B j₁) := by rw [hpick h₁]; exact h₁.some_mem.1
      have hm₂ : pick j₁ ∈ minorModelSupp (B j₂) := by rw [heq, hpick h₂]; exact h₂.some_mem.1
      exact Set.disjoint_left.mp (hdisj hne) hm₁ hm₂
    have hle := Set.ncard_le_ncard_of_injOn pick hmaps hinj (Set.toFinite S)
    simpa [Set.ncard_coe_finset] using hle

private lemma hasMinorPacking_induce_of_subset_finset {U V : Type*} {F : SimpleGraph U}
    {G : SimpleGraph V} {m : ℕ} {B : Fin m → U → Set V}
    (hB : ∀ j, IsMinorModel F G (B j))
    (hdisj : Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j))))
    {R : Set V} {J : Finset (Fin m)} (hJ : ∀ j ∈ J, minorModelSupp (B j) ⊆ R) :
    HasMinorPacking F (G.induce R) J.card := by
  let e : Fin J.card ≃ J := J.equivFin.symm
  refine (hasMinorPacking_iff _ _ _).mpr
    ⟨fun i u ↦ Subtype.val ⁻¹' B (e i).val u,
     fun i ↦ isMinorModel_induce_of_subset (hB (e i).val) (hJ (e i).val (e i).property),
     fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨u₁, hu₁⟩ := mem_minorModelSupp_iff.mp hx₁
  obtain ⟨u₂, hu₂⟩ := mem_minorModelSupp_iff.mp hx₂
  have hne' : (e i₁).val ≠ (e i₂).val := fun h ↦ hne (e.injective (Subtype.ext h))
  exact Set.disjoint_left.mp (hdisj hne')
    (mem_minorModelSupp_iff.mpr ⟨u₁, hu₁⟩) (mem_minorModelSupp_iff.mpr ⟨u₂, hu₂⟩)

private lemma exists_balanced_separation_of_packing {U V : Type*} [Finite V]
    {F : SimpleGraph U} (hF : F.Connected) {G : SimpleGraph V} {w t : ℕ}
    (htw : G.treewidth ≤ w) (hpack : HasMinorPacking F G (3 * t + 6 * (w + 1) + 6)) :
    ∃ S V₁ V₂ : Set V,
      S.ncard ≤ w + 1 ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Sᶜ ∧
      (∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v) ∧
      HasMinorPacking F (G.induce V₁) t ∧ HasMinorPacking F (G.induce V₂) t := by
  classical
  let m : ℕ := 3 * t + 6 * (w + 1) + 6
  obtain ⟨B, hB, hdisj⟩ := (hasMinorPacking_iff _ _ _).mp hpack
  obtain ⟨u₀⟩ := hF.nonempty
  let rep (j : Fin m) : V := ((hB j).nonempty u₀).some
  have hrep_mem (j : Fin m) : rep j ∈ minorModelSupp (B j) :=
    mem_minorModelSupp_iff.mpr ⟨u₀, ((hB j).nonempty u₀).some_mem⟩
  have hrep_inj : Function.Injective rep := by
    intro j₁ j₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hrep_mem j₁) (heq ▸ hrep_mem j₂)
  let A : Set V := Set.range rep
  have hA_card : A.ncard = m := by
    rw [Set.ncard_range_of_injective hrep_inj, Nat.card_fin]
  let μ (v : V) : ℝ := if v ∈ A then 1 else 0
  have hμ : ∀ v : V, 0 ≤ μ v := fun v ↦ by dsimp [μ]; split_ifs <;> norm_num
  obtain ⟨S, hS_tw, hbal⟩ := exists_isWeightedBalancedSeparator_le_treewidth_add_one G hμ
  have hS_card : S.ncard ≤ w + 1 := hS_tw.trans (Nat.add_le_add_right htw 1)
  let Comp := (G.induce Sᶜ).ConnectedComponent
  have hsurj : Function.Surjective (G.induce Sᶜ).connectedComponentMk := fun D ↦
    let ⟨x, hx⟩ := D.nonempty_supp; ⟨x, (D.mem_supp_iff x).mp hx⟩
  have : Finite Comp := Finite.of_surjective _ hsurj
  let _ : Fintype Comp := Fintype.ofFinite Comp
  let a (D : Comp) : ℕ := ((Subtype.val '' D.supp) ∩ A).ncard
  have hmax : ∀ D ∈ (Finset.univ : Finset Comp), 2 * a D ≤ m := by
    intro D _
    have hle := hbal D
    rw [vertexWeightSum_indicator_eq_ncard_inter A (Subtype.val '' D.supp),
      vertexWeightSum_indicator_eq_ncard_inter A Set.univ, Set.univ_inter, hA_card] at hle
    have h2 : (2 * (a D : ℝ)) ≤ (m : ℝ) := by dsimp only [a]; linarith
    exact_mod_cast h2
  have hdisj_comp : ∀ {D₁ D₂ : Comp}, D₁ ≠ D₂ →
      Disjoint (Subtype.val '' D₁.supp) (Subtype.val '' D₂.supp) := by
    intro D₁ D₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx : x₂ = x₁ := Subtype.ext heq
    subst hx
    exact hne (((D₁.mem_supp_iff x₂).mp hx₁).symm.trans ((D₂.mem_supp_iff x₂).mp hx₂))
  have hsum_ncard : ∀ s : Finset Comp,
      ((⋃ D ∈ s, Subtype.val '' D.supp) ∩ A).ncard = s.sum a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert D₀ s' hD₀ ih =>
      have hset : (⋃ D ∈ insert D₀ s', Subtype.val '' D.supp) ∩ A =
          ((Subtype.val '' D₀.supp) ∩ A) ∪ ((⋃ D ∈ s', Subtype.val '' D.supp) ∩ A) := by
        ext v; simp [or_and_right]
      have hd : Disjoint ((Subtype.val '' D₀.supp) ∩ A)
          ((⋃ D ∈ s', Subtype.val '' D.supp) ∩ A) := by
        refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        obtain ⟨D, hDs', hvD⟩ := Set.mem_iUnion₂.mp hv₂.1
        have hne : D₀ ≠ D := fun h ↦ hD₀ (h ▸ hDs')
        exact Set.disjoint_left.mp (hdisj_comp hne) hv₁.1 hvD
      rw [hset, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), ih,
        Finset.sum_insert hD₀]
  have huniv_eq : (⋃ D ∈ (Finset.univ : Finset Comp), Subtype.val '' D.supp) = Sᶜ := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_image,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨_, x, -, rfl⟩; exact x.property
    · intro hv
      refine ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff]
  have hW_total : m ≤ (Finset.univ : Finset Comp).sum a + (w + 1) := by
    rw [← hsum_ncard Finset.univ, huniv_eq]
    have hsplit : A = (Sᶜ ∩ A) ∪ (S ∩ A) := by
      ext v; by_cases hv : v ∈ S <;> simp [hv]
    have hd : Disjoint (Sᶜ ∩ A) (S ∩ A) :=
      disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left
    have hcard_eq : m = (Sᶜ ∩ A).ncard + (S ∩ A).ncard := by
      calc m = A.ncard := hA_card.symm
        _ = ((Sᶜ ∩ A) ∪ (S ∩ A)).ncard := by rw [← hsplit]
        _ = (Sᶜ ∩ A).ncard + (S ∩ A).ncard :=
          Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
    have hSA : (S ∩ A).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite S)
    omega
  obtain ⟨s₁, _, hs₁_ge, hs₂_ge⟩ :=
    exists_subset_balanced_partition (Finset.univ : Finset Comp) a m hmax
  let s₂ : Finset Comp := Finset.univ \ s₁
  let V₁ : Set V := ⋃ D ∈ s₁, Subtype.val '' D.supp
  let V₂ : Set V := ⋃ D ∈ s₂, Subtype.val '' D.supp
  have hV₁_card : t + (w + 1) ≤ (V₁ ∩ A).ncard := by
    rw [hsum_ncard s₁]; omega
  have hV₂_card : t + (w + 1) ≤ (V₂ ∩ A).ncard := by
    rw [hsum_ncard s₂]
    change t + (w + 1) ≤ (Finset.univ \ s₁).sum a
    rcases hs₂_ge with h1 | h2 <;> omega
  have hdisjV : Disjoint V₁ V₂ := by
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨D₁, hD₁, hvD₁⟩ := Set.mem_iUnion₂.mp hv₁
    obtain ⟨D₂, hD₂, hvD₂⟩ := Set.mem_iUnion₂.mp hv₂
    have hne : D₁ ≠ D₂ := fun h ↦ (Finset.mem_sdiff.mp hD₂).2 (h ▸ hD₁)
    exact Set.disjoint_left.mp (hdisj_comp hne) hvD₁ hvD₂
  have hunionV : V₁ ∪ V₂ = Sᶜ := by
    rw [← huniv_eq]
    ext v
    simp only [V₁, V₂, s₂, Set.mem_union, Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ,
      exists_prop, true_and]
    constructor
    · rintro (⟨D, -, hv⟩ | ⟨D, -, hv⟩) <;> exact ⟨D, hv⟩
    · rintro ⟨D, hv⟩
      by_cases hD : D ∈ s₁
      · exact Or.inl ⟨D, hD, hv⟩
      · exact Or.inr ⟨D, hD, hv⟩
  have hnoV : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨D₁, hD₁, x₁, hx₁, rfl⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨D₂, hD₂, x₂, hx₂, rfl⟩ := Set.mem_iUnion₂.mp hv
    have hadj' : (G.induce Sᶜ).Adj x₁ x₂ := hadj
    have hDeq : D₁ = D₂ := by
      have h1 : (G.induce Sᶜ).connectedComponentMk x₁ = D₁ := (D₁.mem_supp_iff x₁).mp hx₁
      have h2 : (G.induce Sᶜ).connectedComponentMk x₂ = D₂ := (D₂.mem_supp_iff x₂).mp hx₂
      rw [← h1, ← h2]
      exact ConnectedComponent.eq.mpr hadj'.reachable
    exact (Finset.mem_sdiff.mp hD₂).2 (hDeq ▸ hD₁)
  have hpack_side : ∀ {U₁ U₂ : Set V}, Disjoint U₁ U₂ → U₁ ∪ U₂ = Sᶜ →
      (∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v) → t + (w + 1) ≤ (U₁ ∩ A).ncard →
      HasMinorPacking F (G.induce U₁) t := by
    intro U₁ U₂ hdU huU hnoU hUcard
    let Jrep := Finset.univ.filter (fun j : Fin m ↦ rep j ∈ U₁)
    let Jhit := Finset.univ.filter (fun j : Fin m ↦ (minorModelSupp (B j) ∩ S).Nonempty)
    have hJrep_img : rep '' (Jrep : Set (Fin m)) = U₁ ∩ A := by
      ext v
      simp only [Jrep, A, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_range]
      exact ⟨fun ⟨j, hj, hrv⟩ ↦ ⟨hrv ▸ hj, j, hrv⟩, fun ⟨hvU, j, hrv⟩ ↦ ⟨j, hrv.symm ▸ hvU, hrv⟩⟩
    have hJrep_card : Jrep.card = (U₁ ∩ A).ncard := by
      rw [← hJrep_img, Set.ncard_image_of_injective _ hrep_inj, Set.ncard_coe_finset]
    have hJhit_card : Jhit.card ≤ w + 1 := (ncard_filter_hitting_le hdisj S).trans hS_card
    have hJsub : ∀ j ∈ Jrep \ Jhit, minorModelSupp (B j) ⊆ U₁ := by
      intro j hj
      obtain ⟨hj_rep, hj_not⟩ := Finset.mem_sdiff.mp hj
      have hrepU : rep j ∈ U₁ := (Finset.mem_filter.mp hj_rep).2
      have hnot_hit : ¬ (minorModelSupp (B j) ∩ S).Nonempty := fun h ↦
        hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hsubSc : minorModelSupp (B j) ⊆ U₁ ∪ U₂ := by
        rw [huU]
        intro v hv hvS
        exact hnot_hit ⟨v, hv, hvS⟩
      rcases subset_left_or_right_of_connected_of_no_adj hsubSc hnoU
        (connected_minorModelSupp (hB j) hF) with h1 | h2
      · exact h1
      · exact (Set.disjoint_left.mp hdU hrepU (h2 (hrep_mem j))).elim
    have hcard_ge : t ≤ (Jrep \ Jhit).card := by
      have h1 : Jrep.card - Jhit.card ≤ (Jrep \ Jhit).card := Finset.le_card_sdiff Jhit Jrep
      omega
    exact (hasMinorPacking_induce_of_subset_finset hB hdisj hJsub).mono hcard_ge
  refine ⟨S, V₁, V₂, hS_card, hdisjV, hunionV, hnoV,
    hpack_side hdisjV hunionV hnoV hV₁_card,
    hpack_side hdisjV.symm (Set.union_comm V₁ V₂ ▸ hunionV)
      (fun u hu v hv hadj ↦ hnoV v hv u hu hadj.symm) hV₂_card⟩

private lemma hasMinorPacking_induce_left_or_right_of_separation {U V : Type*} [Finite V]
    {F : SimpleGraph U} (hF : F.Connected) {G : SimpleGraph V} {S V₁ V₂ : Set V} {m t : ℕ}
    (hunionV : V₁ ∪ V₂ = Sᶜ)
    (hnoV : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v) (hm : 2 * t + S.ncard ≤ m)
    (hpack : HasMinorPacking F G m) :
    HasMinorPacking F (G.induce V₁) t ∨ HasMinorPacking F (G.induce V₂) t := by
  classical
  obtain ⟨B, hB, hdisj⟩ := (hasMinorPacking_iff _ _ _).mp hpack
  let Jhit := Finset.univ.filter (fun j : Fin m ↦ (minorModelSupp (B j) ∩ S).Nonempty)
  let J₁ := Finset.univ.filter (fun j : Fin m ↦ minorModelSupp (B j) ⊆ V₁)
  let J₂ := Finset.univ.filter (fun j : Fin m ↦ minorModelSupp (B j) ⊆ V₂)
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ Jhit ∪ (J₁ ∪ J₂) := by
    intro j _
    by_cases hhit : (minorModelSupp (B j) ∩ S).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hhit⟩)
    · have hsubSc : minorModelSupp (B j) ⊆ V₁ ∪ V₂ := by
        rw [hunionV]
        intro v hv hvS
        exact hhit ⟨v, hv, hvS⟩
      rcases subset_left_or_right_of_connected_of_no_adj hsubSc hnoV
        (connected_minorModelSupp (hB j) hF) with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩))
  have hcard_le : m ≤ Jhit.card + J₁.card + J₂.card := by
    have h1 : m = (Finset.univ : Finset (Fin m)).card := by simp
    have h2 : (Finset.univ : Finset (Fin m)).card ≤ (Jhit ∪ (J₁ ∪ J₂)).card :=
      Finset.card_le_card hcover
    have h3 := Finset.card_union_le Jhit (J₁ ∪ J₂)
    have h4 := Finset.card_union_le J₁ J₂
    omega
  have hJhit_le : Jhit.card ≤ S.ncard := ncard_filter_hitting_le hdisj S
  rcases (show t ≤ J₁.card ∨ t ≤ J₂.card by omega) with h1 | h2
  · left
    exact (hasMinorPacking_induce_of_subset_finset hB hdisj
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)).mono h1
  · right
    exact (hasMinorPacking_induce_of_subset_finset hB hdisj
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)).mono h2

private lemma hasMinorPacking_union_components_of_disjoint {W V : Type*} {H : SimpleGraph W}
    [DecidableEq H.ConnectedComponent] {G : SimpleGraph V}
    {I₁ I₂ : Finset H.ConnectedComponent} {V₁ V₂ : Set V} {k : ℕ}
    (hdisjI : Disjoint I₁ I₂) (hdisjV : Disjoint V₁ V₂)
    (h₁ : HasMinorPacking (H.induce (⋃ C ∈ I₁, C.supp)) (G.induce V₁) k)
    (h₂ : HasMinorPacking (H.induce (⋃ C ∈ I₂, C.supp)) (G.induce V₂) k) :
    HasMinorPacking (H.induce (⋃ C ∈ I₁ ∪ I₂, C.supp)) G k := by
  classical
  let U₁ : Set W := ⋃ C ∈ I₁, C.supp
  let U₂ : Set W := ⋃ C ∈ I₂, C.supp
  let U : Set W := ⋃ C ∈ I₁ ∪ I₂, C.supp
  have hU_eq : U = U₁ ∪ U₂ := by
    ext w
    simp only [U, U₁, U₂, Set.mem_iUnion, Finset.mem_union, Set.mem_union]
    exact ⟨fun ⟨C, hC, hw⟩ ↦ hC.elim (fun h ↦ .inl ⟨C, h, hw⟩) (fun h ↦ .inr ⟨C, h, hw⟩),
      fun h ↦ h.elim (fun ⟨C, hC, hw⟩ ↦ ⟨C, .inl hC, hw⟩) (fun ⟨C, hC, hw⟩ ↦ ⟨C, .inr hC, hw⟩)⟩
  have hnoH : ∀ x ∈ U₁, ∀ y ∈ U₂, ¬ H.Adj x y := by
    intro x hx y hy hadj
    obtain ⟨C₁, hC₁, hxC₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨C₂, hC₂, hyC₂⟩ := Set.mem_iUnion₂.mp hy
    have hCeq : C₁ = C₂ := by
      have h1 : H.connectedComponentMk x = C₁ := (C₁.mem_supp_iff x).mp hxC₁
      have h2 : H.connectedComponentMk y = C₂ := (C₂.mem_supp_iff y).mp hyC₂
      rw [← h1, ← h2]
      exact ConnectedComponent.eq.mpr hadj.reachable
    exact Finset.disjoint_left.mp hdisjI hC₁ (hCeq ▸ hC₂)
  obtain ⟨B₁, hB₁, hd₁⟩ := (hasMinorPacking_iff _ _ _).mp h₁
  obtain ⟨B₂, hB₂, hd₂⟩ := (hasMinorPacking_iff _ _ _).mp h₂
  have memU₂ {x : U} (hx : x.val ∉ U₁) : x.val ∈ U₂ := by
    have hxU : x.val ∈ U₁ ∪ U₂ := by rw [← hU_eq]; exact x.property
    exact hxU.resolve_left hx
  let M (i : Fin k) (x : U) : Set V :=
    if hx : x.val ∈ U₁ then Subtype.val '' B₁ i ⟨x.val, hx⟩
    else Subtype.val '' B₂ i ⟨x.val, memU₂ hx⟩
  have hM_sub₁ {i : Fin k} {x : U} (hx : x.val ∈ U₁) : M i x ⊆ V₁ := by
    simp only [M, hx, ↓reduceDIte]
    rintro _ ⟨v, -, rfl⟩; exact v.property
  have hM_sub₂ {i : Fin k} {x : U} (hx : x.val ∉ U₁) : M i x ⊆ V₂ := by
    simp only [M, hx, ↓reduceDIte]
    rintro _ ⟨v, -, rfl⟩; exact v.property
  refine (hasMinorPacking_iff _ _ _).mpr ⟨M, fun i ↦ (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩,
    fun i j hij ↦ ?_⟩
  · intro x
    dsimp only [M]; split_ifs with hx
    · exact ((hB₁ i).nonempty ⟨x.val, hx⟩).image Subtype.val
    · exact ((hB₂ i).nonempty ⟨x.val, memU₂ hx⟩).image Subtype.val
  · intro x
    by_cases hx : x.val ∈ U₁
    · have hM : M i x = Subtype.val '' B₁ i ⟨x.val, hx⟩ := by simp only [M, hx, ↓reduceDIte]
      rw [hM]
      exact (isoInduceImage G (B₁ i ⟨x.val, hx⟩)).connected_iff.mp ((hB₁ i).connected ⟨x.val, hx⟩)
    · have hM : M i x = Subtype.val '' B₂ i ⟨x.val, memU₂ hx⟩ := by simp only [M, hx, ↓reduceDIte]
      rw [hM]
      exact (isoInduceImage G (B₂ i ⟨x.val, memU₂ hx⟩)).connected_iff.mp
        ((hB₂ i).connected ⟨x.val, memU₂ hx⟩)
  · intro x y hne
    by_cases hx : x.val ∈ U₁ <;> by_cases hy : y.val ∈ U₁
    · simp only [M, hx, hy, ↓reduceDIte]
      have hne' : (⟨x.val, hx⟩ : U₁) ≠ ⟨y.val, hy⟩ := fun h ↦
        hne (Subtype.ext (congrArg (fun z : U₁ ↦ z.val) h))
      exact Set.disjoint_image_of_injective Subtype.val_injective ((hB₁ i).disjoint hne')
    · exact hdisjV.mono (hM_sub₁ hx) (hM_sub₂ hy)
    · exact hdisjV.symm.mono (hM_sub₂ hx) (hM_sub₁ hy)
    · simp only [M, hx, hy, ↓reduceDIte]
      have hne' : (⟨x.val, memU₂ hx⟩ : U₂) ≠ ⟨y.val, memU₂ hy⟩ := fun h ↦
        hne (Subtype.ext (congrArg (fun z : U₂ ↦ z.val) h))
      exact Set.disjoint_image_of_injective Subtype.val_injective ((hB₂ i).disjoint hne')
  · intro x y hadj
    by_cases hx : x.val ∈ U₁
    · have hy : y.val ∈ U₁ := by
        by_contra hy
        exact hnoH x.val hx y.val (memU₂ hy) hadj
      simp only [M, hx, hy, ↓reduceDIte]
      obtain ⟨a, ha, b, hb, hab⟩ :=
        (hB₁ i).exists_adj (show (H.induce U₁).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ from hadj)
      exact ⟨a.val, ⟨a, ha, rfl⟩, b.val, ⟨b, hb, rfl⟩, hab⟩
    · have hy : y.val ∉ U₁ := fun hy ↦ hnoH y.val hy x.val (memU₂ hx) hadj.symm
      simp only [M, hx, hy, ↓reduceDIte]
      obtain ⟨a, ha, b, hb, hab⟩ :=
        (hB₂ i).exists_adj (show (H.induce U₂).Adj ⟨x.val, memU₂ hx⟩ ⟨y.val, memU₂ hy⟩ from hadj)
      exact ⟨a.val, ⟨a, ha, rfl⟩, b.val, ⟨b, hb, rfl⟩, hab⟩
  · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨x, hxM⟩ := mem_minorModelSupp_iff.mp hv₁
    obtain ⟨y, hyM⟩ := mem_minorModelSupp_iff.mp hv₂
    by_cases hx : x.val ∈ U₁ <;> by_cases hy : y.val ∈ U₁
    · simp only [M, hx, ↓reduceDIte] at hxM
      simp only [M, hy, ↓reduceDIte] at hyM
      obtain ⟨a, ha, rfl⟩ := hxM
      obtain ⟨b, hb, heq⟩ := hyM
      have hab : b = a := Subtype.ext heq; subst hab
      exact Set.disjoint_left.mp (hd₁ hij)
        (mem_minorModelSupp_iff.mpr ⟨⟨x.val, hx⟩, ha⟩)
        (mem_minorModelSupp_iff.mpr ⟨⟨y.val, hy⟩, hb⟩)
    · exact Set.disjoint_left.mp hdisjV (hM_sub₁ hx hxM) (hM_sub₂ hy hyM)
    · exact Set.disjoint_left.mp hdisjV (hM_sub₁ hy hyM) (hM_sub₂ hx hxM)
    · simp only [M, hx, ↓reduceDIte] at hxM
      simp only [M, hy, ↓reduceDIte] at hyM
      obtain ⟨a, ha, rfl⟩ := hxM
      obtain ⟨b, hb, heq⟩ := hyM
      have hab : b = a := Subtype.ext heq; subst hab
      exact Set.disjoint_left.mp (hd₂ hij)
        (mem_minorModelSupp_iff.mpr ⟨⟨x.val, memU₂ hx⟩, ha⟩)
        (mem_minorModelSupp_iff.mpr ⟨⟨y.val, memU₂ hy⟩, hb⟩)

private lemma hasMinorPacking_singleton_component_iso {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (C : H.ConnectedComponent) (k : ℕ) :
    HasMinorPacking (H.induce (⋃ D ∈ ({C} : Finset H.ConnectedComponent), D.supp)) G k ↔
      HasMinorPacking (H.induce C.supp) G k := by
  have heq : (⋃ D ∈ ({C} : Finset H.ConnectedComponent), D.supp) = C.supp := by simp
  rw [heq]

private lemma hasMinorPacking_biUnion_components_aux {W : Type*} (H : SimpleGraph W) (w k : ℕ) :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V) (I : Finset H.ConnectedComponent),
      G.treewidth ≤ w → I.card = n → I.Nonempty →
      (∀ C ∈ I, HasMinorPacking (H.induce C.supp) G (packThreshold w k n)) →
      HasMinorPacking (H.induce (⋃ C ∈ I, C.supp)) G k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G I htw hcard hne hpack
    classical
    rcases n with _ | _ | d
    · exact (hne.ne_empty (Finset.card_eq_zero.mp hcard)).elim
    · obtain ⟨C, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [hasMinorPacking_singleton_component_iso]
      exact hpack C (Finset.mem_singleton_self C)
    · let c : ℕ := d + 1
      let t : ℕ := packThreshold w k c
      obtain ⟨C₀, hC₀⟩ := hne
      let I' : Finset H.ConnectedComponent := I.erase C₀
      have hI'_card : I'.card = c := by
        change (I.erase C₀).card = c
        rw [Finset.card_erase_of_mem hC₀, hcard]
        omega
      have hI'_ne : I'.Nonempty := Finset.card_pos.mp (by omega)
      have hpackC₀ : HasMinorPacking (H.induce C₀.supp) G (3 * t + 6 * (w + 1) + 6) :=
        hpack C₀ hC₀
      obtain ⟨S, V₁, V₂, hS_card, hdisjV, hunionV, hnoV, hC₀_V₁, hC₀_V₂⟩ :=
        exists_balanced_separation_of_packing (connected_induce_connectedComponent_supp C₀)
          htw hpackC₀
      have hI'_split : ∀ C ∈ I',
          HasMinorPacking (H.induce C.supp) (G.induce V₁) t ∨
          HasMinorPacking (H.induce C.supp) (G.induce V₂) t := by
        intro C hC
        have hCI : C ∈ I := Finset.mem_of_mem_erase hC
        exact hasMinorPacking_induce_left_or_right_of_separation
          (connected_induce_connectedComponent_supp C) hunionV hnoV
          (by omega : 2 * t + S.ncard ≤ 3 * t + 6 * (w + 1) + 6) (hpack C hCI)
      let I₁ : Finset H.ConnectedComponent :=
        I'.filter (fun C ↦ HasMinorPacking (H.induce C.supp) (G.induce V₁) t)
      let I₂ : Finset H.ConnectedComponent := I' \ I₁
      have hdisj12 : Disjoint I₁ I₂ := Finset.disjoint_sdiff
      have hunion12 : I₁ ∪ I₂ = I' := Finset.union_sdiff_of_subset (Finset.filter_subset _ I')
      have hcard12 : I₁.card + I₂.card = c := by
        rw [← Finset.card_union_of_disjoint hdisj12, hunion12, hI'_card]
      have hC₀_notI' : C₀ ∉ I' := Finset.notMem_erase C₀ I
      have hC₀_not1 : C₀ ∉ I₁ := fun h ↦ hC₀_notI' (Finset.filter_subset _ I' h)
      have hC₀_not2 : C₀ ∉ I₂ := fun h ↦ hC₀_notI' (Finset.sdiff_subset h)
      have htw₁ : (G.induce V₁).treewidth ≤ w := (isMinor_induce G V₁).treewidth_le.trans htw
      have htw₂ : (G.induce V₂).treewidth ≤ w := (isMinor_induce G V₂).treewidth_le.trans htw
      have hI₁_pack : ∀ C ∈ I₁, HasMinorPacking (H.induce C.supp) (G.induce V₁) t :=
        fun C hC ↦ (Finset.mem_filter.mp hC).2
      have hI₂_pack : ∀ C ∈ I₂, HasMinorPacking (H.induce C.supp) (G.induce V₂) t := by
        intro C hC
        obtain ⟨hCI', hnot1⟩ := Finset.mem_sdiff.mp hC
        refine (hI'_split C hCI').resolve_left fun h1 ↦ hnot1 ?_
        exact Finset.mem_filter.mpr ⟨hCI', h1⟩
      have hkt : k ≤ t := le_packThreshold w k c
      rcases I₁.eq_empty_or_nonempty with h1E | h1NE
      · have hI₂_eq : I₂ = I' := by rw [← hunion12, h1E, Finset.empty_union]
        have hI_eq : ({C₀} : Finset H.ConnectedComponent) ∪ I₂ = I := by
          rw [hI₂_eq, Finset.singleton_union, Finset.insert_erase hC₀]
        have hdisjC : Disjoint ({C₀} : Finset H.ConnectedComponent) I₂ :=
          Finset.disjoint_singleton_left.mpr hC₀_not2
        have hp₁ : HasMinorPacking (H.induce (⋃ D ∈ ({C₀} : Finset H.ConnectedComponent), D.supp))
            (G.induce V₁) k :=
          (hasMinorPacking_singleton_component_iso C₀ k).mpr (hC₀_V₁.mono hkt)
        have hp₂ : HasMinorPacking (H.induce (⋃ D ∈ I₂, D.supp)) (G.induce V₂) k :=
          ih c (by omega) (G.induce V₂) I₂ htw₂ (hI₂_eq ▸ hI'_card) (hI₂_eq ▸ hI'_ne) hI₂_pack
        rw [← hI_eq]
        exact hasMinorPacking_union_components_of_disjoint hdisjC hdisjV hp₁ hp₂
      · rcases I₂.eq_empty_or_nonempty with h2E | h2NE
        · have hI₁_eq : I₁ = I' := by rw [← hunion12, h2E, Finset.union_empty]
          have hI_eq : I₁ ∪ ({C₀} : Finset H.ConnectedComponent) = I := by
            rw [hI₁_eq, Finset.union_comm, Finset.singleton_union, Finset.insert_erase hC₀]
          have hdisjC : Disjoint I₁ ({C₀} : Finset H.ConnectedComponent) :=
            Finset.disjoint_singleton_right.mpr hC₀_not1
          have hp₁ : HasMinorPacking (H.induce (⋃ D ∈ I₁, D.supp)) (G.induce V₁) k :=
            ih c (by omega) (G.induce V₁) I₁ htw₁ (hI₁_eq ▸ hI'_card) (hI₁_eq ▸ hI'_ne) hI₁_pack
          have hp₂ : HasMinorPacking (H.induce (⋃ D ∈ ({C₀} : Finset H.ConnectedComponent), D.supp))
              (G.induce V₂) k :=
            (hasMinorPacking_singleton_component_iso C₀ k).mpr (hC₀_V₂.mono hkt)
          rw [← hI_eq]
          exact hasMinorPacking_union_components_of_disjoint hdisjC hdisjV hp₁ hp₂
        · let J₁ : Finset H.ConnectedComponent := insert C₀ I₁
          have hJ₁_card : J₁.card = I₁.card + 1 := Finset.card_insert_of_notMem hC₀_not1
          have hI₁_pos : 1 ≤ I₁.card := Finset.card_pos.mpr h1NE
          have hI₂_pos : 1 ≤ I₂.card := Finset.card_pos.mpr h2NE
          have hJ₁_le : J₁.card ≤ c := by omega
          have hI₂_le : I₂.card ≤ c := by omega
          have hdisjJ : Disjoint J₁ I₂ :=
            Finset.disjoint_insert_left.mpr ⟨hC₀_not2, hdisj12⟩
          have hI_eq : J₁ ∪ I₂ = I := by
            rw [Finset.insert_union, hunion12, Finset.insert_erase hC₀]
          have hp₁ : HasMinorPacking (H.induce (⋃ D ∈ J₁, D.supp)) (G.induce V₁) k := by
            refine ih J₁.card (by omega) (G.induce V₁) J₁ htw₁ rfl
              (Finset.insert_nonempty C₀ I₁) fun C hC ↦ ?_
            have hle : packThreshold w k J₁.card ≤ t := packThreshold_mono w k hJ₁_le
            rcases Finset.mem_insert.mp hC with rfl | hCI₁
            · exact hC₀_V₁.mono hle
            · exact (hI₁_pack C hCI₁).mono hle
          have hp₂ : HasMinorPacking (H.induce (⋃ D ∈ I₂, D.supp)) (G.induce V₂) k :=
            ih I₂.card (by omega) (G.induce V₂) I₂ htw₂ rfl h2NE fun C hC ↦
              (hI₂_pack C hC).mono (packThreshold_mono w k hI₂_le)
          rw [← hI_eq]
          exact hasMinorPacking_union_components_of_disjoint hdisjJ hdisjV hp₁ hp₂

/-- **General Bounded-Treewidth Minor Erdős–Pósa Theorem**: for every finite simple graph `H`
(not necessarily connected) and every treewidth bound `w`, there exists a bounding function
`f : ℕ → ℕ` such that every finite host graph `G` with `G.treewidth ≤ w` and every `k ≥ 1` either
admits a `k`-packing of `H`-minors or a hitting set `X` of cardinality at most `f k` with
`¬ IsMinor H (G.induce Xᶜ)`. -/
theorem exists_hitting_bound_of_treewidth_le {W : Type*} [Finite W] (H : SimpleGraph W) (w : ℕ) :
    ∃ f : ℕ → ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
      G.treewidth ≤ w →
        HasMinorPacking H G k ∨ ∃ X : Set V, X.ncard ≤ f k ∧ ¬ IsMinor H (G.induce Xᶜ) := by
  classical
  rcases isEmpty_or_nonempty W with hE | hNE
  · refine ⟨fun _ ↦ 0, fun {V} _ G k _ _ ↦ Or.inl ?_⟩
    refine (hasMinorPacking_iff H G k).mpr ⟨fun _ w ↦ isEmptyElim w,
      fun _ ↦ isMinorModel_of_isEmpty H G _,
      fun _ _ _ ↦ Set.disjoint_left.mpr fun _ hv _ ↦
        let ⟨w, _⟩ := mem_minorModelSupp_iff.mp hv; isEmptyElim w⟩
  · obtain ⟨w₀⟩ := hNE
    have hsurj : Function.Surjective H.connectedComponentMk := fun C ↦
      let ⟨x, hx⟩ := C.nonempty_supp; ⟨x, (C.mem_supp_iff x).mp hx⟩
    have : Finite H.ConnectedComponent := Finite.of_surjective _ hsurj
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
    let c : ℕ := (Finset.univ : Finset H.ConnectedComponent).card
    refine ⟨fun k ↦ (packThreshold w k c - 1) * (w + 1), fun {V} _ G k hk htw ↦ ?_⟩
    by_cases hall : ∀ C : H.ConnectedComponent,
        HasMinorPacking (H.induce C.supp) G (packThreshold w k c)
    · left
      have hne : (Finset.univ : Finset H.ConnectedComponent).Nonempty :=
        ⟨H.connectedComponentMk w₀, Finset.mem_univ _⟩
      have hpack_all := hasMinorPacking_biUnion_components_aux H w k c G Finset.univ htw rfl hne
        (fun C _ ↦ hall C)
      have huniv : (⋃ C ∈ (Finset.univ : Finset H.ConnectedComponent), C.supp) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ, iff_true]
        exact ⟨H.connectedComponentMk x, by rw [ConnectedComponent.mem_supp_iff]⟩
      rw [huniv] at hpack_all
      exact ((isoInduceUniv H).hasMinorPacking_congr_left k).mpr hpack_all
    · push Not at hall
      obtain ⟨C, hCnot⟩ := hall
      have hpos : 1 ≤ packThreshold w k c := hk.trans (le_packThreshold w k c)
      rcases hasMinorPacking_or_exists_hitting_of_connected_of_treewidth_le
        (connected_induce_connectedComponent_supp C) htw (packThreshold w k c) hpos with
        hpackC | ⟨X, hXcard, hXfree⟩
      · exact (hCnot hpackC).elim
      · exact Or.inr ⟨X, hXcard, fun hmin ↦ hXfree ((isMinor_induce H C.supp).trans hmin)⟩

end DisconnectedBoundedTreewidth

/-! ### Conditional assembly from excluded-grid treewidth bounds -/

section ConditionalAssembly

/-- **Conditional Minor Erdős–Pósa Assembly**: if a finite simple graph `H` is a minor of an
`r × r` square grid and excluded-grid treewidth forcing holds for all square grids, then `H`
satisfies `SimpleGraph.HasMinorErdosPosaProperty.{0} H`. -/
theorem hasMinorErdosPosaProperty_of_isMinor_rectGridGraph_of_excludedGrid
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : IsMinor H (Combinatorics.Grid.rectGridGraph r r))
    (hGrid : ∀ R : ℕ, ∃ w : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      ¬ IsMinor (Combinatorics.Grid.rectGridGraph R R) G → G.treewidth ≤ w) :
    HasMinorErdosPosaProperty.{0} H := by
  classical
  let wOf : ℕ → ℕ := fun k ↦ (hGrid (k * r)).choose
  have hwOf : ∀ k : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      ¬ IsMinor (Combinatorics.Grid.rectGridGraph (k * r) (k * r)) G → G.treewidth ≤ wOf k :=
    fun k ↦ (hGrid (k * r)).choose_spec
  let fOf : ℕ → ℕ → ℕ := fun k ↦ (exists_hitting_bound_of_treewidth_le H (wOf k)).choose
  have hfOf : ∀ k : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (m : ℕ), 1 ≤ m →
      G.treewidth ≤ wOf k →
        HasMinorPacking H G m ∨ ∃ X : Set V, X.ncard ≤ fOf k m ∧ ¬ IsMinor H (G.induce Xᶜ) :=
    fun k ↦ (exists_hitting_bound_of_treewidth_le H (wOf k)).choose_spec
  refine (hasMinorErdosPosaProperty_iff H).mpr ⟨fun k ↦ fOf k k, fun {V} _ G k hk ↦ ?_⟩
  by_cases hG : IsMinor (Combinatorics.Grid.rectGridGraph (k * r) (k * r)) G
  · exact Or.inl (hasMinorPacking_of_isMinor_rectGridGraph hH hG)
  · exact hfOf k G k hk (hwOf k G hG)

end ConditionalAssembly

end SimpleGraph

