module

public import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.WordMetric

import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Free-Group Cayley Trees, Finite-Index Undistortion, and Virtually Free Tree Embeddings

This module develops three foundations under standard Lean axioms connecting combinatorial trees,
word metrics of
finite-index subgroups, and virtually free groups:

1. **Cayley trees of free groups**: for any generator type $\alpha$, the multiplicative Cayley graph
   `SimpleGraph.mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))` is a combinatorial tree
   (`SimpleGraph.isTree_mulCayley_freeGroup_of`).
2. **Finite-index subgroup quasi-isometry and undistortion**: for any finite-index subgroup
   $K \le G$ with finite generating sets $S_K \subseteq K$ and $S \subseteq G$, Schreier rewriting
   against finite right-coset representatives shows that the inclusion
   $(K, d_{S_K}) \hookrightarrow (G, d_S)$ is a quasi-isometry
   (`Subgroup.FiniteIndex.exists_isQuasiIsometry_subtype_wordMetricSpace`), yielding
   `Subgroup.FiniteIndex.isQuasiIsometric_wordMetricSpace`, `Subgroup.FiniteIndex.isUndistortedWRT`,
   and `Subgroup.FiniteIndex.isUndistorted`.
3. **Virtually free tree embeddings and concrete tree-product witnesses**: every finitely generated
   virtually free group $(G, d_S)$ is quasi-isometric (and in particular quasi-isometrically embeds)
   into a countable combinatorial tree in the same universe
   (`Group.IsVirtuallyFree.exists_isQuasiIsometry_isTree`,
   `Group.IsVirtuallyFree.exists_isQuasiIsometricEmbedding_isTree`). We also record (Lean with
   standard axioms)
   tree-product witnesses for finite groups (`Group.admitsTreeProductEmbedding_one_of_finite`) and
   the rank-$2$ embedding and rank-$1$ obstruction on `Multiplicative (ℤ × ℤ)`
   (`Group.admitsTreeProductEmbedding_two_multiplicative_prod_int`,
   `Group.not_admitsTreeProductEmbedding_one_multiplicative_prod_int`).

## Main declarations

- `SimpleGraph.isTree_mulCayley_freeGroup_of`
- `Subgroup.FiniteIndex.exists_isQuasiIsometry_subtype_wordMetricSpace`,
  `Subgroup.FiniteIndex.isQuasiIsometric_wordMetricSpace`,
  `Subgroup.FiniteIndex.isUndistortedWRT`, `Subgroup.FiniteIndex.isUndistorted`
- `Group.IsVirtuallyFree.exists_isQuasiIsometry_isTree`,
  `Group.IsVirtuallyFree.exists_isQuasiIsometricEmbedding_isTree`,
  `Group.admitsTreeProductEmbedding_one_of_finite`,
  `Group.closure_multiplicative_prod_int_std`,
  `Group.admitsTreeProductEmbedding_two_multiplicative_prod_int`,
  `Group.not_admitsTreeProductEmbedding_one_multiplicative_prod_int`
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Cayley Graph of a Free Group is a Combinatorial Tree -/

namespace SimpleGraph

private lemma mulCayley_freeGroup_of_adj_iff {α : Type*} {u v : FreeGroup α} :
    (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v ↔
      ∃ (a : α) (b : Bool), v = u * FreeGroup.mk [(a, b)] := by
  classical
  rw [mulCayley_adj]
  constructor
  · rintro ⟨-, ⟨a, ha⟩ | ⟨a, ha⟩⟩
    · exact ⟨a, true, by rw [← FreeGroup.of, ha, mul_inv_cancel_left]⟩
    · refine ⟨a, false, ?_⟩
      have hvu : u = v * FreeGroup.of a := by rw [ha, mul_inv_cancel_left]
      have hmk : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
      rw [hmk, hvu, mul_inv_cancel_right]
  · rintro ⟨a, b, rfl⟩
    have hne : u ≠ u * FreeGroup.mk [(a, b)] := by
      intro h
      have h1 : FreeGroup.mk [(a, b)] = 1 := mul_eq_left.mp h.symm
      have hw := congrArg FreeGroup.toWord h1
      simp [FreeGroup.toWord_mk, FreeGroup.reduce] at hw
    refine ⟨hne, ?_⟩
    cases b with
    | true => exact Or.inl ⟨a, by rw [inv_mul_cancel_left]; rfl⟩
    | false =>
      refine Or.inr ⟨a, ?_⟩
      have hmk : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
      rw [hmk, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

private lemma freeGroup_toWord_eq_dropLast_of_adj_of_length_le {α : Type*} [DecidableEq α]
    {u v : FreeGroup α}
    (hadj : (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v)
    (hlen : v.toWord.length ≤ u.toWord.length) :
    v.toWord = u.toWord.dropLast := by
  obtain ⟨a, b, rfl⟩ := mulCayley_freeGroup_of_adj_iff.mp hadj
  have hw := FreeGroup.toWord_mul_mk_eq a b u
  by_cases hlast : u.toWord.getLast? = some (a, !b)
  · simp only [hlast, ↓reduceIte] at hw
    exact hw
  · simp only [hlast, ↓reduceIte] at hw
    have hlen' : (u * FreeGroup.mk [(a, b)]).toWord.length = u.toWord.length + 1 := by
      rw [hw, List.length_concat]
    omega

private lemma freeGroup_eq_of_adj_of_length_le {α : Type*} [DecidableEq α]
    {u v₁ v₂ : FreeGroup α}
    (h₁ : (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v₁)
    (h₂ : (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).Adj u v₂)
    (hlen₁ : v₁.toWord.length ≤ u.toWord.length)
    (hlen₂ : v₂.toWord.length ≤ u.toWord.length) :
    v₁ = v₂ :=
  FreeGroup.toWord_injective
    ((freeGroup_toWord_eq_dropLast_of_adj_of_length_le h₁ hlen₁).trans
      (freeGroup_toWord_eq_dropLast_of_adj_of_length_le h₂ hlen₂).symm)

private lemma exists_two_distinct_neighbors_in_cycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ v₁ ∈ c.support ∧ v₂ ∈ c.support := by
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ v₁ _ hadj₁ p =>
    have hp_ne : ¬ p.Nil := by
      have hlen : 3 ≤ (Walk.cons hadj₁ p).length := hc.three_le_length
      intro hnil
      have h0 : p.length = 0 := Walk.length_eq_zero_iff.mpr hnil
      rw [Walk.length_cons, h0] at hlen
      omega
    have hprev_ne : ¬ p.reverse.Nil := by simpa using hp_ne
    cases hrev : p.reverse with
    | nil => exact absurd (hrev ▸ Walk.Nil.nil) hprev_ne
    | @cons _ v₂ _ hadj₂ q =>
      have hv₁_mem : v₁ ∈ (Walk.cons hadj₁ p).support :=
        List.mem_cons_of_mem u p.start_mem_support
      have hv₂_mem : v₂ ∈ (Walk.cons hadj₁ p).support := by
        have hmem_rev : v₂ ∈ p.reverse.support := by
          rw [hrev]
          exact List.mem_cons_of_mem u q.start_mem_support
        rw [Walk.support_reverse, List.mem_reverse] at hmem_rev
        exact List.mem_cons_of_mem u hmem_rev
      have hne : v₁ ≠ v₂ := by
        rintro rfl
        have hnodup : (Walk.cons hadj₁ p).edges.Nodup := hc.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        have hedge_rev : s(u, v₁) ∈ p.reverse.edges := by
          rw [hrev, Walk.edges_cons]
          exact List.mem_cons_self
        rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev
        exact hnodup.1 hedge_rev
      exact ⟨v₁, v₂, hne, hadj₁, hadj₂, hv₁_mem, hv₂_mem⟩

/-- The Cayley graph `SimpleGraph.mulCayley (Set.range FreeGroup.of)` of the free group on any
generator type $\alpha$ is a combinatorial tree. -/
theorem isTree_mulCayley_freeGroup_of (α : Type*) :
    (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))).IsTree where
  connected := Group.connected_mulCayley (FreeGroup.closure_range_of α)
  isAcyclic v c hc := by
    classical
    have hne : c.support.toFinset.Nonempty :=
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_fin, hmax⟩ :=
      Finset.exists_max_image c.support.toFinset (fun x : FreeGroup α ↦ x.toWord.length) hne
    have hu : u ∈ c.support := List.mem_toFinset.mp hu_fin
    have hrot : (c.rotate u hu).IsCycle := hc.rotate hu
    obtain ⟨v₁, v₂, hne12, hadj₁, hadj₂, hv₁_mem, hv₂_mem⟩ :=
      exists_two_distinct_neighbors_in_cycle hrot
    rw [Walk.mem_support_rotate_iff] at hv₁_mem hv₂_mem
    have hlen₁ : v₁.toWord.length ≤ u.toWord.length :=
      hmax v₁ (List.mem_toFinset.mpr hv₁_mem)
    have hlen₂ : v₂.toWord.length ≤ u.toWord.length :=
      hmax v₂ (List.mem_toFinset.mpr hv₂_mem)
    exact hne12 (freeGroup_eq_of_adj_of_length_le hadj₁ hadj₂ hlen₁ hlen₂)

end SimpleGraph

/-! ### 2. Finite-Index Subgroups are Quasi-Isometric and Undistorted -/

namespace Subgroup

private lemma schreier_signedWordDist_le {G : Type*} [Group G] (K : Subgroup G) [K.FiniteIndex]
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    {S_K : Set K} (hSK : Subgroup.closure S_K = ⊤) :
    ∃ (N : ℕ) (C : ℕ), 1 ≤ N ∧
      (∀ u v : K, Group.signedWordDist S_K u v ≤ N * Group.signedWordDist S (u : G) (v : G)) ∧
      (∀ g : G, ∃ k : K, Group.signedWordDist S (k : G) g ≤ C) := by
  classical
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let q₁ : G ⧸ K := QuotientGroup.mk (1 : G)
  let sec : (G ⧸ K) → G := fun q ↦
    if q = q₁ then 1 else Function.surjInv QuotientGroup.mk_surjective q
  have hsec_mk : ∀ q : G ⧸ K, QuotientGroup.mk (sec q) = q := fun q ↦ by
    dsimp only [sec]
    split_ifs with hq
    · subst hq; rfl
    · exact Function.surjInv_eq QuotientGroup.mk_surjective q
  have hsec_one : sec q₁ = 1 := by simp only [sec, ↓reduceIte]
  let t : G → G := fun g ↦ (sec (QuotientGroup.mk g⁻¹))⁻¹
  have ht_mem : ∀ g : G, g * (t g)⁻¹ ∈ K := fun g ↦ by
    dsimp only [t]
    rw [inv_inv]
    have hq : QuotientGroup.mk (sec (QuotientGroup.mk g⁻¹)) = QuotientGroup.mk g⁻¹ :=
      hsec_mk (QuotientGroup.mk g⁻¹)
    have hinv : (sec (QuotientGroup.mk g⁻¹))⁻¹ * g⁻¹ ∈ K := QuotientGroup.eq.mp hq
    simpa [mul_inv_rev] using K.inv_mem hinv
  let π : G → K := fun g ↦ ⟨g * (t g)⁻¹, ht_mem g⟩
  have ht_coe : ∀ k : K, t (k : G) = 1 := fun k ↦ by
    dsimp only [t]
    have hq : (QuotientGroup.mk (k : G)⁻¹ : G ⧸ K) = q₁ :=
      QuotientGroup.eq.mpr (by simpa only [inv_inv, mul_one] using k.property)
    rw [hq, hsec_one, inv_one]
  have hπ_coe : ∀ k : K, π (k : G) = k := fun k ↦
    Subtype.ext (by simp [π, ht_coe k])
  have hrange_t_fin : (Set.range t).Finite := by
    have hsub : Set.range t ⊆ Set.range (fun q : G ⧸ K ↦ (sec q)⁻¹) := by
      rintro _ ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g⁻¹, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hSS_fin : (S ∪ S⁻¹).Finite := hS_fin.union hS_fin.inv
  let stepVals : Set G :=
    (fun p : G × G × G ↦ p.1 * p.2.1 * p.2.2⁻¹) '' (Set.range t ×ˢ (S ∪ S⁻¹) ×ˢ Set.range t)
  have hstepVals_fin : stepVals.Finite :=
    (hrange_t_fin.prod (hSS_fin.prod hrange_t_fin)).image _
  let A : Set K := Subtype.val ⁻¹' stepVals
  have hA_fin : A.Finite := hstepVals_fin.preimage Subtype.val_injective.injOn
  let N : ℕ := sSup (insert 1 (Group.signedWordLength S_K '' A))
  have hN_bdd : BddAbove (insert 1 (Group.signedWordLength S_K '' A)) :=
    ((hA_fin.image _).insert 1).bddAbove
  have hN_one : 1 ≤ N := le_csSup hN_bdd (Set.mem_insert 1 _)
  have hstep_le : ∀ (x : G) {s : G}, s ∈ S ∪ S⁻¹ →
      Group.signedWordDist S_K (π x) (π (x * s)) ≤ N := fun x s hs ↦ by
    have hmemA : (π x)⁻¹ * π (x * s) ∈ A := by
      refine ⟨(t x, s, t (x * s)), ⟨⟨x, rfl⟩, hs, ⟨x * s, rfl⟩⟩, ?_⟩
      change t x * s * (t (x * s))⁻¹ = (π x : G)⁻¹ * (π (x * s) : G)
      simp only [π, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    exact le_csSup hN_bdd (Set.mem_insert_of_mem 1 ⟨_, hmemA, rfl⟩)
  have hwalk : ∀ (l : List G) (x : G), (∀ s ∈ l, s ∈ S ∪ S⁻¹) →
      Group.signedWordDist S_K (π x) (π (x * l.prod)) ≤ N * l.length := by
    intro l
    induction l with
    | nil => intro x _; simp
    | cons s l ih =>
      intro x hl
      rw [List.prod_cons, ← mul_assoc, List.length_cons, Nat.mul_succ, add_comm (N * l.length)]
      exact (Group.signedWordDist_triangle hSK (π x) (π (x * s)) (π (x * s * l.prod))).trans
        (Nat.add_le_add (hstep_le x (hl s List.mem_cons_self))
          (ih (x * s) fun r hr ↦ hl r (List.mem_cons_of_mem s hr)))
  have hlen_le : ∀ k : K, Group.signedWordLength S_K k ≤ N * Group.signedWordLength S (k : G) := by
    intro k
    obtain ⟨l, hl, hlen, hp⟩ := Group.exists_list_prod_eq_signedWordLength hS (k : G)
    have hw := hwalk l 1 hl
    have hπ1 : π (1 : G) = 1 := hπ_coe 1
    rw [one_mul, hp, hπ1, hπ_coe k, Group.signedWordDist_one_left, hlen] at hw
    exact hw
  let C : ℕ := sSup (insert 0 (Group.signedWordLength S '' Set.range t))
  have hC_bdd : BddAbove (insert 0 (Group.signedWordLength S '' Set.range t)) :=
    ((hrange_t_fin.image _).insert 0).bddAbove
  refine ⟨N, C, hN_one, fun u v ↦ ?_, fun g ↦ ⟨π g, ?_⟩⟩
  · simpa only [Group.signedWordDist_def, Subgroup.coe_mul, Subgroup.coe_inv] using
      hlen_le (u⁻¹ * v)
  · have hmul : (π g : G)⁻¹ * g = t g := by
      simp only [π, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [Group.signedWordDist_def, hmul]
    exact le_csSup hC_bdd (Set.mem_insert_of_mem 0 ⟨t g, ⟨g, rfl⟩, rfl⟩)

/-- For any finite-index subgroup $K \le G$ with finite generating sets $S_K \subseteq K$ and
$S \subseteq G$, the inclusion $(K, d_{S_K}) \hookrightarrow (G, d_S)$ is a quasi-isometry. -/
theorem FiniteIndex.exists_isQuasiIsometry_subtype_wordMetricSpace {G : Type*} [Group G]
    (K : Subgroup G) [K.FiniteIndex] {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤) {S_K : Set K} (hSK_fin : S_K.Finite)
    (hSK : Subgroup.closure S_K = ⊤) :
    ∃ L C : ℝ, @Metric.IsQuasiIsometry K G (Group.wordMetricSpace hSK).toPseudoMetricSpace
      (Group.wordMetricSpace hS).toPseudoMetricSpace L C Subtype.val := by
  obtain ⟨N, C, hN1, hrev, hcov⟩ := schreier_signedWordDist_le K hS_fin hS hSK
  let M : ℕ := K.subtypeLipschitzConst S_K S
  let L : ℕ := max M N
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_of_le_right hN1
  have hLpos : (0 : ℝ) < (L : ℝ) := zero_lt_one.trans_le hL1
  have hML : M ≤ L := le_max_left M N
  have hNL : N ≤ L := le_max_right M N
  let pK := (Group.wordMetricSpace hSK).toPseudoMetricSpace
  let pG := (Group.wordMetricSpace hS).toPseudoMetricSpace
  refine ⟨(L : ℝ), (C : ℝ), ?_⟩
  rw [@Metric.isQuasiIsometry_iff K G pK pG, @Metric.isQuasiIsometricEmbedding_iff K G pK pG]
  refine ⟨⟨hL1, Nat.cast_nonneg C, fun u v ↦ ?_⟩, fun g ↦ ?_⟩
  · change (L : ℝ)⁻¹ * (Group.signedWordDist S_K u v : ℝ) - (C : ℝ) ≤
        (Group.signedWordDist S (u : G) (v : G) : ℝ) ∧
      (Group.signedWordDist S (u : G) (v : G) : ℝ) ≤
        (L : ℝ) * (Group.signedWordDist S_K u v : ℝ) + (C : ℝ)
    have hhi_nat : Group.signedWordDist S (u : G) (v : G) ≤ L * Group.signedWordDist S_K u v :=
      (K.lipschitz_signedWordDist_subtype hSK_fin hSK hS u v).trans
        (Nat.mul_le_mul_right _ hML)
    have hlo_nat : Group.signedWordDist S_K u v ≤ L * Group.signedWordDist S (u : G) (v : G) :=
      (hrev u v).trans (Nat.mul_le_mul_right _ hNL)
    have hhi : (Group.signedWordDist S (u : G) (v : G) : ℝ) ≤
        (L : ℝ) * (Group.signedWordDist S_K u v : ℝ) := by exact_mod_cast hhi_nat
    have hrevR : (Group.signedWordDist S_K u v : ℝ) ≤
        (L : ℝ) * (Group.signedWordDist S (u : G) (v : G) : ℝ) := by exact_mod_cast hlo_nat
    have hlo := (mul_le_mul_of_nonneg_left hrevR (inv_nonneg.mpr hLpos.le)).trans_eq
      (inv_mul_cancel_left₀ hLpos.ne' _)
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨k, hk⟩ := hcov g
    refine ⟨k, ?_⟩
    change (Group.signedWordDist S (k : G) g : ℝ) ≤ (C : ℝ)
    exact_mod_cast hk

/-- Any finite-index subgroup $K \le G$ with finite generating sets $S_K \subseteq K$ and
$S \subseteq G$ is quasi-isometric to $G$ in their word metrics. -/
theorem FiniteIndex.isQuasiIsometric_wordMetricSpace {G : Type*} [Group G]
    (K : Subgroup G) [K.FiniteIndex] {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤) {S_K : Set K} (hSK_fin : S_K.Finite)
    (hSK : Subgroup.closure S_K = ⊤) :
    @Metric.IsQuasiIsometric K G (Group.wordMetricSpace hSK).toPseudoMetricSpace
      (Group.wordMetricSpace hS).toPseudoMetricSpace := by
  obtain ⟨L, C, hqi⟩ :=
    FiniteIndex.exists_isQuasiIsometry_subtype_wordMetricSpace K hS_fin hS hSK_fin hSK
  exact ⟨L, C, Subtype.val, hqi⟩

/-- Every finite-index subgroup $K \le G$ is undistorted with respect to any finite generating sets
$S_K \subseteq K$ and $S \subseteq G$. -/
theorem FiniteIndex.isUndistortedWRT {G : Type*} [Group G] (K : Subgroup G) [K.FiniteIndex]
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    {S_K : Set K} (hSK_fin : S_K.Finite) (hSK : Subgroup.closure S_K = ⊤) :
    K.IsUndistortedWRT hSK hS := by
  obtain ⟨L, C, hqi⟩ :=
    FiniteIndex.exists_isQuasiIsometry_subtype_wordMetricSpace K hS_fin hS hSK_fin hSK
  exact ⟨L, C, @Metric.IsQuasiIsometry.isQuasiIsometricEmbedding K G
    (Group.wordMetricSpace hSK).toPseudoMetricSpace (Group.wordMetricSpace hS).toPseudoMetricSpace
    L C Subtype.val hqi⟩

/-- Every finite-index subgroup $K$ of a finitely generated group $G$ is undistorted in $G$. -/
theorem FiniteIndex.isUndistorted {G : Type*} [Group G] [Group.FG G] (K : Subgroup G)
    [K.FiniteIndex] : K.IsUndistorted := by
  obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  have : Group.FG K := Subgroup.fg_of_index_ne_zero K
  obtain ⟨S_K, hSK, hSK_fin⟩ := Group.fg_iff.mp ‹Group.FG K›
  exact (K.isUndistorted_iff_isUndistortedWRT hSK_fin hSK hS_fin hS).mpr
    (FiniteIndex.isUndistortedWRT K hS_fin hS hSK_fin hSK)

end Subgroup

/-! ### 3. Virtually Free Groups Embed Quasi-Isometrically into Countable Combinatorial Trees -/

namespace Group

private lemma isometry_mulEquiv_symm_wordMetricSpace {H K : Type*} [Group H] [Group K]
    (e : H ≃* K) {S_H : Set H} (hSH : Subgroup.closure S_H = ⊤)
    (hSK : Subgroup.closure (e '' S_H) = ⊤) :
    @Isometry K H (wordMetricSpace hSK).toPseudoEMetricSpace
      (wordMetricSpace hSH).toPseudoEMetricSpace e.symm := by
  let _ : MetricSpace K := wordMetricSpace hSK
  let _ : MetricSpace H := wordMetricSpace hSH
  refine Isometry.of_dist_eq fun u v ↦ ?_
  change (signedWordDist S_H (e.symm u) (e.symm v) : ℝ) = (signedWordDist (e '' S_H) u v : ℝ)
  have hle₁ : signedWordDist S_H (e.symm u) (e.symm v) ≤ signedWordDist (e '' S_H) u v := by
    simpa only [one_mul, MulEquiv.coe_toMonoidHom] using
      e.symm.toMonoidHom.signedWordDist_apply_le hSK hSH (M := 1) (fun p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := hp
        simpa using signedWordLength_le_one_of_mem hq) u v
  have hle₂ : signedWordDist (e '' S_H) u v ≤ signedWordDist S_H (e.symm u) (e.symm v) := by
    have h := e.toMonoidHom.signedWordDist_apply_le hSH hSK (M := 1) (fun q hq ↦
      signedWordLength_le_one_of_mem ⟨q, hq, rfl⟩) (e.symm u) (e.symm v)
    simpa only [one_mul, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using h
  exact_mod_cast le_antisymm hle₁ hle₂

/-- Every finitely generated virtually free group $(G, d_S)$ is quasi-isometric to a countable
combinatorial tree in the same universe. -/
theorem IsVirtuallyFree.exists_isQuasiIsometry_isTree.{u} {G : Type u} [Group G]
    (hG : IsVirtuallyFree G) {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : Countable V) (T : SimpleGraph V) (hT : T.IsTree) (L C : ℝ) (f : G → V),
      @Metric.IsQuasiIsometry G V (wordMetricSpace hS).toPseudoMetricSpace
        hT.connected.metricSpace.toPseudoMetricSpace L C f := by
  have : Group.FG G := Group.fg_iff.mpr ⟨S, hS, hS_fin⟩
  obtain ⟨K, n, hFI, ⟨e⟩⟩ := (isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G).mp hG
  let S_F : Set (FreeGroup (Fin n)) := Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))
  have hSF_fin : S_F.Finite := Set.finite_range _
  have hSF : Subgroup.closure S_F = ⊤ := FreeGroup.closure_range_of (Fin n)
  have hT_F : (SimpleGraph.mulCayley S_F).IsTree :=
    SimpleGraph.isTree_mulCayley_freeGroup_of (Fin n)
  let S_K : Set K := e '' S_F
  have hSK_fin : S_K.Finite := hSF_fin.image e
  have hSK : Subgroup.closure S_K = ⊤ := by
    dsimp only [S_K]
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, hSF, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr e.surjective]
  obtain ⟨L₁, C₁, hqi_sub⟩ :=
    Subgroup.FiniteIndex.exists_isQuasiIsometry_subtype_wordMetricSpace K hS_fin hS hSK_fin hSK
  obtain ⟨g, hg_qi, _, _⟩ :=
    @Metric.IsQuasiIsometry.exists_quasiInverse K G (wordMetricSpace hSK).toPseudoMetricSpace
      (wordMetricSpace hS).toPseudoMetricSpace L₁ C₁ Subtype.val hqi_sub
  let V : Type u := ULift.{u} (FreeGroup (Fin n))
  have : Group.FG (FreeGroup (Fin n)) := Group.fg_iff.mpr ⟨S_F, hSF, hSF_fin⟩
  have : Countable (FreeGroup (Fin n)) := countable_of_fg
  have hV_cnt : Countable V := Equiv.ulift.symm.surjective.countable
  let T : SimpleGraph V := SimpleGraph.comap ULift.down (SimpleGraph.mulCayley S_F)
  let φ : SimpleGraph.mulCayley S_F ≃g T :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  have hT : T.IsTree := ⟨φ.connected_iff.mp hT_F.connected, φ.isAcyclic_iff.mp hT_F.isAcyclic⟩
  let iso_e : @IsometryEquiv K (FreeGroup (Fin n)) (wordMetricSpace hSK).toPseudoEMetricSpace
      (wordMetricSpace hSF).toPseudoEMetricSpace :=
    @IsometryEquiv.mk K (FreeGroup (Fin n)) (wordMetricSpace hSK).toPseudoEMetricSpace
      (wordMetricSpace hSF).toPseudoEMetricSpace e.symm.toEquiv
      (isometry_mulEquiv_symm_wordMetricSpace e hSF hSK)
  have hmF : hT_F.connected.metricSpace = wordMetricSpace hSF :=
    mulCayley_metricSpace_eq_wordMetricSpace hSF
  let iso_φ := φ.isometryEquiv hT_F.connected hT.connected
  have hqi_e : @Metric.IsQuasiIsometry K (FreeGroup (Fin n))
      (wordMetricSpace hSK).toPseudoMetricSpace hT_F.connected.metricSpace.toPseudoMetricSpace
      1 0 iso_e := by
    rw [hmF]
    exact @IsometryEquiv.isQuasiIsometry K (FreeGroup (Fin n))
      (wordMetricSpace hSK).toPseudoMetricSpace (wordMetricSpace hSF).toPseudoMetricSpace iso_e
  have hqi_φ : @Metric.IsQuasiIsometry (FreeGroup (Fin n)) V
      hT_F.connected.metricSpace.toPseudoMetricSpace hT.connected.metricSpace.toPseudoMetricSpace
      1 0 iso_φ :=
    @IsometryEquiv.isQuasiIsometry (FreeGroup (Fin n)) V
      hT_F.connected.metricSpace.toPseudoMetricSpace hT.connected.metricSpace.toPseudoMetricSpace
      iso_φ
  have hqi_comp₁ := @Metric.IsQuasiIsometry.comp G K (FreeGroup (Fin n))
    (wordMetricSpace hS).toPseudoMetricSpace (wordMetricSpace hSK).toPseudoMetricSpace
    hT_F.connected.metricSpace.toPseudoMetricSpace L₁ (3 * L₁ * C₁) 1 0 iso_e g hqi_e hg_qi
  have hqi_comp₂ := @Metric.IsQuasiIsometry.comp G (FreeGroup (Fin n)) V
    (wordMetricSpace hS).toPseudoMetricSpace hT_F.connected.metricSpace.toPseudoMetricSpace
    hT.connected.metricSpace.toPseudoMetricSpace (L₁ * 1) (1 * (3 * L₁ * C₁) + 2 * 0) 1 0
    iso_φ (iso_e ∘ g) hqi_φ hqi_comp₁
  exact ⟨V, hV_cnt, T, hT, _, _, iso_φ ∘ iso_e ∘ g, hqi_comp₂⟩

/-- Every finitely generated virtually free group $(G, d_S)$ admits a quasi-isometric embedding
into a countable combinatorial tree in the same universe. -/
theorem IsVirtuallyFree.exists_isQuasiIsometricEmbedding_isTree.{u} {G : Type u} [Group G]
    (hG : IsVirtuallyFree G) {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : Countable V) (T : SimpleGraph V) (hT : T.IsTree) (L C : ℝ) (f : G → V),
      @Metric.IsQuasiIsometricEmbedding G V (wordMetricSpace hS).toPseudoMetricSpace
        hT.connected.metricSpace.toPseudoMetricSpace L C f := by
  obtain ⟨V, hcnt, T, hT, L, C, f, hqi⟩ := hG.exists_isQuasiIsometry_isTree hS_fin hS
  exact ⟨V, hcnt, T, hT, L, C, f, @Metric.IsQuasiIsometry.isQuasiIsometricEmbedding G V
    (wordMetricSpace hS).toPseudoMetricSpace hT.connected.metricSpace.toPseudoMetricSpace
    L C f hqi⟩

/-- Every finite group $G$ with any generating set $S$ unconditionally admits a rank-$1$
metric-tree-product embedding via the constant map into `ULift ℝ`. -/
theorem admitsTreeProductEmbedding_one_of_finite.{u} {G : Type u} [Group G] [Finite G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) :
    @Metric.AdmitsTreeProductEmbedding.{u} 1 G (wordMetricSpace hS).toPseudoMetricSpace := by
  let B : Set ℕ := insert 0 (Set.range fun p : G × G ↦ signedWordDist S p.1 p.2)
  have hB_bdd : BddAbove B := ((Set.finite_range _).insert 0).bddAbove
  let M : ℕ := sSup B
  let _ : PseudoMetricSpace G := (wordMetricSpace hS).toPseudoMetricSpace
  let f : G → Fin 1 → ULift.{u} ℝ := fun _ _ ↦ ULift.up (0 : ℝ)
  refine ⟨1, (M : ℝ), Metric.AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (T := fun _ : Fin 1 ↦ ULift.{u} ℝ) (f := f) ⟨le_rfl, Nat.cast_nonneg M, fun x y ↦ ?_⟩⟩
  have h0 : dist (f x) (f y) = 0 := by simp [f]
  have hle : (signedWordDist S x y : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_csSup hB_bdd (Set.mem_insert_of_mem 0 ⟨(x, y), rfl⟩)
  have hnn : (0 : ℝ) ≤ (signedWordDist S x y : ℝ) := Nat.cast_nonneg _
  change (1 : ℝ)⁻¹ * (signedWordDist S x y : ℝ) - (M : ℝ) ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ 1 * (signedWordDist S x y : ℝ) + (M : ℝ)
  rw [h0]
  exact ⟨by linarith, by linarith⟩

/-- The standard basis `{ofAdd (1, 0), ofAdd (0, 1)}` generates `Multiplicative (ℤ × ℤ)`. -/
theorem closure_multiplicative_prod_int_std :
    Subgroup.closure
      ({Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)),
        Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))} : Set (Multiplicative (ℤ × ℤ))) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have hdecomp : Multiplicative.ofAdd (a, b) =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ a *
        Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ b := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul, toAdd_zpow]
  rw [hdecomp]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b)

private noncomputable def isometryEquiv_addCayley_int_prod_wordMetricSpace :
    @IsometryEquiv (ℤ × ℤ) (Multiplicative (ℤ × ℤ))
      SimpleGraph.connected_addCayley_int_prod.metricSpace.toPseudoEMetricSpace
      (wordMetricSpace closure_multiplicative_prod_int_std).toPseudoEMetricSpace := by
  let S_add : Set (ℤ × ℤ) := {((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))}
  let S_mul : Set (Multiplicative (ℤ × ℤ)) :=
    {Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))}
  let φ : SimpleGraph.addCayley S_add ≃g SimpleGraph.mulCayley S_mul :=
    { toEquiv := Multiplicative.ofAdd
      map_rel_iff' := fun {p q} ↦ by
        rw [SimpleGraph.mulCayley_adj, SimpleGraph.addCayley_adj]
        simp only [S_add, S_mul, ne_eq, EmbeddingLike.apply_eq_iff_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff, ← ofAdd_neg, ← ofAdd_add] }
  have hm : (connected_mulCayley closure_multiplicative_prod_int_std).metricSpace =
      wordMetricSpace closure_multiplicative_prod_int_std :=
    mulCayley_metricSpace_eq_wordMetricSpace closure_multiplicative_prod_int_std
  rw [← hm]
  exact φ.isometryEquiv SimpleGraph.connected_addCayley_int_prod
    (connected_mulCayley closure_multiplicative_prod_int_std)

/-- The free abelian group `Multiplicative (ℤ × ℤ)` on standard generators admits a rank-$2$
metric-tree-product embedding. -/
theorem admitsTreeProductEmbedding_two_multiplicative_prod_int :
    @Metric.AdmitsTreeProductEmbedding.{0} 2 (Multiplicative (ℤ × ℤ))
      (wordMetricSpace closure_multiplicative_prod_int_std).toPseudoMetricSpace :=
  (@IsometryEquiv.admitsTreeProductEmbedding_iff.{0} 2 _ _
    SimpleGraph.connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace
    (wordMetricSpace closure_multiplicative_prod_int_std).toPseudoMetricSpace
    isometryEquiv_addCayley_int_prod_wordMetricSpace).mp
    (@Metric.AdmitsTreeProductEmbeddingWith.admitsTreeProductEmbedding.{0} 2 2 0 (ℤ × ℤ)
      SimpleGraph.connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace
      SimpleGraph.admitsTreeProductEmbeddingWith_addCayley_int_prod)

/-- Rank-$1$ sharpness: `Multiplicative (ℤ × ℤ)` on standard generators admits no rank-$1$
metric-tree-product embedding. -/
theorem not_admitsTreeProductEmbedding_one_multiplicative_prod_int :
    ¬ @Metric.AdmitsTreeProductEmbedding.{0} 1 (Multiplicative (ℤ × ℤ))
      (wordMetricSpace closure_multiplicative_prod_int_std).toPseudoMetricSpace := by
  intro h
  exact SimpleGraph.not_admitsTreeProductEmbedding_one_addCayley_int_prod
    ((@IsometryEquiv.admitsTreeProductEmbedding_iff.{0} 1 _ _
      SimpleGraph.connected_addCayley_int_prod.metricSpace.toPseudoMetricSpace
      (wordMetricSpace closure_multiplicative_prod_int_std).toPseudoMetricSpace
      isometryEquiv_addCayley_int_prod_wordMetricSpace).mpr h)

end Group
