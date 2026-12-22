module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree

/-!
# Tree-Product Calculus and Metric Tree Realizations of Combinatorial Trees

This module extends `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree` with:

1. **Under standard Lean axioms, tree-product calculus**: characterization of rank-$0$ embeddings
   by `BoundedSpace`,
   quasi-isometric invariance of `Metric.AdmitsTreeProductEmbedding`, and binary and finite-indexed
   $\ell^\infty$ product closure (`AdmitsTreeProductEmbeddingWith.prod`,
   `AdmitsTreeProductEmbedding.prod`, `AdmitsTreeProductEmbedding.pi`).
2. **Quotient-free metric tree realization of arbitrary combinatorial trees**: for any tree
   `hT : G.IsTree` (`G : SimpleGraph V`, without local finiteness or countability) and root
   `v₀ : V`, we construct the rooted $\mathbb{R}$-tree `Metric.TreeRealization hT v₀` in
   `Type u`, prove it is a geodesic metric tree (`TauCeti.IsGeodesicSpace`, `Metric.IsRealTree`)
   containing `(V, hT.connected.metricSpace)` isometrically via `TreeRealization.ofVertex hT v₀`,
   and deduce `SimpleGraph.IsTree.admitsTreeProductEmbeddingWith_one` under standard Lean axioms.
3. **Bell–Fujiwara–Buyalo corollaries**: `@[megatheorem_corollary]` transport of
   `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding` along `dist`-agreement,
   universe-polymorphic graph isomorphisms, and finite target families with uniformly
   quasi-isometrically embedded piece families.

## Main declarations

- `Metric.admitsTreeProductEmbedding_zero_iff_boundedSpace`,
  `Metric.IsQuasiIsometric.admitsTreeProductEmbedding_iff`,
  `Metric.AdmitsTreeProductEmbeddingWith.prod`, `Metric.AdmitsTreeProductEmbedding.prod`,
  `Metric.AdmitsTreeProductEmbedding.pi`
- `Metric.TreeRealization`, `Metric.treeRealization_def`, `Metric.TreeRealization.root`,
  `Metric.TreeRealization.edgePt`, `Metric.TreeRealization.ofVertex`,
  `Metric.TreeRealization.vert`, `Metric.TreeRealization.depth`, `Metric.TreeRealization.overlap`,
  `Metric.instNonemptyTreeRealization`, `Metric.instMetricSpaceTreeRealization`,
  `Metric.TreeRealization.dist_root_eq_depth`, `Metric.TreeRealization.isometry_ofVertex`,
  `Metric.instIsGeodesicSpaceTreeRealization`, `Metric.instIsRealTreeTreeRealization`,
  `SimpleGraph.IsTree.admitsTreeProductEmbeddingWith_one`
- `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding_of_dist_eq`,
  `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbeddingWith_of_dist_eq`,
  `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding_of_iso`,
  `SimpleGraph.exists_uniform_piece_treeProduct_of_finite_hasTightGeodesics`
-/

@[expose] public section

namespace Metric

/-! ### standard Lean axioms Tree-Product Calculus -/

section TreeProductCalculus

/-- A pseudometric space admits a rank-$0$ metric-tree-product embedding if and only if it is
bounded. -/
theorem admitsTreeProductEmbedding_zero_iff_boundedSpace.{u} {X : Type u} [PseudoMetricSpace X] :
    AdmitsTreeProductEmbedding.{u} 0 X ↔ BoundedSpace X := by
  constructor
  · rintro ⟨L, C, T, instT, -, -, f, hf⟩
    let _ := instT
    refine boundedSpace_iff.mpr ⟨L * C, fun x y ↦ ?_⟩
    have h0 : dist (f x) (f y) = 0 := by
      rw [show f x = f y from funext fun j ↦ j.elim0, dist_self]
    have hlo := hf.le_dist x y
    rw [h0] at hlo
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist x y ≤ C by linarith) hf.pos.le
    rwa [mul_inv_cancel_left₀ hf.pos.ne'] at hmul
  · intro hB
    obtain ⟨D, hD⟩ := boundedSpace_iff.mp hB
    let _ : ∀ j : Fin 0, MetricSpace (Fin.elim0 j) := fun j ↦ j.elim0
    let p₀ : ∀ j : Fin 0, Fin.elim0 j := fun j ↦ j.elim0
    refine ⟨1, max D 0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun _ ↦ p₀, le_rfl, le_max_right D 0, fun x y ↦ ?_⟩
    change 1⁻¹ * dist x y - max D 0 ≤ dist p₀ p₀ ∧
      dist p₀ p₀ ≤ 1 * dist x y + max D 0
    rw [dist_self, inv_one, one_mul]
    exact ⟨by linarith [hD x y, le_max_left D 0],
      by linarith [dist_nonneg (x := x) (y := y), le_max_right D 0]⟩

/-- Quasi-isometric pseudometric spaces in the same universe admit rank-$m$ metric-tree-product
embeddings simultaneously. -/
theorem IsQuasiIsometric.admitsTreeProductEmbedding_iff.{u} {m : ℕ} {X Y : Type u}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (h : IsQuasiIsometric X Y) :
    AdmitsTreeProductEmbedding.{u} m X ↔ AdmitsTreeProductEmbedding.{u} m Y :=
  ⟨fun hX ↦ let ⟨_, _, _, hg⟩ := h.symm
      hX.comp_isQuasiIsometricEmbedding hg.isQuasiIsometricEmbedding,
    fun hY ↦ let ⟨_, _, _, hf⟩ := h
      hY.comp_isQuasiIsometricEmbedding hf.isQuasiIsometricEmbedding⟩

private lemma dist_pi_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    {T : β → Type*} [∀ b, MetricSpace (T b)] (e : α ≃ β) (p q : ∀ b, T b) :
    dist (fun a ↦ p (e a)) (fun a ↦ q (e a)) = dist p q :=
  le_antisymm
    ((dist_pi_le_iff dist_nonneg).mpr fun a ↦ dist_le_pi_dist p q (e a))
    ((dist_pi_le_iff dist_nonneg).mpr fun b ↦ by
      have h := dist_le_pi_dist (fun a ↦ p (e a)) (fun a ↦ q (e a)) (e.symm b)
      have heq : dist (p (e (e.symm b))) (q (e (e.symm b))) = dist (p b) (q b) := by
        generalize hb : e (e.symm b) = b'
        have : b' = b := hb.symm.trans (e.apply_symm_apply b)
        subst this; rfl
      exact heq ▸ h)

section SumTreeAux

universe u
variable {m₁ m₂ : ℕ} {T₁ : Fin m₁ → Type u} {T₂ : Fin m₂ → Type u}

private def sumTreeAux (T₁ : Fin m₁ → Type u) (T₂ : Fin m₂ → Type u) :
    Fin m₁ ⊕ Fin m₂ → Type u
  | .inl i => T₁ i | .inr j => T₂ j

@[instance_reducible]
private def sumTreeMetricSpaceAux (inst₁ : ∀ i, MetricSpace (T₁ i))
    (inst₂ : ∀ j, MetricSpace (T₂ j)) : ∀ s, MetricSpace (sumTreeAux T₁ T₂ s)
  | .inl i => inst₁ i | .inr j => inst₂ j

private lemma sumTreeNonemptyAux (hne₁ : ∀ i, Nonempty (T₁ i))
    (hne₂ : ∀ j, Nonempty (T₂ j)) : ∀ s, Nonempty (sumTreeAux T₁ T₂ s)
  | .inl i => hne₁ i | .inr j => hne₂ j

private lemma sumTreeIsRealTreeAux (inst₁ : ∀ i, MetricSpace (T₁ i))
    (inst₂ : ∀ j, MetricSpace (T₂ j)) (ht₁ : ∀ i, @IsRealTree (T₁ i) (inst₁ i))
    (ht₂ : ∀ j, @IsRealTree (T₂ j) (inst₂ j)) :
    ∀ s, @IsRealTree (sumTreeAux T₁ T₂ s) (sumTreeMetricSpaceAux inst₁ inst₂ s)
  | .inl i => ht₁ i | .inr j => ht₂ j

private def sumTreePairAux (p₁ : ∀ i, T₁ i) (p₂ : ∀ j, T₂ j) :
    ∀ s, sumTreeAux T₁ T₂ s
  | .inl i => p₁ i | .inr j => p₂ j

private lemma dist_sumTreePairAux (inst₁ : ∀ i, MetricSpace (T₁ i))
    (inst₂ : ∀ j, MetricSpace (T₂ j))
    (p₁ q₁ : ∀ i, T₁ i) (p₂ q₂ : ∀ j, T₂ j) :
    let _ := inst₁; let _ := inst₂; let _ := sumTreeMetricSpaceAux inst₁ inst₂
    dist (sumTreePairAux p₁ p₂) (sumTreePairAux q₁ q₂) =
      max (dist p₁ q₁) (dist p₂ q₂) := by
  let _ := inst₁; let _ := inst₂; let _ := sumTreeMetricSpaceAux inst₁ inst₂
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).mpr fun s ↦ ?_
    cases s with
    | inl i => exact (dist_le_pi_dist p₁ q₁ i).trans (le_max_left _ _)
    | inr j => exact (dist_le_pi_dist p₂ q₂ j).trans (le_max_right _ _)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦
      dist_le_pi_dist (sumTreePairAux p₁ p₂) (sumTreePairAux q₁ q₂) (.inl i)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun j ↦
      dist_le_pi_dist (sumTreePairAux p₁ p₂) (sumTreePairAux q₁ q₂) (.inr j)

end SumTreeAux

/-- Quantitative binary $\ell^\infty$ product closure for metric-tree-product embeddings:
combining an $(m_1, L_1, C_1)$ embedding of $X$ and an $(m_2, L_2, C_2)$ embedding of $Y$ yields
an $(m_1 + m_2, \max(L_1, L_2), \max(C_1, C_2))$ embedding of $X \times Y$. -/
theorem AdmitsTreeProductEmbeddingWith.prod.{u} {m₁ m₂ : ℕ} {L₁ C₁ L₂ C₂ : ℝ}
    {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : AdmitsTreeProductEmbeddingWith.{u} m₁ L₁ C₁ X)
    (hY : AdmitsTreeProductEmbeddingWith.{u} m₂ L₂ C₂ Y) :
    AdmitsTreeProductEmbeddingWith.{u} (m₁ + m₂) (max L₁ L₂) (max C₁ C₂) (X × Y) := by
  obtain ⟨T₁, inst₁, hne₁, ht₁, f₁, hf₁⟩ :=
    hX.mono_params (le_max_left L₁ L₂) (le_max_left C₁ C₂)
  obtain ⟨T₂, inst₂, hne₂, ht₂, f₂, hf₂⟩ :=
    hY.mono_params (le_max_right L₁ L₂) (le_max_right C₁ C₂)
  let _ := inst₁; let _ := inst₂; let _ := sumTreeMetricSpaceAux inst₁ inst₂
  let e : Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm
  refine ⟨fun k ↦ sumTreeAux T₁ T₂ (e k),
    fun k ↦ sumTreeMetricSpaceAux inst₁ inst₂ (e k),
    fun k ↦ sumTreeNonemptyAux hne₁ hne₂ (e k),
    fun k ↦ sumTreeIsRealTreeAux inst₁ inst₂ ht₁ ht₂ (e k),
    fun p k ↦ sumTreePairAux (f₁ p.1) (f₂ p.2) (e k),
    hf₁.one_le, hf₁.nonneg, fun p q ↦ ?_⟩
  rw [dist_pi_comp_equiv e, dist_sumTreePairAux inst₁ inst₂, Prod.dist_eq]
  constructor
  · rcases le_total (dist p.1 q.1) (dist p.2 q.2) with h | h
    · rw [max_eq_right h]; exact (hf₂.le_dist p.2 q.2).trans (le_max_right _ _)
    · rw [max_eq_left h]; exact (hf₁.le_dist p.1 q.1).trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) (dist p.2 q.2)) hf₁.pos.le
      linarith [hf₁.dist_le p.1 q.1]
    · have := mul_le_mul_of_nonneg_left (le_max_right (dist p.1 q.1) (dist p.2 q.2)) hf₁.pos.le
      linarith [hf₂.dist_le p.2 q.2]

/-- Qualitative binary $\ell^\infty$ product closure for metric-tree-product embeddings. -/
theorem AdmitsTreeProductEmbedding.prod.{u} {m₁ m₂ : ℕ} {X Y : Type u}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : AdmitsTreeProductEmbedding.{u} m₁ X) (hY : AdmitsTreeProductEmbedding.{u} m₂ Y) :
    AdmitsTreeProductEmbedding.{u} (m₁ + m₂) (X × Y) :=
  let ⟨_, _, hX⟩ := hX; let ⟨_, _, hY⟩ := hY; ⟨_, _, hX.prod hY⟩

/-- Finite-indexed $\ell^\infty$ product closure for metric-tree-product embeddings:
if each $X_i$ ($i \in \iota$, `Fintype ι`) admits a rank-$m_i$ metric-tree-product embedding,
then $\prod_{i \in \iota} X_i$ admits a rank-$(\sum_i m_i)$ metric-tree-product embedding. -/
theorem AdmitsTreeProductEmbedding.pi.{u, v} {ι : Type v} [Fintype ι]
    {X : ι → Type u} [∀ i, PseudoMetricSpace (X i)] {m : ι → ℕ}
    (hX : ∀ i, AdmitsTreeProductEmbedding.{u} (m i) (X i)) :
    AdmitsTreeProductEmbedding.{max u v} (∑ i, m i) (∀ i, X i) := by
  classical
  choose L C hemb using hX
  let L₀ : ℝ := (insert 1 (Finset.univ.image L)).max' (Finset.insert_nonempty _ _)
  let C₀ : ℝ := (insert 0 (Finset.univ.image C)).max' (Finset.insert_nonempty _ _)
  have hL₀ : 1 ≤ L₀ := Finset.le_max' _ 1 (Finset.mem_insert_self _ _)
  have hL₀pos : 0 < L₀ := zero_lt_one.trans_le hL₀
  have hC₀ : 0 ≤ C₀ := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hemb' : ∀ i, AdmitsTreeProductEmbeddingWith.{u} (m i) L₀ C₀ (X i) := fun i ↦
    (hemb i).mono_params
      (Finset.le_max' _ (L i) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem L (Finset.mem_univ i))))
      (Finset.le_max' _ (C i) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem C (Finset.mem_univ i))))
  choose T instT hne htree f hf using hemb'
  let _ := instT
  have hcard : Fintype.card (Σ i : ι, Fin (m i)) = ∑ i : ι, m i := by
    rw [Fintype.card_sigma]; simp
  let e : Fin (∑ i : ι, m i) ≃ Σ i : ι, Fin (m i) := (Fintype.equivFinOfCardEq hcard).symm
  let TS : (Σ i : ι, Fin (m i)) → Type (max u v) := fun s ↦ ULift.{v} (T s.1 s.2)
  let _ : ∀ s, MetricSpace (TS s) := fun s ↦ @instMetricSpaceULift (T s.1 s.2) (instT s.1 s.2)
  let F₀ : (∀ i, X i) → ∀ s : Σ i : ι, Fin (m i), TS s :=
    fun p s ↦ ULift.up (f s.1 (p s.1) s.2)
  refine ⟨L₀, C₀, fun k ↦ TS (e k), fun _ ↦ inferInstance,
    fun k ↦ let ⟨x⟩ := hne (e k).1 (e k).2; ⟨ULift.up x⟩,
    fun k ↦ @ULift.instIsRealTree.{v, u} (T (e k).1 (e k).2) (instT (e k).1 (e k).2)
      (htree (e k).1 (e k).2),
    fun p k ↦ F₀ p (e k), hL₀, hC₀, fun p q ↦ ?_⟩
  rw [dist_pi_comp_equiv e (F₀ p) (F₀ q)]
  constructor
  · have hle : dist p q ≤ L₀ * (dist (F₀ p) (F₀ q) + C₀) := by
      refine (dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_
      have hfi : dist (f i (p i)) (f i (q i)) ≤ dist (F₀ p) (F₀ q) :=
        (dist_pi_le_iff dist_nonneg).mpr fun j ↦ dist_le_pi_dist (F₀ p) (F₀ q) ⟨i, j⟩
      have hlo := (hf i).le_dist (p i) (q i)
      have hstep : L₀⁻¹ * dist (p i) (q i) ≤ dist (F₀ p) (F₀ q) + C₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep hL₀pos.le
      rwa [mul_inv_cancel_left₀ hL₀pos.ne'] at hmul
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hL₀pos.le)
    rw [inv_mul_cancel_left₀ hL₀pos.ne'] at hmul; linarith
  · refine (dist_pi_le_iff (by positivity)).mpr fun s ↦ ?_
    have h1 := dist_le_pi_dist (f s.1 (p s.1)) (f s.1 (q s.1)) s.2
    have h2 := (hf s.1).dist_le (p s.1) (q s.1)
    have h3 := mul_le_mul_of_nonneg_left (dist_le_pi_dist p q s.1) hL₀pos.le
    change dist (f s.1 (p s.1) s.2) (f s.1 (q s.1) s.2) ≤ L₀ * dist p q + C₀
    linarith

end TreeProductCalculus

/-! ### Quotient-Free Metric Tree Realization of Any Combinatorial Tree -/

section TreeRealization

universe u

variable {V : Type u} {G : SimpleGraph V}

section CombinatorialTreeLCA

private noncomputable abbrev treePath (hT : G.IsTree) (v₀ u : V) : G.Walk v₀ u :=
  hT.connected.geodesicWalk v₀ u

private lemma treePath_eq_of_isPath (hT : G.IsTree) {u v : V} {q : G.Walk u v} (hq : q.IsPath) :
    q = hT.connected.geodesicWalk u v :=
  congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path u v).elim ⟨q, hq⟩
      ⟨_, (hT.connected.isGeodesic_geodesicWalk u v).isPath⟩)

private lemma dist_treePath_getVert (hT : G.IsTree) (v₀ u : V) {k : ℕ}
    (hk : k ≤ G.dist v₀ u) : G.dist v₀ ((treePath hT v₀ u).getVert k) = k := by
  have h := (hT.connected.isGeodesic_geodesicWalk v₀ u).dist_getVert (Nat.zero_le k)
    (by rwa [hT.connected.geodesicWalk_length])
  simpa only [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] using h

private lemma treePath_getVert_dist (hT : G.IsTree) (v₀ u : V) :
    (treePath hT v₀ u).getVert (G.dist v₀ u) = u := by
  rw [← hT.connected.geodesicWalk_length v₀ u]; exact SimpleGraph.Walk.getVert_length _

private lemma one_le_dist_of_ne (hT : G.IsTree) {v₀ v : V} (hv : v ≠ v₀) :
    (1 : ℝ) ≤ (G.dist v₀ v : ℝ) := by
  exact_mod_cast hT.connected.pos_dist_of_ne hv.symm

private lemma treePath_getVert_prefix (hT : G.IsTree) (v₀ u : V) {k i : ℕ} (hi : i ≤ k) :
    (treePath hT v₀ ((treePath hT v₀ u).getVert k)).getVert i =
      (treePath hT v₀ u).getVert i := by
  have hpath : ((treePath hT v₀ u).take k).IsPath :=
    ((hT.connected.isGeodesic_geodesicWalk v₀ u).subwalk
      ((treePath hT v₀ u).isSubwalk_take k)).isPath
  have htake : treePath hT v₀ ((treePath hT v₀ u).getVert k) = (treePath hT v₀ u).take k :=
    (treePath_eq_of_isPath hT hpath).symm
  rw [htake, SimpleGraph.Walk.take_getVert, min_eq_right hi]

private noncomputable def treeCommonDepth (hT : G.IsTree) (v₀ u w : V) : ℕ :=
  @Nat.findGreatest
    (fun k ↦ (treePath hT v₀ u).getVert k = (treePath hT v₀ w).getVert k)
    (Classical.decPred _)
    (min (G.dist v₀ u) (G.dist v₀ w))

private lemma treeCommonDepth_le_left (hT : G.IsTree) (v₀ u w : V) :
    treeCommonDepth hT v₀ u w ≤ G.dist v₀ u :=
  (@Nat.findGreatest_le _ (Classical.decPred _) (min (G.dist v₀ u) (G.dist v₀ w))).trans
    (min_le_left _ _)

private lemma treeCommonDepth_le_right (hT : G.IsTree) (v₀ u w : V) :
    treeCommonDepth hT v₀ u w ≤ G.dist v₀ w :=
  (@Nat.findGreatest_le _ (Classical.decPred _) (min (G.dist v₀ u) (G.dist v₀ w))).trans
    (min_le_right _ _)

private lemma treePath_getVert_treeCommonDepth (hT : G.IsTree) (v₀ u w : V) :
    (treePath hT v₀ u).getVert (treeCommonDepth hT v₀ u w) =
      (treePath hT v₀ w).getVert (treeCommonDepth hT v₀ u w) :=
  @Nat.findGreatest_spec 0
    (fun k ↦ (treePath hT v₀ u).getVert k = (treePath hT v₀ w).getVert k)
    (Classical.decPred _) (min (G.dist v₀ u) (G.dist v₀ w)) (Nat.zero_le _)
    (by rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero])

private lemma le_treeCommonDepth_iff (hT : G.IsTree) (v₀ u w : V) (k : ℕ) :
    k ≤ treeCommonDepth hT v₀ u w ↔
      k ≤ G.dist v₀ u ∧ k ≤ G.dist v₀ w ∧
        (treePath hT v₀ u).getVert k = (treePath hT v₀ w).getVert k := by
  constructor
  · intro hk
    refine ⟨hk.trans (treeCommonDepth_le_left hT v₀ u w),
      hk.trans (treeCommonDepth_le_right hT v₀ u w), ?_⟩
    rw [← treePath_getVert_prefix hT v₀ u hk, ← treePath_getVert_prefix hT v₀ w hk,
      treePath_getVert_treeCommonDepth hT v₀ u w]
  · rintro ⟨hku, hkw, hget⟩
    exact @Nat.le_findGreatest k
      (fun k ↦ (treePath hT v₀ u).getVert k = (treePath hT v₀ w).getVert k)
      (Classical.decPred _) (min (G.dist v₀ u) (G.dist v₀ w)) (le_min hku hkw) hget

private lemma isPath_tail_of_isPath {u v : V} {q : G.Walk u v} (hq : q.IsPath) :
    q.tail.IsPath := by
  cases q with
  | nil => exact hq
  | cons _ _ =>
    rw [SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons]
    exact hq.support_nodup.tail

private lemma support_eq_cons_tail {u v : V} (q : G.Walk u v) :
    q.support = u :: q.support.tail := by
  cases q <;> rfl

private lemma dist_add_two_mul_treeCommonDepth (hT : G.IsTree) (v₀ u w : V) :
    G.dist u w + 2 * treeCommonDepth hT v₀ u w = G.dist v₀ u + G.dist v₀ w := by
  let m : ℕ := treeCommonDepth hT v₀ u w
  let p₁ : G.Walk v₀ u := treePath hT v₀ u
  let p₂ : G.Walk v₀ w := treePath hT v₀ w
  have hm₁ : m ≤ G.dist v₀ u := treeCommonDepth_le_left hT v₀ u w
  have hm₂ : m ≤ G.dist v₀ w := treeCommonDepth_le_right hT v₀ u w
  have hmeq : p₁.getVert m = p₂.getVert m := treePath_getVert_treeCommonDepth hT v₀ u w
  let q₁ : G.Walk (p₁.getVert m) u := p₁.drop m
  let q₂ : G.Walk (p₁.getVert m) w := (p₂.drop m).copy hmeq.symm rfl
  have hq₁_geo : q₁.IsGeodesic :=
    (hT.connected.isGeodesic_geodesicWalk v₀ u).subwalk (p₁.isSubwalk_drop m)
  have hq₂_geo : q₂.IsGeodesic := by
    have h := (hT.connected.isGeodesic_geodesicWalk v₀ w).subwalk (p₂.isSubwalk_drop m)
    rw [SimpleGraph.Walk.isGeodesic_iff] at h ⊢
    rw [SimpleGraph.Walk.length_copy, h, hmeq]
  have hq₂_path : q₂.IsPath := hq₂_geo.isPath
  have hdisj : q₁.reverse.support.Disjoint q₂.support.tail := by
    intro z hz₁ hz₂
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
    have hz₂_mem : z ∈ q₂.support := List.mem_of_mem_tail hz₂
    have hz_ne : z ≠ p₁.getVert m := by
      intro hzeq
      have hnd : q₂.support.Nodup := hq₂_path.support_nodup
      rw [support_eq_cons_tail q₂] at hnd
      exact (List.nodup_cons.mp hnd).1 (hzeq ▸ hz₂)
    obtain ⟨i, hzi, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz₁
    obtain ⟨j, hzj, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz₂_mem
    have hi_le : m + i ≤ G.dist v₀ u := by
      have : i ≤ p₁.length - m := by simpa only [q₁, SimpleGraph.Walk.drop_length] using hi
      have hp₁ : p₁.length = G.dist v₀ u := hT.connected.geodesicWalk_length v₀ u
      omega
    have hj_le : m + j ≤ G.dist v₀ w := by
      have : j ≤ p₂.length - m := by
        simpa only [q₂, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length] using hj
      have hp₂ : p₂.length = G.dist v₀ w := hT.connected.geodesicWalk_length v₀ w
      omega
    have hq₁_get : q₁.getVert i = p₁.getVert (m + i) := SimpleGraph.Walk.drop_getVert p₁ m i
    have hq₂_get : q₂.getVert j = p₂.getVert (m + j) := by
      dsimp only [q₂]; rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
    rw [hq₁_get] at hzi; rw [hq₂_get] at hzj
    have hget_eq : p₁.getVert (m + i) = p₂.getVert (m + j) := hzi.trans hzj.symm
    have hij : m + i = m + j := by
      calc m + i = G.dist v₀ (p₁.getVert (m + i)) :=
            (dist_treePath_getVert hT v₀ u hi_le).symm
        _ = G.dist v₀ (p₂.getVert (m + j)) := by rw [hget_eq]
        _ = m + j := dist_treePath_getVert hT v₀ w hj_le
    have hij' : i = j := by omega
    subst hij'
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hz_ne (by simpa using hzi.symm)
    · have : m + i ≤ m :=
        (le_treeCommonDepth_iff hT v₀ u w (m + i)).mpr ⟨hi_le, hj_le, hget_eq⟩
      omega
  have happ_path : (q₁.reverse.append q₂).IsPath :=
    (SimpleGraph.Walk.isPath_append q₁.reverse q₂).mpr
      ⟨hq₁_geo.reverse.isPath, isPath_tail_of_isPath hq₂_path, hdisj⟩
  have hdist : G.dist u w = (q₁.reverse.append q₂).length := by
    rw [treePath_eq_of_isPath hT happ_path, hT.connected.geodesicWalk_length]
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hdist
  have hlen₁ : q₁.length = G.dist v₀ u - m := by
    dsimp only [q₁, p₁]; rw [SimpleGraph.Walk.drop_length, hT.connected.geodesicWalk_length]
  have hlen₂ : q₂.length = G.dist v₀ w - m := by
    dsimp only [q₂, p₂]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
      hT.connected.geodesicWalk_length]
  omega

private lemma treeGromov_eq_treeCommonDepth (hT : G.IsTree) (v₀ u w : V) :
    ((G.dist v₀ u : ℝ) + (G.dist v₀ w : ℝ) - (G.dist u w : ℝ)) / 2 =
      (treeCommonDepth hT v₀ u w : ℝ) := by
  have hR : (G.dist u w : ℝ) + 2 * (treeCommonDepth hT v₀ u w : ℝ) =
      (G.dist v₀ u : ℝ) + (G.dist v₀ w : ℝ) := by
    exact_mod_cast dist_add_two_mul_treeCommonDepth hT v₀ u w
  linarith

private lemma min_treeCommonDepth_le (hT : G.IsTree) (v₀ u v w : V) :
    min (treeCommonDepth hT v₀ u v) (treeCommonDepth hT v₀ v w) ≤
      treeCommonDepth hT v₀ u w := by
  set k := min (treeCommonDepth hT v₀ u v) (treeCommonDepth hT v₀ v w)
  obtain ⟨hku, _, huv⟩ := (le_treeCommonDepth_iff hT v₀ u v k).mp (min_le_left _ _)
  obtain ⟨_, hkw, hvw⟩ := (le_treeCommonDepth_iff hT v₀ v w k).mp (min_le_right _ _)
  exact (le_treeCommonDepth_iff hT v₀ u w k).mpr ⟨hku, hkw, huv.trans hvw⟩

private lemma treeCommonDepth_getVert (hT : G.IsTree) (v₀ u w : V) {k j : ℕ}
    (hk : k ≤ G.dist v₀ u) (hj : j ≤ G.dist v₀ w) :
    treeCommonDepth hT v₀ ((treePath hT v₀ u).getVert k) ((treePath hT v₀ w).getVert j) =
      min (min k j) (treeCommonDepth hT v₀ u w) := by
  refine le_antisymm ?_ ?_
  · set r :=
      treeCommonDepth hT v₀ ((treePath hT v₀ u).getVert k) ((treePath hT v₀ w).getVert j)
    obtain ⟨hrk, hrj, hget⟩ := (le_treeCommonDepth_iff hT v₀ _ _ r).mp le_rfl
    rw [dist_treePath_getVert hT v₀ u hk] at hrk
    rw [dist_treePath_getVert hT v₀ w hj] at hrj
    rw [treePath_getVert_prefix hT v₀ u hrk, treePath_getVert_prefix hT v₀ w hrj] at hget
    exact le_min (le_min hrk hrj)
      ((le_treeCommonDepth_iff hT v₀ u w r).mpr ⟨hrk.trans hk, hrj.trans hj, hget⟩)
  · set r := min (min k j) (treeCommonDepth hT v₀ u w)
    have hrk : r ≤ k := (min_le_left _ _).trans (min_le_left _ _)
    have hrj : r ≤ j := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨_, _, hget⟩ := (le_treeCommonDepth_iff hT v₀ u w r).mp (min_le_right _ _)
    refine (le_treeCommonDepth_iff hT v₀ _ _ r).mpr ?_
    rw [dist_treePath_getVert hT v₀ u hk, dist_treePath_getVert hT v₀ w hj,
      treePath_getVert_prefix hT v₀ u hrk, treePath_getVert_prefix hT v₀ w hrj]
    exact ⟨hrk, hrj, hget⟩

end CombinatorialTreeLCA

/-- Quotient-free metric tree realization of a combinatorial tree `G : SimpleGraph V` rooted at
`v₀ : V`. Each edge from a non-root vertex `v ≠ v₀` toward its parent is represented by
`{v : V // v ≠ v₀} × Set.Ioc (0 : ℝ) 1`, with the root `v₀` represented by `none`.
Lives in the same universe `Type u` as `V`. -/
def TreeRealization (_hT : G.IsTree) (v₀ : V) : Type u :=
  Option ({v : V // v ≠ v₀} × Set.Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `Metric.TreeRealization`. -/
theorem treeRealization_def (hT : G.IsTree) (v₀ : V) :
    TreeRealization hT v₀ = Option ({v : V // v ≠ v₀} × Set.Ioc (0 : ℝ) 1) := rfl

namespace TreeRealization

/-- The root point of `Metric.TreeRealization hT v₀`, corresponding to the base vertex `v₀`. -/
def root (hT : G.IsTree) (v₀ : V) : TreeRealization hT v₀ := none

/-- Definitional unfolding of `Metric.TreeRealization.root`. -/
theorem root_def (hT : G.IsTree) (v₀ : V) : root hT v₀ = none := rfl

/-- The point at parameter `t ∈ (0, 1]` along the parent edge terminating at `v ≠ v₀` in
`Metric.TreeRealization hT v₀`. -/
def edgePt (hT : G.IsTree) {v₀ : V} (v : V) (hv : v ≠ v₀) (t : Set.Ioc (0 : ℝ) 1) :
    TreeRealization hT v₀ :=
  some (⟨v, hv⟩, t)

/-- Definitional unfolding of `Metric.TreeRealization.edgePt`. -/
theorem edgePt_def (hT : G.IsTree) {v₀ : V} (v : V) (hv : v ≠ v₀) (t : Set.Ioc (0 : ℝ) 1) :
    edgePt hT v hv t = some (⟨v, hv⟩, t) := rfl

/-- Canonical inclusion of vertices `V` into `Metric.TreeRealization hT v₀`, sending `v₀` to
`root hT v₀` and every `v ≠ v₀` to the endpoint `t = 1` of its parent edge. -/
noncomputable def ofVertex (hT : G.IsTree) (v₀ : V) (v : V) : TreeRealization hT v₀ := by
  classical
  exact if hv : v = v₀ then root hT v₀ else edgePt hT v hv ⟨1, zero_lt_one, le_rfl⟩

/-- Definitional unfolding of `Metric.TreeRealization.ofVertex`. -/
theorem ofVertex_def (hT : G.IsTree) (v₀ : V) (v : V) :
    ofVertex hT v₀ v =
      @dite _ (v = v₀) (Classical.propDecidable _)
        (fun _ ↦ root hT v₀)
        (fun hv ↦ edgePt hT v hv ⟨1, zero_lt_one, le_rfl⟩) := rfl

/-- The vertex inclusion sends the root vertex `v₀` to `root hT v₀`. -/
@[simp]
theorem ofVertex_root (hT : G.IsTree) (v₀ : V) : ofVertex hT v₀ v₀ = root hT v₀ := by
  simp only [ofVertex_def, ↓reduceDIte]

/-- The vertex inclusion sends every non-root vertex `v ≠ v₀` to the `t = 1` endpoint of its
parent edge. -/
theorem ofVertex_ne_root (hT : G.IsTree) {v₀ v : V} (hv : v ≠ v₀) :
    ofVertex hT v₀ v = edgePt hT v hv ⟨1, zero_lt_one, le_rfl⟩ := by
  simp only [ofVertex_def, hv, ↓reduceDIte]

/-- The lower endpoint vertex of a point in `Metric.TreeRealization hT v₀` (`v₀` for the root,
and `v` for a point on the parent edge of `v ≠ v₀`). -/
def vert {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) : V :=
  match x with | none => v₀ | some (v, _) => v.val

/-- Definitional unfolding of `Metric.TreeRealization.vert`. -/
theorem vert_def {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) :
    x.vert = match x with | none => v₀ | some (v, _) => v.val := rfl

/-- The lower endpoint vertex of `root hT v₀` is `v₀`. -/
@[simp]
theorem vert_root (hT : G.IsTree) (v₀ : V) : (root hT v₀).vert = v₀ := rfl

/-- The lower endpoint vertex of an edge point `edgePt hT v hv t` is `v`. -/
@[simp]
theorem vert_edgePt (hT : G.IsTree) {v₀ : V} (v : V) (hv : v ≠ v₀) (t : Set.Ioc (0 : ℝ) 1) :
    (edgePt hT v hv t).vert = v := rfl

/-- The lower endpoint vertex of `ofVertex hT v₀ v` is `v`. -/
@[simp]
theorem vert_ofVertex (hT : G.IsTree) (v₀ v : V) : (ofVertex hT v₀ v).vert = v := by
  by_cases hv : v = v₀
  · subst hv; simp
  · rw [ofVertex_ne_root hT hv, vert_edgePt]

/-- Radial depth (distance from `root hT v₀`) of a point in `Metric.TreeRealization hT v₀`. -/
noncomputable def depth {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) : ℝ :=
  match x with | none => 0 | some (v, t) => (G.dist v₀ v.val : ℝ) - 1 + t.val

/-- Definitional unfolding of `Metric.TreeRealization.depth`. -/
theorem depth_def {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) :
    x.depth = match x with | none => 0 | some (v, t) => (G.dist v₀ v.val : ℝ) - 1 + t.val := rfl

/-- The radial depth of `root hT v₀` is `0`. -/
@[simp]
theorem depth_root (hT : G.IsTree) (v₀ : V) : (root hT v₀).depth = 0 := rfl

/-- The radial depth of `edgePt hT v hv t` is `(G.dist v₀ v : ℝ) - 1 + t`. -/
@[simp]
theorem depth_edgePt (hT : G.IsTree) {v₀ : V} (v : V) (hv : v ≠ v₀)
    (t : Set.Ioc (0 : ℝ) 1) :
    (edgePt hT v hv t).depth = (G.dist v₀ v : ℝ) - 1 + t.val := rfl

/-- The depth of every point in `Metric.TreeRealization hT v₀` is nonnegative. -/
theorem depth_nonneg {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) : 0 ≤ x.depth := by
  rcases x with _ | ⟨⟨v, hv⟩, t⟩
  · exact le_rfl
  · change 0 ≤ (G.dist v₀ v : ℝ) - 1 + t.val; linarith [one_le_dist_of_ne hT hv, t.property.1]

/-- The depth of `ofVertex hT v₀ v` equals `(G.dist v₀ v : ℝ)`. -/
@[simp]
theorem depth_ofVertex (hT : G.IsTree) (v₀ v : V) :
    (ofVertex hT v₀ v).depth = (G.dist v₀ v : ℝ) := by
  by_cases hv : v = v₀
  · subst hv; simp
  · rw [ofVertex_ne_root hT hv, depth_edgePt]; ring

private lemma depth_le_dist_vert {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) :
    x.depth ≤ (G.dist v₀ x.vert : ℝ) := by
  rcases x with _ | ⟨⟨v, _⟩, t⟩
  · change (0 : ℝ) ≤ (G.dist v₀ v₀ : ℝ); simp
  · change (G.dist v₀ v : ℝ) - 1 + t.val ≤ (G.dist v₀ v : ℝ); linarith [t.property.2]

/-- Rooted path-overlap (Gromov product based at `root hT v₀`) of two points in
`Metric.TreeRealization hT v₀`. -/
noncomputable def overlap {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) : ℝ :=
  min (min x.depth y.depth)
    (((G.dist v₀ x.vert : ℝ) + (G.dist v₀ y.vert : ℝ) - (G.dist x.vert y.vert : ℝ)) / 2)

/-- Definitional unfolding of `Metric.TreeRealization.overlap`. -/
theorem overlap_def {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    x.overlap y = min (min x.depth y.depth)
      (((G.dist v₀ x.vert : ℝ) + (G.dist v₀ y.vert : ℝ) -
        (G.dist x.vert y.vert : ℝ)) / 2) := rfl

private lemma overlap_eq_min_commonDepth {hT : G.IsTree} {v₀ : V}
    (x y : TreeRealization hT v₀) :
    x.overlap y = min (min x.depth y.depth) (treeCommonDepth hT v₀ x.vert y.vert : ℝ) := by
  rw [overlap_def, treeGromov_eq_treeCommonDepth]

private lemma overlap_self {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) :
    x.overlap x = x.depth := by
  have hhalf : ((G.dist v₀ x.vert : ℝ) + (G.dist v₀ x.vert : ℝ)) / 2 =
      (G.dist v₀ x.vert : ℝ) := by ring
  rw [overlap_def, min_self, SimpleGraph.dist_self, Nat.cast_zero, sub_zero, hhalf]
  exact min_eq_left x.depth_le_dist_vert

private lemma overlap_comm {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    x.overlap y = y.overlap x := by
  rw [overlap_def, overlap_def, min_comm x.depth y.depth, add_comm (G.dist v₀ x.vert : ℝ),
    SimpleGraph.dist_comm (u := x.vert) (v := y.vert)]

private lemma overlap_le_left {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    x.overlap y ≤ x.depth := (min_le_left _ _).trans (min_le_left _ _)

private lemma overlap_le_right {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    x.overlap y ≤ y.depth := (min_le_left _ _).trans (min_le_right _ _)

private lemma overlap_nonneg {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    0 ≤ x.overlap y := by
  rw [overlap_eq_min_commonDepth]
  exact le_min (le_min x.depth_nonneg y.depth_nonneg) (Nat.cast_nonneg _)

private lemma min_overlap_le {hT : G.IsTree} {v₀ : V} (x y z : TreeRealization hT v₀) :
    min (x.overlap y) (y.overlap z) ≤ x.overlap z := by
  rw [overlap_eq_min_commonDepth, overlap_eq_min_commonDepth, overlap_eq_min_commonDepth]
  refine le_min (le_min ?_ ?_) ?_
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · have htr : min (treeCommonDepth hT v₀ x.vert y.vert : ℝ)
        (treeCommonDepth hT v₀ y.vert z.vert : ℝ) ≤
        (treeCommonDepth hT v₀ x.vert z.vert : ℝ) := by
      exact_mod_cast min_treeCommonDepth_le hT v₀ x.vert y.vert z.vert
    exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans htr

end TreeRealization

/-- Every `Metric.TreeRealization hT v₀` is nonempty (inhabited by `root hT v₀`). -/
instance instNonemptyTreeRealization (hT : G.IsTree) (v₀ : V) :
    Nonempty (TreeRealization hT v₀) :=
  ⟨TreeRealization.root hT v₀⟩

/-- Intrinsic tree metric on `Metric.TreeRealization hT v₀`, given by
`dist x y = x.depth + y.depth - 2 * x.overlap y`. -/
noncomputable instance instMetricSpaceTreeRealization (hT : G.IsTree) (v₀ : V) :
    MetricSpace (TreeRealization hT v₀) where
  dist x y := x.depth + y.depth - 2 * x.overlap y
  dist_self x := by rw [TreeRealization.overlap_self]; ring
  dist_comm x y := by rw [TreeRealization.overlap_comm, add_comm]
  dist_triangle x y z := by
    have hxy := TreeRealization.overlap_le_right x y
    have hyz := TreeRealization.overlap_le_left y z
    have hmin := TreeRealization.min_overlap_le x y z
    rcases le_total (x.overlap y) (y.overlap z) with h | h
    · rw [min_eq_left h] at hmin; linarith
    · rw [min_eq_right h] at hmin; linarith
  eq_of_dist_eq_zero {x y} h := by
    have hxy := TreeRealization.overlap_le_left x y
    have hyx := TreeRealization.overlap_le_right x y
    have hdx : x.depth = y.depth := by linarith
    have hov : x.depth ≤ (treeCommonDepth hT v₀ x.vert y.vert : ℝ) := by
      have : x.depth = x.overlap y := by linarith
      rw [this, TreeRealization.overlap_eq_min_commonDepth]; exact min_le_right _ _
    rcases x with _ | ⟨⟨u, hu⟩, r⟩ <;> rcases y with _ | ⟨⟨w, hw⟩, s⟩
    · rfl
    · change (0 : ℝ) = (G.dist v₀ w : ℝ) - 1 + s.val at hdx
      linarith [one_le_dist_of_ne hT hw, s.property.1]
    · change (G.dist v₀ u : ℝ) - 1 + r.val = (0 : ℝ) at hdx
      linarith [one_le_dist_of_ne hT hu, r.property.1]
    · change (G.dist v₀ u : ℝ) - 1 + r.val = (G.dist v₀ w : ℝ) - 1 + s.val at hdx
      have hduw : G.dist v₀ u = G.dist v₀ w := by
        have hlt1 : (G.dist v₀ u : ℝ) < (G.dist v₀ w : ℝ) + 1 := by
            linarith [r.property.1, s.property.2]
        have hlt2 : (G.dist v₀ w : ℝ) < (G.dist v₀ u : ℝ) + 1 := by
            linarith [s.property.1, r.property.2]
        have : G.dist v₀ u < G.dist v₀ w + 1 := by exact_mod_cast hlt1
        have : G.dist v₀ w < G.dist v₀ u + 1 := by exact_mod_cast hlt2
        omega
      have hrs : r = s := Subtype.ext (by rw [hduw] at hdx; linarith)
      have hm_ge : G.dist v₀ u ≤ treeCommonDepth hT v₀ u w := by
        have hlt_m : (G.dist v₀ u : ℝ) < (treeCommonDepth hT v₀ u w : ℝ) + 1 := by
          change (G.dist v₀ u : ℝ) - 1 + r.val ≤ (treeCommonDepth hT v₀ u w : ℝ) at hov
          linarith [r.property.1]
        have : G.dist v₀ u < treeCommonDepth hT v₀ u w + 1 := by exact_mod_cast hlt_m
        omega
      obtain ⟨_, _, hget⟩ := (le_treeCommonDepth_iff hT v₀ u w (G.dist v₀ u)).mp hm_ge
      have huw : u = w := by
        rw [← treePath_getVert_dist hT v₀ u, ← treePath_getVert_dist hT v₀ w, ← hduw]; exact hget
      subst huw; rw [hrs]

namespace TreeRealization

/-- Explicit formula for the metric on `Metric.TreeRealization hT v₀`. -/
theorem dist_eq {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    dist x y = x.depth + y.depth - 2 * x.overlap y := rfl

/-- The distance from `root hT v₀` to any point `x : TreeRealization hT v₀` equals `x.depth`. -/
@[simp]
theorem dist_root_eq_depth {hT : G.IsTree} {v₀ : V} (x : TreeRealization hT v₀) :
    dist (root hT v₀) x = x.depth := by
  have hov : (root hT v₀).overlap x = 0 := by
    rw [overlap_eq_min_commonDepth, depth_root, min_eq_left x.depth_nonneg,
      min_eq_left (Nat.cast_nonneg _)]
  rw [dist_eq, depth_root, hov]; ring

/-- The Gromov product based at `root hT v₀` equals `overlap`. -/
theorem gromovProduct_root_eq_overlap {hT : G.IsTree} {v₀ : V} (x y : TreeRealization hT v₀) :
    gromovProduct (root hT v₀) x y = x.overlap y := by
  rw [gromovProduct_eq, dist_root_eq_depth, dist_root_eq_depth, dist_eq]; ring

/-- Distance between embedded vertices in `Metric.TreeRealization hT v₀` equals their
combinatorial graph distance. -/
@[simp]
theorem dist_ofVertex (hT : G.IsTree) (v₀ u w : V) :
    dist (ofVertex hT v₀ u) (ofVertex hT v₀ w) = (G.dist u w : ℝ) := by
  have hov : (ofVertex hT v₀ u).overlap (ofVertex hT v₀ w) =
      (treeCommonDepth hT v₀ u w : ℝ) := by
    rw [overlap_eq_min_commonDepth, depth_ofVertex, depth_ofVertex, vert_ofVertex, vert_ofVertex]
    refine min_eq_right (le_min ?_ ?_)
    · exact_mod_cast treeCommonDepth_le_left hT v₀ u w
    · exact_mod_cast treeCommonDepth_le_right hT v₀ u w
  rw [dist_eq, depth_ofVertex, depth_ofVertex, hov, ← treeGromov_eq_treeCommonDepth]; ring

/-- The vertex inclusion `ofVertex hT v₀ : V → TreeRealization hT v₀` is an isometry from the
combinatorial graph metric `hT.connected.metricSpace`. -/
theorem isometry_ofVertex (hT : G.IsTree) (v₀ : V) :
    @Isometry V (TreeRealization hT v₀)
      hT.connected.metricSpace.toPseudoEMetricSpace
      (instMetricSpaceTreeRealization hT v₀).toPseudoEMetricSpace
      (ofVertex hT v₀) := by
  let _ : MetricSpace V := hT.connected.metricSpace
  exact Isometry.of_dist_eq fun u w ↦ by
    rw [dist_ofVertex, SimpleGraph.Connected.metricSpace_dist_eq]

end TreeRealization

private noncomputable def treeRay (hT : G.IsTree) (v₀ u : V) (t : ℝ) : TreeRealization hT v₀ :=
  if h : 0 < t ∧ t ≤ (G.dist v₀ u : ℝ) then
    let k : ℕ := ⌈t⌉₊
    have hk_pos : 0 < k := Nat.ceil_pos.mpr h.1
    have hne : (treePath hT v₀ u).getVert k ≠ v₀ := fun heq ↦ by
      have h0 : G.dist v₀ ((treePath hT v₀ u).getVert k) = 0 := by rw [heq, SimpleGraph.dist_self]
      rw [dist_treePath_getVert hT v₀ u (Nat.ceil_le.mpr h.2)] at h0; omega
    have hr_pos : 0 < t - ((k - 1 : ℕ) : ℝ) := by
      linarith [Nat.lt_ceil.mp (Nat.sub_lt hk_pos Nat.zero_lt_one)]
    have hr_le : t - ((k - 1 : ℕ) : ℝ) ≤ 1 := by
      have h1 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hk_pos).symm
      linarith [Nat.le_ceil t]
    TreeRealization.edgePt hT ((treePath hT v₀ u).getVert k) hne
      ⟨t - ((k - 1 : ℕ) : ℝ), hr_pos, hr_le⟩
  else TreeRealization.root hT v₀

private lemma treeRay_depth (hT : G.IsTree) (v₀ u : V) {t : ℝ}
    (ht0 : 0 ≤ t) (htu : t ≤ (G.dist v₀ u : ℝ)) : (treeRay hT v₀ u t).depth = t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · simp [treeRay]
  · have hcond : 0 < t ∧ t ≤ (G.dist v₀ u : ℝ) := ⟨ht, htu⟩
    simp only [treeRay, hcond, and_self, ↓reduceDIte, TreeRealization.depth_edgePt]
    rw [dist_treePath_getVert hT v₀ u (Nat.ceil_le.mpr htu)]
    have h1 : (⌈t⌉₊ : ℝ) = ((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.ceil_pos.mpr ht)).symm
    linarith

private lemma treeRay_overlap (hT : G.IsTree) (v₀ u w : V) {a b : ℝ}
    (ha0 : 0 ≤ a) (hau : a ≤ (G.dist v₀ u : ℝ)) (hb0 : 0 ≤ b) (hbw : b ≤ (G.dist v₀ w : ℝ)) :
    (treeRay hT v₀ u a).overlap (treeRay hT v₀ w b) =
      min (min a b) (treeCommonDepth hT v₀ u w : ℝ) := by
  rw [TreeRealization.overlap_eq_min_commonDepth, treeRay_depth hT v₀ u ha0 hau,
    treeRay_depth hT v₀ w hb0 hbw]
  rcases eq_or_lt_of_le ha0 with rfl | ha
  · rw [min_eq_left hb0, min_eq_left (Nat.cast_nonneg _), min_eq_left (Nat.cast_nonneg _)]
  rcases eq_or_lt_of_le hb0 with rfl | hb
  · rw [min_eq_right ha.le, min_eq_left (Nat.cast_nonneg _), min_eq_left (Nat.cast_nonneg _)]
  have hca : 0 < a ∧ a ≤ (G.dist v₀ u : ℝ) := ⟨ha, hau⟩
  have hcb : 0 < b ∧ b ≤ (G.dist v₀ w : ℝ) := ⟨hb, hbw⟩
  have hva : (treeRay hT v₀ u a).vert = (treePath hT v₀ u).getVert ⌈a⌉₊ := by simp [treeRay, hca]
  have hvb : (treeRay hT v₀ w b).vert = (treePath hT v₀ w).getVert ⌈b⌉₊ := by simp [treeRay, hcb]
  rw [hva, hvb, treeCommonDepth_getVert hT v₀ u w (Nat.ceil_le.mpr hau) (Nat.ceil_le.mpr hbw)]
  push_cast; rw [← min_assoc, min_eq_left (min_le_min (Nat.le_ceil a) (Nat.le_ceil b))]

private lemma treeRay_dist_same (hT : G.IsTree) (v₀ u : V) {a b : ℝ}
    (ha0 : 0 ≤ a) (hau : a ≤ (G.dist v₀ u : ℝ)) (hb0 : 0 ≤ b) (hbu : b ≤ (G.dist v₀ u : ℝ)) :
    dist (treeRay hT v₀ u a) (treeRay hT v₀ u b) = |a - b| := by
  have hm : treeCommonDepth hT v₀ u u = G.dist v₀ u :=
    le_antisymm (treeCommonDepth_le_left hT v₀ u u)
      ((le_treeCommonDepth_iff hT v₀ u u (G.dist v₀ u)).mpr ⟨le_rfl, le_rfl, rfl⟩)
  rw [TreeRealization.dist_eq, treeRay_depth hT v₀ u ha0 hau, treeRay_depth hT v₀ u hb0 hbu,
    treeRay_overlap hT v₀ u u ha0 hau hb0 hbu, hm, min_eq_left ((min_le_left a b).trans hau)]
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma treeRay_self_depth (hT : G.IsTree) {v₀ : V} (x : TreeRealization hT v₀) :
    treeRay hT v₀ x.vert x.depth = x := by
  rcases x with _ | ⟨⟨u, hu⟩, r⟩
  · change treeRay hT v₀ v₀ 0 = TreeRealization.root hT v₀; simp [treeRay]
  · have h1 : 1 ≤ G.dist v₀ u := hT.connected.pos_dist_of_ne hu.symm
    have h1R : (1 : ℝ) ≤ (G.dist v₀ u : ℝ) := by exact_mod_cast h1
    have hpos : 0 < (G.dist v₀ u : ℝ) - 1 + r.val := by linarith [r.property.1]
    have hle : (G.dist v₀ u : ℝ) - 1 + r.val ≤ (G.dist v₀ u : ℝ) := by linarith [r.property.2]
    have hceil : ⌈(G.dist v₀ u : ℝ) - 1 + r.val⌉₊ = G.dist v₀ u := by
      refine le_antisymm (Nat.ceil_le.mpr hle) ?_
      have hlt : ((G.dist v₀ u - 1 : ℕ) : ℝ) < (G.dist v₀ u : ℝ) - 1 + r.val := by
        rw [Nat.cast_sub h1, Nat.cast_one]; linarith [r.property.1]
      have : G.dist v₀ u - 1 < ⌈(G.dist v₀ u : ℝ) - 1 + r.val⌉₊ := Nat.lt_ceil.mpr hlt
      omega
    have hcond : 0 < (G.dist v₀ u : ℝ) - 1 + r.val ∧
        (G.dist v₀ u : ℝ) - 1 + r.val ≤ (G.dist v₀ u : ℝ) := ⟨hpos, hle⟩
    change treeRay hT v₀ u ((G.dist v₀ u : ℝ) - 1 + r.val) = TreeRealization.edgePt hT u hu r
    simp only [treeRay, hcond, and_self, ↓reduceDIte, TreeRealization.edgePt_def]
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only; rw [hceil, treePath_getVert_dist]
    · dsimp only; rw [hceil, Nat.cast_sub h1, Nat.cast_one]; ring

/-- Every `Metric.TreeRealization hT v₀` is a geodesic metric space. -/
instance instIsGeodesicSpaceTreeRealization (hT : G.IsTree) (v₀ : V) :
    TauCeti.IsGeodesicSpace (TreeRealization hT v₀) where
  exists_isGeodesicSegment x y := by
    let u := x.vert; let w := y.vert; let m := x.overlap y
    let dx := x.depth - m; let dy := y.depth - m; let D := dist x y
    have hD : D = dx + dy := by dsimp only [D, dx, dy]; rw [TreeRealization.dist_eq]; ring
    have hm_nn := TreeRealization.overlap_nonneg x y
    have hm_x := TreeRealization.overlap_le_left x y
    have hm_y := TreeRealization.overlap_le_right x y
    have hm_c : m ≤ (treeCommonDepth hT v₀ u w : ℝ) := by
      dsimp only [m, u, w]; rw [TreeRealization.overlap_eq_min_commonDepth]; exact min_le_right _ _
    have hdx_nn : 0 ≤ dx := sub_nonneg.mpr hm_x
    have hdy_nn : 0 ≤ dy := sub_nonneg.mpr hm_y
    let φ : ℝ → TreeRealization hT v₀ := fun s ↦
      if s ≤ dx then treeRay hT v₀ u (x.depth - s) else treeRay hT v₀ w (m + (s - dx))
    have hφ_iso : ∀ s₁ ∈ Set.Icc (0 : ℝ) D, ∀ s₂ ∈ Set.Icc (0 : ℝ) D,
        dist (φ s₁) (φ s₂) = |s₁ - s₂| := by
      have hcross : ∀ {s₁ s₂ : ℝ},
          s₁ ∈ Set.Icc (0 : ℝ) D → s₂ ∈ Set.Icc (0 : ℝ) D →
          s₁ ≤ dx → dx < s₂ → dist (φ s₁) (φ s₂) = |s₁ - s₂| := by
        intro s₁ s₂ hs₁ hs₂ h1 h2
        simp only [φ, h1, not_le.mpr h2, ↓reduceIte]
        set a := x.depth - s₁; set b := m + (s₂ - dx)
        have ha0 : 0 ≤ a := by linarith
        have hau : a ≤ (G.dist v₀ u : ℝ) := by linarith [x.depth_le_dist_vert, hs₁.1]
        have hb0 : 0 ≤ b := by linarith
        have hbw : b ≤ (G.dist v₀ w : ℝ) := by linarith [y.depth_le_dist_vert, hs₂.2, hD]
        have hov : (treeRay hT v₀ u a).overlap (treeRay hT v₀ w b) = m := by
          rw [treeRay_overlap hT v₀ u w ha0 hau hb0 hbw]
          refine le_antisymm ?_ (le_min (le_min (by linarith) (by linarith)) hm_c)
          rcases eq_or_lt_of_le hm_x with hmx | hmx
          · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [hs₁.1]))
          · have hmy : m < y.depth := by linarith [hs₂.2, hD]
            have hdef : m = min (min x.depth y.depth) (treeCommonDepth hT v₀ u w : ℝ) :=
              TreeRealization.overlap_eq_min_commonDepth x y
            have hm_eq : (treeCommonDepth hT v₀ u w : ℝ) ≤ m := by
              rcases min_cases (min x.depth y.depth) (treeCommonDepth hT v₀ u w : ℝ) with
                ⟨hcase, _⟩ | ⟨hcase, _⟩
              · exfalso
                have : min x.depth y.depth = m := hcase.symm.trans hdef.symm
                rcases min_cases x.depth y.depth with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
              · exact (hdef.trans hcase).symm.le
            exact (min_le_right _ _).trans hm_eq
        rw [TreeRealization.dist_eq, treeRay_depth hT v₀ u ha0 hau,
          treeRay_depth hT v₀ w hb0 hbw, hov, abs_of_nonpos (by linarith)]
        dsimp only [a, b, dx]; ring
      intro s₁ hs₁ s₂ hs₂
      by_cases h1 : s₁ ≤ dx <;> by_cases h2 : s₂ ≤ dx
      · simp only [φ, h1, h2, ↓reduceIte]
        rw [treeRay_dist_same hT v₀ u (by linarith) (by linarith [x.depth_le_dist_vert, hs₁.1])
          (by linarith) (by linarith [x.depth_le_dist_vert, hs₂.1]),
          show x.depth - s₁ - (x.depth - s₂) = -(s₁ - s₂) by ring, abs_neg]
      · exact hcross hs₁ hs₂ h1 (lt_of_not_ge h2)
      · rw [dist_comm, abs_sub_comm]; exact hcross hs₂ hs₁ h2 (lt_of_not_ge h1)
      · simp only [φ, h1, h2, ↓reduceIte]
        have := lt_of_not_ge h1; have := lt_of_not_ge h2
        rw [treeRay_dist_same hT v₀ w (by linarith)
            (by linarith [y.depth_le_dist_vert, hs₁.2, hD])
            (by linarith) (by linarith [y.depth_le_dist_vert, hs₂.2, hD]),
          show m + (s₁ - dx) - (m + (s₂ - dx)) = s₁ - s₂ by ring]
    have hφ0 : φ 0 = x := by
      simp only [φ, hdx_nn, ↓reduceIte, sub_zero]; exact treeRay_self_depth hT x
    have hφD : φ D = y := by
      by_cases hdy0 : dy = 0
      · have hDdx : D = dx := by linarith
        simp only [φ, hDdx, le_rfl, ↓reduceIte, show x.depth - dx = m by dsimp only [dx]; ring]
        have hd0 : dist (treeRay hT v₀ u m) (treeRay hT v₀ w m) = 0 := by
          rw [TreeRealization.dist_eq,
            treeRay_depth hT v₀ u hm_nn (hm_x.trans x.depth_le_dist_vert),
            treeRay_depth hT v₀ w hm_nn (hm_y.trans y.depth_le_dist_vert),
            treeRay_overlap hT v₀ u w hm_nn (hm_x.trans x.depth_le_dist_vert)
              hm_nn (hm_y.trans y.depth_le_dist_vert),
            min_self, min_eq_left hm_c]; ring
        rw [eq_of_dist_eq_zero hd0, show m = y.depth by linarith]; exact treeRay_self_depth hT y
      · have hnot : ¬ D ≤ dx := by
          have := lt_of_le_of_ne hdy_nn (Ne.symm hdy0); linarith
        simp only [φ, hnot, ↓reduceIte,
          show m + (D - dx) = y.depth by dsimp only [dy] at hD; linarith]
        exact treeRay_self_depth hT y
    refine ⟨fun t ↦ φ (t * D), by simp [hφ0], by simp [hφD], fun s hs t ht ↦ ?_⟩
    have hDnn : 0 ≤ D := dist_nonneg
    rw [hφ_iso _ ⟨mul_nonneg hs.1 hDnn, by nlinarith [hs.2, hDnn]⟩ _
      ⟨mul_nonneg ht.1 hDnn, by nlinarith [ht.2, hDnn]⟩,
      ← sub_mul, abs_mul, abs_of_nonneg hDnn]

/-- Every `Metric.TreeRealization hT v₀` is a metric tree ($\mathbb{R}$-tree). -/
instance instIsRealTreeTreeRealization (hT : G.IsTree) (v₀ : V) :
    IsRealTree (TreeRealization hT v₀) where
  toIsGeodesicSpace := instIsGeodesicSpaceTreeRealization hT v₀
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using
      IsGromovHyperbolicWith.of_basepoint le_rfl (TreeRealization.root hT v₀) fun x y z ↦ by
        rw [sub_zero, TreeRealization.gromovProduct_root_eq_overlap,
          TreeRealization.gromovProduct_root_eq_overlap,
          TreeRealization.gromovProduct_root_eq_overlap]
        exact TreeRealization.min_overlap_le x y z

end TreeRealization

end Metric

namespace SimpleGraph

/-! ### standard Lean axioms Rank-$1$ Metric-Tree Embedding of Every Combinatorial Tree -/

/-- Every combinatorial tree (`G.IsTree`, without countability or local-finiteness hypotheses)
admits an unconditional (under standard Lean axioms) rank-$1$ $(1, 0)$-isometric metric-tree
embedding into
`Metric.TreeRealization hT v₀`. -/
theorem IsTree.admitsTreeProductEmbeddingWith_one.{u} {V : Type u} {G : SimpleGraph V}
    (hT : G.IsTree) :
    @Metric.AdmitsTreeProductEmbeddingWith.{u} 1 1 0 V
      hT.connected.metricSpace.toPseudoMetricSpace := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  let f : V → Fin 1 → Metric.TreeRealization hT v₀ :=
    fun v _ ↦ Metric.TreeRealization.ofVertex hT v₀ v
  refine Metric.AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (T := fun _ : Fin 1 ↦ Metric.TreeRealization hT v₀) (f := f)
    (Isometry.of_dist_eq (f := f) fun u w ↦ ?_).isQuasiIsometricEmbedding
  have hpi : _root_.Dist.dist (f u) (f w) = _root_.Dist.dist (f u 0) (f w 0) :=
    le_antisymm ((dist_pi_le_iff _root_.dist_nonneg).mpr fun j ↦ by rw [Fin.eq_zero j])
      (dist_le_pi_dist (f u) (f w) 0)
  rw [hpi]
  exact (Metric.TreeRealization.isometry_ofVertex hT v₀).dist_eq u w

/-! ### Bell–Fujiwara–Buyalo Tree-Product Embedding Corollaries -/

/-- Transport of `SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding` to any
pseudometric structure on `V` whose distance agrees with the graph distance of a countable
tight-geodesic graph `G`. -/
theorem HasTightGeodesics.exists_admitsTreeProductEmbedding_of_dist_eq.{u}
    {V : Type u} [PseudoMetricSpace V] [Countable V] {G : SimpleGraph V}
    (hG : G.HasTightGeodesics) (hdist : ∀ u v : V, _root_.Dist.dist u v = (G.dist u v : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ Metric.AdmitsTreeProductEmbedding.{u} m V := by
  have hid : @Isometry V V inferInstance hG.connected.metricSpace.toPseudoEMetricSpace id :=
    @Isometry.of_dist_eq V V inferInstance hG.connected.metricSpace.toPseudoMetricSpace id
      fun u v ↦ by rw [SimpleGraph.Connected.metricSpace_dist_eq, hdist u v]; rfl
  exact hG.exists_admitsTreeProductEmbedding_of_isQuasiIsometricEmbedding
    (@Isometry.isQuasiIsometricEmbedding V V inferInstance
      hG.connected.metricSpace.toPseudoMetricSpace id hid)

/-- Quantitative form of
`SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding_of_dist_eq`: provides explicit
`0 < m`, `1 ≤ L`, `0 ≤ C`, and `Metric.AdmitsTreeProductEmbeddingWith.{u} m L C V`. -/
theorem HasTightGeodesics.exists_admitsTreeProductEmbeddingWith_of_dist_eq.{u}
    {V : Type u} [PseudoMetricSpace V] [Countable V] {G : SimpleGraph V}
    (hG : G.HasTightGeodesics) (hdist : ∀ u v : V, _root_.Dist.dist u v = (G.dist u v : ℝ)) :
    ∃ (m : ℕ) (L C : ℝ), 0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧
      Metric.AdmitsTreeProductEmbeddingWith.{u} m L C V := by
  obtain ⟨m, hm, L, C, h⟩ := hG.exists_admitsTreeProductEmbedding_of_dist_eq hdist
  exact ⟨m, L, C, hm, h.one_le, h.nonneg, h⟩

/-- Universe-polymorphic transport of
`SimpleGraph.HasTightGeodesics.exists_admitsTreeProductEmbedding` along a graph isomorphism
`e : G ≃g H`. -/
theorem HasTightGeodesics.exists_admitsTreeProductEmbedding_of_iso.{u, v}
    {V : Type u} {W : Type v} [Countable V] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasTightGeodesics) (e : G ≃g H) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{v} m W
        (e.hasTightGeodesics_iff.mp hG).connected.metricSpace.toPseudoMetricSpace := by
  have _ : Countable W := e.symm.toEquiv.injective.countable
  exact (e.hasTightGeodesics_iff.mp hG).exists_admitsTreeProductEmbedding

/-- Uniform finite-family and piece-pullback Bell–Fujiwara–Buyalo embedding: for a finite family
of countable tight-geodesic graphs `(G i)` (`i ∈ ι`) and an arbitrary piece family `(P y)`
(`y ∈ Y`) mapping `(L₀, C₀)`-quasi-isometrically into `(V (μ y), (G (μ y)).dist)`, there exist
`l > 0`, `1 ≤ L`, and `0 ≤ C` embedding each `(V i, (G i).dist)` with `(L, C)` and each `P y`
with `(L * L₀, L * C₀ + C)`. -/
theorem exists_uniform_piece_treeProduct_of_finite_hasTightGeodesics.{u, v, w}
    {ι : Type v} {Y : Type w} [Finite ι]
    {V : ι → Type u} [∀ i, Countable (V i)]
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).HasTightGeodesics)
    {P : Y → Type u} [∀ y, PseudoMetricSpace (P y)] {μ : Y → ι} {L₀ C₀ : ℝ}
    {g : ∀ y, P y → V (μ y)}
    (hg : ∀ y, @Metric.IsQuasiIsometricEmbedding (P y) (V (μ y)) inferInstance
      (hG (μ y)).connected.metricSpace.toPseudoMetricSpace L₀ C₀ (g y)) :
    ∃ (l : ℕ) (L C : ℝ), 0 < l ∧ 1 ≤ L ∧ 0 ≤ C ∧
      (∀ i, @Metric.AdmitsTreeProductEmbeddingWith.{u} l L C (V i)
        (hG i).connected.metricSpace.toPseudoMetricSpace) ∧
      (∀ y, Metric.AdmitsTreeProductEmbeddingWith.{u} l (L * L₀) (L * C₀ + C) (P y)) := by
  let _ : ∀ i, PseudoMetricSpace (V i) :=
    fun i ↦ (hG i).connected.metricSpace.toPseudoMetricSpace
  exact Metric.exists_uniform_piece_treeProduct_of_finite
    (fun i ↦ (hG i).exists_admitsTreeProductEmbedding) hg

end SimpleGraph
