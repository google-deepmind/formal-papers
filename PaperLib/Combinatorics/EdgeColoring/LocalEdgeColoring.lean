module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Local Edge Colorings and Neighborhood Chromatic Size Bounds

Reusable Layer-3 foundations for $k$-local edge colorings on simple graphs (`SimpleGraph V`),
built on `SimpleGraph.EdgeLabeling`, `SimpleGraph.TopEdgeLabeling`, `SimpleGraph.Colorable`, and
`PaperLib.Combinatorics.SimpleGraph.MetricBall`.

## Main declarations

- `SimpleGraph.EdgeLabeling.incidentColorSet`, `SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff`,
  `SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj`,
  `SimpleGraph.EdgeLabeling.finite_incidentColorSet`,
  `SimpleGraph.EdgeLabeling.incidentColorSet_pullback_subset`,
  `SimpleGraph.EdgeLabeling.incidentColorSet_compRight`
- `SimpleGraph.EdgeLabeling.colorDegree`, `SimpleGraph.EdgeLabeling.colorDegree_le_degree`,
  `SimpleGraph.EdgeLabeling.colorDegree_le_card`, `SimpleGraph.EdgeLabeling.colorDegree_bot`,
  `SimpleGraph.EdgeLabeling.colorDegree_pullback_le`,
  `SimpleGraph.EdgeLabeling.colorDegree_pullback_induce_add_one_le`
- `SimpleGraph.EdgeLabeling.IsLocalEdgeColoring`,
  `SimpleGraph.EdgeLabeling.isLocalEdgeColoring_iff_exists_finset`,
  `SimpleGraph.EdgeLabeling.isLocalEdgeColoring_of_natCard_le`,
  `SimpleGraph.EdgeLabeling.isLocalEdgeColoring_fin`,
  `SimpleGraph.EdgeLabeling.IsLocalEdgeColoring.mono`,
  `SimpleGraph.EdgeLabeling.IsLocalEdgeColoring.pullback`,
  `SimpleGraph.EdgeLabeling.IsLocalEdgeColoring.compRight`
- `SimpleGraph.EdgeLabeling.localWeight`, `SimpleGraph.EdgeLabeling.localWeight_pos`,
  `SimpleGraph.EdgeLabeling.localWeight_anti`
- `SimpleGraph.TopEdgeLabeling.sum_localWeight_le_one`,
  `SimpleGraph.TopEdgeLabeling.sum_localWeight_le_one_of_chromaticNumber_le`,
  `SimpleGraph.TopEdgeLabeling.card_le_of_isLocalEdgeColoring`,
  `SimpleGraph.TopEdgeLabeling.card_le_of_isLocalEdgeColoring_of_chromaticNumber_le`,
  `SimpleGraph.TopEdgeLabeling.natCard_le_of_isLocalEdgeColoring`,
  `SimpleGraph.TopEdgeLabeling.natCard_le_of_isLocalEdgeColoring_of_chromaticNumber_le`
- `SimpleGraph.exists_nontrivial_isLocalEdgeColoring_one_fin_three`,
  `SimpleGraph.exists_nontrivial_rainbow_fin_three`,
  `SimpleGraph.TopEdgeLabeling.exists_sharp_localEdgeColoring_fin_two`

## References

* Maria Axenovich, Wouter Cames van Batenburg, Oliver Janzer, Lukas Michel, Mathieu Rundström,
  *An improved upper bound for the multicolour Ramsey number of odd cycles*, arXiv:2510.17981
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

namespace EdgeLabeling

section IncidentColors

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The set of colors appearing on edges of `G` incident to `v` under edge labeling `C`. -/
def incidentColorSet (C : G.EdgeLabeling K) (v : V) : Set K :=
  {c : K | ∃ (u : V) (h : G.Adj v u), C.get v u h = c}

/-- Definitional expansion of `EdgeLabeling.incidentColorSet`. -/
lemma incidentColorSet_def (C : G.EdgeLabeling K) (v : V) :
    C.incidentColorSet v = {c : K | ∃ (u : V) (h : G.Adj v u), C.get v u h = c} := rfl

/-- Membership characterization of `EdgeLabeling.incidentColorSet`. -/
@[simp, grind =]
lemma mem_incidentColorSet_iff {C : G.EdgeLabeling K} {v : V} {c : K} :
    c ∈ C.incidentColorSet v ↔ ∃ (u : V) (h : G.Adj v u), C.get v u h = c := Iff.rfl

/-- A color `c` lies in `C.incidentColorSet v` iff `v` has a neighbor in `C.labelGraph c`. -/
lemma mem_incidentColorSet_iff_labelGraph_adj {C : G.EdgeLabeling K} {v : V} {c : K} :
    c ∈ C.incidentColorSet v ↔ ∃ u : V, (C.labelGraph c).Adj v u := by
  simp [mem_incidentColorSet_iff, EdgeLabeling.labelGraph_adj, EdgeLabeling.get_eq]

/-- The color of an incident edge `{v, u}` belongs to `C.incidentColorSet v`. -/
lemma mem_incidentColorSet_of_adj {C : G.EdgeLabeling K} {v u : V} (h : G.Adj v u) :
    C.get v u h ∈ C.incidentColorSet v :=
  ⟨u, h, rfl⟩

/-- In a locally finite graph, the incident color set at every vertex is finite. -/
lemma finite_incidentColorSet (C : G.EdgeLabeling K) [G.LocallyFinite] (v : V) :
    (C.incidentColorSet v).Finite := by
  classical
  have hsub : C.incidentColorSet v ⊆
      ((G.neighborFinset v).attach.image fun u ↦
        C.get v u.val ((G.mem_neighborFinset v u.val).mp u.property) : Finset K) := by
    rintro c ⟨u, hu, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨u, (G.mem_neighborFinset v u).mpr hu⟩, Finset.mem_attach _ _, rfl⟩)
  exact (Finset.finite_toSet _).subset hsub

/-- On a graph with a finite vertex type, the incident color set at every vertex is finite. -/
lemma finite_incidentColorSet_of_finite (C : G.EdgeLabeling K) [Finite V] (v : V) :
    (C.incidentColorSet v).Finite := by
  classical
  have := Fintype.ofFinite V
  exact C.finite_incidentColorSet v

/-- The incident color set at any vertex of the edgeless graph is empty. -/
@[simp]
lemma incidentColorSet_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) (v : V) :
    C.incidentColorSet v = ∅ := by
  ext c
  simp

/-- Pulling back an edge labeling along a graph homomorphism shrinks incident color sets. -/
lemma incidentColorSet_pullback_hom_subset (C : G.EdgeLabeling K) (f : G' →g G) (x : V') :
    (C.pullback f).incidentColorSet x ⊆ C.incidentColorSet (f x) := by
  rintro c ⟨y, hy, rfl⟩
  exact ⟨f y, f.map_adj hy, rfl⟩

/-- Pulling back an edge labeling along a graph copy shrinks incident color sets. -/
lemma incidentColorSet_pullback_subset (C : G.EdgeLabeling K) (f : Copy G' G) (x : V') :
    (C.pullback f.toHom).incidentColorSet x ⊆ C.incidentColorSet (f x) :=
  C.incidentColorSet_pullback_hom_subset f.toHom x

/-- Restricting an edge labeling to an induced subgraph shrinks incident color sets. -/
lemma incidentColorSet_pullback_induce_subset (C : G.EdgeLabeling K) (S : Set V) (x : S) :
    (C.pullback (Embedding.induce S).toHom).incidentColorSet x ⊆ C.incidentColorSet x.val :=
  C.incidentColorSet_pullback_hom_subset (Embedding.induce S).toHom x

/-- Post-composing an edge labeling with `g : K → K'` maps incident color sets by `g`. -/
@[simp]
lemma incidentColorSet_compRight (C : G.EdgeLabeling K) (g : K → K') (v : V) :
    (C.compRight g).incidentColorSet v = g '' C.incidentColorSet v := by
  ext c'
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨C.get v u hu, C.mem_incidentColorSet_of_adj hu, rfl⟩
  · rintro ⟨c, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- The color degree of a vertex `v` under edge labeling `C`, defined as the cardinality of its
incident color set (totalized to `0` if `C.incidentColorSet v` is infinite). -/
noncomputable def colorDegree (C : G.EdgeLabeling K) (v : V) : ℕ :=
  (C.incidentColorSet v).ncard

/-- Definitional expansion of `EdgeLabeling.colorDegree`. -/
lemma colorDegree_def (C : G.EdgeLabeling K) (v : V) :
    C.colorDegree v = (C.incidentColorSet v).ncard := rfl

/-- In a locally finite graph, the color degree at `v` is at most the graph degree of `v`. -/
lemma colorDegree_le_degree (C : G.EdgeLabeling K) [G.LocallyFinite] (v : V) :
    C.colorDegree v ≤ G.degree v := by
  classical
  let s : Finset K := (G.neighborFinset v).attach.image fun u ↦
    C.get v u.val ((G.mem_neighborFinset v u.val).mp u.property)
  have hsub : C.incidentColorSet v ⊆ (s : Set K) := by
    rintro c ⟨u, hu, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨u, (G.mem_neighborFinset v u).mpr hu⟩, Finset.mem_attach _ _, rfl⟩)
  calc C.colorDegree v = (C.incidentColorSet v).ncard := rfl
    _ ≤ (s : Set K).ncard := Set.ncard_le_ncard hsub s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s
    _ ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
    _ = G.degree v := by simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- When the color palette `K` is finite, `C.colorDegree v ≤ Nat.card K`. -/
lemma colorDegree_le_natCard (C : G.EdgeLabeling K) [Finite K] (v : V) :
    C.colorDegree v ≤ Nat.card K := by
  simpa [colorDegree_def] using Set.ncard_le_ncard (Set.subset_univ (C.incidentColorSet v))
    (Set.finite_univ)

/-- When the color palette `K` is a `Fintype`, `C.colorDegree v ≤ Fintype.card K`. -/
lemma colorDegree_le_card (C : G.EdgeLabeling K) [Fintype K] (v : V) :
    C.colorDegree v ≤ Fintype.card K := by
  simpa [Nat.card_eq_fintype_card] using C.colorDegree_le_natCard v

/-- Every vertex in the edgeless graph has color degree `0`. -/
@[simp]
lemma colorDegree_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) (v : V) :
    C.colorDegree v = 0 := by
  simp [colorDegree_def]

/-- Pulling back an edge labeling along a homomorphism does not increase finite color degrees. -/
lemma colorDegree_pullback_hom_le (C : G.EdgeLabeling K) (f : G' →g G) {x : V'}
    (hfin : (C.incidentColorSet (f x)).Finite) :
    (C.pullback f).colorDegree x ≤ C.colorDegree (f x) :=
  Set.ncard_le_ncard (C.incidentColorSet_pullback_hom_subset f x) hfin

/-- Pulling back an edge labeling along a graph copy does not increase finite color degrees. -/
lemma colorDegree_pullback_le (C : G.EdgeLabeling K) (f : Copy G' G) {x : V'}
    (hfin : (C.incidentColorSet (f x)).Finite) :
    (C.pullback f.toHom).colorDegree x ≤ C.colorDegree (f x) :=
  C.colorDegree_pullback_hom_le f.toHom hfin

/-- Strict color-degree drop: if `c ∈ C.incidentColorSet v.1` with `(C.incidentColorSet v.1).Finite`
and `S` contains no neighbor of `v.1` in `C.labelGraph c`, then restricting `C` to `G.induce S`
drops the color degree at `v` by at least `1`. -/
theorem colorDegree_pullback_induce_add_one_le (C : G.EdgeLabeling K) {S : Set V} (v : S) {c : K}
    (hfin : (C.incidentColorSet v.val).Finite) (hc : c ∈ C.incidentColorSet v.val)
    (hno : ∀ u ∈ S, ¬ (C.labelGraph c).Adj v.val u) :
    (C.pullback (Embedding.induce S).toHom).colorDegree v + 1 ≤ C.colorDegree v.val := by
  have hsub : (C.pullback (Embedding.induce S).toHom).incidentColorSet v ⊆
      C.incidentColorSet v.val \ {c} := by
    rintro d ⟨u, hu, rfl⟩
    refine ⟨C.incidentColorSet_pullback_induce_subset S v ⟨u, hu, rfl⟩, fun hd ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hd
    have hc_eq : C ⟨s(v.val, u.val), hu⟩ = c := hd
    have hadj : (C.labelGraph c).Adj v.val u.val :=
      (EdgeLabeling.labelGraph_adj v.val u.val).mpr ⟨hu, hc_eq⟩
    exact hno u.val u.property hadj
  have hle := Set.ncard_le_ncard hsub hfin.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hc] at hle
  have hpos : 0 < (C.incidentColorSet v.val).ncard := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
  rw [colorDegree_def, colorDegree_def]
  omega

/-- Post-composing an edge labeling with `g : K → K'` does not increase finite color degrees. -/
lemma colorDegree_compRight_le (C : G.EdgeLabeling K) (g : K → K') {v : V}
    (hfin : (C.incidentColorSet v).Finite) :
    (C.compRight g).colorDegree v ≤ C.colorDegree v := by
  rw [colorDegree_def, colorDegree_def, incidentColorSet_compRight]
  exact Set.ncard_image_le hfin

end IncidentColors

section LocalEdgeColoring

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- An edge labeling `C` of `G` is a **`k`-local edge coloring** if every vertex has a finite
incident color set of cardinality at most `k`. -/
def IsLocalEdgeColoring (C : G.EdgeLabeling K) (k : ℕ) : Prop :=
  ∀ v : V, (C.incidentColorSet v).Finite ∧ (C.incidentColorSet v).ncard ≤ k

/-- Definitional expansion of `EdgeLabeling.IsLocalEdgeColoring`. -/
lemma isLocalEdgeColoring_def (C : G.EdgeLabeling K) (k : ℕ) :
    C.IsLocalEdgeColoring k =
      (∀ v : V, (C.incidentColorSet v).Finite ∧ (C.incidentColorSet v).ncard ≤ k) := rfl

/-- Characterization of `EdgeLabeling.IsLocalEdgeColoring`. -/
@[simp, grind =]
lemma isLocalEdgeColoring_iff {C : G.EdgeLabeling K} {k : ℕ} :
    C.IsLocalEdgeColoring k ↔
      ∀ v : V, (C.incidentColorSet v).Finite ∧ (C.incidentColorSet v).ncard ≤ k := Iff.rfl

/-- An edge labeling is `k`-local iff every vertex's incident color set is covered by a `Finset`
of size at most `k`. -/
lemma isLocalEdgeColoring_iff_exists_finset {C : G.EdgeLabeling K} {k : ℕ} :
    C.IsLocalEdgeColoring k ↔
      ∀ v : V, ∃ S : Finset K, S.card ≤ k ∧ C.incidentColorSet v ⊆ S := by
  constructor
  · intro h v
    obtain ⟨hfin, hcard⟩ := h v
    refine ⟨hfin.toFinset, ?_, fun c hc ↦ hfin.mem_toFinset.mpr hc⟩
    rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]
  · intro h v
    obtain ⟨S, hcard, hsub⟩ := h v
    exact ⟨S.finite_toSet.subset hsub,
      (Set.ncard_le_ncard hsub S.finite_toSet).trans (by simpa using hcard)⟩

/-- A `k`-local edge coloring has finite incident color sets at every vertex. -/
lemma IsLocalEdgeColoring.finite_incidentColorSet {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsLocalEdgeColoring k) (v : V) : (C.incidentColorSet v).Finite :=
  (hC v).1

/-- A `k`-local edge coloring has color degree at most `k` at every vertex. -/
lemma IsLocalEdgeColoring.colorDegree_le {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsLocalEdgeColoring k) (v : V) : C.colorDegree v ≤ k :=
  (hC v).2

/-- Any edge labeling taking values in a finite palette of size at most `k` is `k`-local. -/
lemma isLocalEdgeColoring_of_natCard_le (C : G.EdgeLabeling K) [Finite K] {k : ℕ}
    (hk : Nat.card K ≤ k) : C.IsLocalEdgeColoring k := fun v ↦
  ⟨Set.toFinite _, (C.colorDegree_le_natCard v).trans hk⟩

/-- Any edge labeling with palette `Fin k` is `k`-local. -/
lemma isLocalEdgeColoring_fin {k : ℕ} (C : G.EdgeLabeling (Fin k)) : C.IsLocalEdgeColoring k :=
  C.isLocalEdgeColoring_of_natCard_le (by simp)

/-- Monotonicity of `IsLocalEdgeColoring` in the bound `k`. -/
lemma IsLocalEdgeColoring.mono {C : G.EdgeLabeling K} {k k' : ℕ} (hC : C.IsLocalEdgeColoring k)
    (hk : k ≤ k') : C.IsLocalEdgeColoring k' := fun v ↦
  ⟨(hC v).1, (hC v).2.trans hk⟩

/-- Pulling back a `k`-local edge coloring along a graph homomorphism yields a `k`-local edge
coloring. -/
lemma IsLocalEdgeColoring.pullback_hom {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsLocalEdgeColoring k) (f : G' →g G) : (C.pullback f).IsLocalEdgeColoring k :=
  fun x ↦ ⟨(hC (f x)).1.subset (C.incidentColorSet_pullback_hom_subset f x),
    (C.colorDegree_pullback_hom_le f (hC (f x)).1).trans (hC (f x)).2⟩

/-- Pulling back a `k`-local edge coloring along a graph copy yields a `k`-local edge coloring. -/
lemma IsLocalEdgeColoring.pullback {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsLocalEdgeColoring k) (f : Copy G' G) : (C.pullback f.toHom).IsLocalEdgeColoring k :=
  hC.pullback_hom f.toHom

/-- Post-composing a `k`-local edge coloring with any function `g : K → K'` yields a `k`-local
edge coloring. -/
lemma IsLocalEdgeColoring.compRight {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsLocalEdgeColoring k) (g : K → K') : (C.compRight g).IsLocalEdgeColoring k :=
  fun v ↦ ⟨by rw [incidentColorSet_compRight]; exact (hC v).1.image g,
    (C.colorDegree_compRight_le g (hC v).1).trans (hC v).2⟩

end LocalEdgeColoring

section LocalWeight

variable {V K : Type*} {G : SimpleGraph V}

/-- Local vertex weight `((χ * k^(1/ℓ)) ^ (C.colorDegree v))⁻¹` used in the Axenovich--Cames
van Batenburg--Janzer--Michel--Rundström induction for `k`-local edge colorings. -/
noncomputable def localWeight (C : G.EdgeLabeling K) (k ℓ χ : ℕ) (v : V) : ℝ :=
  (((χ : ℝ) * (k : ℝ) ^ (1 / (ℓ : ℝ))) ^ (C.colorDegree v))⁻¹

/-- Definitional expansion of `EdgeLabeling.localWeight`. -/
lemma localWeight_def (C : G.EdgeLabeling K) (k ℓ χ : ℕ) (v : V) :
    C.localWeight k ℓ χ v = (((χ : ℝ) * (k : ℝ) ^ (1 / (ℓ : ℝ))) ^ (C.colorDegree v))⁻¹ := rfl

/-- Positivity of `EdgeLabeling.localWeight` when `0 < k` and `0 < χ`. -/
lemma localWeight_pos (C : G.EdgeLabeling K) {k ℓ χ : ℕ} (hk : 0 < k) (hχ : 0 < χ) (v : V) :
    0 < C.localWeight k ℓ χ v :=
  inv_pos.mpr (pow_pos (mul_pos (Nat.cast_pos.mpr hχ)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _)) _)

/-- Nonnegativity of `EdgeLabeling.localWeight`. -/
lemma localWeight_nonneg (C : G.EdgeLabeling K) (k ℓ χ : ℕ) (v : V) :
    0 ≤ C.localWeight k ℓ χ v :=
  inv_nonneg.mpr (pow_nonneg (mul_nonneg (Nat.cast_nonneg χ)
    (Real.rpow_nonneg (Nat.cast_nonneg k) _)) _)

/-- At a vertex of color degree `0`, `EdgeLabeling.localWeight` equals `1`. -/
lemma localWeight_eq_one_of_colorDegree_eq_zero (C : G.EdgeLabeling K) (k ℓ χ : ℕ) {v : V}
    (hv : C.colorDegree v = 0) : C.localWeight k ℓ χ v = 1 := by
  simp [localWeight_def, hv]

private lemma base_ge_one {k ℓ χ : ℕ} (hk : 1 ≤ k) (hχ : 1 ≤ χ) :
    1 ≤ (χ : ℝ) * (k : ℝ) ^ (1 / (ℓ : ℝ)) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hχ)
    (Real.one_le_rpow (by exact_mod_cast hk) (one_div_nonneg.mpr (Nat.cast_nonneg ℓ)))

/-- Monotonicity of `EdgeLabeling.localWeight` in the color degree: larger color degree gives
smaller or equal weight whenever `1 ≤ k` and `1 ≤ χ`. -/
lemma localWeight_anti {V₁ V₂ K₁ K₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {C₁ : G₁.EdgeLabeling K₁} {C₂ : G₂.EdgeLabeling K₂} {k ℓ χ : ℕ}
    (hk : 1 ≤ k) (hχ : 1 ≤ χ) {v₁ : V₁} {v₂ : V₂}
    (hdeg : C₁.colorDegree v₁ ≤ C₂.colorDegree v₂) :
    C₂.localWeight k ℓ χ v₂ ≤ C₁.localWeight k ℓ χ v₁ := by
  have hb1 : 1 ≤ (χ : ℝ) * (k : ℝ) ^ (1 / (ℓ : ℝ)) := base_ge_one hk hχ
  have hb0 : 0 < (χ : ℝ) * (k : ℝ) ^ (1 / (ℓ : ℝ)) := lt_of_lt_of_le zero_lt_one hb1
  rw [localWeight_def, localWeight_def]
  exact inv_anti₀ (pow_pos hb0 _) (pow_right_mono₀ hb1 hdeg)

end LocalWeight

end EdgeLabeling

namespace TopEdgeLabeling

section WeightBound

variable {V V' K : Type*}

/-- Pulling back a `k`-local edge labeling of a complete graph along an injection `V' ↪ V` yields
a `k`-local edge labeling of the complete graph on `V'`. -/
lemma IsLocalEdgeColoring.pullback {C : TopEdgeLabeling V K} {k : ℕ}
    (hC : C.IsLocalEdgeColoring k) (f : V' ↪ V) : (C.pullback f).IsLocalEdgeColoring k :=
  EdgeLabeling.IsLocalEdgeColoring.pullback_hom hC ⟨f, by simp⟩

private def labelGraphHomPullback {C : TopEdgeLabeling V K} (f : V' ↪ V) (c : K) :
    ((C.pullback f).labelGraph c) →g (C.labelGraph c) where
  toFun := f
  map_rel' {x y} hxy := by
    rw [TopEdgeLabeling.labelGraph_adj] at hxy ⊢
    obtain ⟨hne, hc⟩ := hxy
    exact ⟨f.injective.ne hne, hc⟩

private lemma colorable_induce_metricBall_pullback {C : TopEdgeLabeling V K} {χ ℓ : ℕ}
    (f : V' ↪ V)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ)
    (u : V') (c : K) :
    (((C.pullback f).labelGraph c).induce (((C.pullback f).labelGraph c).metricBall u ℓ)).Colorable
      χ := by
  let φ : ((C.pullback f).labelGraph c) →g (C.labelGraph c) := labelGraphHomPullback f c
  have hmem : ∀ y ∈ ((C.pullback f).labelGraph c).metricBall u ℓ,
      f y ∈ (C.labelGraph c).metricBall (f u) ℓ := by
    intro y hy
    change (C.labelGraph c).edist (φ u) (φ y) ≤ ℓ
    exact (φ.edist_le u y).trans (mem_metricBall_iff.mp hy)
  let ψ : (((C.pullback f).labelGraph c).induce
      (((C.pullback f).labelGraph c).metricBall u ℓ)) →g
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall (f u) ℓ)) :=
    { toFun := fun y ↦ ⟨f y.val, hmem y.val y.property⟩
      map_rel' := fun {x y} hxy ↦ φ.map_adj hxy }
  exact (hcol (f u) c).of_hom ψ

private noncomputable def setSum [Fintype V] (s : Set V) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ u : V, if u ∈ s then w u else 0

private lemma setSum_eq_sum_ite [Fintype V] (s : Set V) [DecidablePred (· ∈ s)] (w : V → ℝ) :
    setSum s w = ∑ u : V, if u ∈ s then w u else 0 := by
  unfold setSum
  congr 1
  ext u
  split_ifs <;> rfl

private lemma setSum_univ [Fintype V] (w : V → ℝ) : setSum Set.univ w = ∑ u : V, w u := by
  simp [setSum]

private lemma setSum_singleton [Fintype V] (v : V) (w : V → ℝ) : setSum {v} w = w v := by
  classical
  rw [setSum_eq_sum_ite]
  simp

private lemma setSum_nonneg [Fintype V] {s : Set V} {w : V → ℝ} (hw0 : ∀ x, 0 ≤ w x) :
    0 ≤ setSum s w := by
  classical
  rw [setSum_eq_sum_ite]
  exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact hw0 u; exact le_rfl]

private lemma setSum_mono [Fintype V] {s t : Set V} (hst : s ⊆ t) {w : V → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) : setSum s w ≤ setSum t w := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hs : u ∈ s
  · simp [hs, hst hs]
  · by_cases ht : u ∈ t <;> simp [hs, ht, hw0 u]

private lemma setSum_le_setSum [Fintype V] {s : Set V} {f g : V → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hs : u ∈ s <;> simp [hs, hfg]

private lemma setSum_mul_left [Fintype V] (s : Set V) (c : ℝ) (w : V → ℝ) :
    c * setSum s w = setSum s (fun x ↦ c * w x) := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

private lemma setSum_union [Fintype V] {s t : Set V} (hdisj : Disjoint s t) (w : V → ℝ) :
    setSum (s ∪ t) w = setSum s w + setSum t w := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite, setSum_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hs : u ∈ s
  · simp [hs, Set.disjoint_left.mp hdisj hs]
  · by_cases ht : u ∈ t <;> simp [hs, ht]

private lemma setSum_add_compl [Fintype V] (s : Set V) (w : V → ℝ) :
    setSum s w + setSum sᶜ w = ∑ u : V, w u := by
  rw [← setSum_union disjoint_compl_right, Set.union_compl_self, setSum_univ]

private lemma setSum_biUnion_le [Fintype V] {ι : Type*} (I : Finset ι) (f : ι → Set V)
    {w : V → ℝ} (hw0 : ∀ x, 0 ≤ w x) :
    setSum (⋃ c ∈ I, f c) w ≤ ∑ c ∈ I, setSum (f c) w := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [setSum]
  | @insert a s has ih =>
    have hunion : (⋃ c ∈ insert a s, f c) = f a ∪ (⋃ c ∈ s, f c) := by ext u; simp
    have hsplit : setSum (f a ∪ (⋃ c ∈ s, f c)) w ≤
        setSum (f a) w + setSum (⋃ c ∈ s, f c) w := by
      rw [setSum_eq_sum_ite, setSum_eq_sum_ite, setSum_eq_sum_ite, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases ha : u ∈ f a <;> by_cases hs : u ∈ ⋃ c ∈ s, f c <;> simp [ha, hs, hw0 u]
    rw [hunion, Finset.sum_insert has]
    exact hsplit.trans (by gcongr)

private lemma setSum_metricBall_succ [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ)
    (w : V → ℝ) :
    setSum (G.metricBall v (r + 1)) w =
      setSum (G.metricBall v r) w + setSum (G.metricSphere v (r + 1)) w := by
  have hunion : G.metricBall v (r + 1) = G.metricBall v r ∪ G.metricSphere v (r + 1) := by
    ext u; simp only [Set.mem_union, mem_metricBall_iff, mem_metricSphere_iff]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inr heq
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        rw [← hd] at hlt ⊢
        exact Or.inl (by exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hlt))
    · rintro (h | h)
      · exact h.trans (Nat.cast_le.mpr (Nat.le_succ r))
      · exact h.le
  have hdisj : Disjoint (G.metricBall v r) (G.metricSphere v (r + 1)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    rw [mem_metricBall_iff] at h1; rw [mem_metricSphere_iff] at h2; rw [h2] at h1
    have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self r
    exact absurd (hlt.trans_le h1) (lt_irrefl _)
  rw [hunion, setSum_union hdisj]

private lemma setSum_subtype [Fintype V] {U A : Set V} [Fintype {x : V // x ∈ U}]
    (hAU : A ⊆ U) (w : V → ℝ) :
    setSum {x : {x : V // x ∈ U} | x.val ∈ A} (fun x ↦ w x.val) = setSum A w := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.val)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hAU (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma exists_color_sphere_one_bound [Fintype V]
    {C : TopEdgeLabeling V K} {k ℓ χ : ℕ} (hC : C.IsLocalEdgeColoring k)
    (v u₀ : V) (hu₀ : u₀ ≠ v) :
    ∃ c ∈ C.incidentColorSet v,
      setSum ({v}ᶜ : Set V) (C.localWeight k ℓ χ) ≤
        (k : ℝ) * setSum ((C.labelGraph c).metricSphere v 1) (C.localWeight k ℓ χ) := by
  classical
  let w : V → ℝ := C.localWeight k ℓ χ
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ C.localWeight_nonneg k ℓ χ x
  let I : Finset K := (hC v).1.toFinset
  have hI_card : I.card ≤ k := by
    simpa [I, Set.ncard_eq_toFinset_card _ (hC v).1] using (hC v).2
  let N : K → Set V := fun c ↦ (C.labelGraph c).metricSphere v 1
  have hI_ne : I.Nonempty :=
    ⟨C.get v u₀ hu₀.symm, (hC v).1.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj hu₀.symm)⟩
  have hcov : ({v}ᶜ : Set V) ⊆ ⋃ c ∈ I, N c := by
    intro u hu
    have huv : v ≠ u := Ne.symm hu
    refine Set.mem_iUnion₂.mpr ⟨C.get v u huv,
      (hC v).1.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj huv), ?_⟩
    rw [mem_metricSphere_iff, Nat.cast_one, edist_eq_one_iff_adj, TopEdgeLabeling.labelGraph_adj]
    exact ⟨huv, rfl⟩
  obtain ⟨c, hcI, hcmax⟩ := Finset.exists_max_image I (fun c ↦ setSum (N c) w) hI_ne
  refine ⟨c, (hC v).1.mem_toFinset.mp hcI, ?_⟩
  calc setSum ({v}ᶜ : Set V) w
      ≤ ∑ d ∈ I, setSum (N d) w := (setSum_mono hcov hw0).trans (setSum_biUnion_le I N hw0)
    _ ≤ ∑ _d ∈ I, setSum (N c) w := Finset.sum_le_sum fun d hd ↦ hcmax d hd
    _ = (I.card : ℝ) * setSum (N c) w := by simp
    _ ≤ (k : ℝ) * setSum (N c) w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card) (setSum_nonneg hw0)

private lemma exists_ball_step_le [Fintype V]
    {C : TopEdgeLabeling V K} {k ℓ χ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ)
    (hC : C.IsLocalEdgeColoring k) {v : V} {c : K} (hc : c ∈ C.incidentColorSet v)
    (hsphere : setSum ({v}ᶜ : Set V) (C.localWeight k ℓ χ) ≤
      (k : ℝ) * setSum ((C.labelGraph c).metricSphere v 1) (C.localWeight k ℓ χ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ ℓ ∧
      setSum ((C.labelGraph c).metricSphere v (i + 1)) (C.localWeight k ℓ χ) ≤
        ((k : ℝ) ^ (1 / (ℓ : ℝ)) - 1) *
          setSum ((C.labelGraph c).metricBall v i) (C.localWeight k ℓ χ) := by
  classical
  let Gc := C.labelGraph c
  let w : V → ℝ := C.localWeight k ℓ χ
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ C.localWeight_nonneg k ℓ χ x
  have hα_ge : 1 ≤ (k : ℝ) ^ (1 / (ℓ : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hk) (one_div_nonneg.mpr (Nat.cast_nonneg ℓ))
  by_cases hfull : Gc.metricBall v 1 = Set.univ
  · refine ⟨1, le_rfl, hℓ, ?_⟩
    have hS2 : Gc.metricSphere v 2 = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false, mem_metricSphere_iff]
      have hle : Gc.edist v u ≤ 1 := mem_metricBall_iff.mp (hfull.symm ▸ Set.mem_univ u)
      intro heq; rw [heq] at hle; exact absurd hle (by decide)
    simpa [Gc, w, hS2, setSum] using
      mul_nonneg (sub_nonneg.mpr hα_ge) (setSum_nonneg (s := Gc.metricBall v 1) hw0)
  · have hne_univ : ∃ u₁ : V, u₁ ∉ Gc.metricBall v 1 := by
      by_contra h; push Not at h; exact hfull (Set.eq_univ_iff_forall.mpr h)
    obtain ⟨u₁, hu₁⟩ := hne_univ
    have hu₁_ne : v ≠ u₁ := fun h ↦ hu₁ (h ▸ Gc.self_mem_metricBall v 1)
    have hc_ne : C.get v u₁ hu₁_ne ≠ c := by
      intro hcol; apply hu₁; rw [mem_metricBall_iff]
      rw [edist_eq_one_iff_adj.mpr ((TopEdgeLabeling.labelGraph_adj v u₁).mpr ⟨hu₁_ne, hcol⟩)]
      simp
    have hcard_I : 2 ≤ (hC v).1.toFinset.card :=
      Finset.one_lt_card.mpr ⟨c, (hC v).1.mem_toFinset.mpr hc, C.get v u₁ hu₁_ne,
        (hC v).1.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj hu₁_ne), hc_ne.symm⟩
    have hk2 : 2 ≤ k := hcard_I.trans (by
      simpa [Set.ncard_eq_toFinset_card _ (hC v).1] using (hC v).2)
    have hk_gt : (1 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hk2
    have htotal_lt : ∑ u : V, w u < (k : ℝ) * setSum (Gc.metricBall v 1) w := by
      have hsplit : ∑ u : V, w u = w v + setSum ({v}ᶜ : Set V) w := by
        simpa [setSum_singleton] using (setSum_add_compl ({v} : Set V) w).symm
      have hB1 : setSum (Gc.metricBall v 1) w = w v + setSum (Gc.metricSphere v 1) w := by
        simpa [metricBall_zero, setSum_singleton] using setSum_metricBall_succ Gc v 0 w
      rw [hsplit, hB1, mul_add]
      exact add_lt_add_of_lt_of_le (lt_mul_of_one_lt_left (C.localWeight_pos hk hχ v) hk_gt) hsphere
    by_contra hno; push Not at hno
    let α : ℝ := (k : ℝ) ^ (1 / (ℓ : ℝ))
    have hα_pos : 0 ≤ α := le_trans zero_le_one hα_ge
    have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ ℓ →
        α * setSum (Gc.metricBall v i) w < setSum (Gc.metricBall v (i + 1)) w := by
      intro i hi1 hiℓ
      have hlt := hno i hi1 hiℓ
      rw [setSum_metricBall_succ Gc v i w]; dsimp only [α, Gc, w] at hlt ⊢; linarith
    have hchain : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
        α ^ j * setSum (Gc.metricBall v 1) w ≤ setSum (Gc.metricBall v (1 + j)) w := by
      intro j hj1
      induction j with
      | zero => omega
      | succ j ih =>
        intro hjℓ
        by_cases hj0 : j = 0
        · subst hj0; simpa using (hstep 1 le_rfl hℓ).le
        · have ih' := ih (Nat.pos_of_ne_zero hj0) (Nat.le_of_succ_le hjℓ)
          have hs := hstep (1 + j) (by omega) (by omega)
          calc α ^ (j + 1) * setSum (Gc.metricBall v 1) w
              = α * (α ^ j * setSum (Gc.metricBall v 1) w) := by ring
            _ ≤ α * setSum (Gc.metricBall v (1 + j)) w := mul_le_mul_of_nonneg_left ih' hα_pos
            _ ≤ setSum (Gc.metricBall v (1 + j + 1)) w := hs.le
    have hℓ_pow : α ^ ℓ = (k : ℝ) := by
      have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc α ^ ℓ = ((k : ℝ) ^ (1 / (ℓ : ℝ))) ^ (ℓ : ℝ) := by rw [Real.rpow_natCast]
        _ = (k : ℝ) ^ ((1 / (ℓ : ℝ)) * (ℓ : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg k)]
        _ = (k : ℝ) := by rw [one_div_mul_cancel hℓ0, Real.rpow_one]
    have hcontra : ∑ u : V, w u < ∑ u : V, w u :=
      htotal_lt.trans_le (by
        rw [← hℓ_pow]
        exact (hchain ℓ hℓ le_rfl).trans
          ((setSum_mono (Set.subset_univ _) hw0).trans_eq (setSum_univ w)))
    exact lt_irrefl _ hcontra

private lemma exists_indep_subset_weight_ge [Fintype V]
    {G : SimpleGraph V} {χ : ℕ} (hχ : 1 ≤ χ) {S : Set V}
    (hcol : (G.induce S).Colorable χ) (w : V → ℝ) (hw0 : ∀ x, 0 ≤ w x) :
    ∃ S' : Set V, S' ⊆ S ∧ G.IsIndepSet S' ∧ setSum S w ≤ (χ : ℝ) * setSum S' w := by
  classical
  let col : (G.induce S).Coloring (Fin χ) := Classical.choice hcol
  let part : Fin χ → Set V := fun a ↦ {x : V | ∃ hx : x ∈ S, col ⟨x, hx⟩ = a}
  have hcov : S ⊆ ⋃ a ∈ (Finset.univ : Finset (Fin χ)), part a := fun x hxS ↦
    Set.mem_iUnion₂.mpr ⟨col ⟨x, hxS⟩, Finset.mem_univ _, hxS, rfl⟩
  have hsum : setSum S w ≤ ∑ a : Fin χ, setSum (part a) w :=
    (setSum_mono hcov hw0).trans (setSum_biUnion_le Finset.univ part hw0)
  have hne : (Finset.univ : Finset (Fin χ)).Nonempty := ⟨⟨0, hχ⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, hamax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin χ))
    (fun b ↦ setSum (part b) w) hne
  refine ⟨part a, fun x ⟨hxS, _⟩ ↦ hxS, ?_, ?_⟩
  · rintro x ⟨hxS, hxc⟩ y ⟨hyS, hyc⟩ _ hadj
    have hadj' : (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
    exact col.valid hadj' (hxc.trans hyc.symm)
  · calc setSum S w ≤ ∑ b : Fin χ, setSum (part b) w := hsum
      _ ≤ ∑ _b : Fin χ, setSum (part a) w := Finset.sum_le_sum fun b hb ↦ hamax b hb
      _ = (χ : ℝ) * setSum (part a) w := by simp

private lemma mem_incidentColorSet_of_mem_metricBall
    {C : TopEdgeLabeling V K} {v x : V} {c : K} {i : ℕ}
    (hc : c ∈ C.incidentColorSet v) (hx : x ∈ (C.labelGraph c).metricBall v i) :
    c ∈ C.incidentColorSet x := by
  by_cases hxv : x = v
  · exact hxv ▸ hc
  · have hne_top : (C.labelGraph c).edist x v ≠ ⊤ := by
      rw [edist_comm]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top i) (mem_metricBall_iff.mp hx)
    obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top hne_top
    cases p with
    | nil => exact absurd rfl hxv
    | @cons _ y _ hxy _ =>
      exact EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mpr ⟨y, hxy⟩

private lemma colorDegree_pullback_subtype_add_one_le {C : TopEdgeLabeling V K}
    {U : Set V} [Finite V] (x : {z : V // z ∈ U}) {c : K}
    (hc : c ∈ C.incidentColorSet x.val)
    (hno : ∀ z ∈ U, ¬ (C.labelGraph c).Adj x.val z) :
    (C.pullback (Function.Embedding.subtype (· ∈ U))).colorDegree x + 1 ≤ C.colorDegree x.val := by
  have hfin : (C.incidentColorSet x.val).Finite := C.finite_incidentColorSet_of_finite x.val
  have hsub : (C.pullback (Function.Embedding.subtype (· ∈ U))).incidentColorSet x ⊆
      C.incidentColorSet x.val \ {c} := by
    rintro d ⟨u, hu, rfl⟩
    refine ⟨⟨u.val, Subtype.coe_ne_coe.mpr hu, rfl⟩, fun hd ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hd
    exact hno u.val u.property ((TopEdgeLabeling.labelGraph_adj x.val u.val).mpr
      ⟨Subtype.coe_ne_coe.mpr hu, hd⟩)
  have hle := Set.ncard_le_ncard hsub hfin.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hc] at hle
  have hpos : 0 < (C.incidentColorSet x.val).ncard := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
  rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def]; omega

private lemma sum_localWeight_le_one_aux (k ℓ χ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {K : Type*} (C : TopEdgeLabeling V K),
      Fintype.card V = n →
      C.IsLocalEdgeColoring k →
      (∀ (v : V) (c : K),
        ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) →
      ∑ v : V, C.localWeight k ℓ χ v ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ K C hcard hC hcol
    classical
    by_cases hn0 : n = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      simp
    by_cases hn1 : n = 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have huniq : Finset.univ = ({v₀} : Finset V) :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_univ v₀, fun x _ ↦ Subsingleton.elim x v₀⟩
      have hdeg : C.colorDegree v₀ = 0 := by
        have hemp : C.incidentColorSet v₀ = ∅ := by
          ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_empty_iff_false,
            iff_false, not_exists]
          intro u hu; exact absurd (Subsingleton.elim v₀ u) hu
        simp [EdgeLabeling.colorDegree_def, hemp]
      rw [huniq, Finset.sum_singleton, C.localWeight_eq_one_of_colorDegree_eq_zero k ℓ χ hdeg]
    have hn2 : 2 ≤ Fintype.card V := by omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    obtain ⟨u₀, hu₀⟩ := exists_ne v
    let w : V → ℝ := C.localWeight k ℓ χ
    have hw0 : ∀ x, 0 ≤ w x := fun x ↦ C.localWeight_nonneg k ℓ χ x
    obtain ⟨c, hc, hsphere⟩ := exists_color_sphere_one_bound (ℓ := ℓ) (χ := χ) hC v u₀ hu₀
    obtain ⟨i, hi1, hiℓ, hstep⟩ := exists_ball_step_le hk hℓ hχ hC hc hsphere
    let Gc := C.labelGraph c
    let S : Set V := Gc.metricBall v i
    have hS_sub : S ⊆ Gc.metricBall v ℓ := Gc.metricBall_mono hiℓ
    let ι : (Gc.induce S) →g (Gc.induce (Gc.metricBall v ℓ)) :=
      ⟨fun x ↦ ⟨x.val, hS_sub x.property⟩, fun hxy ↦ hxy⟩
    obtain ⟨S', hS'_sub, hS'_indep, hS'_wt⟩ :=
      exists_indep_subset_weight_ge hχ ((hcol v c).of_hom ι) w hw0
    let U : Set V := S' ∪ (Gc.metricBall v (i + 1))ᶜ
    let V' := {x : V // x ∈ U}
    let C' : TopEdgeLabeling V' K := C.pullback (Function.Embedding.subtype (· ∈ U))
    have hU_lt : Fintype.card V' < n := by
      obtain ⟨w₀, hw₀⟩ := EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mp hc
      have hw₀S : w₀ ∈ S := mem_metricBall_iff.mpr (by
        rw [edist_eq_one_iff_adj.mpr hw₀]; exact_mod_cast hi1)
      have hex : ∃ z : V, z ∉ U := by
        by_cases hvS' : v ∈ S'
        · refine ⟨w₀, ?_⟩
          rintro (hw₀S' | hw₀C)
          · exact hS'_indep hvS' hw₀S' hw₀.ne hw₀
          · exact hw₀C (Gc.metricBall_mono (Nat.le_succ i) hw₀S)
        · refine ⟨v, ?_⟩
          rintro (hvS'' | hvC)
          · exact hvS' hvS''
          · exact hvC (Gc.self_mem_metricBall v (i + 1))
      obtain ⟨z, hz⟩ := hex
      rw [← hcard]; exact Fintype.card_subtype_lt hz
    have hIH := ih (Fintype.card V') hU_lt C' rfl (IsLocalEdgeColoring.pullback hC _)
      (colorable_induce_metricBall_pullback (Function.Embedding.subtype (· ∈ U)) hcol)
    let α : ℝ := (k : ℝ) ^ (1 / (ℓ : ℝ))
    let B : ℝ := (χ : ℝ) * α
    have hB_ge : 1 ≤ B := EdgeLabeling.base_ge_one hk hχ
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
    have hdisj : Disjoint S' (Gc.metricBall v (i + 1))ᶜ := by
      rw [Set.disjoint_compl_right_iff_subset]
      exact hS'_sub.trans (Gc.metricBall_mono (Nat.le_succ i))
    have hw_S' : ∀ x : V', x.val ∈ S' → B * w x.val ≤ C'.localWeight k ℓ χ x := by
      intro x hxS'
      have hxS : x.val ∈ S := hS'_sub hxS'
      have hno : ∀ z ∈ U, ¬ Gc.Adj x.val z := by
        rintro z (hzS' | hzC) hxz
        · exact hS'_indep hxS' hzS' hxz.ne hxz
        · exact hzC (Gc.adj_mem_metricBall_succ hxS hxz)
      have hdrop : C'.colorDegree x + 1 ≤ C.colorDegree x.val :=
        colorDegree_pullback_subtype_add_one_le x
          (mem_incidentColorSet_of_mem_metricBall hc hxS) hno
      have hdeg1 : 1 ≤ C.colorDegree x.val := by omega
      have hinv : (B ^ (C.colorDegree x.val - 1))⁻¹ ≤ (B ^ C'.colorDegree x)⁻¹ :=
        inv_anti₀ (pow_pos hB_pos _) (pow_right_mono₀ hB_ge (by omega))
      have hmul : B * (B ^ C.colorDegree x.val)⁻¹ = (B ^ (C.colorDegree x.val - 1))⁻¹ := by
        have hpow_split : B ^ C.colorDegree x.val = B * B ^ (C.colorDegree x.val - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hdeg1, pow_succ']
        rw [hpow_split, mul_inv, ← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
      rw [EdgeLabeling.localWeight_def]
      change B * (B ^ C.colorDegree x.val)⁻¹ ≤ (B ^ C'.colorDegree x)⁻¹
      rw [hmul]; exact hinv
    have hw_other : ∀ x : V', x.val ∈ (Gc.metricBall v (i + 1))ᶜ →
        w x.val ≤ C'.localWeight k ℓ χ x := fun x _ ↦
      EdgeLabeling.localWeight_anti hk hχ (C.colorDegree_pullback_hom_le
        ⟨Function.Embedding.subtype (· ∈ U), fun h ↦ Subtype.coe_ne_coe.mpr h⟩
        (C.finite_incidentColorSet_of_finite x.val))
    let A₁ : Set V' := {x : V' | x.val ∈ S'}
    let A₂ : Set V' := {x : V' | x.val ∈ (Gc.metricBall v (i + 1))ᶜ}
    have hdisj' : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦
      Set.disjoint_left.mp hdisj h1 h2
    have huniv' : A₁ ∪ A₂ = Set.univ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.property⟩
    have hV'_split : ∑ x : V', C'.localWeight k ℓ χ x =
        setSum A₁ (C'.localWeight k ℓ χ) + setSum A₂ (C'.localWeight k ℓ χ) := by
      rw [← setSum_union hdisj', huniv', setSum_univ]
    have hsum_S' : B * setSum S' w ≤ setSum A₁ (C'.localWeight k ℓ χ) := by
      rw [← setSum_subtype (U := U) Set.subset_union_left w, setSum_mul_left]
      exact setSum_le_setSum fun x hx ↦ hw_S' x hx
    have hsum_C : setSum (Gc.metricBall v (i + 1))ᶜ w ≤ setSum A₂ (C'.localWeight k ℓ χ) := by
      rw [← setSum_subtype (U := U) Set.subset_union_right w]
      exact setSum_le_setSum fun x hx ↦ hw_other x hx
    have hsplit_all : ∑ x : V, w x =
        setSum S w + setSum (Gc.metricSphere v (i + 1)) w +
          setSum (Gc.metricBall v (i + 1))ᶜ w := by
      rw [← setSum_metricBall_succ Gc v i w, setSum_add_compl]
    calc ∑ x : V, w x
        = setSum S w + setSum (Gc.metricSphere v (i + 1)) w +
            setSum (Gc.metricBall v (i + 1))ᶜ w := hsplit_all
      _ ≤ setSum S w + (α - 1) * setSum S w + setSum (Gc.metricBall v (i + 1))ᶜ w := by gcongr
      _ = α * setSum S w + setSum (Gc.metricBall v (i + 1))ᶜ w := by ring
      _ ≤ α * ((χ : ℝ) * setSum S' w) + setSum (Gc.metricBall v (i + 1))ᶜ w := by gcongr
      _ = B * setSum S' w + setSum (Gc.metricBall v (i + 1))ᶜ w := by simp only [B]; ring
      _ ≤ setSum A₁ (C'.localWeight k ℓ χ) + setSum A₂ (C'.localWeight k ℓ χ) :=
          add_le_add hsum_S' hsum_C
      _ = ∑ x : V', C'.localWeight k ℓ χ x := hV'_split.symm
      _ ≤ 1 := hIH

/-- **Complete-Graph Weight Sum Bound** (Axenovich--Cames van Batenburg--Janzer--Michel--Rundström):
for `1 ≤ k`, `1 ≤ ℓ`, `1 ≤ χ`, and a `k`-local edge labeling `C` of the complete graph on a finite
vertex type `V` such that every monochromatic closed `ℓ`-ball `(C.labelGraph c).metricBall v ℓ`
induces a `χ`-colorable subgraph of `C.labelGraph c`, the total local vertex weight is at most
`1`. -/
theorem sum_localWeight_le_one [Fintype V] {k ℓ χ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ)
    (C : TopEdgeLabeling V K) (hC : C.IsLocalEdgeColoring k)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) :
    ∑ v : V, C.localWeight k ℓ χ v ≤ 1 :=
  sum_localWeight_le_one_aux k ℓ χ hk hℓ hχ (Fintype.card V) C rfl hC hcol

/-- Chromatic-number form of `TopEdgeLabeling.sum_localWeight_le_one`. -/
theorem sum_localWeight_le_one_of_chromaticNumber_le [Fintype V] {k ℓ χ : ℕ} (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K) (hC : C.IsLocalEdgeColoring k)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).chromaticNumber ≤ χ) :
    ∑ v : V, C.localWeight k ℓ χ v ≤ 1 :=
  sum_localWeight_le_one hk hℓ hχ C hC fun v c ↦ chromaticNumber_le_iff_colorable.mp (hcol v c)

/-- **Complete-Graph Size Bound for `k`-Local Edge Colorings** (Axenovich--Cames van
Batenburg--Janzer--Michel--Rundström): if `1 ≤ k`, `1 ≤ ℓ`, `1 ≤ χ`, and `C : TopEdgeLabeling V K`
is `k`-local with every monochromatic closed `ℓ`-ball `χ`-colorable, then
`(Fintype.card V : ℝ) ≤ (χ : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ))`. -/
theorem card_le_of_isLocalEdgeColoring [Fintype V] {k ℓ χ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K) (hC : C.IsLocalEdgeColoring k)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) :
    (Fintype.card V : ℝ) ≤ (χ : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ)) := by
  let B : ℝ := (χ : ℝ) * (k : ℝ) ^ (1 / (ℓ : ℝ))
  have hB_ge : 1 ≤ B := EdgeLabeling.base_ge_one hk hχ
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hBk_pos : 0 < B ^ k := pow_pos hB_pos k
  have hsum : (Fintype.card V : ℝ) * (B ^ k)⁻¹ ≤ 1 := by
    calc (Fintype.card V : ℝ) * (B ^ k)⁻¹ = ∑ _v : V, (B ^ k)⁻¹ := by simp
      _ ≤ ∑ v : V, C.localWeight k ℓ χ v := Finset.sum_le_sum fun v _ ↦ by
          rw [EdgeLabeling.localWeight_def]
          exact inv_anti₀ (pow_pos hB_pos _) (pow_right_mono₀ hB_ge (hC.colorDegree_le v))
      _ ≤ 1 := sum_localWeight_le_one hk hℓ hχ C hC hcol
  have hcard_le : (Fintype.card V : ℝ) ≤ B ^ k := by
    calc (Fintype.card V : ℝ) = (Fintype.card V : ℝ) * (B ^ k)⁻¹ * B ^ k := by
          rw [mul_assoc, inv_mul_cancel₀ hBk_pos.ne', mul_one]
      _ ≤ 1 * B ^ k := mul_le_mul_of_nonneg_right hsum hBk_pos.le
      _ = B ^ k := one_mul _
  have hBk_eq : B ^ k = (χ : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ)) := by
    simp only [B, mul_pow]
    congr 1
    calc ((k : ℝ) ^ (1 / (ℓ : ℝ))) ^ k
        = ((k : ℝ) ^ (1 / (ℓ : ℝ))) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
      _ = (k : ℝ) ^ ((1 / (ℓ : ℝ)) * (k : ℝ)) := (Real.rpow_mul (Nat.cast_nonneg k) _ _).symm
      _ = (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ)) := by rw [one_div_mul_eq_div]
  exact hBk_eq ▸ hcard_le

/-- Chromatic-number form of `TopEdgeLabeling.card_le_of_isLocalEdgeColoring`. -/
theorem card_le_of_isLocalEdgeColoring_of_chromaticNumber_le [Fintype V] {k ℓ χ : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K)
    (hC : C.IsLocalEdgeColoring k)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).chromaticNumber ≤ χ) :
    (Fintype.card V : ℝ) ≤ (χ : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ)) :=
  card_le_of_isLocalEdgeColoring hk hℓ hχ C hC fun v c ↦
    chromaticNumber_le_iff_colorable.mp (hcol v c)

/-- `Nat.card` form of `TopEdgeLabeling.card_le_of_isLocalEdgeColoring` for `[Finite V]`. -/
theorem natCard_le_of_isLocalEdgeColoring [Finite V] {k ℓ χ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K) (hC : C.IsLocalEdgeColoring k)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) :
    (Nat.card V : ℝ) ≤ (χ : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ)) := by
  classical
  have := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using card_le_of_isLocalEdgeColoring hk hℓ hχ C hC hcol

/-- `Nat.card` and chromatic-number form of `TopEdgeLabeling.card_le_of_isLocalEdgeColoring`. -/
theorem natCard_le_of_isLocalEdgeColoring_of_chromaticNumber_le [Finite V] {k ℓ χ : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K)
    (hC : C.IsLocalEdgeColoring k)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).chromaticNumber ≤ χ) :
    (Nat.card V : ℝ) ≤ (χ : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (ℓ : ℝ)) :=
  natCard_le_of_isLocalEdgeColoring hk hℓ hχ C hC fun v c ↦
    chromaticNumber_le_iff_colorable.mp (hcol v c)

end WeightBound

end TopEdgeLabeling

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsLocalEdgeColoring`: a monochromatic edge labeling of
$K_3$ is `1`-local. -/
theorem exists_nontrivial_isLocalEdgeColoring_one_fin_three :
    ∃ C : TopEdgeLabeling (Fin 3) (Fin 1), C.IsLocalEdgeColoring 1 :=
  ⟨fun _ ↦ 0, EdgeLabeling.isLocalEdgeColoring_fin _⟩

/-- Separation `[Nontrivial]` witness for `IsLocalEdgeColoring`: the rainbow edge labeling of
$K_3$ on `Fin 3` is `2`-local and not `1`-local. -/
theorem exists_nontrivial_rainbow_fin_three :
    ∃ C : TopEdgeLabeling (Fin 3) (Fin 3),
      C.IsLocalEdgeColoring 2 ∧ ¬ C.IsLocalEdgeColoring 1 := by
  let C : TopEdgeLabeling (Fin 3) (Fin 3) :=
    EdgeLabeling.mk (fun x y _ ↦ -(x + y)) (fun x y _ ↦ by rw [add_comm])
  refine ⟨C, fun v ↦ ⟨Set.toFinite _, (C.colorDegree_le_degree v).trans (by simp)⟩, fun h1 ↦ ?_⟩
  have h01 : C.get 0 1 (by decide) ∈ C.incidentColorSet 0 :=
    C.mem_incidentColorSet_of_adj (by decide)
  have h02 : C.get 0 2 (by decide) ∈ C.incidentColorSet 0 :=
    C.mem_incidentColorSet_of_adj (by decide)
  have hne : C.get 0 1 (by decide) ≠ C.get 0 2 (by decide) := by simp [C, EdgeLabeling.get_mk]
  let S : Finset (Fin 3) := {C.get 0 1 (by decide), C.get 0 2 (by decide)}
  have hsub : (S : Set (Fin 3)) ⊆ C.incidentColorSet 0 := by
    intro c hc
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> assumption
  have hle := Set.ncard_le_ncard hsub (h1 0).1
  rw [Set.ncard_coe_finset, Finset.card_pair hne] at hle
  exact absurd (hle.trans (h1 0).2) (by decide)

/-- `[Nontrivial]` sharpness witness for `TopEdgeLabeling.card_le_of_isLocalEdgeColoring`: on
$K_2$ (`Fin 2`) with the unique `1`-color labeling and `(k, ℓ, χ) = (1, 1, 2)`, all hypotheses hold
and the size bound attains equality `2 = 2^1 * 1^(1/1)`. -/
theorem TopEdgeLabeling.exists_sharp_localEdgeColoring_fin_two :
    ∃ C : TopEdgeLabeling (Fin 2) (Fin 1),
      C.IsLocalEdgeColoring 1 ∧
      (∀ (v : Fin 2) (c : Fin 1),
        ((C.labelGraph c).induce ((C.labelGraph c).metricBall v 1)).Colorable 2) ∧
      (Fintype.card (Fin 2) : ℝ) = (2 : ℝ) ^ (1 : ℕ) * (1 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) := by
  classical
  let C : TopEdgeLabeling (Fin 2) (Fin 1) := fun _ ↦ 0
  refine ⟨C, EdgeLabeling.isLocalEdgeColoring_fin C, fun v c ↦ ?_, by norm_num⟩
  let G₀ := (C.labelGraph c).induce ((C.labelGraph c).metricBall v 1)
  have hle : Fintype.card {x : Fin 2 // x ∈ (C.labelGraph c).metricBall v 1} ≤ 2 := by
    simpa using Fintype.card_subtype_le (fun x : Fin 2 ↦ x ∈ (C.labelGraph c).metricBall v 1)
  exact (colorable_of_fintype G₀).mono hle

end Witnesses

end SimpleGraph
