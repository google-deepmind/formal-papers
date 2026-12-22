module

public import PaperLib.Geometry.Euclidean.PolygonalLinkage.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Stick-Selection Realizability, Consecutive Order Statistics, and Planar Witnesses

This module develops the combinatorial stick-selection theory and ascending order-statistic
realizability criteria for planar Euclidean polygonal linkages on top of
`PaperLib.Geometry.Euclidean.PolygonalLinkage.Basic` and `TauCeti.Data.Fin.Tuple.OrderStatistic`:

* **Stick-selection realizability and symmetries**: `PaperLib.Polygon.CanFormPolygon` and
  `PaperLib.Polygon.CanFormStrictPolygon` for selecting `k` distinct sticks from `x : Fin n → ℝ`,
  cardinality and implication laws (`PaperLib.Polygon.CanFormStrictPolygon.canFormPolygon`,
  `PaperLib.Polygon.CanFormPolygon.le`), bijection invariance, positive scalar homogeneity,
  transfer along embeddings, and finite-subset characterizations
  (`PaperLib.Polygon.canFormPolygon_iff_exists_finset`,
  `PaperLib.Polygon.canFormStrictPolygon_iff_exists_finset`) for `3 ≤ k`.
* **Consecutive ascending order-statistic criteria and negated window obstructions**:
  `PaperLib.Polygon.canFormPolygon_iff_exists_orderStatistic` and
  `PaperLib.Polygon.canFormStrictPolygon_iff_exists_orderStatistic` reducing `k`-gon formation from
  `n` sticks (`3 ≤ k ≤ n`) to testing consecutive length-`k` windows of ascending order statistics,
  together with `PaperLib.Polygon.not_canFormPolygon_iff_forall_orderStatistic` and
  `PaperLib.Polygon.not_canFormStrictPolygon_iff_forall_orderStatistic`.
* **Concrete planar benchmark witnesses**: explicit Pythagorean right triangle
  `PaperLib.Polygon.planarRightTriangle345` with edge lengths `![3, 4, 5]`, nondegenerate edges,
  and non-collinear vertex set; strict unit quadruple `![1, 1, 1, 1]`; boundary collinear triple
  `![1, 2, 3]`; stick quadruple `![1, 1, 1, 4]` separating `4`-gon non-realizability from strict
  `3`-gon realizability; and the Fibonacci `5`-tuple `![1, 1, 2, 3, 5]` separating degenerate from
  strict triangle formation.

## Main definitions

* `PaperLib.Polygon.CanFormPolygon`: realizability predicate for forming a planar `k`-gon from `k`
  distinct sticks of `x : Fin n → ℝ`.
* `PaperLib.Polygon.CanFormStrictPolygon`: strict realizability predicate requiring nondegenerate
  edges and a non-collinear vertex set.
* `PaperLib.Polygon.planarRightTriangle345`: explicit planar `3`-`4`-`5` right triangle in
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.Polygon.CanFormStrictPolygon.canFormPolygon`, `PaperLib.Polygon.CanFormPolygon.le`,
  `PaperLib.Polygon.canFormPolygon_comp_equiv`,
  `PaperLib.Polygon.canFormStrictPolygon_comp_equiv`,
  `PaperLib.Polygon.CanFormPolygon.of_embedding`,
  `PaperLib.Polygon.CanFormStrictPolygon.of_embedding`,
  `PaperLib.Polygon.canFormPolygon_smul_iff`, `PaperLib.Polygon.canFormStrictPolygon_smul_iff`:
  stick-selection realizability implications and structural symmetries.
* `PaperLib.Polygon.canFormPolygon_iff_exists_finset`,
  `PaperLib.Polygon.canFormStrictPolygon_iff_exists_finset`,
  `PaperLib.Polygon.canFormPolygon_iff_exists_orderStatistic`,
  `PaperLib.Polygon.canFormStrictPolygon_iff_exists_orderStatistic`,
  `PaperLib.Polygon.not_canFormPolygon_iff_forall_orderStatistic`,
  `PaperLib.Polygon.not_canFormStrictPolygon_iff_forall_orderStatistic`: finite-subset and
  consecutive order-statistic characterizations.
* `PaperLib.Polygon.hasStrictPolygonInequality_three_four_five`,
  `PaperLib.Polygon.edgeLength_planarRightTriangle345`,
  `PaperLib.Polygon.hasNondegenerateEdges_planarRightTriangle345`,
  `PaperLib.Polygon.not_collinear_vertexSet_planarRightTriangle345`,
  `PaperLib.Polygon.canFormStrictPolygon_three_four_five`,
  `PaperLib.Polygon.hasStrictPolygonInequality_unit_quadruple`,
  `PaperLib.Polygon.canFormStrictPolygon_unit_quadruple`,
  `PaperLib.Polygon.hasPolygonInequality_one_two_three`,
  `PaperLib.Polygon.exists_planar_edgeLength_one_two_three`,
  `PaperLib.Polygon.not_hasStrictPolygonInequality_one_two_three`,
  `PaperLib.Polygon.collinear_of_planar_edgeLength_one_two_three`,
  `PaperLib.Polygon.not_canFormPolygon_four_one_one_one_four`,
  `PaperLib.Polygon.canFormStrictPolygon_three_one_one_one_four`,
  `PaperLib.Polygon.canFormPolygon_and_not_strict_fibonacci_five`: concrete planar positive,
  boundary, and negative stick witnesses.

## References

* E. D. Demaine and J. O'Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*,
  Cambridge University Press, 2007, DOI `10.1017/cbo9780511735172`.
* M. Kapovich and J. J. Millson, *On the moduli space of polygons in the Euclidean plane*, Journal
  of Differential Geometry 42 (1995), no. 1, 133–164, DOI `10.4310/jdg/1214457034`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002, ISBN `978-0-387-95373-1`,
  DOI `10.1007/978-1-4613-0039-7`.
* M. Berger, *Geometry I*, Springer, 1987, ISBN `978-3-540-11658-5`,
  DOI `10.1007/978-3-540-93815-6`.
* T. K. Petersen and B. E. Tenner, *Broken bricks and the pick-up sticks problem*, Mathematics
  Magazine 93 (2020), no. 3, 175–185.
* Julian Kern, *Computer-aided solution to the $k$-bonacci pick-up sticks problem*,
  arXiv:2508.07943 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polygon

/-! ### Stick-selection realizability and finite-subset characterizations -/

section StickSelection

/-- Given `n` candidate stick lengths `x : Fin n → ℝ`, `PaperLib.Polygon.CanFormPolygon k x` holds
if there exist `k` distinct indices `e : Fin k ↪ Fin n` and a planar `k`-gon in
`EuclideanSpace ℝ (Fin 2)` whose `r`-th edge has length `x (e r)` for every `r : Fin k`. -/
def CanFormPolygon (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ (e : Fin k ↪ Fin n) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) k),
    ∀ r, poly.edgeLength r = x (e r)

/-- Definitional unfolding of `PaperLib.Polygon.CanFormPolygon`. -/
theorem canFormPolygon_def (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    CanFormPolygon k x =
      ∃ (e : Fin k ↪ Fin n) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) k),
        ∀ r, poly.edgeLength r = x (e r) := by rfl

/-- Characterization of `PaperLib.Polygon.CanFormPolygon` via an index embedding and a realizing
planar polygon. -/
@[grind =]
theorem canFormPolygon_iff {k n : ℕ} {x : Fin n → ℝ} :
    CanFormPolygon k x ↔
      ∃ (e : Fin k ↪ Fin n) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) k),
        ∀ r, poly.edgeLength r = x (e r) := by exact Iff.rfl

/-- Given `n` candidate stick lengths `x : Fin n → ℝ`, `PaperLib.Polygon.CanFormStrictPolygon k x`
holds if there exist `k` distinct indices `e : Fin k ↪ Fin n` and a planar `k`-gon in
`EuclideanSpace ℝ (Fin 2)` with nondegenerate edges and non-collinear vertex set whose `r`-th edge
has length `x (e r)` for every `r : Fin k`. -/
def CanFormStrictPolygon (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ (e : Fin k ↪ Fin n) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) k),
    poly.HasNondegenerateEdges ∧ ¬ Collinear ℝ poly.vertexSet ∧
      ∀ r, poly.edgeLength r = x (e r)

/-- Definitional unfolding of `PaperLib.Polygon.CanFormStrictPolygon`. -/
theorem canFormStrictPolygon_def (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    CanFormStrictPolygon k x =
      ∃ (e : Fin k ↪ Fin n) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) k),
        poly.HasNondegenerateEdges ∧ ¬ Collinear ℝ poly.vertexSet ∧
          ∀ r, poly.edgeLength r = x (e r) := by rfl

/-- Characterization of `PaperLib.Polygon.CanFormStrictPolygon` via an index embedding and a
nondegenerate, non-collinear realizing planar polygon. -/
@[grind =]
theorem canFormStrictPolygon_iff {k n : ℕ} {x : Fin n → ℝ} :
    CanFormStrictPolygon k x ↔
      ∃ (e : Fin k ↪ Fin n) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) k),
        poly.HasNondegenerateEdges ∧ ¬ Collinear ℝ poly.vertexSet ∧
          ∀ r, poly.edgeLength r = x (e r) := by exact Iff.rfl

/-- Strict planar `k`-gon realizability implies weak planar `k`-gon realizability. -/
theorem CanFormStrictPolygon.canFormPolygon {k n : ℕ} {x : Fin n → ℝ}
    (h : CanFormStrictPolygon k x) : CanFormPolygon k x := by
  obtain ⟨e, poly, -, -, hlen⟩ := h
  exact ⟨e, poly, hlen⟩

/-- If `x : Fin n → ℝ` can form a planar `k`-gon, then `k ≤ n`. -/
theorem CanFormPolygon.le {k n : ℕ} {x : Fin n → ℝ} (h : CanFormPolygon k x) : k ≤ n := by
  obtain ⟨e, -, -⟩ := h
  simpa using Fintype.card_le_of_embedding e

/-- `PaperLib.Polygon.CanFormPolygon` is invariant under reindexing the candidate sticks by any
equivalence `σ : Fin m ≃ Fin n`. -/
@[simp, grind =]
theorem canFormPolygon_comp_equiv {m n : ℕ} (k : ℕ) (x : Fin n → ℝ) (σ : Fin m ≃ Fin n) :
    CanFormPolygon k (x ∘ σ) ↔ CanFormPolygon k x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, poly, hlen⟩
    exact ⟨e.trans σ.toEmbedding, poly, fun r ↦ hlen r⟩
  · rintro ⟨e, poly, hlen⟩
    refine ⟨e.trans σ.symm.toEmbedding, poly, fun r ↦ ?_⟩
    simpa using hlen r

/-- `PaperLib.Polygon.CanFormStrictPolygon` is invariant under reindexing the candidate sticks by
any equivalence `σ : Fin m ≃ Fin n`. -/
@[simp, grind =]
theorem canFormStrictPolygon_comp_equiv {m n : ℕ} (k : ℕ) (x : Fin n → ℝ) (σ : Fin m ≃ Fin n) :
    CanFormStrictPolygon k (x ∘ σ) ↔ CanFormStrictPolygon k x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, poly, hnd, hnc, hlen⟩
    exact ⟨e.trans σ.toEmbedding, poly, hnd, hnc, fun r ↦ hlen r⟩
  · rintro ⟨e, poly, hnd, hnc, hlen⟩
    refine ⟨e.trans σ.symm.toEmbedding, poly, hnd, hnc, fun r ↦ ?_⟩
    simpa using hlen r

/-- `PaperLib.Polygon.CanFormPolygon` transfers along any index embedding `f : Fin m ↪ Fin n`
preserving stick lengths. -/
theorem CanFormPolygon.of_embedding {k m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (f : Fin m ↪ Fin n) (hf : ∀ i, x i = y (f i)) (h : CanFormPolygon k x) :
    CanFormPolygon k y := by
  obtain ⟨e, poly, hlen⟩ := h
  exact ⟨e.trans f, poly, fun r ↦ (hlen r).trans (hf (e r))⟩

/-- `PaperLib.Polygon.CanFormStrictPolygon` transfers along any index embedding
`f : Fin m ↪ Fin n` preserving stick lengths. -/
theorem CanFormStrictPolygon.of_embedding {k m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (f : Fin m ↪ Fin n) (hf : ∀ i, x i = y (f i)) (h : CanFormStrictPolygon k x) :
    CanFormStrictPolygon k y := by
  obtain ⟨e, poly, hnd, hnc, hlen⟩ := h
  exact ⟨e.trans f, poly, hnd, hnc, fun r ↦ (hlen r).trans (hf (e r))⟩

/-- Positive scalar multiplication preserves and reflects `PaperLib.Polygon.CanFormPolygon`. -/
theorem canFormPolygon_smul_iff {k n : ℕ} {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    CanFormPolygon k (c • x) ↔ CanFormPolygon k x := by
  have hscale : ∀ {c' : ℝ}, 0 < c' → ∀ {y : Fin n → ℝ},
      CanFormPolygon k y → CanFormPolygon k (c' • y) := by
    intro c' hc' y ⟨e, poly, hlen⟩
    refine ⟨e, poly.map (fun p ↦ c' • p), fun r ↦ ?_⟩
    rw [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, dist_smul₀,
      Real.norm_of_nonneg hc'.le, ← Polygon.edgeLength_def, hlen, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ?_, hscale hc⟩
  have hinv := hscale (inv_pos.mpr hc) h
  rwa [inv_smul_smul₀ hc.ne'] at hinv

/-- Positive scalar multiplication preserves and reflects
`PaperLib.Polygon.CanFormStrictPolygon`. -/
theorem canFormStrictPolygon_smul_iff {k n : ℕ} {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    CanFormStrictPolygon k (c • x) ↔ CanFormStrictPolygon k x := by
  have hscale : ∀ {c' : ℝ}, 0 < c' → ∀ {y : Fin n → ℝ},
      CanFormStrictPolygon k y → CanFormStrictPolygon k (c' • y) := by
    intro c' hc' y ⟨e, poly, hnd, hnc, hlen⟩
    let poly' : Polygon (EuclideanSpace ℝ (Fin 2)) k := poly.map (fun p ↦ c' • p)
    have hlen' : ∀ r, poly'.edgeLength r = (c' • y) (e r) := fun r ↦ by
      rw [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, dist_smul₀,
        Real.norm_of_nonneg hc'.le, ← Polygon.edgeLength_def, hlen, Pi.smul_apply, smul_eq_mul]
    have hnd' : poly'.HasNondegenerateEdges := by
      rw [poly'.hasNondegenerateEdges_iff_edgeLength_pos]
      intro i
      rw [Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, dist_smul₀,
        Real.norm_of_nonneg hc'.le, ← Polygon.edgeLength_def]
      exact mul_pos hc' (poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd i)
    have hnc' : ¬ Collinear ℝ poly'.vertexSet := by
      intro hcol
      apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
      obtain ⟨p₀, v, hv⟩ := hcol
      refine ⟨c'⁻¹ • p₀, c'⁻¹ • v, fun p hp ↦ ?_⟩
      have hp' : c' • p ∈ poly'.vertexSet := by
        rw [Polygon.vertexSet_map]
        exact ⟨p, hp, rfl⟩
      obtain ⟨r, hr⟩ := hv (c' • p) hp'
      refine ⟨r, ?_⟩
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ c'⁻¹ • z) hr
      simpa [inv_smul_smul₀ hc'.ne', smul_add, smul_comm r c'⁻¹ v] using h1
    exact ⟨e, poly', hnd', hnc', hlen'⟩
  refine ⟨fun h ↦ ?_, hscale hc⟩
  have hinv := hscale (inv_pos.mpr hc) h
  rwa [inv_smul_smul₀ hc.ne'] at hinv

/-- Finite-subset characterization of `PaperLib.Polygon.CanFormPolygon` for `3 ≤ k`:
`x : Fin n → ℝ` can form a planar `k`-gon if and only if some `k`-element subset
`s : Finset (Fin n)` satisfies the weak polygon inequality. -/
theorem canFormPolygon_iff_exists_finset {k n : ℕ} (hk : 3 ≤ k) (x : Fin n → ℝ) :
    CanFormPolygon k x ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (∀ i ∈ s, 0 ≤ x i) ∧ ∀ i ∈ s, 2 * x i ≤ ∑ j ∈ s, x j := by
  have hemb : CanFormPolygon k x ↔ ∃ e : Fin k ↪ Fin n, HasPolygonInequality (x ∘ e) := by
    rw [canFormPolygon_iff]
    refine exists_congr fun e ↦ ?_
    rw [← exists_planar_edgeLength_eq_iff hk (x ∘ e)]
    exact exists_congr fun poly ↦ funext_iff.symm
  rw [hemb]
  simp only [hasPolygonInequality_iff, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hnonneg, hsum⟩
    refine ⟨Finset.univ.map e, by simp, ?_, ?_⟩
    · intro i hi
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hi
      exact hnonneg r
    · intro i hi
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hi
      simpa [Finset.sum_map] using hsum r
  · rintro ⟨s, hcard, hnonneg, hsum⟩
    let φ : Fin k ↪o Fin n := s.orderEmbOfFin hcard
    have hmap : Finset.univ.map φ.toEmbedding = s := by
      ext i
      simp [φ]
    refine ⟨φ.toEmbedding, fun r ↦ hnonneg (φ r) (s.orderEmbOfFin_mem hcard r), fun r ↦ ?_⟩
    have hr := hsum (φ r) (s.orderEmbOfFin_mem hcard r)
    rwa [← hmap, Finset.sum_map] at hr

/-- Finite-subset characterization of `PaperLib.Polygon.CanFormStrictPolygon` for `3 ≤ k`:
`x : Fin n → ℝ` can form a strict planar `k`-gon if and only if some `k`-element subset
`s : Finset (Fin n)` satisfies the strict polygon inequality. -/
theorem canFormStrictPolygon_iff_exists_finset {k n : ℕ} (hk : 3 ≤ k) (x : Fin n → ℝ) :
    CanFormStrictPolygon k x ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (∀ i ∈ s, 0 < x i) ∧ ∀ i ∈ s, 2 * x i < ∑ j ∈ s, x j := by
  have hemb : CanFormStrictPolygon k x ↔
      ∃ e : Fin k ↪ Fin n, HasStrictPolygonInequality (x ∘ e) := by
    rw [canFormStrictPolygon_iff]
    refine exists_congr fun e ↦ ?_
    rw [← exists_planar_strict_edgeLength_eq_iff hk (x ∘ e)]
    exact exists_congr fun poly ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ funext_iff.symm
  rw [hemb]
  simp only [hasStrictPolygonInequality_iff, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, hpos, hsum⟩
    refine ⟨Finset.univ.map e, by simp, ?_, ?_⟩
    · intro i hi
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hi
      exact hpos r
    · intro i hi
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hi
      simpa [Finset.sum_map] using hsum r
  · rintro ⟨s, hcard, hpos, hsum⟩
    let φ : Fin k ↪o Fin n := s.orderEmbOfFin hcard
    have hmap : Finset.univ.map φ.toEmbedding = s := by
      ext i
      simp [φ]
    refine ⟨φ.toEmbedding, fun r ↦ hpos (φ r) (s.orderEmbOfFin_mem hcard r), fun r ↦ ?_⟩
    have hr := hsum (φ r) (s.orderEmbOfFin_mem hcard r)
    rwa [← hmap, Finset.sum_map] at hr

/-! ### Consecutive ascending order-statistic criteria -/

private lemma strictMono_nat_sub_le {f : ℕ → ℕ} (hf : ∀ a b, a < b → f a < f b) :
    ∀ a d : ℕ, f a + d ≤ f (a + d)
  | _, 0 => by simp
  | a, d + 1 => by
    have ih := strictMono_nat_sub_le hf a d
    have hstep := hf (a + d) (a + (d + 1)) (by omega)
    omega

private lemma orderEmb_val_add_le {m N : ℕ} (φ : Fin m ↪o Fin N) {a b : Fin m} (hab : a ≤ b) :
    (φ a).val + (b.val - a.val) ≤ (φ b).val := by
  let g : ℕ → ℕ := fun r ↦ if hr : r < m then (φ ⟨r, hr⟩).val else N + r
  have hg : ∀ u v : ℕ, u < v → g u < g v := by
    intro u v huv
    dsimp [g]
    split_ifs with hu hv hv
    · exact φ.strictMono huv
    · have := (φ ⟨u, hu⟩).isLt
      omega
    · omega
    · omega
  have h1 := strictMono_nat_sub_le hg a.val (b.val - a.val)
  have hb_eq : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  rw [hb_eq] at h1
  simpa [g, a.isLt, b.isLt] using h1

private lemma sum_window_split {n k i : ℕ} (hk : 1 ≤ k) (hi : i + k ≤ n) (y : Fin n → ℝ) :
    (∑ r : Fin k, y ⟨i + r.val, by omega⟩) =
      (∑ j : Fin (k - 1), y ⟨i + j.val, by omega⟩) + y ⟨i + k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  congr 2

private lemma erased_last_sum_le_window {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {y : Fin (n + 1) → ℝ} (hy_mono : Monotone y) {s : Finset (Fin (n + 1))} (hs_card : s.card = k)
    (hn_mem : Fin.last n ∈ s) :
    ∑ u ∈ s.erase (Fin.last n), y u ≤
      ∑ j : Fin (k - 1), y ⟨n + 1 - k + j.val, by omega⟩ := by
  let t : Finset (Fin (n + 1)) := s.erase (Fin.last n)
  have ht_card : t.card = k - 1 := by rw [Finset.card_erase_of_mem hn_mem, hs_card]
  let φ : Fin (k - 1) ↪o Fin (n + 1) := t.orderEmbOfFin ht_card
  have hmap : Finset.univ.map φ.toEmbedding = t := by ext u; simp [φ]
  rw [show s.erase (Fin.last n) = t from rfl, ← hmap, Finset.sum_map]
  refine Finset.sum_le_sum fun j _ ↦ hy_mono ?_
  have hj_lt : j.val < k - 1 := j.isLt
  have hj_le : j ≤ ⟨k - 2, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have hgap := orderEmb_val_add_le φ hj_le
  have htop_ne : φ ⟨k - 2, by omega⟩ ≠ Fin.last n :=
    Finset.ne_of_mem_erase (t.orderEmbOfFin_mem ht_card ⟨k - 2, by omega⟩)
  have htop_lt : (φ ⟨k - 2, by omega⟩).val < n :=
    lt_of_le_of_ne (Nat.le_of_lt_succ (φ ⟨k - 2, by omega⟩).isLt) (Fin.val_ne_of_ne htop_ne)
  simp only [RelEmbedding.coe_toEmbedding, Fin.le_def] at hgap ⊢
  omega

private lemma preimage_castSucc_of_not_mem_last {n k : ℕ} {s : Finset (Fin (n + 1))}
    (hs_card : s.card = k) (hn_mem : Fin.last n ∉ s) :
    ∃ s' : Finset (Fin n), s'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = s ∧ s'.card = k := by
  let s' : Finset (Fin n) := s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
  have hmap : s'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = s := by
    ext u
    simp only [s', Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, hv, hvu⟩ ↦ hvu ▸ hv, fun hu ↦ ?_⟩
    induction u using Fin.lastCases with
    | last => exact (hn_mem hu).elim
    | cast v => exact ⟨v, hu, rfl⟩
  refine ⟨s', hmap, ?_⟩
  rw [← Finset.card_map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, hmap, hs_card]

private lemma monotone_finset_iff_window_weak {k : ℕ} (hk : 3 ≤ k) :
    ∀ {n : ℕ}, k ≤ n → ∀ {y : Fin n → ℝ}, Monotone y → (∀ r, 0 ≤ y r) →
      ((∃ s : Finset (Fin n), s.card = k ∧ (∀ i ∈ s, 0 ≤ y i) ∧ ∀ i ∈ s, 2 * y i ≤ ∑ j ∈ s, y j) ↔
        ∃ (i : ℕ) (hi : i + k ≤ n),
          y ⟨i + k - 1, by omega⟩ ≤ ∑ j : Fin (k - 1), y ⟨i + j.val, by omega⟩) := by
  have hk1 : 1 ≤ k := by omega
  have hback : ∀ {n : ℕ} {y : Fin n → ℝ}, Monotone y → (∀ r, 0 ≤ y r) →
      (∃ (i : ℕ) (hi : i + k ≤ n),
        y ⟨i + k - 1, by omega⟩ ≤ ∑ j : Fin (k - 1), y ⟨i + j.val, by omega⟩) →
      ∃ s : Finset (Fin n), s.card = k ∧ (∀ i ∈ s, 0 ≤ y i) ∧ ∀ i ∈ s, 2 * y i ≤ ∑ j ∈ s, y j := by
    rintro n y hy_mono hy_nonneg ⟨i, hi, hwin⟩
    let e : Fin k ↪ Fin n :=
      ⟨fun r ↦ ⟨i + r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
    refine ⟨Finset.univ.map e, by simp, fun u _ ↦ hy_nonneg u, fun u hu ↦ ?_⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hu
    rw [Finset.sum_map]
    change 2 * y ⟨i + r.val, by omega⟩ ≤ ∑ q : Fin k, y ⟨i + q.val, by omega⟩
    have hsplit := sum_window_split hk1 hi y
    have hr_le : y ⟨i + r.val, by omega⟩ ≤ y ⟨i + k - 1, by omega⟩ :=
      hy_mono (Fin.mk_le_mk.mpr (by have := r.isLt; omega))
    linarith
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base =>
    intro y hy_mono hy_nonneg
    refine ⟨?_, hback hy_mono hy_nonneg⟩
    rintro ⟨s, hs_card, -, hpoly⟩
    have hs_univ : s = Finset.univ :=
      Finset.eq_univ_of_card s (hs_card.trans (Fintype.card_fin k).symm)
    rw [hs_univ] at hpoly
    refine ⟨0, by omega, ?_⟩
    have hlast := hpoly (⟨k - 1, by omega⟩ : Fin k) (Finset.mem_univ _)
    have hsplit := sum_window_split (i := 0) hk1 (Nat.zero_add k).le y
    simp only [zero_add] at hsplit ⊢
    have huniv : (∑ j : Fin k, y j) = ∑ r : Fin k, y ⟨r.val, r.isLt⟩ := rfl
    linarith [huniv]
  | succ n hkn_ge ih =>
    intro y hy_mono hy_nonneg
    refine ⟨?_, hback hy_mono hy_nonneg⟩
    rintro ⟨s, hs_card, -, hpoly⟩
    by_cases hn_mem : Fin.last n ∈ s
    · have h1 := hpoly (Fin.last n) hn_mem
      have h2 : ∑ j ∈ s, y j = y (Fin.last n) + ∑ u ∈ s.erase (Fin.last n), y u :=
        (Finset.add_sum_erase s y hn_mem).symm
      have hwin_le := erased_last_sum_le_window hk hkn_ge hy_mono hs_card hn_mem
      refine ⟨n + 1 - k, by omega, ?_⟩
      have htop_eq : (⟨n + 1 - k + k - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp; omega
      rw [htop_eq]
      linarith
    · obtain ⟨s', hmap, hs'_card⟩ := preimage_castSucc_of_not_mem_last hs_card hn_mem
      let y' : Fin n → ℝ := y ∘ Fin.castSucc
      have hy'_mono : Monotone y' := hy_mono.comp Fin.strictMono_castSucc.monotone
      have hy'_nonneg : ∀ r, 0 ≤ y' r := fun r ↦ hy_nonneg r.castSucc
      have hex' : ∃ s₀ : Finset (Fin n), s₀.card = k ∧ (∀ i ∈ s₀, 0 ≤ y' i) ∧
          ∀ i ∈ s₀, 2 * y' i ≤ ∑ j ∈ s₀, y' j := by
        refine ⟨s', hs'_card, fun r _ ↦ hy'_nonneg r, fun r hr ↦ ?_⟩
        have h1 := hpoly r.castSucc (by rw [← hmap]; exact Finset.mem_map_of_mem _ hr)
        rwa [← hmap, Finset.sum_map] at h1
      obtain ⟨i, hi, hwin⟩ := (ih hy'_mono hy'_nonneg).mp hex'
      exact ⟨i, by omega, by simpa [y', Fin.castSucc_mk] using hwin⟩

private lemma monotone_finset_iff_window_strict {k : ℕ} (hk : 3 ≤ k) :
    ∀ {n : ℕ}, k ≤ n → ∀ {y : Fin n → ℝ}, Monotone y → (∀ r, 0 < y r) →
      ((∃ s : Finset (Fin n), s.card = k ∧ (∀ i ∈ s, 0 < y i) ∧ ∀ i ∈ s, 2 * y i < ∑ j ∈ s, y j) ↔
        ∃ (i : ℕ) (hi : i + k ≤ n),
          y ⟨i + k - 1, by omega⟩ < ∑ j : Fin (k - 1), y ⟨i + j.val, by omega⟩) := by
  have hk1 : 1 ≤ k := by omega
  have hback : ∀ {n : ℕ} {y : Fin n → ℝ}, Monotone y → (∀ r, 0 < y r) →
      (∃ (i : ℕ) (hi : i + k ≤ n),
        y ⟨i + k - 1, by omega⟩ < ∑ j : Fin (k - 1), y ⟨i + j.val, by omega⟩) →
      ∃ s : Finset (Fin n), s.card = k ∧ (∀ i ∈ s, 0 < y i) ∧ ∀ i ∈ s, 2 * y i < ∑ j ∈ s, y j := by
    rintro n y hy_mono hy_pos ⟨i, hi, hwin⟩
    let e : Fin k ↪ Fin n :=
      ⟨fun r ↦ ⟨i + r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
    refine ⟨Finset.univ.map e, by simp, fun u _ ↦ hy_pos u, fun u hu ↦ ?_⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hu
    rw [Finset.sum_map]
    change 2 * y ⟨i + r.val, by omega⟩ < ∑ q : Fin k, y ⟨i + q.val, by omega⟩
    have hsplit := sum_window_split hk1 hi y
    have hr_le : y ⟨i + r.val, by omega⟩ ≤ y ⟨i + k - 1, by omega⟩ :=
      hy_mono (Fin.mk_le_mk.mpr (by have := r.isLt; omega))
    linarith
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base =>
    intro y hy_mono hy_pos
    refine ⟨?_, hback hy_mono hy_pos⟩
    rintro ⟨s, hs_card, -, hpoly⟩
    have hs_univ : s = Finset.univ :=
      Finset.eq_univ_of_card s (hs_card.trans (Fintype.card_fin k).symm)
    rw [hs_univ] at hpoly
    refine ⟨0, by omega, ?_⟩
    have hlast := hpoly (⟨k - 1, by omega⟩ : Fin k) (Finset.mem_univ _)
    have hsplit := sum_window_split (i := 0) hk1 (Nat.zero_add k).le y
    simp only [zero_add] at hsplit ⊢
    have huniv : (∑ j : Fin k, y j) = ∑ r : Fin k, y ⟨r.val, r.isLt⟩ := rfl
    linarith [huniv]
  | succ n hkn_ge ih =>
    intro y hy_mono hy_pos
    refine ⟨?_, hback hy_mono hy_pos⟩
    rintro ⟨s, hs_card, -, hpoly⟩
    by_cases hn_mem : Fin.last n ∈ s
    · have h1 := hpoly (Fin.last n) hn_mem
      have h2 : ∑ j ∈ s, y j = y (Fin.last n) + ∑ u ∈ s.erase (Fin.last n), y u :=
        (Finset.add_sum_erase s y hn_mem).symm
      have hwin_le := erased_last_sum_le_window hk hkn_ge hy_mono hs_card hn_mem
      refine ⟨n + 1 - k, by omega, ?_⟩
      have htop_eq : (⟨n + 1 - k + k - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp; omega
      rw [htop_eq]
      linarith
    · obtain ⟨s', hmap, hs'_card⟩ := preimage_castSucc_of_not_mem_last hs_card hn_mem
      let y' : Fin n → ℝ := y ∘ Fin.castSucc
      have hy'_mono : Monotone y' := hy_mono.comp Fin.strictMono_castSucc.monotone
      have hy'_pos : ∀ r, 0 < y' r := fun r ↦ hy_pos r.castSucc
      have hex' : ∃ s₀ : Finset (Fin n), s₀.card = k ∧ (∀ i ∈ s₀, 0 < y' i) ∧
          ∀ i ∈ s₀, 2 * y' i < ∑ j ∈ s₀, y' j := by
        refine ⟨s', hs'_card, fun r _ ↦ hy'_pos r, fun r hr ↦ ?_⟩
        have h1 := hpoly r.castSucc (by rw [← hmap]; exact Finset.mem_map_of_mem _ hr)
        rwa [← hmap, Finset.sum_map] at h1
      obtain ⟨i, hi, hwin⟩ := (ih hy'_mono hy'_pos).mp hex'
      exact ⟨i, by omega, by simpa [y', Fin.castSucc_mk] using hwin⟩

/-- **Consecutive order-statistic criterion for `PaperLib.Polygon.CanFormPolygon`**
(`3 ≤ k ≤ n`): a nonnegative stick tuple `x : Fin n → ℝ` can form a planar `k`-gon if and only if
some consecutive block of `k` ascending order statistics satisfies the weak polygon inequality
between the block's maximum entry and the sum of its `k - 1` smaller entries. -/
theorem canFormPolygon_iff_exists_orderStatistic {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    CanFormPolygon k x ↔
      ∃ (i : ℕ) (hi : i + k ≤ n),
        TauCeti.orderStatistic ⟨i + k - 1, by omega⟩ x ≤
          ∑ j : Fin (k - 1), TauCeti.orderStatistic ⟨i + j.val, by omega⟩ x := by
  let y : Fin n → ℝ := fun r ↦ TauCeti.orderStatistic r x
  have hy_eq : y = x ∘ Tuple.sort x := funext fun r ↦ TauCeti.orderStatistic_def r x
  have hy_mono : Monotone y := hy_eq ▸ Tuple.monotone_sort x
  have hy_nonneg : ∀ r, 0 ≤ y r := fun r ↦ by
    dsimp only [y]
    rw [TauCeti.orderStatistic_def]
    exact hx (Tuple.sort x r)
  rw [← canFormPolygon_comp_equiv k x (Tuple.sort x), ← hy_eq,
    canFormPolygon_iff_exists_finset hk y]
  exact monotone_finset_iff_window_weak hk hkn hy_mono hy_nonneg

/-- **Consecutive order-statistic criterion for `PaperLib.Polygon.CanFormStrictPolygon`**
(`3 ≤ k ≤ n`): a strictly positive stick tuple `x : Fin n → ℝ` can form a strict planar `k`-gon if
and only if some consecutive block of `k` ascending order statistics satisfies the strict polygon
inequality between the block's maximum entry and the sum of its `k - 1` smaller entries. -/
theorem canFormStrictPolygon_iff_exists_orderStatistic {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    CanFormStrictPolygon k x ↔
      ∃ (i : ℕ) (hi : i + k ≤ n),
        TauCeti.orderStatistic ⟨i + k - 1, by omega⟩ x <
          ∑ j : Fin (k - 1), TauCeti.orderStatistic ⟨i + j.val, by omega⟩ x := by
  let y : Fin n → ℝ := fun r ↦ TauCeti.orderStatistic r x
  have hy_eq : y = x ∘ Tuple.sort x := funext fun r ↦ TauCeti.orderStatistic_def r x
  have hy_mono : Monotone y := hy_eq ▸ Tuple.monotone_sort x
  have hy_pos : ∀ r, 0 < y r := fun r ↦ by
    dsimp only [y]
    rw [TauCeti.orderStatistic_def]
    exact hx (Tuple.sort x r)
  rw [← canFormStrictPolygon_comp_equiv k x (Tuple.sort x), ← hy_eq,
    canFormStrictPolygon_iff_exists_finset hk y]
  exact monotone_finset_iff_window_strict hk hkn hy_mono hy_pos

/-- **Universal window obstruction for `PaperLib.Polygon.CanFormPolygon`** (`3 ≤ k ≤ n`): a
nonnegative tuple `x : Fin n → ℝ` cannot form any planar `k`-gon if and only if every consecutive
block of `k` order statistics violates the weak polygon inequality. -/
theorem not_canFormPolygon_iff_forall_orderStatistic {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ¬ CanFormPolygon k x ↔
      ∀ (i : ℕ) (hi : i + k ≤ n),
        ∑ j : Fin (k - 1), TauCeti.orderStatistic ⟨i + j.val, by omega⟩ x <
          TauCeti.orderStatistic ⟨i + k - 1, by omega⟩ x := by
  rw [canFormPolygon_iff_exists_orderStatistic hk hkn hx]
  push Not
  rfl

/-- **Universal window obstruction for `PaperLib.Polygon.CanFormStrictPolygon`** (`3 ≤ k ≤ n`): a
strictly positive tuple `x : Fin n → ℝ` cannot form any strict planar `k`-gon if and only if every
consecutive block of `k` order statistics violates the strict polygon inequality. -/
theorem not_canFormStrictPolygon_iff_forall_orderStatistic {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ¬ CanFormStrictPolygon k x ↔
      ∀ (i : ℕ) (hi : i + k ≤ n),
        ∑ j : Fin (k - 1), TauCeti.orderStatistic ⟨i + j.val, by omega⟩ x ≤
          TauCeti.orderStatistic ⟨i + k - 1, by omega⟩ x := by
  rw [canFormStrictPolygon_iff_exists_orderStatistic hk hkn hx]
  push Not
  rfl

end StickSelection

/-! ### Concrete planar benchmark witnesses -/

section PlanarWitnesses

private lemma dist_sq_planar_witness (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
    PiLp.sub_apply]

/-- Planar `3`-`4`-`5` right triangle in `EuclideanSpace ℝ (Fin 2)` with vertices
`(0, 0), (3, 0), (3, 4)`. -/
noncomputable def planarRightTriangle345 : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 0], !₂[3, 0], !₂[3, 4]]⟩

/-- Definitional unfolding of `PaperLib.Polygon.planarRightTriangle345`. -/
theorem planarRightTriangle345_def :
    planarRightTriangle345 = ⟨![!₂[0, 0], !₂[3, 0], !₂[3, 4]]⟩ := by rfl

/-- Vertex `0` of `PaperLib.Polygon.planarRightTriangle345` is `(0, 0)`. -/
@[simp, grind =]
theorem planarRightTriangle345_zero : planarRightTriangle345 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `PaperLib.Polygon.planarRightTriangle345` is `(3, 0)`. -/
@[simp, grind =]
theorem planarRightTriangle345_one : planarRightTriangle345 1 = !₂[3, 0] := by rfl

/-- Vertex `2` of `PaperLib.Polygon.planarRightTriangle345` is `(3, 4)`. -/
@[simp, grind =]
theorem planarRightTriangle345_two : planarRightTriangle345 2 = !₂[3, 4] := by rfl

/-- The Pythagorean triple `![3, 4, 5]` satisfies
`PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem hasStrictPolygonInequality_three_four_five :
    HasStrictPolygonInequality (![3, 4, 5] : Fin 3 → ℝ) := by
  rw [hasStrictPolygonInequality_iff, Fin.sum_univ_three]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

/-- The edge lengths of `PaperLib.Polygon.planarRightTriangle345` are `![3, 4, 5]`. -/
theorem edgeLength_planarRightTriangle345 :
    planarRightTriangle345.edgeLength = ![3, 4, 5] := by
  ext i
  refine (sq_eq_sq₀ (planarRightTriangle345.edgeLength_nonneg i)
    (by fin_cases i <;> norm_num)).mp ?_
  rw [Polygon.edgeLength_def, dist_sq_planar_witness]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
        Fin.reduceAdd, planarRightTriangle345_zero, planarRightTriangle345_one,
        planarRightTriangle345_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num

/-- `PaperLib.Polygon.planarRightTriangle345` has nondegenerate edges. -/
theorem hasNondegenerateEdges_planarRightTriangle345 :
    planarRightTriangle345.HasNondegenerateEdges := by
  rw [Polygon.hasNondegenerateEdges_iff_edgeLength_pos, edgeLength_planarRightTriangle345]
  intro i
  fin_cases i <;> norm_num

/-- The vertex set of `PaperLib.Polygon.planarRightTriangle345` is not collinear over `ℝ`. -/
theorem not_collinear_vertexSet_planarRightTriangle345 :
    ¬ Collinear ℝ planarRightTriangle345.vertexSet := by
  intro hcol
  rw [collinear_iff_of_mem (Polygon.apply_mem_vertexSet planarRightTriangle345 0)] at hcol
  obtain ⟨w, hw⟩ := hcol
  obtain ⟨s₁, hs₁⟩ :=
    hw (planarRightTriangle345 1) (Polygon.apply_mem_vertexSet planarRightTriangle345 1)
  obtain ⟨s₂, hs₂⟩ :=
    hw (planarRightTriangle345 2) (Polygon.apply_mem_vertexSet planarRightTriangle345 2)
  have h10 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hs₁
  have h11 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hs₁
  have h21 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hs₂
  simp only [planarRightTriangle345_zero, planarRightTriangle345_one, planarRightTriangle345_two,
    vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero] at h10 h11 h21
  have hs₁_ne : s₁ ≠ 0 := by
    rintro rfl
    norm_num at h10
  have hw1 := (mul_eq_zero.mp h11.symm).resolve_left hs₁_ne
  rw [hw1, mul_zero] at h21
  norm_num at h21

/-- The Pythagorean triple `![3, 4, 5]` forms a strict planar triangle in
`EuclideanSpace ℝ (Fin 2)`, witnessed directly by `PaperLib.Polygon.planarRightTriangle345`. -/
theorem canFormStrictPolygon_three_four_five :
    CanFormStrictPolygon 3 (![3, 4, 5] : Fin 3 → ℝ) :=
  ⟨(Equiv.refl (Fin 3)).toEmbedding, planarRightTriangle345,
    hasNondegenerateEdges_planarRightTriangle345, not_collinear_vertexSet_planarRightTriangle345,
    congrFun edgeLength_planarRightTriangle345⟩

/-- The unit quadruple `![1, 1, 1, 1]` satisfies
`PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem hasStrictPolygonInequality_unit_quadruple :
    HasStrictPolygonInequality (![1, 1, 1, 1] : Fin 4 → ℝ) := by
  rw [hasStrictPolygonInequality_iff, Fin.sum_univ_four]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

/-- The unit quadruple `![1, 1, 1, 1]` forms a strict planar quadrilateral in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem canFormStrictPolygon_unit_quadruple :
    CanFormStrictPolygon 4 (![1, 1, 1, 1] : Fin 4 → ℝ) := by
  obtain ⟨poly, hnd, hnc, hlen⟩ :=
    (exists_planar_strict_edgeLength_eq_iff (by omega) ![1, 1, 1, 1]).mpr
      hasStrictPolygonInequality_unit_quadruple
  exact ⟨Function.Embedding.refl _, poly, hnd, hnc, congrFun hlen⟩

/-- The boundary triple `![1, 2, 3]` satisfies `PaperLib.Polygon.HasPolygonInequality`. -/
theorem hasPolygonInequality_one_two_three :
    HasPolygonInequality (![1, 2, 3] : Fin 3 → ℝ) := by
  rw [hasPolygonInequality_iff, Fin.sum_univ_three]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

/-- The boundary triple `![1, 2, 3]` is realized as the edge-length tuple of a planar `3`-gon in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_planar_edgeLength_one_two_three :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3, poly.edgeLength = ![1, 2, 3] :=
  (exists_planar_edgeLength_eq_iff (by omega) ![1, 2, 3]).mpr hasPolygonInequality_one_two_three

/-- The boundary triple `![1, 2, 3]` fails
`PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem not_hasStrictPolygonInequality_one_two_three :
    ¬ HasStrictPolygonInequality (![1, 2, 3] : Fin 3 → ℝ) := by
  intro h
  have h2 := h.two_mul_lt_sum 2
  rw [Fin.sum_univ_three] at h2
  norm_num at h2

/-- Every planar `3`-gon in `EuclideanSpace ℝ (Fin 2)` with edge lengths `![1, 2, 3]` has collinear
vertex set over `ℝ`. -/
theorem collinear_of_planar_edgeLength_one_two_three
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hlen : poly.edgeLength = ![1, 2, 3]) :
    Collinear ℝ poly.vertexSet := by
  by_contra hnc
  have hnd : poly.HasNondegenerateEdges := by
    rw [Polygon.hasNondegenerateEdges_iff_edgeLength_pos, hlen]
    intro i
    fin_cases i <;> norm_num
  have hstrict : HasStrictPolygonInequality (![1, 2, 3] : Fin 3 → ℝ) :=
    hlen ▸ hasStrictPolygonInequality_edgeLength hnd hnc
  exact not_hasStrictPolygonInequality_one_two_three hstrict

/-- The stick quadruple `![1, 1, 1, 4]` cannot form any planar quadrilateral. -/
theorem not_canFormPolygon_four_one_one_one_four :
    ¬ CanFormPolygon 4 (![1, 1, 1, 4] : Fin 4 → ℝ) := by
  rw [canFormPolygon_iff_exists_finset (by omega)]
  rintro ⟨s, hcard, -, hsum⟩
  have hs : s = Finset.univ := Finset.eq_univ_of_card s hcard
  subst hs
  have h3 := hsum 3 (Finset.mem_univ 3)
  rw [Fin.sum_univ_four] at h3
  norm_num at h3

/-- Although `![1, 1, 1, 4]` cannot form a planar quadrilateral, it can form a strict planar
triangle via its first three sticks `(1, 1, 1)`. -/
theorem canFormStrictPolygon_three_one_one_one_four :
    CanFormStrictPolygon 3 (![1, 1, 1, 4] : Fin 4 → ℝ) := by
  have h111 : HasStrictPolygonInequality (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [hasStrictPolygonInequality_iff, Fin.sum_univ_three]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  obtain ⟨poly, hnd, hnc, hlen⟩ :=
    (exists_planar_strict_edgeLength_eq_iff (by omega) ![1, 1, 1]).mpr h111
  refine ⟨⟨Fin.castSucc, Fin.castSucc_injective 3⟩, poly, hnd, hnc, fun r ↦ ?_⟩
  rw [hlen]
  fin_cases r <;> rfl

/-- The Fibonacci stick `5`-tuple `![1, 1, 2, 3, 5]` can form a degenerate planar triangle, yet
cannot form any strict planar triangle. -/
theorem canFormPolygon_and_not_strict_fibonacci_five :
    CanFormPolygon 3 (![1, 1, 2, 3, 5] : Fin 5 → ℝ) ∧
      ¬ CanFormStrictPolygon 3 (![1, 1, 2, 3, 5] : Fin 5 → ℝ) := by
  let x : Fin 5 → ℝ := ![1, 1, 2, 3, 5]
  have hx_pos : ∀ i : Fin 5, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_nonneg : ∀ i : Fin 5, 0 ≤ x i := fun i ↦ (hx_pos i).le
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x] <;> norm_num
  have hsort : Tuple.sort x = Equiv.refl (Fin 5) := Tuple.sort_eq_refl_iff_monotone.mpr hx_mono
  have hos : ∀ k : Fin 5, TauCeti.orderStatistic k x = x k := fun k ↦ by
    rw [TauCeti.orderStatistic_def, hsort, Equiv.refl_apply]
  refine ⟨?_, ?_⟩
  · rw [canFormPolygon_iff_exists_orderStatistic (by omega) (by omega) hx_nonneg]
    refine ⟨0, by omega, ?_⟩
    rw [Fin.sum_univ_two, hos, hos, hos]
    norm_num [x]
  · rw [not_canFormStrictPolygon_iff_forall_orderStatistic (by omega) (by omega) hx_pos]
    intro i hi
    rw [Fin.sum_univ_two, hos, hos, hos]
    have hi_le : i ≤ 2 := by omega
    interval_cases i <;> norm_num [x]

end PlanarWitnesses

end PaperLib.Polygon
