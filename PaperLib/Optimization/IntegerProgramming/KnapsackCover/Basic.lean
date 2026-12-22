module

public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Knapsack Polytopes, Minimal Cover Cuts, Facets, and Balas Lifting

Polyhedral and cutting-plane infrastructure for the 0--1 knapsack set over `ι → ℝ`:
- **0--1 knapsack polytope** (`knapsackPoints`, `knapsackPolytope`): finiteness, convexity,
  polytopality (`Convex.IsPolytope`), compactness, down-closure, `knapsackPolytope_linear_le`,
  and full-dimensionality (`affineSpan = ⊤`, `Convex.affineDim = Fintype.card ι`).
- **Hyperplane faces and facets** (`cutHyperplaneFace`, `tightKnapsackPoints`): convex-hull
  face representation and span/annihilator characterizations of `Convex.IsFacet`.
- **Minimal covers and cuts** (`IsCover`, `IsMinimalCover`, `liftedCutCoeffs`): nonemptiness,
  `2 ≤ C.card`, cover-cut validity on `knapsackPolytope`, and lifted cut coefficients.
- **Balas (1975) lifting theory** (`maxCoverPack`, `liftingFn`, `sortedWeights`, `prefixSum`,
  `coverExcess`): single-variable lifting optimality (`liftingFn_eq_sSup_valid`), closed forms
  `balas_liftingFn_eq_zero` / `balas_liftingFn_eq_of_mem_Ioc`, exact-lifting facet theorem
  (`isFacet_cutHyperplaneFace_of_eq_liftingFn`), and `minimalCover_separation_witness_fin_four`.

## References

* Siddharth Prasad, Ellen Vitercik, Maria-Florina Balcan, Tuomas Sandholm, *New
  Sequence-Independent Lifting Techniques for Cutting Planes and When They Induce Facets*,
  arXiv:2401.13773 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.KnapsackCover

section KnapsackPolytope
variable {ι : Type*} [Fintype ι]

/-- The 0--1 knapsack feasible set $\{x \in \{0,1\}^\iota \mid \sum_j a_j x_j \le b\}$. -/
def knapsackPoints (a : ι → ℕ) (b : ℕ) : Set (ι → ℝ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : ι, (a j : ℝ) * x j ≤ (b : ℝ)}

lemma knapsackPoints_def (a : ι → ℕ) (b : ℕ) : knapsackPoints a b =
    {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : ι, (a j : ℝ) * x j ≤ (b : ℝ)} := by rfl

@[simp, grind =] lemma mem_knapsackPoints_iff {a : ι → ℕ} {b : ℕ} {x : ι → ℝ} :
    x ∈ knapsackPoints a b ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : ι, (a j : ℝ) * x j ≤ (b : ℝ) := by rfl

/-- The 0--1 knapsack polytope $\mathrm{conv}(X_{a, b})$ in `ι → ℝ`. -/
def knapsackPolytope (a : ι → ℕ) (b : ℕ) : Set (ι → ℝ) := convexHull ℝ (knapsackPoints a b)

lemma knapsackPolytope_def (a : ι → ℕ) (b : ℕ) :
    knapsackPolytope a b = convexHull ℝ (knapsackPoints a b) := by rfl

lemma knapsackPoints_subset_knapsackPolytope (a : ι → ℕ) (b : ℕ) :
    knapsackPoints a b ⊆ knapsackPolytope a b := subset_convexHull ℝ (knapsackPoints a b)

/-- Linear extension of valid linear inequalities from `knapsackPoints` to `knapsackPolytope`. -/
theorem knapsackPolytope_linear_le {a : ι → ℕ} {b : ℕ} (c : ι → ℝ) (β : ℝ)
    (h : ∀ y ∈ knapsackPoints a b, ∑ j, c j * y j ≤ β)
    {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) : ∑ j, c j * x j ≤ β := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, c j • LinearMap.proj j
  have hL (y : ι → ℝ) : L y = ∑ j, c j * y j := by simp [L, smul_eq_mul]
  rw [← hL x]; exact convexHull_min (fun y hy ↦ show L y ≤ β by rw [hL]; exact h y hy)
    ((convex_Iic β).linear_preimage L) hx

/-- The set `knapsackPoints a b` is finite since it is contained in `{0, 1}^ι`. -/
theorem finite_knapsackPoints (a : ι → ℕ) (b : ℕ) : (knapsackPoints a b).Finite :=
  (Set.Finite.pi fun _ ↦ (Set.finite_singleton 1).insert 0).subset fun _ hx j _ ↦ by
    simpa using (mem_knapsackPoints_iff.mp hx).1 j

/-- The 0--1 knapsack polytope is convex. -/
theorem convex_knapsackPolytope (a : ι → ℕ) (b : ℕ) : Convex ℝ (knapsackPolytope a b) :=
  convex_convexHull ℝ (knapsackPoints a b)

/-- The 0--1 knapsack polytope is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_knapsackPolytope (a : ι → ℕ) (b : ℕ) :
    Convex.IsPolytope (knapsackPolytope a b) := by
  classical
  have hfin := finite_knapsackPoints a b
  rw [← show convexHull ℝ (hfin.toFinset : Set (ι → ℝ)) = knapsackPolytope a b by
    rw [hfin.coe_toFinset, knapsackPolytope_def]]
  exact Convex.isPolytope_convexHull_finset hfin.toFinset

/-- The 0--1 knapsack polytope is compact in `ι → ℝ`. -/
theorem isCompact_knapsackPolytope (a : ι → ℕ) (b : ℕ) : IsCompact (knapsackPolytope a b) :=
  (isPolytope_knapsackPolytope a b).isCompact

lemma zero_mem_knapsackPoints (a : ι → ℕ) (b : ℕ) : (0 : ι → ℝ) ∈ knapsackPoints a b :=
  ⟨fun _ ↦ Or.inl rfl, by simp⟩

@[simp] lemma zero_mem_knapsackPolytope (a : ι → ℕ) (b : ℕ) :
    (0 : ι → ℝ) ∈ knapsackPolytope a b :=
  knapsackPoints_subset_knapsackPolytope a b (zero_mem_knapsackPoints a b)

/-- If item `j` satisfies `a j ≤ b`, `Pi.single j 1` belongs to `knapsackPoints a b`. -/
theorem single_one_mem_knapsackPoints [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {j : ι}
    (hj : a j ≤ b) : Pi.single j (1 : ℝ) ∈ knapsackPoints a b :=
  ⟨fun k ↦ by by_cases hkj : k = j <;> simp [hkj],
    by simpa [Pi.single_apply, mul_ite] using Nat.cast_le (α := ℝ).mpr hj⟩

/-- The 0--1 indicator vector of `S` belongs to `knapsackPoints a b` iff `∑ j ∈ S, a j ≤ b`. -/
theorem indicator_mem_knapsackPoints_iff [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (S : Finset ι) :
    (fun j ↦ if j ∈ S then (1 : ℝ) else 0) ∈ knapsackPoints a b ↔ ∑ j ∈ S, a j ≤ b := by
  rw [mem_knapsackPoints_iff]
  have hsum : (∑ j : ι, (a j : ℝ) * if j ∈ S then (1 : ℝ) else 0) = ((∑ j ∈ S, a j : ℕ) : ℝ) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Nat.cast_sum]
  rw [hsum, Nat.cast_le]
  exact ⟨And.right, fun h ↦ ⟨fun j ↦ by by_cases hj : j ∈ S <;> simp [hj], h⟩⟩

/-- Binary down-closure of `knapsackPoints`. -/
theorem knapsackPoints_down_closed {a : ι → ℕ} {b : ℕ} {x y : ι → ℝ}
    (hx : x ∈ knapsackPoints a b) (hy01 : ∀ j, y j = 0 ∨ y j = 1) (hyx : y ≤ x) :
    y ∈ knapsackPoints a b :=
  ⟨hy01, (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyx j)
    (Nat.cast_nonneg (a j))).trans (mem_knapsackPoints_iff.mp hx).2⟩

/-- When every item satisfies `a j ≤ b`, `affineSpan ℝ (knapsackPolytope a b) = ⊤`. -/
theorem affineSpan_knapsackPolytope_eq_top {a : ι → ℕ} {b : ℕ} (ha : ∀ j, a j ≤ b) :
    affineSpan ℝ (knapsackPolytope a b) = ⊤ := by
  classical
  have hdir : vectorSpan ℝ (knapsackPolytope a b) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hbasis (j : ι) : Pi.single j (1 : ℝ) ∈ vectorSpan ℝ (knapsackPolytope a b) := by
      simpa [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ
        (knapsackPoints_subset_knapsackPolytope a b (single_one_mem_knapsackPoints (ha j)))
        (zero_mem_knapsackPolytope a b)
    rw [show v = ∑ j : ι, v j • Pi.single j (1 : ℝ) by ext k; simp [Pi.single_apply]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) (hbasis j)
  rw [eq_top_iff]; intro v _
  have hvsub : v -ᵥ (0 : ι → ℝ) ∈ (affineSpan ℝ (knapsackPolytope a b)).direction := by
    rw [direction_affineSpan, hdir]; trivial
  simpa [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using
    AffineSubspace.vadd_mem_of_mem_direction hvsub
      (subset_affineSpan ℝ _ (zero_mem_knapsackPolytope a b))

/-- When `a j ≤ b` for all `j`, `finrank ℝ (vectorSpan ℝ (knapsackPolytope a b)) = card ι`. -/
theorem finrank_vectorSpan_knapsackPolytope {a : ι → ℕ} {b : ℕ} (ha : ∀ j, a j ≤ b) :
    Module.finrank ℝ (vectorSpan ℝ (knapsackPolytope a b)) = Fintype.card ι := by
  rw [← direction_affineSpan, affineSpan_knapsackPolytope_eq_top ha, AffineSubspace.direction_top,
    finrank_top, Module.finrank_fintype_fun_eq_card]

/-- When `a j ≤ b` for all `j`, `Convex.affineDim (knapsackPolytope a b) = Fintype.card ι`. -/
theorem affineDim_knapsackPolytope {a : ι → ℕ} {b : ℕ} (ha : ∀ j, a j ≤ b) :
    Convex.affineDim (knapsackPolytope a b) = Fintype.card ι := by
  rw [Convex.affineDim_def, finrank_vectorSpan_knapsackPolytope ha]

/-- The hyperplane slice `{x ∈ knapsackPolytope a b | ∑ j, γ j * x j = β}`. -/
def cutHyperplaneFace (a : ι → ℕ) (b : ℕ) (γ : ι → ℝ) (β : ℝ) : Set (ι → ℝ) :=
  {x ∈ knapsackPolytope a b | ∑ j, γ j * x j = β}

lemma cutHyperplaneFace_def (a : ι → ℕ) (b : ℕ) (γ : ι → ℝ) (β : ℝ) :
    cutHyperplaneFace a b γ β = {x ∈ knapsackPolytope a b | ∑ j, γ j * x j = β} := by rfl

@[simp, grind =] lemma mem_cutHyperplaneFace_iff {a : ι → ℕ} {b : ℕ} {γ : ι → ℝ} {β : ℝ}
    {x : ι → ℝ} : x ∈ cutHyperplaneFace a b γ β ↔
      x ∈ knapsackPolytope a b ∧ ∑ j, γ j * x j = β := by rfl

/-- The tight feasible binary points `{x ∈ knapsackPoints a b | ∑ j, γ j * x j = β}`. -/
def tightKnapsackPoints (a : ι → ℕ) (b : ℕ) (γ : ι → ℝ) (β : ℝ) : Set (ι → ℝ) :=
  {x ∈ knapsackPoints a b | ∑ j, γ j * x j = β}

lemma tightKnapsackPoints_def (a : ι → ℕ) (b : ℕ) (γ : ι → ℝ) (β : ℝ) :
    tightKnapsackPoints a b γ β = {x ∈ knapsackPoints a b | ∑ j, γ j * x j = β} := by rfl

@[simp, grind =] lemma mem_tightKnapsackPoints_iff {a : ι → ℕ} {b : ℕ} {γ : ι → ℝ} {β : ℝ}
    {x : ι → ℝ} : x ∈ tightKnapsackPoints a b γ β ↔
      x ∈ knapsackPoints a b ∧ ∑ j, γ j * x j = β := by rfl

/-- Any valid linear inequality `∑ j, γ j * x j ≤ β` on `knapsackPoints a b` defines a face. -/
theorem isFace_cutHyperplaneFace {a : ι → ℕ} {b : ℕ} {γ : ι → ℝ} {β : ℝ}
    (hvalid : ∀ x ∈ knapsackPoints a b, ∑ j, γ j * x j ≤ β) :
    Convex.IsFace (knapsackPolytope a b) (cutHyperplaneFace a b γ β) := by
  rw [Convex.isFace_iff]; rintro ⟨x₀, hx₀P, hx₀eq⟩
  let L : StrongDual ℝ (ι → ℝ) := ∑ j, γ j • ContinuousLinearMap.proj (R := ℝ) j
  have hL (y : ι → ℝ) : L y = ∑ j, γ j * y j := by simp [L, smul_eq_mul]
  refine ⟨L, ?_⟩; ext x; rw [mem_cutHyperplaneFace_iff]
  refine and_congr_right fun hxP ↦ ⟨fun heq y hy ↦ by
      rw [hL, hL, heq]; exact knapsackPolytope_linear_le γ β hvalid hy,
    fun hmax ↦ le_antisymm (knapsackPolytope_linear_le γ β hvalid hxP)
      (by simpa [hL, hx₀eq] using hmax x₀ hx₀P)⟩

/-- When `∑ j, γ j * x j ≤ β` is valid on `knapsackPoints a b`, `cutHyperplaneFace a b γ β`
equals `convexHull ℝ (tightKnapsackPoints a b γ β)`. -/
theorem cutHyperplaneFace_eq_convexHull_tightKnapsackPoints {a : ι → ℕ} {b : ℕ}
    {γ : ι → ℝ} {β : ℝ} (hvalid : ∀ x ∈ knapsackPoints a b, ∑ j, γ j * x j ≤ β) :
    cutHyperplaneFace a b γ β = convexHull ℝ (tightKnapsackPoints a b γ β) := by
  refine Set.Subset.antisymm ?_
    (convexHull_min (fun x hx ↦ ⟨knapsackPoints_subset_knapsackPolytope a b hx.1, hx.2⟩)
      ((isFace_cutHyperplaneFace hvalid).convex (convex_knapsackPolytope a b)))
  rw [(isFace_cutHyperplaneFace hvalid).eq_convexHull_extremePoints
    (isPolytope_knapsackPolytope a b)]
  refine convexHull_mono fun x ⟨hxext, hxF⟩ ↦ ?_
  rw [knapsackPolytope_def] at hxext
  exact ⟨extremePoints_convexHull_subset hxext, (mem_cutHyperplaneFace_iff.mp hxF).2⟩

/-- **Hyperplane-face facet criterion (span form)**: under `a j ≤ b`, `0 < β`, and validity,
`cutHyperplaneFace a b γ β` is a facet iff `tightKnapsackPoints a b γ β` spans `ι → ℝ`. -/
theorem isFacet_cutHyperplaneFace_iff_span_eq_top [Nonempty ι] {a : ι → ℕ} {b : ℕ}
    {γ : ι → ℝ} {β : ℝ} (ha : ∀ j, a j ≤ b) (hβ : 0 < β)
    (hvalid : ∀ x ∈ knapsackPoints a b, ∑ j, γ j * x j ≤ β) :
    Convex.IsFacet (knapsackPolytope a b) (cutHyperplaneFace a b γ β) ↔
      Submodule.span ℝ (tightKnapsackPoints a b γ β) = ⊤ := by
  have hface := isFace_cutHyperplaneFace hvalid
  have hFP : cutHyperplaneFace a b γ β ≠ knapsackPolytope a b := fun heq ↦ by
    have h0eq := (mem_cutHyperplaneFace_iff.mp (heq ▸ zero_mem_knapsackPolytope a b)).2
    simp at h0eq; linarith
  have hFconv := cutHyperplaneFace_eq_convexHull_tightKnapsackPoints hvalid
  have hdimP := affineDim_knapsackPolytope ha
  have hdim_eq : ∀ x₀ ∈ tightKnapsackPoints a b γ β,
      Module.finrank ℝ (Submodule.span ℝ (tightKnapsackPoints a b γ β)) =
        Convex.affineDim (cutHyperplaneFace a b γ β) + 1 := fun x₀ hx₀ ↦ by
    let T := tightKnapsackPoints a b γ β
    let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, γ j • LinearMap.proj j
    have hL (y : ι → ℝ) : L y = ∑ j, γ j * y j := by simp [L, smul_eq_mul]
    have hspan_sup : Submodule.span ℝ T = vectorSpan ℝ T ⊔ ℝ ∙ x₀ := by
      refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) (sup_le ?_
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hx₀))))
      · rw [show x = (x - x₀) + x₀ by abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left
          (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hx₀))
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    have hdisj : Disjoint (vectorSpan ℝ T) (ℝ ∙ x₀) := by
      have hker : vectorSpan ℝ T ≤ LinearMap.ker L := by
        rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
        change L (x - y) = 0; rw [map_sub, hL, hL, hx.2, hy.2, sub_self]
      rw [Submodule.disjoint_def]; intro z hz1 hz2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz2
      have hLz : L (c • x₀) = 0 := LinearMap.mem_ker.mp (hker hz1)
      rw [map_smul, smul_eq_mul, hL, hx₀.2] at hLz
      simp [(mul_eq_zero.mp hLz).resolve_right hβ.ne']
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by have h0eq := hx₀.2; simp [h0] at h0eq; linarith
    have hrank := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ T) (ℝ ∙ x₀)
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← hspan_sup, finrank_span_singleton hx₀_ne] at hrank
    have hvecF : vectorSpan ℝ (cutHyperplaneFace a b γ β) = vectorSpan ℝ T := by
      rw [hFconv, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    rw [Convex.affineDim_def, hvecF, hrank]
  rw [Convex.isFacet_iff]
  refine ⟨fun ⟨_, hFne, _, hdim⟩ ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ : (tightKnapsackPoints a b γ β).Nonempty := by
      by_contra hTe; rw [Set.not_nonempty_iff_eq_empty] at hTe
      rw [hFconv, hTe, convexHull_empty] at hFne; exact hFne.ne_empty rfl
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim_eq x₀ hx₀, hdim, hdimP, Module.finrank_fintype_fun_eq_card]
  · obtain ⟨x₀, hx₀⟩ : (tightKnapsackPoints a b γ β).Nonempty := by
      by_contra hTe; rw [Set.not_nonempty_iff_eq_empty] at hTe
      rw [hTe, Submodule.span_empty] at htop; exact bot_ne_top htop
    refine ⟨hface, ⟨x₀, knapsackPoints_subset_knapsackPolytope a b hx₀.1, hx₀.2⟩, hFP, ?_⟩
    rw [← hdim_eq x₀ hx₀, htop, finrank_top, Module.finrank_fintype_fun_eq_card, hdimP]

/-- **Hyperplane-face facet criterion (annihilator form)**: under `a j ≤ b`, `0 < β`, and
validity, `cutHyperplaneFace a b γ β` is a facet iff only `w = 0` annihilates tight points. -/
theorem isFacet_cutHyperplaneFace_iff_forall_eq_zero [Nonempty ι] {a : ι → ℕ} {b : ℕ}
    {γ : ι → ℝ} {β : ℝ} (ha : ∀ j, a j ≤ b) (hβ : 0 < β)
    (hvalid : ∀ x ∈ knapsackPoints a b, ∑ j, γ j * x j ≤ β) :
    Convex.IsFacet (knapsackPolytope a b) (cutHyperplaneFace a b γ β) ↔
      ∀ w : ι → ℝ, (∀ x ∈ tightKnapsackPoints a b γ β, ∑ j, w j * x j = 0) → w = 0 := by
  classical
  rw [isFacet_cutHyperplaneFace_iff_span_eq_top ha hβ hvalid]
  refine ⟨fun htop w hw ↦ ?_, fun hzero ↦ ?_⟩
  · let φ : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, w j • LinearMap.proj j
    have hφ (y : ι → ℝ) : φ y = ∑ j, w j * y j := by simp [φ, smul_eq_mul]
    have hle : Submodule.span ℝ (tightKnapsackPoints a b γ β) ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr fun x hx ↦ by rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hw x hx]
    rw [htop] at hle; ext j
    simpa [LinearMap.mem_ker, hφ, Pi.single_apply] using (hle trivial : Pi.single j (1 : ℝ) ∈ _)
  · by_contra hne
    let S := Submodule.span ℝ (tightKnapsackPoints a b γ β)
    obtain ⟨S', hcomp⟩ := Submodule.exists_isCompl S
    have hne_bot : S' ≠ ⊥ := fun h0 ↦ hne (by simpa [S, h0] using hcomp.sup_eq_top)
    obtain ⟨u, huS', hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu0
    let φ : (ι → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj k).comp (S'.projection S hcomp.symm)
    let w : ι → ℝ := fun j ↦ φ (Pi.single j 1)
    have hφ_eq (y : ι → ℝ) : φ y = ∑ j, w j * y j := by
      conv_lhs => rw [show y = ∑ j, y j • Pi.single j (1 : ℝ) by ext m; simp [Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hw0 : w = 0 := hzero w fun x hx ↦ by
      rw [← hφ_eq x]; change (S'.projection S hcomp.symm x) k = 0
      rw [Submodule.projection_apply_of_mem_right hcomp.symm (Submodule.subset_span hx)]; rfl
    have hφu : φ u = u k := by
      change (S'.projection S hcomp.symm u) k = u k
      rw [Submodule.projection_apply_of_mem_left hcomp.symm huS']
    exact hk (hφu.symm.trans (by simp [hφ_eq u, hw0]))

end KnapsackPolytope

section Covers
variable {ι : Type*}

/-- A subset `C : Finset ι` is a **cover** for `(a, b)` if `b < ∑ j ∈ C, a j`. -/
def IsCover (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Prop := b < ∑ j ∈ C, a j

lemma isCover_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    IsCover a b C = (b < ∑ j ∈ C, a j) := by rfl

@[simp, grind =] lemma isCover_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} :
    IsCover a b C ↔ b < ∑ j ∈ C, a j := by rfl

/-- Every cover is nonempty. -/
theorem IsCover.nonempty {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsCover a b C) :
    C.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; rw [isCover_iff] at hC; simp at hC

/-- A subset `C` is a **minimal cover** if it is a cover and every `C.erase i` fits in `b`. -/
def IsMinimalCover [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Prop :=
  IsCover a b C ∧ ∀ i ∈ C, ∑ j ∈ C.erase i, a j ≤ b

lemma isMinimalCover_def [DecidableEq ι] (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    IsMinimalCover a b C = (IsCover a b C ∧ ∀ i ∈ C, ∑ j ∈ C.erase i, a j ≤ b) := by rfl

@[simp, grind =] lemma isMinimalCover_iff [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι} :
    IsMinimalCover a b C ↔ IsCover a b C ∧ ∀ i ∈ C, ∑ j ∈ C.erase i, a j ≤ b := by rfl

lemma IsMinimalCover.isCover [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) : IsCover a b C := hC.1

lemma IsMinimalCover.erase_sum_le [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {i : ι} (hi : i ∈ C) : ∑ j ∈ C.erase i, a j ≤ b := hC.2 i hi

/-- Every minimal cover is nonempty. -/
theorem IsMinimalCover.nonempty [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) : C.Nonempty := hC.isCover.nonempty

/-- A minimal cover whose item weights all satisfy `a j ≤ b` has cardinality at least `2`. -/
theorem IsMinimalCover.two_le_card [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (ha : ∀ j ∈ C, a j ≤ b) : 2 ≤ C.card := by
  by_contra hlt
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by have := hC.nonempty.card_pos; omega : C.card = 1)
  exact not_lt_of_ge (ha j (Finset.mem_singleton_self j)) (by simpa using hC.isCover)

/-- Coefficient vector `j ↦ if j ∈ C then 1 else α j` for a lifted cover inequality. -/
def liftedCutCoeffs [DecidableEq ι] (C : Finset ι) (α : ι → ℝ) (j : ι) : ℝ :=
  if j ∈ C then 1 else α j

lemma liftedCutCoeffs_def [DecidableEq ι] (C : Finset ι) (α : ι → ℝ) (j : ι) :
    liftedCutCoeffs C α j = if j ∈ C then 1 else α j := by rfl

@[simp] lemma liftedCutCoeffs_of_mem [DecidableEq ι] {C : Finset ι} {α : ι → ℝ} {j : ι}
    (hj : j ∈ C) : liftedCutCoeffs C α j = 1 := by
  rw [liftedCutCoeffs_def]; exact ite_eq_left_iff.mpr (absurd hj)

@[simp] lemma liftedCutCoeffs_of_notMem [DecidableEq ι] {C : Finset ι} {α : ι → ℝ} {j : ι}
    (hj : j ∉ C) : liftedCutCoeffs C α j = α j := by
  rw [liftedCutCoeffs_def]; exact ite_eq_right_iff.mpr (absurd · hj)

/-- Splitting `∑ j, liftedCutCoeffs C α j * x j` into `C` and `Finset.univ \ C`. -/
theorem sum_liftedCutCoeffs_mul [Fintype ι] [DecidableEq ι] (C : Finset ι) (α x : ι → ℝ) :
    ∑ j : ι, liftedCutCoeffs C α j * x j =
      ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, α j * x j := by
  rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]; congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [liftedCutCoeffs_of_mem hj, one_mul]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [liftedCutCoeffs_of_notMem (Finset.mem_sdiff.mp hj).2]

/-- **Cover cut validity on `knapsackPoints`**: for any cover `C`, `∑ j ∈ C, x j ≤ |C| - 1`. -/
theorem coverCut_valid_knapsackPoints [Fintype ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {x : ι → ℝ} (hx : x ∈ knapsackPoints a b) :
    ∑ j ∈ C, x j ≤ (C.card : ℝ) - 1 := by
  classical
  obtain ⟨hx01, hxsum⟩ := mem_knapsackPoints_iff.mp hx
  have hx_nn (j : ι) : 0 ≤ x j := by rcases hx01 j with h0 | h1 <;> linarith
  obtain ⟨i, hiC, hxi0⟩ : ∃ i ∈ C, x i = 0 := by
    by_contra hno; push Not at hno
    have hle : ∑ j ∈ C, (a j : ℝ) ≤ (b : ℝ) :=
      (Finset.sum_congr rfl fun j hj ↦ by rw [(hx01 j).resolve_left (hno j hj), mul_one]).trans_le
        ((Finset.sum_le_univ_sum_of_nonneg fun j ↦
          mul_nonneg (Nat.cast_nonneg (a j)) (hx_nn j)).trans hxsum)
    rw [← Nat.cast_sum (R := ℝ)] at hle; exact not_lt_of_ge (Nat.cast_le.mp hle) hC
  rw [← Finset.add_sum_erase C x hiC, hxi0, zero_add]
  simpa [Finset.card_erase_of_mem hiC, Nat.cast_sub hC.nonempty.card_pos] using
    (Finset.sum_le_sum fun j (_ : j ∈ C.erase i) ↦
      show x j ≤ 1 by rcases hx01 j with h0 | h1 <;> linarith)

/-- **Cover cut validity on `knapsackPolytope`**: for any cover `C`, `∑ j ∈ C, x j ≤ |C| - 1`. -/
theorem coverCut_valid_knapsackPolytope [Fintype ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j ≤ (C.card : ℝ) - 1 := by
  classical
  let c : ι → ℝ := fun j ↦ if j ∈ C then 1 else 0
  have hsum (y : ι → ℝ) : ∑ j, c j * y j = ∑ j ∈ C, y j := by
    simp [c, ite_mul, Finset.sum_ite_mem]
  rw [← hsum x]; exact knapsackPolytope_linear_le c ((C.card : ℝ) - 1)
    (fun y hy ↦ (hsum y).symm ▸ coverCut_valid_knapsackPoints hC hy) hx

end Covers

section LiftingFn
variable {ι : Type*}

/-- Maximum cardinality of a subset `S ⊆ C` with total weight at most `(b : ℝ) - z`. -/
noncomputable def maxCoverPack (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) : ℕ :=
  (C.powerset.filter fun S ↦ (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - z).sup Finset.card

lemma maxCoverPack_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) : maxCoverPack a b C z =
    (C.powerset.filter fun S ↦ (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - z).sup Finset.card := by rfl

lemma card_le_maxCoverPack {a : ι → ℕ} {b : ℕ} {C S : Finset ι} {z : ℝ}
    (hSC : S ⊆ C) (hS : (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - z) : S.card ≤ maxCoverPack a b C z :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, hS⟩)

lemma maxCoverPack_le_card (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) :
    maxCoverPack a b C z ≤ C.card :=
  Finset.sup_le fun _ hS ↦
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)

/-- Whenever `z ≤ b`, `maxCoverPack a b C z` is attained by some `S ⊆ C` with `a(S) ≤ b - z`. -/
theorem exists_subset_sum_le_and_card_eq {a : ι → ℕ} {b : ℕ} {C : Finset ι} {z : ℝ}
    (hz : z ≤ (b : ℝ)) :
    ∃ S ⊆ C, (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - z ∧ S.card = maxCoverPack a b C z := by
  let F : Finset (Finset ι) := C.powerset.filter fun S ↦ (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - z
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset C), by simp [sub_nonneg.mpr hz]⟩⟩
  obtain ⟨S, hSF, hSsup⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
  exact ⟨S, Finset.mem_powerset.mp (Finset.mem_filter.mp hSF).1,
    (Finset.mem_filter.mp hSF).2, hSsup.symm⟩

/-- Exact sequential lifting function `f(z) = |C| - 1 - maxCoverPack a b C z`. -/
noncomputable def liftingFn (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) : ℝ :=
  (C.card : ℝ) - 1 - (maxCoverPack a b C z : ℝ)

lemma liftingFn_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) :
    liftingFn a b C z = (C.card : ℝ) - 1 - (maxCoverPack a b C z : ℝ) := by rfl

/-- For a cover `C` and `0 ≤ z`, `0 ≤ liftingFn a b C z`. -/
theorem liftingFn_nonneg {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ liftingFn a b C z := by
  rw [liftingFn_def]
  have hcard : maxCoverPack a b C z ≤ C.card - 1 := Finset.sup_le fun S hS ↦ by
    obtain ⟨hSpow, hSsum⟩ := Finset.mem_filter.mp hS
    have hne : S ≠ C := fun hEq ↦ by
      subst hEq; exact not_lt_of_ge (Nat.cast_le (α := ℝ).mp
        (by rw [Nat.cast_sum]; exact hSsum.trans (sub_le_self _ hz))) hC
    have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hSpow, hne⟩)
    omega
  have hreal : (maxCoverPack a b C z : ℝ) ≤ (C.card : ℝ) - 1 := by
    simpa [Nat.cast_sub hC.nonempty.card_pos] using (Nat.cast_le (α := ℝ)).mpr hcard
  linarith

/-- `liftingFn a b C z` never exceeds `(C.card : ℝ) - 1`. -/
theorem liftingFn_le_card_sub_one (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) :
    liftingFn a b C z ≤ (C.card : ℝ) - 1 := by
  rw [liftingFn_def]; linarith [Nat.cast_nonneg (α := ℝ) (maxCoverPack a b C z)]

/-- `liftingFn a b C` is monotone on `ℝ`. -/
theorem monotone_liftingFn (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Monotone (liftingFn a b C) :=
  fun _ _ hz ↦ by
    have hsup : maxCoverPack a b C _ ≤ maxCoverPack a b C _ := Finset.sup_mono fun _ hS ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
        (Finset.mem_filter.mp hS).2.trans (sub_le_sub_left hz (b : ℝ))⟩
    rw [liftingFn_def, liftingFn_def]; linarith [(Nat.cast_le (α := ℝ)).mpr hsup]

/-- `liftingFn a b C` is monotone on `Set.Iic (b : ℝ)`. -/
theorem liftingFn_mono (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    MonotoneOn (liftingFn a b C) (Set.Iic (b : ℝ)) := (monotone_liftingFn a b C).monotoneOn _

/-- Any valid lifting coefficient `α` for `i ∉ C` with `a i ≤ b` satisfies
`α ≤ liftingFn a b C (a i)`. -/
theorem le_liftingFn_of_forall [Fintype ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι} {i : ι} {α : ℝ}
    (hi : i ∉ C) (ha : a i ≤ b)
    (hvalid : ∀ x ∈ knapsackPoints a b, ∑ j ∈ C, x j + α * x i ≤ (C.card : ℝ) - 1) :
    α ≤ liftingFn a b C (a i : ℝ) := by
  classical
  obtain ⟨S, hSC, hSsum, hScard⟩ :=
    exists_subset_sum_le_and_card_eq (a := a) (b := b) (C := C) (Nat.cast_le.mpr ha)
  let x : ι → ℝ := fun j ↦ if j ∈ insert i S then 1 else 0
  have hx_mem : x ∈ knapsackPoints a b := by
    rw [indicator_mem_knapsackPoints_iff, Finset.sum_insert (fun h ↦ hi (hSC h))]
    exact Nat.cast_le.mp (show ((a i + ∑ j ∈ S, a j : ℕ) : ℝ) ≤ (b : ℝ) by
      rw [Nat.cast_add, Nat.cast_sum]; linarith)
  have hxC : ∑ j ∈ C, x j = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ show x j = if j ∈ S then (1 : ℝ) else 0 by
      simp [x, Finset.mem_insert, show j ≠ i from fun h ↦ hi (h ▸ hj)]]
    simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSC]
  have hval := hvalid x hx_mem
  rw [hxC, show x i = 1 by simp [x], mul_one, hScard] at hval; rw [liftingFn_def]; linarith

private lemma sum_filter_one_eq_card {C : Finset ι} {y : ι → ℝ} (hy01 : ∀ j, y j = 0 ∨ y j = 1) :
    ∑ j ∈ C, y j = ((C.filter fun j ↦ y j = 1).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hy01 j with h | h <;> simp [h]

/-- Single-variable lifting validity on `knapsackPoints`. -/
theorem liftingFn_single_valid_knapsackPoints [Fintype ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {i : ι} (hi : i ∉ C) {x : ι → ℝ} (hx : x ∈ knapsackPoints a b) :
    ∑ j ∈ C, x j + liftingFn a b C (a i : ℝ) * x i ≤ (C.card : ℝ) - 1 := by
  classical
  obtain ⟨hx01, hxsum⟩ := mem_knapsackPoints_iff.mp hx
  have hx_nn (j : ι) : 0 ≤ x j := by rcases hx01 j with h0 | h1 <;> linarith
  rcases hx01 i with hxi0 | hxi1
  · rw [hxi0, mul_zero, add_zero]; exact coverCut_valid_knapsackPoints hC hx
  · let S : Finset ι := C.filter fun j ↦ x j = 1
    have hSC : S ⊆ C := Finset.filter_subset _ _
    have hSsum : (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - (a i : ℝ) := by
      have h1 : (a i : ℝ) + ∑ j ∈ S, (a j : ℝ) = ∑ j ∈ insert i S, (a j : ℝ) * x j := by
        rw [Finset.sum_insert (fun h ↦ hi (hSC h)), hxi1, mul_one]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, mul_one]
      linarith [h1.trans_le ((Finset.sum_le_univ_sum_of_nonneg fun j ↦
        mul_nonneg (Nat.cast_nonneg (a j)) (hx_nn j)).trans hxsum)]
    have hScard : (S.card : ℝ) ≤ (maxCoverPack a b C (a i : ℝ) : ℝ) :=
      Nat.cast_le.mpr (card_le_maxCoverPack hSC hSsum)
    rw [sum_filter_one_eq_card hx01, hxi1, mul_one, liftingFn_def]; linarith

/-- Single-variable lifting validity on `knapsackPolytope`. -/
theorem liftingFn_single_valid [Fintype ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {i : ι} (hi : i ∉ C) {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j + liftingFn a b C (a i : ℝ) * x i ≤ (C.card : ℝ) - 1 := by
  classical
  let α : ℝ := liftingFn a b C (a i : ℝ)
  let c : ι → ℝ := fun j ↦ (if j ∈ C then 1 else 0) + (if j = i then α else 0)
  have hsum (y : ι → ℝ) : ∑ j, c j * y j = ∑ j ∈ C, y j + α * y i := by
    simp [c, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_mem]
  rw [← hsum x]; exact knapsackPolytope_linear_le c ((C.card : ℝ) - 1)
    (fun y hy ↦ (hsum y).symm ▸ liftingFn_single_valid_knapsackPoints hC hi hy) hx

/-- Optimality of `liftingFn` as the supremum of valid single-variable lifting coefficients. -/
theorem liftingFn_eq_sSup_valid [Fintype ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {i : ι} (hi : i ∉ C) (ha : a i ≤ b) :
    liftingFn a b C (a i : ℝ) =
      sSup {α : ℝ | ∀ x ∈ knapsackPoints a b, ∑ j ∈ C, x j + α * x i ≤ (C.card : ℝ) - 1} := by
  let S : Set ℝ := {α : ℝ | ∀ x ∈ knapsackPoints a b, ∑ j ∈ C, x j + α * x i ≤ (C.card : ℝ) - 1}
  have hmem : liftingFn a b C (a i : ℝ) ∈ S := fun _ ↦ liftingFn_single_valid_knapsackPoints hC hi
  exact le_antisymm (le_csSup ⟨_, fun _ ↦ le_liftingFn_of_forall hi ha⟩ hmem)
    (csSup_le ⟨_, hmem⟩ fun _ ↦ le_liftingFn_of_forall hi ha)

end LiftingFn

section BalasClosedForm
variable {ι : Type*}

/-- Weights of `C` sorted in nonincreasing order (`k = 0` is heaviest), padded with `0`. -/
noncomputable def sortedWeights (a : ι → ℕ) (C : Finset ι) : ℕ → ℕ :=
  fun k ↦ ((C.toList.map a).mergeSort (· ≥ ·)).getD k 0

lemma sortedWeights_def (a : ι → ℕ) (C : Finset ι) (k : ℕ) :
    sortedWeights a C k = ((C.toList.map a).mergeSort (· ≥ ·)).getD k 0 := by rfl

private lemma length_sortedWeights_list (a : ι → ℕ) (C : Finset ι) :
    ((C.toList.map a).mergeSort (· ≥ ·)).length = C.card := by
  rw [List.length_mergeSort, List.length_map, Finset.length_toList]

/-- Beyond `C.card`, `sortedWeights a C k` vanishes. -/
lemma sortedWeights_eq_zero_of_le (a : ι → ℕ) (C : Finset ι) {k : ℕ} (hk : C.card ≤ k) :
    sortedWeights a C k = 0 := by
  rw [sortedWeights_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [length_sortedWeights_list]; exact hk

/-- `sortedWeights a C` is antitone on `ℕ`. -/
theorem sortedWeights_antitone (a : ι → ℕ) (C : Finset ι) : Antitone (sortedWeights a C) := by
  intro k₁ k₂ hk
  let L : List ℕ := (C.toList.map a).mergeSort (· ≥ ·)
  have hlen : L.length = C.card := length_sortedWeights_list a C
  by_cases h2 : k₂ < C.card
  · have h1 : k₁ < C.card := lt_of_le_of_lt hk h2
    have hle : L[k₂]'(hlen ▸ h2) ≤ L[k₁]'(hlen ▸ h1) :=
      List.sortedGE_mergeSort.getElem_ge_getElem_of_le hk
    simpa [sortedWeights_def, L, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlen ▸ h1), List.getElem?_eq_getElem (hlen ▸ h2)] using hle
  · rw [sortedWeights_eq_zero_of_le a C (not_lt.mp h2)]; exact Nat.zero_le _

/-- `sortedWeights a C` matches any nonincreasing bijection `c : Fin C.card ≃ C`. -/
theorem sortedWeights_eq_of_bij (a : ι → ℕ) (C : Finset ι) (c : Fin C.card ≃ C)
    (hc : Antitone (fun k ↦ a (c k))) (k : Fin C.card) : sortedWeights a C k = a (c k) := by
  classical
  let L₁ : List ℕ := (C.toList.map a).mergeSort (· ≥ ·)
  let L₂ : List ℕ := List.ofFn fun j : Fin C.card ↦ a (c j)
  have hpermC : (List.ofFn fun j : Fin C.card ↦ (c j : ι)).Perm C.toList := by
    refine List.perm_of_nodup_nodup_toFinset_eq
      (List.nodup_ofFn.mpr fun _ _ h ↦ c.injective (Subtype.ext h)) C.nodup_toList ?_
    ext x; simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_toList]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (c j).property, fun hx ↦ ⟨c.symm ⟨x, hx⟩, by simp⟩⟩
  have hperm : L₁.Perm L₂ := by
    rw [show L₂ = (List.ofFn fun j : Fin C.card ↦ (c j : ι)).map a by
      simp [L₂, Function.comp_def]]
    exact (List.mergeSort_perm _ _).trans (hpermC.symm.map a)
  have hEq : L₁ = L₂ := hperm.eq_of_pairwise' List.sortedGE_mergeSort.pairwise
    ((List.sortedGE_iff_pairwise.mp (List.sortedGE_iff_pairwise.mpr
      (List.pairwise_ofFn.mpr fun {_ _} hij ↦ hc hij.le))))
  have hk_len : (k : ℕ) < L₁.length := by rw [length_sortedWeights_list]; exact k.isLt
  rw [sortedWeights_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk_len, Option.getD_some]
  have hk_len₂ : (k : ℕ) < L₂.length := by simp [L₂]
  rw [show L₁[(k : ℕ)]'hk_len = L₂[(k : ℕ)]'hk_len₂ by simp [hEq]]; simp [L₂]

/-- There exists a bijection `c : Fin C.card ≃ C` ordering `C` by nonincreasing weight. -/
theorem exists_coverOrder (a : ι → ℕ) (C : Finset ι) :
    ∃ c : Fin C.card ≃ C, Antitone (fun k ↦ a (c k)) := by
  let L : List ι := C.toList.mergeSort (fun i j ↦ decide (a j ≤ a i))
  have hperm : L.Perm C.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr C.nodup_toList
  have hlt (k : Fin C.card) : k.val < L.length := by
    have : L.length = C.card := by rw [List.length_mergeSort, Finset.length_toList]
    omega
  let f : Fin C.card → C := fun k ↦
    ⟨L[k.val]'(hlt k), (hperm.mem_iff.trans Finset.mem_toList).mp (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Fin.ext (hnodup.getElem_inj_iff.mp (Subtype.ext_iff.mp h))
  refine ⟨Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩), fun k₁ k₂ hk ↦ ?_⟩
  have hpair : L.Pairwise (fun i j ↦ a j ≤ a i) :=
    (List.pairwise_mergeSort (le := fun i j ↦ decide (a j ≤ a i))
      (fun _ _ _ hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
      (fun i j ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (a j) (a i))
      C.toList).imp fun hij ↦ by simpa [decide_eq_true_eq] using hij
  rcases eq_or_lt_of_le hk with rfl | hlt'
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpair) k₁.val k₂.val (hlt k₁) (hlt k₂) hlt'

/-- Prefix sum $\mu_h = \sum_{k < h} a_{k+1}$ of the sorted cover weights. -/
noncomputable def prefixSum (a : ι → ℕ) (C : Finset ι) (h : ℕ) : ℕ :=
  ∑ k ∈ Finset.range h, sortedWeights a C k

lemma prefixSum_def (a : ι → ℕ) (C : Finset ι) (h : ℕ) :
    prefixSum a C h = ∑ k ∈ Finset.range h, sortedWeights a C k := by rfl

@[simp] lemma prefixSum_zero (a : ι → ℕ) (C : Finset ι) : prefixSum a C 0 = 0 := by
  rw [prefixSum_def, Finset.range_zero, Finset.sum_empty]

lemma prefixSum_succ (a : ι → ℕ) (C : Finset ι) (h : ℕ) :
    prefixSum a C (h + 1) = prefixSum a C h + sortedWeights a C h := by
  rw [prefixSum_def, Finset.sum_range_succ, prefixSum_def]

/-- `prefixSum a C` is monotone in `h`. -/
theorem prefixSum_mono (a : ι → ℕ) (C : Finset ι) : Monotone (prefixSum a C) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Summing all `C.card` sorted cover weights recovers `∑ j ∈ C, a j`. -/
theorem prefixSum_card_eq_sum (a : ι → ℕ) (C : Finset ι) :
    prefixSum a C C.card = ∑ j ∈ C, a j := by
  obtain ⟨c, hc⟩ := exists_coverOrder a C
  rw [prefixSum_def, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_congr rfl fun k _ ↦ sortedWeights_eq_of_bij a C c hc k]
  exact (Fintype.sum_equiv c _ (fun x ↦ a x) fun _ ↦ rfl).trans (Finset.sum_attach C a)

/-- Cover excess $\lambda = \mu_t - b = \sum_{j \in C} a_j - b$. -/
noncomputable def coverExcess (a : ι → ℕ) (b : ℕ) (C : Finset ι) : ℝ :=
  (prefixSum a C C.card : ℝ) - (b : ℝ)

lemma coverExcess_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    coverExcess a b C = (prefixSum a C C.card : ℝ) - (b : ℝ) := by rfl

/-- For any cover `C`, `0 < coverExcess a b C`. -/
theorem coverExcess_pos {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsCover a b C) :
    0 < coverExcess a b C := by
  rw [coverExcess_def, prefixSum_card_eq_sum]; linarith [(Nat.cast_lt (α := ℝ)).mpr hC]

/-- For a minimal cover `C`, `coverExcess a b C ≤ sortedWeights a C k` for `k < C.card`. -/
theorem coverExcess_le_sortedWeights [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {k : ℕ} (hk : k < C.card) :
    coverExcess a b C ≤ (sortedWeights a C k : ℝ) := by
  obtain ⟨c, hc⟩ := exists_coverOrder a C
  let kf : Fin C.card := ⟨k, hk⟩
  have herase := hC.erase_sum_le (c kf).property; have hsplit :=
      Finset.add_sum_erase C a (c kf).property
  rw [coverExcess_def, prefixSum_card_eq_sum, sortedWeights_eq_of_bij a C c hc kf]
  have hreal : ((∑ j ∈ C, a j : ℕ) : ℝ) ≤ (b : ℝ) + (a (c kf) : ℝ) := by
    exact_mod_cast (by omega : ∑ j ∈ C, a j ≤ b + a (c kf))
  linarith

private lemma sum_subset_le_prefixSum (a : ι → ℕ) (C : Finset ι) {T : Finset ι} (hTC : T ⊆ C) :
    ∑ j ∈ T, a j ≤ prefixSum a C T.card := by
  classical
  obtain ⟨c, hc⟩ := exists_coverOrder a C
  let I : Finset (Fin C.card) := Finset.univ.filter fun k ↦ (c k : ι) ∈ T
  have hI_bij : I.card = T.card := Finset.card_bij (fun k _ ↦ (c k : ι))
    (fun _ hk ↦ (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ c.injective (Subtype.ext h))
    fun j hj ↦ ⟨c.symm ⟨j, hTC hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩, by simp⟩
  have hsumT : ∑ j ∈ T, a j = ∑ k ∈ I, sortedWeights a C k :=
    ((Finset.sum_bij (fun k _ ↦ (c k : ι)) (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ c.injective (Subtype.ext h))
      (fun j hj ↦ ⟨c.symm ⟨j, hTC hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩,
        by simp⟩) fun _ _ ↦ rfl).symm).trans
      (Finset.sum_congr rfl fun k _ ↦ (sortedWeights_eq_of_bij a C c hc k).symm)
  rw [hsumT, ← hI_bij, prefixSum_def]
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  have hmono : ∀ m : Fin I.card, (m : ℕ) ≤ (e m : ℕ) := fun ⟨m, hm⟩ ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  rw [((Fintype.sum_equiv e.toEquiv _ (fun x ↦ sortedWeights a C x) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort I (fun k ↦ sortedWeights a C k))).symm, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun m _ ↦ sortedWeights_antitone a C (hmono m)

private lemma exists_subset_card_eq_sum_eq_sub_prefixSum (a : ι → ℕ) (C : Finset ι) {h : ℕ}
    (hh : h ≤ C.card) :
    ∃ S ⊆ C, S.card = C.card - h ∧ ∑ j ∈ S, a j = prefixSum a C C.card - prefixSum a C h := by
  classical
  obtain ⟨c, hc⟩ := exists_coverOrder a C
  let T : Finset ι := Finset.univ.image fun k : Fin h ↦ (c (Fin.castLE hh k) : ι)
  have hTC : T ⊆ C :=
      fun _ hj ↦ by rcases Finset.mem_image.mp hj with ⟨_, _, rfl⟩; exact (c _).property
  have hinj : Function.Injective fun k : Fin h ↦ (c (Fin.castLE hh k) : ι) := fun _ _ eq ↦
    Fin.castLE_injective hh (c.injective (Subtype.ext eq))
  have hTcard : T.card = h := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hTsum : ∑ j ∈ T, a j = prefixSum a C h := by
    rw [Finset.sum_image (fun _ _ _ _ eq ↦ hinj eq), prefixSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ (sortedWeights_eq_of_bij a C c hc _).symm
  refine ⟨C \ T, Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hTC, hTcard], ?_⟩
  have hsplit := Finset.sum_sdiff hTC (f := a); rw [prefixSum_card_eq_sum]; omega

private lemma balas_card_le_of_sum_le {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {h : ℕ} (hh : h ≤ C.card) {z : ℝ} (hz : (prefixSum a C h : ℝ) - coverExcess a b C < z)
    {S : Finset ι} (hSC : S ⊆ C) (hSsum : (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - z) :
    S.card ≤ C.card - h - 1 := by
  classical
  by_contra hlt
  have hdiff_le : (C \ S).card ≤ h := by rw [Finset.card_sdiff_of_subset hSC]; omega
  have hTsum :=
    (sum_subset_le_prefixSum a C Finset.sdiff_subset).trans (prefixSum_mono a C hdiff_le)
  have hsplit : ∑ j ∈ C \ S, a j + ∑ j ∈ S, a j = prefixSum a C C.card := by
    rw [Finset.sum_sdiff hSC, prefixSum_card_eq_sum]
  have h2 : (prefixSum a C C.card : ℝ) ≤
      ((∑ j ∈ S, a j + prefixSum a C h : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_sum] at h2; rw [coverExcess_def] at hz; linarith

/-- **Balas (1975) closed form (positive and zero regimes)**: for `h < C.card` and
`μ_h - λ < z ≤ μ_{h+1} - λ`, `liftingFn a b C z = h`. -/
theorem balas_liftingFn_eq_of_mem_Ioc {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {h : ℕ} (hh : h < C.card) {z : ℝ}
    (hz1 : (prefixSum a C h : ℝ) - coverExcess a b C < z)
    (hz2 : z ≤ (prefixSum a C (h + 1) : ℝ) - coverExcess a b C) :
    liftingFn a b C z = (h : ℝ) := by
  have hh1_le : h + 1 ≤ C.card := hh
  have hzb : z ≤ (b : ℝ) := by
    have hle' : (prefixSum a C (h + 1) : ℝ) ≤ (prefixSum a C C.card : ℝ) :=
      Nat.cast_le.mpr (prefixSum_mono a C hh1_le)
    rw [coverExcess_def] at hz2; linarith
  obtain ⟨S, hSC, hSsum, hScard⟩ :=
    exists_subset_sum_le_and_card_eq (a := a) (b := b) (C := C) hzb
  have hupper : maxCoverPack a b C z ≤ C.card - (h + 1) := by
    rw [← hScard]; have hle := balas_card_le_of_sum_le hh.le hz1 hSC hSsum; omega
  obtain ⟨S₀, hS₀C, hS₀card, hS₀sum⟩ := exists_subset_card_eq_sum_eq_sub_prefixSum a C hh1_le
  have hS₀sum_le : (∑ j ∈ S₀, (a j : ℝ)) ≤ (b : ℝ) - z := by
    have hnat : (∑ j ∈ S₀, (a j : ℝ)) =
        (prefixSum a C C.card : ℝ) - (prefixSum a C (h + 1) : ℝ) := by
      rw [← Nat.cast_sum, hS₀sum, Nat.cast_sub (prefixSum_mono a C hh1_le)]
    rw [hnat, coverExcess_def] at *; linarith
  have hpack : maxCoverPack a b C z = C.card - (h + 1) :=
    le_antisymm hupper (hS₀card ▸ card_le_maxCoverPack hS₀C hS₀sum_le)
  rw [liftingFn_def, hpack, Nat.cast_sub hh1_le, Nat.cast_add, Nat.cast_one]; ring

/-- **Balas (1975) closed form (zero regime)**: for a cover `C` and `0 ≤ z ≤ μ_1 - λ`,
`liftingFn a b C z = 0`. -/
theorem balas_liftingFn_eq_zero {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) : liftingFn a b C z = 0 := by
  have hz_gt : (prefixSum a C 0 : ℝ) - coverExcess a b C < z := by
    rw [prefixSum_zero, Nat.cast_zero, zero_sub]; linarith [coverExcess_pos hC]
  simpa using balas_liftingFn_eq_of_mem_Ioc hC.nonempty.card_pos hz_gt hz1

/-- **Balas (1975) exact-lifting facet theorem**: when `a j ≤ b` for all `j`, `C` is a minimal
cover, `α j = liftingFn a b C (a j)` for all `j ∉ C`, and the lifted inequality is valid on
`knapsackPoints a b`, its hyperplane face is a facet of `knapsackPolytope a b`. -/
theorem isFacet_cutHyperplaneFace_of_eq_liftingFn [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C)
    {α : ι → ℝ} (hα : ∀ j ∉ C, α j = liftingFn a b C (a j : ℝ))
    (hvalid : ∀ x ∈ knapsackPoints a b,
      ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, α j * x j ≤ (C.card : ℝ) - 1) :
    Convex.IsFacet (knapsackPolytope a b)
      (cutHyperplaneFace a b (liftedCutCoeffs C α) ((C.card : ℝ) - 1)) := by
  have hC2 : 2 ≤ C.card := hC.two_le_card fun j _ ↦ ha j
  have : Nonempty ι := ⟨hC.nonempty.choose⟩
  have hβ : 0 < (C.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C.card : ℝ) := Nat.cast_le.mpr hC2; linarith
  have hvalid' : ∀ x ∈ knapsackPoints a b,
      ∑ j, liftedCutCoeffs C α j * x j ≤ (C.card : ℝ) - 1 := fun x hx ↦ by
    rw [sum_liftedCutCoeffs_mul]; exact hvalid x hx
  rw [isFacet_cutHyperplaneFace_iff_forall_eq_zero ha hβ hvalid']; intro w hw
  have hind_dot (f : ι → ℝ) (S : Finset ι) :
      ∑ j : ι, f j * (if j ∈ S then (1 : ℝ) else 0) = ∑ j ∈ S, f j := by
    simp [mul_ite, Finset.sum_ite_mem]
  have hC_zero : ∀ i ∈ C, w i = 0 := by
    have herase_sum : ∀ i ∈ C, ∑ j ∈ C.erase i, w j = 0 := fun i hi ↦ by
      let x : ι → ℝ := fun j ↦ if j ∈ C.erase i then 1 else 0
      have hx_mem := (indicator_mem_knapsackPoints_iff a b (C.erase i)).mpr (hC.erase_sum_le hi)
      have hx_val : ∑ j, liftedCutCoeffs C α j * x j = (C.card : ℝ) - 1 := by
        dsimp only [x]; rw [hind_dot, Finset.sum_congr rfl fun j hj ↦
          liftedCutCoeffs_of_mem (Finset.erase_subset i C hj)]
        simp [Finset.card_erase_of_mem hi, Nat.cast_sub hC.nonempty.card_pos]
      rw [← hind_dot w (C.erase i)]; exact hw x ⟨hx_mem, hx_val⟩
    have hsum_eq (i : ι) (hi : i ∈ C) : w i = ∑ j ∈ C, w j := by
      have h := Finset.add_sum_erase C w hi; rw [herase_sum i hi, add_zero] at h; exact h
    have htot : ∑ i ∈ C, w i = (C.card : ℝ) * ∑ j ∈ C, w j :=
      (Finset.sum_congr rfl hsum_eq).trans (by simp [nsmul_eq_mul])
    have hsumC0 : ∑ j ∈ C, w j = 0 :=
      (mul_eq_zero.mp (by linarith : ((C.card : ℝ) - 1) * ∑ j ∈ C, w j = 0)).resolve_left hβ.ne'
    intro i hi; rw [hsum_eq i hi, hsumC0]
  ext j; by_cases hjC : j ∈ C
  · exact hC_zero j hjC
  · obtain ⟨S, hSC, _, hScard⟩ :=
      exists_subset_sum_le_and_card_eq (a := a) (b := b) (C := C) (Nat.cast_le.mpr (ha j))
    have hjS : j ∉ S := fun h ↦ hjC (hSC h)
    let x : ι → ℝ := fun k ↦ if k ∈ insert j S then 1 else 0
    have hx_mem : x ∈ knapsackPoints a b := by
      rw [indicator_mem_knapsackPoints_iff, Finset.sum_insert hjS]
      exact Nat.cast_le.mp (show ((a j + ∑ k ∈ S, a k : ℕ) : ℝ) ≤ (b : ℝ) by
        rw [Nat.cast_add, Nat.cast_sum]; linarith)
    have hx_val : ∑ k, liftedCutCoeffs C α k * x k = (C.card : ℝ) - 1 := by
      dsimp only [x]; rw [hind_dot, Finset.sum_insert hjS, liftedCutCoeffs_of_notMem hjC,
        hα j hjC, liftingFn_def, ← hScard,
        Finset.sum_congr rfl fun k hk ↦ liftedCutCoeffs_of_mem (hSC hk)]
      simp
    have hwx : ∑ k ∈ insert j S, w k = 0 := by
      rw [← hind_dot w (insert j S)]; exact hw x ⟨hx_mem, hx_val⟩
    rw [Finset.sum_insert hjS, Finset.sum_eq_zero fun k hk ↦ hC_zero k (hSC hk), add_zero] at hwx
    exact hwx

end BalasClosedForm

section Witnesses

private lemma minimalCover_fin4_of_erase {a : Fin 4 → ℕ} {b : ℕ} {C : Finset (Fin 4)}
    (h1 : b < ∑ j ∈ C, a j) (h2 : ∀ i : Fin 4, i ∈ C → ∑ j ∈ C.erase i, a j ≤ b) :
    IsMinimalCover a b C := ⟨h1, fun i hi ↦ h2 i hi⟩

/-- Concrete `Fin 4` separation witness comparing a minimal cover against a non-minimal cover:
for weights `a = ![6, 5, 5, 3]` and capacity `b = 10`, `C = {0, 1}` is a minimal cover whose cover
cut `x 0 + x 1 ≤ 1` holds on `knapsackPolytope a 10` and strictly separates `![1, 4/5, 0, 0]`,
whereas `C' = {0, 1, 3}` is a non-minimal cover whose cut `x 0 + x 1 + x 3 ≤ 2` is weaker. -/
theorem minimalCover_separation_witness_fin_four :
    let a : Fin 4 → ℕ := ![6, 5, 5, 3]
    let C : Finset (Fin 4) := {0, 1}
    let C' : Finset (Fin 4) := {0, 1, 3}
    let xFrac : Fin 4 → ℝ := ![1, 4 / 5, 0, 0]
    IsMinimalCover a 10 C ∧ IsCover a 10 C' ∧ ¬ IsMinimalCover a 10 C' ∧
      (∀ x ∈ knapsackPolytope a 10, ∑ j ∈ C, x j ≤ 1) ∧
      (∀ j, 0 ≤ xFrac j ∧ xFrac j ≤ 1) ∧ ∑ j : Fin 4, (a j : ℝ) * xFrac j ≤ 10 ∧
      1 < ∑ j ∈ C, xFrac j ∧ ∑ j ∈ C', xFrac j ≤ 2 ∧ xFrac ∉ knapsackPolytope a 10 := by
  intro a C C' xFrac
  have hC := minimalCover_fin4_of_erase (a := a) (b := 10) (C := C) (by decide)
    fun i hi ↦ by fin_cases i <;> revert hi <;> decide
  have hnot_min : ¬ IsMinimalCover a 10 C' := fun hmin ↦ by
    have herase := hmin.erase_sum_le (by decide : (3 : Fin 4) ∈ C')
    have hsum : ∑ j ∈ C'.erase 3, a j = 11 := by decide
    omega
  have hcut (x : Fin 4 → ℝ) (hx : x ∈ knapsackPolytope a 10) : ∑ j ∈ C, x j ≤ 1 := by
    simpa [show (C.card : ℝ) - 1 = 1 by norm_num [C]] using
      coverCut_valid_knapsackPolytope hC.isCover hx
  have hsep : 1 < ∑ j ∈ C, xFrac j := by
    rw [show ∑ j ∈ C, xFrac j = xFrac 0 + xFrac 1 by
      simp [C, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]]; norm_num [xFrac]
  have hweak : ∑ j ∈ C', xFrac j ≤ 2 := by
    rw [show ∑ j ∈ C', xFrac j = xFrac 0 + xFrac 1 + xFrac 3 by
      simp [C', Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), add_assoc]]
    norm_num [xFrac]
  exact ⟨hC, by rw [isCover_iff]; decide, hnot_min, hcut,
    fun j ↦ by fin_cases j <;> norm_num [xFrac],
    by rw [Fin.sum_univ_four]; norm_num [a, xFrac], hsep, hweak,
    fun hx ↦ not_lt_of_ge (hcut xFrac hx) hsep⟩

end Witnesses

end Optimization.KnapsackCover
