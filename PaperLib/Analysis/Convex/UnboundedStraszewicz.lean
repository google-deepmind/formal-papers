/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Straszewicz

/-!
# Unbounded Straszewicz Theorem, Cap Shrinking, and Milman Exposed Converse

Extensions of Straszewicz's theorem and Milman's partial converse to arbitrary closed convex
sets (not necessarily bounded) in finite-dimensional real normed spaces:
1. **Unbounded Straszewicz theorem**: every extreme point of a closed convex set `C` lies in the
   closure of the exposed points of `C`, proved by localizing to the compact convex slice
   `C ∩ Metric.closedBall x 1` and lifting exposed points from the open unit ball back to `C`.
2. **Exposed-point cap shrinking**: if `x` is uniquely exposed in a closed convex set `C` by
   `l : StrongDual ℝ E` (meaning `x ∈ l.toExposed C` and `l x ≤ l y → y = x` on `C`), then the
   half-space slices `{y ∈ C | l x - s < l y}` shrink into `Metric.ball x δ` as `s → 0⁺`.
3. **Unbounded Milman converse for exposed and extreme points**: for any set `T`, the exposed
   points of `closure (convexHull ℝ T)` lie in `closure T`; when `T` is closed, both the exposed
   points and the extreme points of `closure (convexHull ℝ T)` are contained in `T`.
4. **Examples and sharpness**: the unbounded parabola epigraph `{(x, y) ∈ ℝ² | x² ≤ y}` is
   closed, convex, unbounded, has `0` as an exposed and extreme point, and satisfies the
   unbounded Straszewicz inclusion; `Set.Ioo (0 : ℝ) 1` shows that `IsClosed T` is necessary in
   `Convex.exposedPoints_closure_convexHull_subset`; and `Set.Ici (0 : ℝ)` with the zero
   functional shows that unique exposure is necessary in
   `Convex.exists_cap_subset_ball_of_mem_toExposed`.

## Main declarations

* `Convex.extremePoints_subset_closure_exposedPoints_of_isClosed`,
  `Convex.mem_closure_exposedPoints_of_mem_extremePoints_of_isClosed`: Straszewicz's theorem for
  arbitrary closed convex sets in finite-dimensional real normed spaces.
* `Convex.exists_cap_subset_ball_of_mem_toExposed`: cap-shrinking lemma at a uniquely exposed
  point of a closed convex set.
* `Convex.exposedPoints_closure_convexHull_subset_closure`,
  `Convex.exposedPoints_closure_convexHull_subset`,
  `Convex.extremePoints_closure_convexHull_subset_closure_of_finiteDimensional`,
  `Convex.extremePoints_closure_convexHull_subset`: Milman's partial converse for exposed and
  extreme points of closed convex hulls in finite dimension.
* `Convex.parabolaEpigraph`, `Convex.parabolaEpigraph_def`, `Convex.mem_parabolaEpigraph_iff`,
  `Convex.isClosed_parabolaEpigraph`, `Convex.convex_parabolaEpigraph`,
  `Convex.not_isBounded_parabolaEpigraph`, `Convex.zero_mem_exposedPoints_parabolaEpigraph`,
  `Convex.zero_mem_extremePoints_parabolaEpigraph`,
  `Convex.extremePoints_parabolaEpigraph_subset_closure_exposedPoints`,
  `Convex.not_exposedPoints_closure_convexHull_Ioo_subset`,
  `Convex.not_exists_cap_subset_ball_Ici_zero`: examples and sharpness results.

## References

* Imre Bárány, Jeck Lim, *Balancing games on unbounded sets*, arXiv:2512.03273 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Set Metric

namespace Convex

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: an exposed point of `C ∩ Metric.closedBall x 1` lying in the open ball
`Metric.ball x 1` is an exposed point of `C` itself, exposed by the same functional. -/
private lemma mem_exposedPoints_of_mem_exposedPoints_inter_closedBall
    {C : Set E} (hC : Convex ℝ C) {x y : E}
    (hy : y ∈ (C ∩ Metric.closedBall x 1).exposedPoints ℝ) (hyball : dist y x < 1) :
    y ∈ C.exposedPoints ℝ := by
  obtain ⟨⟨hyC, _⟩, l, hl⟩ := hy
  refine ⟨hyC, l, fun z hzC ↦ ?_⟩
  let t : ℝ := min 1 ((1 - dist y x) / (dist z y + 1))
  have h1y : 0 < 1 - dist y x := sub_pos.mpr hyball
  have hzy1 : 0 < dist z y + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos h1y hzy1)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  let w : E := (1 - t) • y + t • z
  have hwC : w ∈ C := hC hyC hzC (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
  have hw_ball : w ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall]
    have hwx : w - x = (y - x) + t • (z - y) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have htri : dist w x ≤ dist y x + t * dist z y := by
      calc
        dist w x = ‖w - x‖ := dist_eq_norm w x
        _ = ‖(y - x) + t • (z - y)‖ := by rw [hwx]
        _ ≤ ‖y - x‖ + ‖t • (z - y)‖ := norm_add_le _ _
        _ = dist y x + t * dist z y := by
          rw [dist_eq_norm y x, norm_smul, Real.norm_of_nonneg ht_pos.le, dist_eq_norm z y]
    have ht_bound : t * dist z y ≤ 1 - dist y x := by
      have hdiv : t ≤ (1 - dist y x) / (dist z y + 1) := min_le_right _ _
      calc
        t * dist z y ≤ t * (dist z y + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_pos.le
        _ ≤ ((1 - dist y x) / (dist z y + 1)) * (dist z y + 1) :=
          mul_le_mul_of_nonneg_right hdiv hzy1.le
        _ = 1 - dist y x := div_mul_cancel₀ _ hzy1.ne'
    linarith
  have hwB : w ∈ C ∩ Metric.closedBall x 1 := ⟨hwC, hw_ball⟩
  have hlw : l w = l y + t * (l z - l y) := by
    dsimp only [w]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨hw_le, hw_eq⟩ := hl w hwB
  have hle : l z ≤ l y := by
    have hmul : t * (l z - l y) ≤ 0 := by linarith
    have hsub : l z - l y ≤ 0 := nonpos_of_mul_nonpos_right hmul ht_pos
    linarith
  refine ⟨hle, fun hge ↦ ?_⟩
  have hweq : w = y := hw_eq (by rw [hlw]; nlinarith)
  have hsmul0 : t • (z - y) = 0 := by
    have : w - y = t • (z - y) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [← this, hweq, sub_self]
  rcases smul_eq_zero.mp hsmul0 with ht0 | hzy0
  · exact (ht_pos.ne' ht0).elim
  · exact sub_eq_zero.mp hzy0

/-- **Unbounded Straszewicz theorem**: in a finite-dimensional real normed space, every extreme
point of a closed convex set lies in the closure of its exposed points. -/
theorem extremePoints_subset_closure_exposedPoints_of_isClosed [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) :
    C.extremePoints ℝ ⊆ closure (C.exposedPoints ℝ) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let B : Set E := C ∩ Metric.closedBall x 1
  have hB : Convex ℝ B := hC.inter (convex_closedBall x 1)
  have hBc : IsCompact B := (isCompact_closedBall x 1).inter_left hCc
  have hxB : x ∈ B.extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_left
      ⟨⟨hx.1, Metric.mem_closedBall_self zero_le_one⟩, hx⟩
  have hxcl : x ∈ closure (B.exposedPoints ℝ) :=
    hB.extremePoints_subset_closure_exposedPoints hBc hxB
  obtain ⟨y, hyB, hdist⟩ := Metric.mem_closure_iff.mp hxcl (min ε 1) (lt_min hε zero_lt_one)
  have hyball : dist y x < 1 := by
    rw [dist_comm]
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  exact ⟨y, mem_exposedPoints_of_mem_exposedPoints_inter_closedBall hC hyB hyball,
    lt_of_lt_of_le hdist (min_le_left _ _)⟩

/-- Element-wise form of Straszewicz's theorem for closed convex sets in finite dimension: any
extreme point of a closed convex set lies in the closure of its exposed points. -/
theorem mem_closure_exposedPoints_of_mem_extremePoints_of_isClosed [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C) {x : E} (hx : x ∈ C.extremePoints ℝ) :
    x ∈ closure (C.exposedPoints ℝ) :=
  hC.extremePoints_subset_closure_exposedPoints_of_isClosed hCc hx

/-- Helper: moving from `x ∈ C` along the segment to `y ∈ C` with `δ ≤ dist y x` produces a point
on `Metric.sphere x δ ∩ C`. -/
private lemma exists_sphere_inter_of_le_dist {C : Set E} (hC : Convex ℝ C)
    {x y : E} (hxC : x ∈ C) (hyC : y ∈ C) {δ : ℝ} (hδ : 0 < δ) (hdy : δ ≤ dist y x) :
    let t : ℝ := δ / dist y x
    let w : E := (1 - t) • x + t • y
    0 < t ∧ t ≤ 1 ∧ w ∈ Metric.sphere x δ ∩ C := by
  intro t w
  have hdy_pos : 0 < dist y x := lt_of_lt_of_le hδ hdy
  have ht_pos : 0 < t := div_pos hδ hdy_pos
  have ht_le1 : t ≤ 1 := (div_le_one hdy_pos).mpr hdy
  have hwC : w ∈ C := hC hxC hyC (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
  have hwx : w - x = t • (y - x) := by
    dsimp only [w]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdist : dist w x = δ := by
    rw [dist_eq_norm, hwx, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
    exact div_mul_cancel₀ δ hdy_pos.ne'
  exact ⟨ht_pos, ht_le1, Metric.mem_sphere.mpr hdist, hwC⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **Cap-shrinking lemma at a uniquely exposed point**: if `C` is closed and convex in a
finite-dimensional real normed space and `l : StrongDual ℝ E` uniquely exposes `x` in `C`
(`x ∈ l.toExposed C` and `∀ y ∈ C, l x ≤ l y → y = x`), then for every `δ > 0` there exists
`s > 0` such that the slice `{y ∈ C | l x - s < l y}` is contained in `Metric.ball x δ`. -/
theorem exists_cap_subset_ball_of_mem_toExposed
    {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    {l : StrongDual ℝ E} {x : E} (hx : x ∈ l.toExposed C)
    (huniq : ∀ y ∈ C, l x ≤ l y → y = x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s > 0, ∀ y ∈ C, l x - s < l y → dist y x < δ := by
  let S : Set E := Metric.sphere x δ ∩ C
  by_cases hS : S.Nonempty
  · have hS_comp : IsCompact S := (isCompact_sphere x δ).inter_right hCc
    obtain ⟨z₀, hz₀S, hz₀_max⟩ := hS_comp.exists_isMaxOn hS l.continuous.continuousOn
    have hz₀C : z₀ ∈ C := hz₀S.2
    have hlt : l z₀ < l x := by
      refine lt_of_le_of_ne (hx.2 z₀ hz₀C) fun heq ↦ ?_
      have hzx : z₀ = x := huniq z₀ hz₀C heq.ge
      have hdist : dist z₀ x = δ := Metric.mem_sphere.mp hz₀S.1
      rw [hzx, dist_self] at hdist
      exact hδ.ne hdist
    refine ⟨l x - l z₀, sub_pos.mpr hlt, fun y hyC hly ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨ht_pos, ht_le1, hwS⟩ := exists_sphere_inter_of_le_dist hC hx.1 hyC hδ hnot
    set t : ℝ := δ / dist y x
    set w : E := (1 - t) • x + t • y
    have hlw_le : l w ≤ l z₀ := hz₀_max hwS
    have hlw_eq : l w = (1 - t) * l x + t * l y := by
      dsimp only [w]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : (1 - t) * l z₀ ≤ (1 - t) * l x :=
      mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr ht_le1)
    have h2 : t * l z₀ < t * l y := mul_lt_mul_of_pos_left (by linarith) ht_pos
    linarith
  · refine ⟨1, zero_lt_one, fun y hyC _ ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨-, -, hwS⟩ := exists_sphere_inter_of_le_dist hC hx.1 hyC hδ hnot
    exact hS ⟨_, hwS⟩

/-- **Unbounded Milman converse for exposed points**: in a finite-dimensional real normed space,
every exposed point of `closure (convexHull ℝ T)` lies in `closure T`. -/
theorem exposedPoints_closure_convexHull_subset_closure (T : Set E) :
    (closure (convexHull ℝ T)).exposedPoints ℝ ⊆ closure T := by
  intro x hx
  obtain ⟨hxC, l, hl⟩ := (exposed_point_def).mp hx
  let C : Set E := closure (convexHull ℝ T)
  have hC : Convex ℝ C := (convex_convexHull ℝ T).closure
  have hCc : IsClosed C := isClosed_closure
  have hx_exp : x ∈ l.toExposed C := ⟨hxC, fun y hy ↦ (hl y hy).1⟩
  have huniq : ∀ y ∈ C, l x ≤ l y → y = x := fun y hy ↦ (hl y hy).2
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨s, hs, hcap⟩ := exists_cap_subset_ball_of_mem_toExposed hC hCc hx_exp huniq hδ
  have hopen : IsOpen {y : E | l x - s < l y} := isOpen_lt continuous_const l.continuous
  have hxmem : x ∈ {y : E | l x - s < l y} := by
    rw [Set.mem_ofPred_eq]
    linarith
  obtain ⟨z, hz_lt, hz_conv⟩ := mem_closure_iff.mp hxC {y : E | l x - s < l y} hopen hxmem
  have htex : ∃ t ∈ T, l x - s < l t := by
    by_contra hnot
    push Not at hnot
    have hH_conv : Convex ℝ {y : E | l y ≤ l x - s} :=
      (convex_Iic (l x - s)).linear_preimage l.toLinearMap
    have hsub : convexHull ℝ T ⊆ {y : E | l y ≤ l x - s} := convexHull_min hnot hH_conv
    have hle : l z ≤ l x - s := hsub hz_conv
    have hgt : l x - s < l z := hz_lt
    linarith
  obtain ⟨t, htT, hlt⟩ := htex
  have htC : t ∈ C := subset_closure (subset_convexHull ℝ T htT)
  exact ⟨t, htT, by rw [dist_comm]; exact hcap t htC hlt⟩

/-- **Unbounded Milman converse for exposed points (closed target)**: in a finite-dimensional real
normed space, if `T` is closed, then every exposed point of `closure (convexHull ℝ T)` lies in
`T`. -/
theorem exposedPoints_closure_convexHull_subset {T : Set E} (hT : IsClosed T) :
    (closure (convexHull ℝ T)).exposedPoints ℝ ⊆ T := by
  simpa [hT.closure_eq] using exposedPoints_closure_convexHull_subset_closure T

/-- In a finite-dimensional real normed space, every extreme point of `closure (convexHull ℝ T)`
lies in `closure T`. -/
theorem extremePoints_closure_convexHull_subset_closure_of_finiteDimensional (T : Set E) :
    (closure (convexHull ℝ T)).extremePoints ℝ ⊆ closure T := by
  have h1 : (closure (convexHull ℝ T)).extremePoints ℝ ⊆
      closure ((closure (convexHull ℝ T)).exposedPoints ℝ) :=
    (convex_convexHull ℝ T).closure.extremePoints_subset_closure_exposedPoints_of_isClosed
      isClosed_closure
  have h2 : closure ((closure (convexHull ℝ T)).exposedPoints ℝ) ⊆ closure T :=
    closure_minimal (exposedPoints_closure_convexHull_subset_closure T) isClosed_closure
  exact h1.trans h2

/-- **Unbounded Milman converse for extreme points**: in a finite-dimensional real normed space, if
`T` is closed, then every extreme point of `closure (convexHull ℝ T)` lies in `T`. -/
theorem extremePoints_closure_convexHull_subset {T : Set E} (hT : IsClosed T) :
    (closure (convexHull ℝ T)).extremePoints ℝ ⊆ T := by
  simpa [hT.closure_eq] using
    extremePoints_closure_convexHull_subset_closure_of_finiteDimensional T

end FiniteDimensional

end NormedSpace

section Examples

/-- The epigraph of `x ↦ x ^ 2` in `ℝ²`: an unbounded closed convex set with exposed extreme
point `0`. -/
@[expose] def parabolaEpigraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0) ^ 2 ≤ p 1}

theorem parabolaEpigraph_def :
    parabolaEpigraph = {p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 ≤ p 1} :=
  rfl

@[simp, grind =]
theorem mem_parabolaEpigraph_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ parabolaEpigraph ↔ (p 0) ^ 2 ≤ p 1 :=
  Iff.rfl

/-- `Convex.parabolaEpigraph` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_parabolaEpigraph : IsClosed parabolaEpigraph := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact isClosed_le h0 h1

/-- `Convex.parabolaEpigraph` is convex. -/
theorem convex_parabolaEpigraph : Convex ℝ parabolaEpigraph := by
  intro p hp q hq a b ha hb hab
  rw [mem_parabolaEpigraph_iff] at hp hq ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid : a * (p 0) ^ 2 + b * (q 0) ^ 2 - (a * p 0 + b * q 0) ^ 2 =
      a * b * (p 0 - q 0) ^ 2 := by
    calc
      a * (p 0) ^ 2 + b * (q 0) ^ 2 - (a * p 0 + b * q 0) ^ 2
        = a * (a + b) * (p 0) ^ 2 + b * (a + b) * (q 0) ^ 2 - (a * p 0 + b * q 0) ^ 2 := by
            rw [hab, mul_one, mul_one]
      _ = a * b * (p 0 - q 0) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (p 0 - q 0) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  nlinarith

/-- `Convex.parabolaEpigraph` is unbounded. -/
theorem not_isBounded_parabolaEpigraph : ¬ Bornology.IsBounded parabolaEpigraph := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let r : ℝ := max R 0 + 1
  let p : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 1 r
  have hp0 : p 0 = 0 :=
    PiLp.single_eq_of_ne (p := 2) (β := fun _ : Fin 2 ↦ ℝ) (by decide : (0 : Fin 2) ≠ 1) r
  have hp1 : p 1 = r := PiLp.single_eq_same (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1 r
  have hp_mem : p ∈ parabolaEpigraph := by
    rw [mem_parabolaEpigraph_iff, hp0, hp1]
    have hr : 0 ≤ r := by dsimp only [r]; linarith [le_max_right R 0]
    simpa using hr
  have hnorm : ‖p‖ ≤ R := by
    have hball : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := hR hp_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at hball
  have hr_le : r ≤ R := by
    have hle : ‖p 1‖ ≤ ‖p‖ := PiLp.norm_apply_le p 1
    rw [hp1, Real.norm_of_nonneg (by dsimp only [r]; linarith [le_max_right R 0])] at hle
    exact hle.trans hnorm
  dsimp only [r] at hr_le
  linarith [le_max_left R 0]

/-- The origin `0` is an exposed point of `Convex.parabolaEpigraph`. -/
theorem zero_mem_exposedPoints_parabolaEpigraph :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaEpigraph.exposedPoints ℝ := by
  refine ⟨by rw [mem_parabolaEpigraph_iff]; simp, -(EuclideanSpace.proj (ι := Fin 2) 1), ?_⟩
  intro p hp
  rw [mem_parabolaEpigraph_iff] at hp
  simp only [neg_apply, map_zero]
  have hp1_nonneg : 0 ≤ p 1 := (sq_nonneg (p 0)).trans hp
  refine ⟨neg_nonpos.mpr hp1_nonneg, fun hge ↦ ?_⟩
  have hp1_le : p 1 ≤ 0 := neg_nonneg.mp hge
  have hp1_eq : p 1 = 0 := le_antisymm hp1_le hp1_nonneg
  have hp0_eq : p 0 = 0 := by
    have hsq : (p 0) ^ 2 ≤ 0 := hp1_eq ▸ hp
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (p 0)))
  ext i
  fin_cases i
  · simpa using hp0_eq
  · simpa using hp1_eq

/-- The origin `0` is an extreme point of `Convex.parabolaEpigraph`. -/
theorem zero_mem_extremePoints_parabolaEpigraph :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaEpigraph.extremePoints ℝ :=
  exposedPoints_subset_extremePoints zero_mem_exposedPoints_parabolaEpigraph

/-- `Convex.parabolaEpigraph` satisfies the unbounded Straszewicz inclusion. -/
theorem extremePoints_parabolaEpigraph_subset_closure_exposedPoints :
    parabolaEpigraph.extremePoints ℝ ⊆ closure (parabolaEpigraph.exposedPoints ℝ) :=
  convex_parabolaEpigraph.extremePoints_subset_closure_exposedPoints_of_isClosed
    isClosed_parabolaEpigraph

/-- Sharpness of `IsClosed T` in `Convex.exposedPoints_closure_convexHull_subset`: for
`T = Set.Ioo (0 : ℝ) 1`, `1` is an exposed point of `closure (convexHull ℝ T)` outside `T`. -/
theorem not_exposedPoints_closure_convexHull_Ioo_subset :
    1 ∈ (closure (convexHull ℝ (Set.Ioo (0 : ℝ) 1))).exposedPoints ℝ ∧
      (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (closure (convexHull ℝ (Set.Ioo (0 : ℝ) 1))).exposedPoints ℝ ⊆ Set.Ioo (0 : ℝ) 1 := by
  have hcl : closure (convexHull ℝ (Set.Ioo (0 : ℝ) 1)) = Set.Icc (0 : ℝ) 1 := by
    rw [(convex_Ioo (0 : ℝ) 1).convexHull_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hexp : (1 : ℝ) ∈ (closure (convexHull ℝ (Set.Ioo (0 : ℝ) 1))).exposedPoints ℝ := by
    rw [hcl]
    refine ⟨⟨zero_le_one, le_rfl⟩, ContinuousLinearMap.id ℝ ℝ, fun y hy ↦ ?_⟩
    exact ⟨hy.2, fun hge ↦ le_antisymm hy.2 hge⟩
  have hnot : (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by simp
  exact ⟨hexp, hnot, fun hsub ↦ hnot (hsub hexp)⟩

/-- Sharpness of unique exposure in `Convex.exists_cap_subset_ball_of_mem_toExposed`: for
`C = Set.Ici (0 : ℝ)` and `l = 0`, `0 ∈ l.toExposed C` holds, yet no open slice
`{y ∈ C | l 0 - s < l y}` is contained in `Metric.ball 0 1`. -/
theorem not_exists_cap_subset_ball_Ici_zero :
    (0 : ℝ) ∈ (0 : StrongDual ℝ ℝ).toExposed (Set.Ici (0 : ℝ)) ∧
      ¬ ∃ s > 0, ∀ y ∈ Set.Ici (0 : ℝ),
        (0 : StrongDual ℝ ℝ) 0 - s < (0 : StrongDual ℝ ℝ) y → dist y 0 < 1 := by
  refine ⟨⟨le_rfl, fun _ _ ↦ le_rfl⟩, ?_⟩
  rintro ⟨s, hs, h⟩
  have hlt : dist (2 : ℝ) 0 < 1 := h 2 (by norm_num) (by simpa using hs)
  norm_num at hlt

end Examples

end Convex
