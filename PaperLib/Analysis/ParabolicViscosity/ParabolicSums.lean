/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.EllipticSums

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Order

/-!
# Multi-Time One-Sided Parabolic Theorem on Sums

Pure-proof under standard Lean axioms of the multi-time one-sided parabolic theorem on sums by
space-time lifting and
reduction to `TauCeti.PDE.crandallIshii_elliptic_of_quad_bound`:

1. **Space-time packing & spatial matrix lifting**: identifies
   `EuclideanSpace ℝ β × ℝ` with `EuclideanSpace ℝ (Option β)` via `spaceTimePack`,
   `spaceTimeSpatial`, and `spaceTimeTime`; lifts spatial block matrices via `liftSpatialMatrix`
   and projects space-time matrices to their spatial block via `projSpatialMatrix`, preserving
   symmetry, squares, quadratic forms, and Euclidean operator norms (`l2_opNorm_liftSpatialMatrix`).
2. **Parabolic theorem on sums**: proves `parabolic_theorem_on_sums` for locally compact spatial
   domains `Ω i` and intervals `I i` (`Set.OrdConnected`), together with compact, closed, open,
   and dual subjet specializations (`parabolic_theorem_on_sums_of_isCompact`,
   `parabolic_theorem_on_sums_of_isClosed`, `parabolic_theorem_on_sums_of_isOpen`,
   `parabolic_theorem_on_sums_subjet`).
3. **Non-vacuity witness**: `parabolic_theorem_on_sums_witness` on `Fin 2`.

## Main declarations

* `TauCeti.PDE.spaceTimePack`, `TauCeti.PDE.spaceTimeSpatial`, `TauCeti.PDE.spaceTimeTime`,
  `TauCeti.PDE.liftSpatialMatrix`, `TauCeti.PDE.projSpatialMatrix`,
  `TauCeti.PDE.l2_opNorm_liftSpatialMatrix`.
* `TauCeti.PDE.parabolic_theorem_on_sums`, `TauCeti.PDE.parabolic_theorem_on_sums_of_isCompact`,
  `TauCeti.PDE.parabolic_theorem_on_sums_of_isClosed`,
  `TauCeti.PDE.parabolic_theorem_on_sums_of_isOpen`,
  `TauCeti.PDE.parabolic_theorem_on_sums_subjet`,
  `TauCeti.PDE.parabolic_theorem_on_sums_witness`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped RealInnerProductSpace Topology MatrixOrder Matrix.Norms.L2Operator

section SemijetCompat

theorem mem_parabolicSuperjet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {t₀ a : κ → ℝ} {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet Ω S u x₀ t₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
          ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
            u x t ≤ u x₀ t₀ + (∑ i, a i * (t i - t₀ i)) + ⟪p, x - x₀⟫ +
              (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) +
              ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2) :=
  Iff.rfl

/-- Multi-time parabolic subjet `P^{2,-}_{Ω, S} u(x₀, t₀)` defined by negation symmetry. -/
def parabolicSubjet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet Ω S (fun x t ↦ -u x t) x₀ t₀}

theorem mem_parabolicSubjet_iff_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {t₀ a : κ → ℝ} {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet Ω S u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjet Ω S (fun x t ↦ -u x t) x₀ t₀ :=
  Iff.rfl

theorem parabolicSuperjet1_congr_nhds {ι : Type*} [Fintype ι]
    {Ω Ω' : Set (EuclideanSpace ℝ ι)} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ : EuclideanSpace ℝ ι} {t₀ r : ℝ} (hr : 0 < r)
    (hΩ : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r)
    (hI : I ∩ {t | t ≤ t₀ ∧ t₀ - t < r} = I' ∩ {t | t ≤ t₀ ∧ t₀ - t < r}) :
    parabolicSuperjet1 Ω I u x₀ t₀ = parabolicSuperjet1 Ω' I' u x₀ t₀ := by
  suffices hsub : ∀ {A B : Set (EuclideanSpace ℝ ι)} {J J' : Set ℝ},
      A ∩ Metric.ball x₀ r = B ∩ Metric.ball x₀ r →
      J ∩ {t | t ≤ t₀ ∧ t₀ - t < r} = J' ∩ {t | t ≤ t₀ ∧ t₀ - t < r} →
      parabolicSuperjet1 A J u x₀ t₀ ⊆ parabolicSuperjet1 B J' u x₀ t₀ from
    Subset.antisymm (hsub hΩ hI) (hsub hΩ.symm hI.symm)
  intro A B J J' hAB hJJ' ⟨a, p, X⟩ h
  rw [mem_parabolicSuperjet1_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := h.2 ε hε
  refine ⟨min δ r, lt_min hδ hr, fun x hxB t htJ' htle hx_norm ht_diff ↦ ?_⟩
  have hxA : x ∈ A := by
    have hx_ball : x ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hx_norm (min_le_right δ r)
    have hx_inter : x ∈ A ∩ Metric.ball x₀ r := by rw [hAB]; exact ⟨hxB, hx_ball⟩
    exact hx_inter.1
  have htJ : t ∈ J := by
    have ht_set : t ∈ {s | s ≤ t₀ ∧ t₀ - s < r} := ⟨htle, lt_of_lt_of_le ht_diff (min_le_right δ r)⟩
    have ht_inter : t ∈ J ∩ {s | s ≤ t₀ ∧ t₀ - s < r} := by rw [hJJ']; exact ⟨htJ', ht_set⟩
    exact ht_inter.1
  exact hbound x hxA t htJ htle (lt_of_lt_of_le hx_norm (min_le_left δ r))
    (lt_of_lt_of_le ht_diff (min_le_left δ r))

theorem mem_parabolicSuperjet1Closure_of_tendsto {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ} {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {tSeq : ℕ → ℝ}
    {aSeq : ℕ → ℝ} {pSeq : ℕ → EuclideanSpace ℝ ι} {XSeq : ℕ → Matrix ι ι ℝ}
    (htle : ∀ k, tSeq k ≤ t₀)
    (hjet : ∀ k, (aSeq k, pSeq k, XSeq k) ∈ parabolicSuperjet1Closure Ω I u (xSeq k) (tSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (ht : Tendsto tSeq atTop (𝓝 t₀))
    (hu : Tendsto (fun k ↦ u (xSeq k) (tSeq k)) atTop (𝓝 (u x₀ t₀)))
    (ha : Tendsto aSeq atTop (𝓝 a)) (hp : Tendsto pSeq atTop (𝓝 p))
    (hX : Tendsto XSeq atTop (𝓝 X)) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ := by
  rw [mem_parabolicSuperjet1Closure_iff]
  have hXsymm : X.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    have hXij : Tendsto (fun k ↦ XSeq k i j) atTop (𝓝 (X i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) i)) j
    have hXji : Tendsto (fun k ↦ XSeq k j i) atTop (𝓝 (X j i)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) j)) i
    have heq : (fun k ↦ XSeq k j i) = fun k ↦ XSeq k i j :=
      funext fun k ↦ congr_fun (congr_fun (mem_parabolicSuperjet1Closure_iff.mp (hjet k)).1 i) j
    exact tendsto_nhds_unique (heq ▸ hXji) hXij
  have hchoice : ∀ k : ℕ, ∃ (y : EuclideanSpace ℝ ι) (s : ℝ) (b : ℝ)
      (q : EuclideanSpace ℝ ι) (Y : Matrix ι ι ℝ),
      y ∈ Ω ∧ s ∈ I ∧ s ≤ tSeq k ∧ (b, q, Y) ∈ parabolicSuperjet1 Ω I u y s ∧
      ‖y - xSeq k‖ < 1 / ((k : ℝ) + 1) ∧
      |s - tSeq k| < 1 / ((k : ℝ) + 1) ∧
      |u y s - u (xSeq k) (tSeq k)| < 1 / ((k : ℝ) + 1) ∧
      |b - aSeq k| < 1 / ((k : ℝ) + 1) ∧
      ‖q - pSeq k‖ < 1 / ((k : ℝ) + 1) ∧
      ∀ i j, |Y i j - XSeq k i j| < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, x_k, t_k, a_k, p_k, X_k, hxΩ_k, htI_k, htle_k, hjet_k, hx_k, ht_k, hu_k,
        ha_k, hp_k, hX_k⟩ := mem_parabolicSuperjet1Closure_iff.mp (hjet k)
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have ev1 : ∀ᶠ m in atTop, ‖x_k m - xSeq k‖ < 1 / ((k : ℝ) + 1) := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hx_k) _ hεk
    have ev2 : ∀ᶠ m in atTop, |t_k m - tSeq k| < 1 / ((k : ℝ) + 1) := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp ht_k) _ hεk
    have ev3 : ∀ᶠ m in atTop, |u (x_k m) (t_k m) - u (xSeq k) (tSeq k)| < 1 / ((k : ℝ) + 1) := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hu_k) _ hεk
    have ev4 : ∀ᶠ m in atTop, |a_k m - aSeq k| < 1 / ((k : ℝ) + 1) := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp ha_k) _ hεk
    have ev5 : ∀ᶠ m in atTop, ‖p_k m - pSeq k‖ < 1 / ((k : ℝ) + 1) := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hp_k) _ hεk
    have ev6 : ∀ᶠ m in atTop, ∀ i j, |X_k m i j - XSeq k i j| < 1 / ((k : ℝ) + 1) :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
        simpa only [Real.dist_eq] using
          (Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX_k) i)) j)) _ hεk
    obtain ⟨m, hm1, hm2, hm3, hm4, hm5, hm6⟩ :=
      (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))).exists
    exact ⟨x_k m, t_k m, a_k m, p_k m, X_k m, hxΩ_k m, htI_k m, htle_k m, hjet_k m,
      hm1, hm2, hm3, hm4, hm5, hm6⟩
  choose y s b q Y hyΩ hsI hsle hqY hy_dist hs_dist hu_dist hb_dist hq_dist hY_dist using hchoice
  have hy : Tendsto y atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := Metric.tendsto_nhds.mp hx (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (y k) (xSeq k) < 1 / ((k : ℝ) + 1) := by rw [dist_eq_norm]; exact hy_dist k
    linarith [dist_triangle (y k) (xSeq k) x₀]
  have hs : Tendsto s atTop (𝓝 t₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (s k) (tSeq k) < 1 / ((k : ℝ) + 1) := by rw [Real.dist_eq]; exact hs_dist k
    linarith [dist_triangle (s k) (tSeq k) t₀]
  have huy : Tendsto (fun k ↦ u (y k) (s k)) atTop (𝓝 (u x₀ t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := Metric.tendsto_nhds.mp hu (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (u (y k) (s k)) (u (xSeq k) (tSeq k)) < 1 / ((k : ℝ) + 1) := by
      rw [Real.dist_eq]; exact hu_dist k
    linarith [dist_triangle (u (y k) (s k)) (u (xSeq k) (tSeq k)) (u x₀ t₀)]
  have hb : Tendsto b atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (b k) (aSeq k) < 1 / ((k : ℝ) + 1) := by rw [Real.dist_eq]; exact hb_dist k
    linarith [dist_triangle (b k) (aSeq k) a]
  have hq : Tendsto q atTop (𝓝 p) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := Metric.tendsto_nhds.mp hp (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (q k) (pSeq k) < 1 / ((k : ℝ) + 1) := by rw [dist_eq_norm]; exact hq_dist k
    linarith [dist_triangle (q k) (pSeq k) p]
  have hY : Tendsto Y atTop (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    have hK' := Metric.tendsto_nhds.mp
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hX) i)) j) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K, hK'] with k hk hk'
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl)) hK
    have h1 : dist (Y k i j) (XSeq k i j) < 1 / ((k : ℝ) + 1) := by
      rw [Real.dist_eq]; exact hY_dist k i j
    linarith [dist_triangle (Y k i j) (XSeq k i j) (X i j)]
  exact ⟨hXsymm, y, s, b, q, Y, hyΩ, hsI, fun k ↦ (hsle k).trans (htle k), hqY, hy, hs, huy, hb,
    hq, hY⟩

end SemijetCompat

/-! ### Part 1: Space-Time Euclidean Packing and Spatial Matrix Lifting -/

section SpaceTimePacking

variable {β : Type*}

/-- Pack a spatial vector `x : EuclideanSpace ℝ β` and a scalar time `t : ℝ` into
`EuclideanSpace ℝ (Option β)`, placing `t` at `none` and `x j` at `some j`. -/
def spaceTimePack (x : EuclideanSpace ℝ β) (t : ℝ) : EuclideanSpace ℝ (Option β) :=
  WithLp.toLp 2 fun o ↦ match o with
    | none => t
    | some j => x j

/-- Definitional unfolding of `TauCeti.PDE.spaceTimePack`. -/
theorem spaceTimePack_def (x : EuclideanSpace ℝ β) (t : ℝ) :
    spaceTimePack x t = WithLp.toLp 2 fun o ↦ match o with
      | none => t
      | some j => x j := (rfl)

/-- Extract the spatial component `EuclideanSpace ℝ β` of `z : EuclideanSpace ℝ (Option β)`. -/
def spaceTimeSpatial (z : EuclideanSpace ℝ (Option β)) : EuclideanSpace ℝ β :=
  WithLp.toLp 2 fun j ↦ z (some j)

/-- Definitional unfolding of `TauCeti.PDE.spaceTimeSpatial`. -/
theorem spaceTimeSpatial_def (z : EuclideanSpace ℝ (Option β)) :
    spaceTimeSpatial z = WithLp.toLp 2 fun j ↦ z (some j) := (rfl)

/-- Extract the scalar time component of `z : EuclideanSpace ℝ (Option β)`. -/
def spaceTimeTime (z : EuclideanSpace ℝ (Option β)) : ℝ := z none

/-- Definitional unfolding of `TauCeti.PDE.spaceTimeTime`. -/
theorem spaceTimeTime_def (z : EuclideanSpace ℝ (Option β)) :
    spaceTimeTime z = z none := (rfl)

@[simp, grind =] theorem spaceTimePack_apply_none (x : EuclideanSpace ℝ β) (t : ℝ) :
    spaceTimePack x t none = t := (rfl)

@[simp, grind =] theorem spaceTimePack_apply_some (x : EuclideanSpace ℝ β) (t : ℝ) (j : β) :
    spaceTimePack x t (some j) = x j := (rfl)

@[simp, grind =] theorem spaceTimeSpatial_apply (z : EuclideanSpace ℝ (Option β)) (j : β) :
    spaceTimeSpatial z j = z (some j) := (rfl)

@[simp, grind =] theorem spaceTimeSpatial_spaceTimePack (x : EuclideanSpace ℝ β) (t : ℝ) :
    spaceTimeSpatial (spaceTimePack x t) = x := by ext j; rfl

@[simp, grind =] theorem spaceTimeTime_spaceTimePack (x : EuclideanSpace ℝ β) (t : ℝ) :
    spaceTimeTime (spaceTimePack x t) = t := (rfl)

@[simp, grind =] theorem spaceTimePack_spatial_time (z : EuclideanSpace ℝ (Option β)) :
    spaceTimePack (spaceTimeSpatial z) (spaceTimeTime z) = z := by
  ext o; cases o <;> rfl

@[simp] theorem spaceTimePack_zero :
    spaceTimePack (0 : EuclideanSpace ℝ β) (0 : ℝ) = 0 := by
  ext o; cases o <;> rfl

@[simp] theorem spaceTimePack_add (x y : EuclideanSpace ℝ β) (t s : ℝ) :
    spaceTimePack (x + y) (t + s) = spaceTimePack x t + spaceTimePack y s := by
  ext o; cases o <;> rfl

@[simp] theorem spaceTimePack_sub (x y : EuclideanSpace ℝ β) (t s : ℝ) :
    spaceTimePack (x - y) (t - s) = spaceTimePack x t - spaceTimePack y s := by
  ext o; cases o <;> rfl

@[simp] theorem spaceTimePack_smul (c : ℝ) (x : EuclideanSpace ℝ β) (t : ℝ) :
    spaceTimePack (c • x) (c * t) = c • spaceTimePack x t := by
  ext o; cases o <;> rfl

@[simp] theorem spaceTimeSpatial_zero :
    spaceTimeSpatial (0 : EuclideanSpace ℝ (Option β)) = 0 := by ext j; rfl

@[simp] theorem spaceTimeSpatial_add (z w : EuclideanSpace ℝ (Option β)) :
    spaceTimeSpatial (z + w) = spaceTimeSpatial z + spaceTimeSpatial w := by ext j; rfl

@[simp] theorem spaceTimeSpatial_sub (z w : EuclideanSpace ℝ (Option β)) :
    spaceTimeSpatial (z - w) = spaceTimeSpatial z - spaceTimeSpatial w := by ext j; rfl

@[simp] theorem spaceTimeSpatial_smul (c : ℝ) (z : EuclideanSpace ℝ (Option β)) :
    spaceTimeSpatial (c • z) = c • spaceTimeSpatial z := by ext j; rfl

@[simp] theorem spaceTimeTime_zero :
    spaceTimeTime (0 : EuclideanSpace ℝ (Option β)) = 0 := (rfl)

@[simp] theorem spaceTimeTime_add (z w : EuclideanSpace ℝ (Option β)) :
    spaceTimeTime (z + w) = spaceTimeTime z + spaceTimeTime w := (rfl)

@[simp] theorem spaceTimeTime_sub (z w : EuclideanSpace ℝ (Option β)) :
    spaceTimeTime (z - w) = spaceTimeTime z - spaceTimeTime w := (rfl)

@[simp] theorem spaceTimeTime_smul (c : ℝ) (z : EuclideanSpace ℝ (Option β)) :
    spaceTimeTime (c • z) = c * spaceTimeTime z := (rfl)

/-- Inner product on `EuclideanSpace ℝ (Option β)` splits into spatial and temporal parts. -/
theorem inner_spaceTimePack [Fintype β] (x y : EuclideanSpace ℝ β) (t s : ℝ) :
    ⟪spaceTimePack x t, spaceTimePack y s⟫ = ⟪x, y⟫ + t * s := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option,
    spaceTimePack_apply_none, spaceTimePack_apply_some, add_comm, mul_comm]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Option β)` splits into spatial and temporal
squared norms. -/
theorem norm_sq_spaceTimePack [Fintype β] (x : EuclideanSpace ℝ β) (t : ℝ) :
    ‖spaceTimePack x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_spaceTimePack, sq]

/-- The spatial projection does not increase Euclidean norm. -/
theorem norm_spaceTimeSpatial_le [Fintype β] (z : EuclideanSpace ℝ (Option β)) :
    ‖spaceTimeSpatial z‖ ≤ ‖z‖ := by
  have hsq : ‖spaceTimeSpatial z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← spaceTimePack_spatial_time z]
    rw [norm_sq_spaceTimePack]
    linarith [sq_nonneg (spaceTimeTime z)]
  nlinarith [norm_nonneg (spaceTimeSpatial z), norm_nonneg z]

/-- The temporal projection is bounded in absolute value by the Euclidean norm. -/
theorem abs_spaceTimeTime_le [Fintype β] (z : EuclideanSpace ℝ (Option β)) :
    |spaceTimeTime z| ≤ ‖z‖ := by
  have hsq : (spaceTimeTime z) ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← spaceTimePack_spatial_time z]
    rw [norm_sq_spaceTimePack]
    linarith [sq_nonneg ‖spaceTimeSpatial z‖]
  nlinarith [abs_nonneg (spaceTimeTime z), sq_abs (spaceTimeTime z), norm_nonneg z]

private lemma continuous_spaceTimeSpatial [Finite β] :
    Continuous (spaceTimeSpatial (β := β)) := by
  have := Fintype.ofFinite β
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← spaceTimeSpatial_sub]
    exact norm_spaceTimeSpatial_le _).continuous

private lemma continuous_spaceTimeTime [Finite β] :
    Continuous (spaceTimeTime (β := β)) := by
  have := Fintype.ofFinite β
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← spaceTimeTime_sub]
    exact abs_spaceTimeTime_le _).continuous

private lemma continuous_spaceTimePack [Finite β] :
    Continuous (fun p : EuclideanSpace ℝ β × ℝ ↦ spaceTimePack p.1 p.2) := by
  have := Fintype.ofFinite β
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).continuous
  rw [NNReal.coe_ofNat, dist_eq_norm, ← spaceTimePack_sub]
  have hsq : ‖spaceTimePack (p.1 - q.1) (p.2 - q.2)‖ ^ 2 ≤
      (2 * dist p q) ^ 2 := by
    rw [norm_sq_spaceTimePack]
    have h1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    nlinarith [norm_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2), sq_abs (p.2 - q.2),
      dist_nonneg (x := p) (y := q)]
  nlinarith [norm_nonneg (spaceTimePack (p.1 - q.1) (p.2 - q.2)), dist_nonneg (x := p) (y := q)]

/-- Project a space-time matrix `M : Matrix (Option β) (Option β) ℝ` to its spatial block
`Matrix β β ℝ`. -/
def projSpatialMatrix (M : Matrix (Option β) (Option β) ℝ) : Matrix β β ℝ :=
  Matrix.of fun a b ↦ M (some a) (some b)

/-- Definitional unfolding of `TauCeti.PDE.projSpatialMatrix`. -/
theorem projSpatialMatrix_def (M : Matrix (Option β) (Option β) ℝ) :
    projSpatialMatrix M = Matrix.of fun a b ↦ M (some a) (some b) := (rfl)

@[simp, grind =] theorem projSpatialMatrix_apply (M : Matrix (Option β) (Option β) ℝ)
    (a b : β) : projSpatialMatrix M a b = M (some a) (some b) := (rfl)

/-- Spatial projection preserves matrix symmetry. -/
theorem isSymm_projSpatialMatrix {M : Matrix (Option β) (Option β) ℝ} (hM : M.IsSymm) :
    (projSpatialMatrix M).IsSymm := by
  ext a b
  simpa only [Matrix.transpose_apply, projSpatialMatrix_apply] using
    congrFun (congrFun hM (some a)) (some b)

end SpaceTimePacking

section LiftSpatialMatrix

variable {ι : Type*} {α : ι → Type*}

/-- Lift a spatial matrix `A : Matrix (Σ i, α i) (Σ i, α i) ℝ` to space-time
`Matrix (Σ i, Option (α i)) (Σ i, Option (α i)) ℝ` by inserting zeros in all temporal rows and
columns. -/
def liftSpatialMatrix (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) :
    Matrix (Σ i, Option (α i)) (Σ i, Option (α i)) ℝ :=
  Matrix.of fun p q ↦ match p.2, q.2 with
    | some a, some b => A ⟨p.1, a⟩ ⟨q.1, b⟩
    | _, _ => 0

/-- Definitional unfolding of `TauCeti.PDE.liftSpatialMatrix`. -/
theorem liftSpatialMatrix_def (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) :
    liftSpatialMatrix A = Matrix.of fun p q ↦ match p.2, q.2 with
      | some a, some b => A ⟨p.1, a⟩ ⟨q.1, b⟩
      | _, _ => 0 := (rfl)

@[simp, grind =] theorem liftSpatialMatrix_apply_some_some
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) (i j : ι) (a : α i) (b : α j) :
    liftSpatialMatrix A ⟨i, some a⟩ ⟨j, some b⟩ = A ⟨i, a⟩ ⟨j, b⟩ := (rfl)

@[simp, grind =] theorem liftSpatialMatrix_apply_none_left
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) (i : ι) (q : Σ k, Option (α k)) :
    liftSpatialMatrix A ⟨i, none⟩ q = 0 := (rfl)

@[simp, grind =] theorem liftSpatialMatrix_apply_none_right
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) (p : Σ k, Option (α k)) (j : ι) :
    liftSpatialMatrix A p ⟨j, none⟩ = 0 := by
  rcases p with ⟨i, o⟩; cases o <;> rfl

/-- Lifting a symmetric spatial matrix yields a symmetric space-time matrix. -/
theorem isSymm_liftSpatialMatrix {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} (hA : A.IsSymm) :
    (liftSpatialMatrix A).IsSymm := by
  ext ⟨i, oi⟩ ⟨j, oj⟩
  cases oi <;> cases oj
  · rfl
  · rfl
  · rfl
  · simpa only [Matrix.transpose_apply, liftSpatialMatrix_apply_some_some] using
      congrFun (congrFun hA ⟨i, _⟩) ⟨j, _⟩

/-- Spatial matrix lifting preserves matrix multiplication. -/
theorem liftSpatialMatrix_mul [Fintype ι] [∀ i, Fintype (α i)]
    (A B : Matrix (Σ i, α i) (Σ i, α i) ℝ) :
    liftSpatialMatrix A * liftSpatialMatrix B = liftSpatialMatrix (A * B) := by
  ext ⟨i, oi⟩ ⟨j, oj⟩
  cases oi <;> cases oj
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_option,
      liftSpatialMatrix_apply_some_some, liftSpatialMatrix_apply_none_left,
      liftSpatialMatrix_apply_none_right, mul_zero, zero_add]

/-- Spatial matrix lifting commutes with squaring. -/
theorem liftSpatialMatrix_sq [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) :
    liftSpatialMatrix A ^ 2 = liftSpatialMatrix (A ^ 2) := by
  simpa only [sq] using liftSpatialMatrix_mul A A

private lemma mulVec_liftSpatialMatrix_some [Fintype ι] [∀ i, Fintype (α i)]
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) (z : EuclideanSpace ℝ (Σ i, Option (α i)))
    (i : ι) (a : α i) :
    (liftSpatialMatrix A *ᵥ z.ofLp) ⟨i, some a⟩ =
      (A *ᵥ (sigmaPack fun k ↦ spaceTimeSpatial (sigmaUnpack z k)).ofLp) ⟨i, a⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_option,
    liftSpatialMatrix_apply_some_some, liftSpatialMatrix_apply_none_right, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; simp [sigmaPack_apply, spaceTimeSpatial_apply, sigmaUnpack_apply]

private lemma mulVec_liftSpatialMatrix_none [Fintype ι] [∀ i, Fintype (α i)]
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) (z : EuclideanSpace ℝ (Σ i, Option (α i))) (i : ι) :
    (liftSpatialMatrix A *ᵥ z.ofLp) ⟨i, none⟩ = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- The quadratic form of `liftSpatialMatrix A` depends only on the spatial components. -/
theorem quad_liftSpatialMatrix [Fintype ι] [∀ i, Fintype (α i)]
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) (z : EuclideanSpace ℝ (Σ i, Option (α i))) :
    z.ofLp ⬝ᵥ (liftSpatialMatrix A *ᵥ z.ofLp) =
      (sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack z i)).ofLp ⬝ᵥ
        (A *ᵥ (sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack z i)).ofLp) := by
  simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_option,
    mulVec_liftSpatialMatrix_none, mulVec_liftSpatialMatrix_some, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; simp [sigmaPack_apply, spaceTimeSpatial_apply, sigmaUnpack_apply]

/-- Evaluating a block-diagonal space-time quadratic form on a zero-time vector recovers the
block-diagonal quadratic form of the projected spatial blocks. -/
theorem quad_blockDiagonal'_projSpatialMatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (M : ∀ i, Matrix (Option (α i)) (Option (α i)) ℝ)
    (v : EuclideanSpace ℝ (Σ i, α i)) :
    let w : EuclideanSpace ℝ (Σ i, Option (α i)) :=
      sigmaPack fun i ↦ spaceTimePack (sigmaUnpack v i) 0
    w.ofLp ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ w.ofLp) =
      v.ofLp ⬝ᵥ (Matrix.blockDiagonal' (fun i ↦ projSpatialMatrix (M i)) *ᵥ v.ofLp) := by
  intro w
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Fintype.sum_option]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw0 : w.ofLp ⟨i, none⟩ = 0 := by simp [w, sigmaPack_apply]
  rw [hw0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hwa : w.ofLp ⟨i, some a⟩ = v.ofLp ⟨i, a⟩ := by
    simp [w, sigmaPack_apply, spaceTimePack_apply_some, sigmaUnpack_apply]
  rw [hwa]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwj0 : w.ofLp ⟨j, none⟩ = 0 := by simp [w, sigmaPack_apply]
  rw [hwj0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hwb : w.ofLp ⟨j, some b⟩ = v.ofLp ⟨j, b⟩ := by
    simp [w, sigmaPack_apply, spaceTimePack_apply_some, sigmaUnpack_apply]
  rw [hwb]
  by_cases hij : i = j
  · subst hij; simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply, hij]

/-- Lifting a spatial matrix preserves its Euclidean (`L²`) operator norm. -/
theorem l2_opNorm_liftSpatialMatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (A : Matrix (Σ i, α i) (Σ i, α i) ℝ) :
    ‖liftSpatialMatrix A‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ), ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Σ i, Option (α i)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A) z‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack z i))‖ := fun z ↦ by
    set v := sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack z i)
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A) z‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sigma, Fintype.sum_option]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h0 : ∑ x, (liftSpatialMatrix A ⟨i, none⟩ ⟨x, none⟩ * z.ofLp ⟨x, none⟩ +
          ∑ j, liftSpatialMatrix A ⟨i, none⟩ ⟨x, some j⟩ * z.ofLp ⟨x, some j⟩) = 0 := by
        simp [liftSpatialMatrix_apply_none_left]
      rw [h0, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [liftSpatialMatrix_apply_none_right, liftSpatialMatrix_apply_some_some,
        zero_mul, zero_add]
      exact Finset.sum_congr rfl fun b _ ↦ by
        congr 1; simp [v]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A) z),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A v)]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    set v := sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack z i)
    have hv_le : ‖v‖ ≤ ‖z‖ := by
      have hsq : ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [norm_sq_sigmaPack]
        conv_rhs => rw [← sigmaPack_sigmaUnpack z]
        rw [norm_sq_sigmaPack]
        exact Finset.sum_le_sum fun i _ ↦ by
          have h1 := norm_spaceTimeSpatial_le (sigmaUnpack z i)
          nlinarith [norm_nonneg (spaceTimeSpatial (sigmaUnpack z i))]
      nlinarith [norm_nonneg v, norm_nonneg z]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A) z‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := hnorm_eq z
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    set z : EuclideanSpace ℝ (Σ i, Option (α i)) :=
      sigmaPack fun i ↦ spaceTimePack (sigmaUnpack v i) 0
    have hz_norm : ‖z‖ = ‖v‖ := by
      have hsq : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_sigmaPack]
        conv_rhs => rw [← sigmaPack_sigmaUnpack v]
        rw [norm_sq_sigmaPack]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [norm_sq_spaceTimePack]
      nlinarith [norm_nonneg z, norm_nonneg v]
    have hsp : (sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack z i)) = v := by
      ext ⟨i, a⟩; simp [z]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A) z‖ := by
          rw [hnorm_eq z, hsp]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A)‖ * ‖z‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A)).le_opNorm z
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (liftSpatialMatrix A)‖ * ‖v‖ := by rw [hz_norm]

end LiftSpatialMatrix

/-! ### Part 2: Internal Compactness, Projection, and Unshifting Helpers -/

section Helpers

private lemma exists_pos_isCompact_inter_closedBall_aux {E : Type*} [MetricSpace E]
    {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) (hΩ : LocallyCompactSpace Ω) :
    ∃ ρ > 0, IsCompact (Ω ∩ closedBall x₀ ρ) := by
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (⟨x₀, hx₀⟩ : Ω)
  obtain ⟨U, hU_nhds, hUC⟩ :=
    Filter.mem_comap.mp (nhds_induced Subtype.val ⟨x₀, hx₀⟩ ▸ hC_nhds)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨r / 2, half_pos hr, ?_⟩
  rw [show Ω ∩ closedBall x₀ (r / 2) = (Subtype.val '' C) ∩ closedBall x₀ (r / 2) by
    ext y; constructor
    · rintro ⟨hyΩ, hycb⟩; exact ⟨⟨⟨y, hyΩ⟩, hUC (hball (by
        rw [mem_ball]; exact (mem_closedBall.mp hycb).trans_lt (half_lt_self hr))), rfl⟩, hycb⟩
    · rintro ⟨⟨⟨_, hzΩ⟩, _, rfl⟩, hycb⟩; exact ⟨hzΩ, hycb⟩]
  exact (hC_comp.image continuous_subtypeVal).inter_right isClosed_closedBall

private lemma exists_pos_isCompact_inter_Icc_of_ordConnected {I : Set ℝ} {t₀ : ℝ}
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I) :
    ∃ ρ > 0, ∀ r, 0 < r → r ≤ ρ → IsCompact (I ∩ Icc (t₀ - r) t₀) := by
  by_cases h : ∃ s ∈ I, s < t₀
  · obtain ⟨s, hsI, hslt⟩ := h
    refine ⟨t₀ - s, sub_pos.mpr hslt, fun r hr hrle ↦ ?_⟩
    rw [show I ∩ Icc (t₀ - r) t₀ = Icc (t₀ - r) t₀ by
      refine inter_eq_right.mpr fun t ht ↦ hI.out hsI ht₀ ⟨by linarith [ht.1], ht.2⟩]
    exact isCompact_Icc
  · push Not at h
    refine ⟨1, zero_lt_one, fun r hr _ ↦ ?_⟩
    rw [show I ∩ Icc (t₀ - r) t₀ = {t₀} by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      refine ⟨fun ⟨htI, _, htle⟩ ↦ le_antisymm htle (h t htI), fun ht ↦ ?_⟩
      subst ht; exact ⟨ht₀, by linarith, le_rfl⟩]
    exact isCompact_singleton

private lemma loewner_projSpatialMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : ∀ i, Matrix (Option (α i)) (Option (α i)) ℝ}
    {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {c κ : ℝ}
    (hM_symm : ∀ i, (M i).IsSymm) (hA : A.IsSymm)
    (hlo : -(c • (1 : Matrix (Σ i, Option (α i)) (Σ i, Option (α i)) ℝ)) ≤
      Matrix.blockDiagonal' M)
    (hhi : Matrix.blockDiagonal' M ≤
      liftSpatialMatrix A + κ • (liftSpatialMatrix A ^ 2)) :
    -(c • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
      Matrix.blockDiagonal' (fun i ↦ projSpatialMatrix (M i)) ∧
    Matrix.blockDiagonal' (fun i ↦ projSpatialMatrix (M i)) ≤ A + κ • (A ^ 2) := by
  set X : ∀ i, Matrix (α i) (α i) ℝ := fun i ↦ projSpatialMatrix (M i)
  have hX_symm : (Matrix.blockDiagonal' X).IsSymm := by
    rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
    congr 1; funext i; exact (isSymm_projSpatialMatrix (hM_symm i)).eq
  have hA2_symm : (A ^ 2).IsSymm := by
    rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hA.eq]
  have hlift_id : ∀ v : EuclideanSpace ℝ (Σ i, α i),
      let w : EuclideanSpace ℝ (Σ i, Option (α i)) :=
        sigmaPack fun i ↦ spaceTimePack (sigmaUnpack v i) 0
      w.ofLp ⬝ᵥ w.ofLp = v.ofLp ⬝ᵥ v.ofLp ∧
      w.ofLp ⬝ᵥ (liftSpatialMatrix A *ᵥ w.ofLp) = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ∧
      w.ofLp ⬝ᵥ (liftSpatialMatrix (A ^ 2) *ᵥ w.ofLp) = v.ofLp ⬝ᵥ (A ^ 2 *ᵥ v.ofLp) := by
    intro v w
    have hsp : (sigmaPack fun i ↦ spaceTimeSpatial (sigmaUnpack w i)) = v := by
      ext ⟨i, a⟩; simp [w]
    refine ⟨?_, by rw [quad_liftSpatialMatrix, hsp], by rw [quad_liftSpatialMatrix, hsp]⟩
    have hnorm : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_sigmaPack]
      conv_rhs => rw [← sigmaPack_sigmaUnpack v]
      rw [norm_sq_sigmaPack]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [norm_sq_spaceTimePack]
    simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using hnorm
  constructor
  · rw [Matrix.le_iff, sub_neg_eq_add]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hX_symm.add (Matrix.isSymm_one.smul c))) fun v ↦ ?_
    set ve : EuclideanSpace ℝ (Σ i, α i) := WithLp.toLp 2 v
    set w : EuclideanSpace ℝ (Σ i, Option (α i)) :=
      sigmaPack fun i ↦ spaceTimePack (sigmaUnpack ve i) 0
    have hpos := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg w.ofLp
    rw [sub_neg_eq_add, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul,
      quad_blockDiagonal'_projSpatialMatrix M ve, (hlift_id ve).1] at hpos
    simpa only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] using hpos
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ((hA.add (hA2_symm.smul κ)).sub hX_symm)) fun v ↦ ?_
    set ve : EuclideanSpace ℝ (Σ i, α i) := WithLp.toLp 2 v
    set w : EuclideanSpace ℝ (Σ i, Option (α i)) :=
      sigmaPack fun i ↦ spaceTimePack (sigmaUnpack ve i) 0
    have hpos := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg w.ofLp
    rw [liftSpatialMatrix_sq, star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      quad_blockDiagonal'_projSpatialMatrix M ve, (hlift_id ve).2.1, (hlift_id ve).2.2] at hpos
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] using hpos

private lemma ellipticSuperjet_spaceTime_to_parabolicSuperjet1 {β : Type*} [Fintype β]
    {Ω' : Set (EuclideanSpace ℝ β)} {I' : Set ℝ} {v : EuclideanSpace ℝ β → ℝ → ℝ}
    {x : EuclideanSpace ℝ β} {s : ℝ} {q : EuclideanSpace ℝ (Option β)}
    {M : Matrix (Option β) (Option β) ℝ}
    (hjet : (q, M) ∈ ellipticSuperjet
      {z | spaceTimeSpatial z ∈ Ω' ∧ spaceTimeTime z ∈ I'}
      (fun z ↦ v (spaceTimeSpatial z) (spaceTimeTime z)) (spaceTimePack x s)) :
    (spaceTimeTime q, spaceTimeSpatial q, projSpatialMatrix M) ∈
      parabolicSuperjet1 Ω' I' v x s := by
  obtain ⟨hM_symm, hM_est⟩ := mem_ellipticSuperjet_iff.mp hjet
  refine mem_parabolicSuperjet1_iff.mpr ⟨isSymm_projSpatialMatrix hM_symm, fun ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hle⟩ := hM_est ε hε
  set B : ℝ := ∑ j : β, |M (some j) none|
  set C : ℝ := |M none none|
  set δ : ℝ := min (δ₀ / 2) (ε / (B + C / 2 + ε + 1))
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  refine ⟨δ, hδ, fun y hyΩ t htI htle hdx hdt ↦ ?_⟩
  set dx : EuclideanSpace ℝ β := y - x
  set dt : ℝ := t - s
  set dz : EuclideanSpace ℝ (Option β) := spaceTimePack y t - spaceTimePack x s
  have hdz_eq : dz = spaceTimePack dx dt := by
    simp only [dz, dx, dt, spaceTimePack_sub]
  have hdz_norm_lt : ‖dz‖ < δ₀ := by
    have h1 : ‖dx‖ < δ₀ / 2 := hdx.trans_le (min_le_left _ _)
    have h2 : s - t < δ₀ / 2 := hdt.trans_le (min_le_left _ _)
    have hsq : ‖dz‖ ^ 2 < δ₀ ^ 2 := by
      rw [hdz_eq, norm_sq_spaceTimePack]
      have hdt_nonneg : 0 ≤ s - t := sub_nonneg.mpr htle
      have hdt_sq : dt ^ 2 = (s - t) ^ 2 := by simp only [dt]; ring
      rw [hdt_sq]; nlinarith [norm_nonneg dx]
    nlinarith [norm_nonneg dz]
  have hmain := hle (spaceTimePack y t) ⟨by simpa using hyΩ, by simpa using htI⟩ hdz_norm_lt
  simp only [spaceTimeSpatial_spaceTimePack, spaceTimeTime_spaceTimePack] at hmain
  have hinner : ⟪q, dz⟫ = ⟪spaceTimeSpatial q, dx⟫ + spaceTimeTime q * dt := by
    conv_lhs => rw [hdz_eq, ← spaceTimePack_spatial_time q]
    rw [inner_spaceTimePack]
  have hquad : dz.ofLp ⬝ᵥ (M *ᵥ dz.ofLp) =
      dx.ofLp ⬝ᵥ (projSpatialMatrix M *ᵥ dx.ofLp) +
        2 * (∑ j : β, M (some j) none * dx.ofLp j) * dt + M none none * dt ^ 2 := by
    have hMs : ∀ j : β, M none (some j) = M (some j) none := fun j ↦ by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun hM_symm (some j)) none
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, hdz_eq, spaceTimePack_apply_none,
      spaceTimePack_apply_some, projSpatialMatrix_apply]
    simp_rw [hMs]
    have hcross : ∑ j : β, dx.ofLp j * (M (some j) none * dt +
        ∑ k : β, M (some j) (some k) * dx.ofLp k) =
        (∑ j : β, M (some j) none * dx.ofLp j) * dt +
        ∑ j : β, dx.ofLp j * ∑ k : β, M (some j) (some k) * dx.ofLp k := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have htop : dt * (M none none * dt + ∑ j : β, M (some j) none * dx.ofLp j) =
        M none none * dt ^ 2 + (∑ j : β, M (some j) none * dx.ofLp j) * dt := by ring
    change dt * (M none none * dt + ∑ j : β, M (some j) none * dx.ofLp j) +
      ∑ j : β, dx.ofLp j * (M (some j) none * dt +
        ∑ k : β, M (some j) (some k) * dx.ofLp k) = _
    rw [htop, hcross]; ring
  have hnorm_sq : ‖dz‖ ^ 2 = ‖dx‖ ^ 2 + (s - t) ^ 2 := by
    rw [hdz_eq, norm_sq_spaceTimePack]; simp only [dt]; ring
  have hcross_bd : |(∑ j : β, M (some j) none * dx.ofLp j) * dt| ≤ B * ‖dx‖ * (s - t) := by
    rw [abs_mul, show |dt| = s - t by
      rw [show dt = -(s - t) by simp only [dt]; ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr htle)]]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr htle)
    calc |∑ j : β, M (some j) none * dx.ofLp j|
        ≤ ∑ j : β, |M (some j) none * dx.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : β, |M (some j) none| * ‖dx‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dx j) (abs_nonneg _)
      _ = B * ‖dx‖ := by rw [← Finset.sum_mul]
  have hdt_err : (∑ j : β, M (some j) none * dx.ofLp j) * dt +
      (1 / 2 : ℝ) * M none none * dt ^ 2 + ε * (s - t) ^ 2 ≤ ε * (s - t) := by
    have hdt_nonneg : 0 ≤ s - t := sub_nonneg.mpr htle
    have hdt_sq : dt ^ 2 = (s - t) ^ 2 := by simp only [dt]; ring
    have hC_bd : (1 / 2 : ℝ) * M none none * dt ^ 2 ≤ (C / 2) * (s - t) ^ 2 := by
      rw [hdt_sq]
      nlinarith [le_abs_self (M none none), sq_nonneg (s - t)]
    have hdx_le : ‖dx‖ ≤ δ := hdx.le
    have hdt_le : s - t ≤ δ := hdt.le
    have hδ_mul : (B + C / 2 + ε) * δ ≤ ε := by
      have hden : (0 : ℝ) < B + C / 2 + ε + 1 := by positivity
      calc (B + C / 2 + ε) * δ
          ≤ (B + C / 2 + ε) * (ε / (B + C / 2 + ε + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ (B + C / 2 + ε + 1) * (ε / (B + C / 2 + ε + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε hden.ne'
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hC_nonneg : 0 ≤ C := abs_nonneg _
    have h1 : B * ‖dx‖ * (s - t) ≤ B * δ * (s - t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_le hB_nonneg) hdt_nonneg
    have h2 : (C / 2 + ε) * (s - t) ^ 2 ≤ (C / 2 + ε) * δ * (s - t) := by
      calc (C / 2 + ε) * (s - t) ^ 2 = (C / 2 + ε) * (s - t) * (s - t) := by ring
        _ ≤ (C / 2 + ε) * δ * (s - t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le (by positivity)) hdt_nonneg
    have h3 : (∑ j : β, M (some j) none * dx.ofLp j) * dt ≤ B * ‖dx‖ * (s - t) :=
      (le_abs_self _).trans hcross_bd
    nlinarith
  rw [hinner, hquad, hnorm_sq] at hmain
  linarith

private lemma parabolicSuperjet1Closure_unshift {β : Type*} [Fintype β] [DecidableEq β]
    {Ω : Set (EuclideanSpace ℝ β)} {I : Set ℝ} {u : EuclideanSpace ℝ β → ℝ → ℝ}
    {x₀ p : EuclideanSpace ℝ β} {t₀ a ρ η : ℝ} {M : Matrix (Option β) (Option β) ℝ}
    (hρ : 0 < ρ)
    (h : (0, M) ∈ ellipticSuperjetClosure
      {z | spaceTimeSpatial z ∈ Ω ∩ closedBall x₀ ρ ∧
           spaceTimeTime z ∈ I ∩ Icc (t₀ - ρ) t₀}
      (fun z ↦ u (spaceTimeSpatial z) (spaceTimeTime z) - u x₀ t₀ -
        a * (spaceTimeTime z - t₀) - ⟪p, spaceTimeSpatial z - x₀⟫ -
        (η / 2) * (t₀ - spaceTimeTime z) - (η / 2) * ‖spaceTimeSpatial z - x₀‖ ^ 2)
      (spaceTimePack x₀ t₀)) :
    (a - η / 2, p, projSpatialMatrix M + η • (1 : Matrix β β ℝ)) ∈
      parabolicSuperjet1Closure Ω I u x₀ t₀ := by
  set uTilde : EuclideanSpace ℝ β → ℝ → ℝ := fun y s ↦
    u y s - u x₀ t₀ - a * (s - t₀) - ⟪p, y - x₀⟫ - (η / 2) * (t₀ - s) - (η / 2) * ‖y - x₀‖ ^ 2
  obtain ⟨hM_symm, zSeq, qSeq, MSeq, hzK, hzJet, hz_lim, huTilde_lim, hq_lim, hM_lim⟩ :=
    mem_ellipticSuperjetClosure_iff.mp h
  have hy_lim : Tendsto (fun n ↦ spaceTimeSpatial (zSeq n)) atTop (𝓝 x₀) := by
    simpa only [Function.comp_def, spaceTimeSpatial_spaceTimePack] using
      (continuous_spaceTimeSpatial.tendsto (spaceTimePack x₀ t₀)).comp hz_lim
  have hs_lim : Tendsto (fun n ↦ spaceTimeTime (zSeq n)) atTop (𝓝 t₀) := by
    simpa only [Function.comp_def, spaceTimeTime_spaceTimePack] using
      (continuous_spaceTimeTime.tendsto (spaceTimePack x₀ t₀)).comp hz_lim
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, ‖spaceTimeSpatial (zSeq n) - x₀‖ < ρ / 2 ∧
      |spaceTimeTime (zSeq n) - t₀| < ρ / 2 := eventually_atTop.mp <|
    ((Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp hy_lim)
      (ρ / 2) (half_pos hρ)).and
    (Metric.tendsto_nhds.mp hs_lim (ρ / 2) (half_pos hρ))).mono fun n ⟨h1, h2⟩ ↦
      ⟨by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using h1,
       by simpa only [Real.dist_eq] using h2⟩
  set y' : ℕ → EuclideanSpace ℝ β := fun n ↦ spaceTimeSpatial (zSeq (n + N))
  set s' : ℕ → ℝ := fun n ↦ spaceTimeTime (zSeq (n + N))
  set a' : ℕ → ℝ := fun n ↦ spaceTimeTime (qSeq (n + N)) + a - η / 2
  set p' : ℕ → EuclideanSpace ℝ β :=
    fun n ↦ spaceTimeSpatial (qSeq (n + N)) + p + η • (y' n - x₀)
  set X' : ℕ → Matrix β β ℝ := fun n ↦ projSpatialMatrix (MSeq (n + N)) + η • (1 : Matrix β β ℝ)
  have hy'_jet : ∀ n, (a' n, p' n, X' n) ∈ parabolicSuperjet1 Ω I u (y' n) (s' n) := fun n ↦ by
    have hjetK : (spaceTimeTime (qSeq (n + N)), spaceTimeSpatial (qSeq (n + N)),
        projSpatialMatrix (MSeq (n + N))) ∈
        parabolicSuperjet1 (Ω ∩ closedBall x₀ ρ) (I ∩ Icc (t₀ - ρ) t₀) uTilde (y' n) (s' n) :=
      ellipticSuperjet_spaceTime_to_parabolicSuperjet1 <| by
        have hst : spaceTimePack (y' n) (s' n) = zSeq (n + N) := spaceTimePack_spatial_time _
        rw [hst]; exact hzJet (n + N)
    have hΩloc : Ω ∩ ball (y' n) (ρ / 2) = (Ω ∩ closedBall x₀ ρ) ∩ ball (y' n) (ρ / 2) := by
      ext z; refine ⟨fun ⟨hzΩ, hzb⟩ ↦ ⟨⟨hzΩ, mem_closedBall.mpr ?_⟩, hzb⟩,
        fun ⟨⟨hz, _⟩, hb⟩ ↦ ⟨hz, hb⟩⟩
      rw [dist_eq_norm]
      have h1 : ‖z - y' n‖ < ρ / 2 := by simpa only [mem_ball, dist_eq_norm] using hzb
      have htri : ‖z - x₀‖ ≤ ‖z - y' n‖ + ‖y' n - x₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - y' n) (y' n - x₀)
      linarith [(hN (n + N) (Nat.le_add_left N n)).1]
    have hIloc : I ∩ {t | t ≤ s' n ∧ s' n - t < ρ / 2} =
        (I ∩ Icc (t₀ - ρ) t₀) ∩ {t | t ≤ s' n ∧ s' n - t < ρ / 2} := by
      ext t; refine ⟨fun ⟨htI, htle, htdiff⟩ ↦ ⟨⟨htI, ?_, ?_⟩, htle, htdiff⟩,
        fun ⟨⟨htI, _⟩, hrest⟩ ↦ ⟨htI, hrest⟩⟩
      · have hs_abs : |s' n - t₀| < ρ / 2 := (hN (n + N) (Nat.le_add_left N n)).2
        linarith [(abs_lt.mp hs_abs).1]
      · exact htle.trans (hzK (n + N)).2.2.2
    have hjetΩ : (spaceTimeTime (qSeq (n + N)), spaceTimeSpatial (qSeq (n + N)),
        projSpatialMatrix (MSeq (n + N))) ∈ parabolicSuperjet1 Ω I uTilde (y' n) (s' n) := by
      rw [parabolicSuperjet1_congr_nhds (half_pos hρ) hΩloc hIloc]; exact hjetK
    obtain ⟨hXn_symm, hXn_est⟩ := mem_parabolicSuperjet1_iff.mp hjetΩ
    refine mem_parabolicSuperjet1_iff.mpr
      ⟨hXn_symm.add (Matrix.isSymm_one.smul η), fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hle⟩ := hXn_est ε hε
    refine ⟨δ, hδ, fun y hyΩ t htI htle hdy hdt ↦ ?_⟩
    have h1 := hle y hyΩ t htI htle hdy hdt
    have hsq_eta : (η / 2) * (‖y - x₀‖ ^ 2 - ‖y' n - x₀‖ ^ 2) =
        η * ⟪y' n - x₀, y - y' n⟫ + (η / 2) * ‖y - y' n‖ ^ 2 := by
      conv_lhs => rw [show y - x₀ = (y - y' n) + (y' n - x₀) by abel]
      rw [norm_add_sq_real, real_inner_comm (y - y' n) (y' n - x₀)]; ring
    have hquad1 : (y - y' n).ofLp ⬝ᵥ (X' n *ᵥ (y - y' n).ofLp) =
        (y - y' n).ofLp ⬝ᵥ (projSpatialMatrix (MSeq (n + N)) *ᵥ (y - y' n).ofLp) +
          η * ‖y - y' n‖ ^ 2 := by
      simp only [X', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [show (y - y' n).ofLp ⬝ᵥ (y - y' n).ofLp = ‖y - y' n‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]
    have hp_exp : ⟪p' n, y - y' n⟫ =
        ⟪spaceTimeSpatial (qSeq (n + N)), y - y' n⟫ + ⟪p, y - y' n⟫ +
          η * ⟪y' n - x₀, y - y' n⟫ := by
      simp only [p', inner_add_left, real_inner_smul_left]
    have hp_diff : ⟪p, y - x₀⟫ - ⟪p, y' n - x₀⟫ = ⟪p, y - y' n⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    simp only [uTilde, a'] at h1 ⊢; linarith
  have hy'_lim : Tendsto y' atTop (𝓝 x₀) := hy_lim.comp (tendsto_add_atTop_nat N)
  have hs'_lim : Tendsto s' atTop (𝓝 t₀) := hs_lim.comp (tendsto_add_atTop_nat N)
  have hqs_lim : Tendsto (fun n ↦ spaceTimeSpatial (qSeq (n + N))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, spaceTimeSpatial_zero] using
      (continuous_spaceTimeSpatial.tendsto 0).comp (hq_lim.comp (tendsto_add_atTop_nat N))
  have hqt_lim : Tendsto (fun n ↦ spaceTimeTime (qSeq (n + N))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, spaceTimeTime_zero] using
      (continuous_spaceTimeTime.tendsto 0).comp (hq_lim.comp (tendsto_add_atTop_nat N))
  have ha'_lim : Tendsto a' atTop (𝓝 (a - η / 2)) := by
    simpa only [zero_add] using (hqt_lim.add tendsto_const_nhds).sub tendsto_const_nhds
  have hp'_lim : Tendsto p' atTop (𝓝 p) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ β ↦ η • (y - x₀)) := by fun_prop
    simpa only [Function.comp_def, sub_self, smul_zero, add_zero, zero_add] using
      ((hqs_lim.add tendsto_const_nhds).add ((hc.tendsto x₀).comp hy'_lim))
  have hX'_lim : Tendsto X' atTop (𝓝 (projSpatialMatrix M + η • (1 : Matrix β β ℝ))) := by
    have hproj_cont : Continuous (projSpatialMatrix (β := β)) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (some j)).comp
          (continuous_apply (some i) :
            Continuous fun A : Matrix (Option β) (Option β) ℝ ↦ A (some i))
    have hM' := (hproj_cont.tendsto M).comp (hM_lim.comp (tendsto_add_atTop_nat N))
    exact hM'.add tendsto_const_nhds
  have hu'_lim : Tendsto (fun n ↦ u (y' n) (s' n)) atTop (𝓝 (u x₀ t₀)) := by
    have hc : Continuous (fun q : EuclideanSpace ℝ β × ℝ ↦
        u x₀ t₀ + a * (q.2 - t₀) + ⟪p, q.1 - x₀⟫ + (η / 2) * (t₀ - q.2) +
          (η / 2) * ‖q.1 - x₀‖ ^ 2) := by fun_prop
    have h1 : Tendsto (fun n ↦ uTilde (y' n) (s' n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, uTilde, spaceTimeSpatial_spaceTimePack,
        spaceTimeTime_spaceTimePack, sub_self, mul_zero, inner_zero_right, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero] using
        huTilde_lim.comp (tendsto_add_atTop_nat N)
    have h2 := (hc.tendsto (x₀, t₀)).comp (hy'_lim.prodMk_nhds hs'_lim)
    simp only [Function.comp_def, sub_self, mul_zero, inner_zero_right, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero] at h2
    exact (by simpa only [zero_add] using h1.add h2 : Tendsto _ atTop (𝓝 (u x₀ t₀))).congr
      fun n ↦ by simp only [uTilde]; ring
  exact mem_parabolicSuperjet1Closure_iff.mpr
    ⟨(isSymm_projSpatialMatrix hM_symm).add (Matrix.isSymm_one.smul η), y', s', a', p', X',
      fun n ↦ (hzK (n + N)).1.1, fun n ↦ (hzK (n + N)).2.1, fun n ↦ (hzK (n + N)).2.2.2,
      hy'_jet, hy'_lim, hs'_lim, hu'_lim, ha'_lim, hp'_lim, hX'_lim⟩

private lemma blockDiagonal'_tendsto_of_Icc {ι : Type*} [Finite ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] {XSeq : ℕ → ∀ i, Matrix (α i) (α i) ℝ}
    {L U : Matrix (Σ i, α i) (Σ i, α i) ℝ}
    (hL : ∀ n, L ≤ Matrix.blockDiagonal' (XSeq n))
    (hU : ∀ n, Matrix.blockDiagonal' (XSeq n) ≤ U) :
    ∃ (φ : ℕ → ℕ) (X : ∀ i, Matrix (α i) (α i) ℝ),
      StrictMono φ ∧ (∀ i, Tendsto (fun n ↦ XSeq (φ n) i) atTop (𝓝 (X i))) ∧
      L ≤ Matrix.blockDiagonal' X ∧ Matrix.blockDiagonal' X ≤ U := by
  have := Fintype.ofFinite ι; have := fun i ↦ Fintype.ofFinite (α i); classical
  obtain ⟨M, hM_mem, φ, hφ, hM_lim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ ⟨hL n, hU n⟩
  set X := Matrix.blockDiag' M
  have hX_lim : ∀ i, Tendsto (fun n ↦ XSeq (φ n) i) atTop (𝓝 (X i)) := fun i ↦ by
    have hcont :
        Continuous fun A : Matrix (Σ i, α i) (Σ i, α i) ℝ ↦ Matrix.blockDiag' A i :=
      continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply (⟨i, b⟩ : Σ k, α k)).comp
          (continuous_apply (⟨i, a⟩ : Σ k, α k) :
            Continuous fun A : Matrix (Σ i, α i) (Σ i, α i) ℝ ↦ A ⟨i, a⟩)
    simpa only [Function.comp_def, Matrix.blockDiag'_blockDiagonal'] using
      (hcont.tendsto M).comp hM_lim
  have hdiag_lim :=
    (continuous_id.matrix_blockDiagonal'.tendsto X).comp (tendsto_pi_nhds.mpr hX_lim)
  rw [tendsto_nhds_unique hM_lim hdiag_lim] at hM_mem
  exact ⟨φ, X, hφ, hX_lim, hM_mem.1, hM_mem.2⟩

private lemma parabolic_theorem_on_sums_quad_bound {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))} {I : ι → Set ℝ}
    {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ → ℝ}
    {x₀ p : ∀ i, EuclideanSpace ℝ (α i)} {t₀ a : ι → ℝ}
    {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {η δ ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ δ / (2 * ((Fintype.card ι : ℝ) + 1))) (hδ : 0 < δ)
    (hle : ∀ z : EuclideanSpace ℝ (Σ i, α i), (∀ i, sigmaUnpack z i ∈ Ω i) →
      ∀ t : ι → ℝ, (∀ i, t i ∈ I i) →
      (∀ i, t i ≤ t₀ i) → ‖z - sigmaPack x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
      (∑ i, u i (sigmaUnpack z i) (t i)) ≤
        (∑ i, u i (sigmaUnpack (sigmaPack x₀) i) (t₀ i)) + (∑ i, a i * (t i - t₀ i)) +
        ⟪sigmaPack p, z - sigmaPack x₀⟫ +
        (1 / 2 : ℝ) * ((z - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀).ofLp)) +
        (η / 2) * ((∑ i, (t₀ i - t i)) + ‖z - sigmaPack x₀‖ ^ 2))
    {z : ∀ i, EuclideanSpace ℝ (Option (α i))}
    (hzK : ∀ i, spaceTimeSpatial (z i) ∈ Ω i ∩ closedBall (x₀ i) ρ ∧
      spaceTimeTime (z i) ∈ I i ∩ Icc (t₀ i - ρ) (t₀ i)) :
    ∑ i, (u i (spaceTimeSpatial (z i)) (spaceTimeTime (z i)) - u i (x₀ i) (t₀ i) -
        a i * (spaceTimeTime (z i) - t₀ i) - ⟪p i, spaceTimeSpatial (z i) - x₀ i⟫ -
        (η / 2) * (t₀ i - spaceTimeTime (z i)) - (η / 2) * ‖spaceTimeSpatial (z i) - x₀ i‖ ^ 2) ≤
      (1 / 2) * ((sigmaPack z - sigmaPack (fun i ↦ spaceTimePack (x₀ i) (t₀ i))).ofLp ⬝ᵥ
        (liftSpatialMatrix A *ᵥ
          (sigmaPack z - sigmaPack (fun i ↦ spaceTimePack (x₀ i) (t₀ i))).ofLp)) := by
  set ρ₀ : ℝ := δ / (2 * ((Fintype.card ι : ℝ) + 1))
  have hρ₀ : 0 < ρ₀ := by positivity
  set y : ∀ i, EuclideanSpace ℝ (α i) := fun i ↦ spaceTimeSpatial (z i)
  set s : ι → ℝ := fun i ↦ spaceTimeTime (z i)
  have hnorm_lt : ‖sigmaPack y - sigmaPack x₀‖ < δ := by
    have hsq : ‖sigmaPack y - sigmaPack x₀‖ ^ 2 < δ ^ 2 := by
      rw [← sigmaPack_sub, norm_sq_sigmaPack]
      calc ∑ i, ‖(y - x₀) i‖ ^ 2 ≤ ∑ _i : ι, ρ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have h1 : ‖y i - x₀ i‖ ≤ ρ := by
                simpa only [mem_closedBall, dist_eq_norm] using (hzK i).1.2
              change ‖y i - x₀ i‖ ^ 2 ≤ ρ ^ 2; nlinarith [norm_nonneg (y i - x₀ i)]
        _ = (Fintype.card ι : ℝ) * ρ ^ 2 := by simp
        _ ≤ (Fintype.card ι : ℝ) * ρ₀ ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
        _ < (2 * ((Fintype.card ι : ℝ) + 1)) ^ 2 * ρ₀ ^ 2 := mul_lt_mul_of_pos_right
            (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) (sq_pos_of_pos hρ₀)
        _ = δ ^ 2 := by simp only [ρ₀, div_pow]; field_simp
    nlinarith [norm_nonneg (sigmaPack y - sigmaPack x₀)]
  have hdt_lt : (∑ i, (t₀ i - s i)) < δ := by
    calc ∑ i, (t₀ i - s i) ≤ ∑ _i : ι, ρ :=
          Finset.sum_le_sum fun i _ ↦ by linarith [(hzK i).2.2.1]
      _ = (Fintype.card ι : ℝ) * ρ := by simp
      _ ≤ (Fintype.card ι : ℝ) * ρ₀ :=
          mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg _)
      _ < (2 * ((Fintype.card ι : ℝ) + 1)) * ρ₀ := mul_lt_mul_of_pos_right
          (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]) hρ₀
      _ = δ := by simp only [ρ₀]; field_simp
  have hmain := hle (sigmaPack y)
    (fun i ↦ by simpa only [sigmaUnpack_sigmaPack] using (hzK i).1.1)
    s (fun i ↦ (hzK i).2.1) (fun i ↦ (hzK i).2.2.2) hnorm_lt hdt_lt
  have hsp_eq :
      (sigmaPack fun i ↦ spaceTimeSpatial
        (sigmaUnpack (sigmaPack z - sigmaPack (fun j ↦ spaceTimePack (x₀ j) (t₀ j))) i)) =
      sigmaPack y - sigmaPack x₀ := by
    ext ⟨i, j⟩
    simp only [sigmaPack_apply, spaceTimeSpatial_apply, sigmaUnpack_sub, sigmaUnpack_sigmaPack,
      PiLp.sub_apply, spaceTimePack_apply_some, y]
  rw [quad_liftSpatialMatrix, hsp_eq]
  simp only [sigmaUnpack_sigmaPack, show ⟪sigmaPack p, sigmaPack y - sigmaPack x₀⟫ =
      ∑ i, ⟪p i, y i - x₀ i⟫ by rw [← sigmaPack_sub, inner_sigmaPack]; rfl,
    show ‖sigmaPack y - sigmaPack x₀‖ ^ 2 = ∑ i, ‖y i - x₀ i‖ ^ 2 by
      rw [← sigmaPack_sub, norm_sq_sigmaPack]; rfl] at hmain
  have hsum_uTilde :
      ∑ i, (u i (y i) (s i) - u i (x₀ i) (t₀ i) - a i * (s i - t₀ i) -
          ⟪p i, y i - x₀ i⟫ - (η / 2) * (t₀ i - s i) - (η / 2) * ‖y i - x₀ i‖ ^ 2) =
      (∑ i, u i (y i) (s i)) - (∑ i, u i (x₀ i) (t₀ i)) - (∑ i, a i * (s i - t₀ i)) -
        (∑ i, ⟪p i, y i - x₀ i⟫) - (η / 2) * (∑ i, (t₀ i - s i)) -
        (η / 2) * (∑ i, ‖y i - x₀ i‖ ^ 2) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change ∑ i, (u i (y i) (s i) - u i (x₀ i) (t₀ i) - a i * (s i - t₀ i) -
      ⟪p i, y i - x₀ i⟫ - (η / 2) * (t₀ i - s i) - (η / 2) * ‖y i - x₀ i‖ ^ 2) ≤ _
  rw [hsum_uTilde]; linarith

private lemma parabolic_theorem_on_sums_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))} {I : ι → Set ℝ}
    {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ → ℝ}
    {x₀ p : ∀ i, EuclideanSpace ℝ (α i)} {t₀ a : ι → ℝ}
    {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {κ η : ℝ}
    {ρx ρt : ι → ℝ}
    (hρx_pos : ∀ i, 0 < ρx i) (hρx_comp : ∀ i, IsCompact (Ω i ∩ closedBall (x₀ i) (ρx i)))
    (hρt_pos : ∀ i, 0 < ρt i)
    (hρt_comp : ∀ i, ∀ r > 0, r ≤ ρt i → IsCompact (I i ∩ Icc (t₀ i - r) (t₀ i)))
    (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hA : A.IsSymm) (hκ : 0 < κ) (hη : 0 < η)
    (hjet_est : ∀ ε > 0, ∃ δ > 0,
      ∀ z : EuclideanSpace ℝ (Σ i, α i), (∀ i, sigmaUnpack z i ∈ Ω i) →
        ∀ t : ι → ℝ, (∀ i, t i ∈ I i) →
        (∀ i, t i ≤ t₀ i) → ‖z - sigmaPack x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        (∑ i, u i (sigmaUnpack z i) (t i)) ≤
          (∑ i, u i (sigmaUnpack (sigmaPack x₀) i) (t₀ i)) + (∑ i, a i * (t i - t₀ i)) +
          ⟪sigmaPack p, z - sigmaPack x₀⟫ +
          (1 / 2 : ℝ) * ((z - sigmaPack x₀).ofLp ⬝ᵥ (A *ᵥ (z - sigmaPack x₀).ofLp)) +
          ε * ((∑ i, (t₀ i - t i)) + ‖z - sigmaPack x₀‖ ^ 2)) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i - η / 2, p i, X i + η • 1) ∈
        parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := by
  obtain ⟨δ, hδ, hle⟩ := hjet_est (η / 2) (by positivity)
  set ρ₀ : ℝ := δ / (2 * ((Fintype.card ι : ℝ) + 1))
  have hρ₀ : 0 < ρ₀ := by positivity
  obtain ⟨ρ, hρ_pos, hρ_le_ρ₀, hρ_le_x, hρ_le_t⟩ :
      ∃ ρ > 0, ρ ≤ ρ₀ ∧ (∀ i, ρ ≤ ρx i) ∧ (∀ i, ρ ≤ ρt i) := by
    by_cases h : (Finset.univ : Finset ι).Nonempty
    · set r := min ρ₀ (min (Finset.univ.inf' h ρx) (Finset.univ.inf' h ρt))
      refine ⟨r, lt_min hρ₀ (lt_min ((Finset.lt_inf'_iff h).mpr fun i _ ↦ hρx_pos i)
          ((Finset.lt_inf'_iff h).mpr fun i _ ↦ hρt_pos i)), min_le_left _ _,
        fun i ↦ ((min_le_right _ _).trans (min_le_left _ _)).trans
          (Finset.inf'_le ρx (Finset.mem_univ i)),
        fun i ↦ ((min_le_right _ _).trans (min_le_right _ _)).trans
          (Finset.inf'_le ρt (Finset.mem_univ i))⟩
    · exact ⟨ρ₀, hρ₀, le_rfl, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ h,
        fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ h⟩
  set K : ∀ i, Set (EuclideanSpace ℝ (Option (α i))) := fun i ↦
    {z | spaceTimeSpatial z ∈ Ω i ∩ closedBall (x₀ i) ρ ∧
         spaceTimeTime z ∈ I i ∩ Icc (t₀ i - ρ) (t₀ i)}
  have hK_comp : ∀ i, IsCompact (K i) := fun i ↦ by
    have hCx : IsCompact (Ω i ∩ closedBall (x₀ i) ρ) := by
      rw [show Ω i ∩ closedBall (x₀ i) ρ =
          (Ω i ∩ closedBall (x₀ i) (ρx i)) ∩ closedBall (x₀ i) ρ by
        ext y; simp only [mem_inter_iff, mem_closedBall]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hρ_le_x i)⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
      exact (hρx_comp i).inter_right isClosed_closedBall
    have hCt : IsCompact (I i ∩ Icc (t₀ i - ρ) (t₀ i)) := hρt_comp i ρ hρ_pos (hρ_le_t i)
    rw [show K i = (fun q : EuclideanSpace ℝ (α i) × ℝ ↦ spaceTimePack q.1 q.2) ''
        ((Ω i ∩ closedBall (x₀ i) ρ) ×ˢ (I i ∩ Icc (t₀ i - ρ) (t₀ i))) by
      ext z; constructor
      · intro hz; exact ⟨(spaceTimeSpatial z, spaceTimeTime z), hz, spaceTimePack_spatial_time z⟩
      · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩; exact ⟨by simpa using hy, by simpa using hs⟩]
    exact (hCx.prod hCt).image continuous_spaceTimePack
  set z₀ : ∀ i, EuclideanSpace ℝ (Option (α i)) := fun i ↦ spaceTimePack (x₀ i) (t₀ i)
  set uTilde : ∀ i, EuclideanSpace ℝ (Option (α i)) → ℝ := fun i z ↦
    u i (spaceTimeSpatial z) (spaceTimeTime z) - u i (x₀ i) (t₀ i) -
      a i * (spaceTimeTime z - t₀ i) - ⟪p i, spaceTimeSpatial z - x₀ i⟫ -
      (η / 2) * (t₀ i - spaceTimeTime z) - (η / 2) * ‖spaceTimeSpatial z - x₀ i‖ ^ 2
  have huTilde_usc : ∀ i, UpperSemicontinuousOn (uTilde i) (K i) := fun i ↦ by
    set g : EuclideanSpace ℝ (Option (α i)) → EuclideanSpace ℝ (α i) × ℝ :=
      fun z ↦ (spaceTimeSpatial z, spaceTimeTime z)
    have hg_cont : Continuous g := continuous_spaceTimeSpatial.prodMk continuous_spaceTimeTime
    have hu_comp : UpperSemicontinuousOn
        (fun z : EuclideanSpace ℝ (Option (α i)) ↦ u i (spaceTimeSpatial z) (spaceTimeTime z))
        (K i) := fun z hz ↦
      (hu i (g z) ⟨hz.1.1, hz.2.1⟩).comp hg_cont.continuousWithinAt (fun w hw ↦ ⟨hw.1.1, hw.2.1⟩)
    have hc : Continuous (fun z : EuclideanSpace ℝ (Option (α i)) ↦
        -(u i (x₀ i) (t₀ i) + a i * (spaceTimeTime z - t₀ i) +
          ⟪p i, spaceTimeSpatial z - x₀ i⟫ + (η / 2) * (t₀ i - spaceTimeTime z) +
          (η / 2) * ‖spaceTimeSpatial z - x₀ i‖ ^ 2)) := by
      have h1 := continuous_spaceTimeSpatial (β := α i)
      have h2 := continuous_spaceTimeTime (β := α i)
      fun_prop
    rw [show uTilde i = fun z ↦ u i (spaceTimeSpatial z) (spaceTimeTime z) +
        -(u i (x₀ i) (t₀ i) + a i * (spaceTimeTime z - t₀ i) +
          ⟪p i, spaceTimeSpatial z - x₀ i⟫ + (η / 2) * (t₀ i - spaceTimeTime z) +
          (η / 2) * ‖spaceTimeSpatial z - x₀ i‖ ^ 2) by ext z; simp only [uTilde]; ring]
    exact hu_comp.add (hc.upperSemicontinuous.upperSemicontinuousOn _)
  have hz₀_mem : ∀ i, z₀ i ∈ K i := fun i ↦
    ⟨⟨by simpa [z₀] using hx₀ i,
      by simpa only [z₀, spaceTimeSpatial_spaceTimePack] using mem_closedBall_self hρ_pos.le⟩,
     ⟨by simpa [z₀] using ht₀ i, by simp only [z₀, spaceTimeTime_spaceTimePack]; linarith,
      by simp only [z₀, spaceTimeTime_spaceTimePack]; exact le_rfl⟩⟩
  obtain ⟨M, hM_cl, hM_lo, hM_hi⟩ := crandallIshii_elliptic_of_quad_bound
    hK_comp hz₀_mem huTilde_usc (fun i ↦ by simp [uTilde, z₀]) (isSymm_liftSpatialMatrix hA)
    hκ (fun _ hzK ↦ parabolic_theorem_on_sums_quad_bound hρ_pos hρ_le_ρ₀ hδ hle hzK)
  rw [l2_opNorm_liftSpatialMatrix] at hM_lo
  obtain ⟨hX_lo, hX_hi⟩ := loewner_projSpatialMatrix
    (fun i ↦ isSymm_of_mem_ellipticSuperjetClosure (hM_cl i)) hA hM_lo hM_hi
  exact ⟨fun i ↦ projSpatialMatrix (M i),
    fun i ↦ parabolicSuperjet1Closure_unshift hρ_pos (hM_cl i), hX_lo, hX_hi⟩

end Helpers

/-! ### Part 3: Multi-Time One-Sided Parabolic Theorem on Sums -/

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
variable {Ω : ∀ i, Set (EuclideanSpace ℝ (α i))} {I : ι → Set ℝ}
variable {u : ∀ i, EuclideanSpace ℝ (α i) → ℝ → ℝ}
variable {x₀ p : ∀ i, EuclideanSpace ℝ (α i)} {t₀ a : ι → ℝ}
variable {A : Matrix (Σ i, α i) (Σ i, α i) ℝ} {κ : ℝ}

/-- **Multi-Time One-Sided Parabolic Theorem on Sums**:
given locally compact spatial domains `Ω i ⊆ EuclideanSpace ℝ (α i)`, intervals `I i ⊆ ℝ`
(`Set.OrdConnected`), and upper semicontinuous functions `u i` on `Ω i ×ˢ I i`, if
`(a, sigmaPack p, A)` lies in the multi-time one-sided parabolic superjet of
`(z, t) ↦ ∑ i, u i (sigmaUnpack z i) (t i)` at `(sigmaPack x₀, t₀)`, then for every `κ > 0`
there exist symmetric matrices `X i` with
`(a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)` and
`-(κ⁻¹ + ‖A‖) • 1 ≤ Matrix.blockDiagonal' X ≤ A + κ • A ^ 2`. -/
theorem parabolic_theorem_on_sums [∀ i, LocallyCompactSpace (Ω i)]
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hjet : (a, sigmaPack p, A) ∈
      parabolicSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) := by
  obtain ⟨hA, hjet_est⟩ := mem_parabolicSuperjet_iff.mp hjet
  choose ρx hρx_pos hρx_comp using fun i ↦
    exists_pos_isCompact_inter_closedBall_aux (hx₀ i) (inferInstance : LocallyCompactSpace (Ω i))
  choose ρt hρt_pos hρt_comp using fun i ↦
    exists_pos_isCompact_inter_Icc_of_ordConnected (hI i) (ht₀ i)
  choose XSeq hX_cl hX_lo hX_hi using fun m : ℕ ↦
    parabolic_theorem_on_sums_step hρx_pos hρx_comp hρt_pos hρt_comp hx₀ ht₀ hu hA hκ
      (by positivity : 0 < ((m : ℝ) + 1)⁻¹) hjet_est
  obtain ⟨φ, X, hφ, hX_lim, hX_lo_lim, hX_hi_lim⟩ := blockDiagonal'_tendsto_of_Icc hX_lo hX_hi
  refine ⟨X, fun i ↦ ?_, hX_lo_lim, hX_hi_lim⟩
  have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hX_shift : Tendsto (fun m ↦ XSeq (φ m) i + ((φ m : ℝ) + 1)⁻¹ • (1 : Matrix (α i) (α i) ℝ))
      atTop (𝓝 (X i)) := by
    simpa only [Function.comp_def, zero_smul, add_zero] using (hX_lim i).add
      ((hinv0.comp hφ.tendsto_atTop).smul (tendsto_const_nhds (x := (1 : Matrix (α i) (α i) ℝ))))
  exact mem_parabolicSuperjet1Closure_of_tendsto (fun _ ↦ le_rfl)
    (fun m ↦ hX_cl (φ m) i) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (by simpa only [Function.comp_def, zero_div, sub_zero] using
      tendsto_const_nhds.sub ((hinv0.comp hφ.tendsto_atTop).div_const 2))
    tendsto_const_nhds hX_shift

/-- Multi-time one-sided parabolic theorem on sums for compact spatial domains `Ω i`. -/
theorem parabolic_theorem_on_sums_of_isCompact (hΩ : ∀ i, IsCompact (Ω i))
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hjet : (a, sigmaPack p, A) ∈
      parabolicSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) :=
  let _ : ∀ i, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ i).isClosed.locallyCompactSpace
  parabolic_theorem_on_sums hI hx₀ ht₀ hu hjet hκ

/-- Multi-time one-sided parabolic theorem on sums for closed spatial domains `Ω i`. -/
theorem parabolic_theorem_on_sums_of_isClosed (hΩ : ∀ i, IsClosed (Ω i))
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hjet : (a, sigmaPack p, A) ∈
      parabolicSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) :=
  let _ : ∀ i, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ i).locallyCompactSpace
  parabolic_theorem_on_sums hI hx₀ ht₀ hu hjet hκ

/-- Multi-time one-sided parabolic theorem on sums for open spatial domains `Ω i`. -/
theorem parabolic_theorem_on_sums_of_isOpen (hΩ : ∀ i, IsOpen (Ω i))
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, UpperSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hjet : (a, sigmaPack p, A) ∈
      parabolicSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSuperjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      -((κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ)) ≤
        Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ A + κ • (A ^ 2) :=
  let _ : ∀ i, LocallyCompactSpace (Ω i) := fun i ↦ (hΩ i).locallyCompactSpace
  parabolic_theorem_on_sums hI hx₀ ht₀ hu hjet hκ

/-- Dual multi-time one-sided parabolic theorem on sums for lower semicontinuous functions and
parabolic subjets. -/
theorem parabolic_theorem_on_sums_subjet [∀ i, LocallyCompactSpace (Ω i)]
    (hI : ∀ i, (I i).OrdConnected) (hx₀ : ∀ i, x₀ i ∈ Ω i) (ht₀ : ∀ i, t₀ i ∈ I i)
    (hu : ∀ i, LowerSemicontinuousOn (Function.uncurry (u i)) (Ω i ×ˢ I i))
    (hjet : (a, sigmaPack p, A) ∈
      parabolicSubjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, u i (sigmaUnpack z i) (t i)) (sigmaPack x₀) t₀)
    (hκ : 0 < κ) :
    ∃ X : ∀ i, Matrix (α i) (α i) ℝ,
      (∀ i, (a i, p i, X i) ∈ parabolicSubjet1Closure (Ω i) (I i) (u i) (x₀ i) (t₀ i)) ∧
      A - κ • (A ^ 2) ≤ Matrix.blockDiagonal' X ∧
      Matrix.blockDiagonal' X ≤ (κ⁻¹ + ‖A‖) • (1 : Matrix (Σ i, α i) (Σ i, α i) ℝ) := by
  have hjet_neg : (-a, sigmaPack (-p), -A) ∈
      parabolicSuperjet {z | ∀ i, sigmaUnpack z i ∈ Ω i} {t | ∀ i, t i ∈ I i}
        (fun z t ↦ ∑ i, -(u i (sigmaUnpack z i) (t i))) (sigmaPack x₀) t₀ := by
    have hp : sigmaPack (-p) = -sigmaPack p := by
      ext ⟨i, j⟩; simp [sigmaPack_apply]
    have hf : (fun z (t : ι → ℝ) ↦ ∑ i, -(u i (sigmaUnpack z i) (t i))) =
        fun z t ↦ -(∑ i, u i (sigmaUnpack z i) (t i)) := by
      ext z t; rw [Finset.sum_neg_distrib]
    rw [hp, hf]; exact mem_parabolicSubjet_iff_neg.mp hjet
  have hu_neg : ∀ i,
      UpperSemicontinuousOn (Function.uncurry fun x t ↦ -u i x t) (Ω i ×ˢ I i) :=
    fun i ↦ (hu i).neg
  obtain ⟨Y, hY_cl, hY_lo, hY_hi⟩ := parabolic_theorem_on_sums hI hx₀ ht₀ hu_neg hjet_neg hκ
  refine ⟨fun i ↦ -Y i, fun i ↦ ?_, ?_, ?_⟩
  · exact mem_parabolicSubjet1Closure_iff_neg.mpr
      (by simpa only [Pi.neg_apply, neg_neg] using hY_cl i)
  · have hdiag : Matrix.blockDiagonal' (fun i ↦ -Y i) = -Matrix.blockDiagonal' Y := by
      ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
      · subst hij; simp [Matrix.blockDiagonal'_apply]
      · simp [Matrix.blockDiagonal'_apply, hij]
    rw [hdiag]
    have hhi' := neg_le_neg hY_hi
    simpa only [neg_sq, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using hhi'
  · have hdiag : Matrix.blockDiagonal' (fun i ↦ -Y i) = -Matrix.blockDiagonal' Y := by
      ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
      · subst hij; simp [Matrix.blockDiagonal'_apply]
      · simp [Matrix.blockDiagonal'_apply, hij]
    rw [hdiag]
    simpa only [norm_neg, neg_neg] using neg_le_neg hY_lo

end MainTheorems

/-! ### Part 4: Nontrivial `Fin 2` Non-Vacuity Witness -/

section Witness

/-- Nontrivial non-vacuity witness for `liftSpatialMatrix`, `l2_opNorm_liftSpatialMatrix`, and
`parabolic_theorem_on_sums` on `Fin 2 × EuclideanSpace ℝ (Fin 2)`. -/
theorem parabolic_theorem_on_sums_witness :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ x t ↦ t - ‖x‖ ^ 2
    let A : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ := -((2 : ℝ) • 1)
    ‖liftSpatialMatrix A‖ = ‖A‖ ∧
      ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i, ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), X i) ∈
          parabolicSuperjet1Closure Set.univ (Set.Ioc 0 2) (u i) 0 1) ∧
        -(((1 : ℝ)⁻¹ + ‖A‖) •
            (1 : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ)) ≤
          Matrix.blockDiagonal' X ∧
        Matrix.blockDiagonal' X ≤ A + (1 : ℝ) • (A ^ 2) := by
  intro u A
  refine ⟨l2_opNorm_liftSpatialMatrix A, ?_⟩
  have hu_cont : ∀ i : Fin 2, Continuous (Function.uncurry (u i)) := fun _ ↦ by
    change Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2 - ‖q.1‖ ^ 2); fun_prop
  have hjet : (fun _ : Fin 2 ↦ (1 : ℝ), sigmaPack (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)), A) ∈
      parabolicSuperjet {z | ∀ i : Fin 2, sigmaUnpack z i ∈ (Set.univ : Set _)}
        {t | ∀ i : Fin 2, t i ∈ Set.Ioc (0 : ℝ) 2}
        (fun z t ↦ ∑ i : Fin 2, u i (sigmaUnpack z i) (t i))
        (sigmaPack (0 : Fin 2 → EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 1) := by
    refine mem_parabolicSuperjet_iff.mpr ⟨(Matrix.isSymm_one.smul (2 : ℝ)).neg,
      fun ε hε ↦ ⟨1, zero_lt_one, fun z _ t _ htle _ _ ↦ ?_⟩⟩
    have hquad : z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = -2 * ‖z‖ ^ 2 := by
      simp only [A, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
        dotProduct_smul, smul_eq_mul]
      rw [show z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]
      ring
    have hsum_norm : ∑ i : Fin 2, ‖sigmaUnpack z i‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← norm_sq_sigmaPack, sigmaPack_sigmaUnpack]
    have hnonneg : 0 ≤ (∑ i : Fin 2, (1 - t i)) + ‖z‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (htle i)) (sq_nonneg _)
    simp only [u, sigmaPack_zero, sub_zero, inner_zero_left, sigmaUnpack_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), Finset.sum_sub_distrib, one_mul, add_zero, hquad, hsum_norm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hnonneg
    nlinarith
  exact parabolic_theorem_on_sums_of_isOpen (fun _ ↦ isOpen_univ) (fun _ ↦ Set.ordConnected_Ioc)
    (fun _ ↦ trivial) (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
    (fun i ↦ (hu_cont i).upperSemicontinuous.upperSemicontinuousOn _) hjet zero_lt_one

end Witness

end TauCeti.PDE
