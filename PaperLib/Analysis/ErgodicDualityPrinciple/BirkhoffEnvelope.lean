module

public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import Mathlib.Analysis.Subadditive
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.ErgodicDualityPrinciple.CesaroPotential
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Subadditive Birkhoff Gauges and Semi-Group Maximal Orbit Realization

This file connects the static cohomological ergodic envelopes of `OrderUnit` dynamically to the
finite-horizon Birkhoff sums and averages of positive unital operators and continuous maps on
compact spaces.

In the first part (`PositiveLinearMap`), for a positive linear operator `T : E →ₚ[ℝ] E` fixing an
order unit `u : E` in a nontrivial ordered real vector space `E`, we prove that the upper
order-unit gauges `n ↦ orderUnitSup u (birkhoffSum T id n f)` form a subadditive sequence. Using
the operator Cesàro potential from `CesaroPotential` together with Fekete's subadditive limit
theorem (`Subadditive.tendsto_lim`), we identify both the infimum over `n ≥ 1` and the `n → ∞`
limit of `orderUnitSup u (birkhoffAverage ℝ T id n f)` with `ergodicUpperEnvelope T u f` (and
symmetrically for `orderUnitInf` and `ergodicLowerEnvelope`), and deduce the abstract Lorentz
criterion for uniform Cesàro convergence to a scalar multiple of `u`.

In the second part (`ContinuousMap`), for a continuous self-map `τ : C(X, X)` on a nonempty compact
topological space `X` (without any separation axiom), a greedy block-concatenation argument yields
calibrated initial points `x_star, x_flat : X` whose Birkhoff averages satisfy
`ergodicUpperEnvelope (koopman τ) 1 f ≤ birkhoffAverage ℝ τ f n x_star` and
`birkhoffAverage ℝ τ f n x_flat ≤ ergodicLowerEnvelope (koopman τ) 1 f` at every horizon `n ≥ 1`
while converging to those envelopes as `n → ∞`. As consequences, we establish pointwise `limsup`
and `liminf` variational formulas (with explicit `IsBoundedUnder` and `IsCoboundedUnder` guards)
and prove the equivalence of uniform Cesàro convergence to a constant, pointwise Cesàro
convergence to a constant, collapse of the lower and upper ergodic envelopes, and uniform
coboundary approximation.

## Main declarations

* `PositiveLinearMap.subadditive_orderUnitSup_birkhoffSum`: subadditivity of
  `n ↦ orderUnitSup u (birkhoffSum T id n f)`.
* `PositiveLinearMap.ergodicUpperEnvelope_le_orderUnitSup_birkhoffAverage`,
  `PositiveLinearMap.sInf_orderUnitSup_birkhoffAverage_eq_ergodicUpperEnvelope`,
  `PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage`: finite-horizon lower bound, infimum
  formula, and Fekete limit theorem for upper Birkhoff gauges.
* `PositiveLinearMap.orderUnitInf_birkhoffAverage_le_ergodicLowerEnvelope`,
  `PositiveLinearMap.sSup_orderUnitInf_birkhoffAverage_eq_ergodicLowerEnvelope`,
  `PositiveLinearMap.tendsto_orderUnitInf_birkhoffAverage`: symmetric results for lower Birkhoff
  gauges and `ergodicLowerEnvelope`.
* `PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage_sub_iff`: abstract Lorentz criterion
  characterizing uniform gauge convergence to `c • u` via `T`-invariant states.
* `ContinuousMap.birkhoffSum_koopman_apply`, `ContinuousMap.birkhoffAverage_koopman_apply`:
  evaluation of Koopman Birkhoff sums and averages as pointwise orbit sums and averages.
* `ContinuousMap.exists_forall_le_birkhoffAverage_and_tendsto`,
  `ContinuousMap.exists_forall_birkhoffAverage_le_and_tendsto`: calibrated maximal and minimal
  initial points on a nonempty compact space.
* `ContinuousMap.norm_birkhoffAverage_le_norm`, `ContinuousMap.isBoundedUnder_birkhoffAverage`,
  `ContinuousMap.isCoboundedUnder_birkhoffAverage`: uniform norm bound and filter boundedness and
  coboundedness guards for pointwise Birkhoff averages.
* `ContinuousMap.ergodicUpperEnvelope_koopman_eq_sInf_ciSup`,
  `ContinuousMap.ergodicUpperEnvelope_koopman_eq_sInf_birkhoffAverage`,
  `ContinuousMap.tendsto_ciSup_birkhoffAverage`,
  `ContinuousMap.ergodicUpperEnvelope_koopman_eq_sSup_limsup_birkhoffAverage`,
  `ContinuousMap.ergodicLowerEnvelope_koopman_eq_sSup_ciInf`,
  `ContinuousMap.ergodicLowerEnvelope_koopman_eq_sSup_birkhoffAverage`,
  `ContinuousMap.tendsto_ciInf_birkhoffAverage`,
  `ContinuousMap.ergodicLowerEnvelope_koopman_eq_sInf_liminf_birkhoffAverage`: topological and
  pointwise `limsup`/`liminf` variational formulas for Koopman envelopes.
* `ContinuousMap.tendstoUniformly_birkhoffAverage_iff_forall_tendsto`,
  `ContinuousMap.tendstoUniformly_birkhoffAverage_iff_ergodicEnvelopes_eq`,
  `ContinuousMap.tendstoUniformly_birkhoffAverage_iff_forall_coboundary_approx`: equivalence of
  uniform Cesàro convergence, pointwise Cesàro convergence, envelope collapse, and uniform
  coboundary approximation.
* `PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage_id_prod_fst`,
  `PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage_swap_prod_fst`,
  `ContinuousMap.exists_tendstoUniformly_birkhoffAverage_bool_not`,
  `ContinuousMap.exists_not_tendstoUniformly_birkhoffAverage_bool_id`: concrete non-vacuity and
  non-tautology witnesses on `ℝ × ℝ` and `Bool`.
-/

public section

/-! ### Order-unit subadditive Birkhoff-gauge duality -/

namespace PositiveLinearMap

section IterateHelpers

private lemma iterate_map_unit {E : Type*} [AddCommMonoid E] [PartialOrder E] [Module ℝ E]
    {T : E →ₚ[ℝ] E} {u : E} (hTu : T u = u) (n : ℕ) : (T^[n]) u = u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hTu]

private lemma iterate_mono {E : Type*} [AddCommMonoid E] [PartialOrder E] [Module ℝ E]
    (T : E →ₚ[ℝ] E) (n : ℕ) : Monotone (T^[n]) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih =>
    intro x y hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact OrderHomClass.mono T (ih hxy)

private lemma iterate_map_add {E : Type*} [AddCommMonoid E] [PartialOrder E] [Module ℝ E]
    (T : E →ₚ[ℝ] E) (n : ℕ) (x y : E) : (T^[n]) (x + y) = (T^[n]) x + (T^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_map_smul {E : Type*} [AddCommMonoid E] [PartialOrder E] [Module ℝ E]
    (T : E →ₚ[ℝ] E) (n : ℕ) (c : ℝ) (x : E) : (T^[n]) (c • x) = c • (T^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

private lemma iterate_map_birkhoffSum_id {E : Type*} [AddCommMonoid E] [PartialOrder E]
    [Module ℝ E] (T : E →ₚ[ℝ] E) (m n : ℕ) (x : E) :
    (T^[m]) (birkhoffSum T _root_.id n x) = birkhoffSum T _root_.id n ((T^[m]) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_birkhoffSum]
    exact (birkhoffSum_comp_apply T _root_.id n ((T^[m]) x)).trans
      (congrArg (birkhoffSum T _root_.id n) (Function.iterate_succ_apply' T m x).symm)

private lemma iterate_map_neg {E : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    (T : E →ₚ[ℝ] E) (n : ℕ) (x : E) : (T^[n]) (-x) = -(T^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_neg]

private lemma iterate_map_sub {E : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    (T : E →ₚ[ℝ] E) (n : ℕ) (x y : E) : (T^[n]) (x - y) = (T^[n]) x - (T^[n]) y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma birkhoffAverage_id_neg {E : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    (T : E →ₚ[ℝ] E) (n : ℕ) (f : E) :
    birkhoffAverage ℝ T _root_.id n (-f) = -birkhoffAverage ℝ T _root_.id n f := by
  rw [birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum]
  simp only [id_eq, iterate_map_neg, Finset.sum_neg_distrib, smul_neg]

end IterateHelpers

section BirkhoffGaugeDuality

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [Nontrivial E]

private lemma orderUnitSup_map_le {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u) (hTu : T u = u)
    (x : E) : orderUnitSup u (T x) ≤ orderUnitSup u x := by
  rw [orderUnitSup_def u x]
  refine le_csInf (nonempty_upperBounds_orderUnit hu x) fun c hc ↦ orderUnitSup_le_of_le hu ?_
  calc
    T x ≤ T (c • u) := OrderHomClass.mono T hc
    _ = c • u := by rw [map_smul, hTu]

private lemma orderUnitSup_iterate_le {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u) (hTu : T u = u)
    (m : ℕ) (x : E) : orderUnitSup u ((T^[m]) x) ≤ orderUnitSup u x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (orderUnitSup_map_le hu hTu ((T^[m]) x)).trans ih

private lemma orderUnitSup_birkhoffAverage_eq_div (T : E →ₚ[ℝ] E) {u : E} (hu : IsOrderUnit u)
    (f : E) (n : ℕ) :
    orderUnitSup u (birkhoffAverage ℝ T _root_.id n f) =
      orderUnitSup u (birkhoffSum T _root_.id n f) / (n : ℝ) := by
  rw [birkhoffAverage, orderUnitSup_smul_of_nonneg hu (inv_nonneg.mpr (Nat.cast_nonneg n)),
    inv_mul_eq_div]

/-- For a positive linear operator `T : E →ₚ[ℝ] E` fixing an order unit `u`, the sequence of upper
order-unit gauges `n ↦ orderUnitSup u (birkhoffSum T _root_.id n f)` is subadditive on `ℕ`. -/
theorem subadditive_orderUnitSup_birkhoffSum {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u)
    (hTu : T u = u) (f : E) :
    Subadditive (fun n ↦ orderUnitSup u (birkhoffSum T _root_.id n f)) := by
  intro m n
  calc
    orderUnitSup u (birkhoffSum T _root_.id (m + n) f)
        = orderUnitSup u (birkhoffSum T _root_.id m f + (T^[m]) (birkhoffSum T _root_.id n f)) := by
          rw [birkhoffSum_add_right_apply, iterate_map_birkhoffSum_id]
    _ ≤ orderUnitSup u (birkhoffSum T _root_.id m f) +
          orderUnitSup u ((T^[m]) (birkhoffSum T _root_.id n f)) :=
        orderUnitSup_add_le hu _ _
    _ ≤ orderUnitSup u (birkhoffSum T _root_.id m f) +
          orderUnitSup u (birkhoffSum T _root_.id n f) := by
        gcongr
        exact orderUnitSup_iterate_le hu hTu m _

/-- At every positive horizon `n ≠ 0`, the cohomological upper envelope `ergodicUpperEnvelope T u f`
is bounded above by `orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)`. -/
theorem ergodicUpperEnvelope_le_orderUnitSup_birkhoffAverage {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) {n : ℕ} (hn : n ≠ 0) :
    ergodicUpperEnvelope T u f ≤ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f) := by
  let g : E := cesaroPotential ℝ T _root_.id n f
  have hcesaro : f + T g - g = birkhoffAverage ℝ T _root_.id n f :=
    LinearMap.add_map_cesaroPotential_sub_eq_birkhoffAverage T.toLinearMap
      (Nat.cast_ne_zero.mpr hn) f
  have hbdd : BddBelow ((fun h : E ↦ orderUnitSup u (f + T h - h)) '' Set.univ) := by
    refine ⟨ergodicUpperEnvelope T u f, ?_⟩
    rintro _ ⟨h, -, rfl⟩
    rw [← ergodicUpperEnvelope_add_coboundary f h]
    exact ergodicUpperEnvelope_le_orderUnitSup hu hTu _
  rw [ergodicUpperEnvelope_eq_sInf_orderUnitSup hu hTu f, ← hcesaro]
  exact csInf_le hbdd ⟨g, Set.mem_univ g, rfl⟩

/-- The infimum of `orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)` over all `n ≥ 1` coincides
with `ergodicUpperEnvelope T u f`. -/
theorem sInf_orderUnitSup_birkhoffAverage_eq_ergodicUpperEnvelope {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    sInf ((fun n : ℕ ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)) '' Set.Ici 1) =
      ergodicUpperEnvelope T u f := by
  set S : Set ℝ := (fun n : ℕ ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)) '' Set.Ici 1
  have hSne : S.Nonempty := ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨ergodicUpperEnvelope T u f, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact ergodicUpperEnvelope_le_orderUnitSup_birkhoffAverage hu hTu f
      (Nat.one_le_iff_ne_zero.mp hn)
  refine le_antisymm ?_ ?_
  · rw [ergodicUpperEnvelope_def]
    refine le_csInf (nonempty_subsolutions hu f) ?_
    rintro c ⟨g, hg⟩
    obtain ⟨K, -, hKg_lo, hKg_hi⟩ := hu.exists_abs_le g
    have htelescope : ∀ m : ℕ, birkhoffSum T _root_.id m f + (T^[m]) g - g ≤ ((m : ℝ) * c) • u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (T^[m]) f + (T^[m + 1]) g - (T^[m]) g ≤ c • u := by
          have h := iterate_mono T m hg
          rwa [iterate_map_sub, iterate_map_add, ← Function.iterate_succ_apply T m g,
            iterate_map_smul, iterate_map_unit hTu] at h
        calc
          birkhoffSum T _root_.id (m + 1) f + (T^[m + 1]) g - g
              = (birkhoffSum T _root_.id m f + (T^[m]) g - g) +
                  ((T^[m]) f + (T^[m + 1]) g - (T^[m]) g) := by
                rw [birkhoffSum_succ_apply, id_eq]; abel
          _ ≤ ((m : ℝ) * c) • u + c • u := add_le_add ih hstep
          _ = (((m + 1 : ℕ) : ℝ) * c) • u := by
                rw [Nat.cast_add, Nat.cast_one, add_one_mul, add_smul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 * K) / ε)
    let n : ℕ := k + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hTng : -K • u ≤ (T^[n]) g := by
      have h := iterate_mono T n hKg_lo
      rwa [iterate_map_smul, iterate_map_unit hTu] at h
    have hdiff : g - (T^[n]) g ≤ (2 * K) • u := by
      calc
        g - (T^[n]) g ≤ K • u - (-K • u) := sub_le_sub hKg_hi hTng
        _ = (2 * K) • u := by rw [neg_smul, sub_neg_eq_add, ← add_smul, two_mul]
    have hsum_le : birkhoffSum T _root_.id n f ≤ ((n : ℝ) * c + 2 * K) • u := by
      calc
        birkhoffSum T _root_.id n f
            = (birkhoffSum T _root_.id n f + (T^[n]) g - g) + (g - (T^[n]) g) := by abel
        _ ≤ ((n : ℝ) * c) • u + (2 * K) • u := add_le_add (htelescope n) hdiff
        _ = ((n : ℝ) * c + 2 * K) • u := (add_smul _ _ _).symm
    have havg_le : birkhoffAverage ℝ T _root_.id n f ≤ (c + 2 * K / (n : ℝ)) • u := by
      rw [birkhoffAverage]
      calc
        (n : ℝ)⁻¹ • birkhoffSum T _root_.id n f
            ≤ (n : ℝ)⁻¹ • (((n : ℝ) * c + 2 * K) • u) :=
              smul_le_smul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = (c + 2 * K / (n : ℝ)) • u := by
              rw [smul_smul]; congr 1; field_simp [hn_pos.ne']
    have hlt_eps : 2 * K / (n : ℝ) ≤ ε := by
      have hkn : (2 * K) / ε < (n : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
      have hmul : 2 * K < ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp hkn]
      exact (div_le_iff₀ hn_pos).mpr hmul.le
    calc
      sInf S ≤ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f) :=
        csInf_le hSbdd ⟨n, hn1, rfl⟩
      _ ≤ c + 2 * K / (n : ℝ) := orderUnitSup_le_of_le hu havg_le
      _ ≤ c + ε := by linarith
  · refine le_csInf hSne ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ergodicUpperEnvelope_le_orderUnitSup_birkhoffAverage hu hTu f
      (Nat.one_le_iff_ne_zero.mp hn)

/-- Fekete convergence for order-unit Birkhoff gauges: as `n → ∞`,
`orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)` converges to `ergodicUpperEnvelope T u f`. -/
theorem tendsto_orderUnitSup_birkhoffAverage {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u)
    (hTu : T u = u) (f : E) :
    Filter.Tendsto (fun n ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)) Filter.atTop
      (nhds (ergodicUpperEnvelope T u f)) := by
  have hsub := subadditive_orderUnitSup_birkhoffSum hu hTu f
  have hfun :
      (fun n ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f)) =
        fun n ↦ orderUnitSup u (birkhoffSum T _root_.id n f) / (n : ℝ) :=
    funext (orderUnitSup_birkhoffAverage_eq_div T hu f)
  have hbdd : BddBelow (Set.range fun n ↦
      orderUnitSup u (birkhoffSum T _root_.id n f) / (n : ℝ)) := by
    refine ⟨min 0 (ergodicUpperEnvelope T u f), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · dsimp only
      rw [← orderUnitSup_birkhoffAverage_eq_div T hu f n]
      exact (min_le_right _ _).trans
        (ergodicUpperEnvelope_le_orderUnitSup_birkhoffAverage hu hTu f hn)
  have hlim : hsub.lim = ergodicUpperEnvelope T u f := by
    rw [Subadditive.lim, ← hfun]
    exact sInf_orderUnitSup_birkhoffAverage_eq_ergodicUpperEnvelope hu hTu f
  rw [hfun, ← hlim]
  exact hsub.tendsto_lim hbdd

/-- At every positive horizon `n ≠ 0`, `orderUnitInf u (birkhoffAverage ℝ T _root_.id n f)` is
bounded above by `ergodicLowerEnvelope T u f`. -/
theorem orderUnitInf_birkhoffAverage_le_ergodicLowerEnvelope {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) {n : ℕ} (hn : n ≠ 0) :
    orderUnitInf u (birkhoffAverage ℝ T _root_.id n f) ≤ ergodicLowerEnvelope T u f := by
  rw [orderUnitInf_eq_neg_orderUnitSup_neg, ← birkhoffAverage_id_neg,
    ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg]
  exact neg_le_neg (ergodicUpperEnvelope_le_orderUnitSup_birkhoffAverage hu hTu (-f) hn)

/-- The supremum of `orderUnitInf u (birkhoffAverage ℝ T _root_.id n f)` over all `n ≥ 1` coincides
with `ergodicLowerEnvelope T u f`. -/
theorem sSup_orderUnitInf_birkhoffAverage_eq_ergodicLowerEnvelope {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) :
    sSup ((fun n : ℕ ↦ orderUnitInf u (birkhoffAverage ℝ T _root_.id n f)) '' Set.Ici 1) =
      ergodicLowerEnvelope T u f := by
  rw [ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg,
    ← sInf_orderUnitSup_birkhoffAverage_eq_ergodicUpperEnvelope hu hTu (-f),
    Real.sInf_def, neg_neg]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_neg, orderUnitInf_eq_neg_orderUnitSup_neg,
    birkhoffAverage_id_neg]
  exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, h ▸ (neg_neg _).symm⟩, fun ⟨n, hn, hr⟩ ↦ ⟨n, hn, by linarith⟩⟩

/-- As `n → ∞`, `orderUnitInf u (birkhoffAverage ℝ T _root_.id n f)` converges to
`ergodicLowerEnvelope T u f`. -/
theorem tendsto_orderUnitInf_birkhoffAverage {T : E →ₚ[ℝ] E} {u : E} (hu : IsOrderUnit u)
    (hTu : T u = u) (f : E) :
    Filter.Tendsto (fun n ↦ orderUnitInf u (birkhoffAverage ℝ T _root_.id n f)) Filter.atTop
      (nhds (ergodicLowerEnvelope T u f)) := by
  have hfun :
      (fun n ↦ orderUnitInf u (birkhoffAverage ℝ T _root_.id n f)) =
        fun n ↦ -orderUnitSup u (birkhoffAverage ℝ T _root_.id n (-f)) := by
    ext n
    rw [orderUnitInf_eq_neg_orderUnitSup_neg, birkhoffAverage_id_neg]
  rw [hfun, ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg]
  exact (tendsto_orderUnitSup_birkhoffAverage hu hTu (-f)).neg

/-- Abstract Lorentz uniform-convergence criterion: both one-sided upper order-unit gauges
`orderUnitSup u (birkhoffAverage ℝ T _root_.id n f - c • u)` and
`orderUnitSup u (c • u - birkhoffAverage ℝ T _root_.id n f)` converge to `0` as `n → ∞` if and
only if every `T`-invariant state assigns the value `c` to `f`. -/
theorem tendsto_orderUnitSup_birkhoffAverage_sub_iff {T : E →ₚ[ℝ] E} {u : E}
    (hu : IsOrderUnit u) (hTu : T u = u) (f : E) (c : ℝ) :
    (Filter.Tendsto (fun n ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f - c • u))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ orderUnitSup u (c • u - birkhoffAverage ℝ T _root_.id n f))
        Filter.atTop (nhds 0)) ↔
      ∀ φ : E →ₚ[ℝ] ℝ, IsInvariantState T u φ → φ f = c := by
  have hfun₁ :
      (fun n ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f - c • u)) =
        fun n ↦ orderUnitSup u (birkhoffAverage ℝ T _root_.id n f) - c := by
    ext n
    rw [sub_eq_add_neg, ← neg_smul, orderUnitSup_add_smul_self hu, sub_eq_add_neg]
  have hfun₂ :
      (fun n ↦ orderUnitSup u (c • u - birkhoffAverage ℝ T _root_.id n f)) =
        fun n ↦ c - orderUnitInf u (birkhoffAverage ℝ T _root_.id n f) := by
    ext n
    rw [sub_eq_neg_add, orderUnitSup_add_smul_self hu, orderUnitInf_eq_neg_orderUnitSup_neg,
      sub_neg_eq_add, add_comm]
  have ht₁ := (tendsto_orderUnitSup_birkhoffAverage hu hTu f).sub_const c
  have ht₂ := (tendsto_const_nhds (x := c)).sub (tendsto_orderUnitInf_birkhoffAverage hu hTu f)
  rw [hfun₁, hfun₂, forall_isInvariantState_apply_eq_iff hu hTu f c]
  constructor
  · rintro ⟨h₁, h₂⟩
    have heq₁ : ergodicUpperEnvelope T u f - c = 0 := tendsto_nhds_unique ht₁ h₁
    have heq₂ : c - ergodicLowerEnvelope T u f = 0 := tendsto_nhds_unique ht₂ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by simpa [hhi] using ht₁, by simpa [hlo] using ht₂⟩

end BirkhoffGaugeDuality

end PositiveLinearMap

/-! ### Semi-group maximal orbit realization on compact spaces -/

namespace ContinuousMap

section KoopmanBirkhoff

variable {X : Type*} [TopologicalSpace X]

private lemma koopman_iterate_apply (τ : C(X, X)) (k : ℕ) (f : C(X, ℝ)) (x : X) :
    ((koopman τ)^[k] f) x = f (τ^[k] x) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, koopman_apply, ← Function.iterate_succ_apply' τ k x]

/-- Pointwise evaluation of the operator Birkhoff sum of `koopman τ` on `C(X, ℝ)` coincides with
the dynamical Birkhoff sum along `τ`. -/
@[simp, grind =]
theorem birkhoffSum_koopman_apply (τ : C(X, X)) (f : C(X, ℝ)) (n : ℕ) (x : X) :
    birkhoffSum (koopman τ) _root_.id n f x = birkhoffSum τ f n x := by
  simp [birkhoffSum, koopman_iterate_apply]

/-- Pointwise evaluation of the operator Birkhoff average of `koopman τ` on `C(X, ℝ)` coincides
with the dynamical Birkhoff average along `τ`. -/
@[simp, grind =]
theorem birkhoffAverage_koopman_apply (τ : C(X, X)) (f : C(X, ℝ)) (n : ℕ) (x : X) :
    birkhoffAverage ℝ (koopman τ) _root_.id n f x = birkhoffAverage ℝ τ f n x := by
  simp [birkhoffAverage, birkhoffSum_koopman_apply]

end KoopmanBirkhoff

section BoundednessGuards

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Pointwise Birkhoff averages of `f : C(X, ℝ)` along `τ : C(X, X)` on a compact space are
uniformly bounded in norm by `‖f‖` at every horizon `n : ℕ`. -/
theorem norm_birkhoffAverage_le_norm (τ : C(X, X)) (f : C(X, ℝ)) (n : ℕ) (x : X) :
    ‖birkhoffAverage ℝ τ f n x‖ ≤ ‖f‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [birkhoffAverage, birkhoffSum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc
      (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, f (τ^[k] x)‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖f (τ^[k] x)‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ‖f‖ := by
            gcongr with k; exact f.norm_coe_le_norm _
      _ = ‖f‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

/-- Filter boundedness guard (both above and below on `Filter.atTop`) for the pointwise Birkhoff
averages `n ↦ birkhoffAverage ℝ τ f n x` on a compact space `X`. -/
theorem isBoundedUnder_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) (x : X) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ birkhoffAverage ℝ τ f n x) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ birkhoffAverage ℝ τ f n x) := by
  refine ⟨Filter.isBoundedUnder_of ⟨‖f‖, fun n ↦ ?_⟩,
    Filter.isBoundedUnder_of ⟨-‖f‖, fun n ↦ ?_⟩⟩
  · exact (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_birkhoffAverage_le_norm τ f n x)
  · have h := norm_birkhoffAverage_le_norm τ f n x
    rw [Real.norm_eq_abs, abs_le] at h
    exact h.1

/-- Filter coboundedness guard (both `≤` and `≥` on `Filter.atTop`) for the pointwise Birkhoff
averages `n ↦ birkhoffAverage ℝ τ f n x` on a compact space `X`. -/
theorem isCoboundedUnder_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) (x : X) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ birkhoffAverage ℝ τ f n x) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ birkhoffAverage ℝ τ f n x) := by
  obtain ⟨hle, hge⟩ := isBoundedUnder_birkhoffAverage τ f x
  exact ⟨hge.isCobounded_le, hle.isCobounded_ge⟩

/-- Greedy block-concatenation estimate: if every point `y : X` admits an orbit block of length
`1 ≤ m ≤ N + 1` with `birkhoffSum τ g m y ≤ -ε` (`ε > 0`), then every `n`-step Birkhoff sum of `g`
is bounded above uniformly by `((N + 1 - n) / (N + 1)) * ε + (N + 1) * ‖g‖`. -/
private lemma birkhoffSum_le_of_forall_exists_le_neg (τ : C(X, X)) (g : C(X, ℝ)) {N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hstep : ∀ y : X, ∃ m : ℕ, 1 ≤ m ∧ m ≤ N + 1 ∧ birkhoffSum τ g m y ≤ -ε)
    (n : ℕ) (x : X) :
    birkhoffSum τ g n x ≤
      (((N + 1 : ℕ) : ℝ) - (n : ℝ)) / ((N + 1 : ℕ) : ℝ) * ε + ((N + 1 : ℕ) : ℝ) * ‖g‖ := by
  let L : ℝ := (N + 1 : ℕ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (Nat.succ_pos N)
  change birkhoffSum τ g n x ≤ (L - (n : ℝ)) / L * ε + L * ‖g‖
  refine Nat.strong_induction_on n (fun n ih x ↦ ?_) x
  by_cases hnL : n < N + 1
  · have hn_le_L : (n : ℝ) ≤ L := by
      change (n : ℝ) ≤ (N + 1 : ℕ)
      exact_mod_cast hnL.le
    have hnonneg : 0 ≤ (L - (n : ℝ)) / L * ε :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hn_le_L) hL_pos.le) hε.le
    have htriv : birkhoffSum τ g n x ≤ L * ‖g‖ := by
      calc
        birkhoffSum τ g n x = ∑ k ∈ Finset.range n, g (τ^[k] x) := rfl
        _ ≤ ∑ _k ∈ Finset.range n, ‖g‖ := Finset.sum_le_sum fun _ _ ↦ g.apply_le_norm _
        _ = (n : ℝ) * ‖g‖ := by simp
        _ ≤ L * ‖g‖ := mul_le_mul_of_nonneg_right hn_le_L (norm_nonneg g)
    linarith
  · have hLn : N + 1 ≤ n := Nat.le_of_not_lt hnL
    obtain ⟨m, hm1, hmN, hmsum⟩ := hstep x
    have hmn : m ≤ n := hmN.trans hLn
    have hsub_lt : n - m < n := by omega
    have hn_split : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
    have hm_le_L : (m : ℝ) ≤ L := by
      change (m : ℝ) ≤ (N + 1 : ℕ)
      exact_mod_cast hmN
    have hm_div : ((m : ℝ) / L - 1) * ε ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(div_le_one hL_pos).mpr hm_le_L]) hε.le
    have htail := ih (n - m) hsub_lt (τ^[m] x)
    rw [Nat.cast_sub hmn] at htail
    have hid :
        -ε + ((L - ((n : ℝ) - (m : ℝ))) / L * ε + L * ‖g‖) =
          (L - (n : ℝ)) / L * ε + L * ‖g‖ + ((m : ℝ) / L - 1) * ε := by
      field_simp [hL_pos.ne']; ring
    calc
      birkhoffSum τ g n x
          = birkhoffSum τ g m x + birkhoffSum τ g (n - m) (τ^[m] x) := by
            conv_lhs => rw [hn_split]
            exact birkhoffSum_add_right_apply τ g m (n - m) x
      _ ≤ -ε + ((L - ((n : ℝ) - (m : ℝ))) / L * ε + L * ‖g‖) := add_le_add hmsum htail
      _ = (L - (n : ℝ)) / L * ε + L * ‖g‖ + ((m : ℝ) / L - 1) * ε := hid
      _ ≤ (L - (n : ℝ)) / L * ε + L * ‖g‖ := by linarith

end BoundednessGuards

section OrbitRealization

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

/-- Nonemptiness of each finite-horizon calibrated closed set
`⋂ m ∈ Finset.Icc 1 (N + 1), {x | 0 ≤ birkhoffSum τ g m x}` whenever
`orderUnitSup 1 (birkhoffAverage ℝ (koopman τ) id n g) → 0`. -/
private lemma nonempty_biInter_birkhoffSum_nonneg (τ : C(X, X)) (g : C(X, ℝ))
    (htendsto :
      Filter.Tendsto
        (fun n ↦ orderUnitSup (1 : C(X, ℝ)) (birkhoffAverage ℝ (koopman τ) _root_.id n g))
        Filter.atTop (nhds 0))
    (N : ℕ) :
    (⋂ m ∈ Finset.Icc 1 (N + 1), {x : X | 0 ≤ birkhoffSum τ g m x}).Nonempty := by
  let K : Set X := ⋂ m ∈ Finset.Icc 1 (N + 1), {x : X | 0 ≤ birkhoffSum τ g m x}
  change K.Nonempty
  by_contra hK_empty
  rw [Set.not_nonempty_iff_eq_empty] at hK_empty
  have hsum_cont : ∀ m : ℕ, Continuous (fun x : X ↦ birkhoffSum τ g m x) := by
    intro m
    let sm : C(X, ℝ) := birkhoffSum (koopman τ) _root_.id m g
    have hfun : (fun x : X ↦ birkhoffSum τ g m x) = ⇑sm :=
      funext fun x ↦ (birkhoffSum_koopman_apply τ g m x).symm
    rw [hfun]
    exact sm.continuous
  have hIcc : (Finset.Icc 1 (N + 1)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 N⟩⟩
  let F : X → ℝ := fun x ↦ (Finset.Icc 1 (N + 1)).inf' hIcc (fun m ↦ birkhoffSum τ g m x)
  have hF_cont : Continuous F := Continuous.finset_inf'_apply hIcc fun m _ ↦ hsum_cont m
  obtain ⟨x_max, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.continuousOn
  have hneg_all : ∀ y : X, ∃ m ∈ Finset.Icc 1 (N + 1), birkhoffSum τ g m y < 0 := by
    intro y
    have hy : y ∉ K := by simp [hK_empty]
    obtain ⟨m, hm1, hmN, hlt⟩ : ∃ m, 1 ≤ m ∧ m ≤ N + 1 ∧ birkhoffSum τ g m y < 0 := by
      simpa [K] using hy
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hlt⟩
  let ε : ℝ := -F x_max
  have hε : 0 < ε := neg_pos.mpr ((Finset.inf'_lt_iff hIcc).mpr (hneg_all x_max))
  have hstep : ∀ y : X, ∃ m : ℕ, 1 ≤ m ∧ m ≤ N + 1 ∧ birkhoffSum τ g m y ≤ -ε := by
    intro y
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' hIcc (fun m ↦ birkhoffSum τ g m y)
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hFy : F y ≤ -ε := by linarith [isMaxOn_iff.mp hmax y trivial]
    exact ⟨m, hm1, hmN, hmeq ▸ hFy⟩
  let L : ℝ := (N + 1 : ℕ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (Nat.succ_pos N)
  have h2L : 0 < 2 * L := by positivity
  have hhalf_neg : -ε / (2 * L) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hε) h2L
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htendsto).1 _ hhalf_neg)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * L * (ε + L * ‖g‖) / ε)
  let n : ℕ := max N₀ (N₁ + 1)
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos N₁) (le_max_right _ _))
  have hn_gt_thresh : 2 * L * (ε + L * ‖g‖) / ε < (n : ℝ) := by
    have h1 : (N₁ : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self N₁) (le_max_right _ _)
    exact hN₁.trans h1
  have hrem_lt : (ε + L * ‖g‖) / (n : ℝ) < ε / (2 * L) := by
    rw [div_lt_div_iff₀ hn_pos h2L]
    linarith [(div_lt_iff₀ hε).mp hn_gt_thresh]
  have havg_bound :
      birkhoffAverage ℝ (koopman τ) _root_.id n g ≤ (-ε / (2 * L)) • (1 : C(X, ℝ)) := by
    rw [ContinuousMap.le_def]
    intro x
    rw [birkhoffAverage_koopman_apply, birkhoffAverage]
    simp only [smul_eq_mul, FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, mul_one]
    have hgx := birkhoffSum_le_of_forall_exists_le_neg τ g hε hstep n x
    have hmul := mul_le_mul_of_nonneg_left hgx (inv_nonneg.mpr hn_pos.le)
    have halg : (n : ℝ)⁻¹ * ((L - (n : ℝ)) / L * ε + L * ‖g‖) =
        -ε / L + (ε + L * ‖g‖) / (n : ℝ) := by field_simp [hn_pos.ne', hL_pos.ne']; ring
    have hfrac : -ε / L + ε / (2 * L) = -ε / (2 * L) := by field_simp [hL_pos.ne']; ring
    linarith
  have hsup_le := orderUnitSup_le_of_le isOrderUnit_one havg_bound
  linarith [hN₀ n (le_max_left _ _)]

/-- **Semi-group maximal orbit realization (upper envelope)**: on any nonempty compact topological
space `X`, every `f : C(X, ℝ)` admits an initial point `x_star : X` whose finite Birkhoff averages
along `τ : C(X, X)` satisfy
`PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f ≤ birkhoffAverage ℝ τ f n x_star` for every
`n ≠ 0` and converge to `PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f` as `n → ∞`. -/
theorem exists_forall_le_birkhoffAverage_and_tendsto (τ : C(X, X)) (f : C(X, ℝ)) :
    ∃ x_star : X,
      (∀ n : ℕ, n ≠ 0 →
        PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f ≤ birkhoffAverage ℝ τ f n x_star) ∧
      Filter.Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x_star) Filter.atTop
        (nhds (PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f)) := by
  let β : ℝ := PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f
  let f' : C(X, ℝ) := f - β • 1
  have hβ_f' : PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f' = 0 := by
    have hsub : f' = f + (-β) • (1 : C(X, ℝ)) := by
      change f - β • 1 = f + (-β) • (1 : C(X, ℝ))
      rw [sub_eq_add_neg, neg_smul]
    rw [hsub, PositiveLinearMap.ergodicUpperEnvelope_add_smul_unit isOrderUnit_one (koopman_one τ),
      add_neg_cancel]
  have htendsto_f' :
      Filter.Tendsto
        (fun n ↦ orderUnitSup (1 : C(X, ℝ)) (birkhoffAverage ℝ (koopman τ) _root_.id n f'))
        Filter.atTop (nhds 0) := by
    rw [← hβ_f']
    exact PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage isOrderUnit_one (koopman_one τ) f'
  let K : ℕ → Set X := fun N ↦ ⋂ m ∈ Finset.Icc 1 (N + 1), {x : X | 0 ≤ birkhoffSum τ f' m x}
  have hsum_cont : ∀ m : ℕ, Continuous (fun x : X ↦ birkhoffSum τ f' m x) := by
    intro m
    let sm : C(X, ℝ) := birkhoffSum (koopman τ) _root_.id m f'
    have hfun : (fun x : X ↦ birkhoffSum τ f' m x) = ⇑sm :=
      funext fun x ↦ (birkhoffSum_koopman_apply τ f' m x).symm
    rw [hfun]
    exact sm.continuous
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun N ↦
    isClosed_biInter fun m _ ↦ isClosed_Ici.preimage (hsum_cont m)
  have hK_anti : ∀ N : ℕ, K (N + 1) ⊆ K N := fun N ↦
    Set.biInter_subset_biInter_left (Finset.Icc_subset_Icc_right (Nat.le_succ _))
  obtain ⟨x_star, hx_star⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti
      (nonempty_biInter_birkhoffSum_nonneg τ f' htendsto_f') (hK_closed 0).isCompact hK_closed
  have hx_cal : ∀ n : ℕ, n ≠ 0 → β ≤ birkhoffAverage ℝ τ f n x_star := by
    intro n hn
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hx_mem : x_star ∈ K (n - 1) := Set.mem_iInter.mp hx_star (n - 1)
    have hn_mem : n ∈ Finset.Icc 1 ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel hn1, Finset.mem_Icc]
      exact ⟨hn1, le_rfl⟩
    have hsum_nonneg : 0 ≤ birkhoffSum τ f' n x_star := Set.mem_iInter₂.mp hx_mem n hn_mem
    have havg_nonneg : 0 ≤ birkhoffAverage ℝ τ f' n x_star := by
      rw [birkhoffAverage, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum_nonneg
    have hf'_eq : (⇑f' : X → ℝ) = ⇑f - fun _ : X ↦ β := by ext y; simp [f']
    rw [hf'_eq, birkhoffAverage_sub_apply,
      birkhoffAverage_apply_of_comp_eq ℝ (f := τ) (g := fun _ : X ↦ β) rfl
        (Nat.cast_ne_zero.mpr hn)] at havg_nonneg
    linarith
  refine ⟨x_star, hx_cal, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · exact (Filter.eventually_ne_atTop 0).mono fun n hn ↦ ha.trans_le (hx_cal n hn)
  · have htendsto_sup :=
      PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage isOrderUnit_one (koopman_one τ) f
    refine ((tendsto_order.mp htendsto_sup).2 b hb).mono fun n hn ↦ ?_
    let gn : C(X, ℝ) := birkhoffAverage ℝ (koopman τ) _root_.id n f
    have hle : birkhoffAverage ℝ τ f n x_star ≤ orderUnitSup (1 : C(X, ℝ)) gn := by
      have hx_gn : birkhoffAverage ℝ τ f n x_star = gn x_star :=
        (birkhoffAverage_koopman_apply τ f n x_star).symm
      rw [hx_gn, orderUnitSup_one_eq_ciSup]
      exact le_ciSup (isCompact_range gn.continuous).bddAbove x_star
    exact hle.trans_lt hn

/-- **Semi-group minimal orbit realization (lower envelope)**: on any nonempty compact topological
space `X`, every `f : C(X, ℝ)` admits an initial point `x_flat : X` whose finite Birkhoff averages
along `τ : C(X, X)` satisfy
`birkhoffAverage ℝ τ f n x_flat ≤ PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f` for every
`n ≠ 0` and converge to `PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f` as `n → ∞`. -/
theorem exists_forall_birkhoffAverage_le_and_tendsto (τ : C(X, X)) (f : C(X, ℝ)) :
    ∃ x_flat : X,
      (∀ n : ℕ, n ≠ 0 →
        birkhoffAverage ℝ τ f n x_flat ≤ PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f) ∧
      Filter.Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x_flat) Filter.atTop
        (nhds (PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f)) := by
  obtain ⟨x_flat, hx_cal, hx_tendsto⟩ := exists_forall_le_birkhoffAverage_and_tendsto τ (-f)
  have hneg_avg : ∀ n : ℕ, birkhoffAverage ℝ τ (⇑(-f)) n x_flat =
      -birkhoffAverage ℝ τ f n x_flat := fun n ↦ by rw [FunLike.coe_neg, birkhoffAverage_neg_apply]
  refine ⟨x_flat, fun n hn ↦ ?_, ?_⟩
  · rw [PositiveLinearMap.ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg]
    linarith [hx_cal n hn, hneg_avg n]
  · rw [PositiveLinearMap.ergodicLowerEnvelope_eq_neg_ergodicUpperEnvelope_neg]
    exact hx_tendsto.neg.congr fun n ↦ by rw [hneg_avg, neg_neg]

/-- Cohomological variational formula on `C(X, ℝ)` expressing
`PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f` as
`inf_{g ∈ C(X, ℝ)} sup_{x ∈ X} (f x + g (τ x) - g x)`. -/
theorem ergodicUpperEnvelope_koopman_eq_sInf_ciSup (τ : C(X, X)) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f =
      sInf ((fun g : C(X, ℝ) ↦ ⨆ x : X, (f x + g (τ x) - g x)) '' Set.univ) := by
  rw [PositiveLinearMap.ergodicUpperEnvelope_eq_sInf_orderUnitSup isOrderUnit_one (koopman_one τ) f]
  congr 1; ext r; simp [orderUnitSup_one_eq_ciSup]

/-- Finite-horizon Birkhoff infimum formula on `C(X, ℝ)` expressing
`PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f` as
`inf_{n ≥ 1} sup_{x ∈ X} birkhoffAverage ℝ τ f n x`. -/
theorem ergodicUpperEnvelope_koopman_eq_sInf_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f =
      sInf ((fun n : ℕ ↦ ⨆ x : X, birkhoffAverage ℝ τ f n x) '' Set.Ici 1) := by
  rw [← PositiveLinearMap.sInf_orderUnitSup_birkhoffAverage_eq_ergodicUpperEnvelope
    isOrderUnit_one (koopman_one τ) f]
  congr 1; ext r; simp [orderUnitSup_one_eq_ciSup]

/-- As `n → ∞`, the uniform spatial suprema `⨆ x : X, birkhoffAverage ℝ τ f n x` converge to
`PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f`. -/
theorem tendsto_ciSup_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) :
    Filter.Tendsto (fun n ↦ ⨆ x : X, birkhoffAverage ℝ τ f n x) Filter.atTop
      (nhds (PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f)) := by
  have h := PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage
    isOrderUnit_one (koopman_one τ) f
  simpa [orderUnitSup_one_eq_ciSup] using h

/-- Pointwise `limsup` variational formula on `C(X, ℝ)` identifying
`PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f` with
`sup_{x ∈ X} limsup_{n → ∞} birkhoffAverage ℝ τ f n x`. -/
theorem ergodicUpperEnvelope_koopman_eq_sSup_limsup_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f =
      sSup ((fun x : X ↦ Filter.limsup (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop) ''
        Set.univ) := by
  obtain ⟨x_star, -, hx_tendsto⟩ := exists_forall_le_birkhoffAverage_and_tendsto τ f
  have hsup_tendsto := tendsto_ciSup_birkhoffAverage τ f
  symm
  refine IsLUB.sSup_eq ⟨?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    have hle_sup : ∀ n : ℕ, birkhoffAverage ℝ τ f n x ≤ ⨆ z : X, birkhoffAverage ℝ τ f n z := by
      intro n
      let gn : C(X, ℝ) := birkhoffAverage ℝ (koopman τ) _root_.id n f
      have hgn : (fun z : X ↦ birkhoffAverage ℝ τ f n z) = ⇑gn :=
        funext fun z ↦ (birkhoffAverage_koopman_apply τ f n z).symm
      have hbdd : BddAbove (Set.range fun z : X ↦ birkhoffAverage ℝ τ f n z) := by
        rw [hgn]; exact (isCompact_range gn.continuous).bddAbove
      exact le_ciSup hbdd x
    calc
      Filter.limsup (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop
          ≤ Filter.limsup (fun n ↦ ⨆ z : X, birkhoffAverage ℝ τ f n z) Filter.atTop :=
            Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_sup)
              (isCoboundedUnder_birkhoffAverage τ f x).1 hsup_tendsto.isBoundedUnder_le
      _ = PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f := hsup_tendsto.limsup_eq
  · intro b hb
    exact hx_tendsto.limsup_eq ▸ hb ⟨x_star, Set.mem_univ x_star, rfl⟩

/-- Cohomological variational formula on `C(X, ℝ)` expressing
`PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f` as
`sup_{g ∈ C(X, ℝ)} inf_{x ∈ X} (f x + g (τ x) - g x)`. -/
theorem ergodicLowerEnvelope_koopman_eq_sSup_ciInf (τ : C(X, X)) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f =
      sSup ((fun g : C(X, ℝ) ↦ ⨅ x : X, (f x + g (τ x) - g x)) '' Set.univ) := by
  rw [PositiveLinearMap.ergodicLowerEnvelope_eq_sSup_orderUnitInf isOrderUnit_one (koopman_one τ) f]
  congr 1; ext r; simp [orderUnitInf_one_eq_ciInf]

/-- Finite-horizon Birkhoff supremum formula on `C(X, ℝ)` expressing
`PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f` as
`sup_{n ≥ 1} inf_{x ∈ X} birkhoffAverage ℝ τ f n x`. -/
theorem ergodicLowerEnvelope_koopman_eq_sSup_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f =
      sSup ((fun n : ℕ ↦ ⨅ x : X, birkhoffAverage ℝ τ f n x) '' Set.Ici 1) := by
  rw [← PositiveLinearMap.sSup_orderUnitInf_birkhoffAverage_eq_ergodicLowerEnvelope
    isOrderUnit_one (koopman_one τ) f]
  congr 1; ext r; simp [orderUnitInf_one_eq_ciInf]

/-- As `n → ∞`, the uniform spatial infima `⨅ x : X, birkhoffAverage ℝ τ f n x` converge to
`PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f`. -/
theorem tendsto_ciInf_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) :
    Filter.Tendsto (fun n ↦ ⨅ x : X, birkhoffAverage ℝ τ f n x) Filter.atTop
      (nhds (PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f)) := by
  have h := PositiveLinearMap.tendsto_orderUnitInf_birkhoffAverage
    isOrderUnit_one (koopman_one τ) f
  simpa [orderUnitInf_one_eq_ciInf] using h

/-- Pointwise `liminf` variational formula on `C(X, ℝ)` identifying
`PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f` with
`inf_{x ∈ X} liminf_{n → ∞} birkhoffAverage ℝ τ f n x`. -/
theorem ergodicLowerEnvelope_koopman_eq_sInf_liminf_birkhoffAverage (τ : C(X, X)) (f : C(X, ℝ)) :
    PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f =
      sInf ((fun x : X ↦ Filter.liminf (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop) ''
        Set.univ) := by
  obtain ⟨x_flat, -, hx_tendsto⟩ := exists_forall_birkhoffAverage_le_and_tendsto τ f
  have hinf_tendsto := tendsto_ciInf_birkhoffAverage τ f
  symm
  refine IsGLB.sInf_eq ⟨?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    have hinf_le : ∀ n : ℕ, (⨅ z : X, birkhoffAverage ℝ τ f n z) ≤ birkhoffAverage ℝ τ f n x := by
      intro n
      let gn : C(X, ℝ) := birkhoffAverage ℝ (koopman τ) _root_.id n f
      have hgn : (fun z : X ↦ birkhoffAverage ℝ τ f n z) = ⇑gn :=
        funext fun z ↦ (birkhoffAverage_koopman_apply τ f n z).symm
      have hbdd : BddBelow (Set.range fun z : X ↦ birkhoffAverage ℝ τ f n z) := by
        rw [hgn]; exact (isCompact_range gn.continuous).bddBelow
      exact ciInf_le hbdd x
    calc
      PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f
          = Filter.liminf (fun n ↦ ⨅ z : X, birkhoffAverage ℝ τ f n z) Filter.atTop :=
            hinf_tendsto.liminf_eq.symm
      _ ≤ Filter.liminf (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall hinf_le)
              hinf_tendsto.isBoundedUnder_ge (isCoboundedUnder_birkhoffAverage τ f x).2
  · intro b hb
    exact hx_tendsto.liminf_eq ▸ hb ⟨x_flat, Set.mem_univ x_flat, rfl⟩

/-- Uniform Cesàro convergence of `birkhoffAverage ℝ τ f n` to a constant `c` on a nonempty compact
space `X` is equivalent to both the lower and upper ergodic envelopes of `f` equaling `c`. -/
theorem tendstoUniformly_birkhoffAverage_iff_ergodicEnvelopes_eq (τ : C(X, X)) (f : C(X, ℝ))
    (c : ℝ) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ τ f n x) (fun _ ↦ c) Filter.atTop ↔
      PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f = c ∧
        PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f = c := by
  constructor
  · intro hunif
    obtain ⟨x_flat, -, hx_flat⟩ := exists_forall_birkhoffAverage_le_and_tendsto τ f
    obtain ⟨x_star, -, hx_star⟩ := exists_forall_le_birkhoffAverage_and_tendsto τ f
    exact ⟨tendsto_nhds_unique hx_flat (hunif.tendsto_at x_flat),
      tendsto_nhds_unique hx_star (hunif.tendsto_at x_star)⟩
  · intro henv
    have hstates :=
      (PositiveLinearMap.forall_isInvariantState_apply_eq_iff
        isOrderUnit_one (koopman_one τ) f c).mpr henv
    obtain ⟨ht₁, ht₂⟩ :=
      (PositiveLinearMap.tendsto_orderUnitSup_birkhoffAverage_sub_iff
        isOrderUnit_one (koopman_one τ) f c).mpr hstates
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    refine (((tendsto_order.mp ht₁).2 ε hε).and ((tendsto_order.mp ht₂).2 ε hε)).mono
      fun n ⟨hn₁, hn₂⟩ x ↦ ?_
    let g₁ : C(X, ℝ) := birkhoffAverage ℝ (koopman τ) _root_.id n f - c • 1
    let g₂ : C(X, ℝ) := c • 1 - birkhoffAverage ℝ (koopman τ) _root_.id n f
    have hle₁ : birkhoffAverage ℝ τ f n x - c ≤ orderUnitSup (1 : C(X, ℝ)) g₁ := by
      have hx₁ : birkhoffAverage ℝ τ f n x - c = g₁ x := by simp [g₁]
      rw [hx₁, orderUnitSup_one_eq_ciSup]
      exact le_ciSup (isCompact_range g₁.continuous).bddAbove x
    have hle₂ : c - birkhoffAverage ℝ τ f n x ≤ orderUnitSup (1 : C(X, ℝ)) g₂ := by
      have hx₂ : c - birkhoffAverage ℝ τ f n x = g₂ x := by simp [g₂]
      rw [hx₂, orderUnitSup_one_eq_ciSup]
      exact le_ciSup (isCompact_range g₂.continuous).bddAbove x
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hle₁.trans_lt hn₁], by linarith [hle₂.trans_lt hn₂]⟩

/-- On a nonempty compact space `X`, uniform Cesàro convergence of `birkhoffAverage ℝ τ f n` to a
constant `c` is equivalent to pointwise Cesàro convergence to `c` at every `x : X`. -/
theorem tendstoUniformly_birkhoffAverage_iff_forall_tendsto (τ : C(X, X)) (f : C(X, ℝ))
    (c : ℝ) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ τ f n x) (fun _ ↦ c) Filter.atTop ↔
      ∀ x : X, Filter.Tendsto (fun n ↦ birkhoffAverage ℝ τ f n x) Filter.atTop (nhds c) := by
  refine ⟨fun h x ↦ h.tendsto_at x, fun hpt ↦ ?_⟩
  obtain ⟨x_flat, -, hx_flat⟩ := exists_forall_birkhoffAverage_le_and_tendsto τ f
  obtain ⟨x_star, -, hx_star⟩ := exists_forall_le_birkhoffAverage_and_tendsto τ f
  exact (tendstoUniformly_birkhoffAverage_iff_ergodicEnvelopes_eq τ f c).mpr
    ⟨tendsto_nhds_unique hx_flat (hpt x_flat), tendsto_nhds_unique hx_star (hpt x_star)⟩

/-- Uniform Cesàro convergence of `birkhoffAverage ℝ τ f n` to `c` on a nonempty compact space `X`
is equivalent to uniform approximation of `f - c` by continuous dynamical coboundaries
`x ↦ g x - g (τ x)`. -/
theorem tendstoUniformly_birkhoffAverage_iff_forall_coboundary_approx (τ : C(X, X))
    (f : C(X, ℝ)) (c : ℝ) :
    TendstoUniformly (fun n x ↦ birkhoffAverage ℝ τ f n x) (fun _ ↦ c) Filter.atTop ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : C(X, ℝ), ∀ x : X, |f x + g (τ x) - g x - c| ≤ ε := by
  rw [tendstoUniformly_birkhoffAverage_iff_ergodicEnvelopes_eq]
  constructor
  · intro henv ε hε
    have hunif := (tendstoUniformly_birkhoffAverage_iff_ergodicEnvelopes_eq τ f c).mpr henv
    obtain ⟨n, hdist, hn⟩ :=
      ((Metric.tendstoUniformly_iff.mp hunif ε hε).and (Filter.eventually_ne_atTop 0)).exists
    refine ⟨ContinuousMap.cesaroPotential ℝ τ f n, fun x ↦ ?_⟩
    have hcob :=
      ContinuousMap.add_comp_cesaroPotential_sub_eq_birkhoffAverage ℝ τ f
        (Nat.cast_ne_zero.mpr hn) x
    rw [ContinuousMap.comp_apply] at hcob
    rw [hcob]
    have hx := (hdist x).le
    rwa [Real.dist_eq, abs_sub_comm] at hx
  · intro happrox
    have hlo_le_hi :=
      PositiveLinearMap.ergodicLowerEnvelope_le_ergodicUpperEnvelope
        isOrderUnit_one (koopman_one τ) f
    have hbounds : ∀ ε : ℝ, 0 < ε →
        c - ε ≤ PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f ∧
          PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f ≤ c + ε := by
      intro ε hε
      obtain ⟨g, hg⟩ := happrox ε hε
      have hle_lo : (c - ε) • (1 : C(X, ℝ)) ≤ f + koopman τ g - g := by
        rw [ContinuousMap.le_def]; intro x
        simp only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
            mul_one,
          FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, koopman_apply]
        linarith [(abs_le.mp (hg x)).1]
      have hle_hi : f + koopman τ g - g ≤ (c + ε) • (1 : C(X, ℝ)) := by
        rw [ContinuousMap.le_def]; intro x
        simp only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
            mul_one,
          FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, koopman_apply]
        linarith [(abs_le.mp (hg x)).2]
      exact ⟨PositiveLinearMap.le_ergodicLowerEnvelope_of_le_add_map_sub
          isOrderUnit_one (koopman_one τ) hle_lo,
        PositiveLinearMap.ergodicUpperEnvelope_le_of_add_map_sub_le
          isOrderUnit_one (koopman_one τ) hle_hi⟩
    have hhi_le : PositiveLinearMap.ergodicUpperEnvelope (koopman τ) 1 f ≤ c :=
      le_of_forall_pos_le_add fun ε hε ↦ (hbounds ε hε).2
    have hc_le_lo : c ≤ PositiveLinearMap.ergodicLowerEnvelope (koopman τ) 1 f :=
      le_of_forall_pos_le_add fun ε hε ↦ by linarith [(hbounds ε hε).1]
    exact ⟨le_antisymm (hlo_le_hi.trans hhi_le) hc_le_lo,
      le_antisymm hhi_le (hc_le_lo.trans hlo_le_hi)⟩

end OrbitRealization

end ContinuousMap

/-! ### Non-vacuity and non-tautology witnesses on `ℝ × ℝ` and `Bool` -/

namespace PositiveLinearMap

/-- Concrete Fekete limit witness on `ℝ × ℝ` under the identity operator: the upper order-unit
gauges of `birkhoffAverage` of `(1, 0)` with respect to `(1, 1)` converge to `1`. -/
theorem tendsto_orderUnitSup_birkhoffAverage_id_prod_fst :
    Filter.Tendsto
      (fun n ↦
        orderUnitSup (1, 1)
          (birkhoffAverage ℝ ⇑(PositiveLinearMap.id ℝ (ℝ × ℝ)) _root_.id n (1, 0)))
      Filter.atTop (nhds 1) := by
  have h := tendsto_orderUnitSup_birkhoffAverage (T := PositiveLinearMap.id ℝ (ℝ × ℝ))
    isOrderUnit_one_prod_real rfl (1, 0)
  rwa [ergodicUpperEnvelope_id_prod_fst] at h

/-- Concrete Fekete limit witness on `ℝ × ℝ` under coordinate swap: the upper order-unit gauges of
`birkhoffAverage` of `(1, 0)` with respect to `(1, 1)` converge to `1 / 2`. -/
theorem tendsto_orderUnitSup_birkhoffAverage_swap_prod_fst :
    Filter.Tendsto
      (fun n ↦ orderUnitSup (1, 1) (birkhoffAverage ℝ ⇑swapPositiveLinearMap _root_.id n (1, 0)))
      Filter.atTop (nhds (1 / 2)) := by
  have h := tendsto_orderUnitSup_birkhoffAverage (T := swapPositiveLinearMap)
    isOrderUnit_one_prod_real (swapPositiveLinearMap_apply (1, 1)) (1, 0)
  rwa [ergodicEnvelopes_swap_prod_fst.2] at h

end PositiveLinearMap

namespace ContinuousMap

/-- Non-vacuity witness on the two-point compact space `Bool`: under boolean negation, the
nonconstant indicator `b ↦ if b then 1 else 0` has Birkhoff averages converging uniformly to
`1 / 2`. -/
theorem exists_tendstoUniformly_birkhoffAverage_bool_not :
    ∃ f : C(Bool, ℝ), f true ≠ f false ∧
      TendstoUniformly
        (fun n x ↦
          birkhoffAverage ℝ (⟨Bool.not, continuous_of_discreteTopology⟩ : C(Bool, Bool)) f n x)
        (fun _ ↦ (1 / 2 : ℝ)) Filter.atTop := by
  let τ : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩
  let f : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  let g : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 / 4 else -1 / 4, continuous_of_discreteTopology⟩
  refine ⟨f, by norm_num [f], ?_⟩
  rw [tendstoUniformly_birkhoffAverage_iff_forall_coboundary_approx]
  intro ε hε
  refine ⟨g, fun b ↦ ?_⟩
  cases b <;> norm_num [τ, f, g, hε.le]

/-- Non-tautology witness on the two-point compact space `Bool`: under `ContinuousMap.id Bool`,
there exists `f : C(Bool, ℝ)` whose Birkhoff averages do not converge uniformly to any constant
`c : ℝ`. -/
theorem exists_not_tendstoUniformly_birkhoffAverage_bool_id :
    ∃ f : C(Bool, ℝ), ∀ c : ℝ,
      ¬ TendstoUniformly
        (fun n x ↦ birkhoffAverage ℝ (ContinuousMap.id Bool) f n x)
        (fun _ ↦ c) Filter.atTop := by
  let f : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  refine ⟨f, fun c hc ↦ ?_⟩
  have hpt := (tendstoUniformly_birkhoffAverage_iff_forall_tendsto
    (ContinuousMap.id Bool) f c).mp hc
  have htrue : Filter.Tendsto (fun n ↦ birkhoffAverage ℝ (ContinuousMap.id Bool) f n true)
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have hfix : Function.IsFixedPt (ContinuousMap.id Bool) true := rfl
    simpa [f] using (hfix.birkhoffAverage_eq ℝ f (Nat.cast_ne_zero.mpr hn)).symm
  have hfalse : Filter.Tendsto (fun n ↦ birkhoffAverage ℝ (ContinuousMap.id Bool) f n false)
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have hfix : Function.IsFixedPt (ContinuousMap.id Bool) false := rfl
    simpa [f] using (hfix.birkhoffAverage_eq ℝ f (Nat.cast_ne_zero.mpr hn)).symm
  have hc1 : 1 = c := tendsto_nhds_unique htrue (hpt true)
  have hc0 : 0 = c := tendsto_nhds_unique hfalse (hpt false)
  linarith

end ContinuousMap

end
