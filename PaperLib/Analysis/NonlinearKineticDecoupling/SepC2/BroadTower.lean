module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.BroadNarrow

import PaperLib.Analysis.MeanInequalities.ENNRealInequalities

/-!
# Multi-Scale Broad Ball-Inflation Tower

Spatial grid covering, parabolic fiber rescaling, and the multi-scale broad ball-inflation tower
feeding `ModelDecoupling`.

## Main declarations

* `MeasureTheory.lintegral_le_tsum_gridCenter`, `MeasureTheory.tsum_setLIntegral_gridCenter_le`:
  covering and disjointness bounds for the spatial `R`-cube grid on `ℝ^n`.
* `MeasureTheory.ennreal_sum_rpow_le_card_rpow_mul_sum`,
  `MeasureTheory.ennreal_l2_to_lp_broad_factor`: discrete `ℝ≥0∞` convexity and $\ell^2$-to-$\ell^p$
  cardinality conversion bounds.
* `MeasureTheory.modelDecouplingScale_mul_sq`,
  `MeasureTheory.tsupport_fourier_fiber_boxGrid_subset`,
  `MeasureTheory.fiber_sum_eLpNorm_le_of_hdec`: decoupling scale homogeneity and parabolic fiber
  rescaling across `boxGrid` fibers.
* `MeasureTheory.broad_tower_bound`: multi-scale broad ball-inflation tower producing an arbitrary
  power gain `N₀ ^ (-s * (critExp k - 1) * ε)` independent of `(s, δ, B)`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory PaperLib.Analysis.MeanInequalities

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Spatial Grid Covering, Discrete Bounds, and Parabolic Fiber Rescaling -/

section GridAndFiberHelpers

/-- Covering bound on `ℝ^n`: the Lebesgue integral of a nonnegative function is bounded above by
the sum of its integrals over the side-`R` grid cubes `hypersurfaceCube (sepGridCtr R m) R`
(`0 < R`). -/
lemma lintegral_le_tsum_gridCenter {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x, g x ≤ ∑' m : Fin n → ℤ, ∫⁻ x in hypersurfaceCube (sepGridCtr R m) R, g x := by
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
      ⋃ m : Fin n → ℤ, hypersurfaceCube (sepGridCtr R m) R := by
    refine Set.Subset.antisymm (fun x _ ↦ ?_) (Set.subset_univ _)
    refine Set.mem_iUnion.mpr ⟨fun i ↦ ⌊x i / R⌋, ?_⟩
    rw [mem_hypersurfaceCube_iff]
    intro i
    have h1 : ((⌊x i / R⌋ : ℤ) : ℝ) ≤ x i / R := Int.floor_le (x i / R)
    have h2 : x i / R < ((⌊x i / R⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (x i / R)
    have h1' : ((⌊x i / R⌋ : ℤ) : ℝ) * R ≤ x i := (le_div_iff₀ hR).mp h1
    have h2' : x i < (((⌊x i / R⌋ : ℤ) : ℝ) + 1) * R := (div_lt_iff₀ hR).mp h2
    rw [sepGridCtr_apply, abs_le]
    constructor <;> linarith
  rw [← setLIntegral_univ, huniv]
  exact lintegral_iUnion_le _ _

/-- Disjointness bound on `ℝ^n`: the sum of Lebesgue integrals of a nonnegative function over the
side-`R` grid cubes `hypersurfaceCube (sepGridCtr R m) R` (`0 < R`) is bounded above by the
global integral. -/
lemma tsum_setLIntegral_gridCenter_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∑' m : Fin n → ℤ, ∫⁻ x in hypersurfaceCube (sepGridCtr R m) R, g x ≤ ∫⁻ x, g x := by
  have heq_int : ∀ m : Fin n → ℤ,
      ∫⁻ x in hypersurfaceCube (sepGridCtr R m) R, g x =
        ∫⁻ x in interior (hypersurfaceCube (sepGridCtr R m) R), g x := fun m ↦ by
    refine setLIntegral_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · rw [measure_sdiff interior_subset isOpen_interior.nullMeasurableSet
          (by rw [volume_interior_hypersurfaceCube _ hR.le]; exact ENNReal.ofReal_ne_top),
        volume_hypersurfaceCube _ hR.le, volume_interior_hypersurfaceCube _ hR.le, tsub_self]
    · simp [Set.sdiff_eq_empty.mpr interior_subset]
  have hdisj : Pairwise fun m₁ m₂ : Fin n → ℤ ↦
      Disjoint (interior (hypersurfaceCube (sepGridCtr R m₁) R))
        (interior (hypersurfaceCube (sepGridCtr R m₂) R)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext i
    have h1 := abs_sub_lt_half_of_mem_interior_cube hy₁ i
    have h2 := abs_sub_lt_half_of_mem_interior_cube hy₂ i
    rw [sepGridCtr_apply] at h1 h2
    have hdiff : |((m₁ i : ℝ) - (m₂ i : ℝ)) * R| < R := by
      have heq : ((m₁ i : ℝ) - (m₂ i : ℝ)) * R =
          (R * ((m₁ i : ℝ) + 1 / 2) - y i) + (y i - R * ((m₂ i : ℝ) + 1 / 2)) := by ring
      rw [heq]
      calc |(R * ((m₁ i : ℝ) + 1 / 2) - y i) + (y i - R * ((m₂ i : ℝ) + 1 / 2))|
          ≤ |R * ((m₁ i : ℝ) + 1 / 2) - y i| + |y i - R * ((m₂ i : ℝ) + 1 / 2)| :=
            abs_add_le _ _
        _ = |y i - R * ((m₁ i : ℝ) + 1 / 2)| + |y i - R * ((m₂ i : ℝ) + 1 / 2)| := by
            rw [abs_sub_comm (R * ((m₁ i : ℝ) + 1 / 2))]
        _ < R / 2 + R / 2 := add_lt_add h1 h2
        _ = R := by ring
    rw [abs_mul, abs_of_pos hR, mul_lt_iff_lt_one_left hR] at hdiff
    rcases lt_trichotomy (m₁ i) (m₂ i) with hlt | heq | hgt
    · have hle : (m₁ i : ℝ) + 1 ≤ (m₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      rw [abs_lt] at hdiff; linarith
    · exact heq
    · have hle : (m₂ i : ℝ) + 1 ≤ (m₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      rw [abs_lt] at hdiff; linarith
  simp_rw [heq_int]
  rw [← lintegral_iUnion (fun _ ↦ isOpen_interior.measurableSet) hdisj]
  exact setLIntegral_le_lintegral _ _

/-- Discrete convexity inequality in `ℝ≥0∞`: for `1 ≤ p` and a finite set `S`,
`(∑ i ∈ S, a i) ^ p ≤ (#S) ^ (p - 1) * ∑ i ∈ S, a i ^ p`. -/
lemma ennreal_sum_rpow_le_card_rpow_mul_sum {α : Type*} (S : Finset α)
    (a : α → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ S, a i) ^ p ≤ ENNReal.ofReal ((S.card : ℝ) ^ (p - 1)) * ∑ i ∈ S, a i ^ p := by
  have hp_pos : 0 < p := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [ENNReal.zero_rpow_of_pos hp_pos]
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  by_cases htop : ∃ i ∈ S, a i = ⊤
  · obtain ⟨i, hiS, hi_top⟩ := htop
    have hsum_top : ∑ j ∈ S, a j ^ p = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = a i ^ p := by rw [hi_top, ENNReal.top_rpow_of_pos hp_pos]
        _ ≤ ∑ j ∈ S, a j ^ p :=
          Finset.single_le_sum (f := fun j ↦ a j ^ p) (fun _ _ ↦ zero_le) hiS
    have hcoeff_ne : ENNReal.ofReal ((S.card : ℝ) ^ (p - 1)) ≠ 0 := by
      simp [Real.rpow_pos_of_pos hcard_pos]
    rw [hsum_top, ENNReal.mul_top hcoeff_ne]
    exact le_top
  · push Not at htop
    have hconv := (convexOn_rpow hp).map_sum_le (t := S)
      (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := fun i ↦ (a i).toReal)
      (fun _ _ ↦ by positivity)
      (by simp [mul_inv_cancel₀ hcard_pos.ne'])
      (fun _ _ ↦ ENNReal.toReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    have hreal : (∑ i ∈ S, (a i).toReal) ^ p ≤
        (S.card : ℝ) ^ (p - 1) * ∑ i ∈ S, (a i).toReal ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hconv
        (Real.rpow_nonneg hcard_pos.le p)
      have hlhs : (S.card : ℝ) ^ p * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, (a i).toReal) ^ p =
          (∑ i ∈ S, (a i).toReal) ^ p := by
        rw [← Real.mul_rpow hcard_pos.le (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)),
          ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
      have hrhs : (S.card : ℝ) ^ p * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, (a i).toReal ^ p) =
          (S.card : ℝ) ^ (p - 1) * ∑ i ∈ S, (a i).toReal ^ p := by
        rw [← mul_assoc, show (S.card : ℝ)⁻¹ = (S.card : ℝ) ^ (-(1 : ℝ)) by
            rw [Real.rpow_neg_one],
          ← Real.rpow_add hcard_pos, ← sub_eq_add_neg]
      rwa [hlhs, hrhs] at hmul
    have hlhs_eq : (∑ i ∈ S, a i) ^ p = ENNReal.ofReal ((∑ i ∈ S, (a i).toReal) ^ p) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          hp_pos.le,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ (ENNReal.ofReal_toReal (htop i hi)).symm
    have hrhs_eq : ∑ i ∈ S, a i ^ p = ENNReal.ofReal (∑ i ∈ S, (a i).toReal ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
          ENNReal.ofReal_toReal (htop i hi)]
    rw [hlhs_eq, hrhs_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hcard_pos.le _)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Converts the `(k + 2)`-fold product of `ℓ²` cap sums at exponent
`critExp k / (2 * (k + 2))` into a uniform `ℓ^{critExp k}` upper bound `U` with cardinality
factor `M_card ^ (critExp k * (1 / 2 - 1 / critExp k))`. -/
lemma ennreal_l2_to_lp_broad_factor {k : ℕ}
    (Θ : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (A : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ≥0∞)
    (hfin : ∀ j, ∀ θ ∈ Θ j, A j θ ≠ ⊤)
    {M_card : ℝ} (hM_pos : 0 < M_card) (hcard : ∀ j, ((Θ j).card : ℝ) ≤ M_card)
    {U : ℝ≥0∞} (hU : ∀ j, ∑ θ ∈ Θ j, A j θ ^ critExp k ≤ U) :
    ∏ j : Fin (k + 2),
        (∑ θ ∈ Θ j, A j θ ^ (2 : ℝ)) ^ (critExp k / (2 * (k + 2 : ℝ))) ≤
      ENNReal.ofReal (M_card ^ (critExp k * ((1 : ℝ) / 2 - 1 / critExp k))) * U := by
  let p : ℝ := critExp k
  let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
  let β : ℝ := p / (2 * (k + 2 : ℝ))
  have hp_gt2 : 2 < p := critExp_gt_two k
  have hp_pos : 0 < p := critExp_pos k
  have hEp_pos : 0 < E_p := by
    have h1 : 1 / p < (1 : ℝ) / 2 := one_div_lt_one_div_of_lt zero_lt_two hp_gt2
    dsimp [E_p]; linarith
  have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hpk2_pos : 0 < p / (k + 2 : ℝ) := div_pos hp_pos hk2_pos
  have hj : ∀ j : Fin (k + 2),
      (∑ θ ∈ Θ j, A j θ ^ (2 : ℝ)) ^ β ≤
        ENNReal.ofReal (M_card ^ (E_p * (p / (k + 2 : ℝ)))) * U ^ (1 / (k + 2 : ℝ)) := fun j ↦ by
    have hl2 := ennreal_l2_sum_le_card_rpow_mul_lp_sum (Θ j) (hfin j) hp_gt2.le
    have h1 : (∑ θ ∈ Θ j, A j θ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (M_card ^ E_p) * U ^ (1 / p) := by
      refine hl2.trans (mul_le_mul' ?_ (ENNReal.rpow_le_rpow (hU j) (by positivity)))
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hcard j) hEp_pos.le)
    have hpow := ENNReal.rpow_le_rpow h1 hpk2_pos.le
    rw [← ENNReal.rpow_mul,
      show ((1 : ℝ) / 2) * (p / (k + 2 : ℝ)) = β by dsimp [β]; field_simp [hk2_pos.ne'],
      ENNReal.mul_rpow_of_nonneg _ _ hpk2_pos.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hM_pos _),
      ← Real.rpow_mul hM_pos.le, ← ENNReal.rpow_mul,
      show (1 / p) * (p / (k + 2 : ℝ)) = 1 / (k + 2 : ℝ) by field_simp [hp_pos.ne']] at hpow
    exact hpow
  calc ∏ j : Fin (k + 2), (∑ θ ∈ Θ j, A j θ ^ (2 : ℝ)) ^ β
      ≤ ∏ _ : Fin (k + 2),
          (ENNReal.ofReal (M_card ^ (E_p * (p / (k + 2 : ℝ)))) * U ^ (1 / (k + 2 : ℝ))) :=
        Finset.prod_le_prod fun j _ ↦ hj j
    _ = ENNReal.ofReal (M_card ^ (p * E_p)) * U := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.rpow_nonneg hM_pos.le _),
          ← Real.rpow_natCast (M_card ^ (E_p * (p / (k + 2 : ℝ)))),
          ← Real.rpow_mul hM_pos.le,
          show E_p * (p / (k + 2 : ℝ)) * ((k + 2 : ℕ) : ℝ) = p * E_p by
            push_cast; field_simp [hk2_pos.ne'],
          ← ENNReal.rpow_natCast (U ^ (1 / (k + 2 : ℝ))), ← ENNReal.rpow_mul,
          show (1 / (k + 2 : ℝ)) * ((k + 2 : ℕ) : ℝ) = 1 by
            push_cast; field_simp [hk2_pos.ne'],
          ENNReal.rpow_one]

/-- Scaling law for `modelDecouplingScale`: multiplying `δ` by `r ^ 2` (`0 < r`, `0 < δ`) pulls
out the factor `r ^ (-((k + 1) * (1 / 2 - 1 / p)))`. -/
lemma modelDecouplingScale_mul_sq (k : ℕ) (p : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    modelDecouplingScale k p (r ^ 2 * δ) =
      r ^ (-((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) * modelDecouplingScale k p δ := by
  simp only [modelDecouplingScale_apply]
  rw [Real.sqrt_mul' (r ^ 2) hδ.le, Real.sqrt_sq hr.le,
    Real.mul_rpow hr.le (Real.sqrt_pos.mpr hδ).le]

/-- Frequency support of an `N`-grid fiber sum: summing `δ`-cap pieces whose centers project under
`boxGrid (k + 1) N` to `θ` yields a function supported in the widened `N⁻¹`-cap
`hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube θ ((A + 1) * N⁻¹))`. -/
lemma tsupport_fourier_fiber_boxGrid_subset {k N : ℕ} (hN : 0 < N)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hN2δ : (N : ℝ) ^ 2 * δ ≤ 1)
    {η : ℝ → ℝ} {σ : Fin k → ℝ}
    (S : Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hS : IsPartialCubeTiling (k + 1) (Real.sqrt δ) S)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : ∀ c ∈ S,
      tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube c (A * Real.sqrt δ)))
    (θ : EuclideanSpace ℝ (Fin (k + 1))) :
    tsupport (𝓕 ((∑ c ∈ S.filter (fun c ↦ boxGrid (k + 1) N c = θ), f c :
        𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) δ
        (hypersurfaceCube θ ((A + 1) * (N : ℝ)⁻¹)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_le : Real.sqrt δ ≤ (N : ℝ)⁻¹ := by
    have h1 : Real.sqrt ((N : ℝ) ^ 2 * δ) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hN2δ
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le] at h1
    rw [← one_div, le_div_iff₀ hN_pos]
    linarith
  refine (tsupp_four_sepSum_sub _ f).trans ?_
  refine Set.iUnion₂_subset fun c hc ↦ (hsupp c (Finset.mem_filter.mp hc).1).trans ?_
  intro ξ hξ
  rw [mem_hypersurfaceVerticalNbhd_iff] at hξ ⊢
  refine ⟨?_, hξ.2⟩
  rw [mem_hypersurfaceCube_iff]
  intro i
  have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
  have hc_grid : boxGrid (k + 1) N c = θ := (Finset.mem_filter.mp hc).2
  have hc_self : c ∈ hypersurfaceCube c (Real.sqrt δ) := by
    rw [mem_hypersurfaceCube_iff]; intro j; rw [sub_self, abs_zero]; positivity
  have hc2 : ∀ j, |c j| ≤ 2 := hS.2.1 c hcS hc_self
  have hc_in : c ∈ hypersurfaceCube θ (N : ℝ)⁻¹ := by
    rw [← hc_grid]; exact mem_hypersurfaceCube_boxGrid hN hc2
  have h1 := mem_hypersurfaceCube_iff.mp hξ.1 i
  have h2 := mem_hypersurfaceCube_iff.mp hc_in i
  calc |hypersurfaceHorizProj ξ i - θ i|
      = |(hypersurfaceHorizProj ξ i - c i) + (c i - θ i)| := by congr 1; ring
    _ ≤ |hypersurfaceHorizProj ξ i - c i| + |c i - θ i| := abs_add_le _ _
    _ ≤ A * Real.sqrt δ / 2 + (N : ℝ)⁻¹ / 2 := add_le_add h1 h2
    _ ≤ A * (N : ℝ)⁻¹ / 2 + (N : ℝ)⁻¹ / 2 := by gcongr
    _ = (A + 1) * (N : ℝ)⁻¹ / 2 := by ring

/-- Parabolic fiber decoupling across all `N`-grid fibers: assuming uniform critical-exponent
decoupling at scale `N^2 * δ`, summing the `p`-th powers of `L^p` norms of `N`-grid fiber sums
saves the factor `N ^ (-(2 * p * ε) - (k + 1) * p * (1 / 2 - 1 / p))` relative to `D ^ p`. -/
lemma fiber_sum_eLpNorm_le_of_hdec {k N : ℕ} (hN : 0 < N)
    {ε M c_eta A B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hN2δ : (N : ℝ) ^ 2 * δ < 1)
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ}
    (hdec : ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
      ∀ (S' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
        IsPartialCubeTiling (k + 1) (Real.sqrt ((N : ℝ) ^ 2 * δ)) S' →
        ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
          (∀ c' ∈ S', tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
            hypersurfaceVerticalNbhd (modelPhase η' σ) ((N : ℝ) ^ 2 * δ)
              (hypersurfaceCube c' (A * Real.sqrt ((N : ℝ) ^ 2 * δ)))) →
          HypersurfaceDecouplingBound S' g (critExp k) (critExp k)
            (B * ((N : ℝ) ^ 2 * δ) ^ (-ε) *
              modelDecouplingScale k (critExp k) ((N : ℝ) ^ 2 * δ)))
    (S : Finset (EuclideanSpace ℝ (Fin (k + 1))))
    (hS : IsPartialCubeTiling (k + 1) (Real.sqrt δ) S)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : ∀ c ∈ S,
      tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube c (A * Real.sqrt δ))) :
    let p : ℝ := critExp k
    let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
    let D : ℝ := B * δ ^ (-ε) * modelDecouplingScale k p δ
    ∑ θ ∈ S.image (boxGrid (k + 1) N),
        eLpNorm ((∑ c ∈ S.filter (fun c ↦ boxGrid (k + 1) N c = θ), f c :
            𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p) *
        ∑ c ∈ S, eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ p := by
  intro p E_p D
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : 0 < p := critExp_pos k
  have hD_pos : 0 < D := mul_pos (mul_pos hB (Real.rpow_pos_of_pos hδ _))
    (modelDecouplingScale_pos k p hδ)
  let D_N : ℝ := B * ((N : ℝ) ^ 2 * δ) ^ (-ε) * modelDecouplingScale k p ((N : ℝ) ^ 2 * δ)
  have hDN_pos : 0 < D_N := mul_pos (mul_pos hB (Real.rpow_pos_of_pos (by positivity) _))
    (modelDecouplingScale_pos k p (by positivity))
  have hDN_eq : D_N = (N : ℝ) ^ (-(2 * ε) - (k + 1 : ℝ) * E_p) * D := by
    have hpow2 : ((N : ℝ) ^ 2 * δ) ^ (-ε) = (N : ℝ) ^ (-(2 * ε)) * δ ^ (-ε) := by
      rw [Real.mul_rpow (sq_nonneg _) hδ.le, ← Real.rpow_natCast (N : ℝ) 2,
        ← Real.rpow_mul hN_pos.le]
      congr 2; push_cast; ring
    dsimp only [D_N, D]
    rw [hpow2, modelDecouplingScale_mul_sq k p hN_pos hδ]
    have hadd : (N : ℝ) ^ (-(2 * ε)) * (N : ℝ) ^ (-((k + 1 : ℝ) * E_p)) =
        (N : ℝ) ^ (-(2 * ε) - (k + 1 : ℝ) * E_p) := by
      rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    calc B * ((N : ℝ) ^ (-(2 * ε)) * δ ^ (-ε)) *
          ((N : ℝ) ^ (-((k + 1 : ℝ) * E_p)) * modelDecouplingScale k p δ)
        = ((N : ℝ) ^ (-(2 * ε)) * (N : ℝ) ^ (-((k + 1 : ℝ) * E_p))) *
            (B * δ ^ (-ε) * modelDecouplingScale k p δ) := by ring
      _ = _ := by rw [hadd]
  have hDN_pow : D_N ^ p = (N : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p := by
    rw [hDN_eq, Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) hD_pos.le,
      ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have hfib : ∀ θ ∈ S.image (boxGrid (k + 1) N),
      eLpNorm ((∑ c ∈ S.filter (fun c ↦ boxGrid (k + 1) N c = θ), f c :
          𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
        (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal (D_N ^ p) *
        ∑ c ∈ S.filter (fun c ↦ boxGrid (k + 1) N c = θ),
          eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun θ _ ↦ by
    let S_θ := S.filter (fun c ↦ boxGrid (k + 1) N c = θ)
    have hSθ_sub : ∀ c ∈ S_θ, c ∈ hypersurfaceCube θ (N : ℝ)⁻¹ := fun c hc ↦ by
      have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
      have hc_self : c ∈ hypersurfaceCube c (Real.sqrt δ) := by
        rw [mem_hypersurfaceCube_iff]; intro j; rw [sub_self, abs_zero]; positivity
      have hc2 : ∀ j, |c j| ≤ 2 := hS.2.1 c hcS hc_self
      rw [← (Finset.mem_filter.mp hc).2]
      exact mem_hypersurfaceCube_boxGrid hN hc2
    have hbd := parabolicRescale_fiber_decoupling hN hp_pos hδ hN2δ hη hdec θ S_θ
      (hS.subset (Finset.filter_subset _ _)) hSθ_sub f
      (fun c hc ↦ hsupp c (Finset.mem_filter.mp hc).1)
    rw [hypersurfaceDecouplingBound_iff] at hbd
    have hfn : ((∑ c ∈ S_θ, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) :
        EuclideanSpace ℝ (Fin (k + 2)) → ℂ) =
        ∑ c ∈ S_θ, (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) := by
      ext x; simp
    rw [hfn]
    have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.ofReal_rpow_of_pos hDN_pos,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  calc ∑ θ ∈ S.image (boxGrid (k + 1) N), _
      ≤ ∑ θ ∈ S.image (boxGrid (k + 1) N),
          ENNReal.ofReal (D_N ^ p) *
            ∑ c ∈ S.filter (fun c ↦ boxGrid (k + 1) N c = θ),
              eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ p := Finset.sum_le_sum hfib
    _ = ENNReal.ofReal (D_N ^ p) *
          ∑ θ ∈ S.image (boxGrid (k + 1) N),
            ∑ c ∈ S.filter (fun c ↦ boxGrid (k + 1) N c = θ),
              eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ p := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal ((N : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p) *
          ∑ c ∈ S, eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ p := by
        rw [hDN_pow, Finset.sum_fiberwise_of_maps_to (fun c hc ↦ Finset.mem_image_of_mem _ hc)]

end GridAndFiberHelpers

/-! ### Section 2: Multi-Scale Broad Ball-Inflation Tower -/

section BroadTower

private lemma geom_pow_two_sum (s : ℕ) :
    ∑ t ∈ Finset.range s, (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)) = 1 - (2 : ℝ) ^ (-(s : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 : ℝ) ^ (-(s : ℝ)) = (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) +
        (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) := by
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(s : ℝ)) := by
        conv_lhs => arg 1; rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num]
        rw [← Real.rpow_add zero_lt_two]
        congr 1; push_cast; ring
      linarith
    linarith

private lemma geom_pow_two_sum_le_two (s : ℕ) :
    ∑ t ∈ Finset.range s, (2 : ℝ) ^ (-(t : ℝ)) ≤ 2 := by
  have h1 : ∑ t ∈ Finset.range s, (2 : ℝ) ^ (-(t : ℝ)) =
      2 * ∑ t ∈ Finset.range s, (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    conv_rhs => arg 1; rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num]
    rw [← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  rw [h1, geom_pow_two_sum]
  have hpos : 0 < (2 : ℝ) ^ (-(s : ℝ)) := by positivity
  linarith

/-- **Multi-scale broad ball-inflation tower**: iterating `globalMultilinAvg_inflate`,
`globalMultilinAvg_logConvex`, `weightedCubeAvg_sq_sum_le_of_tiling`, and
`fiber_sum_eLpNorm_le_of_hdec` along scales `N_t = N₀^(2^t)` (`0 ≤ t ≤ s`) produces a decay factor
`C_tower * N₀ ^ (-s * (critExp k - 1) * ε)` with `C_tower` completely independent of
`(N₀, s, B, δ)`. -/
theorem broad_tower_bound (k : ℕ) {ε M c_eta A ν : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hc_eta : 0 < c_eta) (hA : 1 ≤ A) (hν : 0 < ν) :
    ∃ C_tower : ℝ, 0 < C_tower ∧
      ∀ (N₀ s : ℕ), 1 ≤ N₀ → 1 ≤ s →
        ∀ {B δ : ℝ}, 0 < B → 0 < δ → (((N₀ ^ (2 ^ s) : ℕ) : ℝ) ^ 2 * δ < 1) →
          ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
            ∀ (σ : Fin k → ℝ), IsSignTuple σ →
              (∀ (N : ℕ), N₀ ≤ N → (N : ℝ) ^ 2 * δ < 1 →
                ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
                  ∀ (S' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
                    IsPartialCubeTiling (k + 1) (Real.sqrt ((N : ℝ) ^ 2 * δ)) S' →
                    ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) →
                      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                      (∀ c' ∈ S', tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                        hypersurfaceVerticalNbhd (modelPhase η' σ) ((N : ℝ) ^ 2 * δ)
                          (hypersurfaceCube c' (A * Real.sqrt ((N : ℝ) ^ 2 * δ)))) →
                      HypersurfaceDecouplingBound S' g (critExp k) (critExp k)
                        (B * ((N : ℝ) ^ 2 * δ) ^ (-ε) *
                          modelDecouplingScale k (critExp k) ((N : ℝ) ^ 2 * δ))) →
              ∀ (S : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1)))),
                (∀ j, IsPartialCubeTiling (k + 1) (Real.sqrt δ) (S j)) →
                (∀ (t : ℕ), t ≤ s →
                  ∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
                    (∀ j, θ j ∈ (S j).image (boxGrid (k + 1) (N₀ ^ (2 ^ t)))) →
                    ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det|) →
                ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) →
                  𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                  (∀ j, ∀ c ∈ S j,
                    tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                      hypersurfaceVerticalNbhd (modelPhase η σ) δ
                        (hypersurfaceCube c (A * Real.sqrt δ))) →
                  let F₀ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
                    𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ) :=
                    fun j θ ↦ ∑ c ∈ (S j).filter (fun c ↦ boxGrid (k + 1) N₀ c = θ), f c
                  let D : ℝ := B * δ ^ (-ε) * modelDecouplingScale k (critExp k) δ
                  let U : ℝ≥0∞ := Finset.univ.sup fun j : Fin (k + 2) ↦
                    ∑ c ∈ S j,
                      eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                        (ENNReal.ofReal (critExp k)) volume ^ critExp k
                  globalMultilinAvg (N₀ : ℝ) (midExp k)
                    (fun j ↦ (S j).image (boxGrid (k + 1) N₀)) F₀ ≤
                    ENNReal.ofReal
                      (C_tower * (N₀ : ℝ) ^ (-((s : ℝ) * (critExp k - 1) * ε)) *
                        D ^ critExp k) * U := by
  let p : ℝ := critExp k
  let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
  let β : ℝ := p / (2 * (k + 2 : ℝ))
  have hp_pos : 0 < p := critExp_pos k
  have hp_gt2 : 2 < p := critExp_gt_two k
  have hβ_pos : 0 < β := by positivity
  obtain ⟨C_inf, hCinf, hinf⟩ := globalMultilinAvg_inflate k hε hM hc_eta
    (by linarith : 1 ≤ A + 1) hν
  obtain ⟨C_orth, hCorth, horth⟩ := weightedCubeAvg_sq_sum_le_of_tiling (k := k)
    (E := ballDecayExp k) (A := A + 1) (ballDecayExp_pos k).le (by linarith)
  obtain ⟨C_m2, hCm2, hm2⟩ := globalMultilinAvg_mono_exp k zero_lt_two (midExp_gt_two k).le
  obtain ⟨C_mp, hCmp, hmp⟩ := globalMultilinAvg_mono_exp k (midExp_pos k)
    (midExp_lt_critExp k).le
  obtain ⟨C_p, hCp, hgp⟩ := globalMultilinAvg_p_le k
  let C_Y : ℝ := max 1 (C_p * (4 : ℝ) ^ ((k + 1 : ℝ) * p * E_p))
  have hCY_ge1 : 1 ≤ C_Y := le_max_left _ _
  have hCY_pos : 0 < C_Y := by linarith
  let C_step : ℝ := max 1 (C_inf * (C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2))
  have hCstep_ge1 : 1 ≤ C_step := le_max_left _ _
  have hCstep_pos : 0 < C_step := by linarith
  let C_end : ℝ := max 1 (C_mp * C_Y)
  have hCend_ge1 : 1 ≤ C_end := le_max_left _ _
  have hCend_pos : 0 < C_end := by linarith
  let C_tower : ℝ := C_step ^ 2 * C_Y * C_end
  have hCtower_pos : 0 < C_tower := by positivity
  refine ⟨C_tower, hCtower_pos, fun N₀ s hN₀ hs {B δ} hB hδ hNs_lt η hη σ hσ hdec S hS hdet f
      hsupp ↦ ?_⟩
  intro F₀ D U
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hD_pos : 0 < D := mul_pos (mul_pos hB (Real.rpow_pos_of_pos hδ _))
    (modelDecouplingScale_pos k p hδ)
  let N : ℕ → ℕ := fun t ↦ N₀ ^ (2 ^ t)
  have hN_ge : ∀ t, N₀ ≤ N t := fun t ↦ by
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    simpa [N] using Nat.pow_le_pow_right hN₀ h1
  have hN_pos : ∀ t, 0 < N t := fun t ↦ lt_of_lt_of_le (by omega) (hN_ge t)
  have hN_sq : ∀ t, N (t + 1) = N t * N t := fun t ↦ by
    dsimp only [N]; rw [pow_succ, pow_mul, sq]
  have hN_real_sq : ∀ t, ((N (t + 1) : ℕ) : ℝ) = ((N t : ℕ) : ℝ) ^ 2 := fun t ↦ by
    rw [hN_sq t, Nat.cast_mul, sq]
  have hN_le_Ns : ∀ t ≤ s, N t ≤ N s := fun t ht ↦
    Nat.pow_le_pow_right hN₀ (Nat.pow_le_pow_right (by norm_num) ht)
  have hN2δ : ∀ t ≤ s, ((N t : ℕ) : ℝ) ^ 2 * δ < 1 := fun t ht ↦ by
    have hle : ((N t : ℕ) : ℝ) ≤ ((N s : ℕ) : ℝ) := by exact_mod_cast hN_le_Ns t ht
    calc ((N t : ℕ) : ℝ) ^ 2 * δ ≤ ((N s : ℕ) : ℝ) ^ 2 * δ := by gcongr
      _ < 1 := hNs_lt
  let Θ : ℕ → Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))) :=
    fun t j ↦ (S j).image (boxGrid (k + 1) (N t))
  let F : ℕ → Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)) →
      𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ) :=
    fun t j θ ↦ ∑ c ∈ (S j).filter (fun c ↦ boxGrid (k + 1) (N t) c = θ), f c
  let M_0 : ℝ≥0∞ := ENNReal.ofReal (D ^ p) * U
  have hF_supp : ∀ t ≤ s, ∀ j, ∀ θ ∈ Θ t j,
      tsupport (𝓕 (F t j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) (((N t : ℕ) : ℝ)⁻¹ ^ 2)
          (hypersurfaceCube θ ((A + 1) * ((N t : ℕ) : ℝ)⁻¹)) := fun t ht j θ _ ↦ by
    have hδ_le : δ ≤ ((N t : ℕ) : ℝ)⁻¹ ^ 2 := by
      have hpos : (0 : ℝ) < ((N t : ℕ) : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (hN_pos t)) 2
      rw [inv_pow, ← one_div, le_div_iff₀ hpos, mul_comm]
      exact (hN2δ t ht).le
    refine (tsupport_fourier_fiber_boxGrid_subset (hN_pos t) (by linarith) hδ
      (hN2δ t ht).le (S j) (hS j) f (hsupp j) θ).trans ?_
    intro ξ hξ
    rw [mem_hypersurfaceVerticalNbhd_iff] at hξ ⊢
    exact ⟨hξ.1, hξ.2.trans hδ_le⟩
  have hgp_bound : ∀ t ≤ s, ∀ {R : ℝ}, 0 < R →
      globalMultilinAvg R p (Θ t) (F t) ≤
        ENNReal.ofReal (C_Y * ((N t : ℕ) : ℝ) ^ (-(2 * p * ε))) * M_0 := fun t ht {R} hR ↦ by
    have hNt_pos : (0 : ℝ) < ((N t : ℕ) : ℝ) := Nat.cast_pos.mpr (hN_pos t)
    let M_card : ℝ := (4 * ((N t : ℕ) : ℝ)) ^ (k + 1)
    have hMcard_pos : 0 < M_card := by positivity
    have hcard : ∀ j, ((Θ t j).card : ℝ) ≤ M_card := fun j ↦ by
      have h1 := (isPartialCubeTiling_image_boxGrid (hN_pos t) (S j)).card_le_four_div_pow
      simpa [M_card, div_inv_eq_mul] using h1
    have hfib_U : ∀ j,
        ∑ θ ∈ Θ t j, eLpNorm (F t j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ p ≤
          ENNReal.ofReal
            (((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p) * U := fun j ↦ by
      have h1 := fiber_sum_eLpNorm_le_of_hdec (hN_pos t) hB hδ (hN2δ t ht) hη
        (hdec (N t) (hN_ge t) (hN2δ t ht)) (S j) (hS j) f (hsupp j)
      refine h1.trans (mul_le_mul_right ?_ _)
      exact Finset.le_sup (f := fun j : Fin (k + 2) ↦
        ∑ c ∈ S j, eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ p) (Finset.mem_univ j)
    have hfin : ∀ j, ∀ θ ∈ Θ t j,
        eLpNorm (F t j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
          (ENNReal.ofReal p) volume ≠ ⊤ :=
      fun j θ _ ↦ ((F t j θ).memLp (ENNReal.ofReal p)
        (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) volume).eLpNorm_ne_top
    have hfac := ennreal_l2_to_lp_broad_factor (Θ t)
      (fun j θ ↦ eLpNorm (F t j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
        (ENNReal.ofReal p) volume) hfin hMcard_pos hcard hfib_U
    have hcoeff : C_p * M_card ^ (p * E_p) *
        ((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) ≤
        C_Y * ((N t : ℕ) : ℝ) ^ (-(2 * p * ε)) := by
      have hMpow : M_card ^ (p * E_p) =
          (4 : ℝ) ^ ((k + 1 : ℝ) * p * E_p) *
            ((N t : ℕ) : ℝ) ^ ((k + 1 : ℝ) * p * E_p) := by
        dsimp only [M_card]
        rw [← Real.rpow_natCast (4 * ((N t : ℕ) : ℝ)) (k + 1),
          ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) hNt_pos.le]
        push_cast; ring_nf
      have hcancel : ((N t : ℕ) : ℝ) ^ ((k + 1 : ℝ) * p * E_p) *
          ((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) =
          ((N t : ℕ) : ℝ) ^ (-(2 * p * ε)) := by
        rw [← Real.rpow_add hNt_pos]; congr 1; ring
      rw [hMpow]
      calc C_p * ((4 : ℝ) ^ ((k + 1 : ℝ) * p * E_p) *
              ((N t : ℕ) : ℝ) ^ ((k + 1 : ℝ) * p * E_p)) *
            ((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p)
          = (C_p * (4 : ℝ) ^ ((k + 1 : ℝ) * p * E_p)) *
              (((N t : ℕ) : ℝ) ^ ((k + 1 : ℝ) * p * E_p) *
                ((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p)) := by ring
        _ = (C_p * (4 : ℝ) ^ ((k + 1 : ℝ) * p * E_p)) *
              ((N t : ℕ) : ℝ) ^ (-(2 * p * ε)) := by rw [hcancel]
        _ ≤ C_Y * ((N t : ℕ) : ℝ) ^ (-(2 * p * ε)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNt_pos.le _)
    calc globalMultilinAvg R p (Θ t) (F t)
        ≤ ENNReal.ofReal C_p *
            ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ t j, eLpNorm (F t j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ β := hgp hR (Θ t) (F t)
      _ ≤ ENNReal.ofReal C_p *
            (ENNReal.ofReal (M_card ^ (p * E_p)) *
              (ENNReal.ofReal
                (((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p) * U)) :=
          mul_le_mul_right hfac _
      _ = ENNReal.ofReal (C_p * M_card ^ (p * E_p) *
            ((N t : ℕ) : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p)) * M_0 := by
          dsimp only [M_0]
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hNt_pos.le _),
            ← mul_assoc, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul hCp.le,
            ← ENNReal.ofReal_mul (mul_nonneg hCp.le (Real.rpow_nonneg hMcard_pos.le _)),
            mul_assoc]
      _ ≤ ENNReal.ofReal (C_Y * ((N t : ℕ) : ℝ) ^ (-(2 * p * ε))) * M_0 :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) M_0
  let X : ℕ → ℝ≥0∞ := fun t ↦ globalMultilinAvg ((N t : ℕ) : ℝ) (midExp k) (Θ t) (F t)
  let A_fac : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (C_step * ((N t : ℕ) : ℝ) ^ ε)
  let Y : ℕ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (C_Y * ((N t : ℕ) : ℝ) ^ (-(2 * p * ε))) * M_0
  have hstep : ∀ t < s, X t ≤ A_fac t * X (t + 1) ^ ((1 : ℝ) / 2) * Y t ^ ((1 : ℝ) / 2) := by
    intro t ht
    have hNt_pos : (0 : ℝ) < ((N t : ℕ) : ℝ) := Nat.cast_pos.mpr (hN_pos t)
    have hNt1_pos : (0 : ℝ) < ((N (t + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (hN_pos (t + 1))
    have h1 : X t ≤ ENNReal.ofReal (C_inf * ((N t : ℕ) : ℝ) ^ ε) *
        globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) (midExp k) (Θ t) (F t) := by
      rw [hN_real_sq t]
      exact hinf (N t) (hN_pos t) η hη σ hσ (Θ t)
        (fun j ↦ isPartialCubeTiling_image_boxGrid (hN_pos t) (S j))
        (hdet t ht.le) (F t) (hF_supp t ht.le)
    have h2 : globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) (midExp k) (Θ t) (F t) ≤
        globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) 2 (Θ t) (F t) ^ ((1 : ℝ) / 2) *
          globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) p (Θ t) (F t) ^ ((1 : ℝ) / 2) :=
      globalMultilinAvg_logConvex hNt1_pos (Θ t) (F t)
    have horth_glob : globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) 2 (Θ t) (F t) ≤
        ENNReal.ofReal (C_orth ^ (p / 2)) *
          globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) 2 (Θ (t + 1)) (F (t + 1)) := by
      let R1 : ℝ := ((N (t + 1) : ℕ) : ℝ)
      have hdvd : N t ∣ N (t + 1) := ⟨N t, hN_sq t⟩
      have hF_split : ∀ j (θ : EuclideanSpace ℝ (Fin (k + 1)))
          (x : EuclideanSpace ℝ (Fin (k + 2))),
          F t j θ x = ∑ θ' ∈ (Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ),
            F (t + 1) j θ' x := fun j θ x ↦ by
        have hsum_s : F t j θ =
            ∑ θ' ∈ (Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ),
              F (t + 1) j θ' := by
          dsimp only [F]
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext c
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            constructor
            · intro ⟨hcS, hct⟩
              refine ⟨boxGrid (k + 1) (N (t + 1)) c,
                ⟨Finset.mem_image_of_mem _ hcS, ?_⟩, hcS, rfl⟩
              rw [boxGrid_comp_of_dvd (hN_pos t) (hN_pos (t + 1)) hdvd c, hct]
            · rintro ⟨θ', ⟨_, hθ't⟩, hcS, rfl⟩
              exact ⟨hcS, by
                rwa [boxGrid_comp_of_dvd (hN_pos t) (hN_pos (t + 1)) hdvd c] at hθ't⟩
          · intro a _ b _ hab
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro c hca hcb
            exact hab ((Finset.mem_filter.mp hca).2.symm.trans (Finset.mem_filter.mp hcb).2)
        rw [hsum_s]; simp
      have hterm : ∀ m : Fin (k + 2) → ℤ,
          ∏ j : Fin (k + 2),
              (∑ θ ∈ Θ t j,
                weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2 (F t j θ) ^ (2 : ℝ)) ^ β ≤
            ENNReal.ofReal (C_orth ^ (p / 2)) *
              ∏ j : Fin (k + 2),
                (∑ θ' ∈ Θ (t + 1) j,
                  weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2
                    (F (t + 1) j θ') ^ (2 : ℝ)) ^ β := fun m ↦ by
        have hj : ∀ j : Fin (k + 2),
            (∑ θ ∈ Θ t j,
                weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2 (F t j θ) ^ (2 : ℝ)) ^ β ≤
              ENNReal.ofReal (C_orth ^ β) *
                (∑ θ' ∈ Θ (t + 1) j,
                  weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2
                    (F (t + 1) j θ') ^ (2 : ℝ)) ^ β := fun j ↦ by
          have hsum : ∑ θ ∈ Θ t j,
                weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2 (F t j θ) ^ (2 : ℝ) ≤
              ENNReal.ofReal C_orth *
                ∑ θ' ∈ Θ (t + 1) j,
                  weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2
                    (F (t + 1) j θ') ^ (2 : ℝ) := by
            have hθ : ∀ θ ∈ Θ t j,
                weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2 (F t j θ) ^ (2 : ℝ) ≤
                  ENNReal.ofReal C_orth *
                    ∑ θ' ∈ (Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ),
                      weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2
                        (F (t + 1) j θ') ^ (2 : ℝ) := fun θ _ ↦ by
              have hfun : (F t j θ : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) =
                  fun x ↦ ∑ θ' ∈ (Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ),
                    F (t + 1) j θ' x := funext (hF_split j θ)
              rw [hfun]
              exact horth R1⁻¹ R1 (inv_pos.mpr hNt1_pos) (by rw [inv_inv])
                ((Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ))
                ((isPartialCubeTiling_image_boxGrid (hN_pos (t + 1)) (S j)).subset
                  (Finset.filter_subset _ _))
                (F (t + 1) j)
                (fun θ' hθ' ξ hξ ↦
                  (mem_hypersurfaceVerticalNbhd_iff.mp
                    (hF_supp (t + 1) (Nat.succ_le_of_lt ht) j θ'
                      (Finset.mem_filter.mp hθ').1 hξ)).1)
                (sepGridCtr R1 m)
            calc ∑ θ ∈ Θ t j, _
                ≤ ∑ θ ∈ Θ t j, ENNReal.ofReal C_orth *
                    ∑ θ' ∈ (Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ),
                      weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2
                        (F (t + 1) j θ') ^ (2 : ℝ) := Finset.sum_le_sum hθ
              _ = ENNReal.ofReal C_orth *
                    ∑ θ ∈ Θ t j,
                      ∑ θ' ∈ (Θ (t + 1) j).filter (fun θ' ↦ boxGrid (k + 1) (N t) θ' = θ),
                        weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2
                          (F (t + 1) j θ') ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
              _ = ENNReal.ofReal C_orth * ∑ θ' ∈ Θ (t + 1) j, _ := by
                  congr 1
                  refine Finset.sum_fiberwise_of_maps_to (g := boxGrid (k + 1) (N t)) ?_ _
                  intro θ' hθ'
                  obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hθ'
                  rw [boxGrid_comp_of_dvd (hN_pos t) (hN_pos (t + 1)) hdvd c]
                  exact Finset.mem_image_of_mem _ hcS
          have hpow := ENNReal.rpow_le_rpow hsum hβ_pos.le
          rwa [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
            ENNReal.ofReal_rpow_of_pos hCorth] at hpow
        calc ∏ j : Fin (k + 2), _
            ≤ ∏ j : Fin (k + 2), (ENNReal.ofReal (C_orth ^ β) * _) :=
              Finset.prod_le_prod fun j _ ↦ hj j
          _ = ENNReal.ofReal (C_orth ^ (p / 2)) * ∏ j : Fin (k + 2), _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.ofReal_pow (Real.rpow_nonneg hCorth.le _),
                ← Real.rpow_natCast (C_orth ^ β), ← Real.rpow_mul hCorth.le,
                show β * ((k + 2 : ℕ) : ℝ) = p / 2 by
                  dsimp only [β]; push_cast; field_simp]
      calc globalMultilinAvg R1 2 (Θ t) (F t)
          = ENNReal.ofReal (R1 ^ (k + 2)) *
              ∑' m : Fin (k + 2) → ℤ, ∏ j : Fin (k + 2),
                (∑ θ ∈ Θ t j,
                  weightedCubeAvg (ballDecayExp k) (sepGridCtr R1 m) R1 2 (F t j θ) ^ (2 : ℝ)) ^
                  β := globalMultilinAvg_apply R1 2 (Θ t) (F t)
        _ ≤ ENNReal.ofReal (R1 ^ (k + 2)) *
              ∑' m : Fin (k + 2) → ℤ, ENNReal.ofReal (C_orth ^ (p / 2)) * _ :=
            mul_le_mul_right (tsum_le_tsum hterm) _
        _ = ENNReal.ofReal (C_orth ^ (p / 2)) *
              globalMultilinAvg R1 2 (Θ (t + 1)) (F (t + 1)) := by
            rw [ENNReal.tsum_mul_left, globalMultilinAvg_apply]; ring
    have hL2_le : globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) 2 (Θ t) (F t) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal ((C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2)) *
          X (t + 1) ^ ((1 : ℝ) / 2) := by
      have hcomb : globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) 2 (Θ t) (F t) ≤
          ENNReal.ofReal (C_orth ^ (p / 2) * C_m2) * X (t + 1) := by
        refine horth_glob.trans ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hCorth.le _), mul_assoc]
        exact mul_le_mul_right (hm2 hNt1_pos (Θ (t + 1)) (F (t + 1))) _
      have hpow := ENNReal.rpow_le_rpow hcomb (by positivity : (0 : ℝ) ≤ 1 / 2)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hCorth _) hCm2)] at hpow
    have hLp_le : globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) p (Θ t) (F t) ^ ((1 : ℝ) / 2) ≤
        Y t ^ ((1 : ℝ) / 2) :=
      ENNReal.rpow_le_rpow (hgp_bound t ht.le hNt1_pos) (by positivity)
    have hcoeff_le : C_inf * ((N t : ℕ) : ℝ) ^ ε * (C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2) ≤
        C_step * ((N t : ℕ) : ℝ) ^ ε := by
      have hle : C_inf * (C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2) ≤ C_step := le_max_right _ _
      calc C_inf * ((N t : ℕ) : ℝ) ^ ε * (C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2)
          = (C_inf * (C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2)) * ((N t : ℕ) : ℝ) ^ ε := by ring
        _ ≤ C_step * ((N t : ℕ) : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hNt_pos.le _)
    calc X t
        ≤ ENNReal.ofReal (C_inf * ((N t : ℕ) : ℝ) ^ ε) *
            (globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) 2 (Θ t) (F t) ^ ((1 : ℝ) / 2) *
              globalMultilinAvg ((N (t + 1) : ℕ) : ℝ) p (Θ t) (F t) ^ ((1 : ℝ) / 2)) :=
          h1.trans (mul_le_mul_right h2 _)
      _ ≤ ENNReal.ofReal (C_inf * ((N t : ℕ) : ℝ) ^ ε) *
            ((ENNReal.ofReal ((C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2)) *
                X (t + 1) ^ ((1 : ℝ) / 2)) * Y t ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_right (mul_le_mul' hL2_le hLp_le) _
      _ = ENNReal.ofReal (C_inf * ((N t : ℕ) : ℝ) ^ ε *
            (C_orth ^ (p / 2) * C_m2) ^ ((1 : ℝ) / 2)) *
            X (t + 1) ^ ((1 : ℝ) / 2) * Y t ^ ((1 : ℝ) / 2) := by
          conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ A_fac t * X (t + 1) ^ ((1 : ℝ) / 2) * Y t ^ ((1 : ℝ) / 2) := by
          dsimp only [A_fac]
          exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff_le) _) _
  have htele := telescoping_geom_induction X Y A_fac s hstep
  have hNt_rpow : ∀ t : ℕ, ((N t : ℕ) : ℝ) = (N₀ : ℝ) ^ ((2 : ℝ) ^ (t : ℝ)) := fun t ↦ by
    dsimp only [N]
    rw [Nat.cast_pow, ← Real.rpow_natCast (N₀ : ℝ), Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ) t]
  have hprodA : ∏ t ∈ Finset.range s, A_fac t ^ ((2 : ℝ) ^ (-(t : ℝ))) ≤
      ENNReal.ofReal (C_step ^ 2 * (N₀ : ℝ) ^ ((s : ℝ) * ε)) := by
    have hfac : ∀ t ∈ Finset.range s, A_fac t ^ ((2 : ℝ) ^ (-(t : ℝ))) =
        ENNReal.ofReal (C_step ^ ((2 : ℝ) ^ (-(t : ℝ)))) * ENNReal.ofReal ((N₀ : ℝ) ^ ε) :=
      fun t _ ↦ by
        have hw : (0 : ℝ) < (2 : ℝ) ^ (-(t : ℝ)) := by positivity
        dsimp only [A_fac]
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos hCstep_pos (by positivity)),
          Real.mul_rpow hCstep_pos.le (by positivity),
          ENNReal.ofReal_mul (Real.rpow_nonneg hCstep_pos.le _),
          hNt_rpow t, ← Real.rpow_mul hN₀_pos.le, ← Real.rpow_mul hN₀_pos.le]
        congr 3
        calc (2 : ℝ) ^ (t : ℝ) * ε * (2 : ℝ) ^ (-(t : ℝ))
            = ((2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-(t : ℝ))) * ε := by ring
          _ = ε := by rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← ENNReal.ofReal_pow (Real.rpow_nonneg hN₀_pos.le _),
      ← Real.rpow_natCast ((N₀ : ℝ) ^ ε), ← Real.rpow_mul hN₀_pos.le, mul_comm ε (s : ℝ)]
    have hCprod : ∏ t ∈ Finset.range s, ENNReal.ofReal (C_step ^ ((2 : ℝ) ^ (-(t : ℝ)))) =
        ENNReal.ofReal (C_step ^ (∑ t ∈ Finset.range s, (2 : ℝ) ^ (-(t : ℝ)))) := by
      rw [Real.rpow_sum_of_pos hCstep_pos,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg hCstep_pos.le _]
    rw [hCprod, ← ENNReal.ofReal_mul (Real.rpow_nonneg hCstep_pos.le _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hN₀_pos.le _))
    rw [← Real.rpow_natCast C_step 2]
    exact Real.rpow_le_rpow_of_exponent_le hCstep_ge1
      (by simpa using geom_pow_two_sum_le_two s)
  have hprodY : ∏ t ∈ Finset.range s, Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))) ≤
      ENNReal.ofReal (C_Y * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε))) *
        M_0 ^ (1 - (2 : ℝ) ^ (-(s : ℝ))) := by
    have hfac : ∀ t ∈ Finset.range s, Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))) =
        (ENNReal.ofReal (C_Y ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
          ENNReal.ofReal ((N₀ : ℝ) ^ (-(p * ε)))) *
          M_0 ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))) := fun t _ ↦ by
      have hw : (0 : ℝ) < (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)) := by positivity
      dsimp only [Y]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hw.le,
        ENNReal.ofReal_rpow_of_pos (mul_pos hCY_pos (by positivity)),
        Real.mul_rpow hCY_pos.le (by positivity),
        ENNReal.ofReal_mul (Real.rpow_nonneg hCY_pos.le _),
        hNt_rpow t, ← Real.rpow_mul hN₀_pos.le, ← Real.rpow_mul hN₀_pos.le]
      congr 4
      have hpow_half : (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)) = 1 / 2 := by
        rw [← Real.rpow_add zero_lt_two,
          show (t : ℝ) + -((t + 1 : ℕ) : ℝ) = -(1 : ℝ) by push_cast; ring,
          Real.rpow_neg_one, one_div]
      calc (2 : ℝ) ^ (t : ℝ) * -(2 * p * ε) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))
          = ((2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))) * -(2 * p * ε) := by ring
        _ = -(p * ε) := by rw [hpow_half]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hN₀_pos.le _),
      ← Real.rpow_natCast ((N₀ : ℝ) ^ (-(p * ε))), ← Real.rpow_mul hN₀_pos.le,
      show -(p * ε) * (s : ℝ) = -((s : ℝ) * p * ε) by ring]
    have hMprod : ∏ t ∈ Finset.range s, M_0 ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))) =
        M_0 ^ (1 - (2 : ℝ) ^ (-(s : ℝ))) := by
      rw [← geom_pow_two_sum s]
      suffices ∀ n : ℕ, ∏ t ∈ Finset.range n, M_0 ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ))) =
          M_0 ^ ∑ t ∈ Finset.range n, (2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)) from this s
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, ihm,
          ← ENNReal.rpow_add_of_nonneg _ _
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
    have hCprod : ∏ t ∈ Finset.range s,
          ENNReal.ofReal (C_Y ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal C_Y := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg hCY_pos.le _,
        ← Real.rpow_sum_of_pos hCY_pos, geom_pow_two_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      conv_rhs => rw [← Real.rpow_one C_Y]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℝ)) := by positivity
      exact Real.rpow_le_rpow_of_exponent_le hCY_ge1 (by linarith)
    rw [hMprod]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_mul hCY_pos.le]
    exact mul_le_mul_left hCprod _
  have hXs_le : X s ^ ((2 : ℝ) ^ (-(s : ℝ))) ≤
      ENNReal.ofReal C_end * M_0 ^ ((2 : ℝ) ^ (-(s : ℝ))) := by
    have hNs_pos : (0 : ℝ) < ((N s : ℕ) : ℝ) := Nat.cast_pos.mpr (hN_pos s)
    have hNs_ge1 : (1 : ℝ) ≤ ((N s : ℕ) : ℝ) := by exact_mod_cast hN_pos s
    have hXs1 : X s ≤ ENNReal.ofReal C_end * M_0 := by
      calc X s ≤ ENNReal.ofReal C_mp * globalMultilinAvg ((N s : ℕ) : ℝ) p (Θ s) (F s) :=
            hmp hNs_pos (Θ s) (F s)
        _ ≤ ENNReal.ofReal C_mp *
              (ENNReal.ofReal (C_Y * ((N s : ℕ) : ℝ) ^ (-(2 * p * ε))) * M_0) :=
            mul_le_mul_right (hgp_bound s le_rfl hNs_pos) _
        _ = ENNReal.ofReal (C_mp * C_Y * ((N s : ℕ) : ℝ) ^ (-(2 * p * ε))) * M_0 := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCmp.le]; congr 2; ring
        _ ≤ ENNReal.ofReal C_end * M_0 := by
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) M_0
            have hle1 : ((N s : ℕ) : ℝ) ^ (-(2 * p * ε)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hNs_ge1 (by nlinarith)
            calc C_mp * C_Y * ((N s : ℕ) : ℝ) ^ (-(2 * p * ε))
                ≤ C_mp * C_Y * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
              _ = C_mp * C_Y := mul_one _
              _ ≤ C_end := le_max_right _ _
    have hpow := ENNReal.rpow_le_rpow hXs1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(s : ℝ)))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos hCend_pos] at hpow
    refine hpow.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    conv_rhs => rw [← Real.rpow_one C_end]
    refine Real.rpow_le_rpow_of_exponent_le hCend_ge1 ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hX0_eq : X 0 = globalMultilinAvg (N₀ : ℝ) (midExp k)
      (fun j ↦ (S j).image (boxGrid (k + 1) N₀)) F₀ := by
    simp only [X, Θ, F, N, F₀, pow_zero, pow_one]
  rw [← hX0_eq]
  have h1m_nn : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(s : ℝ)) := by
    have hle1 : (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) s])
    linarith
  calc X 0
      ≤ (∏ t ∈ Finset.range s, A_fac t ^ ((2 : ℝ) ^ (-(t : ℝ)))) *
          (∏ t ∈ Finset.range s, Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
          X s ^ ((2 : ℝ) ^ (-(s : ℝ))) := htele
    _ ≤ ENNReal.ofReal (C_step ^ 2 * (N₀ : ℝ) ^ ((s : ℝ) * ε)) *
          (ENNReal.ofReal (C_Y * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε))) *
            M_0 ^ (1 - (2 : ℝ) ^ (-(s : ℝ)))) *
          (ENNReal.ofReal C_end * M_0 ^ ((2 : ℝ) ^ (-(s : ℝ)))) :=
        mul_le_mul' (mul_le_mul' hprodA hprodY) hXs_le
    _ = ENNReal.ofReal (C_tower * (N₀ : ℝ) ^ (-((s : ℝ) * (p - 1) * ε))) *
          (M_0 ^ (1 - (2 : ℝ) ^ (-(s : ℝ))) * M_0 ^ ((2 : ℝ) ^ (-(s : ℝ)))) := by
        have hN_combine : (N₀ : ℝ) ^ ((s : ℝ) * ε) * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε)) =
            (N₀ : ℝ) ^ (-((s : ℝ) * (p - 1) * ε)) := by
          rw [← Real.rpow_add hN₀_pos]; congr 1; ring
        have hC_eq : ENNReal.ofReal (C_step ^ 2 * (N₀ : ℝ) ^ ((s : ℝ) * ε)) *
            ENNReal.ofReal (C_Y * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε))) *
            ENNReal.ofReal C_end =
            ENNReal.ofReal (C_tower * (N₀ : ℝ) ^ (-((s : ℝ) * (p - 1) * ε))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [C_tower]
          calc C_step ^ 2 * (N₀ : ℝ) ^ ((s : ℝ) * ε) *
                (C_Y * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε))) * C_end
              = C_step ^ 2 * C_Y * C_end *
                  ((N₀ : ℝ) ^ ((s : ℝ) * ε) * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε))) := by ring
            _ = _ := by rw [hN_combine]
        calc _ = (ENNReal.ofReal (C_step ^ 2 * (N₀ : ℝ) ^ ((s : ℝ) * ε)) *
                    ENNReal.ofReal (C_Y * (N₀ : ℝ) ^ (-((s : ℝ) * p * ε))) *
                    ENNReal.ofReal C_end) *
                  (M_0 ^ (1 - (2 : ℝ) ^ (-(s : ℝ))) * M_0 ^ ((2 : ℝ) ^ (-(s : ℝ)))) := by ring
          _ = _ := by rw [hC_eq]
    _ = ENNReal.ofReal (C_tower * (N₀ : ℝ) ^ (-((s : ℝ) * (p - 1) * ε)) * D ^ p) * U := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h1m_nn (by positivity),
          sub_add_cancel, ENNReal.rpow_one]
        dsimp only [M_0]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end BroadTower

end MeasureTheory
