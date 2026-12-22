module

public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import PaperLib.Dynamics.Interval.Horseshoe.SymbolicEntropy
public import PaperLib.Dynamics.Interval.PiecewiseMonotone
public import PaperLib.Dynamics.Interval.Schwarzian
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.Dynamics.LinearDynamics.Defs

import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# Canonical Unimodal Models: Dyadic Exactness, Topological Entropy, and Arcsine Measure

Dynamical, ergodic, and entropy profile of the full symmetric tent map $T(x) = 1 - |2x - 1|$
(`Dynamics.tentMap`) and the logistic family $L_\mu(x) = \mu x(1 - x)$ (`Dynamics.logisticMap`,
`Dynamics.fullLogisticMap`) on $[0, 1]$, building on `PaperLib.Dynamics.IntervalMap.TentLogistic`
and bridging $T$ to $L_4$ via the Ulam–von Neumann order-preserving homeomorphism
`Dynamics.ulamHomeomorphIcc` ($h(x) = \sin^2(\pi x / 2)$) and the arcsine invariant probability
measure $\mu_{\mathrm{arc}} = h_*(\lambda|_{[0, 1]})$ (`Dynamics.arcsineMeasure`).

## Main declarations

- `Dynamics.tentMapIcc`, `Dynamics.tentMap_iterate_dyadic`, `Dynamics.lapNumber_tentMap_iterate`,
  `Dynamics.lapGrowthRate_tentMap`
- `Dynamics.exists_tentMap_iterate_image_eq_Icc`, `Dynamics.isTopologicallyMixing_tentMapIcc`,
  `Dynamics.ncard_fixedPoints_tentMap_iterate_inter_Icc`,
  `Dynamics.closure_periodicPts_tentMap_inter_Icc`, `Dynamics.isLiYorkeChaoticOn_tentMap`,
  `Dynamics.measurePreserving_tentMap_restrict_Icc`,
  `Dynamics.coverEntropy_le_log_of_lipschitz_Icc`, `Dynamics.coverEntropy_tentMap_Icc`
- `Dynamics.logisticFourIcc`, `Dynamics.mapsTo_logisticMap_Icc_iff`,
  `Dynamics.hasNegSchwarzianOn_logisticMap`, `Dynamics.deriv_logisticMap_eq_zero_iff`
- `Dynamics.ulamInvMap`, `Dynamics.ulamOrderIsoIcc`, `Dynamics.ulamHomeomorphIcc`,
  `Dynamics.semiconj_ulamHomeomorphIcc`, `Dynamics.arcsineMeasure`
- `Dynamics.exists_logisticFour_iterate_image_eq_Icc`,
  `Dynamics.isTopologicallyMixing_logisticFourIcc`,
  `Dynamics.ncard_fixedPoints_logisticFour_iterate_inter_Icc`,
  `Dynamics.closure_periodicPts_logisticFour_inter_Icc`, `Dynamics.isLiYorkeChaoticOn_logisticFour`,
  `Dynamics.coverEntropy_logisticFour_Icc`, `Dynamics.instIsProbabilityMeasureArcsineMeasure`,
  `Dynamics.arcsineMeasure_Icc`, `Dynamics.measurePreserving_logisticFour_arcsineMeasure`
-/

@[expose] public section

namespace Dynamics

open Filter Function MeasureTheory Set UniformSpace ExpGrowth
open scoped ENNReal SetRel Topology Uniformity

section Definitions

/-- The arcsine probability measure $\mu_{\mathrm{arc}} = h_*(\lambda|_{[0, 1]})$ on
$\mathbb{R}$, defined as the pushforward of restricted Lebesgue measure under
`Dynamics.ulamVonNeumannMap`. -/
noncomputable def arcsineMeasure : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).map ulamVonNeumannMap

/-- Definitional equation for `Dynamics.arcsineMeasure`. -/
theorem arcsineMeasure_def :
    arcsineMeasure = (volume.restrict (Icc (0 : ℝ) 1)).map ulamVonNeumannMap := rfl

end Definitions

section TentMapBasic

/-- Global $2$-Lipschitz bound $|T(x) - T(y)| \le 2 |x - y|$ for the tent map on $\mathbb{R}$. -/
theorem abs_tentMap_sub_le (x y : ℝ) : |tentMap x - tentMap y| ≤ 2 * |x - y| := by
  rw [show tentMap x - tentMap y = |2 * y - 1| - |2 * x - 1| by
    rw [tentMap_apply, tentMap_apply]; ring]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
    (by rw [show (2 * y - 1) - (2 * x - 1) = (-2) * (x - y) by ring, abs_mul]; norm_num)

/-- `Dynamics.tentMap` is globally Lipschitz with constant $2$ on $\mathbb{R}$. -/
theorem lipschitzWith_tentMap : LipschitzWith 2 tentMap :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]; exact abs_tentMap_sub_le x y

/-- `Dynamics.tentMap` maps $[0, 1]$ surjectively onto $[0, 1]$. -/
theorem image_tentMap_Icc : tentMap '' Icc 0 1 = Icc 0 1 :=
  Subset.antisymm (mapsTo_iff_image_subset.mp mapsTo_tentMap_Icc) fun y hy ↦
    ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by rw [tentMap_of_le_half (by linarith [hy.2])]; ring⟩

/-- Restriction $T|_{[0, 1]} : [0, 1] \to [0, 1]$ of `Dynamics.tentMap` to the unit interval. -/
def tentMapIcc : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  mapsTo_tentMap_Icc.restrict tentMap (Icc 0 1) (Icc 0 1)

/-- Definitional equation for `Dynamics.tentMapIcc`. -/
theorem tentMapIcc_def : tentMapIcc = mapsTo_tentMap_Icc.restrict tentMap (Icc 0 1) (Icc 0 1) := rfl

/-- Coercion of `Dynamics.tentMapIcc` to $\mathbb{R}$ agrees with `Dynamics.tentMap`. -/
@[simp, grind =] theorem coe_tentMapIcc (x : Icc (0 : ℝ) 1) : (tentMapIcc x : ℝ) = tentMap x := rfl

/-- Coercion of the $n$-th iterate of `Dynamics.tentMapIcc` to $\mathbb{R}$ equals the $n$-th
iterate of `Dynamics.tentMap`. -/
@[simp] theorem coe_tentMapIcc_iterate (n : ℕ) (x : Icc (0 : ℝ) 1) :
    ((tentMapIcc^[n] x : Icc (0 : ℝ) 1) : ℝ) = tentMap^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- **Dyadic sawtooth iterate formula**: for every $n \ge 1$, $k < 2^n$, and $t \in [0, 1]$,
$T^{[n]}((k + t) / 2^n)$ equals $t$ if $k$ is even and $1 - t$ if $k$ is odd. -/
theorem tentMap_iterate_dyadic {n k : ℕ} {t : ℝ} (hn : 1 ≤ n) (hk : k < 2 ^ n)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    tentMap^[n] (((k : ℝ) + t) / (2 : ℝ) ^ n) = if Even k then t else 1 - t := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction d generalizing k t with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, pow_one] at hk ⊢
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Nat.cast_zero, zero_add, Even.zero, ↓reduceIte]
      rw [tentMap_of_le_half (by linarith [ht.2])]; ring
    · simp only [Nat.cast_one, Nat.not_even_one, ↓reduceIte]
      rw [tentMap_of_half_le (by linarith [ht.1])]; ring
  | succ d ih =>
    let q := k / 2; let r := k % 2; let s : ℝ := ((r : ℝ) + t) / 2
    have hk_eq : k = 2 * q + r := (Nat.div_add_mod k 2).symm
    have hq_lt : q < 2 ^ (d + 1) := by
      have : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
      omega
    have hr_cases : r = 0 ∨ r = 1 := by dsimp [r]; omega
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
      rcases hr_cases with hr | hr <;> simp only [s, hr, Nat.cast_zero, Nat.cast_one, zero_add] <;>
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have harg : ((k : ℝ) + t) / (2 : ℝ) ^ (d + 1 + 1) = ((q : ℝ) + s) / (2 : ℝ) ^ (d + 1) := by
      rw [show (k : ℝ) = 2 * (q : ℝ) + (r : ℝ) by exact_mod_cast hk_eq]
      dsimp [s]; rw [pow_succ]; field_simp; ring
    rw [Function.iterate_succ', Function.comp_apply, harg, ih hs_mem hq_lt]
    have hts : tentMap s = if Even k then t else 1 - t := by
      rcases hr_cases with hr0 | hr1
      · have hke : Even k := by rw [hk_eq, hr0, add_zero]; exact even_two_mul q
        simp only [s, hr0, Nat.cast_zero, zero_add, hke, ↓reduceIte]
        rw [tentMap_of_le_half (by linarith [ht.2])]; ring
      · have hko : ¬ Even k := by rw [hk_eq, hr1, Nat.not_even_iff_odd]; exact ⟨q, rfl⟩
        simp only [s, hr1, Nat.cast_one, hko, ↓reduceIte]
        rw [tentMap_of_half_le (by linarith [ht.1])]; ring
    by_cases hqe : Even q
    · simp only [hqe, ↓reduceIte]
      exact hts
    · simp only [hqe, ↓reduceIte]
      exact (tentMap_one_sub s).trans hts

private lemma tentMap_iterate_one_eq_zero {n : ℕ} (hn : 1 ≤ n) : tentMap^[n] 1 = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · exact tentMap_one
    · rw [Function.iterate_succ_apply', ih hn_pos, tentMap_zero]

private lemma strictMono_tentNodes : StrictMono (![0, 1 / 2, 1] : Fin 3 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num

private lemma isLapSubdivision_tentMap :
    IsLapSubdivision tentMap 0 1 (![0, 1 / 2, 1] : Fin 3 → ℝ) := by
  let s : Fin 3 → ℝ := ![0, 1 / 2, 1]
  refine isLapSubdivision_iff.mpr
    ⟨Order.isIntervalSubdivision_iff.mpr ⟨strictMono_tentNodes.monotone, rfl, rfl⟩, fun i ↦ ?_⟩
  fin_cases i
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    have hx2 : x ≤ 1 / 2 := by have h := hx.2; dsimp [s] at h; linarith
    have hy2 : y ≤ 1 / 2 := by have h := hy.2; dsimp [s] at h; linarith
    rw [tentMap_of_le_half hx2, tentMap_of_le_half hy2]; linarith
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    have hx1 : 1 / 2 ≤ x := by have h := hx.1; dsimp [s] at h; linarith
    have hy1 : 1 / 2 ≤ y := by have h := hy.1; dsimp [s] at h; linarith
    rw [tentMap_of_half_le hx1, tentMap_of_half_le hy1]; linarith

/-- `Dynamics.tentMap` is piecewise monotone on $[0, 1]$. -/
theorem isPiecewiseMonotoneOnIcc_tentMap : IsPiecewiseMonotoneOnIcc tentMap 0 1 :=
  ⟨2, by omega, _, isLapSubdivision_tentMap⟩

/-- Every positive iterate $T^{[n]}$ ($n \ge 1$) of the tent map is piecewise monotone on
$[0, 1]$. -/
theorem isPiecewiseMonotoneOnIcc_tentMap_iterate {n : ℕ} (hn : 1 ≤ n) :
    IsPiecewiseMonotoneOnIcc (tentMap^[n]) 0 1 :=
  isPiecewiseMonotoneOnIcc_tentMap.iterate continuous_tentMap.continuousOn mapsTo_tentMap_Icc hn

/-- The lap number of `Dynamics.tentMap` on $[0, 1]$ equals $2$. -/
theorem lapNumber_tentMap : lapNumber tentMap 0 1 = 2 := by
  let s : Fin 3 → ℝ := ![0, 1 / 2, 1]
  refine le_antisymm (lapNumber_le_of_isLapSubdivision (by omega) isLapSubdivision_tentMap)
    (le_lapNumber_of_strictMono_alternating (x := s) isPiecewiseMonotoneOnIcc_tentMap (by omega)
      strictMono_tentNodes (by simp [s]) (by simp [s]) (Or.inl ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩))
  · fin_cases k <;> [exact (by change tentMap 0 < tentMap (1 / 2); norm_num [tentMap_apply]);
      exact (Nat.not_even_one hk).elim]
  · fin_cases k <;> [exact (Nat.not_odd_zero hk).elim;
      exact (by change tentMap 1 < tentMap (1 / 2); norm_num [tentMap_apply])]

/-- Exact lap number $\ell(T^{[n]}; [0, 1]) = 2^n$ for every $n \ge 1$. -/
theorem lapNumber_tentMap_iterate {n : ℕ} (hn : 1 ≤ n) : lapNumber (tentMap^[n]) 0 1 = 2 ^ n := by
  refine le_antisymm ?_ ?_
  · have hle := lapNumber_iterate_le_pow isPiecewiseMonotoneOnIcc_tentMap
      continuous_tentMap.continuousOn mapsTo_tentMap_Icc hn
    rwa [lapNumber_tentMap] at hle
  · let M : ℕ := 2 ^ n
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let x : Fin (M + 1) → ℝ := fun k ↦ (k.val : ℝ) / (2 : ℝ) ^ n
    have hxl : x (Fin.last M) ≤ 1 := by
      change ((Fin.last M).val : ℝ) / (2 : ℝ) ^ n ≤ 1
      rw [Fin.val_last]; dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpow_pos.ne']
    have hx_val : ∀ k : Fin (M + 1), tentMap^[n] (x k) = if Even k.val then 0 else 1 := fun k ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hlt | heq
      · simpa [x] using tentMap_iterate_dyadic hn hlt (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      · have hk_even : Even k.val := by
          rw [heq]; dsimp [M]; obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
          rw [pow_succ']; exact even_two_mul _
        have hx1 : x k = 1 := by
          dsimp [x]; rw [heq]; dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpow_pos.ne']
        rw [hx1, tentMap_iterate_one_eq_zero hn, ite_eq_left_iff.mpr fun h ↦ (h hk_even).elim]
    refine le_lapNumber_of_strictMono_alternating (x := x)
      (isPiecewiseMonotoneOnIcc_tentMap_iterate hn) (Nat.one_le_pow n 2 (by omega))
      (fun i j hij ↦ div_lt_div_of_pos_right (by exact_mod_cast Fin.lt_def.mp hij) hpow_pos)
      (by simp [x]) hxl (Or.inl ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩)
    · rw [hx_val k.castSucc, hx_val k.succ, Fin.val_castSucc, Fin.val_succ,
        ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
        ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hk.add_one h).elim]
      exact zero_lt_one
    · rw [hx_val k.castSucc, hx_val k.succ, Fin.val_castSucc, Fin.val_succ,
        ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr hk h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hk.add_one).elim]
      exact zero_lt_one

/-- The exponential lap growth rate $h_{\mathrm{lap}}(T; [0, 1])$ equals $\log 2$. -/
theorem lapGrowthRate_tentMap : lapGrowthRate tentMap 0 1 = Real.log 2 := by
  rw [lapGrowthRate_def]
  have hset : ((fun n : ℕ ↦ Real.log (lapNumber (tentMap^[n]) 0 1 : ℝ) / (n : ℝ)) '' Ici 1) =
      {Real.log 2} := Subset.antisymm
    (by rintro _ ⟨n, hn, rfl⟩; have hn1 := mem_Ici.mp hn; dsimp only
        rw [mem_singleton_iff, lapNumber_tentMap_iterate hn1, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_pow]
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp)
    (by rintro _ rfl; exact ⟨1, mem_Ici.mpr le_rfl, by simp [lapNumber_tentMap]⟩)
  rw [hset, csInf_singleton]

end TentMapBasic

section TentMapExactnessAndPeriodic

private lemma abs_sub_min_floor_le_one {q : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hq0 : 0 ≤ q) (hqM : q ≤ (M : ℝ)) : |q - ((min (M - 1) ⌊q⌋₊ : ℕ) : ℝ)| ≤ 1 := by
  rcases le_or_gt ⌊q⌋₊ (M - 1) with hfl | hfl
  · rw [min_eq_right hfl, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hq0))]
    linarith [Nat.lt_floor_add_one q]
  · rw [min_eq_left hfl.le]
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
    have hge : (M : ℝ) - 1 ≤ q := hM1 ▸ (Nat.cast_le.mpr hfl.le).trans (Nat.floor_le hq0)
    rw [hM1, abs_of_nonneg (by linarith)]; linarith

private lemma exists_dyadic_scale_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 / (2 : ℝ) ^ n < ε := by
  obtain ⟨N, hN_gt⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hpow_gt : 2 / ε < (2 : ℝ) ^ max N 1 :=
    hN_gt.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left N 1))
  rw [div_lt_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_right hpow_gt hε
  rw [div_mul_cancel₀ 2 hε.ne'] at this; linarith

private lemma dist_lt_of_mem_dyadic_cell {x₀ y : ℝ} {n : ℕ} {ε : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (h2_div : 2 / (2 : ℝ) ^ n < ε)
    (hy : y ∈ Icc (((min (2 ^ n - 1) ⌊x₀ * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n)
      ((((min (2 ^ n - 1) ⌊x₀ * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n)) :
    |y - x₀| < ε := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let k : ℕ := min (2 ^ n - 1) ⌊x₀ * (2 : ℝ) ^ n⌋₊
  have hk_diff := abs_sub_min_floor_le_one (Nat.one_le_pow n 2 (by omega))
    (mul_nonneg hx₀.1 hpow_pos.le) (by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith [hx₀.2])
  have h1 := (abs_le.mp hk_diff).1; have h2 := (abs_le.mp hk_diff).2
  have h3 := (div_le_iff₀ hpow_pos).mp hy.1; have h4 := (le_div_iff₀ hpow_pos).mp hy.2
  have hdiff_mul : |(y - x₀) * (2 : ℝ) ^ n| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hpow_pos] at hdiff_mul
  exact ((le_div_iff₀ hpow_pos).mpr hdiff_mul).trans_lt h2_div

/-- **Topological exactness of `Dynamics.tentMap` on $[0, 1]$**: for every nonempty subset
$U \subseteq [0, 1]$ open in the subspace topology of $[0, 1]$, there exists $N \in \mathbb{N}$
such that $T^{[n]}(U) = [0, 1]$ for all $n \ge N$. -/
theorem exists_tentMap_iterate_image_eq_Icc {U : Set ℝ}
    (hU_sub : U ⊆ Icc 0 1) (hU_ne : U.Nonempty)
    (hU_open : IsOpen ((Subtype.val ⁻¹' U) : Set (Icc (0 : ℝ) 1))) :
    ∃ N : ℕ, ∀ n ≥ N, tentMap^[n] '' U = Icc 0 1 := by
  obtain ⟨x₀, hx₀U⟩ := hU_ne
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU_open
  have hx₀V : x₀ ∈ V := by
    have : (⟨x₀, hU_sub hx₀U⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' U := hx₀U; rwa [← hV_eq] at this
  obtain ⟨ε, hε_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀V
  obtain ⟨N', hN'_ge1, h2_div_lt⟩ := exists_dyadic_scale_lt hε_pos
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N' := by positivity
  let k : ℕ := min (2 ^ N' - 1) ⌊x₀ * (2 : ℝ) ^ N'⌋₊
  have hk_lt : k < 2 ^ N' := by have := Nat.one_le_pow N' 2 (by omega); dsimp [k]; omega
  have hcell_sub : Icc ((k : ℝ) / (2 : ℝ) ^ N') (((k : ℝ) + 1) / (2 : ℝ) ^ N') ⊆ U := by
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨(div_nonneg (Nat.cast_nonneg _) hpow_pos.le).trans hy.1,
      hy.2.trans ((div_le_one hpow_pos).mpr (by exact_mod_cast hk_lt))⟩
    have hyV : (⟨y, hyI⟩ : Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V := hball_V (by
      simpa [Metric.mem_ball, Real.dist_eq] using
        dist_lt_of_mem_dyadic_cell (hU_sub hx₀U) h2_div_lt hy)
    rwa [hV_eq] at hyV
  have himg_N' : tentMap^[N'] '' U = Icc 0 1 := Subset.antisymm
    (mapsTo_iff_image_subset.mp ((mapsTo_tentMap_Icc.iterate N').mono_left hU_sub)) fun z hz ↦ by
    let t : ℝ := if Even k then z else 1 - z
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
      dsimp [t]; split_ifs <;> exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
    refine ⟨((k : ℝ) + t) / (2 : ℝ) ^ N', hcell_sub
      ⟨div_le_div_of_nonneg_right (by linarith [ht_mem.1]) hpow_pos.le,
        div_le_div_of_nonneg_right (by linarith [ht_mem.2]) hpow_pos.le⟩, ?_⟩
    rw [tentMap_iterate_dyadic hN'_ge1 hk_lt ht_mem]; dsimp [t]; split_ifs <;> ring
  refine ⟨N', fun n hn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm N' d, Function.iterate_add, image_comp, himg_N']
  clear hn hcell_sub himg_N'
  induction d with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ', image_comp, ih, image_tentMap_Icc]

private lemma isTopologicallyMixing_of_exact {X : Type*} [TopologicalSpace X] {f : X → X}
    (hex : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ N : ℕ, ∀ n ≥ N, f^[n] '' U = univ) :
    IsTopologicallyMixing f :=
  isTopologicallyMixing_iff.mpr fun U _ hU hUne _ hVne ↦
    let ⟨N, hN⟩ := hex U hU hUne; ⟨N, fun n hn ↦ by rw [hN n hn, univ_inter]; exact hVne⟩

/-- Subtype form of topological exactness: for every nonempty open subset $U \subseteq [0, 1]$,
there exists $N \in \mathbb{N}$ such that `tentMapIcc^[n] '' U = Set.univ` for all $n \ge N$. -/
theorem exists_tentMapIcc_iterate_image_eq_univ {U : Set (Icc (0 : ℝ) 1)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, tentMapIcc^[n] '' U = univ := by
  obtain ⟨N, hN⟩ := exists_tentMap_iterate_image_eq_Icc (U := Subtype.val '' U)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property) (hU_ne.image Subtype.val)
    ((preimage_image_eq U Subtype.val_injective).symm ▸ hU_open)
  refine ⟨N, fun n hn ↦ eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxy⟩ : (y : ℝ) ∈ tentMap^[n] '' (Subtype.val '' U) :=
    (hN n hn).symm ▸ y.property
  exact ⟨x, hxU, Subtype.ext (by simpa using hxy)⟩

/-- The restriction `Dynamics.tentMapIcc` of the tent map to $[0, 1]$ is topologically mixing. -/
theorem isTopologicallyMixing_tentMapIcc : IsTopologicallyMixing tentMapIcc :=
  isTopologicallyMixing_of_exact fun _ ↦ exists_tentMapIcc_iterate_image_eq_univ

private noncomputable def tentFixedPt (n : ℕ) (i : Fin (2 ^ n)) : ℝ :=
  if Even i.val then (i.val : ℝ) / ((2 : ℝ) ^ n - 1) else ((i.val : ℝ) + 1) / ((2 : ℝ) ^ n + 1)

private lemma tentFixedPt_spec {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin (2 ^ n),
      tentFixedPt n i ∈ Ico ((i.val : ℝ) / (2 : ℝ) ^ n) (((i.val : ℝ) + 1) / (2 : ℝ) ^ n) ∧
        IsFixedPt (tentMap^[n]) (tentFixedPt n i)) ∧
      fixedPoints (tentMap^[n]) ∩ Icc (0 : ℝ) 1 = range (tentFixedPt n) ∧
      Injective (tentFixedPt n) := by
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n :=
    by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hn : 2 ^ 1 ≤ 2 ^ n)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by linarith
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hadd_pos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by linarith
  have hmem_cell : ∀ i : Fin (2 ^ n),
      tentFixedPt n i ∈ Ico ((i.val : ℝ) / (2 : ℝ) ^ n) (((i.val : ℝ) + 1) / (2 : ℝ) ^ n) ∧
        IsFixedPt (tentMap^[n]) (tentFixedPt n i) := fun i ↦ by
    have hi_lt : (i.val : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast i.isLt
    rcases Nat.even_or_odd i.val with hie | hio
    · let t : ℝ := (i.val : ℝ) / ((2 : ℝ) ^ n - 1)
      have hi_le_sub2 : (i.val : ℝ) + 2 ≤ (2 : ℝ) ^ n := by
        obtain ⟨m, hm⟩ := hie
        obtain ⟨M, hM⟩ : Even (2 ^ n) := by
          obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
          rw [pow_succ']; exact even_two_mul _
        exact_mod_cast (by have := i.isLt; omega : i.val + 2 ≤ 2 ^ n)
      have ht_lt_one : t < 1 := (div_lt_one hsub_pos).mpr (by linarith)
      have harg : ((i.val : ℝ) + t) / (2 : ℝ) ^ n = t := by dsimp [t]; field_simp; ring
      have hp_eq : tentFixedPt n i = t := by simp [tentFixedPt, hie, t]
      have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hsub_pos.le
      refine ⟨hp_eq ▸ harg ▸ ⟨div_le_div_of_nonneg_right (by linarith) hpow_pos.le,
        div_lt_div_of_pos_right (by linarith) hpow_pos⟩, ?_⟩
      change tentMap^[n] (tentFixedPt n i) = tentFixedPt n i
      rw [hp_eq]; conv_lhs => rw [← harg]
      rw [tentMap_iterate_dyadic hn i.isLt ⟨ht_nonneg, ht_lt_one.le⟩]; simp [hie]
    · have hkne : ¬ Even i.val := Nat.not_even_iff_odd.mpr hio
      let t : ℝ := ((2 : ℝ) ^ n - (i.val : ℝ)) / ((2 : ℝ) ^ n + 1)
      have ht_pos : 0 < t := div_pos (by linarith) hadd_pos
      have ht_lt_one : t < 1 :=
        (div_lt_one hadd_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
      have harg : ((i.val : ℝ) + t) / (2 : ℝ) ^ n = tentFixedPt n i := by
        simp [tentFixedPt, hkne, t]; field_simp; ring
      refine ⟨harg ▸ ⟨div_le_div_of_nonneg_right (by linarith) hpow_pos.le,
        div_lt_div_of_pos_right (by linarith) hpow_pos⟩, ?_⟩
      change tentMap^[n] (tentFixedPt n i) = tentFixedPt n i
      conv_lhs => rw [← harg]
      rw [tentMap_iterate_dyadic hn i.isLt ⟨ht_pos.le, ht_lt_one.le⟩,
        ite_eq_right_iff.mpr fun h ↦ (hkne h).elim]; simp [tentFixedPt, hkne, t]; field_simp; ring
  have hinj : Injective (tentFixedPt n) := fun i j hij ↦ by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · linarith [(hmem_cell i).1.2, (hmem_cell j).1.1,
        div_le_div_of_nonneg_right (by exact_mod_cast hlt : (i.val : ℝ) + 1 ≤ j.val) hpow_pos.le]
    · exact Fin.ext heq
    · linarith [(hmem_cell j).1.2, (hmem_cell i).1.1,
        div_le_div_of_nonneg_right (by exact_mod_cast hgt : (j.val : ℝ) + 1 ≤ i.val) hpow_pos.le]
  refine ⟨hmem_cell, Subset.antisymm ?_ ?_, hinj⟩
  · rintro x ⟨hfx, hx0, hx1⟩
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
    · exfalso
      have h10 : (0 : ℝ) = 1 := (tentMap_iterate_one_eq_zero hn).symm.trans hfx.eq; norm_num at h10
    · let k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
      have hk_lt : k < 2 ^ n :=
        (Nat.floor_lt (mul_nonneg hx0 hpow_pos.le)).mpr (by push_cast; nlinarith)
      let t : ℝ := x * (2 : ℝ) ^ n - (k : ℝ)
      have hiter := tentMap_iterate_dyadic hn hk_lt
        ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hx0 hpow_pos.le)),
          by linarith [Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)]⟩
      rw [show ((k : ℝ) + t) / (2 : ℝ) ^ n = x by dsimp [t]; field_simp; ring, hfx.eq] at hiter
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      rcases Nat.even_or_odd k with hke | hko
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim] at hiter
        have hiter' : x = x * (2 : ℝ) ^ n - (k : ℝ) := hiter
        simp only [tentFixedPt, hke, ↓reduceIte]
        exact (div_eq_iff hsub_pos.ne').mpr (by linarith)
      · have hkne : ¬ Even k := Nat.not_even_iff_odd.mpr hko
        rw [ite_eq_right_iff.mpr fun h ↦ (hkne h).elim] at hiter
        have hiter' : x = 1 - (x * (2 : ℝ) ^ n - (k : ℝ)) := hiter
        simp only [tentFixedPt, hkne, ↓reduceIte]
        exact (div_eq_iff hadd_pos.ne').mpr (by linarith)
  · rintro _ ⟨i, rfl⟩
    exact ⟨(hmem_cell i).2, (div_nonneg (Nat.cast_nonneg _) hpow_pos.le).trans (hmem_cell i).1.1,
      (hmem_cell i).1.2.le.trans ((div_le_one hpow_pos).mpr (by exact_mod_cast i.isLt))⟩

/-- For every $n \ge 1$, the fixed-point set $\mathrm{Fix}(T^{[n]}) \cap [0, 1]$ is finite. -/
theorem finite_fixedPoints_tentMap_iterate_inter_Icc {n : ℕ} (hn : 1 ≤ n) :
    (fixedPoints (tentMap^[n]) ∩ Icc 0 1).Finite :=
  (tentFixedPt_spec hn).2.1 ▸ finite_range _

/-- For every $n \ge 1$, $|\mathrm{Fix}(T^{[n]}) \cap [0, 1]| = 2^n$. -/
theorem ncard_fixedPoints_tentMap_iterate_inter_Icc {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard (fixedPoints (tentMap^[n]) ∩ Icc 0 1) = 2 ^ n := by
  obtain ⟨_, hrange, hinj⟩ := tentFixedPt_spec hn
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The periodic points of `Dynamics.tentMap` in $[0, 1]$ are dense in the subspace $[0, 1]$. -/
theorem dense_periodicPts_tentMap_Icc :
    Dense ((Subtype.val ⁻¹' periodicPts tentMap) : Set (Icc (0 : ℝ) 1)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨x₀, hx₀U⟩
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open x₀ (by rwa [← hV_eq] at hx₀U)
  obtain ⟨n, hn_ge1, h2_div_lt⟩ := exists_dyadic_scale_lt hε_pos
  let k : ℕ := min (2 ^ n - 1) ⌊(x₀ : ℝ) * (2 : ℝ) ^ n⌋₊
  have hk_lt : k < 2 ^ n := by have := Nat.one_le_pow n 2 (by omega); dsimp [k]; omega
  obtain ⟨hcell, hrange, _⟩ := tentFixedPt_spec hn_ge1
  let p : ℝ := tentFixedPt n ⟨k, hk_lt⟩
  have hp_mem_fix : p ∈ fixedPoints (tentMap^[n]) ∩ Icc (0 : ℝ) 1 :=
    hrange ▸ ⟨⟨k, hk_lt⟩, rfl⟩
  have hp_dist : |p - (x₀ : ℝ)| < ε :=
    dist_lt_of_mem_dyadic_cell x₀.property h2_div_lt ⟨(hcell ⟨k, hk_lt⟩).1.1,
        (hcell ⟨k, hk_lt⟩).1.2.le⟩
  have hpV : p ∈ V := hball_V (by simpa [Metric.mem_ball, Real.dist_eq] using hp_dist)
  exact ⟨⟨p, hp_mem_fix.2⟩, by rwa [← hV_eq], mk_mem_periodicPts hn_ge1 hp_mem_fix.1⟩

private lemma closure_inter_Icc_of_dense {S : Set ℝ}
    (hd : Dense ((Subtype.val ⁻¹' S) : Set (Icc (0 : ℝ) 1))) :
    closure (S ∩ Icc 0 1) = Icc 0 1 := by
  refine Subset.antisymm (closure_minimal inter_subset_right isClosed_Icc) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hyU, hyS⟩ := hd.inter_open_nonempty (Subtype.val ⁻¹' Metric.ball x ε)
    (Metric.isOpen_ball.preimage continuous_subtypeVal) ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩
  exact ⟨y.val, ⟨hyS, y.property⟩, by simpa [Metric.mem_ball, dist_comm] using hyU⟩

/-- The closure in $\mathbb{R}$ of $\mathrm{Per}(T) \cap [0, 1]$ equals $[0, 1]$. -/
theorem closure_periodicPts_tentMap_inter_Icc :
    closure (periodicPts tentMap ∩ Icc 0 1) = Icc 0 1 :=
  closure_inter_Icc_of_dense dense_periodicPts_tentMap_Icc

/-- `Dynamics.tentMap` is Li–Yorke chaotic on $[0, 1]$. -/
theorem isLiYorkeChaoticOn_tentMap : IsLiYorkeChaoticOn tentMap (Icc 0 1) :=
  (le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
    continuous_tentMap.continuousOn mapsTo_tentMap_Icc ⟨by norm_num, by norm_num⟩
    minimalPeriod_tentMap_two_sevenths).2.2

end TentMapExactnessAndPeriodic

section TentMapMeasureAndEntropy

/-- `Dynamics.tentMap` preserves Lebesgue measure restricted to $[0, 1]$. -/
theorem measurePreserving_tentMap_restrict_Icc :
    MeasurePreserving tentMap (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) := by
  have hmeas : Measurable tentMap := continuous_tentMap.measurable
  refine ⟨hmeas, ?_⟩
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ :=
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (μ.map tentMap) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]; exact measure_lt_top μ univ⟩
  refine Measure.ext_of_Iic (μ.map tentMap) μ fun y ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]; dsimp [μ]
  rw [Measure.restrict_apply (measurableSet_Iic.preimage hmeas),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 0 with hy0 | hy0
  · have he1 : tentMap ⁻¹' Iic y ∩ Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦
        not_lt_of_ge (mapsTo_tentMap_Icc hx2).1 ((mem_Iic.mp hx1).trans_lt hy0)
    have he2 : Iic y ∩ Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦
        not_lt_of_ge hx2.1 ((mem_Iic.mp hx1).trans_lt hy0)
    rw [he1, he2]
  · rcases le_or_gt 1 y with hy1 | hy1
    · have hi1 : tentMap ⁻¹' Iic y ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
        inter_eq_right.mpr fun x hx ↦ (mapsTo_tentMap_Icc hx).2.trans hy1
      have hi2 : Iic y ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 :=
        inter_eq_right.mpr fun x hx ↦ hx.2.trans hy1
      rw [hi1, hi2]
    · have hset : tentMap ⁻¹' Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 (y / 2) ∪ Icc (1 - y / 2) 1 := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_union]
        refine ⟨fun ⟨hxy, hx0, hx1⟩ ↦ ?_, fun h ↦ h.elim
          (fun ⟨hx0, hxy⟩ ↦ ⟨by rw [tentMap_of_le_half (by linarith)]; linarith, hx0, by linarith⟩)
          (fun ⟨hxy, hx1⟩ ↦
            ⟨by rw [tentMap_of_half_le (by linarith)]; linarith, by linarith, hx1⟩)⟩
        rcases le_total x (1 / 2) with hhalf | hhalf
        · rw [tentMap_of_le_half hhalf] at hxy; exact Or.inl ⟨hx0, by linarith⟩
        · rw [tentMap_of_half_le hhalf] at hxy; exact Or.inr ⟨by linarith, hx1⟩
      have hdisj : Disjoint (Icc (0 : ℝ) (y / 2)) (Icc (1 - y / 2) 1) :=
        disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      have h2 : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 y := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨hxy, hx0, _⟩ ↦ ⟨hx0, hxy⟩, fun ⟨hx0, hxy⟩ ↦ ⟨hxy, hx0, hxy.trans hy1.le⟩⟩
      rw [hset, h2, measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        Real.volume_Icc, sub_zero, sub_zero, show (1 : ℝ) - (1 - y / 2) = y / 2 by ring,
        ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Lipschitz topological entropy upper bound on compact real intervals**: if $a \le b$,
$L \ge 1$, $g([a, b]) \subseteq [a, b]$, and $|g(x) - g(y)| \le L |x - y|$ for all
$x, y \in [a, b]$, then $h_{\mathrm{top}}(g; [a, b]) \le \log L$. -/
theorem coverEntropy_le_log_of_lipschitz_Icc {g : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hL : 1 ≤ L) (hmaps : MapsTo g (Icc a b) (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|) :
    coverEntropy g (Icc a b) ≤ ((Real.log L : ℝ) : EReal) := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  refine iSup₂_le fun W hW ↦ ?_
  obtain ⟨U, hU_uni, _, hU_W⟩ := comp_symm_mem_uniformity_sets hW
  obtain ⟨ε, hε, hε_U⟩ := Metric.mem_uniformity_dist.mp hU_uni
  have hiter_lip : ∀ k : ℕ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |g^[k] x - g^[k] y| ≤ L ^ k * |x - y| := fun k ↦ by
    induction k with
    | zero => intro _ _ _ _; simp
    | succ k ih =>
      intro x hx y hy; rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply]
      exact (hlip _ (hmaps.iterate k hx) _ (hmaps.iterate k hy)).trans
        ((mul_le_mul_of_nonneg_left (ih x hx y hy) (by positivity)).trans_eq
          (by rw [pow_succ']; ring))
  have hcard_le : ∀ n : ℕ, 1 ≤ n → (coverMincard g (Icc a b) U n).toENNReal ≤
      ENNReal.ofReal ((b - a) / ε + 1) * (ENNReal.ofReal L) ^ n := fun n _ ↦ by
    let M : ℕ := ⌊(b - a) * L ^ n / ε⌋₊ + 1
    have hM_pos : 0 < (M : ℝ) := by positivity
    have hLn_pos : 0 < L ^ n := pow_pos hL_pos n
    have hba_lt : b - a < (M : ℝ) * (ε / L ^ n) := by
      have h1 : (b - a) * L ^ n / ε < (M : ℝ) := by
        dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hε] at h1; rw [mul_div_assoc', lt_div_iff₀ hLn_pos]; linarith
    let S : Finset ℝ := (Finset.range M).image (fun j : ℕ ↦ a + (j : ℝ) * (b - a) / (M : ℝ))
    have hcov : IsDynCoverOf g (Icc a b) U n S := fun x hx ↦ by
      let j : ℕ := min (M - 1) ⌊(x - a) * (M : ℝ) / (b - a)⌋₊
      have hj_lt : j < M := by dsimp [j]; omega
      let z : ℝ := a + (j : ℝ) * (b - a) / (M : ℝ)
      have hz_S : z ∈ (S : Set ℝ) := by
        simp only [S, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]; exact ⟨j, hj_lt, rfl⟩
      have hz_Icc : z ∈ Icc a b := by
        have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt.le
        have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
        have h0 : 0 ≤ (j : ℝ) * (b - a) / (M : ℝ) := by positivity
        have hle : (j : ℝ) * (b - a) / (M : ℝ) ≤ b - a := by rw [div_le_iff₀ hM_pos]; nlinarith
        exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hdist_xz : |x - z| ≤ (b - a) / (M : ℝ) := by
        rcases hab.eq_or_lt with rfl | hab_lt
        · dsimp [z]; rw [hx.1.antisymm hx.2]; simp
        · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
          have hxa0 : 0 ≤ x - a := sub_nonneg.mpr hx.1
          let q : ℝ := (x - a) * (M : ℝ) / (b - a)
          have hM1 : 1 ≤ M := Nat.succ_pos _
          have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hxa0 hM_pos.le) hba_pos.le
          have hqM : q ≤ (M : ℝ) := (div_le_iff₀ hba_pos).mpr (by nlinarith [hx.2])
          have hj_diff := abs_sub_min_floor_le_one hM1 hq0 hqM
          rw [show x - z = (q - (j : ℝ)) * ((b - a) / (M : ℝ)) by dsimp [z, q]; field_simp; ring,
            abs_mul, abs_of_pos (div_pos hba_pos hM_pos)]
          exact mul_le_of_le_one_left (div_pos hba_pos hM_pos).le hj_diff
      refine ⟨z, hz_S, mem_dynEntourage.mpr fun k hk ↦ hε_U ?_⟩
      rw [Real.dist_eq]
      exact (hiter_lip k x hx z hz_Icc).trans_lt
        (((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hk.le) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hdist_xz hLn_pos.le)).trans_lt
          ((mul_lt_mul_of_pos_left ((div_lt_iff₀ hM_pos).mpr (by linarith)) hLn_pos).trans_eq
            (mul_div_cancel₀ ε hLn_pos.ne')))
    have hcard_S : S.card ≤ M := Finset.card_image_le.trans (by simp)
    have hmin_enat : coverMincard g (Icc a b) U n ≤ (M : ENat) :=
      hcov.coverMincard_le_card.trans (Nat.cast_le.mpr hcard_S)
    have hmin_le : (coverMincard g (Icc a b) U n).toENNReal ≤ (M : ℝ≥0∞) :=
      (ENat.toENNReal_mono hmin_enat).trans_eq (by simp)
    refine hmin_le.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hL_pos.le,
      ← ENNReal.ofReal_mul (by have := sub_nonneg.mpr hab; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfl := Nat.floor_le (a := (b - a) * L ^ n / ε) (by have := sub_nonneg.mpr hab; positivity)
    have h1_le_Ln : (1 : ℝ) ≤ L ^ n := one_le_pow₀ hL
    have : (b - a) * L ^ n / ε = ((b - a) / ε) * L ^ n := by ring
    dsimp [M]; push_cast; linarith
  calc coverEntropyEntourage g (Icc a b) W
      ≤ coverEntropyEntourage g (Icc a b) (U ○ U) := coverEntropyEntourage_antitone g (Icc a b) hU_W
    _ ≤ coverEntropyEntourage g (Icc a b) U :=
        (coverEntropyEntourage_le_coverEntropyInfEntourage hmaps).trans
          (coverEntropyInfEntourage_le_coverEntropyEntourage g (Icc a b) U)
    _ ≤ expGrowthSup (fun n ↦ (ENNReal.ofReal L) ^ n) :=
        expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top (eventually_atTop.mpr ⟨1, hcard_le⟩)
    _ = ((Real.log L : ℝ) : EReal) := by rw [expGrowthSup_pow, ENNReal.log_ofReal_of_pos hL_pos]

private lemma isIntervalHorseshoe_tentMap_dyadic {m : ℕ} (hm : 2 ≤ m) :
    IsIntervalHorseshoe (tentMap^[m])
      (fun j : Fin (2 ^ (m - 1)) ↦ (2 * (j.val : ℝ)) / (2 : ℝ) ^ m)
      (fun j : Fin (2 ^ (m - 1)) ↦ (2 * (j.val : ℝ) + 1) / (2 : ℝ) ^ m) ∧
      (⋃ j : Fin (2 ^ (m - 1)),
        Icc ((2 * (j.val : ℝ)) / (2 : ℝ) ^ m) ((2 * (j.val : ℝ) + 1) / (2 : ℝ) ^ m)) ⊆
        Icc 0 1 := by
  have hpow_m_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsub : ∀ j : Fin (2 ^ (m - 1)),
      Icc ((2 * (j.val : ℝ)) / (2 : ℝ) ^ m)
        ((2 * (j.val : ℝ) + 1) / (2 : ℝ) ^ m) ⊆ Icc 0 1 := fun j _ hx ↦ by
    have hlt : 2 * j.val < 2 ^ m := by have := j.isLt; omega
    exact ⟨(by positivity : (0 : ℝ) ≤ (2 * (j.val : ℝ)) / (2 : ℝ) ^ m).trans hx.1,
      hx.2.trans ((div_le_one hpow_pos).mpr (by exact_mod_cast hlt))⟩
  refine ⟨⟨fun i j hij ↦ disjoint_left.mpr fun x hxi hxj ↦ ?_,
    fun _ ↦ (continuous_tentMap.iterate m).continuousOn, fun i j ↦ ?_⟩, iUnion_subset hsub⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      linarith [hxi.2, hxj.1, (div_lt_div_of_pos_right (by linarith) hpow_pos :
        (2 * (i.val : ℝ) + 1) / (2 : ℝ) ^ m < (2 * (j.val : ℝ)) / (2 : ℝ) ^ m)]
    · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      linarith [hxj.2, hxi.1, (div_lt_div_of_pos_right (by linarith) hpow_pos :
        (2 * (j.val : ℝ) + 1) / (2 : ℝ) ^ m < (2 * (i.val : ℝ)) / (2 : ℝ) ^ m)]
  · have h2i_lt : 2 * i.val < 2 ^ m := by have := i.isLt; omega
    have hcov_full : IntervalCovers (tentMap^[m])
        ((2 * (i.val : ℝ)) / (2 : ℝ) ^ m) ((2 * (i.val : ℝ) + 1) / (2 : ℝ) ^ m) 0 1 :=
      ⟨div_le_div_of_nonneg_right (by linarith) hpow_pos.le, zero_le_one, fun y hy ↦
        ⟨((2 * i.val : ℕ) + y) / (2 : ℝ) ^ m, by
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          exact ⟨div_le_div_of_nonneg_right (by linarith [hy.1]) hpow_pos.le,
            div_le_div_of_nonneg_right (by linarith [hy.2]) hpow_pos.le⟩,
          by simpa [even_two_mul] using tentMap_iterate_dyadic (by omega) h2i_lt hy⟩⟩
    exact hcov_full.mono_right (by positivity)
      (hsub j ⟨div_le_div_of_nonneg_right (by linarith) hpow_pos.le, le_rfl⟩).2
      (div_le_div_of_nonneg_right (by linarith) hpow_pos.le)

private lemma log_two_le_coverEntropy_tentMap :
    ((Real.log 2 : ℝ) : EReal) ≤ coverEntropy tentMap (Icc 0 1) := by
  have hbound : ∀ m : ℕ, 2 ≤ m →
      (((((m - 1 : ℕ) : ℝ) * Real.log 2) / (m : ℝ) : ℝ) : EReal) ≤
        coverEntropy tentMap (Icc 0 1) := fun m hm ↦ by
    obtain ⟨hh, hsub⟩ := isIntervalHorseshoe_tentMap_dyadic hm
    have : Nonempty (Fin (2 ^ (m - 1))) := ⟨⟨0, Nat.pos_of_ne_zero (by positivity)⟩⟩
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using
      hh.le_coverEntropy_of_iterate (by omega) hsub
  refine le_of_tendsto (EReal.tendsto_coe.mpr ?_) (eventually_atTop.mpr ⟨2, hbound⟩)
  have h1 : Tendsto (fun m : ℕ ↦ (1 - 1 / (m : ℝ)) * Real.log 2) atTop
      (𝓝 ((1 - 0) * Real.log 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
      tendsto_const_nhds
  rw [sub_zero, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hm, Nat.cast_one]; field_simp

/-- **Exact topological entropy of the full tent map**: $h_{\mathrm{top}}(T; [0, 1]) = \log 2$. -/
theorem coverEntropy_tentMap_Icc :
    coverEntropy tentMap (Icc 0 1) = ((Real.log 2 : ℝ) : EReal) :=
  le_antisymm
    (coverEntropy_le_log_of_lipschitz_Icc zero_le_one (by norm_num) mapsTo_tentMap_Icc
      fun x _ y _ ↦ abs_tentMap_sub_le x y)
    log_two_le_coverEntropy_tentMap

end TentMapMeasureAndEntropy

section LogisticAndUlamConjugacy

/-- `Dynamics.logisticMap` $\mu$ maps $[0, 1]$ into $[0, 1]$ if and only if $0 \le \mu \le 4$. -/
theorem mapsTo_logisticMap_Icc_iff {μ : ℝ} :
    MapsTo (logisticMap μ) (Icc 0 1) (Icc 0 1) ↔ μ ∈ Icc 0 4 := by
  refine ⟨fun h ↦ ?_, fun ⟨hμ0, hμ4⟩ ↦ mapsTo_logisticMap_unitInterval hμ0 hμ4⟩
  have hhalf : logisticMap μ (1 / 2) ∈ Icc 0 1 := h ⟨by norm_num, by norm_num⟩
  rw [logisticMap_half] at hhalf
  exact ⟨by linarith [hhalf.1], by linarith [hhalf.2]⟩

/-- Direct-image characterization: $L_\mu([0, 1]) \subseteq [0, 1]$ iff $0 \le \mu \le 4$. -/
theorem image_logisticMap_Icc_subset_iff {μ : ℝ} :
    logisticMap μ '' Icc 0 1 ⊆ Icc 0 1 ↔ μ ∈ Icc 0 4 :=
  mapsTo_iff_image_subset.symm.trans mapsTo_logisticMap_Icc_iff

/-- `Dynamics.logisticMap` $4$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_logisticFour_Icc : MapsTo (logisticMap 4) (Icc 0 1) (Icc 0 1) :=
  mapsTo_fullLogisticMap_unitInterval

/-- Restriction $L_4|_{[0, 1]} : [0, 1] \to [0, 1]$ of $L_4$ to the unit interval. -/
def logisticFourIcc : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  mapsTo_logisticFour_Icc.restrict (logisticMap 4) (Icc 0 1) (Icc 0 1)

/-- Definitional equation for `Dynamics.logisticFourIcc`. -/
theorem logisticFourIcc_def :
    logisticFourIcc = mapsTo_logisticFour_Icc.restrict (logisticMap 4) (Icc 0 1) (Icc 0 1) := rfl

/-- Coercion of `Dynamics.logisticFourIcc` to $\mathbb{R}$ agrees with `Dynamics.logisticMap 4`. -/
@[simp, grind =]
theorem coe_logisticFourIcc (x : Icc (0 : ℝ) 1) : (logisticFourIcc x : ℝ) = logisticMap 4 x := rfl

/-- Coercion of the $n$-th iterate of `Dynamics.logisticFourIcc` to $\mathbb{R}$ equals the $n$-th
iterate of `Dynamics.logisticMap 4`. -/
@[simp]
theorem coe_logisticFourIcc_iterate (n : ℕ) (x : Icc (0 : ℝ) 1) :
    ((logisticFourIcc^[n] x : Icc (0 : ℝ) 1) : ℝ) = (logisticMap 4)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- For every $\mu \ne 0$, `Dynamics.logisticMap` $\mu$ has negative Schwarzian derivative on every
subset $U \subseteq \mathbb{R}$ (in particular on `Set.univ`). -/
theorem hasNegSchwarzianOn_logisticMap {μ : ℝ} (hμ : μ ≠ 0) (U : Set ℝ) :
    HasNegSchwarzianOn (logisticMap μ) U :=
  (show logisticMap μ = fun x : ℝ ↦ (-μ) * x ^ 2 + μ * x + 0 by
    ext x; rw [logisticMap_apply]; ring) ▸ hasNegSchwarzianOn_quadratic (neg_ne_zero.mpr hμ) U

/-- First derivative $L'_\mu(x) = \mu(1 - 2x)$ of `Dynamics.logisticMap`. -/
theorem deriv_logisticMap (μ x : ℝ) : deriv (logisticMap μ) x = μ * (1 - 2 * x) := by
  rw [logisticMap_def]
  exact ((((hasDerivAt_id x).const_mul μ).mul
    ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
      (by ring : (μ * 1) * (1 - x) + (μ * x) * (0 - 1) = μ * (1 - 2 * x))).deriv

/-- Whenever $\mu \ne 0$, `Dynamics.logisticMap` $\mu$ has a unique critical point on
$\mathbb{R}$, located at $x = 1 / 2$. -/
theorem deriv_logisticMap_eq_zero_iff {μ x : ℝ} (hμ : μ ≠ 0) :
    deriv (logisticMap μ) x = 0 ↔ x = 1 / 2 := by
  rw [deriv_logisticMap, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ (hμ h0).elim) (fun h1 ↦ by linarith),
    fun hx ↦ Or.inr (by linarith)⟩

/-- Explicit inverse $h^{-1}(y) = \frac{2}{\pi} \arcsin(\sqrt{y})$ of
`Dynamics.ulamVonNeumannMap` on $[0, 1]$. -/
noncomputable def ulamInvMap (y : ℝ) : ℝ := 2 / Real.pi * Real.arcsin (Real.sqrt y)

/-- Definitional equation for `Dynamics.ulamInvMap`. -/
theorem ulamInvMap_def : ulamInvMap = fun y : ℝ ↦ 2 / Real.pi * Real.arcsin (Real.sqrt y) := rfl

/-- Pointwise evaluation formula for `Dynamics.ulamInvMap`. -/
@[grind =]
theorem ulamInvMap_apply (y : ℝ) : ulamInvMap y = 2 / Real.pi * Real.arcsin (Real.sqrt y) := rfl

/-- `Dynamics.ulamInvMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_ulamInvMap_Icc : MapsTo ulamInvMap (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  rintro y ⟨_, _⟩; rw [ulamInvMap_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc0 : 0 ≤ Real.arcsin (Real.sqrt y) := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg y)
  have harc1 : Real.arcsin (Real.sqrt y) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left harc1 (by positivity)).trans_eq (by field_simp)⟩

/-- Left-inverse identity `ulamInvMap (ulamVonNeumannMap x) = x` on $[0, 1]$. -/
theorem ulamInvMap_ulamVonNeumannMap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ulamInvMap (ulamVonNeumannMap x) = x := by
  rw [ulamInvMap_apply, ulamVonNeumannMap_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 ≤ Real.sin (Real.pi * x / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  rw [Real.sqrt_sq hsin, Real.arcsin_sin (by nlinarith [hx.1]) (by nlinarith [hx.2])]; field_simp

/-- Right-inverse identity `ulamVonNeumannMap (ulamInvMap y) = y` on $[0, 1]$. -/
theorem ulamVonNeumannMap_ulamInvMap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ulamVonNeumannMap (ulamInvMap y) = y := by
  rw [ulamInvMap_apply, ulamVonNeumannMap_apply]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show Real.pi * (2 / Real.pi * Real.arcsin (Real.sqrt y)) / 2 = Real.arcsin (Real.sqrt y)
      by field_simp,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg y]) (Real.sqrt_le_one.mpr hy.2),
    Real.sq_sqrt hy.1]

/-- Order isomorphism $[0, 1] \simeq_o [0, 1]$ induced by `Dynamics.ulamVonNeumannMap` and
`Dynamics.ulamInvMap`. -/
noncomputable def ulamOrderIsoIcc : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1 where
  toFun x := ⟨ulamVonNeumannMap x, mapsTo_ulamVonNeumannMap_unitInterval x.property⟩
  invFun y := ⟨ulamInvMap y, mapsTo_ulamInvMap_Icc y.property⟩
  left_inv x := Subtype.ext (ulamInvMap_ulamVonNeumannMap x.property)
  right_inv y := Subtype.ext (ulamVonNeumannMap_ulamInvMap y.property)
  map_rel_iff' {x y} := ⟨fun h ↦ by
      by_contra! hlt
      exact not_lt_of_ge (Subtype.mk_le_mk.mp h)
        (strictMonoOn_ulamVonNeumannMap y.property x.property (Subtype.coe_lt_coe.mpr hlt)),
    fun h ↦ (eq_or_lt_of_le (Subtype.coe_le_coe.mpr h)).elim
      (fun heq ↦ Subtype.mk_le_mk.mpr (congrArg ulamVonNeumannMap heq).le)
      (fun hlt ↦ Subtype.mk_le_mk.mpr
          (strictMonoOn_ulamVonNeumannMap x.property y.property hlt).le)⟩

/-- Definitional formula for `Dynamics.ulamOrderIsoIcc` on $[0, 1]$. -/
theorem ulamOrderIsoIcc_def (x : Icc (0 : ℝ) 1) :
    ulamOrderIsoIcc x =
        ⟨ulamVonNeumannMap x, mapsTo_ulamVonNeumannMap_unitInterval x.property⟩ := rfl

/-- Coercion of `Dynamics.ulamOrderIsoIcc` to $\mathbb{R}$ agrees with
`Dynamics.ulamVonNeumannMap`. -/
@[simp, grind =] theorem coe_ulamOrderIsoIcc_apply (x : Icc (0 : ℝ) 1) :
    (ulamOrderIsoIcc x : ℝ) = ulamVonNeumannMap x := rfl

/-- Coercion of `Dynamics.ulamOrderIsoIcc.symm` to $\mathbb{R}$ agrees with
`Dynamics.ulamInvMap`. -/
@[simp, grind =] theorem coe_ulamOrderIsoIcc_symm_apply (y : Icc (0 : ℝ) 1) :
    (ulamOrderIsoIcc.symm y : ℝ) = ulamInvMap y := rfl

/-- Topological homeomorphism $[0, 1] \simeq_t [0, 1]$ induced by `Dynamics.ulamOrderIsoIcc`. -/
noncomputable def ulamHomeomorphIcc : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := ulamOrderIsoIcc.toHomeomorph

/-- Definitional equation for `Dynamics.ulamHomeomorphIcc` via `Dynamics.ulamOrderIsoIcc`. -/
theorem ulamHomeomorphIcc_def : ulamHomeomorphIcc = ulamOrderIsoIcc.toHomeomorph := rfl

/-- Coercion of `Dynamics.ulamHomeomorphIcc` to $\mathbb{R}$ agrees with
`Dynamics.ulamVonNeumannMap`. -/
@[simp, grind =] theorem coe_ulamHomeomorphIcc_apply (x : Icc (0 : ℝ) 1) :
    (ulamHomeomorphIcc x : ℝ) = ulamVonNeumannMap x := rfl

/-- Coercion of `Dynamics.ulamHomeomorphIcc.symm` to $\mathbb{R}$ agrees with
`Dynamics.ulamInvMap`. -/
@[simp, grind =] theorem coe_ulamHomeomorphIcc_symm_apply (y : Icc (0 : ℝ) 1) :
    (ulamHomeomorphIcc.symm y : ℝ) = ulamInvMap y := rfl

/-- Bundled topological conjugacy on $[0, 1]$: `ulamHomeomorphIcc` conjugates `tentMapIcc` to
`logisticFourIcc`. -/
theorem semiconj_ulamHomeomorphIcc : Semiconj ulamHomeomorphIcc tentMapIcc logisticFourIcc :=
  fun x ↦ Subtype.ext <| by
    change ulamVonNeumannMap (tentMap x) = logisticMap 4 (ulamVonNeumannMap x)
    rw [← fullLogisticMap_def]
    exact ulamVonNeumannMap_tentMap x

/-- Inverse conjugacy on $[0, 1]$: `ulamHomeomorphIcc.symm` conjugates `logisticFourIcc` to
`tentMapIcc`. -/
theorem semiconj_ulamHomeomorphIcc_symm :
    Semiconj ulamHomeomorphIcc.symm logisticFourIcc tentMapIcc := fun y ↦
  ulamHomeomorphIcc.injective <| by
    have h1 := semiconj_ulamHomeomorphIcc (ulamHomeomorphIcc.symm y)
    rw [ulamHomeomorphIcc.apply_symm_apply] at h1
    rw [ulamHomeomorphIcc.apply_symm_apply, h1]

end LogisticAndUlamConjugacy

section LogisticFourProfile

/-- Subtype topological exactness of $L_4|_{[0, 1]}$: for every nonempty open set
$V \subseteq [0, 1]$, there exists $N \in \mathbb{N}$ such that `logisticFourIcc^[n] '' V = univ`
for all $n \ge N$. -/
theorem exists_logisticFourIcc_iterate_image_eq_univ {V : Set (Icc (0 : ℝ) 1)}
    (hV_open : IsOpen V) (hV_ne : V.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, logisticFourIcc^[n] '' V = univ := by
  obtain ⟨y₀, hy₀⟩ := hV_ne
  obtain ⟨N, hN⟩ := exists_tentMapIcc_iterate_image_eq_univ
    (hV_open.preimage ulamHomeomorphIcc.continuous)
    ⟨ulamHomeomorphIcc.symm y₀, by simpa using hy₀⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← ulamHomeomorphIcc.surjective.image_preimage V, ← image_comp,
    ← (semiconj_ulamHomeomorphIcc.iterate_right n).comp_eq, image_comp, hN n hn]
  exact eq_univ_iff_forall.mpr fun y ↦
    ⟨ulamHomeomorphIcc.symm y, trivial, ulamHomeomorphIcc.apply_symm_apply y⟩

/-- **Topological exactness of $L_4$ on $[0, 1]$**: for every nonempty subset $V \subseteq [0, 1]$
open in the subspace topology of $[0, 1]$, there exists $N \in \mathbb{N}$ such that
$L_4^{[n]}(V) = [0, 1]$ for all $n \ge N$. -/
theorem exists_logisticFour_iterate_image_eq_Icc {V : Set ℝ}
    (hV_sub : V ⊆ Icc 0 1) (hV_ne : V.Nonempty)
    (hV_open : IsOpen ((Subtype.val ⁻¹' V) : Set (Icc (0 : ℝ) 1))) :
    ∃ N : ℕ, ∀ n ≥ N, (logisticMap 4)^[n] '' V = Icc 0 1 := by
  obtain ⟨y₀, hy₀⟩ := hV_ne
  obtain ⟨N, hN⟩ := exists_logisticFourIcc_iterate_image_eq_univ hV_open ⟨⟨y₀, hV_sub hy₀⟩, hy₀⟩
  refine ⟨N, fun n hn ↦ Subset.antisymm
    (mapsTo_iff_image_subset.mp ((mapsTo_logisticFour_Icc.iterate n).mono_left hV_sub))
    fun z hz ↦ ?_⟩
  obtain ⟨x, hxV', hxz⟩ : (⟨z, hz⟩ : Icc (0 : ℝ) 1) ∈ logisticFourIcc^[n] '' (Subtype.val ⁻¹' V) :=
    (hN n hn).symm ▸ trivial
  exact ⟨x.val, hxV', by simpa using congrArg Subtype.val hxz⟩

/-- The restriction `Dynamics.logisticFourIcc` of $L_4$ to $[0, 1]$ is topologically mixing. -/
theorem isTopologicallyMixing_logisticFourIcc : IsTopologicallyMixing logisticFourIcc :=
  isTopologicallyMixing_of_exact fun _ ↦ exists_logisticFourIcc_iterate_image_eq_univ

private lemma fixedPoints_logisticFour_iterate_eq_image (n : ℕ) :
    fixedPoints ((logisticMap 4)^[n]) ∩ Icc (0 : ℝ) 1 =
      ulamVonNeumannMap '' (fixedPoints (tentMap^[n]) ∩ Icc (0 : ℝ) 1) :=
  Subset.antisymm
    (fun y ⟨hfy, hyI⟩ ↦ ⟨ulamInvMap y, ⟨by
      change tentMap^[n] (ulamInvMap y) = ulamInvMap y
      have hconj : ulamVonNeumannMap (tentMap^[n] (ulamInvMap y)) =
          (logisticMap 4)^[n] (ulamVonNeumannMap (ulamInvMap y)) := by
        simpa only [fullLogisticMap_def] using ulamVonNeumannMap_iterate_tentMap n (ulamInvMap y)
      rw [ulamVonNeumannMap_ulamInvMap hyI, hfy.eq] at hconj
      exact injOn_ulamVonNeumannMap_unitInterval
        (mapsTo_tentMap_Icc.iterate n (mapsTo_ulamInvMap_Icc hyI)) (mapsTo_ulamInvMap_Icc hyI)
        (hconj.trans (ulamVonNeumannMap_ulamInvMap hyI).symm),
      mapsTo_ulamInvMap_Icc hyI⟩, ulamVonNeumannMap_ulamInvMap hyI⟩)
    (by rintro _ ⟨x, ⟨hfx, hxI⟩, rfl⟩
        refine ⟨?_, mapsTo_ulamVonNeumannMap_unitInterval hxI⟩
        change (logisticMap 4)^[n] (ulamVonNeumannMap x) = ulamVonNeumannMap x
        rw [← fullLogisticMap_def, ← ulamVonNeumannMap_iterate_tentMap n x, hfx.eq])

/-- For every $n \ge 1$, the fixed-point set $\mathrm{Fix}(L_4^{[n]}) \cap [0, 1]$ is finite. -/
theorem finite_fixedPoints_logisticFour_iterate_inter_Icc {n : ℕ} (hn : 1 ≤ n) :
    (fixedPoints ((logisticMap 4)^[n]) ∩ Icc 0 1).Finite := by
  rw [fixedPoints_logisticFour_iterate_eq_image]
  exact (finite_fixedPoints_tentMap_iterate_inter_Icc hn).image ulamVonNeumannMap

/-- For every $n \ge 1$, $|\mathrm{Fix}(L_4^{[n]}) \cap [0, 1]| = 2^n$. -/
theorem ncard_fixedPoints_logisticFour_iterate_inter_Icc {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard (fixedPoints ((logisticMap 4)^[n]) ∩ Icc 0 1) = 2 ^ n := by
  obtain ⟨_, hrange, hinj⟩ := tentFixedPt_spec hn
  rw [fixedPoints_logisticFour_iterate_eq_image, hrange, ← range_comp]
  have hmem : ∀ r : Fin (2 ^ n), tentFixedPt n r ∈ Icc (0 : ℝ) 1 := fun r ↦
    ((hrange ▸ ⟨r, rfl⟩ : tentFixedPt n r ∈ fixedPoints (tentMap^[n]) ∩ Icc (0 : ℝ) 1)).2
  have hinj_comp : Injective (ulamVonNeumannMap ∘ tentFixedPt n) := fun i j hij ↦
    hinj (injOn_ulamVonNeumannMap_unitInterval (hmem i) (hmem j) hij)
  rw [Set.ncard_range_of_injective hinj_comp, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The periodic points of $L_4$ in $[0, 1]$ are dense in the subspace $[0, 1]$. -/
theorem dense_periodicPts_logisticFour_Icc :
    Dense ((Subtype.val ⁻¹' periodicPts (logisticMap 4)) : Set (Icc (0 : ℝ) 1)) := by
  have heq : ((Subtype.val ⁻¹' periodicPts (logisticMap 4)) : Set (Icc (0 : ℝ) 1)) =
      ulamHomeomorphIcc '' (Subtype.val ⁻¹' periodicPts tentMap) := by
    ext y; refine ⟨fun ⟨n, hn, hper⟩ ↦ ⟨ulamHomeomorphIcc.symm y, ⟨n, hn,
      (isPeriodicPt_fullLogisticMap_ulamVonNeumannMap_iff
        (ulamHomeomorphIcc.symm y).property n).mp ?_⟩,
      ulamHomeomorphIcc.apply_symm_apply y⟩, ?_⟩
    · rw [fullLogisticMap_def]
      have hy_eq : ulamVonNeumannMap (ulamHomeomorphIcc.symm y : ℝ) = (y : ℝ) :=
        congrArg Subtype.val (ulamHomeomorphIcc.apply_symm_apply y)
      rwa [hy_eq]
    · rintro ⟨x, ⟨n, hn, hper⟩, rfl⟩
      exact ⟨n, hn, fullLogisticMap_def ▸
        (isPeriodicPt_fullLogisticMap_ulamVonNeumannMap_iff x.property n).mpr hper⟩
  exact heq ▸ ulamHomeomorphIcc.surjective.denseRange.dense_image ulamHomeomorphIcc.continuous
    dense_periodicPts_tentMap_Icc

/-- The closure in $\mathbb{R}$ of $\mathrm{Per}(L_4) \cap [0, 1]$ equals $[0, 1]$. -/
theorem closure_periodicPts_logisticFour_inter_Icc :
    closure (periodicPts (logisticMap 4) ∩ Icc 0 1) = Icc 0 1 :=
  closure_inter_Icc_of_dense dense_periodicPts_logisticFour_Icc

/-- $L_4$ is Li–Yorke chaotic on $[0, 1]$. -/
theorem isLiYorkeChaoticOn_logisticFour : IsLiYorkeChaoticOn (logisticMap 4) (Icc 0 1) :=
  (isLiYorkeChaoticOn_iff_of_homeomorph_compact isCompact_Icc isCompact_Icc
    mapsTo_tentMap_Icc mapsTo_logisticFour_Icc ulamHomeomorphIcc
    (fun x ↦ fullLogisticMap_def ▸ ulamVonNeumannMap_tentMap x.val)).mp isLiYorkeChaoticOn_tentMap

/-- **Exact topological entropy of $L_4$ on $[0, 1]$**: $h_{\mathrm{top}}(L_4; [0, 1]) = \log 2$. -/
theorem coverEntropy_logisticFour_Icc :
    coverEntropy (logisticMap 4) (Icc 0 1) = ((Real.log 2 : ℝ) : EReal) := by
  rw [← coverEntropy_tentMap_Icc, ← coverEntropy_restrict mapsTo_logisticFour_Icc,
    ← coverEntropy_restrict mapsTo_tentMap_Icc]
  change coverEntropy logisticFourIcc univ = coverEntropy tentMapIcc univ
  refine le_antisymm ?_ ?_
  · simpa [ulamHomeomorphIcc.surjective.range_eq] using
      coverEntropy_image_le_of_uniformContinuous semiconj_ulamHomeomorphIcc
        (CompactSpace.uniformContinuous_of_continuous ulamHomeomorphIcc.continuous) univ
  · simpa [ulamHomeomorphIcc.symm.surjective.range_eq] using
      coverEntropy_image_le_of_uniformContinuous semiconj_ulamHomeomorphIcc_symm
        (CompactSpace.uniformContinuous_of_continuous ulamHomeomorphIcc.symm.continuous) univ

/-- `Dynamics.arcsineMeasure` is a Borel probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureArcsineMeasure : IsProbabilityMeasure arcsineMeasure :=
  ⟨by rw [arcsineMeasure_def,
    Measure.map_apply continuous_ulamVonNeumannMap.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- `Dynamics.arcsineMeasure` is concentrated on $[0, 1]$ with $\mu_{\mathrm{arc}}([0, 1]) = 1$. -/
theorem arcsineMeasure_Icc : arcsineMeasure (Icc 0 1) = 1 := by
  have hpre : ulamVonNeumannMap ⁻¹' Icc (0 : ℝ) 1 = univ :=
    eq_univ_iff_forall.mpr ulamVonNeumannMap_mem_unitInterval
  rw [arcsineMeasure_def,
    Measure.map_apply continuous_ulamVonNeumannMap.measurable measurableSet_Icc,
    hpre, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- $L_4$ preserves the arcsine probability measure `Dynamics.arcsineMeasure` on $\mathbb{R}$. -/
theorem measurePreserving_logisticFour_arcsineMeasure :
    MeasurePreserving (logisticMap 4) arcsineMeasure arcsineMeasure := by
  have hmeasL : Measurable (logisticMap 4) := (continuous_logisticMap 4).measurable
  have hmeasU : Measurable ulamVonNeumannMap := continuous_ulamVonNeumannMap.measurable
  refine ⟨hmeasL, ?_⟩
  rw [arcsineMeasure_def, Measure.map_map hmeasL hmeasU,
    show logisticMap 4 ∘ ulamVonNeumannMap = ulamVonNeumannMap ∘ tentMap from
      funext fun x ↦ (fullLogisticMap_def ▸ ulamVonNeumannMap_tentMap x).symm,
    ← Measure.map_map hmeasU measurePreserving_tentMap_restrict_Icc.measurable,
    measurePreserving_tentMap_restrict_Icc.map_eq]

/-- Pushforward invariance $(L_4)_* \mu_{\mathrm{arc}} = \mu_{\mathrm{arc}}$ of the arcsine
measure. -/
theorem map_logisticFour_arcsineMeasure : arcsineMeasure.map (logisticMap 4) = arcsineMeasure :=
  measurePreserving_logisticFour_arcsineMeasure.map_eq

end LogisticFourProfile

end Dynamics
