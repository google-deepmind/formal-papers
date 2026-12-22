module

public import PaperLib.Dynamics.IntervalMap.Horseshoe
public import PaperLib.Dynamics.IntervalMap.LapBound
public import PaperLib.Dynamics.IntervalMap.MonotoneBranch
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Dynamics.IntervalMap.Sharkovskii

/-!
# Unimodal Tent and Logistic Maps and the Ulam--von Neumann Conjugacy

This module develops the one-parameter piecewise-linear tent family $T_\mu(x) = \mu \min(x, 1 - x)$
and quadratic logistic family $L_r(x) = r x (1 - x)$, their full-branch top-parameter
specializations $T_2$ and $L_4$, the affine logistic--Chebyshev bridge $\phi_{\mathrm{aff}}(x) =
2 - 4 x$ conjugating $L_4$ to $z \mapsto z^2 - 2 = C_2(z)$, and the global trigonometric
semiconjugacy $h_{\mathrm{UvN}}(x) = \sin^2(\pi x / 2)$ of S. Ulam and J. von Neumann (1947),
restricting to a strictly monotone homeomorphic conjugacy between $T_2$ and $L_4$ on $[0, 1]$ and
transferring all periodic orbits and minimal periods.

## Main declarations

- `Dynamics.tentMapFamily`, `Dynamics.tentMap_eq_tentMapFamily_two`: the parameterized tent
  family $T_\mu(x) = \mu \min(x, 1 - x)$ and its specialization at $\mu = 2$ to the full tent map
  `Dynamics.tentMap` ($x \mapsto 1 - |2 x - 1|$, reused from `MonotoneBranch`).
- `Dynamics.logisticMap`, `Dynamics.fullLogisticMap`: the logistic map $L_r(x) = r x (1 - x)$ and
  full logistic map $L_4(x) = 4 x (1 - x)$.
- `Dynamics.ulamVonNeumannMap`, `Dynamics.logisticChebyshevEquiv`: the trigonometric conjugacy map
  $h_{\mathrm{UvN}}(x) = \sin^2(\pi x / 2) = (1 - \cos(\pi x)) / 2$ and affine bijection
  $\phi_{\mathrm{aff}}(x) = 2 - 4 x$ with inverse $z \mapsto (2 - z) / 4$.
- `Dynamics.mapsTo_tentMapFamily_unitInterval`, `Dynamics.hasAtMostLaps_two_tentMapFamily`,
  `Dynamics.hasAtMostLaps_iterate_tentMapFamily`: unit-interval invariance, unimodal two-lap
  bound, and exponential $2^n$ iterate lap bound for $T_\mu$.
- `Dynamics.isStrictMonoFullBranch_tentMap_left`,
  `Dynamics.isStrictAntiFullBranch_tentMap_right`,
  `Dynamics.isHorseshoePair_iterate_two_tentMap`,
  `Dynamics.minimalPeriod_tentMap_two_sevenths`,
  `Dynamics.exists_mem_unitInterval_minimalPeriod_tentMap`: full branches of $T_2$, topological
  horseshoe pair $([0, 1/3], [2/3, 1])$ for $T_2^2$, explicit period-$3$ orbit of $2/7$, and
  existence of all positive minimal periods in $[0, 1]$.
- `Dynamics.mapsTo_logisticMap_unitInterval`, `Dynamics.hasAtMostLaps_two_logisticMap`,
  `Dynamics.hasAtMostLaps_iterate_logisticMap`,
  `Dynamics.isStrictMonoFullBranch_fullLogisticMap_left`,
  `Dynamics.isStrictAntiFullBranch_fullLogisticMap_right`: unit-interval invariance, unimodal lap
  bounds for $L_r$, and full branches of $L_4$.
- `Dynamics.bijOn_logisticChebyshevEquiv`, `Dynamics.semiconj_logisticChebyshevEquiv`,
  `Dynamics.bijOn_ulamVonNeumannMap_unitInterval`, `Dynamics.semiconj_ulamVonNeumannMap`,
  `Dynamics.bijOn_ulamVonNeumannMap_isPeriodicPt`,
  `Dynamics.bijOn_ulamVonNeumannMap_minimalPeriod`,
  `Dynamics.exists_mem_unitInterval_minimalPeriod_fullLogisticMap`: affine Chebyshev conjugacy,
  Ulam--von Neumann conjugacy on $[0, 1]$ and global semiconjugacy on $\mathbb{R}$, bijective
  transfer of $n$-periodic and minimal-period-$n$ points, and all positive minimal periods for
  $L_4$ in $[0, 1]$.

## References

* Cristian Constantin Lalescu, *Patterns in the sine map bifurcation diagram*, arXiv:1011.6552
  (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Dynamics

open Set Function

section Definitions

/-- The **tent map** $T_\mu : \mathbb{R} \to \mathbb{R}$ with slope parameter $\mu \in \mathbb{R}$,
defined by $T_\mu(x) = \mu \min(x, 1 - x)$. -/
def tentMapFamily (μ x : ℝ) : ℝ :=
  μ * min x (1 - x)

/-- Definitional equality for `Dynamics.tentMapFamily`. -/
theorem tentMapFamily_def (μ : ℝ) :
    tentMapFamily μ = fun x ↦ μ * min x (1 - x) := rfl

/-- Pointwise evaluation of `Dynamics.tentMapFamily`. -/
@[simp, grind =]
theorem tentMapFamily_apply (μ x : ℝ) :
    tentMapFamily μ x = μ * min x (1 - x) := rfl

/-- Pointwise bridge between the slope-$2$ tent family `Dynamics.tentMapFamily 2` and the standard
full tent map `Dynamics.tentMap` ($x \mapsto 1 - |2 x - 1|$):
$T_2(x) = 2 \min(x, 1 - x) = 1 - |2 x - 1|$ for all $x \in \mathbb{R}$. -/
theorem tentMap_eq_tentMapFamily_two_apply (x : ℝ) :
    tentMap x = tentMapFamily 2 x := by
  rw [tentMap_apply, tentMapFamily_apply]
  rcases le_total x (1 / 2) with hx | hx
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- Function-level bridge identifying `Dynamics.tentMap` with `Dynamics.tentMapFamily 2`. -/
theorem tentMap_eq_tentMapFamily_two :
    tentMap = tentMapFamily 2 :=
  funext tentMap_eq_tentMapFamily_two_apply

/-- The **logistic map** $L_r : \mathbb{R} \to \mathbb{R}$ with parameter $r \in \mathbb{R}$,
defined by $L_r(x) = r x (1 - x)$. -/
def logisticMap (r x : ℝ) : ℝ :=
  r * x * (1 - x)

/-- Definitional equality for `Dynamics.logisticMap`. -/
theorem logisticMap_def (r : ℝ) :
    logisticMap r = fun x ↦ r * x * (1 - x) := rfl

/-- Pointwise evaluation of `Dynamics.logisticMap`. -/
@[simp, grind =]
theorem logisticMap_apply (r x : ℝ) :
    logisticMap r x = r * x * (1 - x) := rfl

/-- The **full logistic map** $L_4 : \mathbb{R} \to \mathbb{R}$ at the top parameter $r = 4$,
given by $L_4(x) = 4 x (1 - x)$. -/
def fullLogisticMap : ℝ → ℝ :=
  logisticMap 4

/-- Definitional characterization of `Dynamics.fullLogisticMap` as `Dynamics.logisticMap 4`. -/
theorem fullLogisticMap_def :
    fullLogisticMap = logisticMap 4 := rfl

/-- Pointwise evaluation of `Dynamics.fullLogisticMap`. -/
@[simp, grind =]
theorem fullLogisticMap_apply (x : ℝ) :
    fullLogisticMap x = 4 * x * (1 - x) := rfl

/-- The **Ulam--von Neumann conjugacy map** $h_{\mathrm{UvN}} : \mathbb{R} \to \mathbb{R}$,
defined by $h_{\mathrm{UvN}}(x) = \sin^2(\pi x / 2)$. -/
noncomputable def ulamVonNeumannMap (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x / 2) ^ 2

/-- Definitional equality for `Dynamics.ulamVonNeumannMap`. -/
theorem ulamVonNeumannMap_def :
    ulamVonNeumannMap = fun x ↦ Real.sin (Real.pi * x / 2) ^ 2 := rfl

/-- Pointwise evaluation of `Dynamics.ulamVonNeumannMap`. -/
@[simp, grind =]
theorem ulamVonNeumannMap_apply (x : ℝ) :
    ulamVonNeumannMap x = Real.sin (Real.pi * x / 2) ^ 2 := rfl

/-- Half-angle cosine representation of the Ulam--von Neumann map:
$h_{\mathrm{UvN}}(x) = (1 - \cos(\pi x)) / 2$ for all $x \in \mathbb{R}$. -/
theorem ulamVonNeumannMap_eq_one_sub_cos (x : ℝ) :
    ulamVonNeumannMap x = (1 - Real.cos (Real.pi * x)) / 2 := by
  rw [ulamVonNeumannMap_apply, Real.sin_sq]
  have hcos : Real.cos (Real.pi * x) = 2 * Real.cos (Real.pi * x / 2) ^ 2 - 1 := by
    conv_lhs => rw [show Real.pi * x = 2 * (Real.pi * x / 2) by ring]
    exact Real.cos_two_mul (Real.pi * x / 2)
  rw [hcos]
  ring

/-- The **affine logistic--Chebyshev bridge** $\phi_{\mathrm{aff}} : \mathbb{R} \simeq \mathbb{R}$
defined by $\phi_{\mathrm{aff}}(x) = 2 - 4 x$ with explicit inverse
$\phi_{\mathrm{aff}}^{-1}(z) = (2 - z) / 4$. -/
noncomputable def logisticChebyshevEquiv : ℝ ≃ ℝ where
  toFun x := 2 - 4 * x
  invFun z := (2 - z) / 4
  left_inv x := by ring
  right_inv z := by ring

/-- Definitional characterization of `Dynamics.logisticChebyshevEquiv`. -/
theorem logisticChebyshevEquiv_def :
    (logisticChebyshevEquiv : ℝ → ℝ) = fun x ↦ 2 - 4 * x := rfl

/-- Pointwise evaluation of `Dynamics.logisticChebyshevEquiv`. -/
@[simp, grind =]
theorem logisticChebyshevEquiv_apply (x : ℝ) :
    logisticChebyshevEquiv x = 2 - 4 * x := rfl

/-- Pointwise evaluation of the inverse of `Dynamics.logisticChebyshevEquiv`. -/
@[simp, grind =]
theorem logisticChebyshevEquiv_symm_apply (z : ℝ) :
    logisticChebyshevEquiv.symm z = (2 - z) / 4 := rfl

end Definitions

section TentFamilyDynamics

/-- For every slope $\mu \in \mathbb{R}$, the tent map $T_\mu$ is continuous on $\mathbb{R}$. -/
theorem continuous_tentMapFamily (μ : ℝ) : Continuous (tentMapFamily μ) := by
  rw [tentMapFamily_def]
  fun_prop

/-- Reflection symmetry of the tent map across $1/2$:
$T_\mu(1 - x) = T_\mu(x)$ for all $\mu, x \in \mathbb{R}$. -/
theorem tentMapFamily_one_sub (μ x : ℝ) :
    tentMapFamily μ (1 - x) = tentMapFamily μ x := by
  rw [tentMapFamily_apply, tentMapFamily_apply, sub_sub_cancel, min_comm]

/-- The tent map $T_\mu$ vanishes at $0$: $T_\mu(0) = 0$. -/
theorem tentMapFamily_zero (μ : ℝ) : tentMapFamily μ 0 = 0 := by
  rw [tentMapFamily_apply, sub_zero, min_eq_left zero_le_one, mul_zero]

/-- The tent map $T_\mu$ vanishes at $1$: $T_\mu(1) = 0$. -/
theorem tentMapFamily_one (μ : ℝ) : tentMapFamily μ 1 = 0 := by
  rw [tentMapFamily_apply, sub_self, min_eq_right zero_le_one, mul_zero]

/-- At the midpoint $1/2$, the tent map attains $T_\mu(1/2) = \mu / 2$. -/
theorem tentMapFamily_half (μ : ℝ) : tentMapFamily μ (1 / 2) = μ / 2 := by
  rw [tentMapFamily_apply]
  norm_num
  ring

/-- Left-branch formula for the tent map: when $x \le 1/2$, $T_\mu(x) = \mu x$. -/
theorem tentMapFamily_of_le_half {μ x : ℝ} (hx : x ≤ 1 / 2) :
    tentMapFamily μ x = μ * x := by
  rw [tentMapFamily_apply, min_eq_left (by linarith)]

/-- Right-branch formula for the tent map: when $1/2 \le x$, $T_\mu(x) = \mu (1 - x)$. -/
theorem tentMapFamily_of_half_le {μ x : ℝ} (hx : 1 / 2 ≤ x) :
    tentMapFamily μ x = μ * (1 - x) := by
  rw [tentMapFamily_apply, min_eq_right (by linarith)]

/-- When $0 \le \mu$, $T_\mu$ is monotone non-decreasing on $[0, 1/2]$. -/
theorem monotoneOn_tentMapFamily_left {μ : ℝ} (hμ : 0 ≤ μ) :
    MonotoneOn (tentMapFamily μ) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [tentMapFamily_of_le_half hx.2, tentMapFamily_of_le_half hy.2]
  exact mul_le_mul_of_nonneg_left hxy hμ

/-- When $0 \le \mu$, $T_\mu$ is antitone non-increasing on $[1/2, 1]$. -/
theorem antitoneOn_tentMapFamily_right {μ : ℝ} (hμ : 0 ≤ μ) :
    AntitoneOn (tentMapFamily μ) (Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [tentMapFamily_of_half_le hx.1, tentMapFamily_of_half_le hy.1]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) hμ

/-- When $0 \le \mu$, $1/2 \in (0, 1)$ is an interior turning point of $T_\mu$ on $[0, 1]$. -/
theorem isTurningPointOn_tentMapFamily {μ : ℝ} (hμ : 0 ≤ μ) :
    IsTurningPointOn (tentMapFamily μ) 0 1 (1 / 2) := by
  rw [isTurningPointOn_iff]
  exact ⟨⟨by norm_num, by norm_num⟩,
    Or.inl ⟨monotoneOn_tentMapFamily_left hμ, antitoneOn_tentMapFamily_right hμ⟩⟩

/-- When $0 \le \mu$, $T_\mu$ is piecewise monotone with at most $2$ laps on $[0, 1]$. -/
theorem hasAtMostLaps_two_tentMapFamily {μ : ℝ} (hμ : 0 ≤ μ) :
    HasAtMostLaps (tentMapFamily μ) 0 1 2 :=
  (isTurningPointOn_tentMapFamily hμ).hasAtMostLaps_two

/-- When $0 \le \mu \le 2$, the tent map $T_\mu$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_tentMapFamily_unitInterval {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2) :
    MapsTo (tentMapFamily μ) (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨hx₀, hx₁⟩
  have hmin_nonneg : 0 ≤ min x (1 - x) := le_min hx₀ (sub_nonneg.mpr hx₁)
  have hmin_le : min x (1 - x) ≤ 1 / 2 := by
    rcases le_total x (1 / 2) with h | h
    · exact (min_le_left x (1 - x)).trans h
    · exact (min_le_right x (1 - x)).trans (by linarith)
  rw [tentMapFamily_apply]
  refine ⟨mul_nonneg hμ₀ hmin_nonneg, ?_⟩
  calc
    μ * min x (1 - x) ≤ μ * (1 / 2) := mul_le_mul_of_nonneg_left hmin_le hμ₀
    _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_right hμ₂ (by norm_num)
    _ = 1 := by norm_num

/-- **Exponential lap bound for iterates of the tent map**: when $0 \le \mu \le 2$, every iterate
$T_\mu^n$ ($n \in \mathbb{N}$) is piecewise monotone with at most $2^n$ laps on $[0, 1]$. -/
theorem hasAtMostLaps_iterate_tentMapFamily {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₂ : μ ≤ 2) (n : ℕ) :
    HasAtMostLaps ((tentMapFamily μ)^[n]) 0 1 (2 ^ n) :=
  (hasAtMostLaps_two_tentMapFamily hμ₀).iterate_real zero_le_one
    (continuous_tentMapFamily μ).continuousOn (mapsTo_tentMapFamily_unitInterval hμ₀ hμ₂) n

end TentFamilyDynamics

section FullTentDynamics

/-- Left-branch formula for the full tent map: when $x \le 1/2$, $T_2(x) = 2 x$. -/
theorem tentMap_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : tentMap x = 2 * x := by
  rw [tentMap_eq_tentMapFamily_two_apply]
  exact tentMapFamily_of_le_half hx

/-- Right-branch formula for the full tent map: when $1/2 \le x$, $T_2(x) = 2 (1 - x)$. -/
theorem tentMap_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : tentMap x = 2 * (1 - x) := by
  rw [tentMap_eq_tentMapFamily_two_apply]
  exact tentMapFamily_of_half_le hx

/-- **Left strictly increasing full branch of $T_2$**: `Dynamics.tentMap` is continuous and strictly
monotone increasing from $[0, 1/2]$ onto $[0, 1]$ with $T_2(0) = 0$ and $T_2(1/2) = 1$. -/
theorem isStrictMonoFullBranch_tentMap_left :
    IsStrictMonoFullBranch tentMap 0 (1 / 2) 0 1 :=
  isStrictMonoFullBranch_iff.mpr ⟨by norm_num, zero_le_one, continuous_tentMap.continuousOn,
    strictMonoOn_tentMap_left, tentMap_zero, tentMap_half⟩

/-- **Right strictly decreasing full branch of $T_2$**: `Dynamics.tentMap` is continuous and
strictly monotone decreasing from $[1/2, 1]$ onto $[0, 1]$ with $T_2(1/2) = 1$ and $T_2(1) = 0$. -/
theorem isStrictAntiFullBranch_tentMap_right :
    IsStrictAntiFullBranch tentMap (1 / 2) 1 0 1 :=
  isStrictAntiFullBranch_iff.mpr ⟨by norm_num, zero_le_one, continuous_tentMap.continuousOn,
    strictAntiOn_tentMap_right, tentMap_half, tentMap_one⟩

/-- The left half $[0, 1/2]$ $T_2$-covers $[0, 1]$. -/
theorem coversInterval_tentMap_left :
    CoversInterval tentMap (Icc 0 (1 / 2)) (Icc 0 1) :=
  (isTopologicalFullBranch_iff.mp
    isStrictMonoFullBranch_tentMap_left.isTopologicalFullBranch).2.2.2

/-- The right half $[1/2, 1]$ $T_2$-covers $[0, 1]$. -/
theorem coversInterval_tentMap_right :
    CoversInterval tentMap (Icc (1 / 2) 1) (Icc 0 1) :=
  (isTopologicalFullBranch_iff.mp
    isStrictAntiFullBranch_tentMap_right.isTopologicalFullBranch).2.2.2

/-- The adjacent halves $([0, 1/2], [1/2, 1])$ form a semi-horseshoe covering pair for $T_2$. -/
theorem isSemiHorseshoePair_tentMap :
    IsSemiHorseshoePair tentMap 0 (1 / 2) (1 / 2) 1 := by
  rw [isSemiHorseshoePair_iff]
  have hsubL : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hsubR : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  exact ⟨by norm_num, by norm_num,
    coversInterval_tentMap_left.mono Subset.rfl hsubL,
    coversInterval_tentMap_left.mono Subset.rfl hsubR,
    coversInterval_tentMap_right.mono Subset.rfl hsubL,
    coversInterval_tentMap_right.mono Subset.rfl hsubR⟩

/-- **Topological horseshoe pair for $T_2^2$**: on the disjoint compact subintervals
$I_0 = [0, 1/3]$ and $I_1 = [2/3, 1]$, the second iterate $T_2^2$ forms a topological horseshoe
pair ($I_i \xrightarrow{T_2^2} I_j$ for all $i, j \in \{0, 1\}$). -/
theorem isHorseshoePair_iterate_two_tentMap :
    IsHorseshoePair (tentMap^[2]) 0 (1 / 3) (2 / 3) 1 := by
  have hcont2 : Continuous (tentMap^[2]) := continuous_tentMap.iterate 2
  have hf2_zero : (tentMap^[2]) 0 = 0 := by
    norm_num [Function.iterate_succ_apply']
  have hf2_quarter : (tentMap^[2]) (1 / 4) = 1 := by
    change tentMap (tentMap (1 / 4)) = 1
    rw [tentMap_of_le_half (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    norm_num
  have hf2_three_quarters : (tentMap^[2]) (3 / 4) = 1 := by
    change tentMap (tentMap (3 / 4)) = 1
    rw [tentMap_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    norm_num
  have hf2_one : (tentMap^[2]) 1 = 0 := by
    norm_num [Function.iterate_succ_apply']
  have hcovL : CoversInterval (tentMap^[2]) (Icc 0 (1 / 3)) (Icc 0 1) :=
    coversInterval_Icc_of_exists_le_ge hcont2.continuousOn
      ⟨0, ⟨le_rfl, by norm_num⟩, hf2_zero.le⟩
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hf2_quarter.ge⟩
  have hcovR : CoversInterval (tentMap^[2]) (Icc (2 / 3) 1) (Icc 0 1) :=
    coversInterval_Icc_of_exists_le_ge hcont2.continuousOn
      ⟨1, ⟨by norm_num, le_rfl⟩, hf2_one.le⟩
      ⟨3 / 4, ⟨by norm_num, by norm_num⟩, hf2_three_quarters.ge⟩
  have hsub0 : Icc (0 : ℝ) (1 / 3) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hsub1 : Icc (2 / 3 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  rw [isHorseshoePair_iff, isSemiHorseshoePair_iff]
  refine ⟨⟨by norm_num, by norm_num,
    hcovL.mono Subset.rfl hsub0,
    hcovL.mono Subset.rfl hsub1,
    hcovR.mono Subset.rfl hsub0,
    hcovR.mono Subset.rfl hsub1⟩, ?_⟩
  rw [Set.disjoint_left]
  intro x hx0 hx1
  linarith [hx0.2, hx1.1]

/-- First step of the period-$3$ orbit $2/7 \mapsto 4/7 \mapsto 6/7 \mapsto 2/7$ under $T_2$. -/
theorem tentMap_two_sevenths : tentMap (2 / 7) = 4 / 7 := by
  rw [tentMap_of_le_half (by norm_num)]
  norm_num

/-- Second step of the period-$3$ orbit $2/7 \mapsto 4/7 \mapsto 6/7 \mapsto 2/7$ under $T_2$. -/
theorem tentMap_four_sevenths : tentMap (4 / 7) = 6 / 7 := by
  rw [tentMap_of_half_le (by norm_num)]
  norm_num

/-- Third step of the period-$3$ orbit $2/7 \mapsto 4/7 \mapsto 6/7 \mapsto 2/7$ under $T_2$. -/
theorem tentMap_six_sevenths : tentMap (6 / 7) = 2 / 7 := by
  rw [tentMap_of_half_le (by norm_num)]
  norm_num

/-- The rational point $2/7 \in [0, 1]$ has minimal dynamical period $3$ under $T_2$. -/
theorem minimalPeriod_tentMap_two_sevenths :
    minimalPeriod tentMap (2 / 7) = 3 := by
  have hper3 : IsPeriodicPt tentMap 3 (2 / 7) := by
    change tentMap (tentMap (tentMap (2 / 7))) = 2 / 7
    rw [tentMap_two_sevenths, tentMap_four_sevenths, tentMap_six_sevenths]
  have hnot1 : ¬ IsFixedPt tentMap (2 / 7) := by
    rw [IsFixedPt, tentMap_two_sevenths]
    norm_num
  have hdvd : minimalPeriod tentMap (2 / 7) ∣ 3 := hper3.minimalPeriod_dvd
  have hpos : 0 < minimalPeriod tentMap (2 / 7) := hper3.minimalPeriod_pos (by decide)
  have hle : minimalPeriod tentMap (2 / 7) ≤ 3 := hper3.minimalPeriod_le (by decide)
  have hne1 : minimalPeriod tentMap (2 / 7) ≠ 1 := by
    rwa [Ne, minimalPeriod_eq_one_iff_isFixedPt]
  have hne2 : minimalPeriod tentMap (2 / 7) ≠ 2 := fun h2 ↦ by
    rw [h2] at hdvd
    omega
  omega

/-- **All positive minimal periods for the full tent map $T_2$**: for every integer $n \ge 1$,
there exists a periodic point $z \in [0, 1]$ of $T_2$ with minimal period $n$. -/
theorem exists_mem_unitInterval_minimalPeriod_tentMap {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc (0 : ℝ) 1, minimalPeriod tentMap z = n := by
  obtain ⟨z, hz, hz_min⟩ :=
    exists_mem_Icc_minimalPeriod_of_minimalPeriod_three
      continuous_tentMap minimalPeriod_tentMap_two_sevenths hn
  have hf1 : tentMap (2 / 7) = 4 / 7 := tentMap_two_sevenths
  have hf2 : (tentMap^[2]) (2 / 7) = 6 / 7 := by
    change tentMap (tentMap (2 / 7)) = 6 / 7
    rw [tentMap_two_sevenths, tentMap_four_sevenths]
  have hsub :
      Icc (min (2 / 7 : ℝ) (min (tentMap (2 / 7)) ((tentMap^[2]) (2 / 7))))
          (max (2 / 7 : ℝ) (max (tentMap (2 / 7)) ((tentMap^[2]) (2 / 7)))) ⊆
        Icc 0 1 := by
    rw [hf1, hf2]
    refine Icc_subset_Icc ?_ ?_ <;> norm_num
  exact ⟨z, hsub hz, hz_min⟩

end FullTentDynamics

section LogisticFamilyDynamics

/-- For every parameter $r \in \mathbb{R}$, the logistic map $L_r$ is continuous on
$\mathbb{R}$. -/
theorem continuous_logisticMap (r : ℝ) : Continuous (logisticMap r) := by
  rw [logisticMap_def]
  fun_prop

/-- Reflection symmetry of the logistic map across $1/2$:
$L_r(1 - x) = L_r(x)$ for all $r, x \in \mathbb{R}$. -/
theorem logisticMap_one_sub (r x : ℝ) :
    logisticMap r (1 - x) = logisticMap r x := by
  rw [logisticMap_apply, logisticMap_apply]
  ring

/-- The logistic map $L_r$ vanishes at $0$: $L_r(0) = 0$. -/
theorem logisticMap_zero (r : ℝ) : logisticMap r 0 = 0 := by
  rw [logisticMap_apply]
  ring

/-- The logistic map $L_r$ vanishes at $1$: $L_r(1) = 0$. -/
theorem logisticMap_one (r : ℝ) : logisticMap r 1 = 0 := by
  rw [logisticMap_apply]
  ring

/-- Vertex value of the logistic map at $1/2$: $L_r(1/2) = r / 4$. -/
theorem logisticMap_half (r : ℝ) : logisticMap r (1 / 2) = r / 4 := by
  rw [logisticMap_apply]
  ring

/-- Completed-square vertex decomposition of the logistic map:
$L_r(x) = r / 4 - r (x - 1/2)^2$ for all $r, x \in \mathbb{R}$. -/
theorem logisticMap_eq_vertex_form (r x : ℝ) :
    logisticMap r x = r / 4 - r * (x - 1 / 2) ^ 2 := by
  rw [logisticMap_apply]
  ring

/-- When $0 \le r$, $L_r$ is monotone non-decreasing on $[0, 1/2]$. -/
theorem monotoneOn_logisticMap_left {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (logisticMap r) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [logisticMap_eq_vertex_form, logisticMap_eq_vertex_form]
  have hsq : (y - 1 / 2) ^ 2 ≤ (x - 1 / 2) ^ 2 := by
    nlinarith [hx.2, hy.2]
  linarith [mul_le_mul_of_nonneg_left hsq hr]

/-- When $0 \le r$, $L_r$ is antitone non-increasing on $[1/2, 1]$. -/
theorem antitoneOn_logisticMap_right {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (logisticMap r) (Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [logisticMap_eq_vertex_form, logisticMap_eq_vertex_form]
  have hsq : (x - 1 / 2) ^ 2 ≤ (y - 1 / 2) ^ 2 := by
    nlinarith [hx.1, hy.1]
  linarith [mul_le_mul_of_nonneg_left hsq hr]

/-- When $0 \le r$, $1/2 \in (0, 1)$ is an interior turning point of $L_r$ on $[0, 1]$. -/
theorem isTurningPointOn_logisticMap {r : ℝ} (hr : 0 ≤ r) :
    IsTurningPointOn (logisticMap r) 0 1 (1 / 2) := by
  rw [isTurningPointOn_iff]
  exact ⟨⟨by norm_num, by norm_num⟩,
    Or.inl ⟨monotoneOn_logisticMap_left hr, antitoneOn_logisticMap_right hr⟩⟩

/-- When $0 \le r$, $L_r$ is piecewise monotone with at most $2$ laps on $[0, 1]$. -/
theorem hasAtMostLaps_two_logisticMap {r : ℝ} (hr : 0 ≤ r) :
    HasAtMostLaps (logisticMap r) 0 1 2 :=
  (isTurningPointOn_logisticMap hr).hasAtMostLaps_two

/-- When $0 \le r \le 4$, the logistic map $L_r$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_logisticMap_unitInterval {r : ℝ} (hr₀ : 0 ≤ r) (hr₄ : r ≤ 4) :
    MapsTo (logisticMap r) (Icc 0 1) (Icc 0 1) := by
  rintro x hx
  have hnonneg : 0 ≤ logisticMap r x := by
    rw [logisticMap_apply]
    exact mul_nonneg (mul_nonneg hr₀ hx.1) (sub_nonneg.mpr hx.2)
  have hle_vertex : logisticMap r x ≤ logisticMap r (1 / 2) :=
    apply_le_of_monotoneOn_antitoneOn (by norm_num) (by norm_num)
      (monotoneOn_logisticMap_left hr₀) (antitoneOn_logisticMap_right hr₀) hx
  rw [logisticMap_half] at hle_vertex
  exact ⟨hnonneg, hle_vertex.trans (by linarith)⟩

/-- **Exponential lap bound for iterates of the logistic map**: when $0 \le r \le 4$, every iterate
$L_r^n$ ($n \in \mathbb{N}$) is piecewise monotone with at most $2^n$ laps on $[0, 1]$. -/
theorem hasAtMostLaps_iterate_logisticMap {r : ℝ} (hr₀ : 0 ≤ r) (hr₄ : r ≤ 4) (n : ℕ) :
    HasAtMostLaps ((logisticMap r)^[n]) 0 1 (2 ^ n) :=
  (hasAtMostLaps_two_logisticMap hr₀).iterate_real zero_le_one
    (continuous_logisticMap r).continuousOn (mapsTo_logisticMap_unitInterval hr₀ hr₄) n

/-- The full logistic map $L_4$ is continuous on $\mathbb{R}$. -/
theorem continuous_fullLogisticMap : Continuous fullLogisticMap := by
  rw [fullLogisticMap_def]
  exact continuous_logisticMap 4

/-- Reflection symmetry of the full logistic map:
$L_4(1 - x) = L_4(x)$ for all $x \in \mathbb{R}$. -/
theorem fullLogisticMap_one_sub (x : ℝ) : fullLogisticMap (1 - x) = fullLogisticMap x := by
  rw [fullLogisticMap_def]
  exact logisticMap_one_sub 4 x

/-- The full logistic map $L_4$ vanishes at $0$: $L_4(0) = 0$. -/
theorem fullLogisticMap_zero : fullLogisticMap 0 = 0 := by
  rw [fullLogisticMap_def, logisticMap_zero]

/-- The full logistic map $L_4$ vanishes at $1$: $L_4(1) = 0$. -/
theorem fullLogisticMap_one : fullLogisticMap 1 = 0 := by
  rw [fullLogisticMap_def, logisticMap_one]

/-- At the midpoint $1/2$, the full logistic map attains $L_4(1/2) = 1$. -/
theorem fullLogisticMap_half : fullLogisticMap (1 / 2) = 1 := by
  rw [fullLogisticMap_def, logisticMap_half]
  norm_num

/-- The full logistic map $L_4$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_fullLogisticMap_unitInterval : MapsTo fullLogisticMap (Icc 0 1) (Icc 0 1) := by
  rw [fullLogisticMap_def]
  exact mapsTo_logisticMap_unitInterval (by norm_num) le_rfl

/-- **Left strictly increasing full branch of $L_4$**: $L_4$ is continuous and strictly monotone
increasing from $[0, 1/2]$ onto $[0, 1]$ with $L_4(0) = 0$ and $L_4(1/2) = 1$. -/
theorem isStrictMonoFullBranch_fullLogisticMap_left :
    IsStrictMonoFullBranch fullLogisticMap 0 (1 / 2) 0 1 := by
  rw [isStrictMonoFullBranch_iff]
  refine ⟨by norm_num, zero_le_one, continuous_fullLogisticMap.continuousOn, ?_,
    fullLogisticMap_zero, fullLogisticMap_half⟩
  intro x hx y hy hxy
  rw [fullLogisticMap_def, logisticMap_eq_vertex_form, logisticMap_eq_vertex_form]
  nlinarith [hx.2, hy.2]

/-- **Right strictly decreasing full branch of $L_4$**: $L_4$ is continuous and strictly monotone
decreasing from $[1/2, 1]$ onto $[0, 1]$ with $L_4(1/2) = 1$ and $L_4(1) = 0$. -/
theorem isStrictAntiFullBranch_fullLogisticMap_right :
    IsStrictAntiFullBranch fullLogisticMap (1 / 2) 1 0 1 := by
  rw [isStrictAntiFullBranch_iff]
  refine ⟨by norm_num, zero_le_one, continuous_fullLogisticMap.continuousOn, ?_,
    fullLogisticMap_half, fullLogisticMap_one⟩
  intro x hx y hy hxy
  rw [fullLogisticMap_def, logisticMap_eq_vertex_form, logisticMap_eq_vertex_form]
  nlinarith [hx.1, hy.1]

/-- The left half $[0, 1/2]$ $L_4$-covers $[0, 1]$. -/
theorem coversInterval_fullLogisticMap_left :
    CoversInterval fullLogisticMap (Icc 0 (1 / 2)) (Icc 0 1) :=
  (isTopologicalFullBranch_iff.mp
    isStrictMonoFullBranch_fullLogisticMap_left.isTopologicalFullBranch).2.2.2

/-- The right half $[1/2, 1]$ $L_4$-covers $[0, 1]$. -/
theorem coversInterval_fullLogisticMap_right :
    CoversInterval fullLogisticMap (Icc (1 / 2) 1) (Icc 0 1) :=
  (isTopologicalFullBranch_iff.mp
    isStrictAntiFullBranch_fullLogisticMap_right.isTopologicalFullBranch).2.2.2

/-- The adjacent halves $([0, 1/2], [1/2, 1])$ form a semi-horseshoe covering pair for $L_4$. -/
theorem isSemiHorseshoePair_fullLogisticMap :
    IsSemiHorseshoePair fullLogisticMap 0 (1 / 2) (1 / 2) 1 := by
  rw [isSemiHorseshoePair_iff]
  have hsubL : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hsubR : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  exact ⟨by norm_num, by norm_num,
    coversInterval_fullLogisticMap_left.mono Subset.rfl hsubL,
    coversInterval_fullLogisticMap_left.mono Subset.rfl hsubR,
    coversInterval_fullLogisticMap_right.mono Subset.rfl hsubL,
    coversInterval_fullLogisticMap_right.mono Subset.rfl hsubR⟩

end LogisticFamilyDynamics

section ChebyshevBridge

/-- The forward affine map $\phi_{\mathrm{aff}}(x) = 2 - 4 x$ is continuous on $\mathbb{R}$. -/
theorem continuous_logisticChebyshevEquiv :
    Continuous (logisticChebyshevEquiv : ℝ → ℝ) := by
  rw [logisticChebyshevEquiv_def]
  fun_prop

/-- The inverse affine map $\phi_{\mathrm{aff}}^{-1}(z) = (2 - z) / 4$ is continuous on
$\mathbb{R}$. -/
theorem continuous_logisticChebyshevEquiv_symm :
    Continuous (logisticChebyshevEquiv.symm : ℝ → ℝ) := by
  have heq : (logisticChebyshevEquiv.symm : ℝ → ℝ) = fun z ↦ (2 - z) / 4 := rfl
  rw [heq]
  fun_prop

/-- The affine bridge $\phi_{\mathrm{aff}}(x) = 2 - 4 x$ is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_logisticChebyshevEquiv :
    StrictAnti (logisticChebyshevEquiv : ℝ → ℝ) := by
  intro x y hxy
  rw [logisticChebyshevEquiv_apply, logisticChebyshevEquiv_apply]
  linarith

/-- **Affine bijection from $[0, 1]$ onto $[-2, 2]$**: $\phi_{\mathrm{aff}}(x) = 2 - 4 x$ maps
$[0, 1]$ bijectively onto $[-2, 2]$. -/
theorem bijOn_logisticChebyshevEquiv :
    BijOn logisticChebyshevEquiv (Icc 0 1) (Icc (-2) 2) := by
  refine ⟨?_, logisticChebyshevEquiv.injective.injOn, ?_⟩
  · rintro x ⟨hx₀, hx₁⟩
    rw [logisticChebyshevEquiv_apply]
    exact ⟨by linarith, by linarith⟩
  · rintro z ⟨hz₁, hz₂⟩
    refine ⟨logisticChebyshevEquiv.symm z, ?_, logisticChebyshevEquiv.apply_symm_apply z⟩
    rw [logisticChebyshevEquiv_symm_apply]
    exact ⟨by linarith, by linarith⟩

/-- Image of $[0, 1]$ under $\phi_{\mathrm{aff}}$ is $[-2, 2]$. -/
theorem image_logisticChebyshevEquiv_unitInterval :
    logisticChebyshevEquiv '' Icc 0 1 = Icc (-2) 2 :=
  bijOn_logisticChebyshevEquiv.image_eq

/-- **Global affine conjugacy equation** between the full logistic map $L_4(x) = 4 x (1 - x)$ and
the quadratic Chebyshev polynomial $z \mapsto z^2 - 2$:
$\phi_{\mathrm{aff}}(L_4(x)) = (\phi_{\mathrm{aff}}(x))^2 - 2$ for all $x \in \mathbb{R}$. -/
theorem logisticChebyshevEquiv_fullLogisticMap (x : ℝ) :
    logisticChebyshevEquiv (fullLogisticMap x) = (logisticChebyshevEquiv x) ^ 2 - 2 := by
  rw [logisticChebyshevEquiv_apply, logisticChebyshevEquiv_apply, fullLogisticMap_apply]
  ring

/-- `Dynamics.logisticChebyshevEquiv` globally conjugates `Dynamics.fullLogisticMap` to
$z \mapsto z^2 - 2$. -/
theorem semiconj_logisticChebyshevEquiv :
    Semiconj logisticChebyshevEquiv fullLogisticMap (fun z : ℝ ↦ z ^ 2 - 2) :=
  logisticChebyshevEquiv_fullLogisticMap

/-- Iterated affine conjugacy identity:
$\phi_{\mathrm{aff}}(L_4^n(x)) = (z \mapsto z^2 - 2)^n(\phi_{\mathrm{aff}}(x))$ for all
$n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem logisticChebyshevEquiv_iterate_fullLogisticMap (n : ℕ) (x : ℝ) :
    logisticChebyshevEquiv ((fullLogisticMap^[n]) x) =
      ((fun z : ℝ ↦ z ^ 2 - 2)^[n]) (logisticChebyshevEquiv x) :=
  (semiconj_logisticChebyshevEquiv.iterate_right n) x

/-- Evaluation of the degree-$2$ Vieta--Lucas (monic rescaled Chebyshev) polynomial
`Polynomial.Chebyshev.C ℝ 2` agrees with $z \mapsto z^2 - 2$. -/
theorem eval_chebyshev_C_two (z : ℝ) :
    (Polynomial.Chebyshev.C ℝ 2).eval z = z ^ 2 - 2 := by
  rw [Polynomial.Chebyshev.C_two]
  simp

/-- `Dynamics.logisticChebyshevEquiv` globally conjugates `Dynamics.fullLogisticMap` to evaluation
of the degree-$2$ rescaled Chebyshev polynomial `Polynomial.Chebyshev.C ℝ 2`. -/
theorem semiconj_logisticChebyshevEquiv_chebyshev_C_two :
    Semiconj logisticChebyshevEquiv fullLogisticMap (Polynomial.Chebyshev.C ℝ 2).eval := by
  intro x
  dsimp only [Function.Semiconj]
  rw [eval_chebyshev_C_two, logisticChebyshevEquiv_fullLogisticMap]

end ChebyshevBridge

section UlamVonNeumannConjugacy

/-- The Ulam--von Neumann map $h_{\mathrm{UvN}}(x) = \sin^2(\pi x / 2)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_ulamVonNeumannMap : Continuous ulamVonNeumannMap := by
  rw [ulamVonNeumannMap_def]
  fun_prop

/-- Endpoint value $h_{\mathrm{UvN}}(0) = 0$. -/
theorem ulamVonNeumannMap_zero : ulamVonNeumannMap 0 = 0 := by
  rw [ulamVonNeumannMap_apply]
  simp

/-- Midpoint value $h_{\mathrm{UvN}}(1/2) = 1/2$. -/
theorem ulamVonNeumannMap_half : ulamVonNeumannMap (1 / 2) = 1 / 2 := by
  rw [ulamVonNeumannMap_eq_one_sub_cos]
  have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two]
  norm_num

/-- Endpoint value $h_{\mathrm{UvN}}(1) = 1$. -/
theorem ulamVonNeumannMap_one : ulamVonNeumannMap 1 = 1 := by
  rw [ulamVonNeumannMap_apply]
  have harg : Real.pi * (1 : ℝ) / 2 = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Symmetry relation $h_{\mathrm{UvN}}(1 - x) = 1 - h_{\mathrm{UvN}}(x)$ for all
$x \in \mathbb{R}$. -/
theorem ulamVonNeumannMap_one_sub (x : ℝ) :
    ulamVonNeumannMap (1 - x) = 1 - ulamVonNeumannMap x := by
  rw [ulamVonNeumannMap_eq_one_sub_cos, ulamVonNeumannMap_eq_one_sub_cos]
  have harg : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
  rw [harg, Real.cos_pi_sub]
  ring

/-- Global range bound: $h_{\mathrm{UvN}}(x) \in [0, 1]$ for every $x \in \mathbb{R}$. -/
theorem ulamVonNeumannMap_mem_unitInterval (x : ℝ) :
    ulamVonNeumannMap x ∈ Icc (0 : ℝ) 1 := by
  rw [ulamVonNeumannMap_apply]
  exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- **Strict monotonicity of the Ulam--von Neumann map on $[0, 1]$**: $h_{\mathrm{UvN}}$ is strictly
increasing on $[0, 1]$. -/
theorem strictMonoOn_ulamVonNeumannMap :
    StrictMonoOn ulamVonNeumannMap (Icc 0 1) := by
  intro x hx y hy hxy
  rw [ulamVonNeumannMap_apply, ulamVonNeumannMap_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi * x / 2 := div_nonneg (mul_nonneg hpi.le hx.1) zero_le_two
  have hy0 : 0 ≤ Real.pi * y / 2 := div_nonneg (mul_nonneg hpi.le hy.1) zero_le_two
  have hx_mem : Real.pi * x / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by nlinarith [hx.2]⟩
  have hy_mem : Real.pi * y / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by nlinarith [hy.2]⟩
  have harg_lt : Real.pi * x / 2 < Real.pi * y / 2 := by
    have : Real.pi * x < Real.pi * y := mul_lt_mul_of_pos_left hxy hpi
    linarith
  have hsin_lt : Real.sin (Real.pi * x / 2) < Real.sin (Real.pi * y / 2) :=
    Real.strictMonoOn_sin hx_mem hy_mem harg_lt
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x / 2) := by
    have h0_mem : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have h0_le : 0 ≤ Real.pi * x / 2 := by
      have : 0 ≤ Real.pi * x := mul_nonneg hpi.le hx.1
      linarith
    simpa using Real.strictMonoOn_sin.monotoneOn h0_mem hx_mem h0_le
  exact pow_lt_pow_left₀ hsin_lt hsin_nonneg (by decide)

/-- The Ulam--von Neumann map maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_ulamVonNeumannMap_unitInterval :
    MapsTo ulamVonNeumannMap (Icc 0 1) (Icc 0 1) :=
  fun x _ ↦ ulamVonNeumannMap_mem_unitInterval x

/-- The Ulam--von Neumann map is injective on $[0, 1]$. -/
theorem injOn_ulamVonNeumannMap_unitInterval :
    InjOn ulamVonNeumannMap (Icc 0 1) :=
  strictMonoOn_ulamVonNeumannMap.injOn

/-- The Ulam--von Neumann map maps $[0, 1]$ onto $[0, 1]$. -/
theorem surjOn_ulamVonNeumannMap_unitInterval :
    SurjOn ulamVonNeumannMap (Icc 0 1) (Icc 0 1) := by
  rw [← coversInterval_iff_surjOn]
  exact coversInterval_Icc_of_le_of_le zero_le_one
    continuous_ulamVonNeumannMap.continuousOn ulamVonNeumannMap_zero.le ulamVonNeumannMap_one.ge

/-- **Bijectivity of the Ulam--von Neumann map on $[0, 1]$**: $h_{\mathrm{UvN}}$ maps $[0, 1]$
bijectively onto $[0, 1]$. -/
theorem bijOn_ulamVonNeumannMap_unitInterval :
    BijOn ulamVonNeumannMap (Icc 0 1) (Icc 0 1) :=
  ⟨mapsTo_ulamVonNeumannMap_unitInterval, injOn_ulamVonNeumannMap_unitInterval,
    surjOn_ulamVonNeumannMap_unitInterval⟩

/-- Image of $[0, 1]$ under $h_{\mathrm{UvN}}$ is $[0, 1]$. -/
theorem image_ulamVonNeumannMap_unitInterval :
    ulamVonNeumannMap '' Icc 0 1 = Icc 0 1 :=
  bijOn_ulamVonNeumannMap_unitInterval.image_eq

/-- **Global Ulam--von Neumann semiconjugacy equation**: for every $x \in \mathbb{R}$,
$h_{\mathrm{UvN}}(T_2(x)) = L_4(h_{\mathrm{UvN}}(x))$. -/
theorem ulamVonNeumannMap_tentMap (x : ℝ) :
    ulamVonNeumannMap (tentMap x) = fullLogisticMap (ulamVonNeumannMap x) := by
  rw [tentMap_eq_tentMapFamily_two_apply, tentMapFamily_apply, fullLogisticMap_apply,
    ulamVonNeumannMap_apply, ulamVonNeumannMap_apply]
  have hsin_dbl : Real.sin (Real.pi * x) ^ 2 =
      4 * (Real.sin (Real.pi * x / 2) ^ 2) * (1 - Real.sin (Real.pi * x / 2) ^ 2) := by
    have hdbl : Real.sin (Real.pi * x) =
        2 * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) := by
      conv_lhs => rw [show Real.pi * x = 2 * (Real.pi * x / 2) by ring]
      exact Real.sin_two_mul (Real.pi * x / 2)
    rw [hdbl]
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
    linear_combination 4 * Real.sin (Real.pi * x / 2) ^ 2 * hpyth
  rcases le_total x (1 - x) with hx | hx
  · rw [min_eq_left hx]
    have harg : Real.pi * (2 * x) / 2 = Real.pi * x := by ring
    rw [harg, hsin_dbl]
  · rw [min_eq_right hx]
    have harg : Real.pi * (2 * (1 - x)) / 2 = Real.pi - Real.pi * x := by ring
    rw [harg, Real.sin_pi_sub, hsin_dbl]

/-- `Dynamics.ulamVonNeumannMap` is a global semiconjugacy on $\mathbb{R}$ from
`Dynamics.tentMap` to `Dynamics.fullLogisticMap`. -/
theorem semiconj_ulamVonNeumannMap :
    Semiconj ulamVonNeumannMap tentMap fullLogisticMap :=
  ulamVonNeumannMap_tentMap

/-- **Iterated Ulam--von Neumann semiconjugacy equation**: for every $n \in \mathbb{N}$ and
$x \in \mathbb{R}$, $h_{\mathrm{UvN}}(T_2^n(x)) = L_4^n(h_{\mathrm{UvN}}(x))$. -/
theorem ulamVonNeumannMap_iterate_tentMap (n : ℕ) (x : ℝ) :
    ulamVonNeumannMap ((tentMap^[n]) x) =
      (fullLogisticMap^[n]) (ulamVonNeumannMap x) :=
  (semiconj_ulamVonNeumannMap.iterate_right n) x

/-- **Preservation and reflection of $k$-periodicity on $[0, 1]$**: for every $x \in [0, 1]$ and
$k \in \mathbb{N}$, $h_{\mathrm{UvN}}(x)$ is $k$-periodic under $L_4$ if and only if $x$ is
$k$-periodic under $T_2$. -/
theorem isPeriodicPt_fullLogisticMap_ulamVonNeumannMap_iff {x : ℝ}
    (hx : x ∈ Icc 0 1) (k : ℕ) :
    IsPeriodicPt fullLogisticMap k (ulamVonNeumannMap x) ↔
      IsPeriodicPt tentMap k x := by
  change (fullLogisticMap^[k]) (ulamVonNeumannMap x) = ulamVonNeumannMap x ↔
    (tentMap^[k]) x = x
  rw [← ulamVonNeumannMap_iterate_tentMap]
  have hx_iter : (tentMap^[k]) x ∈ Icc 0 1 :=
    (mapsTo_tentMap_Icc.iterate k) hx
  exact injOn_ulamVonNeumannMap_unitInterval.eq_iff hx_iter hx

/-- **Invariance of minimal period under the Ulam--von Neumann conjugacy**: for every
$x \in [0, 1]$, $h_{\mathrm{UvN}}(x)$ has the same minimal dynamical period under $L_4$ as $x$ has
under $T_2$. -/
theorem minimalPeriod_fullLogisticMap_ulamVonNeumannMap {x : ℝ} (hx : x ∈ Icc 0 1) :
    minimalPeriod fullLogisticMap (ulamVonNeumannMap x) = minimalPeriod tentMap x :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦
    isPeriodicPt_fullLogisticMap_ulamVonNeumannMap_iff hx k

/-- **Bijective transfer of $n$-periodic points in $[0, 1]$**: for every $n \in \mathbb{N}$,
$h_{\mathrm{UvN}}$ maps the $n$-periodic points of $T_2$ in $[0, 1]$ bijectively onto the
$n$-periodic points of $L_4$ in $[0, 1]$. -/
theorem bijOn_ulamVonNeumannMap_isPeriodicPt (n : ℕ) :
    BijOn ulamVonNeumannMap
      {x ∈ Icc 0 1 | IsPeriodicPt tentMap n x}
      {y ∈ Icc 0 1 | IsPeriodicPt fullLogisticMap n y} := by
  refine ⟨?_, injOn_ulamVonNeumannMap_unitInterval.mono fun _ hx ↦ hx.1, ?_⟩
  · rintro x ⟨hx, hper⟩
    exact ⟨mapsTo_ulamVonNeumannMap_unitInterval hx,
      (isPeriodicPt_fullLogisticMap_ulamVonNeumannMap_iff hx n).mpr hper⟩
  · rintro y ⟨hy, hper⟩
    obtain ⟨x, hx, rfl⟩ := surjOn_ulamVonNeumannMap_unitInterval hy
    exact ⟨x, ⟨hx, (isPeriodicPt_fullLogisticMap_ulamVonNeumannMap_iff hx n).mp hper⟩, rfl⟩

/-- **Bijective transfer of minimal-period-$n$ points in $[0, 1]$**: for every $n \in \mathbb{N}$,
$h_{\mathrm{UvN}}$ maps the points of $T_2$ in $[0, 1]$ of minimal period $n$ bijectively onto the
points of $L_4$ in $[0, 1]$ of minimal period $n$. -/
theorem bijOn_ulamVonNeumannMap_minimalPeriod (n : ℕ) :
    BijOn ulamVonNeumannMap
      {x ∈ Icc 0 1 | minimalPeriod tentMap x = n}
      {y ∈ Icc 0 1 | minimalPeriod fullLogisticMap y = n} := by
  refine ⟨?_, injOn_ulamVonNeumannMap_unitInterval.mono fun _ hx ↦ hx.1, ?_⟩
  · rintro x ⟨hx, hmin⟩
    exact ⟨mapsTo_ulamVonNeumannMap_unitInterval hx,
      (minimalPeriod_fullLogisticMap_ulamVonNeumannMap hx).trans hmin⟩
  · rintro y ⟨hy, hmin⟩
    obtain ⟨x, hx, rfl⟩ := surjOn_ulamVonNeumannMap_unitInterval hy
    exact ⟨x, ⟨hx, (minimalPeriod_fullLogisticMap_ulamVonNeumannMap hx).symm.trans hmin⟩, rfl⟩

/-- **All positive minimal periods for the full logistic map $L_4$**: for every integer $n \ge 1$,
there exists a periodic point $y \in [0, 1]$ of $L_4$ with minimal period $n$. -/
theorem exists_mem_unitInterval_minimalPeriod_fullLogisticMap {n : ℕ} (hn : 1 ≤ n) :
    ∃ y ∈ Icc (0 : ℝ) 1, minimalPeriod fullLogisticMap y = n := by
  obtain ⟨x, hx, hmin⟩ := exists_mem_unitInterval_minimalPeriod_tentMap hn
  exact ⟨ulamVonNeumannMap x, mapsTo_ulamVonNeumannMap_unitInterval hx,
    (minimalPeriod_fullLogisticMap_ulamVonNeumannMap hx).trans hmin⟩

end UlamVonNeumannConjugacy

section Witnesses

private lemma minimalPeriod_const_zero_ne_three (x : ℝ) :
    minimalPeriod (fun _ : ℝ ↦ (0 : ℝ)) x ≠ 3 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hfix : minimalPeriod (fun _ : ℝ ↦ (0 : ℝ)) 0 = 1 :=
      minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
    omega
  · have hnotper : x ∉ periodicPts (fun _ : ℝ ↦ (0 : ℝ)) := by
      rintro ⟨k, hk, hper⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply'] at hper
      exact hx0 hper.symm
    rw [minimalPeriod_eq_zero_of_notMem_periodicPts hnotper]
    omega

/-- Non-vacuity and parameter-separation witness for the tent and logistic families: at top
parameters ($\mu = 2$, $r = 4$), $2/7$ and $h_{\mathrm{UvN}}(2/7) = \sin^2(\pi / 7)$ have minimal
period $3$ in $[0, 1]$ under $T_2$ and $L_4$, whereas at $\mu = 0$ and $r = 0$ no point of
$\mathbb{R}$ has minimal period $3$. -/
theorem exists_minimalPeriod_three_and_not_tent_logistic :
    (∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod tentMap x = 3) ∧
      (∃ y ∈ Icc (0 : ℝ) 1, minimalPeriod fullLogisticMap y = 3) ∧
      (¬ ∃ x : ℝ, minimalPeriod (tentMapFamily 0) x = 3) ∧
      (¬ ∃ y : ℝ, minimalPeriod (logisticMap 0) y = 3) := by
  have hx27 : (2 / 7 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨2 / 7, hx27, minimalPeriod_tentMap_two_sevenths⟩,
    ⟨ulamVonNeumannMap (2 / 7), mapsTo_ulamVonNeumannMap_unitInterval hx27,
      (minimalPeriod_fullLogisticMap_ulamVonNeumannMap hx27).trans
        minimalPeriod_tentMap_two_sevenths⟩, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h0 : tentMapFamily 0 = fun _ ↦ 0 := funext fun t ↦ by rw [tentMapFamily_apply, zero_mul]
    exact minimalPeriod_const_zero_ne_three x (h0 ▸ hx)
  · rintro ⟨y, hy⟩
    have h0 : logisticMap 0 = fun _ ↦ 0 := funext fun t ↦ by
      rw [logisticMap_apply, zero_mul, zero_mul]
    exact minimalPeriod_const_zero_ne_three y (h0 ▸ hy)

end Witnesses

end Dynamics
