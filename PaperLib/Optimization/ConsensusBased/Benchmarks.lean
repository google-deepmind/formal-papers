module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Multi-Modal Benchmark Landscapes for Global Optimization

Canonical global optimization test landscapes on `EuclideanSpace ℝ (Fin d)` and finite multi-modal
minimum envelopes over additive groups, providing standard non-convex benchmark objectives for
consensus-based and metaheuristic global optimization:

1. **Rastrigin coordinate and dimension-normalized Rastrigin landscape**:
   `Optimization.rastriginCoord` ($t \mapsto t^2 - 10 \cos(2\pi t)$) and
   `Optimization.rastriginNormalized` ($x \mapsto \frac{1}{d} \sum_{i=1}^d (x_i^2 -
   10 \cos(2\pi x_i))$), with $C^\infty$ regularity, global lower bound $-10$ attained uniquely at
   $0$ for $d \ge 1$, non-convexity, and strict suboptimal local minima away from the origin.
2. **Standard Ackley landscape**: `Optimization.ackleyStandard`, with continuity in all dimensions,
   nonnegativity and unique global minimizer at $0$ for $d \ge 1$, conical non-differentiability at
   the origin, and non-convexity.
3. **Finite multi-modal minimum envelope**: `Optimization.multimodalMin`
   ($x \mapsto \min_{k \in \iota} F(x - \bar{x}_k)$) over nonempty finite center families in an
   additive group $E$, characterizing attainment, global minimum value $F(0)$, the exact global
   minimizer locus $\mathrm{range}(\mathrm{centers})$, cardinality $|\iota|$ under injective
   centers, continuity on topological additive groups, and concrete specializations to
   `rastriginNormalized` and `ackleyStandard`.

## Main declarations

- `Optimization.rastriginCoord`, `Optimization.rastriginCoord_def`,
  `Optimization.rastriginCoord_zero`, `Optimization.rastriginCoord_neg`,
  `Optimization.neg_ten_le_rastriginCoord`, `Optimization.rastriginCoord_eq_neg_ten_iff`,
  `Optimization.contDiff_rastriginCoord`, `Optimization.not_convexOn_rastriginCoord`,
  `Optimization.exists_isLocalMin_rastriginCoord_Ioo`.
- `Optimization.rastriginNormalized`, `Optimization.rastriginNormalized_def`,
  `Optimization.rastriginNormalized_neg`, `Optimization.contDiff_rastriginNormalized`,
  `Optimization.continuous_rastriginNormalized`, `Optimization.rastriginNormalized_zero`,
  `Optimization.neg_ten_le_rastriginNormalized`,
  `Optimization.rastriginNormalized_eq_neg_ten_iff`,
  `Optimization.isMinOn_rastriginNormalized_univ`,
  `Optimization.not_convexOn_rastriginNormalized`,
  `Optimization.exists_strict_localMin_rastriginNormalized`.
- `Optimization.ackleyStandard`, `Optimization.ackleyStandard_def`,
  `Optimization.ackleyStandard_neg`, `Optimization.continuous_ackleyStandard`,
  `Optimization.ackleyStandard_zero`, `Optimization.ackleyStandard_nonneg`,
  `Optimization.ackleyStandard_eq_zero_iff`, `Optimization.isMinOn_ackleyStandard_univ`,
  `Optimization.not_differentiableAt_ackleyStandard_zero`,
  `Optimization.not_convexOn_ackleyStandard`.
- `Optimization.multimodalMin`, `Optimization.multimodalMin_def`,
  `Optimization.multimodalMin_le_apply`, `Optimization.exists_eq_multimodalMin`,
  `Optimization.le_multimodalMin_iff`, `Optimization.multimodalMin_le_iff`,
  `Optimization.le_multimodalMin_of_forall_le`, `Optimization.apply_zero_le_multimodalMin`,
  `Optimization.multimodalMin_apply_center`,
  `Optimization.multimodalMin_eq_zero_val_iff_mem_range`,
  `Optimization.isMinOn_multimodalMin_univ_iff_mem_range`,
  `Optimization.setOf_isMinOn_multimodalMin_eq_range`,
  `Optimization.ncard_globalMin_multimodalMin`, `Continuous.multimodalMin`,
  `Optimization.multimodalMin_rastriginNormalized_eq_neg_ten_iff`,
  `Optimization.isMinOn_multimodalMin_rastriginNormalized_iff`,
  `Optimization.ncard_globalMin_multimodalMin_rastriginNormalized`,
  `Optimization.multimodalMin_ackleyStandard_eq_zero_iff`,
  `Optimization.isMinOn_multimodalMin_ackleyStandard_iff`,
  `Optimization.ncard_globalMin_multimodalMin_ackleyStandard`.

## References

* Federica Ferrarese, Claudia Totzeck, *Localized KBO with genetic dynamics for multi-modal
  optimization*, arXiv:2411.04840 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Coordinate and diagonal-ray helpers in `EuclideanSpace ℝ (Fin d)` -/

/-- Continuous linear functional extracting the `i`-th coordinate of a vector in
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM i x = x i :=
  rfl

/-- Continuous linear map embedding `t : ℝ` onto the constant diagonal vector `(t, …, t)` in
`EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def diagRay (d : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin d ↦ ContinuousLinearMap.id ℝ ℝ)

private lemma diagRay_apply (d : ℕ) (t : ℝ) (i : Fin d) : diagRay d t i = t :=
  rfl

/-! ### 1. Rastrigin coordinate and dimension-normalized Rastrigin landscape -/

section RastriginCoord

/-- One-dimensional Rastrigin coordinate profile $r(t) = t^2 - 10 \cos(2\pi t)$ without constant
offset, attaining its global minimum $-10$ at $t = 0$. -/
noncomputable def rastriginCoord (t : ℝ) : ℝ :=
  t ^ 2 - 10 * Real.cos (2 * Real.pi * t)

/-- Definitional unfolding of `Optimization.rastriginCoord`. -/
theorem rastriginCoord_def (t : ℝ) :
    rastriginCoord t = t ^ 2 - 10 * Real.cos (2 * Real.pi * t) :=
  rfl

/-- Value of `Optimization.rastriginCoord` at $0$. -/
@[simp, grind =]
theorem rastriginCoord_zero : rastriginCoord 0 = -10 := by
  simp [rastriginCoord]

/-- Even symmetry of `Optimization.rastriginCoord`. -/
@[simp]
theorem rastriginCoord_neg (t : ℝ) : rastriginCoord (-t) = rastriginCoord t := by
  simp [rastriginCoord, Real.cos_neg]

/-- Global lower bound $-10 \le t^2 - 10 \cos(2\pi t)$ for every $t \in \mathbb{R}$. -/
theorem neg_ten_le_rastriginCoord (t : ℝ) : -10 ≤ rastriginCoord t := by
  rw [rastriginCoord_def]
  linarith [sq_nonneg t, Real.cos_le_one (2 * Real.pi * t)]

/-- `Optimization.rastriginCoord` attains $-10$ if and only if $t = 0$. -/
theorem rastriginCoord_eq_neg_ten_iff {t : ℝ} : rastriginCoord t = -10 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [rastriginCoord_def] at h
    have hsq : t ^ 2 ≤ 0 := by linarith [Real.cos_le_one (2 * Real.pi * t)]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg t))
  · rintro rfl
    exact rastriginCoord_zero

private lemma rastriginCoord_one : rastriginCoord 1 = -9 := by
  rw [rastriginCoord_def, mul_one, Real.cos_two_pi]
  norm_num

private lemma rastriginCoord_one_half : rastriginCoord (1 / 2) = 41 / 4 := by
  have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [rastriginCoord_def, hpi, Real.cos_pi]
  norm_num

private lemma rastriginCoord_three_halves : rastriginCoord (3 / 2) = 49 / 4 := by
  have hpi : 2 * Real.pi * (3 / 2 : ℝ) = Real.pi + 2 * Real.pi := by ring
  rw [rastriginCoord_def, hpi, Real.cos_add_two_pi, Real.cos_pi]
  norm_num

/-- `Optimization.rastriginCoord` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_rastriginCoord : ContDiff ℝ (⊤ : ℕ∞) rastriginCoord :=
  (contDiff_id.pow 2).sub
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- `Optimization.rastriginCoord` is not convex on $\mathbb{R}$. -/
theorem not_convexOn_rastriginCoord : ¬ ConvexOn ℝ Set.univ rastriginCoord := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [hpt, rastriginCoord_one_half, rastriginCoord_zero, rastriginCoord_one] at hmid
  norm_num at hmid

/-- `Optimization.rastriginCoord` admits a suboptimal local minimizer strictly inside
$(1/2, 3/2)$ with objective value strictly greater than $-10$. -/
theorem exists_isLocalMin_rastriginCoord_Ioo :
    ∃ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      IsLocalMin rastriginCoord t ∧ -10 < rastriginCoord t := by
  have hne : (Set.Icc (1 / 2 : ℝ) (3 / 2)).Nonempty := ⟨1, by norm_num, by norm_num⟩
  obtain ⟨t, ht_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn hne contDiff_rastriginCoord.continuous.continuousOn
  have ht_le_one : rastriginCoord t ≤ -9 := by
    have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩
    linarith [isMinOn_iff.mp ht_min 1 h1, rastriginCoord_one]
  have ht_ne_left : t ≠ 1 / 2 := by
    rintro rfl
    linarith [rastriginCoord_one_half]
  have ht_ne_right : t ≠ 3 / 2 := by
    rintro rfl
    linarith [rastriginCoord_three_halves]
  have ht_ioo : t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) :=
    ⟨lt_of_le_of_ne ht_mem.1 ht_ne_left.symm, lt_of_le_of_ne ht_mem.2 ht_ne_right⟩
  have ht_loc : IsLocalMin rastriginCoord t :=
    ht_min.isLocalMin (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
  have ht_gt : -10 < rastriginCoord t :=
    lt_of_le_of_ne (neg_ten_le_rastriginCoord t) fun h ↦ by
      have ht0 : t = 0 := rastriginCoord_eq_neg_ten_iff.mp h.symm
      linarith [ht_ioo.1]
  exact ⟨t, ht_ioo, ht_loc, ht_gt⟩

end RastriginCoord

section RastriginNormalizedAllDim

/-- Dimension-normalized $d$-dimensional Rastrigin function
$R(x) = \frac{1}{d} \sum_{i=1}^d (x_i^2 - 10 \cos(2\pi x_i))$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rastriginNormalized {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, rastriginCoord (x i)

/-- Definitional unfolding of `Optimization.rastriginNormalized`. -/
theorem rastriginNormalized_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rastriginNormalized x = (d : ℝ)⁻¹ * ∑ i : Fin d, rastriginCoord (x i) :=
  rfl

/-- Even symmetry of `Optimization.rastriginNormalized`. -/
@[simp]
theorem rastriginNormalized_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rastriginNormalized (-x) = rastriginNormalized x := by
  simp [rastriginNormalized]

/-- `Optimization.rastriginNormalized` is smooth ($C^\infty$) on `EuclideanSpace ℝ (Fin d)` for
every $d \in \mathbb{N}$. -/
theorem contDiff_rastriginNormalized {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (rastriginNormalized (d := d)) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_rastriginCoord.comp (coordCLM i).contDiff)

/-- `Optimization.rastriginNormalized` is continuous on `EuclideanSpace ℝ (Fin d)` for every
$d \in \mathbb{N}$. -/
theorem continuous_rastriginNormalized {d : ℕ} :
    Continuous (rastriginNormalized (d := d)) :=
  contDiff_rastriginNormalized.continuous

end RastriginNormalizedAllDim

section RastriginNormalizedPosDim

variable {d : ℕ} [NeZero d]

private lemma rastriginNormalized_diagRay (t : ℝ) :
    rastriginNormalized (diagRay d t) = rastriginCoord t := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [rastriginNormalized, diagRay_apply, hd]

/-- For $d \ge 1$, `Optimization.rastriginNormalized` evaluates to $-10$ at the origin. -/
@[simp, grind =]
theorem rastriginNormalized_zero :
    rastriginNormalized (0 : EuclideanSpace ℝ (Fin d)) = -10 := by
  simpa using rastriginNormalized_diagRay (d := d) 0

/-- Global lower bound $-10 \le R(x)$ on `EuclideanSpace ℝ (Fin d)` when $d \ge 1$. -/
theorem neg_ten_le_rastriginNormalized (x : EuclideanSpace ℝ (Fin d)) :
    -10 ≤ rastriginNormalized x := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsum : (d : ℝ) * (-10) ≤ ∑ i : Fin d, rastriginCoord (x i) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ neg_ten_le_rastriginCoord (x i)
  rw [rastriginNormalized_def]
  calc
    (-10 : ℝ) = (d : ℝ)⁻¹ * ((d : ℝ) * (-10)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    _ ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, rastriginCoord (x i) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)

/-- For $d \ge 1$, `Optimization.rastriginNormalized` attains $-10$ if and only if $x = 0$. -/
theorem rastriginNormalized_eq_neg_ten_iff {x : EuclideanSpace ℝ (Fin d)} :
    rastriginNormalized x = -10 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [rastriginNormalized_def] at h
    have hsum_eq : ∑ i : Fin d, rastriginCoord (x i) = ∑ _i : Fin d, (-10 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        ∑ i : Fin d, rastriginCoord (x i) =
            (d : ℝ) * ((d : ℝ)⁻¹ * ∑ i : Fin d, rastriginCoord (x i)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
        _ = (d : ℝ) * (-10) := by rw [h]
    have hdiff_zero : ∑ i : Fin d, (rastriginCoord (x i) - (-10)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hcoord_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)), rastriginCoord (x i) - (-10) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.mpr (neg_ten_le_rastriginCoord (x i))).mp hdiff_zero
    ext i
    have hxi : rastriginCoord (x i) = -10 := sub_eq_zero.mp (hcoord_eq i (Finset.mem_univ i))
    simpa using rastriginCoord_eq_neg_ten_iff.mp hxi
  · rintro rfl
    exact rastriginNormalized_zero

/-- The origin is a global minimizer of `Optimization.rastriginNormalized` on
`EuclideanSpace ℝ (Fin d)` when $d \ge 1$. -/
theorem isMinOn_rastriginNormalized_univ :
    IsMinOn (rastriginNormalized (d := d)) Set.univ 0 := by
  intro x _
  rw [rastriginNormalized_zero]
  exact neg_ten_le_rastriginNormalized x

/-- `Optimization.rastriginNormalized` is not convex on `EuclideanSpace ℝ (Fin d)` when
$d \ge 1$. -/
theorem not_convexOn_rastriginNormalized :
    ¬ ConvexOn ℝ Set.univ (rastriginNormalized (d := d)) := by
  intro hconv
  have hcomp : ConvexOn ℝ Set.univ (rastriginNormalized (d := d) ∘ (diagRay d).toLinearMap) := by
    simpa using hconv.comp_linearMap (diagRay d).toLinearMap
  have hfun : (rastriginNormalized (d := d) ∘ (diagRay d).toLinearMap) = rastriginCoord := by
    ext t
    exact rastriginNormalized_diagRay t
  rw [hfun] at hcomp
  exact not_convexOn_rastriginCoord hcomp

/-- For $d \ge 1$, `Optimization.rastriginNormalized` admits a nonzero local minimizer whose
objective value is strictly larger than the global minimum $-10$. -/
theorem exists_strict_localMin_rastriginNormalized :
    ∃ x : EuclideanSpace ℝ (Fin d),
      x ≠ 0 ∧ IsLocalMin rastriginNormalized x ∧ -10 < rastriginNormalized x := by
  obtain ⟨t, ht_ioo, ht_loc, ht_gt⟩ := exists_isLocalMin_rastriginCoord_Ioo
  refine ⟨diagRay d t, ?_, ?_, ?_⟩
  · intro hx0
    have h0 : diagRay d t ⟨0, NeZero.pos d⟩ = 0 := by simp [hx0]
    rw [diagRay_apply] at h0
    linarith [ht_ioo.1]
  · have hsum_loc : ∀ s : Finset (Fin d),
        IsLocalMin (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, rastriginCoord (y i))
          (diagRay d t) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using isLocalMin_const (b := (0 : ℝ))
      | insert i s hi ih =>
        have hi_loc : IsLocalMin (fun y : EuclideanSpace ℝ (Fin d) ↦ rastriginCoord (y i))
            (diagRay d t) :=
          (by simpa [coordCLM_apply, diagRay_apply] using ht_loc :
            IsLocalMin rastriginCoord (coordCLM i (diagRay d t))).comp_continuous
            (coordCLM i).continuous.continuousAt
        simpa only [Finset.sum_insert hi, coordCLM_apply] using hi_loc.add ih
    exact (hsum_loc Finset.univ).comp_mono (g := fun u : ℝ ↦ (d : ℝ)⁻¹ * u)
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity)
  · rwa [rastriginNormalized_diagRay]

end RastriginNormalizedPosDim

/-! ### 2. Standard Ackley landscape -/

section AckleyAllDim

/-- Standard $d$-dimensional Ackley function
$A(x) = -20 \exp\!\bigl(-0.2 \sqrt{\frac{1}{d} \sum_{i=1}^d x_i^2}\bigr)
  - \exp\!\bigl(\frac{1}{d} \sum_{i=1}^d \cos(2\pi x_i)\bigr) + 20 + e$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ackleyStandard {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ))) -
    Real.exp ((∑ i : Fin d, Real.cos (2 * Real.pi * x i)) / (d : ℝ)) + 20 + Real.exp 1

/-- Definitional unfolding of `Optimization.ackleyStandard`. -/
theorem ackleyStandard_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ackleyStandard x =
      -20 * Real.exp (-0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ))) -
        Real.exp ((∑ i : Fin d, Real.cos (2 * Real.pi * x i)) / (d : ℝ)) + 20 + Real.exp 1 :=
  rfl

/-- Even symmetry of `Optimization.ackleyStandard`. -/
@[simp]
theorem ackleyStandard_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ackleyStandard (-x) = ackleyStandard x := by
  simp [ackleyStandard, Real.cos_neg]

private lemma continuous_sum_fin {d : ℕ} {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, f i x) := by
  suffices ∀ s : Finset (Fin d), Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def] using (hf i).add ih

/-- `Optimization.ackleyStandard` is continuous on `EuclideanSpace ℝ (Fin d)` for every
$d \in \mathbb{N}$. -/
theorem continuous_ackleyStandard {d : ℕ} : Continuous (ackleyStandard (d := d)) := by
  have hproj : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := fun i ↦
    (coordCLM i).continuous
  have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑ i : Fin d, x i ^ 2) / (d : ℝ)) :=
    (continuous_sum_fin fun i ↦ (hproj i).pow 2).div_const _
  have hcos : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin d, Real.cos (2 * Real.pi * x i)) / (d : ℝ)) :=
    (continuous_sum_fin fun i ↦
      Real.continuous_cos.comp (continuous_const.mul (hproj i))).div_const _
  exact (((continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sqrt.comp hsq)))).sub
      (Real.continuous_exp.comp hcos)).add continuous_const).add continuous_const

private lemma ackleyStandard_first_term_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ -20 * Real.exp (-0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ))) + 20 := by
  have hexp : Real.exp (-0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [Real.sqrt_nonneg ((∑ i : Fin d, x i ^ 2) / (d : ℝ))]
  linarith

end AckleyAllDim

section AckleyPosDim

variable {d : ℕ} [NeZero d]

private lemma ackleyStandard_diagRay_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ackleyStandard (diagRay d t) =
      -20 * Real.exp (-0.2 * t) - Real.exp (Real.cos (2 * Real.pi * t)) + 20 + Real.exp 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [ackleyStandard, diagRay_apply, mul_div_cancel_left₀ _ hd, Real.sqrt_sq ht]

/-- For $d \ge 1$, `Optimization.ackleyStandard` vanishes at the origin. -/
@[simp, grind =]
theorem ackleyStandard_zero : ackleyStandard (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  have h := ackleyStandard_diagRay_of_nonneg (d := d) le_rfl
  simp only [map_zero] at h
  rw [h]
  simp only [mul_zero, Real.exp_zero, mul_one, Real.cos_zero]
  ring

private lemma ackleyStandard_second_term_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ -Real.exp ((∑ i : Fin d, Real.cos (2 * Real.pi * x i)) / (d : ℝ)) + Real.exp 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcos_sum : ∑ i : Fin d, Real.cos (2 * Real.pi * x i) ≤ d := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Real.cos_le_one (2 * Real.pi * x i)
  have hdiv : (∑ i : Fin d, Real.cos (2 * Real.pi * x i)) / (d : ℝ) ≤ 1 :=
    (div_le_one hd_pos).mpr hcos_sum
  linarith [Real.exp_le_exp.mpr hdiv]

/-- Nonnegativity $0 \le A(x)$ of `Optimization.ackleyStandard` on `EuclideanSpace ℝ (Fin d)` when
$d \ge 1$. -/
theorem ackleyStandard_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ackleyStandard x := by
  rw [ackleyStandard_def]
  linarith [ackleyStandard_first_term_nonneg x, ackleyStandard_second_term_nonneg x]

/-- For $d \ge 1$, `Optimization.ackleyStandard` vanishes if and only if $x = 0$. -/
theorem ackleyStandard_eq_zero_iff {x : EuclideanSpace ℝ (Fin d)} :
    ackleyStandard x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    rw [ackleyStandard_def] at h
    have hfirst_zero :
        -20 * Real.exp (-0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ))) + 20 = 0 := by
      linarith [ackleyStandard_first_term_nonneg x, ackleyStandard_second_term_nonneg x]
    have hexp_one :
        Real.exp (-0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ))) = 1 := by
      linarith
    have harg_zero : -0.2 * Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ)) = 0 :=
      Real.exp_injective (hexp_one.trans Real.exp_zero.symm)
    have hsqrt_zero : Real.sqrt ((∑ i : Fin d, x i ^ 2) / (d : ℝ)) = 0 := by linarith
    have hq_nonneg : 0 ≤ (∑ i : Fin d, x i ^ 2) / (d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) hd_pos.le
    have hdiv_zero : (∑ i : Fin d, x i ^ 2) / (d : ℝ) = 0 :=
      (Real.sqrt_eq_zero hq_nonneg).mp hsqrt_zero
    have hsum_zero : ∑ i : Fin d, x i ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdiv_zero).resolve_right hd_pos.ne'
    have hcoord_zero : ∀ i ∈ (Finset.univ : Finset (Fin d)), x i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)).mp hsum_zero
    ext i
    simpa using sq_eq_zero_iff.mp (hcoord_zero i (Finset.mem_univ i))
  · rintro rfl
    exact ackleyStandard_zero

/-- The origin is a global minimizer of `Optimization.ackleyStandard` on `EuclideanSpace ℝ (Fin d)`
when $d \ge 1$. -/
theorem isMinOn_ackleyStandard_univ : IsMinOn (ackleyStandard (d := d)) Set.univ 0 := by
  intro x _
  rw [ackleyStandard_zero]
  exact ackleyStandard_nonneg x

/-- For $d \ge 1$, `Optimization.ackleyStandard` is not Fréchet differentiable at the origin due to
its conical Euclidean norm term: along the positive diagonal ray its right-hand derivative at $0$ is
$4 \ne 0$, incompatible with Fermat's stationarity condition at the global minimum $0$. -/
theorem not_differentiableAt_ackleyStandard_zero :
    ¬ DifferentiableAt ℝ (ackleyStandard (d := d)) 0 := by
  intro hdiff
  let g : ℝ → ℝ := fun t ↦ ackleyStandard (diagRay d t)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hcomp : DifferentiableAt ℝ (ackleyStandard (d := d)) (diagRay d 0) := by
      simpa using hdiff
    exact hcomp.comp 0 (diagRay d).differentiableAt
  have hg_min : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [g, map_zero, ackleyStandard_zero] using ackleyStandard_nonneg (diagRay d t)
  have hg_zero : HasDerivAt g 0 0 := by
    have hd0 : deriv g 0 = 0 := hg_min.hasDerivAt_eq_zero hg_diff.hasDerivAt
    simpa [hd0] using hg_diff.hasDerivAt
  have hg_within_zero : HasDerivWithinAt g 0 (Set.Ici 0) 0 := hg_zero.hasDerivWithinAt
  let h : ℝ → ℝ := fun t ↦
    -20 * Real.exp (-0.2 * t) - Real.exp (Real.cos (2 * Real.pi * t)) + 20 + Real.exp 1
  have hh_deriv : HasDerivAt h 4 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (-0.2)).exp).const_mul (-20)
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).cos).exp
    have hsub := ((h1.sub h2).add (hasDerivAt_const (0 : ℝ) (20 : ℝ))).add
      (hasDerivAt_const (0 : ℝ) (Real.exp 1))
    convert hsub using 1
    · ext t
      simp only [h, id_eq, Pi.add_apply, Pi.sub_apply]
    · simp only [id_eq, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul]
      norm_num
  have hg_within_four : HasDerivWithinAt g 4 (Set.Ici 0) 0 :=
    hh_deriv.hasDerivWithinAt.congr
      (fun t ht ↦ ackleyStandard_diagRay_of_nonneg (d := d) ht)
      (ackleyStandard_diagRay_of_nonneg (d := d) le_rfl)
  have h40 : (4 : ℝ) = 0 :=
    (hg_within_four.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hg_within_zero.derivWithin (uniqueDiffWithinAt_Ici 0))
  norm_num at h40

/-- For $d \ge 1$, `Optimization.ackleyStandard` is not convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem not_convexOn_ackleyStandard :
    ¬ ConvexOn ℝ Set.univ (ackleyStandard (d := d)) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
    (Set.mem_univ (diagRay d 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt :
      (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) + (1 / 2 : ℝ) • diagRay d 1 =
        diagRay d (1 / 2) := by
    rw [smul_zero, zero_add, ← map_smul, smul_eq_mul, mul_one]
  rw [hpt, ackleyStandard_zero,
    ackleyStandard_diagRay_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ackleyStandard_diagRay_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hmid
  have hpi_half : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [mul_one, mul_one, Real.cos_two_pi, hpi_half, Real.cos_pi] at hmid
  simp only [smul_eq_mul] at hmid
  have hexp_m02 : (0.8 : ℝ) ≤ Real.exp (-0.2) := by
    linarith [Real.add_one_le_exp (-0.2 : ℝ)]
  have hexp_m01 : Real.exp (-0.2 * (1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hexp_quarter : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have hexp_one : (625 / 256 : ℝ) ≤ Real.exp 1 := by
    have hpow : (5 / 4 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp_quarter 4
    have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    norm_num at hpow
    linarith
  have hexp_neg_one : Real.exp (-1) ≤ 256 / 625 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 625 / 256) hexp_one
    norm_num at hinv
    exact hinv
  linarith

end AckleyPosDim

/-! ### 3. Finite multi-modal minimum envelope -/

section MultimodalMinGeneral

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [AddGroup E]

/-- Finite multi-modal minimum envelope $F_M(x) = \min_{k \in \iota} F(x - \bar{x}_k)$ constructed
by translating a unimodal base landscape $F : E \to \mathbb{R}$ to a nonempty finite family of
centers $\bar{x}_k$. -/
noncomputable def multimodalMin (F : E → ℝ) (centers : ι → E) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ F (x - centers k))

/-- Definitional unfolding of `Optimization.multimodalMin`. -/
theorem multimodalMin_def (F : E → ℝ) (centers : ι → E) (x : E) :
    multimodalMin F centers x =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ F (x - centers k)) :=
  rfl

/-- `Optimization.multimodalMin` is bounded above by every shifted branch $F(x - \bar{x}_k)$. -/
theorem multimodalMin_le_apply (F : E → ℝ) (centers : ι → E) (x : E) (k : ι) :
    multimodalMin F centers x ≤ F (x - centers k) :=
  Finset.inf'_le (fun j ↦ F (x - centers j)) (Finset.mem_univ k)

/-- At every point $x \in E$, `Optimization.multimodalMin` is attained by at least one center
index $k \in \iota$. -/
theorem exists_eq_multimodalMin (F : E → ℝ) (centers : ι → E) (x : E) :
    ∃ k : ι, F (x - centers k) = multimodalMin F centers x := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : ι ↦ F (x - centers j))
  exact ⟨k, hk.symm⟩

/-- Lower-bound characterization of `Optimization.multimodalMin`. -/
@[simp, grind =]
theorem le_multimodalMin_iff {F : E → ℝ} {centers : ι → E} {x : E} {c : ℝ} :
    c ≤ multimodalMin F centers x ↔ ∀ k : ι, c ≤ F (x - centers k) := by
  simp [multimodalMin]

/-- Upper-bound characterization of `Optimization.multimodalMin`. -/
@[simp, grind =]
theorem multimodalMin_le_iff {F : E → ℝ} {centers : ι → E} {x : E} {c : ℝ} :
    multimodalMin F centers x ≤ c ↔ ∃ k : ι, F (x - centers k) ≤ c := by
  simp [multimodalMin]

/-- Greatest-lower-bound rule for `Optimization.multimodalMin`: if $c \le F(x - \bar{x}_k)$ for all
$k \in \iota$, then $c \le F_M(x)$. -/
theorem le_multimodalMin_of_forall_le {F : E → ℝ} {centers : ι → E} {x : E} {c : ℝ}
    (h : ∀ k : ι, c ≤ F (x - centers k)) :
    c ≤ multimodalMin F centers x :=
  le_multimodalMin_iff.mpr h

/-- When $0$ is a global minimizer of $F$, `Optimization.multimodalMin` is bounded below everywhere
by $F(0)$. -/
theorem apply_zero_le_multimodalMin {F : E → ℝ} (centers : ι → E)
    (hmin : ∀ z : E, F 0 ≤ F z) (x : E) :
    F 0 ≤ multimodalMin F centers x :=
  le_multimodalMin_of_forall_le fun k ↦ hmin (x - centers k)

/-- When $0$ is a global minimizer of $F$, evaluating `Optimization.multimodalMin` at any center
$\bar{x}_k$ yields $F(0)$. -/
theorem multimodalMin_apply_center {F : E → ℝ} (centers : ι → E)
    (hmin : ∀ z : E, F 0 ≤ F z) (k : ι) :
    multimodalMin F centers (centers k) = F 0 := by
  refine le_antisymm ?_ (apply_zero_le_multimodalMin centers hmin (centers k))
  simpa using multimodalMin_le_apply F centers (centers k) k

/-- When $F$ attains its global minimum uniquely at $0$, `Optimization.multimodalMin` attains
$F(0)$ at $x$ if and only if $x$ belongs to $\mathrm{range}(\mathrm{centers})$. -/
theorem multimodalMin_eq_zero_val_iff_mem_range {F : E → ℝ} (centers : ι → E)
    (hmin : ∀ z : E, F 0 ≤ F z) (huniq : ∀ z : E, F z = F 0 ↔ z = 0) {x : E} :
    multimodalMin F centers x = F 0 ↔ x ∈ Set.range centers := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_eq_multimodalMin F centers x
    have hsub : x - centers k = 0 := (huniq (x - centers k)).mp (hk.trans hx)
    exact ⟨k, (sub_eq_zero.mp hsub).symm⟩
  · rintro ⟨k, rfl⟩
    exact multimodalMin_apply_center centers hmin k

/-- When $F$ attains its global minimum uniquely at $0$, $x$ is a global minimizer of
`Optimization.multimodalMin` on $E$ if and only if $x \in \mathrm{range}(\mathrm{centers})$. -/
theorem isMinOn_multimodalMin_univ_iff_mem_range {F : E → ℝ} (centers : ι → E)
    (hmin : ∀ z : E, F 0 ≤ F z) (huniq : ∀ z : E, F z = F 0 ↔ z = 0) {x : E} :
    IsMinOn (multimodalMin F centers) Set.univ x ↔ x ∈ Set.range centers := by
  rw [← multimodalMin_eq_zero_val_iff_mem_range centers hmin huniq]
  refine ⟨fun hx_min ↦ ?_, fun hx_eq y _ ↦ ?_⟩
  · obtain ⟨k₀⟩ := ‹Nonempty ι›
    have hle : multimodalMin F centers x ≤ F 0 := by
      calc
        multimodalMin F centers x ≤ multimodalMin F centers (centers k₀) :=
          isMinOn_univ_iff.mp hx_min (centers k₀)
        _ = F 0 := multimodalMin_apply_center centers hmin k₀
    exact le_antisymm hle (apply_zero_le_multimodalMin centers hmin x)
  · rw [hx_eq]
    exact apply_zero_le_multimodalMin centers hmin y

/-- When $F$ attains its global minimum uniquely at $0$, the set of global minimizers of
`Optimization.multimodalMin` on $E$ equals $\mathrm{range}(\mathrm{centers})$. -/
theorem setOf_isMinOn_multimodalMin_eq_range {F : E → ℝ} (centers : ι → E)
    (hmin : ∀ z : E, F 0 ≤ F z) (huniq : ∀ z : E, F z = F 0 ↔ z = 0) :
    {x : E | IsMinOn (multimodalMin F centers) Set.univ x} = Set.range centers := by
  ext x
  exact isMinOn_multimodalMin_univ_iff_mem_range centers hmin huniq

/-- When $F$ attains its global minimum uniquely at $0$ and `centers` is injective, the set of
global minimizers of `Optimization.multimodalMin` has cardinality `Fintype.card ι`. -/
theorem ncard_globalMin_multimodalMin {F : E → ℝ} {centers : ι → E}
    (hmin : ∀ z : E, F 0 ≤ F z) (huniq : ∀ z : E, F z = F 0 ↔ z = 0)
    (hinj : Function.Injective centers) :
    {x : E | IsMinOn (multimodalMin F centers) Set.univ x}.ncard = Fintype.card ι := by
  rw [setOf_isMinOn_multimodalMin_eq_range centers hmin huniq,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

end MultimodalMinGeneral

section MultimodalMinTopology

/-- Continuity of `Optimization.multimodalMin` on any topological additive group when the base
landscape $F$ is continuous. -/
theorem _root_.Continuous.multimodalMin {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {F : E → ℝ} (hF : Continuous F) (centers : ι → E) :
    Continuous (Optimization.multimodalMin F centers) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun _ _ ↦
    hF.comp (continuous_id.sub continuous_const)

end MultimodalMinTopology

section MultimodalMinBenchmarks

variable {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]

/-- For $d \ge 1$, the multi-modal Rastrigin envelope attains $-10$ at $x$ if and only if
$x \in \mathrm{range}(\mathrm{centers})$. -/
theorem multimodalMin_rastriginNormalized_eq_neg_ten_iff
    (centers : ι → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} :
    multimodalMin rastriginNormalized centers x = -10 ↔ x ∈ Set.range centers := by
  rw [← rastriginNormalized_zero (d := d)]
  exact multimodalMin_eq_zero_val_iff_mem_range centers
    (fun z ↦ by simpa [rastriginNormalized_zero] using neg_ten_le_rastriginNormalized z)
    (fun z ↦ by simpa [rastriginNormalized_zero] using rastriginNormalized_eq_neg_ten_iff)

/-- For $d \ge 1$, the global minimizers of the multi-modal Rastrigin envelope
`multimodalMin rastriginNormalized centers` are precisely $\mathrm{range}(\mathrm{centers})$. -/
theorem isMinOn_multimodalMin_rastriginNormalized_iff
    (centers : ι → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} :
    IsMinOn (multimodalMin rastriginNormalized centers) Set.univ x ↔
      x ∈ Set.range centers :=
  isMinOn_multimodalMin_univ_iff_mem_range centers
    (fun z ↦ by simpa [rastriginNormalized_zero] using neg_ten_le_rastriginNormalized z)
    (fun z ↦ by simpa [rastriginNormalized_zero] using rastriginNormalized_eq_neg_ten_iff)

/-- For $d \ge 1$ and injective centers, the multi-modal Rastrigin envelope has exactly
`Fintype.card ι` global minimizers. -/
theorem ncard_globalMin_multimodalMin_rastriginNormalized
    {centers : ι → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers) :
    {x : EuclideanSpace ℝ (Fin d) |
      IsMinOn (multimodalMin rastriginNormalized centers) Set.univ x}.ncard =
      Fintype.card ι :=
  ncard_globalMin_multimodalMin
    (fun z ↦ by simpa [rastriginNormalized_zero] using neg_ten_le_rastriginNormalized z)
    (fun z ↦ by simpa [rastriginNormalized_zero] using rastriginNormalized_eq_neg_ten_iff)
    hinj

/-- For $d \ge 1$, the multi-modal Ackley envelope vanishes at $x$ if and only if
$x \in \mathrm{range}(\mathrm{centers})$. -/
theorem multimodalMin_ackleyStandard_eq_zero_iff
    (centers : ι → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} :
    multimodalMin ackleyStandard centers x = 0 ↔ x ∈ Set.range centers := by
  rw [← ackleyStandard_zero (d := d)]
  exact multimodalMin_eq_zero_val_iff_mem_range centers
    (fun z ↦ by simpa [ackleyStandard_zero] using ackleyStandard_nonneg z)
    (fun z ↦ by simpa [ackleyStandard_zero] using ackleyStandard_eq_zero_iff)

/-- For $d \ge 1$, the global minimizers of the multi-modal Ackley envelope
`multimodalMin ackleyStandard centers` are precisely $\mathrm{range}(\mathrm{centers})$. -/
theorem isMinOn_multimodalMin_ackleyStandard_iff
    (centers : ι → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} :
    IsMinOn (multimodalMin ackleyStandard centers) Set.univ x ↔
      x ∈ Set.range centers :=
  isMinOn_multimodalMin_univ_iff_mem_range centers
    (fun z ↦ by simpa [ackleyStandard_zero] using ackleyStandard_nonneg z)
    (fun z ↦ by simpa [ackleyStandard_zero] using ackleyStandard_eq_zero_iff)

/-- For $d \ge 1$ and injective centers, the multi-modal Ackley envelope has exactly
`Fintype.card ι` global minimizers. -/
theorem ncard_globalMin_multimodalMin_ackleyStandard
    {centers : ι → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers) :
    {x : EuclideanSpace ℝ (Fin d) |
      IsMinOn (multimodalMin ackleyStandard centers) Set.univ x}.ncard =
      Fintype.card ι :=
  ncard_globalMin_multimodalMin
    (fun z ↦ by simpa [ackleyStandard_zero] using ackleyStandard_nonneg z)
    (fun z ↦ by simpa [ackleyStandard_zero] using ackleyStandard_eq_zero_iff)
    hinj

end MultimodalMinBenchmarks

end Optimization
