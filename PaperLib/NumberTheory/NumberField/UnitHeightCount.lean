module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
public import TauCeti.Topology.MetricSpace.Lipschitz.Parametrizable

import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.House
import TauCeti.NumberTheory.NumberField.Units.Balanced
import TauCeti.NumberTheory.NumberField.Units.Bounded
import TauCeti.NumberTheory.NumberField.Units.Height
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Counting Units and Algebraic Integers of Bounded Height

This module establishes Lang's quantitative asymptotic for the number of units of bounded relative
multiplicative height in an algebraic number field $K$, together with the corresponding uniform
upper bound for algebraic integers of bounded height in $\mathcal{O}_K$.

For a number field $K$ of degree $d = [K : \mathbb{Q}]$ and Dirichlet unit rank $r =
\mathrm{rank}(K)$, let $w_0$ be the distinguished infinite place and let
$V = \mathbb{R}^{\{\,w \ne w_0\,\}}$ be the logarithmic space
(`NumberField.Units.dirichletUnitTheorem.logSpace K`) containing the full $\mathbb{Z}$-lattice
$\Lambda = \mathrm{unitLattice}(K)$ of covolume $R_K$. By the product formula, the relative
logarithmic height of a unit $u \in \mathcal{O}_K^\times$ satisfies
$2 h_K(u) = \sum_{w \ne w_0} |y_w| + |\sum_{w \ne w_0} y_w|$ where $y = \log(u) \in V$. Thus the
units of multiplicative height $H_K(u) \le B$ ($B \ge 1$) are precisely those whose logarithmic
embeddings fall in the dilate $(\log B) \cdot \mathcal{B}_K$ of the compact convex symmetric
polytope
\[
  \mathcal{B}_K := \Bigl\{ y \in V \;\Big|\; \sum_{w \ne w_0} |y_w| + \Bigl|\sum_{w \ne w_0} y_w
    \Bigr| \le 2 \Bigr\}.
\]

Because $\mathcal{B}_K$ is a finite intersection of closed half-spaces containing $0$ in its
interior, its boundary $\partial \mathcal{B}_K$ is covered by finitely many bounded affine
hyperplane slices and is therefore Lipschitz parametrizable in dimension $r - 1$. Applying the
geometry-of-numbers lattice-point asymptotic with power-saving boundary error and accounting for
the torsion fiber of size $w_K = |\mu(K)|$ gives Lang's unit-height asymptotic:
\[
  \bigl|\{u \in \mathcal{O}_K^\times \mid H_K(u) \le B\}\bigr|
    = c_K (\log B)^r + O_K\bigl((\log B)^{r - 1}\bigr)
    \qquad (B \ge e),
\]
where $c_K = w_K \cdot \mathrm{vol}(\mathcal{B}_K) / R_K > 0$, together with the uniform bound
$\ll_K (\max(1, \log B))^r$ for all $B \ge 1$ and $\ll_K (\log B)^r$ for all $B \ge 2$.

Combining balanced unit representatives with lattice-point counting in the Minkowski mixed space
$\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$ yields the uniform algebraic-integer bounded-height
count:
\[
  \bigl|\{\alpha \in \mathcal{O}_K \mid H_K(\alpha) \le B\}\bigr|
    \le C_K \cdot B \cdot (\max(1, \log B))^r
    \qquad (B \ge 1).
\]

## Main declarations

- `NumberField.Units.unitHeightBody`: the compact convex symmetric polytope
  $\mathcal{B}_K = \{y \in V \mid \sum_w |y_w| + |\sum_w y_w| \le 2\}$ in `logSpace K`, with
  `mem_unitHeightBody_iff`, `zero_mem_unitHeightBody`, `isBounded_unitHeightBody`,
  `isClosed_unitHeightBody`, `isCompact_unitHeightBody`, `convex_unitHeightBody`,
  `zero_mem_interior_unitHeightBody`, `measureReal_unitHeightBody_pos`, and
  `isLipschitzParametrizable_frontier_unitHeightBody`.
- `NumberField.Units.unitHeightCountConst`: the leading constant
  $c_K = |\mu(K)| \cdot \mathrm{vol}(\mathcal{B}_K) / \mathrm{covol}(\Lambda)$, with
  `unitHeightCountConst_def`, `unitHeightCountConst_pos`, and
  `unitHeightCountConst_eq_div_regulator`.
- `NumberField.Units.logEmbedding_mem_smul_unitHeightBody_iff`,
  `NumberField.Units.finite_mulHeight₁_le`,
  `NumberField.Units.exists_abs_ncard_mulHeight₁_le_sub_le`,
  `NumberField.Units.isBigO_ncard_mulHeight₁_le_sub`,
  `NumberField.Units.exists_ncard_mulHeight₁_le_bound`,
  `NumberField.Units.exists_ncard_mulHeight₁_le_bound_of_two_le`: exact logarithmic-space
  characterization, finiteness, Lang's unit-height asymptotic, and uniform upper bounds.
- `NumberField.RingOfIntegers.finite_mulHeight₁_le`,
  `NumberField.RingOfIntegers.exists_ncard_mulHeight₁_le_bound`: finiteness and uniform upper
  bound for algebraic integers of bounded relative multiplicative height.
- `NumberField.Units.unitHeightCountConst_rat`,
  `NumberField.Units.ncard_mulHeight₁_le_rat`,
  `NumberField.RingOfIntegers.ncard_mulHeight₁_le_rat_one`: concrete `[Nontrivial]` witnesses
  over $\mathbb{Q}$.
-/

public section

open scoped Finset NumberField Pointwise Real Topology
open Asymptotics Bornology Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.Units NumberField.Units.dirichletUnitTheorem

-- Infinite places carry no computable equality or real/complex decidability; matching Mathlib's
-- `regulator` and `mixedSpace` instances supplies `Fintype` on subtypes of `InfinitePlace K`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField.Units

/-! ### The unit-height body in logarithmic space -/

section UnitHeightBody

variable (K : Type*) [Field K] [NumberField K]

/-- The unit-height body in `dirichletUnitTheorem.logSpace K`, consisting of all vectors `y`
satisfying `∑ w, |y w| + |∑ w, y w| ≤ 2`. Dilates by `Real.log B` characterize the logarithmic
embeddings of units of relative multiplicative height at most `B`. -/
noncomputable def unitHeightBody : Set (dirichletUnitTheorem.logSpace K) :=
  {y | ∑ w, |y w| + |∑ w, y w| ≤ 2}

@[simp, grind =]
theorem mem_unitHeightBody_iff (y : dirichletUnitTheorem.logSpace K) :
    y ∈ unitHeightBody K ↔ ∑ w, |y w| + |∑ w, y w| ≤ 2 :=
  Iff.rfl

theorem zero_mem_unitHeightBody : (0 : dirichletUnitTheorem.logSpace K) ∈ unitHeightBody K := by
  simp [unitHeightBody]

private lemma unitHeightBody_subset_closedBall :
    unitHeightBody K ⊆ Metric.closedBall (0 : dirichletUnitTheorem.logSpace K) 2 := by
  intro y hy
  rw [mem_unitHeightBody_iff] at hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro w
  rw [Real.norm_eq_abs]
  have hsingle : |y w| ≤ ∑ v, |y v| :=
    Finset.single_le_sum (fun v _ ↦ abs_nonneg (y v)) (Finset.mem_univ w)
  linarith [abs_nonneg (∑ v, y v)]

/-- The unit-height body is bounded in the supremum norm on `logSpace K`. -/
theorem isBounded_unitHeightBody : Bornology.IsBounded (unitHeightBody K) :=
  Metric.isBounded_closedBall.subset (unitHeightBody_subset_closedBall K)

/-- The unit-height body is closed in `logSpace K`. -/
theorem isClosed_unitHeightBody : IsClosed (unitHeightBody K) :=
  isClosed_le (by fun_prop) continuous_const

/-- The unit-height body is compact in `logSpace K`. -/
theorem isCompact_unitHeightBody : IsCompact (unitHeightBody K) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitHeightBody K) (isBounded_unitHeightBody K)

/-- The unit-height body is convex in `logSpace K`. -/
theorem convex_unitHeightBody : Convex ℝ (unitHeightBody K) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitHeightBody_iff] at hx hy ⊢
  have h1 : ∑ w, |(a • x + b • y) w| ≤ a * ∑ w, |x w| + b * ∑ w, |y w| := by
    calc ∑ w, |(a • x + b • y) w|
        ≤ ∑ w, (a * |x w| + b * |y w|) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc |a * x w + b * y w| ≤ |a * x w| + |b * y w| := abs_add_le _ _
            _ = a * |x w| + b * |y w| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ w, |x w| + b * ∑ w, |y w| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : |∑ w, (a • x + b • y) w| ≤ a * |∑ w, x w| + b * |∑ w, y w| := by
    have hsum : ∑ w, (a • x + b • y) w = a * ∑ w, x w + b * ∑ w, y w := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]
    calc |a * ∑ w, x w + b * ∑ w, y w|
        ≤ |a * ∑ w, x w| + |b * ∑ w, y w| := abs_add_le _ _
      _ = a * |∑ w, x w| + b * |∑ w, y w| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

/-- The origin lies in the interior of the unit-height body. -/
theorem zero_mem_interior_unitHeightBody :
    (0 : dirichletUnitTheorem.logSpace K) ∈ interior (unitHeightBody K) := by
  have hopen : IsOpen {y : dirichletUnitTheorem.logSpace K | ∑ w, |y w| + |∑ w, y w| < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun y hy ↦
      (mem_unitHeightBody_iff K y).mpr hy.le

/-- The Lebesgue volume of the unit-height body is strictly positive. -/
theorem measureReal_unitHeightBody_pos :
    0 < MeasureTheory.volume.real (unitHeightBody K) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior _ ⟨0, zero_mem_interior_unitHeightBody K⟩).ne'
    (isCompact_unitHeightBody K).measure_lt_top.ne

/-- Sign-indexed linear functional on `logSpace K` cutting out one defining half-space of
`unitHeightBody K`. -/
private noncomputable def unitHeightSignFunctional
    (s : ({w : InfinitePlace K // w ≠ w₀} → Bool) × Bool) :
    dirichletUnitTheorem.logSpace K →ₗ[ℝ] ℝ where
  toFun y :=
    (∑ w, (if s.1 w then (1 : ℝ) else -1) * y w) +
      (if s.2 then (1 : ℝ) else -1) * ∑ w, y w
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    calc (∑ w, (if s.1 w then (1 : ℝ) else -1) * (c * y w)) +
          (if s.2 then (1 : ℝ) else -1) * ∑ w, c * y w
        = (∑ w, c * ((if s.1 w then (1 : ℝ) else -1) * y w)) +
            (if s.2 then (1 : ℝ) else -1) * (c * ∑ w, y w) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ = c * ((∑ w, (if s.1 w then (1 : ℝ) else -1) * y w) +
            (if s.2 then (1 : ℝ) else -1) * ∑ w, y w) := by
          rw [← Finset.mul_sum]; ring

private lemma exists_unitHeightSignFunctional_eq_sum (y : dirichletUnitTheorem.logSpace K) :
    ∃ s : ({w : InfinitePlace K // w ≠ w₀} → Bool) × Bool,
      unitHeightSignFunctional K s y = ∑ w, |y w| + |∑ w, y w| := by
  refine ⟨(fun w ↦ decide (0 ≤ y w), decide (0 ≤ ∑ w, y w)), ?_⟩
  simp only [unitHeightSignFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : 0 ≤ y w
    · simp [hw, abs_of_nonneg hw]
    · simp [hw, abs_of_neg (lt_of_not_ge hw)]
  · by_cases hs : 0 ≤ ∑ w, y w
    · simp [hs, abs_of_nonneg hs]
    · simp [hs, abs_of_neg (lt_of_not_ge hs)]

/-- The frontier of the unit-height body is Lipschitz parametrizable in codimension one. -/
theorem isLipschitzParametrizable_frontier_unitHeightBody :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (dirichletUnitTheorem.logSpace K) - 1)
      (frontier (unitHeightBody K)) := by
  let F : ({w : InfinitePlace K // w ≠ w₀} → Bool) × Bool →
      Set (dirichletUnitTheorem.logSpace K) :=
    fun s ↦ {y ∈ unitHeightBody K | unitHeightSignFunctional K s y = 2}
  have hcov : frontier (unitHeightBody K) ⊆ ⋃ s, F s := by
    intro y hy
    have hy_mem : y ∈ unitHeightBody K :=
      (isClosed_unitHeightBody K).closure_eq ▸ frontier_subset_closure hy
    have hsum_eq : ∑ w, |y w| + |∑ w, y w| = 2 := by
      refine le_antisymm hy_mem (not_lt.mp fun hlt ↦ hy.2 ?_)
      have hopen : IsOpen {z : dirichletUnitTheorem.logSpace K |
          ∑ w, |z w| + |∑ w, z w| < 2} :=
        isOpen_lt (by fun_prop) continuous_const
      exact mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset (hopen.mem_nhds hlt) fun z hz ↦
          (mem_unitHeightBody_iff K z).mpr hz.le
    obtain ⟨s, hs⟩ := exists_unitHeightSignFunctional_eq_sum K y
    exact Set.mem_iUnion.mpr ⟨s, hy_mem, hs.trans hsum_eq⟩
  refine .mono (.iUnion fun s ↦ ?_) hcov
  rcases Set.eq_empty_or_nonempty (F s) with hemp | ⟨y₀, hy₀⟩
  · rw [hemp]; exact .empty
  · have hf_ne : unitHeightSignFunctional K s ≠ 0 := by
      intro hzero
      have h2 : unitHeightSignFunctional K s y₀ = 2 := hy₀.2
      rw [hzero, LinearMap.zero_apply] at h2
      norm_num at h2
    let T : Set (dirichletUnitTheorem.logSpace K) := (-y₀) +ᵥ F s
    have hFsub : F s ⊆ unitHeightBody K := fun _ hz ↦ hz.1
    have hTb : Bornology.IsBounded T := ((isBounded_unitHeightBody K).subset hFsub).vadd (-y₀)
    have hTker : T ⊆ LinearMap.ker (unitHeightSignFunctional K s) := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add, map_add, map_neg, hz.2, hy₀.2,
        neg_add_cancel]
    have hTlip := TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker hf_ne hTb hTker
    have hshift : (fun z ↦ z + y₀) '' T = F s := by
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [vadd_eq_add] using hw
      · intro hz; exact ⟨-y₀ + z, ⟨z, hz, rfl⟩, neg_add_cancel_comm y₀ z⟩
    rw [← hshift]
    exact hTlip.image (isometry_add_right y₀).lipschitzWith

end UnitHeightBody

/-! ### Lang's unit-height counting constant and asymptotic -/

section UnitHeightCount

variable (K : Type*) [Field K] [NumberField K]

/-- The leading constant in Lang's asymptotic for counting units of bounded height:
`|μ(K)| * vol(unitHeightBody K) / covol(unitLattice K)`. -/
noncomputable def unitHeightCountConst : ℝ :=
  (Nat.card (NumberField.Units.torsion K) : ℝ) * MeasureTheory.volume.real (unitHeightBody K) /
    ZLattice.covolume (NumberField.Units.unitLattice K) MeasureTheory.volume

theorem unitHeightCountConst_def :
    unitHeightCountConst K =
      (Nat.card (NumberField.Units.torsion K) : ℝ) * MeasureTheory.volume.real (unitHeightBody K) /
        ZLattice.covolume (NumberField.Units.unitLattice K) MeasureTheory.volume := by
  unfold unitHeightCountConst; rfl

/-- The unit-height counting constant expressed in terms of `torsionOrder K` and `regulator K`. -/
theorem unitHeightCountConst_eq_div_regulator :
    unitHeightCountConst K =
      (NumberField.Units.torsionOrder K : ℝ) * MeasureTheory.volume.real (unitHeightBody K) /
        NumberField.Units.regulator K := by
  classical
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have htors : Nat.card (NumberField.Units.torsion K) = NumberField.Units.torsionOrder K := by
    let e := ((NumberField.Units.torsion K).equivMapOfInjective
      (NumberField.Units.complexEmbedding φ) (NumberField.Units.complexEmbedding_injective φ))
    rw [Nat.card_congr e.toEquiv, NumberField.Units.map_complexEmbedding_torsion K φ,
      Complex.card_rootsOfUnity]
  rw [unitHeightCountConst_def, htors, NumberField.Units.regulator_eq_regOfFamily_fundSystem,
    NumberField.Units.regOfFamily_of_isMaxRank (NumberField.Units.isMaxRank_fundSystem K),
    NumberField.Units.basisOfIsMaxRank_fundSystem,
    (NumberField.Units.basisUnitLattice K).ofZLatticeBasis_span ℝ]

/-- The unit-height counting constant is strictly positive. -/
theorem unitHeightCountConst_pos : 0 < unitHeightCountConst K := by
  rw [unitHeightCountConst_eq_div_regulator]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K))
    (measureReal_unitHeightBody_pos K)) (NumberField.Units.regulator_pos K)

variable {K}

/-- For `B ≥ 1`, a unit `u` has relative multiplicative height at most `B` if and only if its
logarithmic embedding lies in `Real.log B • unitHeightBody K`. -/
theorem logEmbedding_mem_smul_unitHeightBody_iff {B : ℝ} (hB : 1 ≤ B) (u : (𝓞 K)ˣ) :
    Height.mulHeight₁ (u : K) ≤ B ↔
      logEmbedding K (Additive.ofMul u) ∈ Real.log B • unitHeightBody K := by
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hheight : 2 * Height.logHeight₁ (u : K) =
      ∑ w, |logEmbedding K (Additive.ofMul u) w| +
        |∑ w, logEmbedding K (Additive.ofMul u) w| :=
    TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_abs_logEmbedding u
  have hiff_log : Height.mulHeight₁ (u : K) ≤ B ↔ Height.logHeight₁ (u : K) ≤ Real.log B := by
    rw [Height.logHeight₁_eq_log_mulHeight₁,
      Real.log_le_log_iff (Height.mulHeight₁_pos (u : K)) hBpos]
  rw [hiff_log]
  rcases hlogB.eq_or_lt with hzero | hpos
  · rw [← hzero, Set.zero_smul_set ⟨0, zero_mem_unitHeightBody K⟩, Set.mem_zero]
    constructor
    · intro hle
      have hlog_nn : 0 ≤ Height.logHeight₁ (u : K) := by
        rw [Height.logHeight₁_eq_log_mulHeight₁]
        exact Real.log_nonneg (Height.one_le_mulHeight₁ (u : K))
      have h0 : Height.logHeight₁ (u : K) = 0 := le_antisymm hle hlog_nn
      rw [h0, mul_zero] at hheight
      have hsum0 : ∑ w, |logEmbedding K (Additive.ofMul u) w| = 0 := by
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (fun w _ ↦ abs_nonneg (logEmbedding K (Additive.ofMul u) w)),
          abs_nonneg (∑ w, logEmbedding K (Additive.ofMul u) w)]
      ext w
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ abs_nonneg _)).mp
        hsum0 w (Finset.mem_univ w)
      exact abs_eq_zero.mp hw0
    · intro hle
      rw [hle] at hheight
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at hheight
      exact hheight.le
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', mem_unitHeightBody_iff]
    have hsmul : ∑ w, |((Real.log B)⁻¹ • logEmbedding K (Additive.ofMul u)) w| +
        |∑ w, ((Real.log B)⁻¹ • logEmbedding K (Additive.ofMul u)) w| =
        (Real.log B)⁻¹ * (∑ w, |logEmbedding K (Additive.ofMul u) w| +
          |∑ w, logEmbedding K (Additive.ofMul u) w|) := by
      have hinv : 0 ≤ (Real.log B)⁻¹ := inv_nonneg.mpr hpos.le
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hinv, ← Finset.mul_sum, mul_add]
    rw [hsmul, ← hheight, inv_mul_le_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- Only finitely many units of `𝓞 K` have relative multiplicative height at most `B`. -/
theorem finite_mulHeight₁_le (B : ℝ) :
    {u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}.Finite :=
  TauCeti.NumberField.Units.finite_setOfPred_mulHeight₁_le B

private lemma ncard_units_preimage_eq_torsion_mul {S : Set (dirichletUnitTheorem.logSpace K)}
    (hS : (S ∩ (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).Finite) :
    ({u : (𝓞 K)ˣ | logEmbedding K (Additive.ofMul u) ∈ S}).ncard =
      Nat.card (torsion K) *
        (S ∩ (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).ncard := by
  let f : (𝓞 K)ˣ → dirichletUnitTheorem.logSpace K := fun u ↦ logEmbedding K (Additive.ofMul u)
  let U : Set (𝓞 K)ˣ := {u : (𝓞 K)ˣ | f u ∈ S}
  let L : Set (dirichletUnitTheorem.logSpace K) :=
    S ∩ (unitLattice K : Set (dirichletUnitTheorem.logSpace K))
  have hmaps : Set.MapsTo f U L := fun u hu ↦
    ⟨hu, TauCeti.NumberField.Units.logEmbedding_mem_unitLattice (Additive.ofMul u)⟩
  have hfib : ∀ y ∈ L, ({u ∈ U | f u = y}).ncard = Nat.card (torsion K) := by
    intro y hy
    obtain ⟨u₀, hu₀⟩ := TauCeti.NumberField.Units.mem_unitLattice_iff.mp hy.2
    let e : torsion K ≃ {u : (𝓞 K)ˣ // u ∈ U ∧ f u = y} :=
      { toFun := fun ζ ↦ ⟨ζ.val * u₀, by
          have hfζ : f (ζ.val * u₀) = y := by
            change logEmbedding K (Additive.ofMul (ζ.val * u₀)) = y
            rw [ofMul_mul, map_add, logEmbedding_eq_zero_iff.mpr ζ.property, zero_add, hu₀]
          exact ⟨show f (ζ.val * u₀) ∈ S from hfζ ▸ hy.1, hfζ⟩⟩
        invFun := fun u ↦ ⟨u.val * u₀⁻¹, by
          rw [← logEmbedding_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg,
            show logEmbedding K (Additive.ofMul u.val) = y from u.property.2, hu₀, add_neg_cancel]⟩
        left_inv := fun ζ ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp }
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr e).symm
  have hU_fin : U.Finite := by
    have hU_eq : U = ⋃ y ∈ L, {u ∈ U | f u = y} := by
      ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hu ↦ ⟨f u, hmaps hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
    rw [hU_eq]
    refine hS.biUnion fun y hy ↦ ?_
    obtain ⟨u₀, hu₀⟩ := TauCeti.NumberField.Units.mem_unitLattice_iff.mp hy.2
    have hsub : {u ∈ U | f u = y} ⊆ (fun ζ : torsion K ↦ (ζ : (𝓞 K)ˣ) * u₀) '' Set.univ := by
      intro u hu
      refine ⟨⟨u * u₀⁻¹, ?_⟩, Set.mem_univ _, by simp⟩
      rw [← logEmbedding_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg,
        show logEmbedding K (Additive.ofMul u) = y from hu.2, hu₀, add_neg_cancel]
    exact (Set.toFinite _).image _ |>.subset hsub
  have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := hU_fin.toFinset)
    (t := hS.toFinset) (fun u hu ↦ hS.mem_toFinset.mpr (hmaps (hU_fin.mem_toFinset.mp hu)))
  rw [← Set.ncard_eq_toFinset_card U hU_fin] at hcard
  have hsum : ∑ y ∈ hS.toFinset, #{u ∈ hU_fin.toFinset | f u = y} =
      ∑ _y ∈ hS.toFinset, Nat.card (torsion K) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hset : (↑({u ∈ hU_fin.toFinset | f u = y}) : Set (𝓞 K)ˣ) = {u ∈ U | f u = y} := by
      ext u; simp [hU_fin.mem_toFinset]
    rw [← Set.ncard_coe_finset, hset, hfib y (hS.mem_toFinset.mp hy)]
  rw [hcard, hsum, Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card L hS]

variable (K)

/-- **Lang's unit-height counting asymptotic.** For every number field `K` of Dirichlet unit rank
`r = rank K`, there exists `A ≥ 0` such that for all `B ≥ exp 1`,
`|#{u ∈ (𝓞 K)ˣ | H_K(u) ≤ B} - unitHeightCountConst K * (log B) ^ r| ≤ A * (log B) ^ (r - 1)`. -/
theorem exists_abs_ncard_mulHeight₁_le_sub_le :
    ∃ A ≥ (0 : ℝ), ∀ B : ℝ, Real.exp 1 ≤ B →
      |(({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ) -
          unitHeightCountConst K * (Real.log B) ^ rank K| ≤
        A * (Real.log B) ^ (rank K - 1) := by
  obtain ⟨A₀, hA₀, hlat⟩ := TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le
    (μ := (MeasureTheory.volume : Measure (dirichletUnitTheorem.logSpace K)))
    (L := unitLattice K)
    (isBounded_unitHeightBody K) (isLipschitzParametrizable_frontier_unitHeightBody K)
  refine ⟨(Nat.card (torsion K) : ℝ) * A₀, by positivity, fun B hB ↦ ?_⟩
  have h1leB : 1 ≤ B := (Real.one_le_exp zero_le_one).trans hB
  have h1lelog : 1 ≤ Real.log B := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hB
  have hSfin : ((Real.log B • unitHeightBody K) ∩
      (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).Finite := by
    have : DiscreteTopology (unitLattice K).toAddSubgroup :=
      inferInstanceAs (DiscreteTopology (unitLattice K))
    exact (unitLattice K).toAddSubgroup.finite_inter
      ((isBounded_unitHeightBody K).smul₀ (Real.log B))
  have hset : {u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B} =
      {u : (𝓞 K)ˣ | logEmbedding K (Additive.ofMul u) ∈ Real.log B • unitHeightBody K} := by
    ext u; exact logEmbedding_mem_smul_unitHeightBody_iff h1leB u
  have hncard : (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ) =
      (Nat.card (torsion K) : ℝ) *
        (((Real.log B • unitHeightBody K) ∩
          (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).ncard : ℝ) := by
    rw [hset, ncard_units_preimage_eq_torsion_mul hSfin, Nat.cast_mul]
  have hkey := hlat 0 (Real.log B) h1lelog
  simp only [zero_vadd, Units.finrank_eq_rank] at hkey
  rw [hncard, unitHeightCountConst_def]
  have hrew : (Nat.card (torsion K) : ℝ) *
      (((Real.log B • unitHeightBody K) ∩
        (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).ncard : ℝ) -
      (Nat.card (torsion K) : ℝ) * MeasureTheory.volume.real (unitHeightBody K) /
        ZLattice.covolume (unitLattice K) MeasureTheory.volume * (Real.log B) ^ rank K =
      (Nat.card (torsion K) : ℝ) *
        ((((Real.log B • unitHeightBody K) ∩
          (unitLattice K : Set (dirichletUnitTheorem.logSpace K))).ncard : ℝ) -
          MeasureTheory.volume.real (unitHeightBody K) /
            ZLattice.covolume (unitLattice K) MeasureTheory.volume * (Real.log B) ^ rank K) := by
    ring
  rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg _)

/-- Asymptotic `=O[atTop]` formulation of Lang's unit-height counting theorem. -/
theorem isBigO_ncard_mulHeight₁_le_sub :
    (fun B : ℝ ↦ (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ) -
        unitHeightCountConst K * (Real.log B) ^ rank K) =O[atTop]
      fun B : ℝ ↦ (Real.log B) ^ (rank K - 1) := by
  obtain ⟨A, -, hA⟩ := exists_abs_ncard_mulHeight₁_le_sub_le K
  refine isBigO_iff.mpr ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with B hB
  have hlog : 0 ≤ Real.log B := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hB)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog _)]
  exact hA B hB

/-- Uniform upper bound for counting units of relative multiplicative height at most `B ≥ 1`:
`#{u ∈ (𝓞 K)ˣ | H_K(u) ≤ B} ≤ C * (max 1 (log B)) ^ rank K`. -/
theorem exists_ncard_mulHeight₁_le_bound :
    ∃ C > (0 : ℝ), ∀ B : ℝ, 1 ≤ B →
      (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ) ≤
        C * (max 1 (Real.log B)) ^ rank K := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_ncard_mulHeight₁_le_sub_le K
  let C : ℝ := unitHeightCountConst K + A
  have hC : 0 < C := add_pos_of_pos_of_nonneg (unitHeightCountConst_pos K) hA0
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  rcases le_total (Real.exp 1) B with hge | hle
  · have hlog1 : 1 ≤ Real.log B := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hge
    have hpow := pow_le_pow_right₀ hlog1 (Nat.sub_le (rank K) 1)
    have hbound := (abs_le.mp (hA B hge)).2
    rw [max_eq_right hlog1]
    calc (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ)
        ≤ unitHeightCountConst K * (Real.log B) ^ rank K + A * (Real.log B) ^ (rank K - 1) := by
          linarith
      _ ≤ unitHeightCountConst K * (Real.log B) ^ rank K + A * (Real.log B) ^ rank K := by gcongr
      _ = C * (Real.log B) ^ rank K := by ring
  · have hmono : ({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard ≤
        ({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ Real.exp 1}).ncard :=
      Set.ncard_le_ncard (fun u hu ↦ hu.trans hle) (finite_mulHeight₁_le (Real.exp 1))
    have hbound := (abs_le.mp (hA (Real.exp 1) le_rfl)).2
    rw [Real.log_exp, one_pow, mul_one, one_pow, mul_one] at hbound
    have hmax1 : 1 ≤ (max 1 (Real.log B)) ^ rank K := one_le_pow₀ (le_max_left 1 _)
    calc (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ)
        ≤ (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ Real.exp 1}).ncard : ℝ) := by
          exact_mod_cast hmono
      _ ≤ C := by linarith
      _ ≤ C * (max 1 (Real.log B)) ^ rank K := le_mul_of_one_le_right hC.le hmax1

/-- Uniform upper bound for counting units of relative multiplicative height at most `B ≥ 2`:
`#{u ∈ (𝓞 K)ˣ | H_K(u) ≤ B} ≤ C * (log B) ^ rank K`. -/
theorem exists_ncard_mulHeight₁_le_bound_of_two_le :
    ∃ C > (0 : ℝ), ∀ B : ℝ, 2 ≤ B →
      (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ) ≤
        C * (Real.log B) ^ rank K := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_ncard_mulHeight₁_le_bound K
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let κ : ℝ := max 1 (Real.log 2)⁻¹
  have hκ : 0 < κ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C₀ * κ ^ rank K, by positivity, fun B hB ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
  have hmax : max 1 (Real.log B) ≤ κ * Real.log B := by
    refine max_le ?_ (le_mul_of_one_le_left (hlog2.le.trans hlog_ge) (le_max_left _ _))
    calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ κ * Real.log B := mul_le_mul (le_max_right _ _) hlog_ge hlog2.le hκ.le
  calc (({u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B}).ncard : ℝ)
      ≤ C₀ * (max 1 (Real.log B)) ^ rank K := hbound B (by linarith)
    _ ≤ C₀ * (κ * Real.log B) ^ rank K := by gcongr
    _ = C₀ * κ ^ rank K * (Real.log B) ^ rank K := by rw [mul_pow, mul_assoc]

end UnitHeightCount

end NumberField.Units

/-! ### Counting algebraic integers of bounded height -/

namespace NumberField.RingOfIntegers

section RingOfIntegersHeightCount

variable (K : Type*) [Field K] [NumberField K]

/-- Only finitely many algebraic integers in `𝓞 K` have relative multiplicative height
at most `B`. -/
theorem finite_mulHeight₁_le (B : ℝ) :
    {α : 𝓞 K | Height.mulHeight₁ (α : K) ≤ B}.Finite :=
  (NumberField.finite_setOfPred_mulHeight₁_le K B).preimage
    (RingOfIntegers.coe_injective (K := K)).injOn

/-- Coordinatewise `L∞` unit box in the Minkowski mixed space `mixedSpace K`: every real
coordinate has `|x w| ≤ 1` and every complex coordinate has `|Re(z w)| ≤ 1` and `|Im(z w)| ≤ 1`. -/
private def mixedUnitBox : Set (mixedEmbedding.mixedSpace K) :=
  {x | (∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| ≤ 1) ∧
    (∀ w : {w : InfinitePlace K // IsComplex w}, |(x.2 w).re| ≤ 1 ∧ |(x.2 w).im| ≤ 1)}

private lemma isBounded_mixedUnitBox : Bornology.IsBounded (mixedUnitBox K) := by
  refine (Metric.isBounded_closedBall (x := (0 : mixedEmbedding.mixedSpace K)) (r := 2)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro w; rw [Real.norm_eq_abs]; linarith [hx.1 w]
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro w
    calc ‖x.2 w‖ ≤ |(x.2 w).re| + |(x.2 w).im| := Complex.norm_le_abs_re_add_abs_im (x.2 w)
      _ ≤ 1 + 1 := add_le_add (hx.2 w).1 (hx.2 w).2
      _ = 2 := by norm_num

omit [NumberField K] in
private lemma isClosed_mixedUnitBox : IsClosed (mixedUnitBox K) := by
  have h1 : IsClosed {x : mixedEmbedding.mixedSpace K |
      ∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦ isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {x : mixedEmbedding.mixedSpace K |
      ∀ w : {w : InfinitePlace K // IsComplex w}, |(x.2 w).re| ≤ 1 ∧ |(x.2 w).im| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦
      (isClosed_le
        (Continuous.abs (Complex.continuous_re.comp ((continuous_apply w).comp continuous_snd)))
        continuous_const).inter
      (isClosed_le
        (Continuous.abs (Complex.continuous_im.comp ((continuous_apply w).comp continuous_snd)))
        continuous_const)
  exact h1.inter h2

private lemma isLipschitzParametrizable_hyperplane_slice
    (f : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1)
      {x ∈ mixedUnitBox K | f x = c} := by
  set S : Set (mixedEmbedding.mixedSpace K) := {x ∈ mixedUnitBox K | f x = c}
  rcases Set.eq_empty_or_nonempty S with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact .empty
  · let T : Set (mixedEmbedding.mixedSpace K) := (-x₀) +ᵥ S
    have hSsub : S ⊆ mixedUnitBox K := fun _ hx ↦ hx.1
    have hTb : Bornology.IsBounded T := ((isBounded_mixedUnitBox K).subset hSsub).vadd (-x₀)
    have hTker : T ⊆ LinearMap.ker f := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vadd_eq_add, map_add, map_neg, hx.2, hx₀.2,
        neg_add_cancel]
    have hTlip := TauCeti.IsLipschitzParametrizable.of_isBounded_of_subset_ker hf hTb hTker
    have hshift : (fun z ↦ z + x₀) '' T = S := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [vadd_eq_add] using hy
      · intro hx; exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, neg_add_cancel_comm x₀ x⟩
    rw [← hshift]
    exact hTlip.image (isometry_add_right x₀).lipschitzWith

private lemma isLipschitzParametrizable_frontier_mixedUnitBox :
    TauCeti.IsLipschitzParametrizable (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1)
      (frontier (mixedUnitBox K)) := by
  let realCoord (w : {w : InfinitePlace K // IsReal w}) : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ :=
    (LinearMap.proj w).comp (LinearMap.fst ℝ _ _)
  let reCoord (w : {w : InfinitePlace K // IsComplex w}) : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.proj w).comp (LinearMap.snd ℝ _ _))
  let imCoord (w : {w : InfinitePlace K // IsComplex w}) : mixedEmbedding.mixedSpace K →ₗ[ℝ] ℝ :=
    Complex.imLm.comp ((LinearMap.proj w).comp (LinearMap.snd ℝ _ _))
  have hreal_ne (w : {w : InfinitePlace K // IsReal w}) : realCoord w ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨(Pi.single w 1, 0), by simp [realCoord]⟩
  have hre_ne (w : {w : InfinitePlace K // IsComplex w}) : reCoord w ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨(0, Pi.single w 1), by simp [reCoord]⟩
  have him_ne (w : {w : InfinitePlace K // IsComplex w}) : imCoord w ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨(0, Pi.single w Complex.I), by simp [imCoord]⟩
  let Rface (p : {w : InfinitePlace K // IsReal w} × Bool) :
      Set (mixedEmbedding.mixedSpace K) :=
    {x ∈ mixedUnitBox K | realCoord p.1 x = if p.2 then 1 else -1}
  let Reface (p : {w : InfinitePlace K // IsComplex w} × Bool) :
      Set (mixedEmbedding.mixedSpace K) :=
    {x ∈ mixedUnitBox K | reCoord p.1 x = if p.2 then 1 else -1}
  let Imface (p : {w : InfinitePlace K // IsComplex w} × Bool) :
      Set (mixedEmbedding.mixedSpace K) :=
    {x ∈ mixedUnitBox K | imCoord p.1 x = if p.2 then 1 else -1}
  have hcov : frontier (mixedUnitBox K) ⊆
      (⋃ p, Rface p) ∪ ((⋃ p, Reface p) ∪ (⋃ p, Imface p)) := by
    intro x hx
    have hx_mem : x ∈ mixedUnitBox K :=
      (isClosed_mixedUnitBox K).closure_eq ▸ frontier_subset_closure hx
    have hnot_strict : ¬ ((∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| < 1) ∧
        (∀ w : {w : InfinitePlace K // IsComplex w}, |(x.2 w).re| < 1 ∧ |(x.2 w).im| < 1)) := by
      intro hstrict
      apply hx.2
      have hopen1 : IsOpen {z : mixedEmbedding.mixedSpace K |
          ∀ w : {w : InfinitePlace K // IsReal w}, |z.1 w| < 1} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun w ↦ isOpen_lt (by fun_prop) continuous_const
      have hopen2 : IsOpen {z : mixedEmbedding.mixedSpace K |
          ∀ w : {w : InfinitePlace K // IsComplex w}, |(z.2 w).re| < 1 ∧ |(z.2 w).im| < 1} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun w ↦
          (isOpen_lt
            (Continuous.abs (Complex.continuous_re.comp ((continuous_apply w).comp continuous_snd)))
            continuous_const).inter
          (isOpen_lt
            (Continuous.abs (Complex.continuous_im.comp ((continuous_apply w).comp continuous_snd)))
            continuous_const)
      exact mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset ((hopen1.inter hopen2).mem_nhds hstrict) fun z hz ↦
          ⟨fun w ↦ (hz.1 w).le, fun w ↦ ⟨(hz.2 w).1.le, (hz.2 w).2.le⟩⟩
    push Not at hnot_strict
    by_cases hr : ∀ w : {w : InfinitePlace K // IsReal w}, |x.1 w| < 1
    · obtain ⟨w, hw⟩ := hnot_strict hr
      by_cases hre : |(x.2 w).re| < 1
      · have him_eq : |(x.2 w).im| = 1 := le_antisymm (hx_mem.2 w).2 (hw hre)
        rcases eq_or_eq_neg_of_abs_eq him_eq with hpos | hneg
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(w, true), hx_mem, by simpa [imCoord]⟩))
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(w, false), hx_mem, by simpa [imCoord]⟩))
      · have hre_eq : |(x.2 w).re| = 1 := le_antisymm (hx_mem.2 w).1 (not_lt.mp hre)
        rcases eq_or_eq_neg_of_abs_eq hre_eq with hpos | hneg
        · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(w, true), hx_mem, by simpa [reCoord]⟩))
        · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(w, false), hx_mem, by simpa [reCoord]⟩))
    · push Not at hr
      obtain ⟨w, hw⟩ := hr
      have hw_eq : |x.1 w| = 1 := le_antisymm (hx_mem.1 w) hw
      rcases eq_or_eq_neg_of_abs_eq hw_eq with hpos | hneg
      · exact Or.inl (Set.mem_iUnion.mpr ⟨(w, true), hx_mem, by simpa [realCoord]⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨(w, false), hx_mem, by simpa [realCoord]⟩)
  have hR : TauCeti.IsLipschitzParametrizable
      (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1) (⋃ p, Rface p) :=
    TauCeti.IsLipschitzParametrizable.iUnion fun p ↦
      isLipschitzParametrizable_hyperplane_slice K _ (hreal_ne p.1) _
  have hRe : TauCeti.IsLipschitzParametrizable
      (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1) (⋃ p, Reface p) :=
    TauCeti.IsLipschitzParametrizable.iUnion fun p ↦
      isLipschitzParametrizable_hyperplane_slice K _ (hre_ne p.1) _
  have hIm : TauCeti.IsLipschitzParametrizable
      (Module.finrank ℝ (mixedEmbedding.mixedSpace K) - 1) (⋃ p, Imface p) :=
    TauCeti.IsLipschitzParametrizable.iUnion fun p ↦
      isLipschitzParametrizable_hyperplane_slice K _ (him_ne p.1) _
  exact (hR.union (hRe.union hIm)).mono hcov

private lemma mixedEmbedding_mem_smul_mixedUnitBox_of_house_le {α : K} {R : ℝ} (hR : 0 < R)
    (hhouse : NumberField.house α ≤ R) :
    mixedEmbedding K α ∈ R • mixedUnitBox K := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
  have hinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · change |R⁻¹ * (mixedEmbedding K α).1 w| ≤ 1
    rw [abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hR, mul_one,
      mixedEmbedding.mixedEmbedding_apply_isReal]
    have hnorm : |InfinitePlace.embedding_of_isReal w.property α| = ‖w.val.embedding α‖ := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal w.property,
        ← InfinitePlace.norm_embedding_eq]
    rw [hnorm]
    exact (NumberField.norm_embedding_le_house α w.val.embedding).trans hhouse
  · have hnorm : ‖(mixedEmbedding K α).2 w‖ ≤ R := by
      rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
      exact (NumberField.norm_embedding_le_house α w.val.embedding).trans hhouse
    constructor
    · change |(R⁻¹ • (mixedEmbedding K α).2 w).re| ≤ 1
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hR, mul_one]
      exact (Complex.abs_re_le_norm _).trans hnorm
    · change |(R⁻¹ • (mixedEmbedding K α).2 w).im| ≤ 1
      rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, abs_mul, abs_of_nonneg hinv, inv_mul_le_iff₀ hR, mul_one]
      exact (Complex.abs_im_le_norm _).trans hnorm

private lemma exists_ncard_house_le_bound :
    ∃ C > (0 : ℝ), ∀ R : ℝ, 1 ≤ R →
      (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ) ≤ C * R ^ finrank ℚ K := by
  obtain ⟨A, hA0, hlat⟩ := TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le
    (μ := (MeasureTheory.volume : Measure (mixedEmbedding.mixedSpace K)))
    (L := mixedEmbedding.integerLattice K)
    (isBounded_mixedUnitBox K) (isLipschitzParametrizable_frontier_mixedUnitBox K)
  let V : ℝ := MeasureTheory.volume.real (mixedUnitBox K) /
    ZLattice.covolume (mixedEmbedding.integerLattice K) MeasureTheory.volume
  have hV0 : 0 ≤ V := div_nonneg ENNReal.toReal_nonneg
    (ZLattice.covolume_pos (mixedEmbedding.integerLattice K) MeasureTheory.volume).le
  refine ⟨V + A + 1, by linarith, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  let T : Set (mixedEmbedding.mixedSpace K) :=
    (R • mixedUnitBox K) ∩ (mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K))
  have hTfin : T.Finite := by
    have : DiscreteTopology (mixedEmbedding.integerLattice K).toAddSubgroup :=
      inferInstanceAs (DiscreteTopology (mixedEmbedding.integerLattice K))
    exact (mixedEmbedding.integerLattice K).toAddSubgroup.finite_inter
      ((isBounded_mixedUnitBox K).smul₀ R)
  have hmaps : Set.MapsTo (fun β : 𝓞 K ↦ mixedEmbedding K (β : K))
      {β : 𝓞 K | NumberField.house (β : K) ≤ R} T := fun β hβ ↦
    ⟨mixedEmbedding_mem_smul_mixedUnitBox_of_house_le K hRpos hβ, ⟨β, rfl⟩⟩
  have hinj : Function.Injective (fun β : 𝓞 K ↦ mixedEmbedding K (β : K)) :=
    (mixedEmbedding_injective K).comp RingOfIntegers.coe_injective
  have hcard_le : ({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard ≤ T.ncard := by
    calc ({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard
        = ((fun β : 𝓞 K ↦ mixedEmbedding K (β : K)) ''
            {β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ T.ncard := Set.ncard_le_ncard hmaps.image_subset hTfin
  have hkey := (abs_le.mp (hlat 0 R hR)).2
  simp only [zero_vadd, mixedEmbedding.finrank] at hkey
  have hpow : R ^ (finrank ℚ K - 1) ≤ R ^ finrank ℚ K :=
    pow_le_pow_right₀ hR (Nat.sub_le (finrank ℚ K) 1)
  have hRpow : 0 ≤ R ^ finrank ℚ K := pow_nonneg hRpos.le _
  calc (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ)
      ≤ (T.ncard : ℝ) := by exact_mod_cast hcard_le
    _ ≤ V * R ^ finrank ℚ K + A * R ^ (finrank ℚ K - 1) := by linarith
    _ ≤ V * R ^ finrank ℚ K + A * R ^ finrank ℚ K := by gcongr
    _ ≤ (V + A + 1) * R ^ finrank ℚ K := by nlinarith

private lemma abs_norm_le_mulHeight₁ (α : K) :
    |(Algebra.norm ℚ α : ℝ)| ≤ Height.mulHeight₁ α := by
  have h := NumberField.prod_apply_le_mulHeight₁ (Finset.univ : Finset (InfinitePlace K)) ∅ α
  simp only [Finset.prod_empty, mul_one, InfinitePlace.prod_eq_abs_norm] at h
  exact_mod_cast h

/-- **Uniform upper bound for algebraic integers of bounded height.** For every number field `K`
with Dirichlet unit rank `r = Units.rank K`, there exists `C > 0` such that for all `B ≥ 1`,
`#{α ∈ 𝓞 K | H_K(α) ≤ B} ≤ C * B * (max 1 (log B)) ^ r`. -/
theorem exists_ncard_mulHeight₁_le_bound :
    ∃ C > (0 : ℝ), ∀ B : ℝ, 1 ≤ B →
      (({α : 𝓞 K | Height.mulHeight₁ (α : K) ≤ B}).ncard : ℝ) ≤
        C * B * (max 1 (Real.log B)) ^ Units.rank K := by
  let d : ℕ := finrank ℚ K
  have hd_pos : 0 < d := finrank_pos
  let c₁ : ℝ := Units.rank K *
    ∑ j : Fin (Units.rank K), ‖logEmbedding K (Additive.ofMul (Units.fundSystem K j))‖
  have hc₁ : 0 ≤ c₁ := by positivity
  let M : ℝ := Real.exp c₁
  have hM1 : 1 ≤ M := Real.one_le_exp hc₁
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  obtain ⟨C₁, hC₁, hhouse_cnt⟩ := exists_ncard_house_le_bound K
  obtain ⟨C₂, hC₂, hunit_cnt⟩ := Units.exists_ncard_mulHeight₁_le_bound K
  let Klog : ℝ := (d : ℝ) * c₁ + 2
  have hKlog : 1 ≤ Klog := by
    have : 0 ≤ (d : ℝ) * c₁ := by positivity
    linarith
  let C : ℝ := C₁ * M ^ d * (C₂ * Klog ^ Units.rank K) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun B hB ↦ ?_⟩
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  let S : Set (𝓞 K) := {α : 𝓞 K | Height.mulHeight₁ (α : K) ≤ B}
  let S_nz : Set (𝓞 K) := {α ∈ S | α ≠ 0}
  let R : ℝ := M * B ^ (1 / (d : ℝ))
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_rpow hB (by positivity))
  let S_bal : Set (𝓞 K) := {β : 𝓞 K | NumberField.house (β : K) ≤ R}
  let B' : ℝ := M ^ d * B ^ 2
  have hB'1 : 1 ≤ B' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ hB)
  let S_unit : Set (𝓞 K)ˣ := {u : (𝓞 K)ˣ | Height.mulHeight₁ (u : K) ≤ B'}
  have hbal_fin : S_bal.Finite := by
    refine ((Embeddings.finite_of_norm_le K ℂ R).preimage
      (RingOfIntegers.coe_injective (K := K)).injOn).subset fun β hβ ↦
        ⟨β.isIntegral_coe, fun φ ↦ (NumberField.norm_embedding_le_house (β : K) φ).trans hβ⟩
  have hunit_fin : S_unit.Finite := Units.finite_mulHeight₁_le B'
  -- Every nonzero `α ∈ S` factors as `u * β` with `u ∈ S_unit` and `β ∈ S_bal`.
  have hcov_nz : S_nz ⊆ (fun p : (𝓞 K)ˣ × 𝓞 K ↦ (p.1 : 𝓞 K) * p.2) '' (S_unit ×ˢ S_bal) := by
    rintro α ⟨hαH, hα0⟩
    have hαK0 : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα0
    obtain ⟨n, hn⟩ := TauCeti.NumberField.Units.exists_forall_norm_embedding_prod_zpow_mul_mem_Icc
      (Units.isMaxRank_fundSystem K) hαK0
    let ε : (𝓞 K)ˣ := ∏ j, Units.fundSystem K j ^ n j
    let β : 𝓞 K := (ε : 𝓞 K) * α
    have hβ_house : NumberField.house (β : K) ≤ R := by
      have hNle : |(Algebra.norm ℚ (α : K) : ℝ)| ≤ B := (abs_norm_le_mulHeight₁ K (α : K)).trans hαH
      have hNrpow : |(Algebra.norm ℚ (α : K) : ℝ)| ^ (1 / (d : ℝ)) ≤ B ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg _) hNle (by positivity)
      obtain ⟨φ, -, hφeq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun φ : K →+* ℂ ↦ ‖φ (β : K)‖₊)
      rw [NumberField.house_eq_sup', hφeq, coe_nnNorm]
      have hφ : ‖φ (β : K)‖ ≤ M * |(Algebra.norm ℚ (α : K) : ℝ)| ^ (1 / (d : ℝ)) := by
        simpa [β, ε, M, c₁, d, RingOfIntegers.coe_eq_algebraMap, map_mul] using (hn φ).2
      exact hφ.trans (mul_le_mul_of_nonneg_left hNrpow hMpos.le)
    have hβH : Height.mulHeight₁ (β : K) ≤ M ^ d * B := by
      have hlogβ : Height.logHeight₁ (β : K) ≤ (d : ℝ) * Real.log R := by
        have h1 : Real.posLog (NumberField.house (β : K)) ≤ Real.posLog R :=
          Real.posLog_le_posLog (by linarith [NumberField.house_nonneg (β : K)]) hβ_house
        have hRlog : Real.posLog R = Real.log R :=
          Real.posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hR1)]; exact hR1)
        exact (NumberField.logHeight₁_le_finrank_mul_posLog_house β.isIntegral_coe).trans
          (mul_le_mul_of_nonneg_left (h1.trans_eq hRlog) (Nat.cast_nonneg d))
      have hRpow : R ^ d = M ^ d * B := by
        rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hBpos.le hd_pos.ne']
      rw [← Real.log_pow, hRpow, Height.logHeight₁_eq_log_mulHeight₁,
        Real.log_le_log_iff (Height.mulHeight₁_pos _) (by positivity)] at hlogβ
      exact hlogβ
    have huH : Height.mulHeight₁ ((ε⁻¹ : (𝓞 K)ˣ) : K) ≤ B' := by
      have hβK : (β : K) = ((ε : (𝓞 K)ˣ) : K) * (α : K) := by
        simp [β, RingOfIntegers.coe_eq_algebraMap]
      have hεinv : ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : (𝓞 K)ˣ) : K) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have heq : ((ε⁻¹ : (𝓞 K)ˣ) : K) = (α : K) * (β : K)⁻¹ := by
        have hβK0 : (β : K) ≠ 0 := by rw [hβK]; exact mul_ne_zero (Units.coe_ne_zero ε) hαK0
        apply mul_right_cancel₀ hβK0
        rw [mul_assoc, inv_mul_cancel₀ hβK0, mul_one, hβK, ← mul_assoc, hεinv, one_mul]
      rw [heq]
      calc Height.mulHeight₁ ((α : K) * (β : K)⁻¹)
          ≤ Height.mulHeight₁ (α : K) * Height.mulHeight₁ ((β : K)⁻¹) :=
            Height.mulHeight₁_mul_le _ _
        _ = Height.mulHeight₁ (α : K) * Height.mulHeight₁ (β : K) := by rw [Height.mulHeight₁_inv]
        _ ≤ B * (M ^ d * B) := mul_le_mul hαH hβH (Height.mulHeight₁_nonneg _) hBpos.le
        _ = B' := by ring
    exact ⟨(ε⁻¹, β), ⟨huH, hβ_house⟩, by simp [β]⟩
  have hS_sub : S ⊆ insert 0 S_nz := fun α hα ↦ by
    by_cases h0 : α = 0 <;> simp [S_nz, hα, h0]
  have hSnz_fin : S_nz.Finite := (finite_mulHeight₁_le K B).subset fun _ h ↦ h.1
  have hS_card : (S.ncard : ℝ) ≤ (S_nz.ncard : ℝ) + 1 := by
    exact_mod_cast (Set.ncard_le_ncard hS_sub (hSnz_fin.insert 0)).trans (Set.ncard_insert_le 0 _)
  have hSnz_card : (S_nz.ncard : ℝ) ≤ (S_unit.ncard : ℝ) * (S_bal.ncard : ℝ) := by
    have h1 := (Set.ncard_le_ncard hcov_nz ((hunit_fin.prod hbal_fin).image _)).trans
      (Set.ncard_image_le (hunit_fin.prod hbal_fin))
    rw [Set.ncard_prod] at h1; exact_mod_cast h1
  have hbal_card : (S_bal.ncard : ℝ) ≤ C₁ * M ^ d * B := by
    have hRpow : R ^ d = M ^ d * B := by
      rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hBpos.le hd_pos.ne']
    simpa [S_bal, d, hRpow, mul_assoc] using hhouse_cnt R hR1
  have hlogB'_le : max 1 (Real.log B') ≤ Klog * max 1 (Real.log B) := by
    have hlogB' : Real.log B' = (d : ℝ) * c₁ + 2 * Real.log B := by
      simp only [B', M]
      rw [Real.log_mul (pow_ne_zero d (Real.exp_pos c₁).ne') (pow_ne_zero 2 hBpos.ne'),
        Real.log_pow, Real.log_exp, Real.log_pow]
      ring
    have hmax1 : 1 ≤ max 1 (Real.log B) := le_max_left 1 _
    have hmax2 : Real.log B ≤ max 1 (Real.log B) := le_max_right 1 _
    refine max_le (one_le_mul_of_one_le_of_one_le hKlog hmax1) ?_
    have hdc : (d : ℝ) * c₁ ≤ (d : ℝ) * c₁ * max 1 (Real.log B) :=
      le_mul_of_one_le_right (by positivity) hmax1
    linarith [hlogB']
  have hunit_card : (S_unit.ncard : ℝ) ≤ C₂ * Klog ^ Units.rank K *
      (max 1 (Real.log B)) ^ Units.rank K := by
    calc (S_unit.ncard : ℝ)
        ≤ C₂ * (max 1 (Real.log B')) ^ Units.rank K := hunit_cnt B' hB'1
      _ ≤ C₂ * (Klog * max 1 (Real.log B)) ^ Units.rank K := by gcongr
      _ = C₂ * Klog ^ Units.rank K * (max 1 (Real.log B)) ^ Units.rank K := by
          rw [mul_pow, mul_assoc]
  have hBmax : 1 ≤ B * (max 1 (Real.log B)) ^ Units.rank K :=
    one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (le_max_left 1 _))
  calc (S.ncard : ℝ)
      ≤ (S_nz.ncard : ℝ) + 1 := hS_card
    _ ≤ (S_unit.ncard : ℝ) * (S_bal.ncard : ℝ) + 1 := by linarith
    _ ≤ (C₂ * Klog ^ Units.rank K * (max 1 (Real.log B)) ^ Units.rank K) *
          (C₁ * M ^ d * B) + 1 := by gcongr
    _ ≤ C * B * (max 1 (Real.log B)) ^ Units.rank K := by simp only [C]; nlinarith

end RingOfIntegersHeightCount

end NumberField.RingOfIntegers

/-! ### Concrete witnesses over `ℚ` -/

namespace NumberField.Units

/-- Over `ℚ`, the unit-height counting constant equals `2` (matching `|μ(ℚ)| = 2`,
`vol(unitHeightBody ℚ) = 1`, and `regulator ℚ = 1`). -/
theorem unitHeightCountConst_rat : unitHeightCountConst ℚ = 2 := by
  have hrank : rank ℚ = 0 := rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ)
  have hempty : IsEmpty {w : InfinitePlace ℚ // w ≠ w₀} := by
    rw [← Fintype.card_eq_zero_iff, ← Fintype.card_congr (equivFinRank ℚ), Fintype.card_fin, hrank]
  have hbody : unitHeightBody ℚ = Set.univ := by ext y; simp [unitHeightBody]
  have htors : torsionOrder ℚ = 2 :=
    torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)
  rw [unitHeightCountConst_eq_div_regulator, htors, hbody, measureReal_def, regulator_rat_eq_one]
  have hvol_any : ∀ (inst : Fintype {w : InfinitePlace ℚ // w ≠ w₀}),
      (@MeasureTheory.volume (dirichletUnitTheorem.logSpace ℚ)
        (@MeasureTheory.MeasureSpace.pi _ inst (fun _ ↦ ℝ) _)) Set.univ = 1 := fun inst ↦ by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
    exact Finset.prod_eq_one (fun w _ ↦ hempty.elim w)
  rw [hvol_any _]
  simp

/-- Over `ℚ`, for every `B ≥ 1`, there are exactly `2` units (`±1`) of height at most `B`. -/
theorem ncard_mulHeight₁_le_rat {B : ℝ} (hB : 1 ≤ B) :
    ({u : (𝓞 ℚ)ˣ | Height.mulHeight₁ (u : ℚ) ≤ B}).ncard = 2 := by
  have htop : torsion ℚ = ⊤ :=
    TauCeti.NumberField.Units.torsion_eq_top_iff_rank_eq_zero.mpr
      (rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ))
  have hall : {u : (𝓞 ℚ)ˣ | Height.mulHeight₁ (u : ℚ) ≤ B} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hH1 := (NumberField.Units.mulHeight₁_eq_one_iff u).mpr (htop.symm ▸ Subgroup.mem_top u)
    linarith
  have htors : torsionOrder ℚ = 2 :=
    torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)
  rw [hall, Set.ncard_univ, show Nat.card (𝓞 ℚ)ˣ = Nat.card (torsion ℚ) from by
    rw [htop]; exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm]
  exact htors

end NumberField.Units

namespace NumberField.RingOfIntegers

/-- Over `ℚ`, there are exactly `3` algebraic integers (`-1, 0, 1`) of multiplicative height at
most `1`. -/
theorem ncard_mulHeight₁_le_rat_one :
    ({α : 𝓞 ℚ | Height.mulHeight₁ (α : ℚ) ≤ 1}).ncard = 3 := by
  have himg : (Rat.ringOfIntegersEquiv : 𝓞 ℚ → ℤ) ''
      {α : 𝓞 ℚ | Height.mulHeight₁ (α : ℚ) ≤ 1} = ({-1, 0, 1} : Set ℤ) := by
    ext n
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hcoe : (α : ℚ) = (Rat.ringOfIntegersEquiv α : ℤ) := by
        have h := Rat.ringOfIntegersEquiv_symm_apply_coe (Rat.ringOfIntegersEquiv α)
        rwa [RingEquiv.symm_apply_apply] at h
      rw [Set.mem_ofPred_eq, hcoe, Rat.mulHeight₁_eq_max] at hα
      simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_max] at hα
      have habs : (Rat.ringOfIntegersEquiv α).natAbs ≤ 1 := by
        exact_mod_cast (le_max_left _ _).trans hα
      have hcases : Rat.ringOfIntegersEquiv α = -1 ∨ Rat.ringOfIntegersEquiv α = 0 ∨
          Rat.ringOfIntegersEquiv α = 1 := by omega
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hcases
    · intro hn
      refine ⟨Rat.ringOfIntegersEquiv.symm n, ?_, by simp⟩
      rw [Set.mem_ofPred_eq, Rat.ringOfIntegersEquiv_symm_apply_coe, Rat.mulHeight₁_eq_max]
      simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_max]
      rcases hn with rfl | rfl | rfl <;> norm_num
  rw [← Set.ncard_image_of_injective _ Rat.ringOfIntegersEquiv.injective, himg,
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

end NumberField.RingOfIntegers
