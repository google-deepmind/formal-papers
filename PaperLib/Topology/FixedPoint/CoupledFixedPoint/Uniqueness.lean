module

public import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Existence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniqueness, Global Picard Convergence, and Diagonal Equality of Coupled Fixed Points

Building on `PaperLib.Topology.FixedPoint.CoupledFixedPoint.Existence`, this module establishes
uniqueness, global Picard convergence, and diagonal equality (`x̄ = ȳ`, `F(x̄, x̄) = x̄`) for mixed
monotone symmetric coupled contractions, proved under standard Lean axioms:

1. **Product comparability equivalence and uniqueness**:
   `PaperLib.CoupledMixedMonotone.HasCoupledCommonBound`,
   `PaperLib.CoupledMixedMonotone.HasCoupledCommonComparable`,
   `PaperLib.CoupledMixedMonotone.hasCoupledCommonBound_iff_hasCoupledCommonComparable`,
   `PaperLib.CoupledMixedMonotone.existsUnique_coupledFixedPoint_of_continuous`, and
   `PaperLib.CoupledMixedMonotone.existsUnique_coupledFixedPoint_of_orderRegular`.
2. **Diagonal equality under single-space bounds and comparable initial coordinates**:
   `PaperLib.CoupledMixedMonotone.HasPairOrderBound`,
   `PaperLib.CoupledMixedMonotone.coupledFixedPoint_fst_eq_snd_of_pairBound`,
   `PaperLib.CoupledMixedMonotone.coupledFixedPoint_eq_of_pairBound`,
   `PaperLib.CoupledMixedMonotone.existsUnique_diagonal_fixedPoint_of_continuous_pairBound`,
   `PaperLib.CoupledMixedMonotone.existsUnique_diagonal_fixedPoint_of_orderRegular_pairBound`, and
   `PaperLib.CoupledMixedMonotone.coupledIter_limit_fst_eq_snd_of_comparable`.

## Main definitions

- `PaperLib.CoupledMixedMonotone.HasCoupledCommonBound`,
  `PaperLib.CoupledMixedMonotone.HasCoupledCommonComparable`,
  `PaperLib.CoupledMixedMonotone.HasPairOrderBound`.

## Main results

- `PaperLib.CoupledMixedMonotone.hasCoupledCommonBound_iff_hasCoupledCommonComparable`,
  `PaperLib.CoupledMixedMonotone.coupledFixedPoint_eq_of_commonComparable`,
  `PaperLib.CoupledMixedMonotone.tendsto_coupledIter_of_commonComparable`,
  `PaperLib.CoupledMixedMonotone.existsUnique_coupledFixedPoint_of_continuous`,
  `PaperLib.CoupledMixedMonotone.existsUnique_coupledFixedPoint_of_orderRegular`.
- `PaperLib.CoupledMixedMonotone.coupledFixedPoint_fst_eq_snd_of_pairBound`,
  `PaperLib.CoupledMixedMonotone.coupledFixedPoint_eq_of_pairBound`,
  `PaperLib.CoupledMixedMonotone.existsUnique_diagonal_fixedPoint_of_continuous_pairBound`,
  `PaperLib.CoupledMixedMonotone.existsUnique_diagonal_fixedPoint_of_orderRegular_pairBound`.
- `PaperLib.CoupledMixedMonotone.coupledIter_limit_fst_eq_snd_of_comparable`,
  `PaperLib.CoupledMixedMonotone.exists_diagonal_fixedPoint_of_continuous_comparable_init`,
  `PaperLib.CoupledMixedMonotone.exists_diagonal_fixedPoint_of_orderRegular_comparable_init`,
  `PaperLib.CoupledMixedMonotone.exists_off_diagonal_coupledFixedPoint_under_comparable_init`.

## References

- T. Gnana Bhaskar and V. Lakshmikantham, *Fixed point theorems in partially ordered metric spaces
  and applications*, Nonlinear Anal. **65** (2006), 1379–1393,
  `doi:10.1016/j.na.2005.10.017`.
- V. Lakshmikantham and L. Ćirić, *Coupled fixed point theorems for nonlinear contractions in
  partially ordered metric spaces*, Nonlinear Anal. **70** (2009), 4341–4349,
  `doi:10.1016/j.na.2008.09.020`.
- B. Samet, *Coupled fixed point theorems for a generalized Meir–Keeler contraction in partially
  ordered metric spaces*, Nonlinear Anal. **72** (2010), 4508–4517,
  `doi:10.1016/j.na.2010.02.026`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, 2003, `doi:10.1007/978-0-387-21593-8`.

## Tags

coupled fixed point, uniqueness, global convergence, diagonal fixed point
-/

public section

open Filter Topology

namespace PaperLib.CoupledMixedMonotone

section CoupledProductComparability

/-- Product-space common-bound property: every pair of elements in `X × X` has either a common
`IsCoupledLe`-lower bound or a common `IsCoupledLe`-upper bound. -/
@[expose] def HasCoupledCommonBound (X : Type*) [LE X] : Prop :=
  ∀ p q : X × X, ∃ z : X × X,
    (IsCoupledLe z p ∧ IsCoupledLe z q) ∨ (IsCoupledLe p z ∧ IsCoupledLe q z)

/-- Unfolding equivalence for `HasCoupledCommonBound`. -/
theorem hasCoupledCommonBound_iff {X : Type*} [LE X] :
    HasCoupledCommonBound X ↔
      ∀ p q : X × X, ∃ z : X × X,
        (IsCoupledLe z p ∧ IsCoupledLe z q) ∨ (IsCoupledLe p z ∧ IsCoupledLe q z) :=
  Iff.rfl

/-- Product-space common-comparability property: for every `p, q ∈ X × X`, there exists `z ∈ X × X`
that is `IsCoupledLe`-comparable to both `p` and `q`. -/
@[expose] def HasCoupledCommonComparable (X : Type*) [LE X] : Prop :=
  ∀ p q : X × X, ∃ z : X × X,
    (IsCoupledLe z p ∨ IsCoupledLe p z) ∧ (IsCoupledLe z q ∨ IsCoupledLe q z)

/-- Unfolding equivalence for `HasCoupledCommonComparable`. -/
theorem hasCoupledCommonComparable_iff {X : Type*} [LE X] :
    HasCoupledCommonComparable X ↔
      ∀ p q : X × X, ∃ z : X × X,
        (IsCoupledLe z p ∨ IsCoupledLe p z) ∧ (IsCoupledLe z q ∨ IsCoupledLe q z) :=
  Iff.rfl

/-- On any preorder `X`, having an `IsCoupledLe` upper or lower bound for every pair in `X × X` is
equivalent to having a jointly `IsCoupledLe`-comparable element for every pair in `X × X`. -/
theorem hasCoupledCommonBound_iff_hasCoupledCommonComparable {X : Type*} [Preorder X] :
    HasCoupledCommonBound X ↔ HasCoupledCommonComparable X := by
  constructor
  · intro h p q
    rcases h p q with ⟨z, ⟨hzp, hzq⟩ | ⟨hpz, hqz⟩⟩
    · exact ⟨z, Or.inl hzp, Or.inl hzq⟩
    · exact ⟨z, Or.inr hpz, Or.inr hqz⟩
  · intro h p q
    rcases h p q with ⟨z, hzp | hpz, hzq | hqz⟩
    · exact ⟨z, Or.inl ⟨hzp, hzq⟩⟩
    · exact ⟨q, Or.inl ⟨hqz.trans hzp, IsCoupledLe.refl q⟩⟩
    · exact ⟨p, Or.inl ⟨IsCoupledLe.refl p, hpz.trans hzq⟩⟩
    · exact ⟨z, Or.inr ⟨hpz, hqz⟩⟩

/-- If every pair in `X` has both a lower bound and an upper bound, then `X` satisfies
`HasCoupledCommonBound X` (and hence `HasCoupledCommonComparable X`). -/
theorem hasCoupledCommonBound_of_upper_and_lower {X : Type*} [LE X]
    (hlow : ∀ x y : X, ∃ l : X, l ≤ x ∧ l ≤ y)
    (hup : ∀ x y : X, ∃ u : X, x ≤ u ∧ y ≤ u) :
    HasCoupledCommonBound X := by
  intro p q
  rcases hlow p.1 q.1 with ⟨l, hl1, hl2⟩
  rcases hup p.2 q.2 with ⟨u, hu1, hu2⟩
  exact ⟨(l, u), Or.inl ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩⟩

end CoupledProductComparability

section UniquenessAndGlobalConvergence

/-- **Uniqueness of Coupled Fixed Points under `HasCoupledCommonComparable`**: any two coupled fixed
points of a mixed monotone symmetric coupled contraction (`0 ≤ k < 1`) are equal whenever every pair
in `X × X` admits a jointly `IsCoupledLe`-comparable element. -/
theorem coupledFixedPoint_eq_of_commonComparable {X : Type*} [MetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hcomp : HasCoupledCommonComparable X)
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {p q : X × X} (hp : IsCoupledFixedPoint F p) (hq : IsCoupledFixedPoint F q) :
    p = q := by
  rw [← coupledAvgDist_eq_zero_iff]
  rcases hcomp p q with ⟨z, hzp, hzq⟩
  have hbd : ∀ n, coupledAvgDist p q ≤ k ^ n * (coupledAvgDist p z + coupledAvgDist z q) := by
    intro n
    calc coupledAvgDist p q
      _ = coupledAvgDist (coupledIter F p n) (coupledIter F q n) := by
        rw [coupledIter_of_isCoupledFixedPoint hp n, coupledIter_of_isCoupledFixedPoint hq n]
      _ ≤ coupledAvgDist (coupledIter F p n) (coupledIter F z n) +
          coupledAvgDist (coupledIter F z n) (coupledIter F q n) :=
        coupledAvgDist_triangle _ _ _
      _ ≤ k ^ n * coupledAvgDist p z + k ^ n * coupledAvgDist z q := by
        refine add_le_add ?_ ?_
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hzp.symm n
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hzq n
      _ = k ^ n * (coupledAvgDist p z + coupledAvgDist z q) := by ring
  have hzero : Tendsto (fun n ↦ k ^ n * (coupledAvgDist p z + coupledAvgDist z q))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const _
  have hle0 : coupledAvgDist p q ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hbd n⟩)
  exact le_antisymm hle0 (coupledAvgDist_nonneg p q)

/-- Global Picard convergence from every initial pair `w ∈ X × X` to a coupled fixed point `z̄`
under `HasCoupledCommonComparable X`. -/
theorem tendsto_coupledIter_of_commonComparable {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hcomp : HasCoupledCommonComparable X)
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {zbar : X × X} (hzbar : IsCoupledFixedPoint F zbar) (w : X × X) :
    Tendsto (coupledIter F w) atTop (𝓝 zbar) := by
  rw [tendsto_iff_coupledAvgDist_tendsto_zero]
  rcases hcomp w zbar with ⟨z, hzw, hzzbar⟩
  have hbd : ∀ n, coupledAvgDist (coupledIter F w n) zbar ≤
      k ^ n * (coupledAvgDist w z + coupledAvgDist z zbar) := by
    intro n
    calc coupledAvgDist (coupledIter F w n) zbar
      _ = coupledAvgDist (coupledIter F w n) (coupledIter F zbar n) := by
        rw [coupledIter_of_isCoupledFixedPoint hzbar n]
      _ ≤ coupledAvgDist (coupledIter F w n) (coupledIter F z n) +
          coupledAvgDist (coupledIter F z n) (coupledIter F zbar n) :=
        coupledAvgDist_triangle _ _ _
      _ ≤ k ^ n * coupledAvgDist w z + k ^ n * coupledAvgDist z zbar := by
        refine add_le_add ?_ ?_
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hzw.symm n
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hzzbar n
      _ = k ^ n * (coupledAvgDist w z + coupledAvgDist z zbar) := by ring
  have hzero : Tendsto (fun n ↦ k ^ n * (coupledAvgDist w z + coupledAvgDist z zbar))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const _
  exact squeeze_zero (fun n ↦ coupledAvgDist_nonneg (coupledIter F w n) zbar) hbd hzero

/-- **Unique Coupled Fixed Point and Global Convergence (Continuous Version)**: under
`Continuous F`, `IsMixedMonotone F`, `IsSymmetricCoupledContraction k F` (`0 ≤ k < 1`),
`IsCoordComparableSeeded F z₀`, and `HasCoupledCommonComparable X`, `F` admits a unique coupled
fixed point `z̄`, and `coupledIter F w → z̄` for every `w ∈ X × X`. -/
theorem existsUnique_coupledFixedPoint_of_continuous {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {k : ℝ} {F : X × X → X}
    (hcomp : HasCoupledCommonComparable X) (hcont : Continuous F) (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoordComparableSeeded F z₀) :
    ∃ zbar : X × X, IsCoupledFixedPoint F zbar ∧
      (∀ q : X × X, IsCoupledFixedPoint F q → q = zbar) ∧
      ∀ w : X × X, Tendsto (coupledIter F w) atTop (𝓝 zbar) := by
  rcases exists_coupledFixedPoint_of_continuous_coordComparable hcont hmono hk0 hk1 hcontr hz₀ with
    ⟨zbar, hfp, _, _⟩
  refine ⟨zbar, hfp, ?_, tendsto_coupledIter_of_commonComparable hcomp hmono hk0 hk1 hcontr hfp⟩
  intro q hq
  exact coupledFixedPoint_eq_of_commonComparable hcomp hmono hk0 hk1 hcontr hq hfp

/-- **Unique Coupled Fixed Point and Global Convergence (Order-Regular Version)**: under
`IsCoupledOrderRegular X`, `IsMixedMonotone F`, `IsSymmetricCoupledContraction k F` (`0 ≤ k < 1`),
`IsCoupledSeeded F z₀`, and `HasCoupledCommonComparable X`, `F` admits a unique coupled fixed point
`z̄`, and `coupledIter F w → z̄` for every `w ∈ X × X`. -/
theorem existsUnique_coupledFixedPoint_of_orderRegular {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] (hreg : IsCoupledOrderRegular X)
    (hcomp : HasCoupledCommonComparable X) {k : ℝ} {F : X × X → X}
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) :
    ∃ zbar : X × X, IsCoupledFixedPoint F zbar ∧
      (∀ q : X × X, IsCoupledFixedPoint F q → q = zbar) ∧
      ∀ w : X × X, Tendsto (coupledIter F w) atTop (𝓝 zbar) := by
  rcases exists_coupledFixedPoint_of_orderRegular hreg hmono hk0 hk1 hcontr hz₀ with
    ⟨zbar, hfp, _, _, _⟩
  refine ⟨zbar, hfp, ?_, tendsto_coupledIter_of_commonComparable hcomp hmono hk0 hk1 hcontr hfp⟩
  intro q hq
  exact coupledFixedPoint_eq_of_commonComparable hcomp hmono hk0 hk1 hcontr hq hfp

end UniquenessAndGlobalConvergence

section DiagonalEqualityUnderPairBounds

/-- Single-space pair-bound property: every pair `x, y ∈ X` admits either a common upper bound or a
common lower bound in `X`. -/
@[expose] def HasPairOrderBound (X : Type*) [LE X] : Prop :=
  ∀ x y : X, ∃ z : X, (x ≤ z ∧ y ≤ z) ∨ (z ≤ x ∧ z ≤ y)

/-- Unfolding equivalence for `HasPairOrderBound`. -/
theorem hasPairOrderBound_iff {X : Type*} [LE X] :
    HasPairOrderBound X ↔ ∀ x y : X, ∃ z : X, (x ≤ z ∧ y ≤ z) ∨ (z ≤ x ∧ z ≤ y) :=
  Iff.rfl

/-- **Equality of Coupled Fixed-Point Coordinates under `HasPairOrderBound`**: if every pair in `X`
has an upper bound or a lower bound in `X`, then every coupled fixed point `p = (x̄, ȳ)` of a mixed
monotone symmetric coupled contraction (`0 ≤ k < 1`) satisfies `p.1 = p.2` and `F (p.1, p.1) = p.1`.
-/
theorem coupledFixedPoint_fst_eq_snd_of_pairBound {X : Type*} [MetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hbound : HasPairOrderBound X)
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {p : X × X} (hp : IsCoupledFixedPoint F p) :
    p.1 = p.2 ∧ F (p.1, p.1) = p.1 := by
  rcases p with ⟨xbar, ybar⟩
  have hxy : xbar = ybar := by
    rw [← dist_eq_zero]
    rcases hbound xbar ybar with ⟨z, hxyz⟩
    let p₁ : X × X := (xbar, z)
    let p₂ : X × X := (z, xbar)
    have hc1 : IsCoupledLe (xbar, ybar) p₁ ∨ IsCoupledLe p₁ (xbar, ybar) := by
      rcases hxyz with ⟨_, hyz⟩ | ⟨_, hzy⟩
      · exact Or.inr ⟨le_rfl, hyz⟩
      · exact Or.inl ⟨le_rfl, hzy⟩
    have hc2 : IsCoupledLe p₁ p₂ ∨ IsCoupledLe p₂ p₁ := by
      rcases hxyz with ⟨hxz, _⟩ | ⟨hzx, _⟩
      · exact Or.inl ⟨hxz, hxz⟩
      · exact Or.inr ⟨hzx, hzx⟩
    have hc3 : IsCoupledLe p₂ (ybar, xbar) ∨ IsCoupledLe (ybar, xbar) p₂ := by
      rcases hxyz with ⟨_, hyz⟩ | ⟨_, hzy⟩
      · exact Or.inr ⟨hyz, le_rfl⟩
      · exact Or.inl ⟨hzy, le_rfl⟩
    have hbd : ∀ n, dist xbar ybar ≤
        k ^ n * (coupledAvgDist (xbar, ybar) p₁ + coupledAvgDist p₁ p₂ +
          coupledAvgDist p₂ (ybar, xbar)) := by
      intro n
      have hself : dist xbar ybar = coupledAvgDist (xbar, ybar) (ybar, xbar) := by
        simp [coupledAvgDist_apply, dist_comm]
      rw [hself]
      calc coupledAvgDist (xbar, ybar) (ybar, xbar)
        _ = coupledAvgDist (coupledIter F (xbar, ybar) n) (coupledIter F (ybar, xbar) n) := by
          have hpswap : IsCoupledFixedPoint F (ybar, xbar) := hp.swap
          rw [coupledIter_of_isCoupledFixedPoint hp n,
            coupledIter_of_isCoupledFixedPoint hpswap n]
        _ ≤ coupledAvgDist (coupledIter F (xbar, ybar) n) (coupledIter F p₁ n) +
            coupledAvgDist (coupledIter F p₁ n) (coupledIter F p₂ n) +
            coupledAvgDist (coupledIter F p₂ n) (coupledIter F (ybar, xbar) n) := by
          linarith [coupledAvgDist_triangle (coupledIter F (xbar, ybar) n) (coupledIter F p₁ n)
              (coupledIter F (ybar, xbar) n),
            coupledAvgDist_triangle (coupledIter F p₁ n) (coupledIter F p₂ n)
              (coupledIter F (ybar, xbar) n)]
        _ ≤ k ^ n * coupledAvgDist (xbar, ybar) p₁ + k ^ n * coupledAvgDist p₁ p₂ +
            k ^ n * coupledAvgDist p₂ (ybar, xbar) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hc1 n
          · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hc2 n
          · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hc3 n
        _ = k ^ n * (coupledAvgDist (xbar, ybar) p₁ + coupledAvgDist p₁ p₂ +
            coupledAvgDist p₂ (ybar, xbar)) := by ring
    have hzero : Tendsto (fun n ↦ k ^ n * (coupledAvgDist (xbar, ybar) p₁ + coupledAvgDist p₁ p₂ +
        coupledAvgDist p₂ (ybar, xbar))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const _
    have hle0 : dist xbar ybar ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hzero
        (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hbd n⟩)
    exact le_antisymm hle0 dist_nonneg
  refine ⟨hxy, ?_⟩
  dsimp only
  have h1 : F (xbar, ybar) = xbar := hp.1
  rwa [← hxy] at h1

/-- Under `HasPairOrderBound X`, any two coupled fixed points of a mixed monotone symmetric coupled
contraction (`0 ≤ k < 1`) are equal, even without assuming simultaneous upper and lower bounds in
`X`. -/
theorem coupledFixedPoint_eq_of_pairBound {X : Type*} [MetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hbound : HasPairOrderBound X)
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {p q : X × X} (hp : IsCoupledFixedPoint F p) (hq : IsCoupledFixedPoint F q) :
    p = q := by
  have hp_diag := (coupledFixedPoint_fst_eq_snd_of_pairBound hbound hmono hk0 hk1 hcontr hp).1
  have hq_diag := (coupledFixedPoint_fst_eq_snd_of_pairBound hbound hmono hk0 hk1 hcontr hq).1
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  dsimp only at hp_diag hq_diag
  subst hp_diag hq_diag
  suffices hx : x₁ = x₂ by subst hx; rfl
  rw [← dist_eq_zero]
  rcases hbound x₁ x₂ with ⟨z, h12⟩
  let m₁ : X × X := (x₁, z)
  let m₂ : X × X := (z, x₂)
  have hc1 : IsCoupledLe (x₁, x₁) m₁ ∨ IsCoupledLe m₁ (x₁, x₁) := by
    rcases h12 with ⟨hx1z, _⟩ | ⟨hzx1, _⟩
    · exact Or.inr ⟨le_rfl, hx1z⟩
    · exact Or.inl ⟨le_rfl, hzx1⟩
  have hc2 : IsCoupledLe m₁ m₂ ∨ IsCoupledLe m₂ m₁ := by
    rcases h12 with ⟨hx1z, hx2z⟩ | ⟨hzx1, hzx2⟩
    · exact Or.inl ⟨hx1z, hx2z⟩
    · exact Or.inr ⟨hzx1, hzx2⟩
  have hc3 : IsCoupledLe m₂ (x₂, x₂) ∨ IsCoupledLe (x₂, x₂) m₂ := by
    rcases h12 with ⟨_, hx2z⟩ | ⟨_, hzx2⟩
    · exact Or.inr ⟨hx2z, le_rfl⟩
    · exact Or.inl ⟨hzx2, le_rfl⟩
  have hbd : ∀ n, dist x₁ x₂ ≤
      k ^ n * (coupledAvgDist (x₁, x₁) m₁ + coupledAvgDist m₁ m₂ +
        coupledAvgDist m₂ (x₂, x₂)) := by
    intro n
    have hself : dist x₁ x₂ = coupledAvgDist (x₁, x₁) (x₂, x₂) := by simp [coupledAvgDist_apply]
    rw [hself]
    calc coupledAvgDist (x₁, x₁) (x₂, x₂)
      _ = coupledAvgDist (coupledIter F (x₁, x₁) n) (coupledIter F (x₂, x₂) n) := by
        rw [coupledIter_of_isCoupledFixedPoint hp n, coupledIter_of_isCoupledFixedPoint hq n]
      _ ≤ coupledAvgDist (coupledIter F (x₁, x₁) n) (coupledIter F m₁ n) +
          coupledAvgDist (coupledIter F m₁ n) (coupledIter F m₂ n) +
          coupledAvgDist (coupledIter F m₂ n) (coupledIter F (x₂, x₂) n) := by
        linarith [coupledAvgDist_triangle (coupledIter F (x₁, x₁) n) (coupledIter F m₁ n)
            (coupledIter F (x₂, x₂) n),
          coupledAvgDist_triangle (coupledIter F m₁ n) (coupledIter F m₂ n)
            (coupledIter F (x₂, x₂) n)]
      _ ≤ k ^ n * coupledAvgDist (x₁, x₁) m₁ + k ^ n * coupledAvgDist m₁ m₂ +
          k ^ n * coupledAvgDist m₂ (x₂, x₂) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hc1 n
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hc2 n
        · exact coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hc3 n
      _ = k ^ n * (coupledAvgDist (x₁, x₁) m₁ + coupledAvgDist m₁ m₂ +
          coupledAvgDist m₂ (x₂, x₂)) := by ring
  have hzero : Tendsto (fun n ↦ k ^ n * (coupledAvgDist (x₁, x₁) m₁ + coupledAvgDist m₁ m₂ +
      coupledAvgDist m₂ (x₂, x₂))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const _
  have hle0 : dist x₁ x₂ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hbd n⟩)
  exact le_antisymm hle0 dist_nonneg

/-- **Existence and Uniqueness of Diagonal Fixed Point under `HasPairOrderBound` (Continuous
Version)**: under `Continuous F`, `IsMixedMonotone F`, `IsSymmetricCoupledContraction k F`
(`0 ≤ k < 1`), `IsCoordComparableSeeded F z₀`, and `HasPairOrderBound X`, there exists a unique
`x̄ ∈ X` satisfying `F (x̄, x̄) = x̄`, `(x̄, x̄)` is the unique coupled fixed point of `F`, and
`coupledIter F z₀ → (x̄, x̄)`. -/
theorem existsUnique_diagonal_fixedPoint_of_continuous_pairBound {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] {k : ℝ} {F : X × X → X}
    (hbound : HasPairOrderBound X) (hcont : Continuous F) (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoordComparableSeeded F z₀) :
    ∃ xbar : X, F (xbar, xbar) = xbar ∧
      (∀ p : X × X, IsCoupledFixedPoint F p → p = (xbar, xbar)) ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 (xbar, xbar)) := by
  rcases exists_coupledFixedPoint_of_continuous_coordComparable hcont hmono hk0 hk1 hcontr hz₀ with
    ⟨zbar, hfp, hzbar, _⟩
  have hdiag := coupledFixedPoint_fst_eq_snd_of_pairBound hbound hmono hk0 hk1 hcontr hfp
  have hzeq : zbar = (zbar.1, zbar.1) := Prod.ext rfl hdiag.1.symm
  rw [hzeq] at hzbar
  refine ⟨zbar.1, hdiag.2, ?_, hzbar⟩
  intro p hp
  exact (coupledFixedPoint_eq_of_pairBound hbound hmono hk0 hk1 hcontr hp hfp).trans hzeq

/-- **Existence and Uniqueness of Diagonal Fixed Point under `HasPairOrderBound` (Order-Regular
Version)**: under `IsCoupledOrderRegular X`, `IsMixedMonotone F`,
`IsSymmetricCoupledContraction k F` (`0 ≤ k < 1`), `IsCoupledSeeded F z₀`, and
`HasPairOrderBound X`, there exists a unique `x̄ ∈ X` satisfying `F (x̄, x̄) = x̄`,
`(x̄, x̄)` is the unique coupled fixed point of `F`, and `coupledIter F z₀ → (x̄, x̄)`. -/
theorem existsUnique_diagonal_fixedPoint_of_orderRegular_pairBound {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] (hreg : IsCoupledOrderRegular X)
    (hbound : HasPairOrderBound X) {k : ℝ} {F : X × X → X}
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) :
    ∃ xbar : X, F (xbar, xbar) = xbar ∧
      (∀ p : X × X, IsCoupledFixedPoint F p → p = (xbar, xbar)) ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 (xbar, xbar)) := by
  rcases exists_coupledFixedPoint_of_orderRegular hreg hmono hk0 hk1 hcontr hz₀ with
    ⟨zbar, hfp, hzbar, _, _⟩
  have hdiag := coupledFixedPoint_fst_eq_snd_of_pairBound hbound hmono hk0 hk1 hcontr hfp
  have hzeq : zbar = (zbar.1, zbar.1) := Prod.ext rfl hdiag.1.symm
  rw [hzeq] at hzbar
  refine ⟨zbar.1, hdiag.2, ?_, hzbar⟩
  intro p hp
  exact (coupledFixedPoint_eq_of_pairBound hbound hmono hk0 hk1 hcontr hp hfp).trans hzeq

end DiagonalEqualityUnderPairBounds

section ComparableInitialCoordinates

/-- Geometric decay `dist x_n y_n ≤ k ^ n * dist x₀ y₀` between the coordinates of
`coupledIter F z₀ n` whenever `z₀.1` and `z₀.2` are comparable. -/
theorem dist_coupledIter_fst_snd_le_of_comparable {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hk0 : 0 ≤ k) (hmono : IsMixedMonotone F)
    (hcontr : IsSymmetricCoupledContraction k F) {z₀ : X × X}
    (hcomp : z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1) (n : ℕ) :
    dist (coupledIter F z₀ n).1 (coupledIter F z₀ n).2 ≤ k ^ n * dist z₀.1 z₀.2 := by
  have hswap : IsCoupledLe z₀ z₀.swap ∨ IsCoupledLe z₀.swap z₀ := by
    rcases hcomp with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩
  have h := coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hswap n
  rw [coupledIter_swap] at h
  have h1 : coupledAvgDist (coupledIter F z₀ n) (coupledIter F z₀ n).swap =
      dist (coupledIter F z₀ n).1 (coupledIter F z₀ n).2 := by
    rcases coupledIter F z₀ n with ⟨x, y⟩
    simp [coupledAvgDist_apply, dist_comm]
  have h0 : coupledAvgDist z₀ z₀.swap = dist z₀.1 z₀.2 := by
    rcases z₀ with ⟨x, y⟩
    simp [coupledAvgDist_apply, dist_comm]
  rwa [h1, h0] at h

/-- Whenever `z₀.1` and `z₀.2` are comparable and `coupledIter F z₀` converges to `z̄`, the limit
coordinates coincide (`z̄.1 = z̄.2`). -/
theorem coupledIter_limit_fst_eq_snd_of_comparable {X : Type*} [MetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hk0 : 0 ≤ k) (hk1 : k < 1) (hmono : IsMixedMonotone F)
    (hcontr : IsSymmetricCoupledContraction k F) {z₀ zbar : X × X}
    (hcomp : z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1)
    (hzbar : Tendsto (coupledIter F z₀) atTop (𝓝 zbar)) :
    zbar.1 = zbar.2 := by
  rw [← dist_eq_zero]
  have hd : Tendsto (fun n ↦ dist (coupledIter F z₀ n).1 (coupledIter F z₀ n).2)
      atTop (𝓝 (dist zbar.1 zbar.2)) :=
    ((continuous_fst.tendsto zbar).comp hzbar).dist ((continuous_snd.tendsto zbar).comp hzbar)
  have hzero : Tendsto (fun n ↦ k ^ n * dist z₀.1 z₀.2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const _
  have hle0 : dist zbar.1 zbar.2 ≤ 0 :=
    le_of_tendsto_of_tendsto hd hzero
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦
        dist_coupledIter_fst_snd_le_of_comparable hk0 hmono hcontr hcomp n⟩)
  exact le_antisymm hle0 dist_nonneg

/-- **Diagonal Fixed Point from Comparable Initial Coordinates (Continuous Version)**: under
`Continuous F`, `IsMixedMonotone F`, `IsSymmetricCoupledContraction k F` (`0 ≤ k < 1`),
`IsCoordComparableSeeded F z₀`, and `z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1`, the Picard limit `z̄` satisfies
`z̄.1 = z̄.2` and `F (z̄.1, z̄.1) = z̄.1`. -/
theorem exists_diagonal_fixedPoint_of_continuous_comparable_init {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] {k : ℝ} {F : X × X → X}
    (hcont : Continuous F) (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoordComparableSeeded F z₀) (hcomp : z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1) :
    ∃ xbar : X, F (xbar, xbar) = xbar ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 (xbar, xbar)) := by
  rcases exists_coupledFixedPoint_of_continuous_coordComparable hcont hmono hk0 hk1 hcontr hz₀ with
    ⟨zbar, hfp, hzbar, _⟩
  have heq := coupledIter_limit_fst_eq_snd_of_comparable hk0 hk1 hmono hcontr hcomp hzbar
  have hzeq : zbar = (zbar.1, zbar.1) := Prod.ext rfl heq.symm
  have hfx : F (zbar.1, zbar.1) = zbar.1 := by
    have h1 : F zbar = zbar.1 := hfp.1
    rwa [hzeq] at h1
  rw [hzeq] at hzbar
  exact ⟨zbar.1, hfx, hzbar⟩

/-- **Diagonal Fixed Point from Comparable Initial Coordinates (Order-Regular Version)**: under
`IsCoupledOrderRegular X`, `IsMixedMonotone F`, `IsSymmetricCoupledContraction k F` (`0 ≤ k < 1`),
`IsCoupledSeeded F z₀`, and `z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1`, the Picard limit `z̄` satisfies
`z̄.1 = z̄.2` and `F (z̄.1, z̄.1) = z̄.1`. -/
theorem exists_diagonal_fixedPoint_of_orderRegular_comparable_init {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] (hreg : IsCoupledOrderRegular X)
    {k : ℝ} {F : X × X → X} (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) (hcomp : z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1) :
    ∃ xbar : X, F (xbar, xbar) = xbar ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 (xbar, xbar)) := by
  rcases exists_coupledFixedPoint_of_orderRegular hreg hmono hk0 hk1 hcontr hz₀ with
    ⟨zbar, hfp, hzbar, _, _⟩
  have heq := coupledIter_limit_fst_eq_snd_of_comparable hk0 hk1 hmono hcontr hcomp hzbar
  have hzeq : zbar = (zbar.1, zbar.1) := Prod.ext rfl heq.symm
  have hfx : F (zbar.1, zbar.1) = zbar.1 := by
    have h1 : F zbar = zbar.1 := hfp.1
    rwa [hzeq] at h1
  rw [hzeq] at hzbar
  exact ⟨zbar.1, hfx, hzbar⟩

/-- Example showing that comparable initial coordinates guarantee `x̄ = ȳ` only for the Picard
limit from `z₀`, whereas without `HasPairOrderBound X` the mapping `F` can simultaneously
possess off-diagonal coupled fixed points `(u, v)` with `u ≠ v`. -/
theorem exists_off_diagonal_coupledFixedPoint_under_comparable_init :
    ∃ (F : AntidiagSet × AntidiagSet → AntidiagSet) (z₀ : AntidiagSet × AntidiagSet),
      Continuous F ∧ IsMixedMonotone F ∧ IsSymmetricCoupledContraction (1 / 2) F ∧
      IsCoupledSeeded F z₀ ∧ (z₀.1 ≤ z₀.2 ∨ z₀.2 ≤ z₀.1) ∧
      ∃ q : AntidiagSet × AntidiagSet, IsCoupledFixedPoint F q ∧ q.1 ≠ q.2 := by
  let a : AntidiagSet := ⟨(0, 1), by norm_num⟩
  let b : AntidiagSet := ⟨(1, 0), by norm_num⟩
  refine ⟨Prod.fst, (a, a), continuous_fst, ?_, ?_, ?_, Or.inl le_rfl, (a, b), ⟨rfl, rfl⟩, ?_⟩
  · refine ⟨fun _ _ _ hx ↦ hx, fun _ _ _ _ ↦ le_rfl⟩
  · intro x y u v hux hyv
    have hx : u = x := antidiagSet_le_iff_eq.mp hux
    have hy : y = v := antidiagSet_le_iff_eq.mp hyv
    subst hx hy
    simp
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · intro hab
    have hfst := congrArg (fun x : AntidiagSet ↦ x.val.1) hab
    norm_num [a, b] at hfst

end ComparableInitialCoordinates

end PaperLib.CoupledMixedMonotone
