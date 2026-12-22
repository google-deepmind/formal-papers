module

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ordered Contractions, Mixed Monotone Maps, and Symmetric Coupled Contractions

This module develops Ran–Reurings ordered contractions on preordered and partially ordered metric
spaces together with the foundational product-order and averaged-metric machinery for coupled fixed
point theory, proved under standard Lean axioms:

1. **Ran–Reurings ordered fixed-point theorem**:
   `PaperLib.CoupledMixedMonotone.IsOrderedContraction`, existence, uniqueness, and global Picard
   convergence under comparable pair bounds, plus a non-uniqueness witness on the closed
   antidiagonal in `ℝ × ℝ`.
2. **Mixed monotone operators and symmetric coupled contractions**: coupled partial order
   `PaperLib.CoupledMixedMonotone.IsCoupledLe`, `PaperLib.CoupledMixedMonotone.IsMixedMonotone`,
   `PaperLib.CoupledMixedMonotone.IsCoupledFixedPoint`, `PaperLib.CoupledMixedMonotone.coupledMap`,
   `PaperLib.CoupledMixedMonotone.coupledAvgDist`,
   `PaperLib.CoupledMixedMonotone.IsBhaskarContraction`, and
   `PaperLib.CoupledMixedMonotone.IsSymmetricCoupledContraction`.

## Main definitions

- `PaperLib.CoupledMixedMonotone.IsOrderedContraction`,
  `PaperLib.CoupledMixedMonotone.AntidiagSet`.
- `PaperLib.CoupledMixedMonotone.IsCoupledLe`, `PaperLib.CoupledMixedMonotone.IsMixedMonotone`,
  `PaperLib.CoupledMixedMonotone.IsCoupledFixedPoint`, `PaperLib.CoupledMixedMonotone.coupledMap`,
  `PaperLib.CoupledMixedMonotone.coupledAvgDist`.
- `PaperLib.CoupledMixedMonotone.IsBhaskarContraction`,
  `PaperLib.CoupledMixedMonotone.IsSymmetricCoupledContraction`.

## Main results

- `PaperLib.CoupledMixedMonotone.ranReurings_existsUnique_fixedPoint`,
  `PaperLib.CoupledMixedMonotone.ranReurings_existsUnique_fixedPoint_of_both_bounds`,
  `PaperLib.CoupledMixedMonotone.exists_nontrivial_nonunique_ordered_fixedPoint`.
- `PaperLib.CoupledMixedMonotone.coupledAvgDist_triangle`,
  `PaperLib.CoupledMixedMonotone.cauchySeq_iff_coupledAvgDist`,
  `PaperLib.CoupledMixedMonotone.tendsto_iff_coupledAvgDist_tendsto_zero`.
- `PaperLib.CoupledMixedMonotone.IsBhaskarContraction.isSymmetricCoupledContraction`,
  `PaperLib.CoupledMixedMonotone.IsSymmetricCoupledContraction.coupledAvgDist_coupledMap_le`.

## References

- A. C. M. Ran and M. C. B. Reurings, *A fixed point theorem in partially ordered sets and some
  applications to matrix equations*, Proc. Amer. Math. Soc. **132** (2004), 1435–1443,
  `doi:10.1090/s0002-9939-03-07220-4`.
- T. Gnana Bhaskar and V. Lakshmikantham, *Fixed point theorems in partially ordered metric spaces
  and applications*, Nonlinear Anal. **65** (2006), 1379–1393,
  `doi:10.1016/j.na.2005.10.017`.
- V. Lakshmikantham and L. Ćirić, *Coupled fixed point theorems for nonlinear contractions in
  partially ordered metric spaces*, Nonlinear Anal. **70** (2009), 4341–4349,
  `doi:10.1016/j.na.2008.09.020`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, 2003, `doi:10.1007/978-0-387-21593-8`.

## Tags

ordered contraction, Ran–Reurings, mixed monotone, coupled fixed point, metric space
-/

public section

open Filter Topology

namespace PaperLib.CoupledMixedMonotone

section RanReuringsPreliminaries

/-- A map `T : X → X` on a preordered metric space satisfies the Ran–Reurings ordered contraction
condition with constant `c` if `dist (T x) (T y) ≤ c * dist x y` whenever `y ≤ x`. -/
@[expose] def IsOrderedContraction {X : Type*} [PseudoMetricSpace X] [Preorder X] (c : ℝ)
    (T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, y ≤ x → dist (T x) (T y) ≤ c * dist x y

/-- Unfolding equivalence for `IsOrderedContraction`. -/
@[grind =]
theorem isOrderedContraction_iff {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {c : ℝ} {T : X → X} :
    IsOrderedContraction c T ↔ ∀ ⦃x y : X⦄, y ≤ x → dist (T x) (T y) ≤ c * dist x y :=
  Iff.rfl

/-- Symmetry of `IsOrderedContraction` across any comparable pair `x ≤ y ∨ y ≤ x`. -/
theorem IsOrderedContraction.dist_le_of_comparable {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {c : ℝ} {T : X → X} (hT : IsOrderedContraction c T) {x y : X} (hxy : x ≤ y ∨ y ≤ x) :
    dist (T x) (T y) ≤ c * dist x y := by
  rcases hxy with hle | hge
  · rw [dist_comm (T x), dist_comm x]
    exact hT hle
  · exact hT hge

/-- Iterated contraction bound `dist (T^[n] x) (T^[n] y) ≤ c ^ n * dist x y` along comparable pairs
when `T` is either order-preserving (`Monotone T`) or order-reversing (`Antitone T`). -/
theorem IsOrderedContraction.dist_iterate_le_of_comparable {X : Type*} [PseudoMetricSpace X]
    [Preorder X] {c : ℝ} {T : X → X} (hc : 0 ≤ c) (hT : IsOrderedContraction c T)
    (hmono : Monotone T ∨ Antitone T) {x y : X} (hxy : x ≤ y ∨ y ≤ x) (n : ℕ) :
    dist (T^[n] x) (T^[n] y) ≤ c ^ n * dist x y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have hstep : T x ≤ T y ∨ T y ≤ T x := by
      rcases hmono with hm | ha
      · rcases hxy with h | h
        · exact Or.inl (hm h)
        · exact Or.inr (hm h)
      · rcases hxy with h | h
        · exact Or.inr (ha h)
        · exact Or.inl (ha h)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih hstep).trans (mul_le_mul_of_nonneg_left (hT.dist_le_of_comparable hxy)
      (pow_nonneg hc n))

/-- Geometric Cauchy and error-estimate lemma: if `dist (u (n + 1)) (u n) ≤ c ^ n * M` with
`0 ≤ c < 1` and `0 ≤ M`, then `u` is a Cauchy sequence and satisfies
`dist (u n) x̄ ≤ c ^ n / (1 - c) * M` for any limit `x̄`. -/
theorem cauchySeq_and_dist_le_of_step_geometric {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hM : 0 ≤ M)
    (hstep : ∀ n, dist (u (n + 1)) (u n) ≤ c ^ n * M) :
    CauchySeq u ∧
      ∀ ⦃xbar : X⦄, Tendsto u atTop (𝓝 xbar) → ∀ n,
        dist (u n) xbar ≤ c ^ n / (1 - c) * M := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hdist_nm : ∀ n k, dist (u n) (u (n + k)) ≤ c ^ n / (1 - c) * M := by
    intro n k
    have hsum : dist (u n) (u (n + k)) ≤
        ∑ j ∈ Finset.range k, dist (u (n + j)) (u (n + j + 1)) :=
      dist_le_range_sum_dist (fun j ↦ u (n + j)) k
    have hterm : ∑ j ∈ Finset.range k, dist (u (n + j)) (u (n + j + 1)) ≤
        ∑ j ∈ Finset.range k, c ^ (n + j) * M := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [dist_comm]
      exact hstep (n + j)
    have hgeom : ∑ j ∈ Finset.range k, c ^ (n + j) * M ≤ c ^ n / (1 - c) * M := by
      have hfac : (∑ j ∈ Finset.range k, c ^ (n + j) * M) =
          c ^ n * (∑ j ∈ Finset.range k, c ^ j) * M := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        refine congrArg (· * M) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [pow_add]
      rw [hfac, geom_sum_eq hc1.ne]
      have hsub : (c ^ k - 1) / (c - 1) = (1 - c ^ k) / (1 - c) := by
        have hc_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1.ne
        have h1c_ne : 1 - c ≠ 0 := h1c.ne'
        field_simp [hc_ne, h1c_ne]
        ring
      have hnum : (1 - c ^ k) / (1 - c) ≤ 1 / (1 - c) := by
        apply div_le_div_of_nonneg_right _ h1c.le
        linarith [pow_nonneg hc0 k]
      calc c ^ n * ((c ^ k - 1) / (c - 1)) * M
        _ = c ^ n * ((1 - c ^ k) / (1 - c)) * M := by rw [hsub]
        _ ≤ c ^ n * (1 / (1 - c)) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (pow_nonneg hc0 n)) hM
        _ = c ^ n / (1 - c) * M := by ring
    exact hsum.trans (hterm.trans hgeom)
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim : Tendsto (fun n ↦ c ^ n / (1 - c) * M) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).div_const (1 - c)).mul_const M
    rcases (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [dist_comm]
    exact (hdist_nm N k).trans_lt (hN N le_rfl)
  refine ⟨hcauchy, fun xbar hlim n ↦ ?_⟩
  have hshift : Tendsto (fun k ↦ u (n + k)) atTop (𝓝 xbar) := by
    have h := hlim.comp (tendsto_add_atTop_nat n)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hclosed : Tendsto (fun k ↦ dist (u n) (u (n + k))) atTop (𝓝 (dist (u n) xbar)) :=
    tendsto_const_nhds.dist hshift
  exact le_of_tendsto hclosed (Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ hdist_nm n k⟩)

/-- **Ran–Reurings Ordered Fixed Point Principle**: if `(X, d)` is a complete metric space equipped
with a partial order in which every pair has an upper bound or a lower bound, `T : X → X` is
continuous, either order-preserving or order-reversing, satisfies `IsOrderedContraction c T` with
`0 ≤ c < 1`, and admits `x₀` comparable to `T x₀`, then `T` has a unique fixed point `x̄` and
`T^[n] x → x̄` for every `x ∈ X`. -/
theorem ranReurings_existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {c : ℝ} {T : X → X}
    (hbound : ∀ x y : X, ∃ z : X, (x ≤ z ∧ y ≤ z) ∨ (z ≤ x ∧ z ≤ y))
    (hcont : Continuous T) (hmono : Monotone T ∨ Antitone T)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hT : IsOrderedContraction c T)
    (hinit : ∃ x₀ : X, x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃! xbar : X, T xbar = xbar ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xbar) := by
  rcases hinit with ⟨x₀, hx₀⟩
  let u : ℕ → X := fun n ↦ T^[n] x₀
  have hstep : ∀ n, dist (u (n + 1)) (u n) ≤ c ^ n * dist (T x₀) x₀ := by
    intro n
    have h := hT.dist_iterate_le_of_comparable hc0 hmono hx₀.symm n
    simpa [u, Function.iterate_succ_apply] using h
  have hcauchy := (cauchySeq_and_dist_le_of_step_geometric hc0 hc1 dist_nonneg hstep).1
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨xbar, hxbar⟩
  have hfp : T xbar = xbar := by
    have hTu : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T xbar)) :=
      (hcont.tendsto xbar).comp hxbar
    have hshift : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 xbar) :=
      hxbar.comp (tendsto_add_atTop_nat 1)
    have heq : (fun n ↦ u (n + 1)) = fun n ↦ T (u n) := by
      ext n; simp [u, Function.iterate_succ_apply']
    rw [heq] at hshift
    exact tendsto_nhds_unique hTu hshift
  have hfix_iter : ∀ n, T^[n] xbar = xbar := fun n ↦ Function.IsFixedPt.iterate hfp n
  have hconv : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xbar) := by
    intro x
    rcases hbound x xbar with ⟨z, ⟨hxz, hxbarz⟩ | ⟨hzx, hzxbar⟩⟩
    · have hbd : ∀ n, dist (T^[n] x) xbar ≤ c ^ n * (dist x z + dist z xbar) := by
        intro n
        calc dist (T^[n] x) xbar
          _ = dist (T^[n] x) (T^[n] xbar) := by rw [hfix_iter n]
          _ ≤ dist (T^[n] x) (T^[n] z) + dist (T^[n] z) (T^[n] xbar) := dist_triangle _ _ _
          _ ≤ c ^ n * dist x z + c ^ n * dist z xbar := by
            gcongr
            · exact hT.dist_iterate_le_of_comparable hc0 hmono (Or.inl hxz) n
            · exact hT.dist_iterate_le_of_comparable hc0 hmono (Or.inr hxbarz) n
          _ = c ^ n * (dist x z + dist z xbar) := by ring
      have hzero : Tendsto (fun n ↦ c ^ n * (dist x z + dist z xbar)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
      exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hbd hzero)
    · have hbd : ∀ n, dist (T^[n] x) xbar ≤ c ^ n * (dist x z + dist z xbar) := by
        intro n
        calc dist (T^[n] x) xbar
          _ = dist (T^[n] x) (T^[n] xbar) := by rw [hfix_iter n]
          _ ≤ dist (T^[n] x) (T^[n] z) + dist (T^[n] z) (T^[n] xbar) := dist_triangle _ _ _
          _ ≤ c ^ n * dist x z + c ^ n * dist z xbar := by
            gcongr
            · exact hT.dist_iterate_le_of_comparable hc0 hmono (Or.inr hzx) n
            · exact hT.dist_iterate_le_of_comparable hc0 hmono (Or.inl hzxbar) n
          _ = c ^ n * (dist x z + dist z xbar) := by ring
      have hzero : Tendsto (fun n ↦ c ^ n * (dist x z + dist z xbar)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
      exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hbd hzero)
  refine ⟨xbar, ⟨hfp, hconv⟩, ?_⟩
  rintro y ⟨hfy, _⟩
  have hy_iter : (fun n ↦ T^[n] y) = fun _ ↦ y := funext fun n ↦ Function.IsFixedPt.iterate hfy n
  have hy_lim : Tendsto (fun n ↦ T^[n] y) atTop (𝓝 y) := by rw [hy_iter]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hy_lim (hconv y)

/-- Specialization of `ranReurings_existsUnique_fixedPoint` when every pair in `X` has both a
lower bound and an upper bound and `0 < c < 1`. -/
theorem ranReurings_existsUnique_fixedPoint_of_both_bounds {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] {c : ℝ} {T : X → X}
    (hbounds : ∀ x y : X, (∃ l : X, l ≤ x ∧ l ≤ y) ∧ (∃ u : X, x ≤ u ∧ y ≤ u))
    (hcont : Continuous T) (hmono : Monotone T ∨ Antitone T)
    (hc0 : 0 < c) (hc1 : c < 1) (hT : IsOrderedContraction c T)
    (hinit : ∃ x₀ : X, x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃! xbar : X, T xbar = xbar ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xbar) :=
  ranReurings_existsUnique_fixedPoint
    (fun x y ↦ ⟨(hbounds x y).2.choose, Or.inl (hbounds x y).2.choose_spec⟩)
    hcont hmono hc0.le hc1 hT hinit

/-- The closed antidiagonal line `{(x, y) ∈ ℝ × ℝ | x + y = 1}`, whose induced coordinatewise
partial order from `ℝ × ℝ` is the discrete equality order while carrying a complete `[Nontrivial]`
metric space structure. -/
@[expose] def AntidiagSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 = 1}

/-- Membership characterization for `AntidiagSet`. -/
@[simp, grind =]
theorem mem_antidiagSet_iff {p : ℝ × ℝ} : p ∈ AntidiagSet ↔ p.1 + p.2 = 1 :=
  Iff.rfl

/-- `AntidiagSet` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_antidiagSet : IsClosed AntidiagSet :=
  isClosed_eq (continuous_fst.add continuous_snd) continuous_const

/-- `AntidiagSet` is a complete metric space as a closed subset of `ℝ × ℝ`. -/
instance instCompleteSpaceAntidiagSet : CompleteSpace AntidiagSet :=
  isClosed_antidiagSet.completeSpace_coe

/-- `AntidiagSet` contains at least two distinct points (`(0, 1)` and `(1, 0)`). -/
instance instNontrivialAntidiagSet : Nontrivial AntidiagSet :=
  ⟨⟨(0, 1), by norm_num [AntidiagSet]⟩, ⟨(1, 0), by norm_num [AntidiagSet]⟩, by
    intro h
    have hfst : ((0 : ℝ), (1 : ℝ)).1 = ((1 : ℝ), (0 : ℝ)).1 :=
      congrArg (fun z : AntidiagSet ↦ z.val.1) h
    norm_num at hfst⟩

/-- On `AntidiagSet`, the induced product partial order coincides with equality. -/
theorem antidiagSet_le_iff_eq {p q : AntidiagSet} : p ≤ q ↔ p = q := by
  constructor
  · intro hpq
    rcases hpq with ⟨h1, h2⟩
    have hp : p.val.1 + p.val.2 = 1 := p.property
    have hq : q.val.1 + q.val.2 = 1 := q.property
    apply Subtype.ext
    ext <;> linarith
  · rintro rfl
    exact le_rfl

/-- `[Nontrivial]` witness showing that without the pair-bound hypothesis in the Ran–Reurings
fixed-point theorem, a continuous monotone map satisfying `IsOrderedContraction (1 / 2)` on a
complete metric poset can admit multiple distinct fixed points. -/
theorem exists_nontrivial_nonunique_ordered_fixedPoint :
    ∃ (T : AntidiagSet → AntidiagSet),
      Continuous T ∧ Monotone T ∧ IsOrderedContraction (1 / 2) T ∧
      (∃ x₀ : AntidiagSet, x₀ ≤ T x₀) ∧
      ∃ x₁ x₂ : AntidiagSet, x₁ ≠ x₂ ∧ T x₁ = x₁ ∧ T x₂ = x₂ := by
  refine ⟨id, continuous_id, monotone_id, ?_, ⟨⟨(0, 1), by norm_num [AntidiagSet]⟩, le_rfl⟩,
    ⟨(0, 1), by norm_num [AntidiagSet]⟩, ⟨(1, 0), by norm_num [AntidiagSet]⟩, ?_, rfl, rfl⟩
  · intro x y hyx
    have hxy : y = x := antidiagSet_le_iff_eq.mp hyx
    subst hxy
    simp
  · intro h
    have hfst := congrArg (fun z : AntidiagSet ↦ z.val.1) h
    norm_num at hfst

/-- Positive and negative `[Nontrivial]` witnesses for `IsOrderedContraction` on `ℝ`. -/
private theorem exists_isOrderedContraction_and_not_isOrderedContraction :
    (∃ T : ℝ → ℝ, IsOrderedContraction (1 / 2) T) ∧
      (∃ T : ℝ → ℝ, ¬ IsOrderedContraction (1 / 2) T) := by
  refine ⟨⟨fun x ↦ x / 2, ?_⟩, ⟨fun x ↦ 2 * x, ?_⟩⟩
  · intro x y _
    rw [Real.dist_eq, Real.dist_eq]
    have h : x / 2 - y / 2 = (x - y) / 2 := by ring
    rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  · intro h
    have h01 := h (show (0 : ℝ) ≤ 1 by norm_num)
    rw [Real.dist_eq, Real.dist_eq] at h01
    norm_num at h01

end RanReuringsPreliminaries

section CoupledOrderAndMetric

/-- The coupled partial order on `X × X`: `(u, v) ⊑ (x, y)` holds iff `u ≤ x` and `y ≤ v`. -/
@[expose] def IsCoupledLe {X : Type*} [LE X] (p q : X × X) : Prop :=
  p.1 ≤ q.1 ∧ q.2 ≤ p.2

/-- Unfolding equivalence for `IsCoupledLe`. -/
@[grind =]
theorem isCoupledLe_iff {X : Type*} [LE X] {p q : X × X} :
    IsCoupledLe p q ↔ p.1 ≤ q.1 ∧ q.2 ≤ p.2 :=
  Iff.rfl

/-- Reflexivity of `IsCoupledLe` on a preorder. -/
theorem IsCoupledLe.refl {X : Type*} [Preorder X] (p : X × X) : IsCoupledLe p p :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `IsCoupledLe` on a preorder. -/
theorem IsCoupledLe.trans {X : Type*} [Preorder X] {p q r : X × X}
    (hpq : IsCoupledLe p q) (hqr : IsCoupledLe q r) : IsCoupledLe p r :=
  ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩

/-- Antisymmetry of `IsCoupledLe` on a partial order. -/
theorem IsCoupledLe.antisymm {X : Type*} [PartialOrder X] {p q : X × X}
    (hpq : IsCoupledLe p q) (hqp : IsCoupledLe q p) : p = q :=
  Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2 hpq.2)

/-- Swapping both coordinates reverses `IsCoupledLe`. -/
theorem IsCoupledLe.swap {X : Type*} [LE X] {p q : X × X} (hpq : IsCoupledLe p q) :
    IsCoupledLe q.swap p.swap :=
  ⟨hpq.2, hpq.1⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsCoupledLe` on `ℝ × ℝ`. -/
private theorem exists_isCoupledLe_and_not_isCoupledLe :
    (∃ p q : ℝ × ℝ, IsCoupledLe p q) ∧ (∃ p q : ℝ × ℝ, ¬ IsCoupledLe p q) :=
  ⟨⟨(0, 1), (1, 0), by simp [IsCoupledLe]⟩, ⟨(1, 0), (0, 1), by simp [IsCoupledLe]⟩⟩

/-- A mapping `F : X × X → X` has the mixed monotone property if `F(x, y)` is nondecreasing in `x`
and nonincreasing in `y`. -/
@[expose] def IsMixedMonotone {X : Type*} [Preorder X] (F : X × X → X) : Prop :=
  (∀ y ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y) ≤ F (x₂, y)) ∧
    (∀ x ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂) ≤ F (x, y₁))

/-- Unfolding equivalence for `IsMixedMonotone`. -/
@[grind =]
theorem isMixedMonotone_iff {X : Type*} [Preorder X] {F : X × X → X} :
    IsMixedMonotone F ↔
      (∀ y ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y) ≤ F (x₂, y)) ∧
        (∀ x ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂) ≤ F (x, y₁)) :=
  Iff.rfl

/-- First-coordinate monotonicity of a mixed monotone mapping. -/
theorem IsMixedMonotone.mono_left {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) (y : X) {x₁ x₂ : X} (hx : x₁ ≤ x₂) :
    F (x₁, y) ≤ F (x₂, y) :=
  hF.1 y hx

/-- Second-coordinate antitonicity of a mixed monotone mapping. -/
theorem IsMixedMonotone.anti_right {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) (x : X) {y₁ y₂ : X} (hy : y₁ ≤ y₂) :
    F (x, y₂) ≤ F (x, y₁) :=
  hF.2 x hy

/-- Combined order comparison `F (u, v) ≤ F (x, y)` whenever `u ≤ x` and `y ≤ v`. -/
theorem IsMixedMonotone.apply_le_apply {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) {u v x y : X} (hx : u ≤ x) (hy : y ≤ v) :
    F (u, v) ≤ F (x, y) :=
  (hF.anti_right u hy).trans (hF.mono_left y hx)

/-- Positive and negative `[Nontrivial]` witnesses for `IsMixedMonotone` on `ℝ`. -/
private theorem exists_isMixedMonotone_and_not_isMixedMonotone :
    (∃ F : ℝ × ℝ → ℝ, IsMixedMonotone F) ∧ (∃ F : ℝ × ℝ → ℝ, ¬ IsMixedMonotone F) := by
  refine ⟨⟨fun p ↦ p.1 - p.2, ⟨fun y x₁ x₂ hx ↦ by linarith, fun x y₁ y₂ hy ↦ by linarith⟩⟩,
    ⟨fun p ↦ p.1 + p.2, ?_⟩⟩
  intro h
  have hbad := h.2 0 (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at hbad

/-- A pair `(x, y) ∈ X × X` is a coupled fixed point of `F : X × X → X` if `F(x, y) = x` and
`F(y, x) = y`. -/
@[expose] def IsCoupledFixedPoint {X : Type*} (F : X × X → X) (p : X × X) : Prop :=
  F p = p.1 ∧ F p.swap = p.2

/-- Unfolding equivalence for `IsCoupledFixedPoint`. -/
@[grind =]
theorem isCoupledFixedPoint_iff {X : Type*} {F : X × X → X} {p : X × X} :
    IsCoupledFixedPoint F p ↔ F p = p.1 ∧ F p.swap = p.2 :=
  Iff.rfl

/-- Symmetry of coupled fixed points under coordinate swap. -/
theorem IsCoupledFixedPoint.swap {X : Type*} {F : X × X → X} {p : X × X}
    (hp : IsCoupledFixedPoint F p) : IsCoupledFixedPoint F p.swap := by
  rcases p with ⟨x, y⟩
  exact ⟨hp.2, hp.1⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsCoupledFixedPoint` on `ℝ`. -/
private theorem exists_isCoupledFixedPoint_and_not_isCoupledFixedPoint :
    ∃ F : ℝ × ℝ → ℝ, (∃ p : ℝ × ℝ, IsCoupledFixedPoint F p) ∧
      (∃ q : ℝ × ℝ, ¬ IsCoupledFixedPoint F q) :=
  ⟨fun p ↦ (p.1 - p.2) / 2, ⟨(0, 0), by norm_num [IsCoupledFixedPoint]⟩,
    ⟨(1, 0), by norm_num [IsCoupledFixedPoint]⟩⟩

/-- The symmetrized product operator `T_F : X × X → X × X` defined by
`T_F(x, y) = (F(x, y), F(y, x))`. -/
@[expose] def coupledMap {X : Type*} (F : X × X → X) (p : X × X) : X × X :=
  (F p, F p.swap)

/-- Evaluation formula for `coupledMap`. -/
@[grind =]
theorem coupledMap_apply {X : Type*} (F : X × X → X) (p : X × X) :
    coupledMap F p = (F p, F p.swap) :=
  rfl

/-- First coordinate of `coupledMap F p`. -/
@[simp, grind =]
theorem coupledMap_fst {X : Type*} (F : X × X → X) (p : X × X) :
    (coupledMap F p).1 = F p :=
  rfl

/-- Second coordinate of `coupledMap F p`. -/
@[simp, grind =]
theorem coupledMap_snd {X : Type*} (F : X × X → X) (p : X × X) :
    (coupledMap F p).2 = F p.swap :=
  rfl

/-- Equivariance of `coupledMap F` under `Prod.swap`. -/
theorem coupledMap_swap {X : Type*} (F : X × X → X) (p : X × X) :
    coupledMap F p.swap = (coupledMap F p).swap := by
  rcases p with ⟨x, y⟩
  rfl

/-- Fixed points of `coupledMap F` are precisely the coupled fixed points of `F`. -/
theorem coupledMap_eq_self_iff {X : Type*} {F : X × X → X} {p : X × X} :
    coupledMap F p = p ↔ IsCoupledFixedPoint F p := by
  rcases p with ⟨x, y⟩
  simp [coupledMap_apply, isCoupledFixedPoint_iff, Prod.ext_iff]

/-- If `F` is mixed monotone, then `coupledMap F` is monotone with respect to `IsCoupledLe`. -/
theorem IsMixedMonotone.coupledMap_mono {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) {p q : X × X} (hpq : IsCoupledLe p q) :
    IsCoupledLe (coupledMap F p) (coupledMap F q) :=
  ⟨hF.apply_le_apply hpq.1 hpq.2, hF.apply_le_apply hpq.2 hpq.1⟩

/-- Continuity of `F` on `X × X` implies continuity of `coupledMap F` on `X × X`. -/
theorem Continuous.coupledMap {X : Type*} [TopologicalSpace X] {F : X × X → X}
    (hF : Continuous F) : Continuous (coupledMap F) :=
  hF.prodMk (hF.comp continuous_swap)

/-- The averaged product distance `d₂((x, y), (u, v)) = (dist x u + dist y v) / 2` on `X × X`. -/
@[expose] noncomputable def coupledAvgDist {X : Type*} [PseudoMetricSpace X] (p q : X × X) : ℝ :=
  (dist p.1 q.1 + dist p.2 q.2) / 2

/-- Evaluation formula for `coupledAvgDist`. -/
@[grind =]
theorem coupledAvgDist_apply {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledAvgDist p q = (dist p.1 q.1 + dist p.2 q.2) / 2 :=
  rfl

/-- `coupledAvgDist p p = 0`. -/
@[simp, grind =]
theorem coupledAvgDist_self {X : Type*} [PseudoMetricSpace X] (p : X × X) :
    coupledAvgDist p p = 0 := by
  simp [coupledAvgDist_apply]

/-- Nonnegativity of `coupledAvgDist`. -/
theorem coupledAvgDist_nonneg {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    0 ≤ coupledAvgDist p q := by
  rw [coupledAvgDist_apply]
  positivity

/-- Symmetry of `coupledAvgDist`. -/
theorem coupledAvgDist_comm {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledAvgDist p q = coupledAvgDist q p := by
  simp [coupledAvgDist_apply, dist_comm]

/-- Invariance of `coupledAvgDist` under simultaneous coordinate swap. -/
theorem coupledAvgDist_swap {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledAvgDist p.swap q.swap = coupledAvgDist p q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp [coupledAvgDist_apply, add_comm]

/-- Triangle inequality for `coupledAvgDist`. -/
theorem coupledAvgDist_triangle {X : Type*} [PseudoMetricSpace X] (p q r : X × X) :
    coupledAvgDist p r ≤ coupledAvgDist p q + coupledAvgDist q r := by
  rw [coupledAvgDist_apply, coupledAvgDist_apply, coupledAvgDist_apply]
  linarith [dist_triangle p.1 q.1 r.1, dist_triangle p.2 q.2 r.2]

/-- Identity of indiscernibles for `coupledAvgDist` on a metric space. -/
theorem coupledAvgDist_eq_zero_iff {X : Type*} [MetricSpace X] {p q : X × X} :
    coupledAvgDist p q = 0 ↔ p = q := by
  rw [coupledAvgDist_apply]
  constructor
  · intro h
    have hd1 : 0 ≤ dist p.1 q.1 := dist_nonneg
    have hd2 : 0 ≤ dist p.2 q.2 := dist_nonneg
    have h1 : dist p.1 q.1 = 0 := by linarith
    have h2 : dist p.2 q.2 = 0 := by linarith
    exact Prod.ext (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)
  · rintro rfl
    simp

/-- Lower metric comparison: `coupledAvgDist p q ≤ dist p q` with respect to the `sup` product
metric on `X × X`. -/
theorem coupledAvgDist_le_dist {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledAvgDist p q ≤ dist p q := by
  rw [coupledAvgDist_apply, Prod.dist_eq]
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

/-- Upper metric comparison: `dist p q ≤ 2 * coupledAvgDist p q` with respect to the `sup` product
metric on `X × X`. -/
theorem dist_le_two_mul_coupledAvgDist {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    dist p q ≤ 2 * coupledAvgDist p q := by
  rw [coupledAvgDist_apply, Prod.dist_eq]
  have hd1 : 0 ≤ dist p.1 q.1 := dist_nonneg
  have hd2 : 0 ≤ dist p.2 q.2 := dist_nonneg
  apply max_le <;> linarith

/-- Equivalence between `CauchySeq` in the product metric on `X × X` and the `coupledAvgDist`
Cauchy criterion. -/
theorem cauchySeq_iff_coupledAvgDist {X : Type*} [PseudoMetricSpace X] {Z : ℕ → X × X} :
    CauchySeq Z ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, coupledAvgDist (Z m) (Z n) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ (coupledAvgDist_le_dist _ _).trans_lt (hN m hm n hn)⟩
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    linarith [dist_le_two_mul_coupledAvgDist (Z m) (Z n), hN m hm n hn]

/-- Equivalence between convergence in `X × X` and `coupledAvgDist (Z n) p → 0`. -/
theorem tendsto_iff_coupledAvgDist_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    {Z : ℕ → X × X} {p : X × X} :
    Tendsto Z atTop (𝓝 p) ↔ Tendsto (fun n ↦ coupledAvgDist (Z n) p) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    refine squeeze_zero (fun n ↦ coupledAvgDist_nonneg (Z n) p)
      (fun n ↦ coupledAvgDist_le_dist (Z n) p) h
  · intro h
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_le_two_mul_coupledAvgDist (Z n) p) ?_
    simpa using h.const_mul 2

/-- Bhaskar–Lakshmikantham coupled contraction condition with constant `k`:
`dist (F (x, y)) (F (u, v)) ≤ (k / 2) * (dist x u + dist y v)` whenever `u ≤ x` and `y ≤ v`. -/
@[expose] def IsBhaskarContraction {X : Type*} [PseudoMetricSpace X] [Preorder X]
    (k : ℝ) (F : X × X → X) : Prop :=
  ∀ ⦃x y u v : X⦄, u ≤ x → y ≤ v →
    dist (F (x, y)) (F (u, v)) ≤ k / 2 * (dist x u + dist y v)

/-- Unfolding equivalence for `IsBhaskarContraction`. -/
@[grind =]
theorem isBhaskarContraction_iff {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} :
    IsBhaskarContraction k F ↔
      ∀ ⦃x y u v : X⦄, u ≤ x → y ≤ v →
        dist (F (x, y)) (F (u, v)) ≤ k / 2 * (dist x u + dist y v) :=
  Iff.rfl

/-- Symmetric coupled contraction condition with constant `k`:
`dist (F (x, y)) (F (u, v)) + dist (F (y, x)) (F (v, u)) ≤ k * (dist x u + dist y v)` whenever
`u ≤ x` and `y ≤ v`. -/
@[expose] def IsSymmetricCoupledContraction {X : Type*} [PseudoMetricSpace X] [Preorder X]
    (k : ℝ) (F : X × X → X) : Prop :=
  ∀ ⦃x y u v : X⦄, u ≤ x → y ≤ v →
    dist (F (x, y)) (F (u, v)) + dist (F (y, x)) (F (v, u)) ≤ k * (dist x u + dist y v)

/-- Unfolding equivalence for `IsSymmetricCoupledContraction`. -/
@[grind =]
theorem isSymmetricCoupledContraction_iff {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} :
    IsSymmetricCoupledContraction k F ↔
      ∀ ⦃x y u v : X⦄, u ≤ x → y ≤ v →
        dist (F (x, y)) (F (u, v)) + dist (F (y, x)) (F (v, u)) ≤ k * (dist x u + dist y v) :=
  Iff.rfl

/-- Every Bhaskar–Lakshmikantham coupled contraction with constant `k` is a symmetric coupled
contraction with the same constant `k`. -/
theorem IsBhaskarContraction.isSymmetricCoupledContraction {X : Type*} [PseudoMetricSpace X]
    [Preorder X] {k : ℝ} {F : X × X → X} (hF : IsBhaskarContraction k F) :
    IsSymmetricCoupledContraction k F := by
  intro x y u v hux hyv
  have h1 : dist (F (x, y)) (F (u, v)) ≤ k / 2 * (dist x u + dist y v) := hF hux hyv
  have h2 : dist (F (v, u)) (F (y, x)) ≤ k / 2 * (dist v y + dist u x) := hF hyv hux
  rw [dist_comm (F (v, u)) (F (y, x)), dist_comm v y, dist_comm u x] at h2
  linarith

/-- Symmetric coupled contraction translates directly to contraction of `coupledMap F` in the
averaged metric `coupledAvgDist` across any `IsCoupledLe`-comparable pair. -/
theorem IsSymmetricCoupledContraction.coupledAvgDist_coupledMap_le {X : Type*}
    [PseudoMetricSpace X] [Preorder X] {k : ℝ} {F : X × X → X}
    (hF : IsSymmetricCoupledContraction k F) {p q : X × X}
    (hpq : IsCoupledLe p q ∨ IsCoupledLe q p) :
    coupledAvgDist (coupledMap F p) (coupledMap F q) ≤ k * coupledAvgDist p q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  rcases hpq with ⟨hxu, hvy⟩ | ⟨hux, hyv⟩
  · dsimp only at hxu hvy
    have h := hF hxu hvy
    rw [coupledAvgDist_apply, coupledAvgDist_apply]
    simp only [coupledMap_apply, Prod.swap_prod_mk]
    rw [dist_comm (F (x, y)) (F (u, v)), dist_comm (F (y, x)) (F (v, u)),
      dist_comm x u, dist_comm y v]
    linarith
  · dsimp only at hux hyv
    have h := hF hux hyv
    rw [coupledAvgDist_apply, coupledAvgDist_apply]
    simp only [coupledMap_apply, Prod.swap_prod_mk]
    linarith

/-- Positive and negative `[Nontrivial]` witnesses for `IsBhaskarContraction` and
`IsSymmetricCoupledContraction` on `ℝ`. -/
private theorem exists_coupledContraction_witnesses :
    (∃ F : ℝ × ℝ → ℝ, IsBhaskarContraction (1 / 2) F ∧ IsSymmetricCoupledContraction (1 / 2) F) ∧
      (∃ G : ℝ × ℝ → ℝ, ¬ IsBhaskarContraction (1 / 2) G ∧
        ¬ IsSymmetricCoupledContraction (1 / 2) G) := by
  have hbh : IsBhaskarContraction (1 / 2) (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 4) := by
    intro x y u v _ _
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
    have h : (x - y) / 4 - (u - v) / 4 = ((x - u) - (y - v)) / 4 := by ring
    have habs : |(x - u) - (y - v)| ≤ |x - u| + |y - v| := by
      simpa [abs_sub_comm] using abs_sub_le (x - u) 0 (y - v)
    rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨⟨fun p ↦ (p.1 - p.2) / 4, hbh, hbh.isSymmetricCoupledContraction⟩,
    ⟨fun p ↦ p.1 - p.2, ?_, ?_⟩⟩
  · intro h
    have hbad := h (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at hbad
    norm_num at hbad
  · intro h
    have hbad := h (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hbad
    norm_num at hbad

end CoupledOrderAndMetric

end PaperLib.CoupledMixedMonotone
