module

public import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Picard Iteration, Existence, and Error Bounds for Symmetric Coupled Contractions

Building on `PaperLib.Topology.FixedPoint.CoupledFixedPoint.Basic`, this module establishes coupled
Picard convergence, *a priori* and *a posteriori* error estimates, and coupled fixed-point existence
in complete partially ordered metric spaces under either continuity of `F` or coupled
order-regularity of `(X, ≤)`, proved under standard Lean axioms:

1. **Picard iteration and two-step midpoint contraction**:
   `PaperLib.CoupledMixedMonotone.coupledIter`, `PaperLib.CoupledMixedMonotone.IsCoupledSeeded`,
   `PaperLib.CoupledMixedMonotone.IsCoordComparableSeeded`, and
   `PaperLib.CoupledMixedMonotone.coupledAvgDist_coupledIter_succ_le`.
2. **Continuous and order-regular existence theorems**:
   `PaperLib.CoupledMixedMonotone.exists_coupledFixedPoint_of_continuous_coordComparable`,
   `PaperLib.CoupledMixedMonotone.exists_coupledFixedPoint_of_continuous`,
   `PaperLib.CoupledMixedMonotone.bhaskarLakshmikantham_exists_coupledFixedPoint`,
   `PaperLib.CoupledMixedMonotone.IsCoupledOrderRegular`, and
   `PaperLib.CoupledMixedMonotone.exists_coupledFixedPoint_of_orderRegular`.

## Main definitions

- `PaperLib.CoupledMixedMonotone.coupledIter`, `PaperLib.CoupledMixedMonotone.IsCoupledSeeded`,
  `PaperLib.CoupledMixedMonotone.IsCoordComparableSeeded`,
  `PaperLib.CoupledMixedMonotone.IsCoupledOrderRegular`.

## Main results

- `PaperLib.CoupledMixedMonotone.coupledAvgDist_coupledIter_succ_le`,
  `PaperLib.CoupledMixedMonotone.cauchySeq_and_coupledAvgDist_le_of_step_geometric`,
  `PaperLib.CoupledMixedMonotone.coupledIter_aposteriori_bound_of_tendsto`.
- `PaperLib.CoupledMixedMonotone.exists_coupledFixedPoint_of_continuous_coordComparable`,
  `PaperLib.CoupledMixedMonotone.exists_coupledFixedPoint_of_continuous`,
  `PaperLib.CoupledMixedMonotone.bhaskarLakshmikantham_exists_coupledFixedPoint`.
- `PaperLib.CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular`,
  `PaperLib.CoupledMixedMonotone.exists_coupledFixedPoint_of_orderRegular`.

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

coupled fixed point, Picard iteration, mixed monotone, order regularity, error estimate
-/

public section

open Filter Topology

namespace PaperLib.CoupledMixedMonotone

section PicardIterationAndSeeding

/-- The coupled Picard iteration `Z_n = (T_F)^[n] z₀` associated with `F : X × X → X` and initial
pair `z₀ = (x₀, y₀)`. -/
@[expose] def coupledIter {X : Type*} (F : X × X → X) (z₀ : X × X) (n : ℕ) : X × X :=
  (coupledMap F)^[n] z₀

/-- Initial value `coupledIter F z₀ 0 = z₀`. -/
@[simp, grind =]
theorem coupledIter_zero {X : Type*} (F : X × X → X) (z₀ : X × X) :
    coupledIter F z₀ 0 = z₀ :=
  rfl

/-- One-step recurrence `coupledIter F z₀ (n + 1) = coupledMap F (coupledIter F z₀ n)`. -/
@[simp, grind =]
theorem coupledIter_succ {X : Type*} (F : X × X → X) (z₀ : X × X) (n : ℕ) :
    coupledIter F z₀ (n + 1) = coupledMap F (coupledIter F z₀ n) :=
  Function.iterate_succ_apply' (coupledMap F) n z₀

/-- Shift identity `coupledIter F (coupledMap F z₀) n = coupledIter F z₀ (n + 1)`. -/
theorem coupledIter_coupledMap {X : Type*} (F : X × X → X) (z₀ : X × X) (n : ℕ) :
    coupledIter F (coupledMap F z₀) n = coupledIter F z₀ (n + 1) :=
  (Function.iterate_succ_apply (coupledMap F) n z₀).symm

/-- Addition law `coupledIter F (coupledIter F z₀ m) n = coupledIter F z₀ (n + m)`. -/
theorem coupledIter_add {X : Type*} (F : X × X → X) (z₀ : X × X) (m n : ℕ) :
    coupledIter F (coupledIter F z₀ m) n = coupledIter F z₀ (n + m) :=
  (Function.iterate_add_apply (coupledMap F) n m z₀).symm

/-- Equivariance of `coupledIter` under simultaneous coordinate swap. -/
theorem coupledIter_swap {X : Type*} (F : X × X → X) (z₀ : X × X) (n : ℕ) :
    coupledIter F z₀.swap n = (coupledIter F z₀ n).swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coupledIter_succ, coupledIter_succ, ih, coupledMap_swap]

/-- Stationary property of `coupledIter` at any coupled fixed point. -/
theorem coupledIter_of_isCoupledFixedPoint {X : Type*} {F : X × X → X} {p : X × X}
    (hp : IsCoupledFixedPoint F p) (n : ℕ) :
    coupledIter F p n = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coupledIter_succ, ih, coupledMap_eq_self_iff.mpr hp]

/-- Positive and negative `[Nontrivial]` witnesses for stationary vs moving `coupledIter` orbits on
`ℝ × ℝ`. -/
private theorem exists_coupledIter_witnesses :
    ∃ F : ℝ × ℝ → ℝ,
      (∃ p : ℝ × ℝ, ∀ n, coupledIter F p n = p) ∧
      (∃ q : ℝ × ℝ, coupledIter F q 1 ≠ q) := by
  refine ⟨fun p ↦ (p.1 - p.2) / 2, ⟨(0, 0), fun n ↦ ?_⟩, ⟨(2, 0), ?_⟩⟩
  · exact coupledIter_of_isCoupledFixedPoint (by simp [isCoupledFixedPoint_iff]) n
  · intro h
    have hfst := congrArg Prod.fst h
    simp at hfst

/-- Coupled order comparability between pairs is preserved along `coupledIter` by a mixed monotone
operator. -/
theorem IsMixedMonotone.coupledIter_comparable {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) {p q : X × X} (hpq : IsCoupledLe p q ∨ IsCoupledLe q p) (n : ℕ) :
    IsCoupledLe (coupledIter F p n) (coupledIter F q n) ∨
      IsCoupledLe (coupledIter F q n) (coupledIter F p n) := by
  induction n with
  | zero => simpa using hpq
  | succ n ih =>
    rcases ih with h | h
    · exact Or.inl (by simpa only [coupledIter_succ] using hF.coupledMap_mono h)
    · exact Or.inr (by simpa only [coupledIter_succ] using hF.coupledMap_mono h)

/-- Iterated `coupledAvgDist` contraction across any `IsCoupledLe`-comparable pair `(p, q)`. -/
theorem coupledAvgDist_coupledIter_le_of_coupledComparable {X : Type*} [PseudoMetricSpace X]
    [Preorder X] {k : ℝ} {F : X × X → X} (hk0 : 0 ≤ k) (hmono : IsMixedMonotone F)
    (hcontr : IsSymmetricCoupledContraction k F) {p q : X × X}
    (hpq : IsCoupledLe p q ∨ IsCoupledLe q p) (n : ℕ) :
    coupledAvgDist (coupledIter F p n) (coupledIter F q n) ≤ k ^ n * coupledAvgDist p q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coupledIter_succ, coupledIter_succ, pow_succ', mul_assoc]
    have hstep := hcontr.coupledAvgDist_coupledMap_le (hmono.coupledIter_comparable hpq n)
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hk0)

/-- Coupled seeding condition on an initial pair `z₀ = (x₀, y₀)`: either
`x₀ ≤ F(x₀, y₀) ∧ F(y₀, x₀) ≤ y₀` or `F(x₀, y₀) ≤ x₀ ∧ y₀ ≤ F(y₀, x₀)`. -/
@[expose] def IsCoupledSeeded {X : Type*} [LE X] (F : X × X → X) (z₀ : X × X) : Prop :=
  IsCoupledLe z₀ (coupledMap F z₀) ∨ IsCoupledLe (coupledMap F z₀) z₀

/-- Unfolding equivalence for `IsCoupledSeeded`. -/
@[grind =]
theorem isCoupledSeeded_iff {X : Type*} [LE X] {F : X × X → X} {z₀ : X × X} :
    IsCoupledSeeded F z₀ ↔
      IsCoupledLe z₀ (coupledMap F z₀) ∨ IsCoupledLe (coupledMap F z₀) z₀ :=
  Iff.rfl

/-- Coordinatewise characterization of `IsCoupledSeeded F (x₀, y₀)`. -/
theorem isCoupledSeeded_pair_iff {X : Type*} [LE X] {F : X × X → X} {x₀ y₀ : X} :
    IsCoupledSeeded F (x₀, y₀) ↔
      (x₀ ≤ F (x₀, y₀) ∧ F (y₀, x₀) ≤ y₀) ∨ (F (x₀, y₀) ≤ x₀ ∧ y₀ ≤ F (y₀, x₀)) := by
  simp [isCoupledSeeded_iff, isCoupledLe_iff]

/-- Positive and negative `[Nontrivial]` witnesses for `IsCoupledSeeded` on `ℝ × ℝ`. -/
private theorem exists_isCoupledSeeded_and_not_isCoupledSeeded :
    (∃ (F : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ), IsCoupledSeeded F z₀) ∧
      (∃ (G : ℝ × ℝ → ℝ) (w₀ : ℝ × ℝ), ¬ IsCoupledSeeded G w₀) := by
  refine ⟨⟨fun p ↦ (p.1 - p.2) / 2, (-2, 2), ?_⟩, ⟨fun _ ↦ 1, (0, 0), ?_⟩⟩
  · rw [isCoupledSeeded_pair_iff]
    left
    norm_num
  · rw [isCoupledSeeded_pair_iff]
    norm_num

/-- Under `IsCoupledLe z₀ (coupledMap F z₀)`, first coordinates of `coupledIter F z₀` are
`Monotone` and second coordinates are `Antitone`. -/
theorem IsMixedMonotone.coupledIter_mono_anti_of_le {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) {z₀ : X × X} (hz₀ : IsCoupledLe z₀ (coupledMap F z₀)) :
    Monotone (fun n ↦ (coupledIter F z₀ n).1) ∧
      Antitone (fun n ↦ (coupledIter F z₀ n).2) := by
  have hstep : ∀ n, IsCoupledLe (coupledIter F z₀ n) (coupledIter F z₀ (n + 1)) := by
    intro n
    induction n with
    | zero => simpa using hz₀
    | succ n ih => simpa only [coupledIter_succ] using hF.coupledMap_mono ih
  exact ⟨monotone_nat_of_le_succ fun n ↦ (hstep n).1,
    antitone_nat_of_succ_le fun n ↦ (hstep n).2⟩

/-- Under `IsCoupledLe (coupledMap F z₀) z₀`, first coordinates of `coupledIter F z₀` are
`Antitone` and second coordinates are `Monotone`. -/
theorem IsMixedMonotone.coupledIter_anti_mono_of_ge {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) {z₀ : X × X} (hz₀ : IsCoupledLe (coupledMap F z₀) z₀) :
    Antitone (fun n ↦ (coupledIter F z₀ n).1) ∧
      Monotone (fun n ↦ (coupledIter F z₀ n).2) := by
  have hstep : ∀ n, IsCoupledLe (coupledIter F z₀ (n + 1)) (coupledIter F z₀ n) := by
    intro n
    induction n with
    | zero => simpa using hz₀
    | succ n ih => simpa only [coupledIter_succ] using hF.coupledMap_mono ih
  exact ⟨antitone_nat_of_succ_le fun n ↦ (hstep n).1,
    monotone_nat_of_le_succ fun n ↦ (hstep n).2⟩

/-- Under `IsCoupledSeeded F z₀`, every iterate `coupledIter F z₀ n` remains coupled-seeded. -/
theorem IsMixedMonotone.isCoupledSeeded_coupledIter {X : Type*} [Preorder X] {F : X × X → X}
    (hF : IsMixedMonotone F) {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) (n : ℕ) :
    IsCoupledSeeded F (coupledIter F z₀ n) := by
  rw [isCoupledSeeded_iff, ← coupledIter_succ]
  rcases hz₀ with hle | hge
  · have hm := hF.coupledIter_mono_anti_of_le hle
    exact Or.inl ⟨hm.1 (Nat.le_succ n), hm.2 (Nat.le_succ n)⟩
  · have hm := hF.coupledIter_anti_mono_of_ge hge
    exact Or.inr ⟨hm.1 (Nat.le_succ n), hm.2 (Nat.le_succ n)⟩

/-- General 4-sign coordinate comparability seeding condition: `z₀.1` is comparable to `F z₀` and
`z₀.2` is comparable to `F z₀.swap`, encompassing both `IsCoupledSeeded` and same-direction
comparability `x₀ ≤ F(x₀, y₀) ∧ y₀ ≤ F(y₀, x₀)`. -/
@[expose] def IsCoordComparableSeeded {X : Type*} [LE X] (F : X × X → X) (z₀ : X × X) : Prop :=
  (z₀.1 ≤ F z₀ ∨ F z₀ ≤ z₀.1) ∧ (z₀.2 ≤ F z₀.swap ∨ F z₀.swap ≤ z₀.2)

/-- Unfolding equivalence for `IsCoordComparableSeeded`. -/
@[grind =]
theorem isCoordComparableSeeded_iff {X : Type*} [LE X] {F : X × X → X} {z₀ : X × X} :
    IsCoordComparableSeeded F z₀ ↔
      (z₀.1 ≤ F z₀ ∨ F z₀ ≤ z₀.1) ∧ (z₀.2 ≤ F z₀.swap ∨ F z₀.swap ≤ z₀.2) :=
  Iff.rfl

/-- Every `IsCoupledSeeded` initial pair satisfies `IsCoordComparableSeeded`. -/
theorem IsCoupledSeeded.isCoordComparableSeeded {X : Type*} [LE X] {F : X × X → X}
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) : IsCoordComparableSeeded F z₀ := by
  rcases hz₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩
  · exact ⟨Or.inr h1, Or.inl h2⟩

/-- Same-direction coordinate seeding `(x₀ ≤ F(x₀, y₀) ∧ y₀ ≤ F(y₀, x₀))` (or both reversed)
implies `IsCoordComparableSeeded`. -/
theorem isCoordComparableSeeded_of_same_dir {X : Type*} [LE X] {F : X × X → X} {x₀ y₀ : X}
    (h : (x₀ ≤ F (x₀, y₀) ∧ y₀ ≤ F (y₀, x₀)) ∨ (F (x₀, y₀) ≤ x₀ ∧ F (y₀, x₀) ≤ y₀)) :
    IsCoordComparableSeeded F (x₀, y₀) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsCoordComparableSeeded` on `AntidiagSet`.
-/
private theorem exists_isCoordComparableSeeded_and_not_isCoordComparableSeeded :
    (∃ (F : AntidiagSet × AntidiagSet → AntidiagSet) (z₀ : AntidiagSet × AntidiagSet),
      IsCoordComparableSeeded F z₀) ∧
    (∃ (G : AntidiagSet × AntidiagSet → AntidiagSet) (w₀ : AntidiagSet × AntidiagSet),
      ¬ IsCoordComparableSeeded G w₀) := by
  let a : AntidiagSet := ⟨(0, 1), by norm_num⟩
  let b : AntidiagSet := ⟨(1, 0), by norm_num⟩
  refine ⟨⟨fun _ ↦ a, (a, a), by simp [isCoordComparableSeeded_iff]⟩, ⟨fun _ ↦ b, (a, a), ?_⟩⟩
  rw [isCoordComparableSeeded_iff]
  rintro ⟨h1 | h1, _⟩
  · have heq := antidiagSet_le_iff_eq.mp h1
    have hfst := congrArg (fun z : AntidiagSet ↦ z.val.1) heq
    norm_num [a, b] at hfst
  · have heq := antidiagSet_le_iff_eq.mp h1
    have hfst := congrArg (fun z : AntidiagSet ↦ z.val.1) heq
    norm_num [a, b] at hfst

/-- **Two-Step Midpoint Contraction Bound**: for any `IsCoordComparableSeeded` initial pair `z₀`
(all four sign combinations), bridging through `m₀ = (F z₀, z₀.2)` yields the sharp geometric step
bound `coupledAvgDist (coupledIter F z₀ (n + 1)) (coupledIter F z₀ n) ≤ k ^ n *
coupledAvgDist (coupledMap F z₀) z₀`. -/
theorem coupledAvgDist_coupledIter_succ_le {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hk0 : 0 ≤ k) (hmono : IsMixedMonotone F)
    (hcontr : IsSymmetricCoupledContraction k F) {z₀ : X × X}
    (hz₀ : IsCoordComparableSeeded F z₀) (n : ℕ) :
    coupledAvgDist (coupledIter F z₀ (n + 1)) (coupledIter F z₀ n) ≤
      k ^ n * coupledAvgDist (coupledMap F z₀) z₀ := by
  let m₀ : X × X := (F z₀, z₀.2)
  have hm0 : IsCoupledLe z₀ m₀ ∨ IsCoupledLe m₀ z₀ := by
    rcases hz₀.1 with hx | hx
    · exact Or.inl ⟨hx, le_rfl⟩
    · exact Or.inr ⟨hx, le_rfl⟩
  have hm1 : IsCoupledLe (coupledMap F z₀) m₀ ∨ IsCoupledLe m₀ (coupledMap F z₀) := by
    rcases hz₀.2 with hy | hy
    · exact Or.inl ⟨le_rfl, hy⟩
    · exact Or.inr ⟨le_rfl, hy⟩
  have hb1 := coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hm1 n
  have hb0 := coupledAvgDist_coupledIter_le_of_coupledComparable hk0 hmono hcontr hm0.symm n
  rw [coupledIter_coupledMap] at hb1
  have hsum : coupledAvgDist (coupledMap F z₀) m₀ + coupledAvgDist m₀ z₀ =
      coupledAvgDist (coupledMap F z₀) z₀ := by
    simp [coupledAvgDist_apply, m₀, dist_comm]
    ring
  calc coupledAvgDist (coupledIter F z₀ (n + 1)) (coupledIter F z₀ n)
    _ ≤ coupledAvgDist (coupledIter F z₀ (n + 1)) (coupledIter F m₀ n) +
        coupledAvgDist (coupledIter F m₀ n) (coupledIter F z₀ n) :=
      coupledAvgDist_triangle _ _ _
    _ ≤ k ^ n * coupledAvgDist (coupledMap F z₀) m₀ + k ^ n * coupledAvgDist m₀ z₀ :=
      add_le_add hb1 hb0
    _ = k ^ n * (coupledAvgDist (coupledMap F z₀) m₀ + coupledAvgDist m₀ z₀) := by ring
    _ = k ^ n * coupledAvgDist (coupledMap F z₀) z₀ := by rw [hsum]

/-- Continuity of `coupledAvgDist p` along a convergent sequence in `X × X`. -/
theorem tendsto_coupledAvgDist_right {X : Type*} [PseudoMetricSpace X] (p : X × X)
    {Z : ℕ → X × X} {zbar : X × X} (hZ : Tendsto Z atTop (𝓝 zbar)) :
    Tendsto (fun m ↦ coupledAvgDist p (Z m)) atTop (𝓝 (coupledAvgDist p zbar)) := by
  have h1 : Tendsto (fun m ↦ dist p.1 (Z m).1) atTop (𝓝 (dist p.1 zbar.1)) :=
    tendsto_const_nhds.dist ((continuous_fst.tendsto zbar).comp hZ)
  have h2 : Tendsto (fun m ↦ dist p.2 (Z m).2) atTop (𝓝 (dist p.2 zbar.2)) :=
    tendsto_const_nhds.dist ((continuous_snd.tendsto zbar).comp hZ)
  simpa only [coupledAvgDist_apply] using (h1.add h2).div_const 2

/-- Geometric `coupledAvgDist` Cauchy and *a priori* distance estimate for any sequence `Z : ℕ →
X × X` satisfying `coupledAvgDist (Z (n + 1)) (Z n) ≤ k ^ n * M` with `0 ≤ k < 1` and `0 ≤ M`. -/
theorem cauchySeq_and_coupledAvgDist_le_of_step_geometric {X : Type*} [PseudoMetricSpace X]
    {Z : ℕ → X × X} {k M : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hM : 0 ≤ M)
    (hstep : ∀ n, coupledAvgDist (Z (n + 1)) (Z n) ≤ k ^ n * M) :
    CauchySeq Z ∧
      ∀ ⦃zbar : X × X⦄, Tendsto Z atTop (𝓝 zbar) → ∀ n,
        coupledAvgDist (Z n) zbar ≤ k ^ n / (1 - k) * M := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hdist_nm : ∀ n m, coupledAvgDist (Z n) (Z (n + m)) ≤ k ^ n / (1 - k) * M := by
    intro n m
    have htri : coupledAvgDist (Z n) (Z (n + m)) ≤
        ∑ j ∈ Finset.range m, coupledAvgDist (Z (n + j)) (Z (n + j + 1)) := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        exact (coupledAvgDist_triangle (Z n) (Z (n + m)) (Z (n + m + 1))).trans
          (add_le_add_left ihm _)
    have hterm : ∑ j ∈ Finset.range m, coupledAvgDist (Z (n + j)) (Z (n + j + 1)) ≤
        ∑ j ∈ Finset.range m, k ^ (n + j) * M := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [coupledAvgDist_comm]
      exact hstep (n + j)
    have hfac : (∑ j ∈ Finset.range m, k ^ (n + j) * M) =
        k ^ n * (∑ j ∈ Finset.range m, k ^ j) * M := by
      rw [← Finset.sum_mul, Finset.mul_sum]
      refine congrArg (· * M) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [pow_add]
    have hsub : (k ^ m - 1) / (k - 1) = (1 - k ^ m) / (1 - k) := by
      have hk_ne : k - 1 ≠ 0 := sub_ne_zero.mpr hk1.ne
      have h1k_ne : 1 - k ≠ 0 := h1k.ne'
      field_simp [hk_ne, h1k_ne]
      ring
    have hnum : (1 - k ^ m) / (1 - k) ≤ 1 / (1 - k) := by
      apply div_le_div_of_nonneg_right _ h1k.le
      linarith [pow_nonneg hk0 m]
    have hgeom : ∑ j ∈ Finset.range m, k ^ (n + j) * M ≤ k ^ n / (1 - k) * M := by
      rw [hfac, geom_sum_eq hk1.ne, hsub]
      calc k ^ n * ((1 - k ^ m) / (1 - k)) * M
        _ ≤ k ^ n * (1 / (1 - k)) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (pow_nonneg hk0 n)) hM
        _ = k ^ n / (1 - k) * M := by ring
    exact htri.trans (hterm.trans hgeom)
  have hcauchy : CauchySeq Z := by
    rw [cauchySeq_iff_coupledAvgDist]
    intro ε hε
    have hlim : Tendsto (fun n ↦ k ^ n / (1 - k) * M) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).div_const (1 - k)).mul_const M
    rcases (hlim.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hb1 : coupledAvgDist (Z (N + d₁)) (Z N) < ε / 2 := by
      rw [coupledAvgDist_comm]
      exact (hdist_nm N d₁).trans_lt (hN N le_rfl)
    have hb2 : coupledAvgDist (Z N) (Z (N + d₂)) < ε / 2 :=
      (hdist_nm N d₂).trans_lt (hN N le_rfl)
    linarith [coupledAvgDist_triangle (Z (N + d₁)) (Z N) (Z (N + d₂))]
  refine ⟨hcauchy, fun zbar hlim n ↦ ?_⟩
  have hshift : Tendsto (fun m ↦ Z (n + m)) atTop (𝓝 zbar) := by
    have h := hlim.comp (tendsto_add_atTop_nat n)
    simpa only [Function.comp_def, Nat.add_comm] using h
  exact le_of_tendsto (tendsto_coupledAvgDist_right (Z n) hshift)
    (Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ hdist_nm n m⟩)

end PicardIterationAndSeeding

section ContinuousExistenceAndErrorEstimates

/-- **Coupled Fixed-Point Existence and *A Priori* Approximation (Continuous Version,
4-Sign Seeding)**: if `(X, d)` is a complete metric space equipped with a partial order, `F : X × X
→ X` is continuous, mixed monotone, and satisfies `IsSymmetricCoupledContraction k F` with
`0 ≤ k < 1`, and `z₀` satisfies `IsCoordComparableSeeded F z₀` (covering both coupled seeding and
same-direction seeding `x₀ ≤ F(x₀, y₀) ∧ y₀ ≤ F(y₀, x₀)`), then `coupledIter F z₀` converges to a
coupled fixed point `z̄` satisfying the sharp *a priori* `coupledAvgDist` bound. -/
theorem exists_coupledFixedPoint_of_continuous_coordComparable {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] {k : ℝ} {F : X × X → X}
    (hcont : Continuous F) (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoordComparableSeeded F z₀) :
    ∃ zbar : X × X, IsCoupledFixedPoint F zbar ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 zbar) ∧
      ∀ n, coupledAvgDist (coupledIter F z₀ n) zbar ≤
        k ^ n / (1 - k) * coupledAvgDist (coupledMap F z₀) z₀ := by
  have hstep := coupledAvgDist_coupledIter_succ_le hk0 hmono hcontr hz₀
  have hcauchy_est := cauchySeq_and_coupledAvgDist_le_of_step_geometric hk0 hk1
    (coupledAvgDist_nonneg _ _) hstep
  rcases cauchySeq_tendsto_of_complete hcauchy_est.1 with ⟨zbar, hzbar⟩
  have hfp : IsCoupledFixedPoint F zbar := by
    rw [← coupledMap_eq_self_iff]
    have hTZ : Tendsto (fun n ↦ coupledMap F (coupledIter F z₀ n)) atTop (𝓝 (coupledMap F zbar)) :=
      ((Continuous.coupledMap hcont).tendsto zbar).comp hzbar
    have hshift : Tendsto (fun n ↦ coupledIter F z₀ (n + 1)) atTop (𝓝 zbar) :=
      hzbar.comp (tendsto_add_atTop_nat 1)
    have heq : (fun n ↦ coupledIter F z₀ (n + 1)) = fun n ↦ coupledMap F (coupledIter F z₀ n) :=
      funext (coupledIter_succ F z₀)
    rw [heq] at hshift
    exact tendsto_nhds_unique hTZ hshift
  exact ⟨zbar, hfp, hzbar, hcauchy_est.2 hzbar⟩

/-- *A posteriori* error estimate for `coupledIter F z₀` whenever `z₀` is `IsCoupledSeeded` and
`coupledIter F z₀` converges to `z̄`. -/
theorem coupledIter_aposteriori_bound_of_tendsto {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {k : ℝ} {F : X × X → X} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hmono : IsMixedMonotone F) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ zbar : X × X} (hz₀ : IsCoupledSeeded F z₀)
    (hzbar : Tendsto (coupledIter F z₀) atTop (𝓝 zbar)) (n : ℕ) :
    dist (coupledIter F z₀ (n + 1)).1 zbar.1 + dist (coupledIter F z₀ (n + 1)).2 zbar.2 ≤
      k / (1 - k) * (dist (coupledIter F z₀ (n + 1)).1 (coupledIter F z₀ n).1 +
        dist (coupledIter F z₀ (n + 1)).2 (coupledIter F z₀ n).2) := by
  let wn := coupledIter F z₀ n
  have hwn_seed : IsCoordComparableSeeded F wn :=
    (hmono.isCoupledSeeded_coupledIter hz₀ n).isCoordComparableSeeded
  have hstep_wn : ∀ j, coupledAvgDist (coupledIter F wn (j + 1)) (coupledIter F wn j) ≤
      k ^ j * coupledAvgDist (coupledMap F wn) wn :=
    coupledAvgDist_coupledIter_succ_le hk0 hmono hcontr hwn_seed
  have hlim_wn : Tendsto (coupledIter F wn) atTop (𝓝 zbar) := by
    have h := hzbar.comp (tendsto_add_atTop_nat n)
    have heq : coupledIter F wn = (coupledIter F z₀ ∘ fun j ↦ j + n) :=
      funext fun j ↦ coupledIter_add F z₀ n j
    rwa [heq]
  have hest := (cauchySeq_and_coupledAvgDist_le_of_step_geometric hk0 hk1
    (coupledAvgDist_nonneg _ _) hstep_wn).2 hlim_wn 1
  have h1 : coupledIter F wn 1 = coupledIter F z₀ (n + 1) := by
    rw [coupledIter_add, Nat.one_add]
  have h2 : coupledMap F wn = coupledIter F z₀ (n + 1) :=
    (coupledIter_succ F z₀ n).symm
  rw [h1, h2, pow_one] at hest
  simp only [coupledAvgDist_apply, wn] at hest
  linarith

/-- **Coupled Fixed-Point Existence and Full Error Estimates (Continuous Version)**: under
`Continuous F`, `IsMixedMonotone F`, `IsSymmetricCoupledContraction k F` (`0 ≤ k < 1`), and
`IsCoupledSeeded F z₀`, the Picard sequence `coupledIter F z₀` converges to a coupled fixed point
`z̄` satisfying both the *a priori* and *a posteriori* coordinate-sum error estimates. -/
theorem exists_coupledFixedPoint_of_continuous {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {k : ℝ} {F : X × X → X}
    (hcont : Continuous F) (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) :
    ∃ zbar : X × X, IsCoupledFixedPoint F zbar ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 zbar) ∧
      (∀ n, dist (coupledIter F z₀ n).1 zbar.1 + dist (coupledIter F z₀ n).2 zbar.2 ≤
        k ^ n / (1 - k) * (dist (F z₀) z₀.1 + dist (F z₀.swap) z₀.2)) ∧
      (∀ n, dist (coupledIter F z₀ (n + 1)).1 zbar.1 +
          dist (coupledIter F z₀ (n + 1)).2 zbar.2 ≤
        k / (1 - k) * (dist (coupledIter F z₀ (n + 1)).1 (coupledIter F z₀ n).1 +
          dist (coupledIter F z₀ (n + 1)).2 (coupledIter F z₀ n).2)) := by
  rcases exists_coupledFixedPoint_of_continuous_coordComparable hcont hmono hk0 hk1 hcontr
    hz₀.isCoordComparableSeeded with ⟨zbar, hfp, hzbar, hapriori⟩
  refine ⟨zbar, hfp, hzbar, fun n ↦ ?_,
    coupledIter_aposteriori_bound_of_tendsto hk0 hk1 hmono hcontr hz₀ hzbar⟩
  have hn := hapriori n
  simp only [coupledAvgDist_apply, coupledMap_apply] at hn
  linarith

/-- **Bhaskar–Lakshmikantham Coupled Fixed-Point Theorem**: every continuous mixed monotone mapping
satisfying `IsBhaskarContraction k F` (`0 ≤ k < 1`) with `IsCoupledSeeded F z₀` on a complete
metric poset admits a coupled fixed point to which `coupledIter F z₀` converges. -/
theorem bhaskarLakshmikantham_exists_coupledFixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [PartialOrder X] {k : ℝ} {F : X × X → X}
    (hcont : Continuous F) (hmono : IsMixedMonotone F)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hbh : IsBhaskarContraction k F)
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) :
    ∃ zbar : X × X, IsCoupledFixedPoint F zbar ∧ Tendsto (coupledIter F z₀) atTop (𝓝 zbar) := by
  rcases exists_coupledFixedPoint_of_continuous hcont hmono hk0 hk1
    hbh.isSymmetricCoupledContraction hz₀ with ⟨zbar, hfp, hzbar, _, _⟩
  exact ⟨zbar, hfp, hzbar⟩

end ContinuousExistenceAndErrorEstimates

section OrderRegularExistenceAndErrorEstimates

/-- Sequential order-regularity of `(X, τ, ≤)`: every `Monotone` convergent sequence is bounded
above by its limit and every `Antitone` convergent sequence is bounded below by its limit. -/
@[expose] def IsCoupledOrderRegular (X : Type*) [TopologicalSpace X] [Preorder X] : Prop :=
  (∀ ⦃u : ℕ → X⦄, Monotone u → ∀ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → ∀ n, u n ≤ x) ∧
    (∀ ⦃v : ℕ → X⦄, Antitone v → ∀ ⦃y : X⦄, Tendsto v atTop (𝓝 y) → ∀ n, y ≤ v n)

/-- Unfolding equivalence for `IsCoupledOrderRegular`. -/
@[grind =]
theorem isCoupledOrderRegular_iff {X : Type*} [TopologicalSpace X] [Preorder X] :
    IsCoupledOrderRegular X ↔
      (∀ ⦃u : ℕ → X⦄, Monotone u → ∀ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → ∀ n, u n ≤ x) ∧
        (∀ ⦃v : ℕ → X⦄, Antitone v → ∀ ⦃y : X⦄, Tendsto v atTop (𝓝 y) → ∀ n, y ≤ v n) :=
  Iff.rfl

/-- Every space carrying `[OrderClosedTopology X]` automatically satisfies
`IsCoupledOrderRegular X`. -/
theorem OrderClosedTopology.isCoupledOrderRegular (X : Type*) [TopologicalSpace X] [Preorder X]
    [OrderClosedTopology X] : IsCoupledOrderRegular X := by
  refine ⟨fun u hu x hx n ↦ ?_, fun v hv y hy n ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hx
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hu hm⟩)
  · exact le_of_tendsto_of_tendsto hy tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hv hm⟩)

/-- **Coupled Fixed-Point Existence and Error Estimates (Order-Regular Version,
Discontinuous `F` Permitted)**: if `(X, d)` is a complete metric space equipped with a partial
order satisfying `IsCoupledOrderRegular X`, `F : X × X → X` is mixed monotone (not assumed
continuous!) and satisfies `IsSymmetricCoupledContraction k F` with `0 ≤ k < 1`, and `z₀` satisfies
`IsCoupledSeeded F z₀`, then `coupledIter F z₀` converges to a coupled fixed point `z̄` satisfying
both the *a priori* and *a posteriori* coordinate-sum error estimates. -/
theorem exists_coupledFixedPoint_of_orderRegular {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] (hreg : IsCoupledOrderRegular X) {k : ℝ} {F : X × X → X}
    (hmono : IsMixedMonotone F) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : IsSymmetricCoupledContraction k F)
    {z₀ : X × X} (hz₀ : IsCoupledSeeded F z₀) :
    ∃ zbar : X × X, IsCoupledFixedPoint F zbar ∧
      Tendsto (coupledIter F z₀) atTop (𝓝 zbar) ∧
      (∀ n, dist (coupledIter F z₀ n).1 zbar.1 + dist (coupledIter F z₀ n).2 zbar.2 ≤
        k ^ n / (1 - k) * (dist (F z₀) z₀.1 + dist (F z₀.swap) z₀.2)) ∧
      (∀ n, dist (coupledIter F z₀ (n + 1)).1 zbar.1 +
          dist (coupledIter F z₀ (n + 1)).2 zbar.2 ≤
        k / (1 - k) * (dist (coupledIter F z₀ (n + 1)).1 (coupledIter F z₀ n).1 +
          dist (coupledIter F z₀ (n + 1)).2 (coupledIter F z₀ n).2)) := by
  have hstep := coupledAvgDist_coupledIter_succ_le hk0 hmono hcontr hz₀.isCoordComparableSeeded
  have hcauchy_est := cauchySeq_and_coupledAvgDist_le_of_step_geometric hk0 hk1
    (coupledAvgDist_nonneg _ _) hstep
  rcases cauchySeq_tendsto_of_complete hcauchy_est.1 with ⟨zbar, hzbar⟩
  have hlim1 : Tendsto (fun n ↦ (coupledIter F z₀ n).1) atTop (𝓝 zbar.1) :=
    (continuous_fst.tendsto zbar).comp hzbar
  have hlim2 : Tendsto (fun n ↦ (coupledIter F z₀ n).2) atTop (𝓝 zbar.2) :=
    (continuous_snd.tendsto zbar).comp hzbar
  have hcomp_zbar : ∀ n,
      IsCoupledLe (coupledIter F z₀ n) zbar ∨ IsCoupledLe zbar (coupledIter F z₀ n) := by
    rcases hz₀ with hle | hge
    · have hm := hmono.coupledIter_mono_anti_of_le hle
      exact fun n ↦ Or.inl ⟨hreg.1 hm.1 hlim1 n, hreg.2 hm.2 hlim2 n⟩
    · have hm := hmono.coupledIter_anti_mono_of_ge hge
      exact fun n ↦ Or.inr ⟨hreg.2 hm.1 hlim1 n, hreg.1 hm.2 hlim2 n⟩
  have hfp : IsCoupledFixedPoint F zbar := by
    rw [← coupledMap_eq_self_iff, ← coupledAvgDist_eq_zero_iff]
    have hbd : ∀ n, coupledAvgDist (coupledMap F zbar) zbar ≤
        k * coupledAvgDist (coupledIter F z₀ n) zbar +
          coupledAvgDist (coupledIter F z₀ (n + 1)) zbar := by
      intro n
      calc coupledAvgDist (coupledMap F zbar) zbar
        _ ≤ coupledAvgDist (coupledMap F zbar) (coupledIter F z₀ (n + 1)) +
            coupledAvgDist (coupledIter F z₀ (n + 1)) zbar :=
          coupledAvgDist_triangle _ _ _
        _ = coupledAvgDist (coupledMap F (coupledIter F z₀ n)) (coupledMap F zbar) +
            coupledAvgDist (coupledIter F z₀ (n + 1)) zbar := by
          rw [coupledIter_succ, coupledAvgDist_comm (coupledMap F zbar)]
        _ ≤ k * coupledAvgDist (coupledIter F z₀ n) zbar +
            coupledAvgDist (coupledIter F z₀ (n + 1)) zbar :=
          add_le_add (hcontr.coupledAvgDist_coupledMap_le (hcomp_zbar n)) le_rfl
    have hd0 : Tendsto (fun n ↦ coupledAvgDist (coupledIter F z₀ n) zbar) atTop (𝓝 0) :=
      tendsto_iff_coupledAvgDist_tendsto_zero.mp hzbar
    have hd1 : Tendsto (fun n ↦ coupledIter F z₀ (n + 1)) atTop (𝓝 zbar) :=
      hzbar.comp (tendsto_add_atTop_nat 1)
    have hd1_zero : Tendsto (fun n ↦ coupledAvgDist (coupledIter F z₀ (n + 1)) zbar)
        atTop (𝓝 0) :=
      tendsto_iff_coupledAvgDist_tendsto_zero.mp hd1
    have hrhs : Tendsto (fun n ↦ k * coupledAvgDist (coupledIter F z₀ n) zbar +
        coupledAvgDist (coupledIter F z₀ (n + 1)) zbar) atTop (𝓝 0) := by
      simpa using (hd0.const_mul k).add hd1_zero
    have hle0 : coupledAvgDist (coupledMap F zbar) zbar ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs
        (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hbd n⟩)
    exact le_antisymm hle0 (coupledAvgDist_nonneg _ _)
  refine ⟨zbar, hfp, hzbar, fun n ↦ ?_,
    coupledIter_aposteriori_bound_of_tendsto hk0 hk1 hmono hcontr hz₀ hzbar⟩
  have hn := hcauchy_est.2 hzbar n
  simp only [coupledAvgDist_apply, coupledMap_apply] at hn
  linarith

end OrderRegularExistenceAndErrorEstimates

end PaperLib.CoupledMixedMonotone
