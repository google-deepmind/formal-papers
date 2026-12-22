/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Fiber Contraction Theorem

This module develops the classical Fiber Contraction Theorem for triangular skew-product
mappings on complete metric spaces (Hirsch–Pugh 1970; Vanderbauwhede 1989). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-factor Fiber Contraction Theorem**: for a contraction `f : X → X` on a nonempty
   complete metric space `X` and a family of uniform contractions `g x : Y → Y` on a nonempty
   complete metric space `Y`, the skew-product map `(x, y) ↦ (f x, g x y)` admits a unique
   fixed point `(xStar, yStar)`, and every orbit converges to `(xStar, yStar)` whenever
   `x ↦ g x yStar` is continuous at `xStar`.
2. **Finite-product ($n$-fold) Fiber Contraction Theorem**: for a triangular self-map
   `Γ : (∀ i : Fin (n + 1), Y i) → (∀ i : Fin (n + 1), Y i)` on a finite product of nonempty
   complete metric spaces that contracts uniformly in each fiber `Y k` (when coordinates `j < k`
   are held fixed), `Γ` has a unique fixed point `yStar` constructed recursively across
   coordinates `k = 0, ..., n`, and `Γ^[m] y → yStar` for every initial point `y` whenever `Γ` is
   fiber-continuous at `yStar`.
3. **Base case and sharpness**: the `n = 0` specialization recovers Banach contraction iteration
   convergence without an extra continuity hypothesis, while a discontinuous triangular shear map
   on `ℝ × ℝ` shows that fiber continuity cannot be omitted.

## Main definitions

- `Topology.fiberContractionMap`: two-factor triangular skew-product map `(x, y) ↦ (f x, g x y)`.
- `Topology.IsTriangularMap`: triangular coordinate dependence on finite products.
- `Topology.IsUniformFiberContraction`: uniform fiberwise Lipschitz contraction predicate.
- `Topology.IsFiberContinuousAt`: fiberwise continuity at a target point via prefix truncations.
- `Topology.fiberContractionFixedPoint`: recursively constructed fixed point of a uniform fiber
  contraction.
- `Topology.discontinuousShearFiberMap`: discontinuous triangular shear map on `ℝ × ℝ`.

## Main results

- `Topology.isFixedPt_fiberContractionMap_fixedPoint`,
  `Topology.eq_fixedPoint_of_isFixedPt_fiberContractionMap`,
  `Topology.existsUnique_fixedPoint_of_fiberContraction2`,
  `Topology.tendsto_iterate_of_fiberContraction2`,
  `Topology.tendsto_iterate_of_fiberContraction2_continuous`: existence, uniqueness, and global
  attractivity for the two-factor fiber contraction theorem.
- `Topology.isFixedPt_fiberContractionFixedPoint`,
  `Topology.eq_fiberContractionFixedPoint_of_isFixedPt`,
  `Topology.existsUnique_fixedPoint_of_fiberContraction`,
  `Topology.tendsto_iterate_of_fiberContraction`: existence, uniqueness, and global attractivity
  for the $n$-fold finite-product fiber contraction theorem.
- `Topology.tendsto_iterate_of_fiberContraction_zero`: unconditional convergence for `n = 0`.
- `Topology.existsUnique_fixedPoint_discontinuousShearFiberMap`,
  `Topology.iterate_discontinuousShearFiberMap`,
  `Topology.tendsto_iterate_discontinuousShearFiberMap`,
  `Topology.not_tendsto_iterate_of_discontinuous_fiberContraction`: sharpness counterexample on
  `ℝ × ℝ` showing necessity of fiber continuity.

## Implementation notes

- `Topology.fiberContractionFixedPoint` is defined recursively on prefixes via the private
  auxiliary `fiberContractionPrefix` and remains opaque outside this module, whereas the map and
  predicate definitions are marked `@[expose]` for definitional unfolding by callers.
- Global attractivity reduces coordinatewise to the private geometric-recurrence convergence
  helper `tendsto_zero_of_le_mul_add`.

## References

- M. W. Hirsch and C. C. Pugh, *Stable manifolds and hyperbolic sets*, Global Analysis
  (Proc. Sympos. Pure Math., Vol. XIV, Berkeley, CA, 1968), Amer. Math. Soc., Providence, RI,
  1970, pp. 133–163, `doi:10.1090/pspum/014/0271991`.
- A. Vanderbauwhede, *Centre manifolds, normal forms and elementary bifurcations*, Dynamics
  Reported, Vol. 2, Wiley/Teubner, 1989, pp. 89–169.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  `ISBN 978-1-4419-1805-5`, `doi:10.1007/978-0-387-21593-8`.
- E. Zeidler, *Nonlinear Functional Analysis and its Applications*, Springer, New York, 1986,
  `ISBN 978-1-4612-9323-1`, `doi:10.1007/978-1-4612-4838-5`.
* Liang Feng, Xiao Tang, *Higher regularity of solutions of an iterative functional equation*,
  arXiv:2604.14244 (2026) (source licensed under CC BY 4.0).

## Tags

fiber contraction theorem, skew-product map, triangular map, Banach fixed point, dynamical systems
-/

public section

namespace Topology

open Filter Function
open scoped Topology NNReal

universe u v

/-! ### Scalar Geometric-Recurrence Convergence Helper -/

private theorem tendsto_zero_of_le_mul_add {d ε : ℕ → ℝ}
    (hd : ∀ m, 0 ≤ d m) (hε : ∀ m, 0 ≤ ε m) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ m, d (m + 1) ≤ c * d m + ε m) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  -- Step 1: bound `ε m` by `δ = η * (1 - c) / 2` for `m ≥ N`
  set δ : ℝ := η * (1 - c) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε0 δ hδ
  have hε_le : ∀ m ≥ N, ε m ≤ δ := by
    intro m hm
    have hdist := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε m)] at hdist
    exact hdist.le
  -- Step 2: prove the geometric bound `d (N + k) ≤ c ^ k * d N + δ / (1 - c)` by induction
  have hbound : ∀ k : ℕ, d (N + k) ≤ c ^ k * d N + δ / (1 - c) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith [div_nonneg hδ.le h1c.le]
    | succ k ih =>
      have hk : d (N + (k + 1)) ≤ c * d (N + k) + ε (N + k) := by
        simpa only [Nat.add_assoc] using hstep (N + k)
      have hεk : ε (N + k) ≤ δ := hε_le (N + k) (Nat.le_add_right N k)
      calc
        d (N + (k + 1)) ≤ c * d (N + k) + ε (N + k) := hk
        _ ≤ c * (c ^ k * d N + δ / (1 - c)) + δ := by gcongr
        _ = c ^ (k + 1) * d N + δ / (1 - c) := by
          field_simp [h1c.ne']
          ring
  -- Step 3: combine `c ^ (m - N) * d N < η / 2` with `δ / (1 - c) = η / 2`
  have hpow : Tendsto (fun k : ℕ ↦ c ^ k * d N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (d N)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hpow (η / 2) (half_pos hη)
  refine ⟨N + K, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd m)]
  have hmN : N ≤ m := le_trans (Nat.le_add_right N K) hm
  have hkK : K ≤ m - N := Nat.le_sub_of_add_le' hm
  have hpow_lt : c ^ (m - N) * d N < η / 2 := by
    have hdist := hK (m - N) hkK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc0 _) (hd N))] at hdist
    exact hdist
  have hδ_div : δ / (1 - c) = η / 2 := by
    dsimp [δ]
    field_simp [h1c.ne']
  have hdm : d m ≤ c ^ (m - N) * d N + δ / (1 - c) := by
    simpa only [Nat.add_sub_of_le hmN] using hbound (m - N)
  linarith

/-! ### Two-Factor Fiber Contraction Theorem -/

/-- The triangular skew-product map $(x, y) \mapsto (f(x), g(x, y))$ on $X \times Y$ induced
by a base self-map $f : X \to X$ and a fiber family $g : X \to Y \to Y$. -/
@[expose] def fiberContractionMap {X : Type u} {Y : Type v} (f : X → X) (g : X → Y → Y)
    (p : X × Y) : X × Y :=
  (f p.1, g p.1 p.2)

/-- Unfolding lemma for `fiberContractionMap`. -/
theorem fiberContractionMap_def {X : Type u} {Y : Type v} (f : X → X) (g : X → Y → Y)
    (p : X × Y) :
    fiberContractionMap f g p = (f p.1, g p.1 p.2) :=
  rfl

@[simp, grind =]
theorem fiberContractionMap_apply {X : Type u} {Y : Type v} (f : X → X) (g : X → Y → Y)
    (x : X) (y : Y) :
    fiberContractionMap f g (x, y) = (f x, g x y) :=
  rfl

@[simp, grind =]
theorem fiberContractionMap_fst {X : Type u} {Y : Type v} (f : X → X) (g : X → Y → Y)
    (p : X × Y) :
    (fiberContractionMap f g p).1 = f p.1 :=
  rfl

@[simp, grind =]
theorem fiberContractionMap_snd {X : Type u} {Y : Type v} (f : X → X) (g : X → Y → Y)
    (p : X × Y) :
    (fiberContractionMap f g p).2 = g p.1 p.2 :=
  rfl

@[simp]
theorem iterate_fiberContractionMap_fst {X : Type u} {Y : Type v} (f : X → X) (g : X → Y → Y)
    (m : ℕ) (p : X × Y) :
    ((fiberContractionMap f g)^[m] p).1 = f^[m] p.1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iterate_succ_apply', ih]

/-- One-step recurrence for the second coordinate of iterates of `fiberContractionMap`. -/
theorem iterate_fiberContractionMap_snd_succ {X : Type u} {Y : Type v} (f : X → X)
    (g : X → Y → Y) (m : ℕ) (p : X × Y) :
    ((fiberContractionMap f g)^[m + 1] p).2 =
      g (f^[m] p.1) (((fiberContractionMap f g)^[m] p).2) := by
  rw [iterate_succ_apply', fiberContractionMap_snd, iterate_fiberContractionMap_fst]

/-- The pair $(x_*, y_*)$ with $x_* = \mathrm{fixedPoint}(f)$ and
$y_* = \mathrm{fixedPoint}(g(x_*))$ is a fixed point of $(x, y) \mapsto (f(x), g(x, y))$. -/
theorem isFixedPt_fiberContractionMap_fixedPoint
    {X : Type u} {Y : Type v} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {c₁ c₂ : ℝ≥0} {f : X → X} {g : X → Y → Y}
    (hf : ContractingWith c₁ f) (hg : ∀ x : X, ContractingWith c₂ (g x)) :
    IsFixedPt (fiberContractionMap f g)
      (hf.fixedPoint f, (hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f))) :=
  Prod.ext hf.fixedPoint_isFixedPt (hg (hf.fixedPoint f)).fixedPoint_isFixedPt

/-- Every fixed point of $(x, y) \mapsto (f(x), g(x, y))$ equals
$(\mathrm{fixedPoint}(f), \mathrm{fixedPoint}(g(\mathrm{fixedPoint}(f))))$. -/
theorem eq_fixedPoint_of_isFixedPt_fiberContractionMap
    {X : Type u} {Y : Type v} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {c₁ c₂ : ℝ≥0} {f : X → X} {g : X → Y → Y}
    (hf : ContractingWith c₁ f) (hg : ∀ x : X, ContractingWith c₂ (g x))
    {p : X × Y} (hp : IsFixedPt (fiberContractionMap f g) p) :
    p = (hf.fixedPoint f, (hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f))) := by
  have hx : p.1 = hf.fixedPoint f := hf.fixedPoint_unique (congrArg Prod.fst hp)
  refine Prod.ext hx ?_
  have hy : IsFixedPt (g (hf.fixedPoint f)) p.2 := by
    have h2 : g p.1 p.2 = p.2 := congrArg Prod.snd hp
    rwa [hx] at h2
  exact (hg (hf.fixedPoint f)).fixedPoint_unique hy

/-- **Two-Factor Fiber Contraction Theorem (Existence and Uniqueness)**: if $f : X \to X$ is a
contraction on a nonempty complete metric space $X$ and $g(x, \cdot) : Y \to Y$ is a contraction
on a nonempty complete metric space $Y$ for every $x \in X$, then
$(x, y) \mapsto (f(x), g(x, y))$ has a unique fixed point in $X \times Y$, given explicitly by
$(x_*, y_*) = (\mathrm{fixedPoint}(f), \mathrm{fixedPoint}(g(x_*)))$. -/
theorem existsUnique_fixedPoint_of_fiberContraction2
    {X : Type u} {Y : Type v} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {c₁ c₂ : ℝ≥0} {f : X → X} {g : X → Y → Y}
    (hf : ContractingWith c₁ f) (hg : ∀ x : X, ContractingWith c₂ (g x)) :
    ∃! p : X × Y, IsFixedPt (fiberContractionMap f g) p :=
  ⟨(hf.fixedPoint f, (hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f))),
    isFixedPt_fiberContractionMap_fixedPoint hf hg,
    fun _ hp ↦ eq_fixedPoint_of_isFixedPt_fiberContractionMap hf hg hp⟩

/-- **Two-Factor Fiber Contraction Theorem (Global Attractivity)**: if $f : X \to X$ is a
contraction on a nonempty complete metric space $X$, $g(x, \cdot) : Y \to Y$ is a uniform
$c_2$-contraction on a nonempty complete metric space $Y$ for every $x \in X$, and
$x \mapsto g(x, y_*)$ is continuous at $x_* = \mathrm{fixedPoint}(f)$ where
$y_* = \mathrm{fixedPoint}(g(x_*))$, then every orbit of $(x, y) \mapsto (f(x), g(x, y))$
converges to $(x_*, y_*)$. -/
theorem tendsto_iterate_of_fiberContraction2
    {X : Type u} {Y : Type v} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {c₁ c₂ : ℝ≥0} {f : X → X} {g : X → Y → Y}
    (hf : ContractingWith c₁ f) (hg : ∀ x : X, ContractingWith c₂ (g x))
    (hcont : ContinuousAt
      (fun x ↦ g x ((hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f))))
      (hf.fixedPoint f))
    (p : X × Y) :
    Tendsto (fun m ↦ (fiberContractionMap f g)^[m] p) atTop
      (𝓝 (hf.fixedPoint f, (hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f)))) := by
  set xStar : X := hf.fixedPoint f
  set yStar : Y := (hg xStar).fixedPoint (g xStar)
  have hyStar : g xStar yStar = yStar := (hg xStar).fixedPoint_isFixedPt
  have hx_tendsto : Tendsto (fun m ↦ ((fiberContractionMap f g)^[m] p).1) atTop (𝓝 xStar) := by
    simpa only [iterate_fiberContractionMap_fst] using hf.tendsto_iterate_fixedPoint p.1
  rw [nhds_prod_eq, tendsto_prod_iff']
  refine ⟨hx_tendsto, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hε0 : Tendsto (fun m ↦ dist (g (f^[m] p.1) yStar) yStar) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun m ↦ g (f^[m] p.1) yStar) atTop (𝓝 (g xStar yStar)) :=
      hcont.tendsto.comp (hf.tendsto_iterate_fixedPoint p.1)
    rw [hyStar] at hcomp
    exact tendsto_iff_dist_tendsto_zero.1 hcomp
  have hc2 : (c₂ : ℝ) < 1 := NNReal.coe_lt_one.2 (hg xStar).1
  refine tendsto_zero_of_le_mul_add (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg)
    c₂.coe_nonneg hc2 (fun m ↦ ?_) hε0
  rw [iterate_fiberContractionMap_snd_succ]
  calc
    dist (g (f^[m] p.1) (((fiberContractionMap f g)^[m] p).2)) yStar
      ≤ dist (g (f^[m] p.1) (((fiberContractionMap f g)^[m] p).2)) (g (f^[m] p.1) yStar) +
          dist (g (f^[m] p.1) yStar) yStar := dist_triangle _ _ _
    _ ≤ (c₂ : ℝ) * dist (((fiberContractionMap f g)^[m] p).2) yStar +
          dist (g (f^[m] p.1) yStar) yStar := by
      gcongr
      exact (hg (f^[m] p.1)).dist_le_mul _ _

/-- Convenience corollary of `tendsto_iterate_of_fiberContraction2` when
$x \mapsto g(x, y_*)$ is globally continuous on $X$. -/
theorem tendsto_iterate_of_fiberContraction2_continuous
    {X : Type u} {Y : Type v} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {c₁ c₂ : ℝ≥0} {f : X → X} {g : X → Y → Y}
    (hf : ContractingWith c₁ f) (hg : ∀ x : X, ContractingWith c₂ (g x))
    (hcont : Continuous
      (fun x ↦ g x ((hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f)))))
    (p : X × Y) :
    Tendsto (fun m ↦ (fiberContractionMap f g)^[m] p) atTop
      (𝓝 (hf.fixedPoint f, (hg (hf.fixedPoint f)).fixedPoint (g (hf.fixedPoint f)))) :=
  tendsto_iterate_of_fiberContraction2 hf hg hcont.continuousAt p

/-! ### Finite-Product ($n$-Fold) Fiber Contraction Theorem -/

/-- A self-map $\Gamma : (\prod_{i=0}^n Y_i) \to (\prod_{i=0}^n Y_i)$ is *triangular* if for
every $k \in \mathrm{Fin}(n+1)$, the $k$-th output coordinate $(\Gamma u)_k$ depends only on
the coordinates $u_j$ with $j \le k$. -/
@[expose] def IsTriangularMap {n : ℕ} {Y : Fin (n + 1) → Type u}
    (Γ : (∀ i, Y i) → (∀ i, Y i)) : Prop :=
  ∀ (k : Fin (n + 1)) (u v : ∀ i, Y i), (∀ j ≤ k, u j = v j) → Γ u k = Γ v k

theorem isTriangularMap_iff {n : ℕ} {Y : Fin (n + 1) → Type u}
    {Γ : (∀ i, Y i) → (∀ i, Y i)} :
    IsTriangularMap Γ ↔
      ∀ (k : Fin (n + 1)) (u v : ∀ i, Y i), (∀ j ≤ k, u j = v j) → Γ u k = Γ v k :=
  Iff.rfl

/-- A self-map $\Gamma : (\prod_{i=0}^n Y_i) \to (\prod_{i=0}^n Y_i)$ is a *uniform fiber
contraction* with factor $\gamma \in \mathbb{R}_{\ge 0}$ if for every $k \in \mathrm{Fin}(n+1)$
and all $u, v$ agreeing on all coordinates $j < k$, we have
$d((\Gamma u)_k, (\Gamma v)_k) \le \gamma \, d(u_k, v_k)$. -/
@[expose] def IsUniformFiberContraction {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, PseudoMetricSpace (Y i)] (γ : ℝ≥0) (Γ : (∀ i, Y i) → (∀ i, Y i)) : Prop :=
  ∀ (k : Fin (n + 1)) (u v : ∀ i, Y i), (∀ j < k, u j = v j) →
    dist (Γ u k) (Γ v k) ≤ γ * dist (u k) (v k)

theorem isUniformFiberContraction_iff {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, PseudoMetricSpace (Y i)] {γ : ℝ≥0} {Γ : (∀ i, Y i) → (∀ i, Y i)} :
    IsUniformFiberContraction γ Γ ↔
      ∀ (k : Fin (n + 1)) (u v : ∀ i, Y i), (∀ j < k, u j = v j) →
        dist (Γ u k) (Γ v k) ≤ γ * dist (u k) (v k) :=
  Iff.rfl

/-- Over metric spaces, every uniform fiber contraction is automatically triangular: if $u$ and
$v$ agree on all coordinates $j \le k$, then $d((\Gamma u)_k, (\Gamma v)_k) = 0$. -/
theorem IsUniformFiberContraction.isTriangularMap {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] {γ : ℝ≥0} {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ) : IsTriangularMap Γ := by
  intro k u v huv
  have hdist : dist (Γ u k) (Γ v k) ≤ (γ : ℝ) * dist (u k) (v k) :=
    hufc k u v fun j hj ↦ huv j (le_of_lt hj)
  rw [huv k le_rfl, dist_self, mul_zero] at hdist
  exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)

/-- A self-map $\Gamma : (\prod_{i=0}^n Y_i) \to (\prod_{i=0}^n Y_i)$ is *fiber-continuous at*
$y_* \in \prod_{i=0}^n Y_i$ if for every $k \in \mathrm{Fin}(n+1)$, the map
$u \mapsto \Gamma(\mathrm{trunc}_k(u, y_*))_k$ is continuous, where
$\mathrm{trunc}_k(u, y_*)_j = u_j$ for $j < k$ and $y_{*,j}$ for $j \ge k$. -/
@[expose] def IsFiberContinuousAt {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (Y i)] (Γ : (∀ i, Y i) → (∀ i, Y i))
    (yStar : ∀ i, Y i) : Prop :=
  ∀ k : Fin (n + 1),
    Continuous (fun u : ∀ i, Y i ↦ Γ (fun j ↦ if j < k then u j else yStar j) k)

theorem isFiberContinuousAt_iff {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (Y i)] {Γ : (∀ i, Y i) → (∀ i, Y i)} {yStar : ∀ i, Y i} :
    IsFiberContinuousAt Γ yStar ↔
      ∀ k : Fin (n + 1),
        Continuous (fun u : ∀ i, Y i ↦ Γ (fun j ↦ if j < k then u j else yStar j) k) :=
  Iff.rfl

private noncomputable def fiberSliceExtend {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, Nonempty (Y i)]
    (k : Fin (n + 1)) (prefixVals : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
    (z : Y k) (j : Fin (n + 1)) : Y j :=
  if h : j.val < k.val then
    prefixVals ⟨j.val, h⟩
  else if hEq : j = k then
    hEq ▸ z
  else
    Classical.arbitrary (Y j)

private theorem fiberSliceExtend_lt {n : ℕ} {Y : Fin (n + 1) → Type u} [∀ i, Nonempty (Y i)]
    (k : Fin (n + 1)) (prefixVals : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
    (z : Y k) {j : Fin (n + 1)} (hj : j < k) :
    fiberSliceExtend k prefixVals z j = prefixVals ⟨j.val, hj⟩ := by
  simp [fiberSliceExtend, hj]

private theorem fiberSliceExtend_self {n : ℕ} {Y : Fin (n + 1) → Type u} [∀ i, Nonempty (Y i)]
    (k : Fin (n + 1)) (prefixVals : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
    (z : Y k) :
    fiberSliceExtend k prefixVals z k = z := by
  simp [fiberSliceExtend]

private noncomputable def fiberSliceMap {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, Nonempty (Y i)]
    (Γ : (∀ i, Y i) → (∀ i, Y i)) (k : Fin (n + 1))
    (prefixVals : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) (z : Y k) : Y k :=
  Γ (fiberSliceExtend k prefixVals z) k

private theorem contractingWith_fiberSliceMap
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ) (k : Fin (n + 1))
    (prefixVals : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :
    ContractingWith γ (fiberSliceMap Γ k prefixVals) := by
  refine ⟨hγ, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  have hagree :
      ∀ j < k, fiberSliceExtend k prefixVals z₁ j = fiberSliceExtend k prefixVals z₂ j := by
    intro j hj
    rw [fiberSliceExtend_lt k prefixVals z₁ hj, fiberSliceExtend_lt k prefixVals z₂ hj]
  have hdist := hufc k (fiberSliceExtend k prefixVals z₁) (fiberSliceExtend k prefixVals z₂) hagree
  simpa only [fiberSliceMap, fiberSliceExtend_self] using hdist

private noncomputable def fiberContractionPrefix
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ) :
    (m : ℕ) → (hm : m ≤ n + 1) → ∀ j : Fin m, Y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  | 0, _, j => Fin.elim0 j
  | m + 1, hm, j =>
    let prev := fiberContractionPrefix hγ hufc m (Nat.le_of_succ_le hm)
    let k : Fin (n + 1) := ⟨m, hm⟩
    let zk : Y k :=
      (contractingWith_fiberSliceMap hγ hufc k prev).fixedPoint (fiberSliceMap Γ k prev)
    if h : j.val < m then
      prev ⟨j.val, h⟩
    else
      (by
        have hEq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin (n + 1)) = k :=
          Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt h)
        exact hEq ▸ zk)

private theorem fiberContractionPrefix_lt
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ)
    {m : ℕ} (hm : m + 1 ≤ n + 1) {j : Fin (m + 1)} (hj : j.val < m) :
    fiberContractionPrefix hγ hufc (m + 1) hm j =
      fiberContractionPrefix hγ hufc m (Nat.le_of_succ_le hm) ⟨j.val, hj⟩ := by
  simp [fiberContractionPrefix, hj]

private theorem fiberContractionPrefix_self
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ)
    {m : ℕ} (hm : m + 1 ≤ n + 1) :
    fiberContractionPrefix hγ hufc (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      (contractingWith_fiberSliceMap hγ hufc ⟨m, hm⟩
        (fiberContractionPrefix hγ hufc m (Nat.le_of_succ_le hm))).fixedPoint
        (fiberSliceMap Γ ⟨m, hm⟩ (fiberContractionPrefix hγ hufc m (Nat.le_of_succ_le hm))) := by
  simp [fiberContractionPrefix]

private theorem fiberContractionPrefix_ext
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ n + 1) (j : Fin m₁) :
    fiberContractionPrefix hγ hufc m₂ hm₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ =
      fiberContractionPrefix hγ hufc m₁ (Nat.le_trans hle hm₂) j := by
  induction hle with
  | refl => rfl
  | @step m₂ hle ih =>
    rw [fiberContractionPrefix_lt hγ hufc hm₂ (Nat.lt_of_lt_of_le j.isLt hle), ih]

/-- The canonical fixed point $y_* \in \prod_{i=0}^n Y_i$ of a uniform fiber contraction $\Gamma$,
constructed recursively on $k = 0, 1, \dots, n$ as the unique fixed point of the $k$-th fiber
slice map given the previously determined coordinates $(y_{*,0}, \dots, y_{*,k-1})$. -/
noncomputable def fiberContractionFixedPoint
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ) : ∀ i, Y i :=
  fiberContractionPrefix hγ hufc (n + 1) le_rfl

private theorem fiberContractionFixedPoint_eq_fixedPoint_slice
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ) (k : Fin (n + 1)) :
    fiberContractionFixedPoint hγ hufc k =
      (contractingWith_fiberSliceMap hγ hufc k
        (fun j : Fin k.val ↦
          fiberContractionFixedPoint hγ hufc ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)).fixedPoint
        (fiberSliceMap Γ k
          (fun j : Fin k.val ↦ fiberContractionFixedPoint hγ hufc ⟨j.val,
            Nat.lt_trans j.isLt k.isLt⟩)) := by
  rcases k with ⟨m, hm⟩
  have hprefix :
      (fun j : Fin m ↦ fiberContractionFixedPoint hγ hufc ⟨j.val, Nat.lt_trans j.isLt hm⟩) =
        fiberContractionPrefix hγ hufc m (Nat.le_of_lt hm) := by
    funext j
    dsimp only [fiberContractionFixedPoint]
    exact fiberContractionPrefix_ext hγ hufc (Nat.le_of_lt hm) le_rfl j
  have hself :
      fiberContractionFixedPoint hγ hufc ⟨m, hm⟩ =
        fiberContractionPrefix hγ hufc (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ := by
    simpa only [fiberContractionFixedPoint] using
      fiberContractionPrefix_ext hγ hufc hm le_rfl ⟨m, Nat.lt_succ_self m⟩
  rw [hself, fiberContractionPrefix_self, ← hprefix]

/-- For a triangular uniform fiber contraction $\Gamma$ with factor $\gamma < 1$, the recursively
constructed point `fiberContractionFixedPoint` is a fixed point of $\Gamma$. -/
theorem isFixedPt_fiberContractionFixedPoint
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (htri : IsTriangularMap Γ) (hufc : IsUniformFiberContraction γ Γ) :
    IsFixedPt Γ (fiberContractionFixedPoint hγ hufc) := by
  funext k
  set yStar := fiberContractionFixedPoint hγ hufc
  set pref : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ :=
    fun j ↦ yStar ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  have hk_fixed : IsFixedPt (fiberSliceMap Γ k pref) (yStar k) := by
    rw [show yStar k = (contractingWith_fiberSliceMap hγ hufc k pref).fixedPoint
      (fiberSliceMap Γ k pref) from fiberContractionFixedPoint_eq_fixedPoint_slice hγ hufc k]
    exact (contractingWith_fiberSliceMap hγ hufc k pref).fixedPoint_isFixedPt
  have hagree : ∀ j ≤ k, yStar j = fiberSliceExtend k pref (yStar k) j := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [fiberSliceExtend_lt k pref (yStar k) hlt]
    · rw [fiberSliceExtend_self]
  calc
    Γ yStar k = Γ (fiberSliceExtend k pref (yStar k)) k := htri k _ _ hagree
    _ = fiberSliceMap Γ k pref (yStar k) := rfl
    _ = yStar k := hk_fixed

/-- Any fixed point of a triangular uniform fiber contraction $\Gamma$ with factor $\gamma < 1$
coincides with `fiberContractionFixedPoint`. -/
theorem eq_fiberContractionFixedPoint_of_isFixedPt
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (htri : IsTriangularMap Γ) (hufc : IsUniformFiberContraction γ Γ)
    {y : ∀ i, Y i} (hy : IsFixedPt Γ y) :
    y = fiberContractionFixedPoint hγ hufc := by
  set yStar := fiberContractionFixedPoint hγ hufc
  have hcoord : ∀ (m : ℕ) (hm : m < n + 1), y ⟨m, hm⟩ = yStar ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let k : Fin (n + 1) := ⟨m, hm⟩
      let pref : ∀ j : Fin k.val, Y ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ :=
        fun j ↦ yStar ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      have hagree : ∀ j ≤ k, y j = fiberSliceExtend k pref (y k) j := by
        intro j hj
        rcases lt_or_eq_of_le hj with hlt | rfl
        · rw [fiberSliceExtend_lt k pref (y k) hlt]
          exact ih j.val hlt (Nat.lt_trans hlt k.isLt)
        · rw [fiberSliceExtend_self]
      have hslice_fixed : IsFixedPt (fiberSliceMap Γ k pref) (y k) := by
        calc
          fiberSliceMap Γ k pref (y k) = Γ (fiberSliceExtend k pref (y k)) k := rfl
          _ = Γ y k := (htri k _ _ hagree).symm
          _ = y k := congrFun hy k
      calc
        y k = (contractingWith_fiberSliceMap hγ hufc k pref).fixedPoint
            (fiberSliceMap Γ k pref) :=
          (contractingWith_fiberSliceMap hγ hufc k pref).fixedPoint_unique hslice_fixed
        _ = yStar k := (fiberContractionFixedPoint_eq_fixedPoint_slice hγ hufc k).symm
  funext k
  exact hcoord k.val k.isLt

/-- **Finite-Product Fiber Contraction Theorem (Existence and Uniqueness)**: every triangular
uniform fiber contraction $\Gamma : (\prod_{i=0}^n Y_i) \to (\prod_{i=0}^n Y_i)$ with factor
$\gamma < 1$ on a finite product of nonempty complete metric spaces admits a unique fixed point.
-/
theorem existsUnique_fixedPoint_of_fiberContraction
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (htri : IsTriangularMap Γ) (hufc : IsUniformFiberContraction γ Γ) :
    ∃! y : ∀ i, Y i, IsFixedPt Γ y :=
  ⟨fiberContractionFixedPoint hγ hufc,
    isFixedPt_fiberContractionFixedPoint hγ htri hufc,
    fun _ hy ↦ eq_fiberContractionFixedPoint_of_isFixedPt hγ htri hufc hy⟩

/-- **Finite-Product Fiber Contraction Theorem (Global Attractivity)**: if
$\Gamma : (\prod_{i=0}^n Y_i) \to (\prod_{i=0}^n Y_i)$ is a triangular uniform fiber
contraction with factor $\gamma < 1$ on a finite product of nonempty complete metric spaces and
$\Gamma$ is fiber-continuous at its unique fixed point $y_*$, then $\Gamma^{[m]}(y) \to y_*$
as $m \to \infty$ for every initial point $y \in \prod_{i=0}^n Y_i$. -/
theorem tendsto_iterate_of_fiberContraction
    {n : ℕ} {Y : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (htri : IsTriangularMap Γ) (hufc : IsUniformFiberContraction γ Γ)
    (hcont : IsFiberContinuousAt Γ (fiberContractionFixedPoint hγ hufc))
    (y : ∀ i, Y i) :
    Tendsto (fun m ↦ Γ^[m] y) atTop (𝓝 (fiberContractionFixedPoint hγ hufc)) := by
  set yStar := fiberContractionFixedPoint hγ hufc
  have hyStar : IsFixedPt Γ yStar := isFixedPt_fiberContractionFixedPoint hγ htri hufc
  rw [tendsto_pi_nhds]
  -- Step 1: prove convergence on each coordinate `idx` by strong induction
  have hcoord : ∀ (idx : ℕ) (hidx : idx < n + 1),
      Tendsto (fun m ↦ (Γ^[m] y) ⟨idx, hidx⟩) atTop (𝓝 (yStar ⟨idx, hidx⟩)) := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hidx
      let k : Fin (n + 1) := ⟨idx, hidx⟩
      let trunc : (∀ i, Y i) → (∀ i, Y i) := fun w j ↦ if j < k then w j else yStar j
      have htrunc_idem : ∀ w, trunc (trunc w) = trunc w := by
        intro w
        funext j
        by_cases hj : j < k <;> simp [trunc, hj]
      have htrunc_yStar : trunc yStar = yStar := by
        funext j
        simp [trunc]
      -- Step 2: show truncated iterates `trunc (Γ^[m] y)` converge to `yStar`
      have htrunc_tendsto : Tendsto (fun m ↦ trunc (Γ^[m] y)) atTop (𝓝 yStar) := by
        rw [tendsto_pi_nhds]
        intro j
        by_cases hj : j < k
        · simpa only [trunc, hj, ↓reduceIte] using ih j.val hj (Nat.lt_trans hj k.isLt)
        · simpa only [trunc, hj, ↓reduceIte] using tendsto_const_nhds
      -- Step 3: combine fiber continuity at `yStar` with `tendsto_zero_of_le_mul_add`
      have hcont_k : Continuous (fun w : ∀ i, Y i ↦ Γ (trunc w) k) := hcont k
      have hε_tendsto :
          Tendsto (fun m ↦ dist (Γ (trunc (Γ^[m] y)) k) (yStar k)) atTop (𝓝 0) := by
        have hcomp :
            Tendsto (fun m ↦ Γ (trunc (trunc (Γ^[m] y))) k) atTop (𝓝 (Γ (trunc yStar) k)) :=
          hcont_k.continuousAt.tendsto.comp htrunc_tendsto
        simp only [htrunc_idem, htrunc_yStar, congrFun hyStar k] at hcomp
        exact tendsto_iff_dist_tendsto_zero.1 hcomp
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_zero_of_le_mul_add (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg)
        γ.coe_nonneg (NNReal.coe_lt_one.2 hγ) (fun m ↦ ?_) hε_tendsto
      have hagree : ∀ j < k, (Γ^[m] y) j = trunc (Γ^[m] y) j := by
        intro j hj
        simp [trunc, hj]
      have hcontr := hufc k (Γ^[m] y) (trunc (Γ^[m] y)) hagree
      have htrunc_k : trunc (Γ^[m] y) k = yStar k := by
        simp [trunc]
      rw [htrunc_k] at hcontr
      rw [iterate_succ_apply']
      calc
        dist (Γ (Γ^[m] y) k) (yStar k)
          ≤ dist (Γ (Γ^[m] y) k) (Γ (trunc (Γ^[m] y)) k) +
              dist (Γ (trunc (Γ^[m] y)) k) (yStar k) := dist_triangle _ _ _
        _ ≤ (γ : ℝ) * dist ((Γ^[m] y) k) (yStar k) +
              dist (Γ (trunc (Γ^[m] y)) k) (yStar k) := by gcongr
  intro k
  exact hcoord k.val k.isLt

/-! ### Base Case ($n = 0$) and Discontinuous-Fiber Sharpness Counterexample -/

/-- **Base Case ($n = 0$)**: on a single factor $Y_0$ ($n = 0$), every uniform fiber contraction
with factor $\gamma < 1$ is automatically triangular and fiber-continuous, so its iterates converge
globally to `fiberContractionFixedPoint` without any auxiliary continuity hypothesis. -/
theorem tendsto_iterate_of_fiberContraction_zero
    {Y : Fin 1 → Type u}
    [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, Nonempty (Y i)]
    {γ : ℝ≥0} (hγ : γ < 1) {Γ : (∀ i, Y i) → (∀ i, Y i)}
    (hufc : IsUniformFiberContraction γ Γ) (y : ∀ i, Y i) :
    Tendsto (fun m ↦ Γ^[m] y) atTop (𝓝 (fiberContractionFixedPoint hγ hufc)) := by
  have hcont : IsFiberContinuousAt Γ (fiberContractionFixedPoint hγ hufc) := by
    intro k
    have hconst : (fun u : ∀ i, Y i ↦
        Γ (fun j ↦ if j < k then u j else fiberContractionFixedPoint hγ hufc j) k) =
        fun _ ↦ Γ (fiberContractionFixedPoint hγ hufc) k := by
      funext u
      congr 1
      funext j
      have hnotlt : ¬ (j < k) := by
        rw [Fin.eq_zero j, Fin.eq_zero k]
        exact lt_irrefl 0
      simp only [hnotlt, ↓reduceIte]
    rw [hconst]
    exact continuous_const
  exact tendsto_iterate_of_fiberContraction hγ hufc.isTriangularMap hufc hcont y

/-- Discontinuous triangular shear map on $\mathbb{R} \times \mathbb{R}$ given by
$T(x, y) = (x / 2, y / 2 + \mathbf{1}_{x \ne 0})$, which contracts uniformly by $1 / 2$ in both
the base and every fiber while having a jump discontinuity along $\{0\} \times \mathbb{R}$. -/
@[expose] noncomputable def discontinuousShearFiberMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / 2, p.2 / 2 + if p.1 = 0 then 0 else 1)

/-- Unfolding lemma for `discontinuousShearFiberMap`. -/
theorem discontinuousShearFiberMap_def (p : ℝ × ℝ) :
    discontinuousShearFiberMap p = (p.1 / 2, p.2 / 2 + if p.1 = 0 then 0 else 1) :=
  rfl

@[simp, grind =]
theorem discontinuousShearFiberMap_apply (x y : ℝ) :
    discontinuousShearFiberMap (x, y) = (x / 2, y / 2 + if x = 0 then 0 else 1) :=
  rfl

/-- The base map $x \mapsto x / 2$ of `discontinuousShearFiberMap` is a $(1 / 2)$-contraction on
$\mathbb{R}$. -/
theorem contractingWith_discontinuousShearFiberMap_fst :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  have h : |x₁ / 2 - x₂ / 2| = (1 / 2 : ℝ) * |x₁ - x₂| := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [h]
  norm_num

/-- Every fiber map $y \mapsto y / 2 + \mathbf{1}_{x \ne 0}$ of `discontinuousShearFiberMap` is a
$(1 / 2)$-contraction on $\mathbb{R}$ uniformly in $x \in \mathbb{R}$. -/
theorem contractingWith_discontinuousShearFiberMap_snd (x : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (fun y : ℝ ↦ y / 2 + if x = 0 then 0 else 1) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  have h : |(y₁ / 2 + if x = 0 then 0 else 1) - (y₂ / 2 + if x = 0 then 0 else 1)| =
      (1 / 2 : ℝ) * |y₁ - y₂| := by
    have hsub : (y₁ / 2 + if x = 0 then 0 else 1) - (y₂ / 2 + if x = 0 then 0 else 1) =
        (y₁ - y₂) / 2 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [h]
  norm_num

/-- The origin $(0, 0)$ is a fixed point of `discontinuousShearFiberMap`. -/
theorem isFixedPt_discontinuousShearFiberMap_zero :
    IsFixedPt discontinuousShearFiberMap (0, 0) := by
  simp [IsFixedPt]

/-- Every fixed point of `discontinuousShearFiberMap` is $(0, 0)$. -/
theorem eq_zero_of_isFixedPt_discontinuousShearFiberMap {p : ℝ × ℝ}
    (hp : IsFixedPt discontinuousShearFiberMap p) : p = (0, 0) := by
  have hx : p.1 = 0 := by
    have h1 : p.1 / 2 = p.1 := congrArg Prod.fst hp
    linarith
  have hy : p.2 = 0 := by
    have h2 : p.2 / 2 + (if p.1 = 0 then 0 else 1) = p.2 := congrArg Prod.snd hp
    simp only [hx, ↓reduceIte, add_zero] at h2
    linarith
  exact Prod.ext hx hy

/-- `discontinuousShearFiberMap` has a unique fixed point in $\mathbb{R} \times \mathbb{R}$,
namely $(0, 0)$. -/
theorem existsUnique_fixedPoint_discontinuousShearFiberMap :
    ∃! p : ℝ × ℝ, IsFixedPt discontinuousShearFiberMap p :=
  ⟨(0, 0), isFixedPt_discontinuousShearFiberMap_zero,
    fun _ hp ↦ eq_zero_of_isFixedPt_discontinuousShearFiberMap hp⟩

/-- Closed-form formula for the $m$-th iterate of `discontinuousShearFiberMap` starting from
$(1, 0)$. -/
theorem iterate_discontinuousShearFiberMap (m : ℕ) :
    discontinuousShearFiberMap^[m] (1, 0) = ((1 / 2 : ℝ) ^ m, 2 - 2 * (1 / 2 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', ih, discontinuousShearFiberMap_apply]
    have hne : (1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    simp only [hne, ↓reduceIte]
    refine Prod.ext ?_ ?_ <;> ring

/-- Starting from $(1, 0)$, the iterates of `discontinuousShearFiberMap` converge to $(0, 2)$
rather than to the unique fixed point $(0, 0)$. -/
theorem tendsto_iterate_discontinuousShearFiberMap :
    Tendsto (fun m ↦ discontinuousShearFiberMap^[m] (1, 0)) atTop (𝓝 (0, 2)) := by
  simp_rw [iterate_discontinuousShearFiberMap]
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine Tendsto.prodMk_nhds hpow ?_
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)

/-- **Sharpness of Fiber Continuity**: `discontinuousShearFiberMap` is a triangular uniform
$(1 / 2)$-fiber contraction on $\mathbb{R} \times \mathbb{R}$ with unique fixed point $(0, 0)$,
yet its orbit starting at $(1, 0)$ does not converge to $(0, 0)$. -/
theorem not_tendsto_iterate_of_discontinuous_fiberContraction :
    ¬ Tendsto (fun m ↦ discontinuousShearFiberMap^[m] (1, 0)) atTop (𝓝 (0, 0)) := by
  intro h0
  have heq : ((0 : ℝ), (2 : ℝ)) = (0, 0) :=
    tendsto_nhds_unique tendsto_iterate_discontinuousShearFiberMap h0
  have h20 : (2 : ℝ) = 0 := congrArg Prod.snd heq
  norm_num at h20

end Topology

end
