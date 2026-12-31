module

public import PaperLib.Topology.FixedPoint.MeirKeeler

/-!
# Boyd–Wong Contractions and Dhage $\mathcal{D}$-Lipschitzian Operators

The continuous-control form of Boyd–Wong contractions on pseudometric, metric, complete, and
closed-subset domains, their embedding into Meir–Keeler contractions, Dhage's monotone
$\mathcal{D}$-functions, $\mathcal{D}$-Lipschitzian operators, and nonlinear contractions bridging
`LipschitzWith`, `ContractingWith`,
`IsPhiContraction`, and `IsBoydWongContraction`, together with an adapted non-monotone quadratic
separating witness on $[0, 1]$.

Boyd and Wong's original Theorem 1 (1969, p. 459) only requires upper semicontinuity from the
right on the closure of the set of distances. This module follows the more restrictive
continuous-control formulation of Ben Amara, Berenguer, and Jeribi (2022, Theorem 1).
The quadratic witness below is inspired by Boyd and Wong (1969, Remark 3, p. 462), but uses
a different coefficient, control function, and simpler space.

## Main declarations

- `IsBoydWongFunction`, `isBoydWongFunction_def`, `isBoydWongFunction_iff`,
  `IsBoydWongFunction.map_zero`, `IsBoydWongFunction.apply_le_self`,
  `IsBoydWongFunction.tendsto_iterate_of_nonneg`, `IsBoydWongContraction`,
  `isBoydWongContraction_def`, `isBoydWongContraction_iff`, `IsBoydWongContractionOn`,
  `isBoydWongContractionOn_def`, `isBoydWongContractionOn_iff`,
  `IsBoydWongContractionOn.restrict`, `isBoydWongContractionOn_iff_restrict`: Boyd–Wong control
  functions (without monotonicity) and global/invariant-subset Boyd–Wong contractions.
- `IsBoydWongContraction.isMeirKeelerContraction`, `IsBoydWongContraction.lipschitzWith_one`,
  `IsBoydWongContraction.uniformContinuous`, `IsBoydWongContraction.continuous`,
  `IsBoydWongContraction.cauchySeq_iterate`, `IsBoydWongContraction.eq_of_isFixedPt`,
  `IsBoydWongContraction.existsUnique_fixedPt`, `IsBoydWongContraction.fixedPoint`,
  `IsBoydWongContraction.fixedPoint_def`, `IsBoydWongContraction.isFixedPt_fixedPoint`,
  `IsBoydWongContraction.eq_fixedPoint_of_isFixedPt`,
  `IsBoydWongContraction.fixedPoints_eq_singleton`, `IsBoydWongContraction.tendsto_iterate`,
  `IsBoydWongContractionOn.existsUnique_fixedPt_mem`, `IsBoydWongContractionOn.tendsto_iterate`:
  Meir–Keeler bridge and the continuous-control Boyd–Wong fixed-point theorem on complete spaces
  and closed invariant subsets.
- `IsDFunction`, `isDFunction_def`, `isDFunction_iff`, `IsDFunction.zero`, `IsDFunction.id`,
  `IsDFunction.const_mul`, `IsDFunction.add`, `IsDFunction.comp`, `IsDFunction.iterate`,
  `isDFunction_mul_left`, `IsDLipschitzWith`, `IsDLipschitzOnWith`,
  `isDLipschitzOnWith_iff_restrict`, `IsDLipschitzWith.continuous`,
  `IsDLipschitzOnWith.continuousOn`, `lipschitzWith_iff_isDLipschitzWith`,
  `lipschitzOnWith_iff_isDLipschitzOnWith`, `IsDLipschitzWith.comp`,
  `IsDLipschitzOnWith.dist_iterate_le`, `IsNonlinearContraction`, `IsNonlinearContractionOn`,
  `IsNonlinearContraction.isBoydWongContraction`,
  `IsNonlinearContractionOn.isBoydWongContractionOn`,
  `IsNonlinearContraction.isComparisonFunction`, `ContractingWith.isNonlinearContraction`:
  Dhage $\mathcal{D}$-function calculus, $\mathcal{D}$-Lipschitzian maps, and nonlinear
  contraction bridges.
- `boydWongQuadControl`, `boydWongQuadMap`, `isBoydWongFunction_boydWongQuadControl`,
  `not_monotoneOn_boydWongQuadControl`, `not_isDFunction_boydWongQuadControl`,
  `dist_boydWongQuadMap_le_sub_sq`, `isBoydWongContraction_boydWongQuadMap`,
  `isFixedPt_boydWongQuadMap_iff`, `not_contractingWith_boydWongQuadMap`: adapted quadratic
  separating witness on $[0, 1]$.

## References

* D. W. Boyd and J. S. W. Wong, *On nonlinear contractions*, Proc. Amer. Math. Soc. 20
  (1969), 458–464, DOI: 10.1090/S0002-9939-1969-0239559-9 (Theorem 1 and Remark 3).
* Khaled Ben Amara, Maria Isabel Berenguer, Aref Jeribi, *Approximation of the fixed point of
  the product of two operators in Banach algebras with applications to some functional
  equations*, Mathematics 10 (2022), 4179, DOI: 10.3390/math10224179
  (Definition 1 and Theorem 1; CC BY 4.0).
-/

public section

section BoydWongContractions

open Set Filter Function
open scoped Topology NNReal

section ControlFunction

variable {φ : ℝ → ℝ}

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *continuous Boyd–Wong control
function* in the convention of this module if it maps $[0, \infty)$ into $[0, \infty)$, is
continuous there, and satisfies $\varphi(r) < r$ for every $r > 0$. Monotonicity is not assumed. -/
@[expose]
def IsBoydWongFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ r > 0, φ r < r

/-- Explicit unfolding identity for `IsBoydWongFunction φ`. -/
lemma isBoydWongFunction_def (φ : ℝ → ℝ) :
    IsBoydWongFunction φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ r > 0, φ r < r) :=
  rfl

/-- Unfolding characterization of `IsBoydWongFunction φ`. -/
lemma isBoydWongFunction_iff {φ : ℝ → ℝ} :
    IsBoydWongFunction φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ r > 0, φ r < r :=
  Iff.rfl

/-- Every Boyd–Wong control function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsBoydWongFunction.mapsTo (hφ : IsBoydWongFunction φ) : MapsTo φ (Ici 0) (Ici 0) :=
  hφ.1

/-- Every Boyd–Wong control function is nonnegative on $[0, \infty)$. -/
lemma IsBoydWongFunction.apply_nonneg (hφ : IsBoydWongFunction φ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ φ r :=
  hφ.1 hr

/-- Every Boyd–Wong control function is continuous on $[0, \infty)$. -/
lemma IsBoydWongFunction.continuousOn (hφ : IsBoydWongFunction φ) : ContinuousOn φ (Ici 0) :=
  hφ.2.1

/-- Every Boyd–Wong control function satisfies $\varphi(r) < r$ for all $r > 0$. -/
lemma IsBoydWongFunction.apply_lt_self (hφ : IsBoydWongFunction φ) {r : ℝ} (hr : 0 < r) :
    φ r < r :=
  hφ.2.2 r hr

/-- Congruence of `IsBoydWongFunction` under pointwise agreement on $[0, \infty)$. -/
theorem IsBoydWongFunction.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsBoydWongFunction φ₁)
    (heq : EqOn φ₁ φ₂ (Ici 0)) : IsBoydWongFunction φ₂ :=
  ⟨hφ.1.congr heq, hφ.2.1.congr heq.symm, fun r hr ↦ heq hr.le ▸ hφ.2.2 r hr⟩

/-- Two functions agreeing on $[0, \infty)$ satisfy `IsBoydWongFunction` simultaneously. -/
theorem isBoydWongFunction_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsBoydWongFunction φ₁ ↔ IsBoydWongFunction φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Boyd–Wong control function automatically satisfies $\varphi(0) = 0$ by squeezing
$0 \le \varphi(r) \le r$ as $r \to 0^+$. -/
theorem IsBoydWongFunction.map_zero (hφ : IsBoydWongFunction φ) : φ 0 = 0 := by
  have hcont : Tendsto φ (𝓝[Ioi 0] 0) (𝓝 (φ 0)) :=
    (hφ.continuousOn 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hlim : Tendsto φ (𝓝[Ioi 0] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      continuousWithinAt_id.tendsto ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun r hr ↦ hφ.apply_nonneg (le_of_lt hr)
    · exact eventually_nhdsWithin_of_forall fun r hr ↦ (hφ.apply_lt_self hr).le
  have hne : (𝓝[Ioi (0 : ℝ)] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  exact tendsto_nhds_unique hcont hlim

/-- Every Boyd–Wong control function satisfies $\varphi(r) \le r$ for all $r \ge 0$. -/
theorem IsBoydWongFunction.apply_le_self (hφ : IsBoydWongFunction φ) {r : ℝ} (hr : 0 ≤ r) :
    φ r ≤ r :=
  hr.eq_or_lt.elim (fun h ↦ by simp [← h, hφ.map_zero]) (fun h ↦ (hφ.apply_lt_self h).le)

/-- Iterates of any Boyd–Wong control function converge to $0$ from every initial value
$t \ge 0$. -/
theorem IsBoydWongFunction.tendsto_iterate_of_nonneg (hφ : IsBoydWongFunction φ) {t : ℝ}
    (ht : 0 ≤ t) : Tendsto (fun n ↦ (φ^[n]) t) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ (φ^[n]) t
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (hφ.mapsTo.iterate n) ht
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    simpa only [u, iterate_succ_apply'] using hφ.apply_le_self (hu_nn n)
  have hu_bdd : BddBelow (range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nn n⟩
  have hu_lim : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hinf_nn : 0 ≤ ⨅ n, u n := le_ciInf hu_nn
  rcases eq_or_lt_of_le hinf_nn with h0 | hpos
  · rwa [← h0] at hu_lim
  · exfalso
    have hsucc : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 (⨅ n, u n)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hu_lim
    have hcont : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ (⨅ n, u n))) :=
      (hφ.continuousOn _ hinf_nn).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall hu_nn))
    have heq : φ (⨅ n, u n) = ⨅ n, u n :=
      tendsto_nhds_unique hcont (by simpa only [u, iterate_succ_apply'] using hsucc)
    exact lt_irrefl _ (heq ▸ hφ.apply_lt_self hpos)

end ControlFunction

section ContractionPredicates

variable {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {T : X → X} {S : Set X}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Boyd–Wong contraction* with control
function $\varphi$ if $\varphi$ is a Boyd–Wong control function and
$d(Tx, Ty) \le \varphi(d(x, y))$ for all $x, y \in X$. -/
@[expose]
def IsBoydWongContraction (φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsBoydWongFunction φ ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)

/-- Explicit unfolding identity for `IsBoydWongContraction φ T`. -/
lemma isBoydWongContraction_def (φ : ℝ → ℝ) (T : X → X) :
    IsBoydWongContraction φ T =
      (IsBoydWongFunction φ ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)) :=
  rfl

/-- Unfolding characterization of `IsBoydWongContraction φ T`. -/
lemma isBoydWongContraction_iff :
    IsBoydWongContraction φ T ↔
      IsBoydWongFunction φ ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y) :=
  Iff.rfl

/-- The control function of a Boyd–Wong contraction satisfies `IsBoydWongFunction`. -/
lemma IsBoydWongContraction.isBoydWongFunction (hT : IsBoydWongContraction φ T) :
    IsBoydWongFunction φ :=
  hT.1

/-- Distance contraction bound $d(Tx, Ty) \le \varphi(d(x, y))$ for a Boyd–Wong contraction. -/
lemma IsBoydWongContraction.dist_le (hT : IsBoydWongContraction φ T) (x y : X) :
    dist (T x) (T y) ≤ φ (dist x y) :=
  hT.2 x y

/-- A mapping $T : X \to X$ on a pseudometric space is a *Boyd–Wong contraction on $S \subseteq X$*
with control function $\varphi$ if $\varphi$ is a Boyd–Wong control function, $T$ maps $S$ into
$S$, and $d(Tx, Ty) \le \varphi(d(x, y))$ for all $x, y \in S$. -/
@[expose]
def IsBoydWongContractionOn (φ : ℝ → ℝ) (T : X → X) (S : Set X) : Prop :=
  IsBoydWongFunction φ ∧ MapsTo T S S ∧
    ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (T x) (T y) ≤ φ (dist x y)

/-- Explicit unfolding identity for `IsBoydWongContractionOn φ T S`. -/
lemma isBoydWongContractionOn_def (φ : ℝ → ℝ) (T : X → X) (S : Set X) :
    IsBoydWongContractionOn φ T S =
      (IsBoydWongFunction φ ∧ MapsTo T S S ∧
        ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (T x) (T y) ≤ φ (dist x y)) :=
  rfl

/-- Unfolding characterization of `IsBoydWongContractionOn φ T S`. -/
lemma isBoydWongContractionOn_iff :
    IsBoydWongContractionOn φ T S ↔
      IsBoydWongFunction φ ∧ MapsTo T S S ∧
        ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (T x) (T y) ≤ φ (dist x y) :=
  Iff.rfl

/-- The control function of a Boyd–Wong contraction on $S$ satisfies `IsBoydWongFunction`. -/
lemma IsBoydWongContractionOn.isBoydWongFunction (hT : IsBoydWongContractionOn φ T S) :
    IsBoydWongFunction φ :=
  hT.1

/-- Forward invariance $T(S) \subseteq S$ for a Boyd–Wong contraction on $S$. -/
lemma IsBoydWongContractionOn.mapsTo (hT : IsBoydWongContractionOn φ T S) : MapsTo T S S :=
  hT.2.1

/-- Distance contraction bound $d(Tx, Ty) \le \varphi(d(x, y))$ for points in $S$. -/
lemma IsBoydWongContractionOn.dist_le (hT : IsBoydWongContractionOn φ T S) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : dist (T x) (T y) ≤ φ (dist x y) :=
  hT.2.2 hx hy

/-- Restricting a Boyd–Wong contraction on $S$ to the subtype $S$ yields a global Boyd–Wong
contraction. -/
theorem IsBoydWongContractionOn.restrict (hT : IsBoydWongContractionOn φ T S) :
    IsBoydWongContraction φ (hT.mapsTo.restrict T S S) :=
  ⟨hT.1, fun x y ↦ hT.2.2 x.property y.property⟩

/-- Given $T(S) \subseteq S$, `IsBoydWongContractionOn φ T S` is equivalent to
`IsBoydWongContraction` for the subtype restriction `hmaps.restrict T S S`. -/
theorem isBoydWongContractionOn_iff_restrict (hmaps : MapsTo T S S) :
    IsBoydWongContractionOn φ T S ↔ IsBoydWongContraction φ (hmaps.restrict T S S) :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ h.2.2 x.property y.property⟩,
    fun h ↦ ⟨h.1, hmaps, fun x hx y hy ↦ h.2 ⟨x, hx⟩ ⟨y, hy⟩⟩⟩

/-- `IsBoydWongContractionOn` on `Set.univ` is equivalent to `IsBoydWongContraction`. -/
theorem isBoydWongContractionOn_univ_iff :
    IsBoydWongContractionOn φ T univ ↔ IsBoydWongContraction φ T :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ h.2.2 (mem_univ x) (mem_univ y)⟩,
    fun h ↦ ⟨h.1, mapsTo_univ T univ, fun x _ y _ ↦ h.2 x y⟩⟩

/-- Every global Boyd–Wong contraction restricts to any $T$-invariant subset $S \subseteq X$. -/
theorem IsBoydWongContraction.isBoydWongContractionOn (hT : IsBoydWongContraction φ T)
    (hmaps : MapsTo T S S) : IsBoydWongContractionOn φ T S :=
  ⟨hT.1, hmaps, fun x _ y _ ↦ hT.2 x y⟩

end ContractionPredicates

namespace IsBoydWongContraction

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {T : X → X}

/-- Key bridge: every Boyd–Wong contraction on a pseudometric space is a Meir–Keeler
contraction. -/
theorem isMeirKeelerContraction (hT : IsBoydWongContraction φ T) : IsMeirKeelerContraction T := by
  intro ε hε
  let m : ℝ := (φ ε + ε) / 2
  have hlt_eps : φ ε < ε := hT.isBoydWongFunction.apply_lt_self hε
  have hlt_m : φ ε < m := by dsimp [m]; linarith
  have hm_lt : m < ε := by dsimp [m]; linarith
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hT.isBoydWongFunction.continuousOn ε hε.le)
      (m - φ ε) (sub_pos.mpr hlt_m)
  refine ⟨δ, hδ, fun x y hge hlt ↦ ?_⟩
  have hdist : dist (dist x y) ε < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have hφ : dist (φ (dist x y)) (φ ε) < m - φ ε := hball dist_nonneg hdist
  have hφ_lt : φ (dist x y) < m := by
    have hsub : φ (dist x y) - φ ε ≤ |φ (dist x y) - φ ε| := le_abs_self _
    rw [Real.dist_eq] at hφ
    linarith
  exact (hT.dist_le x y).trans_lt (hφ_lt.trans hm_lt)

/-- Nonexpansiveness $d(Tx, Ty) \le d(x, y)$ of a Boyd–Wong contraction on a pseudometric space.
-/
theorem dist_le_dist (hT : IsBoydWongContraction φ T) (x y : X) :
    dist (T x) (T y) ≤ dist x y :=
  (hT.dist_le x y).trans (hT.isBoydWongFunction.apply_le_self dist_nonneg)

/-- Every Boyd–Wong contraction on a pseudometric space is $1$-Lipschitz. -/
theorem lipschitzWith_one (hT : IsBoydWongContraction φ T) : LipschitzWith 1 T :=
  LipschitzWith.mk_one hT.dist_le_dist

/-- Every Boyd–Wong contraction on a pseudometric space is uniformly continuous. -/
theorem uniformContinuous (hT : IsBoydWongContraction φ T) : UniformContinuous T :=
  hT.lipschitzWith_one.uniformContinuous

/-- Every Boyd–Wong contraction on a pseudometric space is continuous. -/
theorem continuous (hT : IsBoydWongContraction φ T) : Continuous T :=
  hT.lipschitzWith_one.continuous

/-- Every Picard orbit of a Boyd–Wong contraction on a pseudometric space is a Cauchy sequence. -/
theorem cauchySeq_iterate (hT : IsBoydWongContraction φ T) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) :=
  hT.isMeirKeelerContraction.cauchySeq_iterate x₀

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {φ : ℝ → ℝ} {T : X → X}

/-- Strict distance contraction $d(Tx, Ty) < d(x, y)$ for distinct points in a metric space. -/
theorem dist_lt_of_ne (hT : IsBoydWongContraction φ T) {x y : X} (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y :=
  hT.isMeirKeelerContraction.dist_lt_of_ne hxy

/-- A Boyd–Wong contraction on a metric space has at most one fixed point. -/
theorem eq_of_isFixedPt (hT : IsBoydWongContraction φ T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y :=
  hT.isMeirKeelerContraction.eq_of_isFixedPt hx hy

/-- The fixed-point set of a Boyd–Wong contraction on a metric space is a subsingleton. -/
theorem subsingleton_fixedPoints (hT : IsBoydWongContraction φ T) : (fixedPoints T).Subsingleton :=
  hT.isMeirKeelerContraction.subsingleton_fixedPoints

/-- Every Picard orbit of a Boyd–Wong contraction on a metric space converges to any fixed point of
$T$. -/
theorem tendsto_iterate_of_isFixedPt (hT : IsBoydWongContraction φ T) {p : X} (hp : IsFixedPt T p)
    (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  hT.isMeirKeelerContraction.tendsto_iterate_of_isFixedPt hp x₀

end Metric

section Complete

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {φ : ℝ → ℝ} {T : X → X}

/-- **Continuous-control Boyd–Wong fixed-point theorem**: every Boyd–Wong contraction as defined
here on a nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (hT : IsBoydWongContraction φ T) : ∃! p : X, IsFixedPt T p :=
  hT.isMeirKeelerContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Boyd–Wong contraction on a nonempty complete metric space.
-/
@[expose]
noncomputable def fixedPoint (hT : IsBoydWongContraction φ T) : X :=
  hT.existsUnique_fixedPt.choose

/-- Explicit definition of `IsBoydWongContraction.fixedPoint`. -/
lemma fixedPoint_def (hT : IsBoydWongContraction φ T) :
    hT.fixedPoint = hT.existsUnique_fixedPt.choose :=
  rfl

/-- `IsBoydWongContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsBoydWongContraction φ T) : IsFixedPt T hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsBoydWongContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsBoydWongContraction φ T) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Boyd–Wong contraction on a nonempty complete metric space is the
singleton `{hT.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (hT : IsBoydWongContraction φ T) :
    fixedPoints T = {hT.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hy ↦ hT.eq_fixedPoint_of_isFixedPt hy, fun hy ↦ hy.symm ▸ hT.isFixedPt_fixedPoint⟩

/-- Every Picard orbit of a Boyd–Wong contraction on a nonempty complete metric space converges to
`IsBoydWongContraction.fixedPoint`. -/
theorem tendsto_iterate (hT : IsBoydWongContraction φ T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 hT.fixedPoint) :=
  hT.tendsto_iterate_of_isFixedPt hT.isFixedPt_fixedPoint x₀

end Complete

end IsBoydWongContraction

namespace IsBoydWongContractionOn

section Subset

variable {X : Type*} [MetricSpace X] {φ : ℝ → ℝ} {T : X → X} {S : Set X}

/-- On a metric space, every Picard orbit starting in $S$ under a Boyd–Wong contraction on $S$
converges to any fixed point of $T$ lying in $S$. -/
theorem tendsto_iterate_of_isFixedPt (hT : IsBoydWongContractionOn φ T S) {p : X} (hpS : p ∈ S)
    (hp : IsFixedPt T p) {x : X} (hx : x ∈ S) :
    Tendsto (fun n ↦ T^[n] x) atTop (𝓝 p) := by
  have hp_sub : IsFixedPt (hT.mapsTo.restrict T S S) ⟨p, hpS⟩ := Subtype.ext hp
  have ht := (continuous_subtypeVal.tendsto ⟨p, hpS⟩).comp
    (hT.restrict.tendsto_iterate_of_isFixedPt hp_sub ⟨x, hx⟩)
  refine ht.congr fun n ↦ ?_
  exact hT.mapsTo.coe_iterate_restrict ⟨x, hx⟩ n

variable [CompleteSpace X]

/-- **Boyd–Wong Fixed-Point Theorem on Closed Subsets**: if $S \subseteq X$ is a nonempty closed
subset of a complete metric space and $T$ is a Boyd–Wong contraction on $S$, then $T$ admits a
unique fixed point in $S$. -/
theorem existsUnique_fixedPt_mem (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S)
    (hSne : S.Nonempty) : ∃! x : X, x ∈ S ∧ IsFixedPt T x := by
  have : CompleteSpace S := hSc.completeSpace_coe
  have : Nonempty S := hSne.to_subtype
  obtain ⟨p, hp, hp_uniq⟩ := hT.restrict.existsUnique_fixedPt
  refine ⟨p.val, ⟨p.property, congr_arg Subtype.val hp⟩, fun q ⟨hqS, hq⟩ ↦ ?_⟩
  exact congr_arg Subtype.val (hp_uniq ⟨q, hqS⟩ (Subtype.ext hq))

/-- Distinguished unique fixed point in $S$ of a Boyd–Wong contraction on a nonempty closed subset
$S$ of a complete metric space. -/
@[expose]
noncomputable def fixedPoint (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S)
    (hSne : S.Nonempty) : X :=
  (hT.existsUnique_fixedPt_mem hSc hSne).choose

/-- Explicit definition of `IsBoydWongContractionOn.fixedPoint`. -/
lemma fixedPoint_def (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S) (hSne : S.Nonempty) :
    hT.fixedPoint hSc hSne = (hT.existsUnique_fixedPt_mem hSc hSne).choose :=
  rfl

/-- `IsBoydWongContractionOn.fixedPoint` belongs to $S$. -/
theorem fixedPoint_mem (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S) (hSne : S.Nonempty) :
    hT.fixedPoint hSc hSne ∈ S :=
  (hT.existsUnique_fixedPt_mem hSc hSne).choose_spec.1.1

/-- `IsBoydWongContractionOn.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S)
    (hSne : S.Nonempty) : IsFixedPt T (hT.fixedPoint hSc hSne) :=
  (hT.existsUnique_fixedPt_mem hSc hSne).choose_spec.1.2

/-- Uniqueness characterization of `IsBoydWongContractionOn.fixedPoint` among fixed points in $S$.
-/
theorem eq_fixedPoint_of_isFixedPt (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S)
    (hSne : S.Nonempty) {q : X} (hqS : q ∈ S) (hq : IsFixedPt T q) :
    q = hT.fixedPoint hSc hSne :=
  (hT.existsUnique_fixedPt_mem hSc hSne).choose_spec.2 q ⟨hqS, hq⟩

/-- Every Picard orbit starting in $S$ converges to `IsBoydWongContractionOn.fixedPoint`. -/
theorem tendsto_iterate (hT : IsBoydWongContractionOn φ T S) (hSc : IsClosed S)
    (hSne : S.Nonempty) :
    ∀ x ∈ S, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 (hT.fixedPoint hSc hSne)) :=
  fun _ hx ↦
    hT.tendsto_iterate_of_isFixedPt (hT.fixedPoint_mem hSc hSne)
      (hT.isFixedPt_fixedPoint hSc hSne) hx

end Subset

end IsBoydWongContractionOn

end BoydWongContractions

section DhageDLipschitz

open Set Filter Function
open scoped Topology NNReal

section DFunctions

variable {φ ψ : ℝ → ℝ}

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *Dhage $\mathcal{D}$-function* if
it maps $[0, \infty)$ into $[0, \infty)$, is continuous and nondecreasing on $[0, \infty)$, and
satisfies $\varphi(0) = 0$. -/
@[expose]
def IsDFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0

/-- Explicit unfolding identity for `IsDFunction φ`. -/
lemma isDFunction_def (φ : ℝ → ℝ) :
    IsDFunction φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0) :=
  rfl

/-- Unfolding characterization of `IsDFunction φ`. -/
lemma isDFunction_iff {φ : ℝ → ℝ} :
    IsDFunction φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 :=
  Iff.rfl

/-- Every Dhage $\mathcal{D}$-function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsDFunction.mapsTo (hφ : IsDFunction φ) : MapsTo φ (Ici 0) (Ici 0) :=
  hφ.1

/-- Every Dhage $\mathcal{D}$-function takes nonnegative values on $[0, \infty)$. -/
lemma IsDFunction.apply_nonneg (hφ : IsDFunction φ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ φ r :=
  hφ.1 hr

/-- Every Dhage $\mathcal{D}$-function is continuous on $[0, \infty)$. -/
lemma IsDFunction.continuousOn (hφ : IsDFunction φ) : ContinuousOn φ (Ici 0) :=
  hφ.2.1

/-- Every Dhage $\mathcal{D}$-function is nondecreasing on $[0, \infty)$. -/
lemma IsDFunction.monotoneOn (hφ : IsDFunction φ) : MonotoneOn φ (Ici 0) :=
  hφ.2.2.1

/-- Every Dhage $\mathcal{D}$-function vanishes at $0$. -/
lemma IsDFunction.map_zero (hφ : IsDFunction φ) : φ 0 = 0 :=
  hφ.2.2.2

/-- Congruence of `IsDFunction` under pointwise agreement on $[0, \infty)$. -/
theorem IsDFunction.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsDFunction φ₁) (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsDFunction φ₂ :=
  ⟨hφ.1.congr heq, hφ.2.1.congr heq.symm, hφ.2.2.1.congr heq,
    (heq le_rfl).symm.trans hφ.2.2.2⟩

/-- Two functions agreeing on $[0, \infty)$ satisfy `IsDFunction` simultaneously. -/
theorem isDFunction_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsDFunction φ₁ ↔ IsDFunction φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- The constant zero function is a Dhage $\mathcal{D}$-function. -/
theorem IsDFunction.zero : IsDFunction (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ le_rfl, continuousOn_const, monotoneOn_const, rfl⟩

/-- The identity function on $\mathbb{R}$ is a Dhage $\mathcal{D}$-function. -/
theorem IsDFunction.id : IsDFunction id :=
  ⟨mapsTo_id _, continuousOn_id, monotoneOn_id, rfl⟩

/-- Nonnegative scalar multiples of Dhage $\mathcal{D}$-functions are Dhage $\mathcal{D}$-functions.
-/
theorem IsDFunction.const_mul (hφ : IsDFunction φ) {c : ℝ} (hc : 0 ≤ c) :
    IsDFunction (fun r ↦ c * φ r) :=
  ⟨fun _ hr ↦ mul_nonneg hc (hφ.apply_nonneg hr), continuousOn_const.mul hφ.continuousOn,
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ.monotoneOn hx hy hxy) hc,
    by simp [hφ.map_zero]⟩

/-- Sums of Dhage $\mathcal{D}$-functions are Dhage $\mathcal{D}$-functions. -/
theorem IsDFunction.add (hφ : IsDFunction φ) (hψ : IsDFunction ψ) :
    IsDFunction (fun r ↦ φ r + ψ r) :=
  ⟨fun _ hr ↦ add_nonneg (hφ.apply_nonneg hr) (hψ.apply_nonneg hr),
    hφ.continuousOn.add hψ.continuousOn,
    fun _ hx _ hy hxy ↦ add_le_add (hφ.monotoneOn hx hy hxy) (hψ.monotoneOn hx hy hxy),
    by simp [hφ.map_zero, hψ.map_zero]⟩

/-- Compositions of Dhage $\mathcal{D}$-functions are Dhage $\mathcal{D}$-functions. -/
theorem IsDFunction.comp (hψ : IsDFunction ψ) (hφ : IsDFunction φ) : IsDFunction (ψ ∘ φ) :=
  ⟨hψ.mapsTo.comp hφ.mapsTo, hψ.continuousOn.comp hφ.continuousOn hφ.mapsTo,
    hψ.monotoneOn.comp hφ.monotoneOn hφ.mapsTo, by simp [hφ.map_zero, hψ.map_zero]⟩

/-- Every finite iterate $\varphi^{[n]}$ of a Dhage $\mathcal{D}$-function is a Dhage
$\mathcal{D}$-function. -/
theorem IsDFunction.iterate (hφ : IsDFunction φ) (n : ℕ) : IsDFunction (φ^[n]) := by
  induction n with
  | zero => exact IsDFunction.id
  | succ k ih => simpa only [iterate_succ] using ih.comp hφ

/-- Linear factory: for every $\alpha \ge 0$, the scaling map $r \mapsto \alpha r$ is a Dhage
$\mathcal{D}$-function. -/
theorem isDFunction_mul_left {α : ℝ} (hα : 0 ≤ α) : IsDFunction (fun r ↦ α * r) :=
  IsDFunction.id.const_mul hα

/-- Every Dhage $\mathcal{D}$-function satisfying $\varphi(r) < r$ for all $r > 0$ is a Boyd–Wong
control function. -/
theorem IsDFunction.isBoydWongFunction (hφ : IsDFunction φ) (hlt : ∀ r > 0, φ r < r) :
    IsBoydWongFunction φ :=
  ⟨hφ.mapsTo, hφ.continuousOn, hlt⟩

/-- Every Dhage $\mathcal{D}$-function satisfying $\varphi(r) < r$ for all $r > 0$ is a
Matkowski–Rus comparison function. -/
theorem IsDFunction.isComparisonFunction (hφ : IsDFunction φ) (hlt : ∀ r > 0, φ r < r) :
    IsComparisonFunction φ :=
  ⟨hφ.mapsTo, hφ.monotoneOn, fun _ ht ↦ (hφ.isBoydWongFunction hlt).tendsto_iterate_of_nonneg ht.le⟩

end DFunctions

section DLipschitzMaps

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {φ ψ : ℝ → ℝ} {A : X → Y} {B : Y → Z} {S : Set X} {T : Set Y}

/-- An operator $A : X \to Y$ between pseudometric spaces is *$\mathcal{D}$-Lipschitzian* with
control function $\varphi$ if $\varphi$ is a Dhage $\mathcal{D}$-function and
$d(Ax, Ay) \le \varphi(d(x, y))$ for all $x, y \in X$. -/
@[expose]
def IsDLipschitzWith (φ : ℝ → ℝ) (A : X → Y) : Prop :=
  IsDFunction φ ∧ ∀ x y : X, dist (A x) (A y) ≤ φ (dist x y)

/-- Explicit unfolding identity for `IsDLipschitzWith φ A`. -/
lemma isDLipschitzWith_def (φ : ℝ → ℝ) (A : X → Y) :
    IsDLipschitzWith φ A =
      (IsDFunction φ ∧ ∀ x y : X, dist (A x) (A y) ≤ φ (dist x y)) :=
  rfl

/-- Unfolding characterization of `IsDLipschitzWith φ A`. -/
lemma isDLipschitzWith_iff :
    IsDLipschitzWith φ A ↔ IsDFunction φ ∧ ∀ x y : X, dist (A x) (A y) ≤ φ (dist x y) :=
  Iff.rfl

/-- The control function of a $\mathcal{D}$-Lipschitzian operator is a Dhage $\mathcal{D}$-function.
-/
lemma IsDLipschitzWith.isDFunction (hA : IsDLipschitzWith φ A) : IsDFunction φ :=
  hA.1

/-- Distance bound $d(Ax, Ay) \le \varphi(d(x, y))$ for a $\mathcal{D}$-Lipschitzian operator. -/
lemma IsDLipschitzWith.dist_le (hA : IsDLipschitzWith φ A) (x y : X) :
    dist (A x) (A y) ≤ φ (dist x y) :=
  hA.2 x y

/-- An operator $A : X \to Y$ between pseudometric spaces is *$\mathcal{D}$-Lipschitzian on $S$*
with control function $\varphi$ if $\varphi$ is a Dhage $\mathcal{D}$-function and
$d(Ax, Ay) \le \varphi(d(x, y))$ for all $x, y \in S$. -/
@[expose]
def IsDLipschitzOnWith (φ : ℝ → ℝ) (A : X → Y) (S : Set X) : Prop :=
  IsDFunction φ ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (A x) (A y) ≤ φ (dist x y)

/-- Explicit unfolding identity for `IsDLipschitzOnWith φ A S`. -/
lemma isDLipschitzOnWith_def (φ : ℝ → ℝ) (A : X → Y) (S : Set X) :
    IsDLipschitzOnWith φ A S =
      (IsDFunction φ ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (A x) (A y) ≤ φ (dist x y)) :=
  rfl

/-- Unfolding characterization of `IsDLipschitzOnWith φ A S`. -/
lemma isDLipschitzOnWith_iff :
    IsDLipschitzOnWith φ A S ↔
      IsDFunction φ ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist (A x) (A y) ≤ φ (dist x y) :=
  Iff.rfl

/-- The control function of a $\mathcal{D}$-Lipschitzian operator on $S$ is a Dhage
$\mathcal{D}$-function. -/
lemma IsDLipschitzOnWith.isDFunction (hA : IsDLipschitzOnWith φ A S) : IsDFunction φ :=
  hA.1

/-- Distance bound $d(Ax, Ay) \le \varphi(d(x, y))$ on $S$ for `IsDLipschitzOnWith`. -/
lemma IsDLipschitzOnWith.dist_le (hA : IsDLipschitzOnWith φ A S) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : dist (A x) (A y) ≤ φ (dist x y) :=
  hA.2 hx hy

/-- Every globally $\mathcal{D}$-Lipschitzian operator is $\mathcal{D}$-Lipschitzian on any subset
$S \subseteq X$. -/
theorem IsDLipschitzWith.isDLipschitzOnWith (hA : IsDLipschitzWith φ A) (S : Set X) :
    IsDLipschitzOnWith φ A S :=
  ⟨hA.1, fun x _ y _ ↦ hA.2 x y⟩

/-- `IsDLipschitzOnWith` on `Set.univ` is equivalent to `IsDLipschitzWith`. -/
theorem isDLipschitzOnWith_univ_iff : IsDLipschitzOnWith φ A univ ↔ IsDLipschitzWith φ A :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ h.2 (mem_univ x) (mem_univ y)⟩, fun h ↦ h.isDLipschitzOnWith univ⟩

/-- `IsDLipschitzOnWith φ A S` is equivalent to `IsDLipschitzWith φ` for the domain restriction
`S.domRestrict A`. -/
theorem isDLipschitzOnWith_iff_restrict :
    IsDLipschitzOnWith φ A S ↔ IsDLipschitzWith φ (S.domRestrict A) :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ h.2 x.property y.property⟩,
    fun h ↦ ⟨h.1, fun x hx y hy ↦ h.2 ⟨x, hx⟩ ⟨y, hy⟩⟩⟩

/-- Given `MapsTo A S T`, `IsDLipschitzOnWith φ A S` is equivalent to `IsDLipschitzWith φ` for the
subtype restriction `hmaps.restrict A S T`. -/
theorem _root_.Set.MapsTo.isDLipschitzOnWith_iff_restrict (hmaps : MapsTo A S T) :
    IsDLipschitzOnWith φ A S ↔ IsDLipschitzWith φ (hmaps.restrict A S T) :=
  ⟨fun h ↦ ⟨h.1, fun x y ↦ h.2 x.property y.property⟩,
    fun h ↦ ⟨h.1, fun x hx y hy ↦ h.2 ⟨x, hx⟩ ⟨y, hy⟩⟩⟩

private lemma IsDFunction.exists_pos_lt (hφ : IsDFunction φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < δ → φ r < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hφ.continuousOn 0 le_rfl) ε hε
  refine ⟨δ, hδ, fun r hr hlt ↦ ?_⟩
  have hφ_dist : dist (φ r) (φ 0) < ε :=
    hball hr (by simpa [Real.dist_eq, abs_of_nonneg hr] using hlt)
  simpa [hφ.map_zero, Real.dist_eq, abs_of_nonneg (hφ.apply_nonneg hr)] using hφ_dist

/-- Every $\mathcal{D}$-Lipschitzian operator between pseudometric spaces is uniformly continuous.
-/
theorem IsDLipschitzWith.uniformContinuous (hA : IsDLipschitzWith φ A) : UniformContinuous A := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := hA.isDFunction.exists_pos_lt hε
  exact ⟨δ, hδ, fun {x y} hxy ↦ (hA.dist_le x y).trans_lt (hlt _ dist_nonneg hxy)⟩

/-- Every $\mathcal{D}$-Lipschitzian operator between pseudometric spaces is continuous. -/
theorem IsDLipschitzWith.continuous (hA : IsDLipschitzWith φ A) : Continuous A :=
  hA.uniformContinuous.continuous

/-- Every operator that is $\mathcal{D}$-Lipschitzian on $S$ is uniformly continuous on $S$. -/
theorem IsDLipschitzOnWith.uniformContinuousOn (hA : IsDLipschitzOnWith φ A S) :
    UniformContinuousOn A S := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := hA.isDFunction.exists_pos_lt hε
  exact ⟨δ, hδ, fun _ hx _ hy hxy ↦ (hA.dist_le hx hy).trans_lt (hlt _ dist_nonneg hxy)⟩

/-- Every operator that is $\mathcal{D}$-Lipschitzian on $S$ is continuous on $S$. -/
theorem IsDLipschitzOnWith.continuousOn (hA : IsDLipschitzOnWith φ A S) : ContinuousOn A S :=
  continuousOn_iff_continuous_domRestrict.mpr (isDLipschitzOnWith_iff_restrict.mp hA).continuous

/-- A map $A : X \to Y$ is `LipschitzWith K` if and only if it is $\mathcal{D}$-Lipschitzian
with linear control function $r \mapsto K r$. -/
theorem lipschitzWith_iff_isDLipschitzWith {K : ℝ≥0} :
    LipschitzWith K A ↔ IsDLipschitzWith (fun r ↦ (K : ℝ) * r) A := by
  rw [lipschitzWith_iff_dist_le_mul, isDLipschitzWith_iff]
  exact ⟨fun h ↦ ⟨isDFunction_mul_left K.coe_nonneg, h⟩, fun h ↦ h.2⟩

/-- A map $A : X \to Y$ is `LipschitzOnWith K A S` if and only if it is $\mathcal{D}$-Lipschitzian
on $S$ with linear control function $r \mapsto K r$. -/
theorem lipschitzOnWith_iff_isDLipschitzOnWith {K : ℝ≥0} :
    LipschitzOnWith K A S ↔ IsDLipschitzOnWith (fun r ↦ (K : ℝ) * r) A S := by
  rw [lipschitzOnWith_iff_dist_le_mul, isDLipschitzOnWith_iff]
  exact ⟨fun h ↦ ⟨isDFunction_mul_left K.coe_nonneg, fun x hx y hy ↦ h x hx y hy⟩,
    fun h x hx y hy ↦ h.2 hx hy⟩

/-- Composition of $\mathcal{D}$-Lipschitzian maps is $\mathcal{D}$-Lipschitzian with the
composed $\mathcal{D}$-function. -/
theorem IsDLipschitzWith.comp (hB : IsDLipschitzWith ψ B) (hA : IsDLipschitzWith φ A) :
    IsDLipschitzWith (ψ ∘ φ) (B ∘ A) := by
  refine ⟨hB.isDFunction.comp hA.isDFunction, fun x y ↦ ?_⟩
  exact (hB.dist_le (A x) (A y)).trans
    (hB.isDFunction.monotoneOn dist_nonneg (hA.isDFunction.apply_nonneg dist_nonneg)
      (hA.dist_le x y))

/-- Composition of $\mathcal{D}$-Lipschitzian maps on invariant subsets is
$\mathcal{D}$-Lipschitzian on $S$ with the composed $\mathcal{D}$-function. -/
theorem IsDLipschitzOnWith.comp (hB : IsDLipschitzOnWith ψ B T) (hA : IsDLipschitzOnWith φ A S)
    (hmaps : MapsTo A S T) : IsDLipschitzOnWith (ψ ∘ φ) (B ∘ A) S := by
  refine ⟨hB.isDFunction.comp hA.isDFunction, fun x hx y hy ↦ ?_⟩
  exact (hB.dist_le (hmaps hx) (hmaps hy)).trans
    (hB.isDFunction.monotoneOn dist_nonneg (hA.isDFunction.apply_nonneg dist_nonneg)
      (hA.dist_le hx hy))

/-- Iterate distance bound for a $\mathcal{D}$-Lipschitzian self-map on a forward-invariant set
$S$: $d(A^{[n]}(x), A^{[n]}(y)) \le \varphi^{[n]}(d(x, y))$ for all $x, y \in S$ and
$n \in \mathbb{N}$. -/
theorem IsDLipschitzOnWith.dist_iterate_le {A : X → X} (hA : IsDLipschitzOnWith φ A S)
    (hmaps : MapsTo A S S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (n : ℕ) :
    dist (A^[n] x) (A^[n] y) ≤ (φ^[n]) (dist x y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
    exact (hA.dist_le (hmaps.iterate k hx) (hmaps.iterate k hy)).trans
      (hA.isDFunction.monotoneOn dist_nonneg ((hA.isDFunction.mapsTo.iterate k) dist_nonneg) ih)

/-- Every iterate $A^{[n]}$ of a $\mathcal{D}$-Lipschitzian self-map on a forward-invariant set $S$
is $\mathcal{D}$-Lipschitzian on $S$ with control $\varphi^{[n]}$. -/
theorem IsDLipschitzOnWith.iterate {A : X → X} (hA : IsDLipschitzOnWith φ A S)
    (hmaps : MapsTo A S S) (n : ℕ) : IsDLipschitzOnWith (φ^[n]) (A^[n]) S :=
  ⟨hA.isDFunction.iterate n, fun _ hx _ hy ↦ hA.dist_iterate_le hmaps hx hy n⟩

/-- Iterate distance bound for a globally $\mathcal{D}$-Lipschitzian self-map:
$d(A^{[n]}(x), A^{[n]}(y)) \le \varphi^{[n]}(d(x, y))$. -/
theorem IsDLipschitzWith.dist_iterate_le {A : X → X} (hA : IsDLipschitzWith φ A) (x y : X)
    (n : ℕ) : dist (A^[n] x) (A^[n] y) ≤ (φ^[n]) (dist x y) :=
  (hA.isDLipschitzOnWith univ).dist_iterate_le (mapsTo_univ A univ) (mem_univ x) (mem_univ y) n

/-- Every iterate $A^{[n]}$ of a globally $\mathcal{D}$-Lipschitzian self-map is
$\mathcal{D}$-Lipschitzian with control $\varphi^{[n]}$. -/
theorem IsDLipschitzWith.iterate {A : X → X} (hA : IsDLipschitzWith φ A) (n : ℕ) :
    IsDLipschitzWith (φ^[n]) (A^[n]) :=
  ⟨hA.isDFunction.iterate n, fun x y ↦ hA.dist_iterate_le x y n⟩

end DLipschitzMaps

section NonlinearContractions

variable {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {A : X → X} {S : Set X}

/-- A self-mapping $A : X \to X$ on a pseudometric space is a *Dhage nonlinear contraction* with
control function $\varphi$ if $A$ is $\mathcal{D}$-Lipschitzian with control $\varphi$ and
$\varphi(r) < r$ for every $r > 0$. -/
@[expose]
def IsNonlinearContraction (φ : ℝ → ℝ) (A : X → X) : Prop :=
  IsDLipschitzWith φ A ∧ ∀ r > 0, φ r < r

/-- Explicit unfolding identity for `IsNonlinearContraction φ A`. -/
lemma isNonlinearContraction_def (φ : ℝ → ℝ) (A : X → X) :
    IsNonlinearContraction φ A = (IsDLipschitzWith φ A ∧ ∀ r > 0, φ r < r) :=
  rfl

/-- Unfolding characterization of `IsNonlinearContraction φ A`. -/
lemma isNonlinearContraction_iff :
    IsNonlinearContraction φ A ↔ IsDLipschitzWith φ A ∧ ∀ r > 0, φ r < r :=
  Iff.rfl

/-- Every Dhage nonlinear contraction is $\mathcal{D}$-Lipschitzian. -/
lemma IsNonlinearContraction.isDLipschitzWith (hA : IsNonlinearContraction φ A) :
    IsDLipschitzWith φ A :=
  hA.1

/-- The control function of a Dhage nonlinear contraction is a Dhage $\mathcal{D}$-function. -/
lemma IsNonlinearContraction.isDFunction (hA : IsNonlinearContraction φ A) : IsDFunction φ :=
  hA.1.1

/-- Strict sub-diagonal property $\varphi(r) < r$ ($r > 0$) of a Dhage nonlinear contraction. -/
lemma IsNonlinearContraction.apply_lt_self (hA : IsNonlinearContraction φ A) {r : ℝ} (hr : 0 < r) :
    φ r < r :=
  hA.2 r hr

/-- Distance bound $d(Ax, Ay) \le \varphi(d(x, y))$ for a Dhage nonlinear contraction. -/
lemma IsNonlinearContraction.dist_le (hA : IsNonlinearContraction φ A) (x y : X) :
    dist (A x) (A y) ≤ φ (dist x y) :=
  hA.1.2 x y

/-- A self-mapping $A : X \to X$ on a pseudometric space is a *Dhage nonlinear contraction on
$S \subseteq X$* with control $\varphi$ if $A$ is $\mathcal{D}$-Lipschitzian on $S$ with control
$\varphi$, $A(S) \subseteq S$, and $\varphi(r) < r$ for every $r > 0$. -/
@[expose]
def IsNonlinearContractionOn (φ : ℝ → ℝ) (A : X → X) (S : Set X) : Prop :=
  IsDLipschitzOnWith φ A S ∧ MapsTo A S S ∧ ∀ r > 0, φ r < r

/-- Explicit unfolding identity for `IsNonlinearContractionOn φ A S`. -/
lemma isNonlinearContractionOn_def (φ : ℝ → ℝ) (A : X → X) (S : Set X) :
    IsNonlinearContractionOn φ A S =
      (IsDLipschitzOnWith φ A S ∧ MapsTo A S S ∧ ∀ r > 0, φ r < r) :=
  rfl

/-- Unfolding characterization of `IsNonlinearContractionOn φ A S`. -/
lemma isNonlinearContractionOn_iff :
    IsNonlinearContractionOn φ A S ↔
      IsDLipschitzOnWith φ A S ∧ MapsTo A S S ∧ ∀ r > 0, φ r < r :=
  Iff.rfl

/-- Every Dhage nonlinear contraction on $S$ is $\mathcal{D}$-Lipschitzian on $S$. -/
lemma IsNonlinearContractionOn.isDLipschitzOnWith (hA : IsNonlinearContractionOn φ A S) :
    IsDLipschitzOnWith φ A S :=
  hA.1

/-- The control function of a Dhage nonlinear contraction on $S$ is a Dhage
$\mathcal{D}$-function. -/
lemma IsNonlinearContractionOn.isDFunction (hA : IsNonlinearContractionOn φ A S) : IsDFunction φ :=
  hA.1.1

/-- Forward invariance $A(S) \subseteq S$ for a Dhage nonlinear contraction on $S$. -/
lemma IsNonlinearContractionOn.mapsTo (hA : IsNonlinearContractionOn φ A S) : MapsTo A S S :=
  hA.2.1

/-- Strict sub-diagonal property $\varphi(r) < r$ ($r > 0$) of a Dhage nonlinear contraction on $S$.
-/
lemma IsNonlinearContractionOn.apply_lt_self (hA : IsNonlinearContractionOn φ A S) {r : ℝ}
    (hr : 0 < r) : φ r < r :=
  hA.2.2 r hr

/-- Distance bound $d(Ax, Ay) \le \varphi(d(x, y))$ on $S$ for a Dhage nonlinear contraction on $S$.
-/
lemma IsNonlinearContractionOn.dist_le (hA : IsNonlinearContractionOn φ A S) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : dist (A x) (A y) ≤ φ (dist x y) :=
  hA.1.2 hx hy

/-- Restricting a Dhage nonlinear contraction on $S$ to the subtype $S$ yields a global Dhage
nonlinear contraction. -/
theorem IsNonlinearContractionOn.restrict (hA : IsNonlinearContractionOn φ A S) :
    IsNonlinearContraction φ (hA.mapsTo.restrict A S S) :=
  ⟨hA.mapsTo.isDLipschitzOnWith_iff_restrict.mp hA.1, hA.2.2⟩

/-- Given $A(S) \subseteq S$, `IsNonlinearContractionOn φ A S` is equivalent to
`IsNonlinearContraction` for `hmaps.restrict A S S`. -/
theorem isNonlinearContractionOn_iff_restrict (hmaps : MapsTo A S S) :
    IsNonlinearContractionOn φ A S ↔ IsNonlinearContraction φ (hmaps.restrict A S S) :=
  ⟨fun h ↦ h.restrict,
    fun h ↦ ⟨hmaps.isDLipschitzOnWith_iff_restrict.mpr h.1, hmaps, h.2⟩⟩

/-- Every Dhage nonlinear contraction is a Boyd–Wong contraction. -/
theorem IsNonlinearContraction.isBoydWongContraction (hA : IsNonlinearContraction φ A) :
    IsBoydWongContraction φ A :=
  ⟨hA.isDFunction.isBoydWongFunction (fun _ hr ↦ hA.apply_lt_self hr), hA.dist_le⟩

/-- Every Dhage nonlinear contraction on $S$ is a Boyd–Wong contraction on $S$. -/
theorem IsNonlinearContractionOn.isBoydWongContractionOn (hA : IsNonlinearContractionOn φ A S) :
    IsBoydWongContractionOn φ A S :=
  ⟨hA.isDFunction.isBoydWongFunction (fun _ hr ↦ hA.apply_lt_self hr), hA.mapsTo,
    fun _ hx _ hy ↦ hA.dist_le hx hy⟩

/-- The control function of any Dhage nonlinear contraction is a Matkowski–Rus comparison function.
-/
theorem IsNonlinearContraction.isComparisonFunction (hA : IsNonlinearContraction φ A) :
    IsComparisonFunction φ :=
  hA.isDFunction.isComparisonFunction (fun _ hr ↦ hA.apply_lt_self hr)

/-- Every Dhage nonlinear contraction is a Matkowski $\varphi$-contraction. -/
theorem IsNonlinearContraction.isPhiContraction (hA : IsNonlinearContraction φ A) :
    IsPhiContraction φ A :=
  ⟨hA.isComparisonFunction, hA.dist_le⟩

/-- Every Dhage nonlinear contraction is a Meir–Keeler contraction. -/
theorem IsNonlinearContraction.isMeirKeelerContraction (hA : IsNonlinearContraction φ A) :
    IsMeirKeelerContraction A :=
  hA.isBoydWongContraction.isMeirKeelerContraction

/-- Every Banach `ContractingWith` map on a metric space is a Dhage nonlinear contraction with
linear control $r \mapsto K r$. -/
theorem _root_.ContractingWith.isNonlinearContraction {Y : Type*} [MetricSpace Y] {K : ℝ≥0}
    {f : Y → Y} (hf : ContractingWith K f) :
    IsNonlinearContraction (fun r ↦ (K : ℝ) * r) f :=
  ⟨lipschitzWith_iff_isDLipschitzWith.mp hf.toLipschitzWith,
    fun _ hr ↦ mul_lt_of_lt_one_left hr (NNReal.coe_lt_one.mpr hf.1)⟩

/-- Every Banach `ContractingWith` map on a metric space is a Boyd–Wong contraction with linear
control $r \mapsto K r$. -/
theorem _root_.ContractingWith.isBoydWongContraction {Y : Type*} [MetricSpace Y] {K : ℝ≥0}
    {f : Y → Y} (hf : ContractingWith K f) :
    IsBoydWongContraction (fun r ↦ (K : ℝ) * r) f :=
  hf.isNonlinearContraction.isBoydWongContraction

end NonlinearContractions

namespace IsNonlinearContraction

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {φ : ℝ → ℝ} {A : X → X}

/-- Fixed-point existence and uniqueness for a Dhage nonlinear contraction on a nonempty complete
metric space. -/
theorem existsUnique_fixedPt (hA : IsNonlinearContraction φ A) : ∃! p : X, IsFixedPt A p :=
  hA.isBoydWongContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Dhage nonlinear contraction on a nonempty complete metric
space. -/
@[expose]
noncomputable def fixedPoint (hA : IsNonlinearContraction φ A) : X :=
  hA.existsUnique_fixedPt.choose

/-- Explicit definition of `IsNonlinearContraction.fixedPoint`. -/
lemma fixedPoint_def (hA : IsNonlinearContraction φ A) :
    hA.fixedPoint = hA.existsUnique_fixedPt.choose :=
  rfl

/-- `IsNonlinearContraction.fixedPoint` is a fixed point of $A$. -/
theorem isFixedPt_fixedPoint (hA : IsNonlinearContraction φ A) : IsFixedPt A hA.fixedPoint :=
  hA.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsNonlinearContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hA : IsNonlinearContraction φ A) {q : X} (hq : IsFixedPt A q) :
    q = hA.fixedPoint :=
  hA.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Dhage nonlinear contraction on a nonempty complete metric space is
`{hA.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (hA : IsNonlinearContraction φ A) :
    fixedPoints A = {hA.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hy ↦ hA.eq_fixedPoint_of_isFixedPt hy, fun hy ↦ hy.symm ▸ hA.isFixedPt_fixedPoint⟩

/-- Every Picard orbit of a Dhage nonlinear contraction on a nonempty complete metric space
converges to `IsNonlinearContraction.fixedPoint`. -/
theorem tendsto_iterate (hA : IsNonlinearContraction φ A) (x₀ : X) :
    Tendsto (fun n ↦ A^[n] x₀) atTop (𝓝 hA.fixedPoint) :=
  hA.isBoydWongContraction.tendsto_iterate_of_isFixedPt hA.isFixedPt_fixedPoint x₀

end IsNonlinearContraction

namespace IsNonlinearContractionOn

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : ℝ → ℝ} {A : X → X} {S : Set X}

/-- Fixed-point existence and uniqueness on a nonempty closed invariant subset $S$ of a complete
metric space for a Dhage nonlinear contraction on $S$. -/
theorem existsUnique_fixedPt_mem (hA : IsNonlinearContractionOn φ A S) (hSc : IsClosed S)
    (hSne : S.Nonempty) : ∃! x : X, x ∈ S ∧ IsFixedPt A x :=
  hA.isBoydWongContractionOn.existsUnique_fixedPt_mem hSc hSne

/-- Every Picard orbit starting in $S$ under a Dhage nonlinear contraction on a nonempty closed
invariant subset $S$ converges to the unique fixed point in $S$. -/
theorem tendsto_iterate (hA : IsNonlinearContractionOn φ A S) (hSc : IsClosed S)
    (hSne : S.Nonempty) :
    ∀ x ∈ S,
      Tendsto (fun n ↦ A^[n] x) atTop (𝓝 (hA.isBoydWongContractionOn.fixedPoint hSc hSne)) :=
  hA.isBoydWongContractionOn.tendsto_iterate hSc hSne

end IsNonlinearContractionOn

/-- The canonical rational comparison function `ratComparison` is a Dhage $\mathcal{D}$-function.
-/
theorem isDFunction_ratComparison : IsDFunction ratComparison := by
  refine ⟨isComparisonFunction_ratComparison.mapsTo, ?_,
    isComparisonFunction_ratComparison.monotoneOn, by simp⟩
  rw [ratComparison_def]
  exact continuousOn_id.div (continuousOn_id.add continuousOn_const) fun r hr ↦ by
    have hr0 : 0 ≤ r := hr
    linarith

/-- The nonlinear witness `absDivMap` is $\mathcal{D}$-Lipschitzian with control `ratComparison`.
-/
theorem isDLipschitzWith_ratComparison_absDivMap : IsDLipschitzWith ratComparison absDivMap :=
  ⟨isDFunction_ratComparison, dist_absDivMap_le⟩

/-- The nonlinear witness `absDivMap` is a Dhage nonlinear contraction with control `ratComparison`.
-/
theorem isNonlinearContraction_ratComparison_absDivMap :
    IsNonlinearContraction ratComparison absDivMap :=
  ⟨isDLipschitzWith_ratComparison_absDivMap,
    fun _ hr ↦ isComparisonFunction_ratComparison.apply_lt_self hr⟩

end DhageDLipschitz

section BoydWongWitnesses

open Set Filter Function
open scoped Topology NNReal

/-- Adapted quadratic control function $\varphi_{\mathrm{BW}}(r) = \max(r - r^2, 0)$,
inspired by the quadratic branch in Boyd and Wong's Remark 3. -/
@[expose]
def boydWongQuadControl (r : ℝ) : ℝ := max (r - r ^ 2) 0

/-- Explicit unfolding identity for `boydWongQuadControl`. -/
lemma boydWongQuadControl_def :
    boydWongQuadControl = fun r : ℝ ↦ max (r - r ^ 2) 0 :=
  rfl

/-- Evaluation formula for `boydWongQuadControl r`. -/
@[simp, grind =]
lemma boydWongQuadControl_apply (r : ℝ) : boydWongQuadControl r = max (r - r ^ 2) 0 :=
  rfl

/-- Adapted quadratic separating self-map $T_{\mathrm{BW}}(x) = x - x^2$ on $[0, 1]$.
This is not the original map of Boyd and Wong's Remark 3, whose interval branch uses
$x - x^2/2$ and whose domain also includes the integers from $2$ onward. -/
@[expose]
def boydWongQuadMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.val - x.val ^ 2, by nlinarith [x.property.1, x.property.2],
    by nlinarith [x.property.1, x.property.2]⟩

/-- Explicit unfolding identity for `boydWongQuadMap`. -/
lemma boydWongQuadMap_def :
    boydWongQuadMap = fun x : Set.Icc (0 : ℝ) 1 ↦
      ⟨x.val - x.val ^ 2, by nlinarith [x.property.1, x.property.2],
        by nlinarith [x.property.1, x.property.2]⟩ :=
  rfl

/-- Underlying real value of `boydWongQuadMap x`. -/
@[simp, grind =]
lemma coe_boydWongQuadMap (x : Set.Icc (0 : ℝ) 1) : (boydWongQuadMap x : ℝ) = x.val - x.val ^ 2 :=
  rfl

/-- The quadratic control function `boydWongQuadControl` is a Boyd–Wong control function. -/
theorem isBoydWongFunction_boydWongQuadControl : IsBoydWongFunction boydWongQuadControl := by
  refine ⟨fun r _ ↦ le_max_right _ _, Continuous.continuousOn ?_, fun r hr ↦ ?_⟩
  · rw [boydWongQuadControl_def]
    fun_prop
  · rw [boydWongQuadControl_apply, max_lt_iff]
    exact ⟨sub_lt_self r (sq_pos_of_pos hr), hr⟩

/-- `boydWongQuadControl` is not monotone on $[0, \infty)$: $\varphi_{\mathrm{BW}}(1/2) = 1/4 > 0 =
\varphi_{\mathrm{BW}}(1)$. -/
theorem not_monotoneOn_boydWongQuadControl : ¬ MonotoneOn boydWongQuadControl (Ici 0) := by
  intro hmono
  have hle := hmono (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num) (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (by norm_num)
  norm_num [boydWongQuadControl_apply] at hle

/-- `boydWongQuadControl` is not a Dhage $\mathcal{D}$-function (because it fails monotonicity on
$[0, \infty)$). -/
theorem not_isDFunction_boydWongQuadControl : ¬ IsDFunction boydWongQuadControl := fun h ↦
  not_monotoneOn_boydWongQuadControl h.monotoneOn

/-- `boydWongQuadControl` is not a Matkowski–Rus comparison function. -/
theorem not_isComparisonFunction_boydWongQuadControl :
    ¬ IsComparisonFunction boydWongQuadControl := fun h ↦
  not_monotoneOn_boydWongQuadControl h.monotoneOn

/-- Exact quadratic contraction bound
$d(T_{\mathrm{BW}}(x), T_{\mathrm{BW}}(y)) \le d(x, y) - d(x, y)^2$ on $[0, 1]$. -/
theorem dist_boydWongQuadMap_le_sub_sq (x y : Set.Icc (0 : ℝ) 1) :
    dist (boydWongQuadMap x) (boydWongQuadMap y) ≤ dist x y - (dist x y) ^ 2 := by
  have hx0 : 0 ≤ x.val := x.property.1
  have hx1 : x.val ≤ 1 := x.property.2
  have hy0 : 0 ≤ y.val := y.property.1
  have hy1 : y.val ≤ 1 := y.property.2
  have hfac : |1 - (x.val + y.val)| ≤ 1 - |x.val - y.val| := by
    rw [abs_le]
    constructor
    · suffices |x.val - y.val| ≤ 2 - (x.val + y.val) by linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · suffices |x.val - y.val| ≤ x.val + y.val by linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_boydWongQuadMap, coe_boydWongQuadMap,
    Real.dist_eq, Real.dist_eq,
    show (x.val - x.val ^ 2) - (y.val - y.val ^ 2) = (x.val - y.val) * (1 - (x.val + y.val)) by
      ring,
    abs_mul]
  calc |x.val - y.val| * |1 - (x.val + y.val)|
      ≤ |x.val - y.val| * (1 - |x.val - y.val|) := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
    _ = |x.val - y.val| - |x.val - y.val| ^ 2 := by ring

/-- `boydWongQuadMap` is a Boyd–Wong contraction on $[0, 1]$ with non-monotone control
`boydWongQuadControl`. -/
theorem isBoydWongContraction_boydWongQuadMap :
    IsBoydWongContraction boydWongQuadControl boydWongQuadMap :=
  ⟨isBoydWongFunction_boydWongQuadControl,
    fun x y ↦ (dist_boydWongQuadMap_le_sub_sq x y).trans (le_max_left _ _)⟩

/-- `⟨0, ...⟩` is the unique fixed point of `boydWongQuadMap` in $[0, 1]$. -/
theorem isFixedPt_boydWongQuadMap_iff (x : Set.Icc (0 : ℝ) 1) :
    IsFixedPt boydWongQuadMap x ↔ x = ⟨0, le_rfl, zero_le_one⟩ := by
  constructor
  · intro hx
    have hval : x.val - x.val ^ 2 = x.val := congr_arg Subtype.val hx
    have hx0 : x.val = 0 := by nlinarith
    exact Subtype.ext hx0
  · rintro rfl
    ext
    norm_num

/-- `boydWongQuadMap` is not a Banach contraction (`ContractingWith`) for any $K \in
\mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_boydWongQuadMap (K : ℝ≥0) : ¬ ContractingWith K boydWongQuadMap := by
  intro hK
  have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
  let r : ℝ := (1 - (K : ℝ)) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_le : r ≤ 1 := by dsimp [r]; linarith [K.coe_nonneg]
  let x : Set.Icc (0 : ℝ) 1 := ⟨r, hr_pos.le, hr_le⟩
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hle := hK.dist_le_mul x z
  have hsub_pos : 0 ≤ r - r ^ 2 := by nlinarith
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_boydWongQuadMap, coe_boydWongQuadMap] at hle
  simp only [x, z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.dist_eq, abs_of_nonneg hsub_pos, abs_of_pos hr_pos] at hle
  have hlt : (K : ℝ) * r < r - r ^ 2 := by
    have h1 : (K : ℝ) < 1 - r := by dsimp [r]; linarith
    nlinarith
  linarith

/-- Negative witness: the identity map on $\mathbb{R}$ is not a Boyd–Wong contraction for any
control function $\varphi$. -/
theorem not_exists_isBoydWongContraction_id :
    ¬ ∃ φ, IsBoydWongContraction φ (id : ℝ → ℝ) :=
  fun ⟨_, h⟩ ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

/-- Separating witness between Boyd–Wong control functions and Dhage $\mathcal{D}$-functions: there
exists a Boyd–Wong control function that is not a Dhage $\mathcal{D}$-function. -/
theorem exists_isBoydWongFunction_not_isDFunction :
    ∃ φ : ℝ → ℝ, IsBoydWongFunction φ ∧ ¬ IsDFunction φ :=
  ⟨boydWongQuadControl, isBoydWongFunction_boydWongQuadControl, not_isDFunction_boydWongQuadControl⟩

/-- Non-vacuity separating witness: $[0, 1]$ is a `Nontrivial` complete metric space admitting a
Boyd–Wong contraction with non-monotone control that fails to be `ContractingWith` for any $K$. -/
theorem exists_nontrivial_isBoydWongContraction_not_contractingWith :
    ∃ (X : Type) (m : MetricSpace X) (φ : ℝ → ℝ) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsBoydWongContraction X m.toPseudoMetricSpace φ T ∧ ¬ IsDFunction φ ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
      fun h ↦ by norm_num [Subtype.ext_iff] at h⟩
  exact ⟨Set.Icc (0 : ℝ) 1, inferInstance, boydWongQuadControl, boydWongQuadMap, hnt,
    isClosed_Icc.completeSpace_coe, isBoydWongContraction_boydWongQuadMap,
    not_isDFunction_boydWongQuadControl, not_contractingWith_boydWongQuadMap⟩

end BoydWongWitnesses
