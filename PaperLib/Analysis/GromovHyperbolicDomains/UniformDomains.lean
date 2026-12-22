module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import TauCeti.Topology.MetricSpace.Length

/-!
# John Domains, Uniform Domains, and the Gehring--Osgood Theorem

This module develops Fritz John's twisted-cone domains (`Metric.IsJohnCurve`,
`Metric.IsJohnDomainWithCenter`, `Metric.IsJohnDomain`), Martio--Sarvas uniform domains
(`Metric.IsUniformCurve`, `Metric.IsUniformDomain`), their structural hierarchy and canonical
Euclidean examples and counterexamples, and the quantitative Gehring--Osgood two-sided
quasihyperbolic bound along smooth uniform curves in real normed spaces:

- **John and uniform curves and domains (`Metric.IsJohnCurve`, `Metric.IsJohnDomainWithCenter`,
  `Metric.IsJohnDomain`, `Metric.IsUniformCurve`, `Metric.IsUniformDomain`)**: formulated in
  pseudometric spaces via `TauCeti.IsCurveJoining`, `eVariationOn`, and `Metric.boundaryDist`, with
  bounded-variation consequences and monotonicity in $A \ge 1$.
- **Path-connectedness, boundedness, and uniform-to-John inclusion
  (`Metric.IsJohnDomain.isPathConnected`, `Metric.IsUniformDomain.isPathConnected`,
  `Metric.IsJohnDomain.isBounded`, `Metric.IsUniformDomain.isJohnDomainWithCenter_of_dist_le`)**:
  John and nonempty uniform domains are path-connected; $A$-John domains with center $x_0$ satisfy
  $\mathrm{dist}(x, y) \le 2 A\,\delta_s(x_0)$ and are bounded; and bounded open proper $A$-uniform
  domains of diameter at most $D \ge 0$ are $\max(A, 2 A^2 D / \delta_s(x_0))$-John around any
  $x_0 \in s$.
- **Normed balls, real intervals, and the non-uniform convex planar strip
  (`Metric.isJohnDomainWithCenter_ball`, `Metric.isUniformDomain_Ioi_zero`,
  `Metric.not_isJohnDomain_Ioi_zero`, `Metric.isUniformDomain_Ioo`,
  `Metric.isJohnDomainWithCenter_Ioo`, `Metric.planarInfiniteStrip`,
  `Metric.not_isUniformDomain_planarInfiniteStrip`)**: open balls $B(c, r)$ in nontrivial real
  normed spaces are $1$-John with center $c$; $(0, \infty) \subset \mathbb{R}$ is $1$-uniform yet
  not $A$-John for any $A$; intervals $(a, b)$ ($a < b$) are $1$-uniform and $1$-John with center
  $(a + b) / 2$; and $\mathbb{R} \times (-1, 1) \subset \mathbb{R}^2$ is open and convex yet fails
  $A$-uniformity for every $A \in \mathbb{R}$.
- **Gehring--Osgood two-sided quasihyperbolic bound
  (`Metric.quasihyperbolicLength_le_of_uniform_speed`,
  `Metric.gehring_osgood_uniform_curve_bounds`)**: along smooth uniform curves in an open proper
  subset $s \subsetneq E$, $j_s(x, y) \le k_s(\gamma; 0, 1) \le 2 A (2 A + 1)\,j_s(x, y)$.

## Main declarations

- `Metric.IsJohnCurve`, `Metric.IsJohnDomainWithCenter`, `Metric.IsJohnDomain`: $A$-John curves and
  domains in pseudometric spaces.
- `Metric.IsUniformCurve`, `Metric.IsUniformDomain`: $A$-uniform curves and domains in pseudometric
  spaces.
- `Metric.IsJohnDomainWithCenter.isPathConnected`, `Metric.IsJohnDomain.isPathConnected`,
  `Metric.IsUniformDomain.isPathConnected`: path-connectedness of John and nonempty uniform domains.
- `Metric.IsJohnDomainWithCenter.dist_center_le`, `Metric.IsJohnDomainWithCenter.dist_le`,
  `Metric.IsJohnDomain.isBounded`: radius/diameter bounds and boundedness of John domains.
- `Metric.IsUniformDomain.isJohnDomainWithCenter_of_dist_le`: inclusion of bounded open proper
  uniform domains into John domains.
- `Metric.isJohnDomainWithCenter_ball`, `Metric.isJohnDomain_ball`: open balls in nontrivial real
  normed spaces are $1$-John domains.
- `Metric.isUniformDomain_Ioi_zero`, `Metric.not_isJohnDomain_Ioi_zero`,
  `Metric.isUniformDomain_Ioo`, `Metric.isJohnDomainWithCenter_Ioo`: real interval examples.
- `Metric.planarInfiniteStrip`, `Metric.isOpen_planarInfiniteStrip`,
  `Metric.convex_planarInfiniteStrip`, `Metric.not_isUniformDomain_planarInfiniteStrip`: open
  convex planar infinite strip counterexample.
- `Metric.quasihyperbolicLength_le_of_uniform_speed`,
  `Metric.gehring_osgood_uniform_curve_bounds`: Gehring--Osgood quasihyperbolic bounds.

## References

* Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae, *Further Study on Domains and
  Quasihyperbolic Distances*, arXiv:2207.08039 (2022) (source licensed under CC BY 4.0).
-/

namespace Metric

@[expose] public section

open MeasureTheory Set TauCeti
open scoped ENNReal

/-! ### John curves, John domains, uniform curves, and uniform domains -/

section JohnAndUniformDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ is an **$A$-John curve** in $s \subseteq X$ from $x_0$ to
$x$ if $1 \le A$, $\gamma$ continuously joins $x_0$ to $x$ on $[0, 1]$ inside $s$, and
$\mathrm{Var}_{[t, 1]}(\gamma) \le A\,\delta_s(\gamma(t))$ for all $t \in [0, 1]$. -/
def IsJohnCurve (s : Set X) (A : ℝ) (γ : ℝ → X) (x₀ x : X) : Prop :=
  1 ≤ A ∧ IsCurveJoining γ x₀ x ∧ MapsTo γ (Icc 0 1) s ∧
    ∀ t ∈ Icc (0 : ℝ) 1, eVariationOn γ (Icc t 1) ≤ ENNReal.ofReal (A * boundaryDist s (γ t))

/-- Definitional unfolding of `Metric.IsJohnCurve`. -/
lemma isJohnCurve_def (s : Set X) (A : ℝ) (γ : ℝ → X) (x₀ x : X) :
    IsJohnCurve s A γ x₀ x = (1 ≤ A ∧ IsCurveJoining γ x₀ x ∧ MapsTo γ (Icc 0 1) s ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        eVariationOn γ (Icc t 1) ≤ ENNReal.ofReal (A * boundaryDist s (γ t))) := rfl

/-- Characterization of `Metric.IsJohnCurve`. -/
@[simp, grind =]
lemma isJohnCurve_iff {s : Set X} {A : ℝ} {γ : ℝ → X} {x₀ x : X} :
    IsJohnCurve s A γ x₀ x ↔ 1 ≤ A ∧ IsCurveJoining γ x₀ x ∧ MapsTo γ (Icc 0 1) s ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        eVariationOn γ (Icc t 1) ≤ ENNReal.ofReal (A * boundaryDist s (γ t)) := Iff.rfl

/-- A subset $s \subseteq X$ is an **$A$-John domain with center $x_0$** if $1 \le A$, $x_0 \in s$,
and every $x \in s$ can be joined from $x_0$ by an $A$-John curve in $s$. -/
def IsJohnDomainWithCenter (s : Set X) (x₀ : X) (A : ℝ) : Prop :=
  1 ≤ A ∧ x₀ ∈ s ∧ ∀ x ∈ s, ∃ γ : ℝ → X, IsJohnCurve s A γ x₀ x

/-- Definitional unfolding of `Metric.IsJohnDomainWithCenter`. -/
lemma isJohnDomainWithCenter_def (s : Set X) (x₀ : X) (A : ℝ) :
    IsJohnDomainWithCenter s x₀ A =
      (1 ≤ A ∧ x₀ ∈ s ∧ ∀ x ∈ s, ∃ γ : ℝ → X, IsJohnCurve s A γ x₀ x) := rfl

/-- Characterization of `Metric.IsJohnDomainWithCenter`. -/
@[simp, grind =]
lemma isJohnDomainWithCenter_iff {s : Set X} {x₀ : X} {A : ℝ} :
    IsJohnDomainWithCenter s x₀ A ↔
      1 ≤ A ∧ x₀ ∈ s ∧ ∀ x ∈ s, ∃ γ : ℝ → X, IsJohnCurve s A γ x₀ x := Iff.rfl

/-- A subset $s \subseteq X$ is an **$A$-John domain** if there exists a center $x_0 \in s$ for
which $s$ is an $A$-John domain with center $x_0$. -/
def IsJohnDomain (s : Set X) (A : ℝ) : Prop :=
  ∃ x₀ ∈ s, IsJohnDomainWithCenter s x₀ A

/-- Definitional unfolding of `Metric.IsJohnDomain`. -/
lemma isJohnDomain_def (s : Set X) (A : ℝ) :
    IsJohnDomain s A = (∃ x₀ ∈ s, IsJohnDomainWithCenter s x₀ A) := rfl

/-- Characterization of `Metric.IsJohnDomain`. -/
@[simp, grind =]
lemma isJohnDomain_iff {s : Set X} {A : ℝ} :
    IsJohnDomain s A ↔ ∃ x₀ ∈ s, IsJohnDomainWithCenter s x₀ A := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to X$ is an **$A$-uniform curve** in $s \subseteq X$ from $x$ to
$y$ if $1 \le A$, $\gamma$ continuously joins $x$ to $y$ on $[0, 1]$ inside $s$,
$\mathrm{Var}_{[0, 1]}(\gamma) \le A\,\mathrm{dist}(x, y)$, and
$\min(\mathrm{Var}_{[0, t]}(\gamma), \mathrm{Var}_{[t, 1]}(\gamma)) \le A\,\delta_s(\gamma(t))$
for all $t \in [0, 1]$. -/
def IsUniformCurve (s : Set X) (A : ℝ) (γ : ℝ → X) (x y : X) : Prop :=
  1 ≤ A ∧ IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) s ∧
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (A * dist x y) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
        ENNReal.ofReal (A * boundaryDist s (γ t))

/-- Definitional unfolding of `Metric.IsUniformCurve`. -/
lemma isUniformCurve_def (s : Set X) (A : ℝ) (γ : ℝ → X) (x y : X) :
    IsUniformCurve s A γ x y = (1 ≤ A ∧ IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) s ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (A * dist x y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
        ENNReal.ofReal (A * boundaryDist s (γ t))) := rfl

/-- Characterization of `Metric.IsUniformCurve`. -/
@[simp, grind =]
lemma isUniformCurve_iff {s : Set X} {A : ℝ} {γ : ℝ → X} {x y : X} :
    IsUniformCurve s A γ x y ↔ 1 ≤ A ∧ IsCurveJoining γ x y ∧ MapsTo γ (Icc 0 1) s ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (A * dist x y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
        ENNReal.ofReal (A * boundaryDist s (γ t)) := Iff.rfl

/-- A subset $s \subseteq X$ is an **$A$-uniform domain** if $1 \le A$ and every pair $x, y \in s$
can be joined by an $A$-uniform curve in $s$. -/
def IsUniformDomain (s : Set X) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsUniformCurve s A γ x y

/-- Definitional unfolding of `Metric.IsUniformDomain`. -/
lemma isUniformDomain_def (s : Set X) (A : ℝ) :
    IsUniformDomain s A = (1 ≤ A ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsUniformCurve s A γ x y) := rfl

/-- Characterization of `Metric.IsUniformDomain`. -/
@[simp, grind =]
lemma isUniformDomain_iff {s : Set X} {A : ℝ} :
    IsUniformDomain s A ↔ 1 ≤ A ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ γ : ℝ → X, IsUniformCurve s A γ x y := Iff.rfl

section ProjectionsAndMono

variable {s : Set X} {A A₁ A₂ : ℝ} {γ : ℝ → X} {x₀ x y : X}

/-- The John constant of an $A$-John curve satisfies $1 \le A$. -/
lemma IsJohnCurve.one_le (h : IsJohnCurve s A γ x₀ x) : 1 ≤ A := (isJohnCurve_iff.mp h).1

/-- Every $A$-John curve from $x_0$ to $x$ continuously joins $x_0$ to $x$ on $[0, 1]$. -/
lemma IsJohnCurve.isCurveJoining (h : IsJohnCurve s A γ x₀ x) : IsCurveJoining γ x₀ x :=
  (isJohnCurve_iff.mp h).2.1

/-- Every $A$-John curve in $s$ maps $[0, 1]$ into $s$. -/
lemma IsJohnCurve.mapsTo (h : IsJohnCurve s A γ x₀ x) : MapsTo γ (Icc 0 1) s :=
  (isJohnCurve_iff.mp h).2.2.1

/-- Along an $A$-John curve in $s$, the tail variation on $[t, 1]$ is at most
$A\,\delta_s(\gamma(t))$ for every $t \in [0, 1]$. -/
lemma IsJohnCurve.eVariationOn_le (h : IsJohnCurve s A γ x₀ x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eVariationOn γ (Icc t 1) ≤ ENNReal.ofReal (A * boundaryDist s (γ t)) :=
  (isJohnCurve_iff.mp h).2.2.2 t ht

/-- Every $A$-John curve has bounded total variation on $[0, 1]$. -/
lemma IsJohnCurve.boundedVariationOn (h : IsJohnCurve s A γ x₀ x) :
    BoundedVariationOn γ (Icc 0 1) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.eVariationOn_le (left_mem_Icc.mpr zero_le_one))

/-- The endpoints of an $A$-John curve in $s$ are path-joined inside $s$. -/
lemma IsJohnCurve.joinedIn (h : IsJohnCurve s A γ x₀ x) : JoinedIn s x₀ x :=
  JoinedIn.ofLine h.isCurveJoining.continuousOn h.isCurveJoining.source h.isCurveJoining.target
    h.mapsTo.image_subset

/-- Monotonicity of `Metric.IsJohnCurve` in the John constant $A$. -/
theorem IsJohnCurve.mono (hA : A₁ ≤ A₂) (h : IsJohnCurve s A₁ γ x₀ x) : IsJohnCurve s A₂ γ x₀ x :=
  isJohnCurve_iff.mpr ⟨h.one_le.trans hA, h.isCurveJoining, h.mapsTo, fun t ht ↦
    (h.eVariationOn_le ht).trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right hA (boundaryDist_nonneg s (γ t))⟩

/-- The John constant of an $A$-John domain with center $x_0$ satisfies $1 \le A$. -/
lemma IsJohnDomainWithCenter.one_le (h : IsJohnDomainWithCenter s x₀ A) : 1 ≤ A :=
  (isJohnDomainWithCenter_iff.mp h).1

/-- The center $x_0$ of an $A$-John domain with center $x_0$ belongs to the domain $s$. -/
lemma IsJohnDomainWithCenter.center_mem (h : IsJohnDomainWithCenter s x₀ A) : x₀ ∈ s :=
  (isJohnDomainWithCenter_iff.mp h).2.1

/-- Every point $x \in s$ of an $A$-John domain with center $x_0$ can be reached from $x_0$ by an
$A$-John curve in $s$. -/
lemma IsJohnDomainWithCenter.exists_isJohnCurve (h : IsJohnDomainWithCenter s x₀ A) (hx : x ∈ s) :
    ∃ γ : ℝ → X, IsJohnCurve s A γ x₀ x := (isJohnDomainWithCenter_iff.mp h).2.2 x hx

/-- Every $A$-John domain with a specified center $x_0$ is an $A$-John domain. -/
lemma IsJohnDomainWithCenter.isJohnDomain (h : IsJohnDomainWithCenter s x₀ A) : IsJohnDomain s A :=
  isJohnDomain_iff.mpr ⟨x₀, h.center_mem, h⟩

/-- Monotonicity of `Metric.IsJohnDomainWithCenter` in the John constant $A$. -/
theorem IsJohnDomainWithCenter.mono (hA : A₁ ≤ A₂) (h : IsJohnDomainWithCenter s x₀ A₁) :
    IsJohnDomainWithCenter s x₀ A₂ :=
  isJohnDomainWithCenter_iff.mpr ⟨h.one_le.trans hA, h.center_mem, fun _ hx ↦
    let ⟨γ, hγ⟩ := h.exists_isJohnCurve hx; ⟨γ, hγ.mono hA⟩⟩

/-- The John constant of an $A$-John domain satisfies $1 \le A$. -/
lemma IsJohnDomain.one_le (h : IsJohnDomain s A) : 1 ≤ A :=
  let ⟨_, _, hx₀⟩ := isJohnDomain_iff.mp h; hx₀.one_le

/-- Every $A$-John domain is nonempty. -/
lemma IsJohnDomain.nonempty (h : IsJohnDomain s A) : s.Nonempty :=
  let ⟨x₀, hx₀, _⟩ := isJohnDomain_iff.mp h; ⟨x₀, hx₀⟩

/-- Monotonicity of `Metric.IsJohnDomain` in the John constant $A$. -/
theorem IsJohnDomain.mono (hA : A₁ ≤ A₂) (h : IsJohnDomain s A₁) : IsJohnDomain s A₂ :=
  let ⟨x₀, hx₀, hc⟩ := isJohnDomain_iff.mp h; isJohnDomain_iff.mpr ⟨x₀, hx₀, hc.mono hA⟩

/-- The uniformity constant of an $A$-uniform curve satisfies $1 \le A$. -/
lemma IsUniformCurve.one_le (h : IsUniformCurve s A γ x y) : 1 ≤ A := (isUniformCurve_iff.mp h).1

/-- Every $A$-uniform curve from $x$ to $y$ continuously joins $x$ to $y$ on $[0, 1]$. -/
lemma IsUniformCurve.isCurveJoining (h : IsUniformCurve s A γ x y) : IsCurveJoining γ x y :=
  (isUniformCurve_iff.mp h).2.1

/-- Every $A$-uniform curve in $s$ maps $[0, 1]$ into $s$. -/
lemma IsUniformCurve.mapsTo (h : IsUniformCurve s A γ x y) : MapsTo γ (Icc 0 1) s :=
  (isUniformCurve_iff.mp h).2.2.1

/-- The total variation of an $A$-uniform curve from $x$ to $y$ on $[0, 1]$ is at most
$A\,\mathrm{dist}(x, y)$. -/
lemma IsUniformCurve.eVariationOn_Icc_le (h : IsUniformCurve s A γ x y) :
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (A * dist x y) := (isUniformCurve_iff.mp h).2.2.2.1

/-- Along an $A$-uniform curve in $s$, the shorter of the head and tail variations at
$t \in [0, 1]$ is at most $A\,\delta_s(\gamma(t))$. -/
lemma IsUniformCurve.min_eVariationOn_le (h : IsUniformCurve s A γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    min (eVariationOn γ (Icc 0 t)) (eVariationOn γ (Icc t 1)) ≤
      ENNReal.ofReal (A * boundaryDist s (γ t)) := (isUniformCurve_iff.mp h).2.2.2.2 t ht

/-- Every $A$-uniform curve has bounded total variation on $[0, 1]$. -/
lemma IsUniformCurve.boundedVariationOn (h : IsUniformCurve s A γ x y) :
    BoundedVariationOn γ (Icc 0 1) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.eVariationOn_Icc_le

/-- The endpoints of an $A$-uniform curve in $s$ are path-joined inside $s$. -/
lemma IsUniformCurve.joinedIn (h : IsUniformCurve s A γ x y) : JoinedIn s x y :=
  JoinedIn.ofLine h.isCurveJoining.continuousOn h.isCurveJoining.source h.isCurveJoining.target
    h.mapsTo.image_subset

/-- Monotonicity of `Metric.IsUniformCurve` in the uniformity constant $A$. -/
theorem IsUniformCurve.mono (hA : A₁ ≤ A₂) (h : IsUniformCurve s A₁ γ x y) :
    IsUniformCurve s A₂ γ x y :=
  isUniformCurve_iff.mpr ⟨h.one_le.trans hA, h.isCurveJoining, h.mapsTo,
    h.eVariationOn_Icc_le.trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right hA dist_nonneg,
    fun t ht ↦ (h.min_eVariationOn_le ht).trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right hA (boundaryDist_nonneg s (γ t))⟩

/-- The uniformity constant of an $A$-uniform domain satisfies $1 \le A$. -/
lemma IsUniformDomain.one_le (h : IsUniformDomain s A) : 1 ≤ A := (isUniformDomain_iff.mp h).1

/-- Any two points $x, y \in s$ of an $A$-uniform domain can be joined by an $A$-uniform curve in
$s$. -/
lemma IsUniformDomain.exists_isUniformCurve (h : IsUniformDomain s A) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : ℝ → X, IsUniformCurve s A γ x y := (isUniformDomain_iff.mp h).2 x hx y hy

/-- Monotonicity of `Metric.IsUniformDomain` in the uniformity constant $A$. -/
theorem IsUniformDomain.mono (hA : A₁ ≤ A₂) (h : IsUniformDomain s A₁) : IsUniformDomain s A₂ :=
  isUniformDomain_iff.mpr ⟨h.one_le.trans hA, fun _ hx _ hy ↦
    let ⟨γ, hγ⟩ := h.exists_isUniformCurve hx hy; ⟨γ, hγ.mono hA⟩⟩

end ProjectionsAndMono

end JohnAndUniformDefs

/-! ### Path-connectedness, boundedness, and uniform-to-John inclusion -/

section StructureAndInclusions

variable {X : Type*} [PseudoMetricSpace X]

/-- Every $A$-John domain with center $x_0$ is path-connected. -/
theorem IsJohnDomainWithCenter.isPathConnected {s : Set X} {x₀ : X} {A : ℝ}
    (h : IsJohnDomainWithCenter s x₀ A) : IsPathConnected s := by
  rw [isPathConnected_iff]
  refine ⟨⟨x₀, h.center_mem⟩, fun _ hx _ hy ↦ ?_⟩
  obtain ⟨γx, hγx⟩ := h.exists_isJohnCurve hx
  obtain ⟨γy, hγy⟩ := h.exists_isJohnCurve hy
  exact hγx.joinedIn.symm.trans hγy.joinedIn

/-- Every $A$-John domain is path-connected. -/
theorem IsJohnDomain.isPathConnected {s : Set X} {A : ℝ} (h : IsJohnDomain s A) :
    IsPathConnected s :=
  let ⟨_, _, hx₀⟩ := isJohnDomain_iff.mp h; hx₀.isPathConnected

/-- Every nonempty $A$-uniform domain is path-connected. -/
theorem IsUniformDomain.isPathConnected {s : Set X} {A : ℝ} (hs : s.Nonempty)
    (h : IsUniformDomain s A) : IsPathConnected s := by
  rw [isPathConnected_iff]
  refine ⟨hs, fun _ hx _ hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := h.exists_isUniformCurve hx hy
  exact hγ.joinedIn

/-- In an $A$-John domain $s$ with center $x_0$, every point $x \in s$ lies within distance
$A\,\delta_s(x_0)$ of $x_0$. -/
theorem IsJohnDomainWithCenter.dist_center_le {s : Set X} {x₀ : X} {A : ℝ}
    (h : IsJohnDomainWithCenter s x₀ A) {x : X} (hx : x ∈ s) :
    dist x₀ x ≤ A * boundaryDist s x₀ := by
  obtain ⟨γ, hγ⟩ := h.exists_isJohnCurve hx
  have hed : ENNReal.ofReal (dist x₀ x) ≤ ENNReal.ofReal (A * boundaryDist s x₀) := by
    rw [← edist_dist]
    refine hγ.isCurveJoining.edist_le.trans ?_
    simpa only [hγ.isCurveJoining.source] using hγ.eVariationOn_le (left_mem_Icc.mpr zero_le_one)
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (zero_le_one.trans h.one_le) (boundaryDist_nonneg s x₀))).mp hed

/-- In an $A$-John domain $s$ with center $x_0$, any two points $x, y \in s$ satisfy
$\mathrm{dist}(x, y) \le 2 A\,\delta_s(x_0)$. -/
theorem IsJohnDomainWithCenter.dist_le {s : Set X} {x₀ : X} {A : ℝ}
    (h : IsJohnDomainWithCenter s x₀ A) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist x y ≤ 2 * A * boundaryDist s x₀ := by
  linarith [dist_triangle_left x y x₀, h.dist_center_le hx, h.dist_center_le hy]

/-- Every $A$-John domain is metrically bounded. -/
theorem IsJohnDomain.isBounded {s : Set X} {A : ℝ} (h : IsJohnDomain s A) :
    Bornology.IsBounded s := by
  obtain ⟨x₀, -, hx₀⟩ := isJohnDomain_iff.mp h
  exact Metric.isBounded_iff.mpr ⟨2 * A * boundaryDist s x₀, fun _ hx _ hy ↦ hx₀.dist_le hx hy⟩

/-- **Bounded open uniform domains are John domains**: if $s \subsetneq X$ is an open $A$-uniform
domain with $s^c \neq \emptyset$, $x_0 \in s$, and $0 \le D$ bounds pairwise distances on $s$,
then $s$ is a $C$-John domain with center $x_0$ for $C = \max(A, 2 A^2 D / \delta_s(x_0))$. -/
theorem IsUniformDomain.isJohnDomainWithCenter_of_dist_le {s : Set X} {A D : ℝ} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) (hunif : IsUniformDomain s A) {x₀ : X} (hx₀ : x₀ ∈ s) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    IsJohnDomainWithCenter s x₀ (max A (2 * A ^ 2 * D / boundaryDist s x₀)) := by
  let C : ℝ := max A (2 * A ^ 2 * D / boundaryDist s x₀)
  have hA : 1 ≤ A := hunif.one_le
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hδ₀ : 0 < boundaryDist s x₀ := boundaryDist_pos_of_isOpen hs hne hx₀
  refine isJohnDomainWithCenter_iff.mpr ⟨hA.trans (le_max_left _ _), hx₀, fun x hx ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hunif.exists_isUniformCurve hx₀ hx
  refine ⟨γ, isJohnCurve_iff.mpr ⟨hA.trans (le_max_left _ _), hγ.isCurveJoining, hγ.mapsTo,
    fun t ht ↦ ?_⟩⟩
  rcases le_total (eVariationOn γ (Icc t 1)) (eVariationOn γ (Icc 0 t)) with h_tail | h_head
  · have hmin : eVariationOn γ (Icc t 1) ≤ ENNReal.ofReal (A * boundaryDist s (γ t)) := by
      simpa only [min_eq_right h_tail] using hγ.min_eVariationOn_le ht
    exact hmin.trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (boundaryDist_nonneg s (γ t))
  · have hvar0t : eVariationOn γ (Icc 0 t) ≤ ENNReal.ofReal (A * boundaryDist s (γ t)) := by
      simpa only [min_eq_left h_head] using hγ.min_eVariationOn_le ht
    have hδt_lb : boundaryDist s x₀ / (2 * A) ≤ boundaryDist s (γ t) := by
      rcases le_or_gt (eVariationOn γ (Icc 0 t)) (ENNReal.ofReal (boundaryDist s x₀ / 2)) with
        hsmall | hlarge
      · have hed : ENNReal.ofReal (dist x₀ (γ t)) ≤ ENNReal.ofReal (boundaryDist s x₀ / 2) := by
          rw [← edist_dist]
          have hsrc : edist x₀ (γ t) = edist (γ 0) (γ t) := by rw [hγ.isCurveJoining.source]
          exact (hsrc ▸ eVariationOn.edist_le γ (s := Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).trans
            hsmall
        have hdist : dist x₀ (γ t) ≤ boundaryDist s x₀ / 2 :=
          (ENNReal.ofReal_le_ofReal_iff (half_pos hδ₀).le).mp hed
        have hhalf : boundaryDist s x₀ / 2 ≤ boundaryDist s (γ t) := by
          linarith [(le_abs_self _).trans (abs_boundaryDist_sub_le s x₀ (γ t))]
        exact (div_le_div_of_nonneg_left hδ₀.le zero_lt_two (by linarith)).trans hhalf
      · have hreal : boundaryDist s x₀ / 2 ≤ A * boundaryDist s (γ t) :=
          (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA_pos.le (boundaryDist_nonneg s (γ t)))).mp
            (hlarge.le.trans hvar0t)
        rw [div_le_iff₀ (by positivity)]
        linarith
    have hvar_AD : eVariationOn γ (Icc t 1) ≤ ENNReal.ofReal (A * D) :=
      (eVariationOn.mono γ (Icc_subset_Icc_left ht.1)).trans <|
        hγ.eVariationOn_Icc_le.trans <| ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_left (hdiam x₀ hx₀ x hx) hA_pos.le
    refine hvar_AD.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcoef_nonneg : 0 ≤ 2 * A ^ 2 * D / boundaryDist s x₀ :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg A)) hD) hδ₀.le
    have hsplit : A * D = (2 * A ^ 2 * D / boundaryDist s x₀) * (boundaryDist s x₀ / (2 * A)) := by
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have hδ₀_ne : boundaryDist s x₀ ≠ 0 := hδ₀.ne'
      field_simp
    calc A * D
        = (2 * A ^ 2 * D / boundaryDist s x₀) * (boundaryDist s x₀ / (2 * A)) := hsplit
      _ ≤ (2 * A ^ 2 * D / boundaryDist s x₀) * boundaryDist s (γ t) :=
          mul_le_mul_of_nonneg_left hδt_lb hcoef_nonneg
      _ ≤ C * boundaryDist s (γ t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (boundaryDist_nonneg s (γ t))

end StructureAndInclusions

/-! ### Normed open balls and one-dimensional canonical domains -/

section NormedBallsAndRealIntervals

private lemma eVariationOn_lineMap_Icc_left {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eVariationOn (AffineMap.lineMap x y) (Icc 0 t) = ENNReal.ofReal (t * dist x y) := by
  have hseg := isGeodesicSegment_lineMap x y
  rw [hseg.eVariationOn_eq_edist (left_mem_Icc.mpr zero_le_one) ht ht.1, hseg.source, edist_dist,
    hseg.dist_source_apply ht]

private lemma eVariationOn_lineMap_Icc_right {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eVariationOn (AffineMap.lineMap x y) (Icc t 1) = ENNReal.ofReal ((1 - t) * dist x y) := by
  have hseg := isGeodesicSegment_lineMap x y
  rw [hseg.eVariationOn_eq_edist ht (right_mem_Icc.mpr zero_le_one) ht.2, hseg.target, edist_dist,
    hseg.dist_apply_target ht]

/-- **Open balls in nontrivial real normed spaces are $1$-John domains**: for every center $c \in E$
and radius $r > 0$, $B(c, r)$ is a $1$-John domain with center $c$. -/
theorem isJohnDomainWithCenter_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) : IsJohnDomainWithCenter (ball c r) c 1 := by
  refine isJohnDomainWithCenter_iff.mpr ⟨le_rfl, mem_ball_self hr, fun x hx ↦ ?_⟩
  let γ : ℝ → E := AffineMap.lineMap c x
  have hseg : IsGeodesicSegment γ c x := isGeodesicSegment_lineMap c x
  have hcx : dist c x < r := by simpa only [mem_ball, dist_comm] using hx
  have hmaps : MapsTo γ (Icc 0 1) (ball c r) := fun t ht ↦ by
    rw [mem_ball, dist_comm, hseg.dist_source_apply ht]
    nlinarith [ht.1, ht.2, dist_nonneg (x := c) (y := x)]
  refine ⟨γ, isJohnCurve_iff.mpr ⟨le_rfl, hseg.isCurveJoining, hmaps, fun t ht ↦ ?_⟩⟩
  rw [eVariationOn_lineMap_Icc_right c x ht, boundaryDist_ball c (hmaps ht), dist_comm _ c,
    hseg.dist_source_apply ht, one_mul]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, ht.2])

/-- Every open ball $B(c, r)$ of positive radius $r > 0$ in a nontrivial real normed space is a
$1$-John domain. -/
theorem isJohnDomain_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {r : ℝ} (hr : 0 < r) : IsJohnDomain (ball c r) 1 :=
  (isJohnDomainWithCenter_ball c hr).isJohnDomain

/-- On an open upper ray $(a, \infty) \subset \mathbb{R}$, $\delta_{(a, \infty)}(x) = x - a$ for
$x > a$. -/
theorem boundaryDist_Ioi {a x : ℝ} (hx : x ∈ Ioi a) : boundaryDist (Ioi a) x = x - a := by
  have ha_notMem : a ∈ (Ioi a)ᶜ := by simp
  refine le_antisymm ((boundaryDist_le_dist_of_notMem ha_notMem).trans_eq ?_) ?_
  · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)]
  · rw [boundaryDist_def, le_infDist ⟨a, ha_notMem⟩]
    intro z hz
    rw [mem_compl_iff, mem_Ioi, not_lt] at hz
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.out])]
    linarith

/-- **The open half-line $(0, \infty)$ is a $1$-uniform domain**. -/
theorem isUniformDomain_Ioi_zero : IsUniformDomain (Ioi (0 : ℝ)) 1 := by
  refine isUniformDomain_iff.mpr ⟨le_rfl, fun x hx y hy ↦ ?_⟩
  let γ : ℝ → ℝ := AffineMap.lineMap x y
  have hseg : IsGeodesicSegment γ x y := isGeodesicSegment_lineMap x y
  have hmaps : MapsTo γ (Icc 0 1) (Ioi (0 : ℝ)) := fun _ ht ↦ (convex_Ioi 0).lineMap_mem hx hy ht
  have htot : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (1 * dist x y) := by
    rw [hseg.eVariationOn_eq, edist_dist, one_mul]
  refine ⟨γ, isUniformCurve_iff.mpr ⟨le_rfl, hseg.isCurveJoining, hmaps, htot, fun t ht ↦ ?_⟩⟩
  rw [eVariationOn_lineMap_Icc_left x y ht, eVariationOn_lineMap_Icc_right x y ht,
    boundaryDist_Ioi (hmaps ht), sub_zero, one_mul]
  change min _ _ ≤ ENNReal.ofReal (AffineMap.lineMap x y t)
  rw [AffineMap.lineMap_apply_ring]
  rcases le_total x y with hxy | hyx
  · refine (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    nlinarith [ht.1, ht.2, hx.out]
  · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    nlinarith [ht.1, ht.2, hy.out]

/-- **The open half-line $(0, \infty)$ is not an $A$-John domain for any $A \in \mathbb{R}$**,
separating uniform domains from John domains. -/
theorem not_isJohnDomain_Ioi_zero (A : ℝ) : ¬ IsJohnDomain (Ioi (0 : ℝ)) A := by
  intro h
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h.isBounded
  let y : ℝ := max 2 (C + 2)
  have hy : y ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left 2 (C + 2))
  have hle : dist (1 : ℝ) y ≤ C := hC zero_lt_one hy
  have h1y : 1 ≤ y := le_trans (by norm_num) (le_max_left 2 (C + 2))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at hle
  linarith [le_max_right 2 (C + 2)]

/-- On $(a, b) \subset \mathbb{R}$, $\delta_{(a, b)}(x) = \min(x - a, b - x)$ for $x \in (a, b)$. -/
theorem boundaryDist_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) :
    boundaryDist (Ioo a b) x = min (x - a) (b - x) := by
  have ha_notMem : a ∈ (Ioo a b)ᶜ := by simp
  have hb_notMem : b ∈ (Ioo a b)ᶜ := by simp
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (boundaryDist_le_dist_of_notMem ha_notMem).trans_eq <| by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
  · exact (boundaryDist_le_dist_of_notMem hb_notMem).trans_eq <| by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]
  · rw [boundaryDist_def, le_infDist ⟨a, ha_notMem⟩]
    intro z hz
    rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hza | hbz
    · refine (min_le_left _ _).trans ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith
    · refine (min_le_right _ _).trans ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
      linarith

/-- **Every open interval $(a, b) \subset \mathbb{R}$ is a $1$-uniform domain**. -/
theorem isUniformDomain_Ioo (a b : ℝ) : IsUniformDomain (Ioo a b) 1 := by
  refine isUniformDomain_iff.mpr ⟨le_rfl, fun x hx y hy ↦ ?_⟩
  let γ : ℝ → ℝ := AffineMap.lineMap x y
  have hseg : IsGeodesicSegment γ x y := isGeodesicSegment_lineMap x y
  have hmaps : MapsTo γ (Icc 0 1) (Ioo a b) := fun _ ht ↦ (convex_Ioo a b).lineMap_mem hx hy ht
  have htot : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (1 * dist x y) := by
    rw [hseg.eVariationOn_eq, edist_dist, one_mul]
  refine ⟨γ, isUniformCurve_iff.mpr ⟨le_rfl, hseg.isCurveJoining, hmaps, htot, fun t ht ↦ ?_⟩⟩
  rw [eVariationOn_lineMap_Icc_left x y ht, eVariationOn_lineMap_Icc_right x y ht,
    boundaryDist_Ioo (hmaps ht), one_mul]
  have hγt : γ t = (1 - t) * x + t * y := AffineMap.lineMap_apply_ring x y t
  rcases le_total x y with hxy | hyx
  · have hd : dist x y = y - x := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    rcases le_total t (1 - t) with htl | htr
    · exact (min_le_left _ _).trans <| ENNReal.ofReal_le_ofReal <|
        le_min (by nlinarith [ht.1, ht.2, hx.1, hy.2]) (by nlinarith [ht.1, ht.2, hx.1, hy.2])
    · exact (min_le_right _ _).trans <| ENNReal.ofReal_le_ofReal <|
        le_min (by nlinarith [ht.1, ht.2, hx.1, hy.2]) (by nlinarith [ht.1, ht.2, hx.1, hy.2])
  · have hd : dist x y = x - y := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    rcases le_total t (1 - t) with htl | htr
    · exact (min_le_left _ _).trans <| ENNReal.ofReal_le_ofReal <|
        le_min (by nlinarith [ht.1, ht.2, hy.1, hx.2]) (by nlinarith [ht.1, ht.2, hy.1, hx.2])
    · exact (min_le_right _ _).trans <| ENNReal.ofReal_le_ofReal <|
        le_min (by nlinarith [ht.1, ht.2, hy.1, hx.2]) (by nlinarith [ht.1, ht.2, hy.1, hx.2])

/-- **Every nonempty bounded open interval $(a, b)$ ($a < b$) is a $1$-John domain with center
$(a + b) / 2$**. -/
theorem isJohnDomainWithCenter_Ioo {a b : ℝ} (hab : a < b) :
    IsJohnDomainWithCenter (Ioo a b) ((a + b) / 2) 1 := by
  have hball : ball ((a + b) / 2) ((b - a) / 2) = Ioo a b := by
    ext z
    rw [mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
    constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
  exact hball ▸ isJohnDomainWithCenter_ball ((a + b) / 2) (half_pos (sub_pos.mpr hab))

/-- Every nonempty bounded open interval $(a, b)$ ($a < b$) is a $1$-John domain. -/
theorem isJohnDomain_Ioo {a b : ℝ} (hab : a < b) : IsJohnDomain (Ioo a b) 1 :=
  (isJohnDomainWithCenter_Ioo hab).isJohnDomain

end NormedBallsAndRealIntervals

/-! ### Convex planar infinite strip counterexample -/

section PlanarInfiniteStrip

/-- The **planar infinite strip** $S = \mathbb{R} \times (-1, 1) \subset \mathbb{R}^2$, modeled in
`EuclideanSpace ℝ (Fin 2)` as `{p | p 1 ∈ Ioo (-1) 1}`. -/
def planarInfiniteStrip : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ∈ Ioo (-1 : ℝ) 1}

/-- Definitional unfolding of `Metric.planarInfiniteStrip`. -/
lemma planarInfiniteStrip_def :
    planarInfiniteStrip = {p : EuclideanSpace ℝ (Fin 2) | p 1 ∈ Ioo (-1 : ℝ) 1} := rfl

/-- Membership characterization for `Metric.planarInfiniteStrip`. -/
@[simp, grind =]
lemma mem_planarInfiniteStrip_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarInfiniteStrip ↔ -1 < p 1 ∧ p 1 < 1 := Iff.rfl

/-- The planar infinite strip $\mathbb{R} \times (-1, 1)$ is open in $\mathbb{R}^2$. -/
theorem isOpen_planarInfiniteStrip : IsOpen planarInfiniteStrip :=
  isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- The planar infinite strip $\mathbb{R} \times (-1, 1)$ is convex in $\mathbb{R}^2$. -/
theorem convex_planarInfiniteStrip : Convex ℝ planarInfiniteStrip :=
  fun _ hp _ hq _ _ ha hb hab ↦ (convex_Ioo (-1 : ℝ) 1) hp hq ha hb hab

/-- The planar infinite strip $\mathbb{R} \times (-1, 1)$ is nonempty. -/
theorem planarInfiniteStrip_nonempty : planarInfiniteStrip.Nonempty := ⟨0, by simp⟩

/-- The complement of $\mathbb{R} \times (-1, 1)$ in $\mathbb{R}^2$ is nonempty. -/
theorem planarInfiniteStrip_compl_nonempty : planarInfiniteStripᶜ.Nonempty := ⟨!₂[0, 1], by simp⟩

/-- Every point of $\mathbb{R} \times (-1, 1)$ has boundary distance at most $1$. -/
theorem boundaryDist_planarInfiniteStrip_le_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planarInfiniteStrip) : boundaryDist planarInfiniteStrip p ≤ 1 := by
  rw [mem_planarInfiniteStrip_iff] at hp
  let s : ℝ := if 0 ≤ p 1 then 1 else -1
  let q : EuclideanSpace ℝ (Fin 2) := !₂[p 0, s]
  have hq_notMem : q ∈ planarInfiniteStripᶜ := by
    rw [mem_compl_iff, mem_planarInfiniteStrip_iff]; dsimp [q, s]; split_ifs <;> simp
  refine (boundaryDist_le_dist_of_notMem hq_notMem).trans ?_
  rw [dist_eq_norm]
  have hsq : ‖p - q‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : (p - q) 0 = 0 := by simp [q]
    have h1 : |p 1 - s| ≤ 1 := by
      dsimp [s]
      split_ifs with hs0
      · rw [abs_of_nonpos (by linarith [hp.2])]; linarith
      · rw [sub_neg_eq_add, abs_of_pos (by linarith [hp.1])]; linarith
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at h0 ⊢
    have h0' : p 0 - q 0 = 0 := h0
    rw [h0', abs_zero]
    have h1_sq : |p 1 - q 1| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa [q] using h1)
    linarith
  nlinarith [norm_nonneg (p - q)]

/-- **The convex planar infinite strip $\mathbb{R} \times (-1, 1)$ fails to be an $A$-uniform domain
for every $A \in \mathbb{R}$**: convexity and openness do not imply uniformity on unbounded
domains. -/
theorem not_isUniformDomain_planarInfiniteStrip (A : ℝ) :
    ¬ IsUniformDomain planarInfiniteStrip A := by
  intro hunif
  have hA : 1 ≤ A := hunif.one_le
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[4 * A, 0]
  obtain ⟨γ, hγ⟩ := hunif.exists_isUniformCurve (x := x) (y := y) (by simp [x]) (by simp [y])
  let u : ℝ → ℝ := fun t ↦ (γ t) 0
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn
      hγ.isCurveJoining.continuousOn
  have hu0 : u 0 = 0 := by simp [u, hγ.isCurveJoining.source, x]
  have hu1 : u 1 = 4 * A := by simp [u, hγ.isCurveJoining.target, y]
  obtain ⟨t₀, ht₀, hut₀⟩ := intermediate_value_Icc zero_le_one hu_cont
    (show 2 * A ∈ Icc (u 0) (u 1) by rw [hu0, hu1, mem_Icc]; exact ⟨by linarith, by linarith⟩)
  have hcoord_le : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b → |u b - u a| = 2 * A →
      ENNReal.ofReal (2 * A) ≤ eVariationOn γ (Icc a b) := fun a b _ _ hab hdiff ↦ by
    have hle : 2 * A ≤ dist (γ a) (γ b) := by
      rw [dist_comm, dist_eq_norm, ← hdiff]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs, u] using PiLp.norm_apply_le (γ b - γ a) 0
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (edist_dist (γ a) (γ b) ▸ eVariationOn.edist_le γ (s := Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  have hvar0 : ENNReal.ofReal (2 * A) ≤ eVariationOn γ (Icc 0 t₀) :=
    hcoord_le 0 t₀ ⟨le_rfl, zero_le_one⟩ ht₀ ht₀.1
      (by rw [hut₀, hu0, sub_zero, abs_of_nonneg (by linarith)])
  have hvar1 : ENNReal.ofReal (2 * A) ≤ eVariationOn γ (Icc t₀ 1) :=
    hcoord_le t₀ 1 ht₀ ⟨zero_le_one, le_rfl⟩ ht₀.2
      (by rw [hu1, hut₀, show 4 * A - 2 * A = 2 * A by ring, abs_of_nonneg (by linarith)])
  have hδ_le : boundaryDist planarInfiniteStrip (γ t₀) ≤ 1 :=
    boundaryDist_planarInfiniteStrip_le_one (hγ.mapsTo ht₀)
  have hupper : ENNReal.ofReal (2 * A) ≤ ENNReal.ofReal A :=
    (le_min hvar0 hvar1).trans <| (hγ.min_eVariationOn_le ht₀).trans <|
      ENNReal.ofReal_le_ofReal (by nlinarith [boundaryDist_nonneg planarInfiniteStrip (γ t₀)])
  linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ A)).mp hupper]

end PlanarInfiniteStrip

/-! ### Gehring--Osgood two-sided quasihyperbolic bound along smooth uniform curves -/

section GehringOsgood

private lemma integral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x⁻¹ = Real.log (b / a) := by
  have hlog_deriv : ∀ x ∈ uIcc a b, HasDerivAt Real.log x⁻¹ x := fun x hx ↦
    Real.hasDerivAt_log (ha.trans_le (uIcc_of_le hab ▸ hx).1).ne'
  have hint_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun x hx ↦ (ha.trans_le hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_inv,
    Real.log_div (ha.trans_le hab).ne' ha.ne']

private lemma log_one_add_mul_le {A u : ℝ} (hA : 1 ≤ A) (hu : 0 ≤ u) :
    Real.log (1 + A * u) ≤ A * Real.log (1 + u) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have h1 : ∫ t in (0 : ℝ)..u, (1 * t + 1)⁻¹ = Real.log (1 + u) := by
    rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ ↦ x⁻¹) one_ne_zero 1,
      mul_zero, zero_add, one_mul, integral_inv_Icc one_pos (by linarith)]
    simp [add_comm]
  have h2 : A * ∫ t in (0 : ℝ)..u, (A * t + 1)⁻¹ = Real.log (1 + A * u) := by
    rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ ↦ x⁻¹) hA_pos.ne' 1,
      mul_zero, zero_add, integral_inv_Icc one_pos (by nlinarith), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hA_pos.ne', one_mul, div_one, add_comm]
  rw [← h1, ← h2]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hu ?_ ?_ fun t ht ↦
    inv_anti₀ (by linarith [ht.1]) (by nlinarith [ht.1])) hA_pos.le
  · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hu]
    exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).inv₀
      fun t ht ↦ (by nlinarith [ht.1] : (0 : ℝ) < A * t + 1).ne'
  · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hu]
    exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).inv₀
      fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < 1 * t + 1).ne'

private lemma quasihyperbolicLength_zero_half_le_of_uniform_speed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {A L : ℝ} (hA : 1 ≤ A) (hL_nonneg : 0 ≤ L) {γ γ' : ℝ → E} {x y : E} (hx : γ 0 = x)
    (hy : γ 1 = y) (hL : L ≤ A * dist x y) (hγ : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s) (hspeed : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ' t‖ ≤ L)
    (hcigar : ∀ t ∈ Icc (0 : ℝ) 1, min t (1 - t) * L ≤ A * boundaryDist s (γ t)) :
    quasihyperbolicLength s γ 0 (1 / 2) ≤ A * (2 * A + 1) * distRatio s x y := by
  have hhalf_sub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hhalf_Ioo : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
  have hδx : 0 < boundaryDist s x :=
    hx ▸ boundaryDist_pos_of_isOpen hs hne (hmem 0 (left_mem_Icc.mpr zero_le_one))
  have hδy : 0 < boundaryDist s y :=
    hy ▸ boundaryDist_pos_of_isOpen hs hne (hmem 1 (right_mem_Icc.mpr zero_le_one))
  have hdist_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2), dist x (γ t) ≤ t * L := by
    intro t ht
    have ht_sub : Icc 0 t ⊆ Icc 0 1 := (Icc_subset_Icc_right ht.2).trans hhalf_sub
    have ht_Ioo : Ioo 0 t ⊆ Ioo 0 1 := (Ioo_subset_Ioo_right ht.2).trans hhalf_Ioo
    have hdisp : ‖γ t - γ 0‖ ≤ TauCeti.densityLength (fun _ : ℝ ↦ L) id 0 t := by
      refine TauCeti.norm_sub_le_densityLength (uIcc_of_le ht.1 ▸ hγ.mono ht_sub)
        (fun τ hτ ↦
          (hderiv τ (ht_Ioo (uIoo_of_le ht.1 ▸ hτ))).differentiableAt.differentiableWithinAt)
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
        ((continuousOn_const (c := L * 1)).intervalIntegrable.congr_uIoo
          fun τ _ ↦ by rw [deriv_id, norm_one])
      rw [uIoo_of_le ht.1] at hτ
      rw [(hderiv τ (ht_Ioo hτ)).deriv, deriv_id, norm_one, mul_one]
      exact hspeed τ (ht_Ioo hτ)
    rw [← hx, dist_comm, dist_eq_norm]
    refine hdisp.trans_eq ?_
    rw [TauCeti.densityLength_eq_integral ht.1 fun τ _ ↦ hasDerivAt_id τ]
    simp [mul_comm]
  have hδ_lb : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      boundaryDist s x + t * L ≤ (2 * A + 1) * boundaryDist s (γ t) := fun t ht ↦ by
    have h1 : boundaryDist s x - t * L ≤ boundaryDist s (γ t) := by
      linarith [(le_abs_self _).trans (abs_boundaryDist_sub_le s x (γ t)), hdist_le t ht]
    have h2 : t * L ≤ A * boundaryDist s (γ t) := by
      simpa only [min_eq_left (by linarith [ht.2] : t ≤ 1 - t)] using hcigar t (hhalf_sub ht)
    linarith
  have h0half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hqh_int : IntervalIntegrable
      (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume 0 (1 / 2) :=
    intervalIntegrable_quasihyperbolicSpeed hs hne (uIcc_of_le h0half ▸ hγ.mono hhalf_sub)
      (uIoo_of_le h0half ▸ fun t ht ↦ hderiv t (hhalf_Ioo ht))
      (uIcc_of_le h0half ▸ hγ'.mono hhalf_sub)
      (uIcc_of_le h0half ▸ fun t ht ↦ hmem t (hhalf_sub ht))
  let g : ℝ → ℝ := fun t ↦ (2 * A + 1) * L / (boundaryDist s x + t * L)
  have hg_cont : ContinuousOn g (Icc 0 (1 / 2)) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (add_pos_of_pos_of_nonneg hδx (mul_nonneg ht.1 hL_nonneg)).ne'
  have hg_id_int : IntervalIntegrable (fun t ↦ g (id t) * ‖deriv id t‖) volume 0 (1 / 2) :=
    ((uIcc_of_le h0half ▸ hg_cont).mul
      (continuousOn_const (c := (1 : ℝ)))).intervalIntegrable.congr_uIoo
      fun t _ ↦ by rw [deriv_id, norm_one]; rfl
  have hint_le : quasihyperbolicLength s γ 0 (1 / 2) ≤ ∫ t in (0 : ℝ)..(1 / 2), g t := by
    rw [quasihyperbolicLength_def]
    refine (TauCeti.densityLength_le_densityLength hqh_int hg_id_int
      (Filter.Eventually.of_forall fun t ht ↦ ?_)).trans_eq ?_
    · rw [uIoo_of_le h0half] at ht
      have ht_Icc : t ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self ht
      have hδt : 0 < boundaryDist s (γ t) :=
        boundaryDist_pos_of_isOpen hs hne (hmem t (hhalf_sub ht_Icc))
      have hden_pos : 0 < boundaryDist s x + t * L :=
        add_pos_of_pos_of_nonneg hδx (mul_nonneg ht_Icc.1 hL_nonneg)
      have h2A1 : 0 < 2 * A + 1 := by linarith
      rw [(hderiv t (hhalf_Ioo ht)).deriv, deriv_id, norm_one, mul_one, id_eq,
        quasihyperbolicDensity_def, ← div_eq_inv_mul]
      calc ‖γ' t‖ / boundaryDist s (γ t)
          ≤ L / boundaryDist s (γ t) := div_le_div_of_nonneg_right (hspeed t (hhalf_Ioo ht)) hδt.le
        _ = (2 * A + 1) * L / ((2 * A + 1) * boundaryDist s (γ t)) := by
            rw [mul_div_mul_left _ _ h2A1.ne']
        _ ≤ (2 * A + 1) * L / (boundaryDist s x + t * L) :=
            div_le_div_of_nonneg_left (mul_nonneg h2A1.le hL_nonneg) hden_pos (hδ_lb t ht_Icc)
    · rw [TauCeti.densityLength_eq_integral h0half fun t _ ↦ hasDerivAt_id t]; simp
  have hg_eval : ∫ t in (0 : ℝ)..(1 / 2), g t =
      (2 * A + 1) * Real.log (1 + L / (2 * boundaryDist s x)) := by
    rcases hL_nonneg.eq_or_lt with rfl | hL_pos
    · simp [g]
    · have hcongr : ∫ t in (0 : ℝ)..(1 / 2), g t =
          ((2 * A + 1) * L) * ∫ t in (0 : ℝ)..(1 / 2), (L * t + boundaryDist s x)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [g]; rw [div_eq_mul_inv, mul_comm t L, add_comm (boundaryDist s x)]
      rw [hcongr, intervalIntegral.integral_comp_mul_add (fun r : ℝ ↦ r⁻¹) hL_pos.ne'
        (boundaryDist s x), mul_zero, zero_add, integral_inv_Icc hδx (by linarith), smul_eq_mul]
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hδx_ne : boundaryDist s x ≠ 0 := hδx.ne'
      have harg : (L * (1 / 2) + boundaryDist s x) / boundaryDist s x =
          1 + L / (2 * boundaryDist s x) := by field_simp; ring
      rw [harg, mul_assoc (2 * A + 1), ← mul_assoc L L⁻¹, mul_inv_cancel₀ hL_ne, one_mul]
  have hmin_pos : 0 < min (boundaryDist s x) (boundaryDist s y) := lt_min hδx hδy
  let u : ℝ := dist x y / min (boundaryDist s x) (boundaryDist s y)
  have hquot_le : L / (2 * boundaryDist s x) ≤ A * u := by
    calc L / (2 * boundaryDist s x)
        ≤ L / boundaryDist s x := div_le_div_of_nonneg_left hL_nonneg hδx (by linarith)
      _ ≤ (A * dist x y) / boundaryDist s x := div_le_div_of_nonneg_right hL hδx.le
      _ ≤ (A * dist x y) / min (boundaryDist s x) (boundaryDist s y) :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) dist_nonneg) hmin_pos
            (min_le_left _ _)
      _ = A * u := mul_div_assoc A _ _
  have hlog_step : Real.log (1 + L / (2 * boundaryDist s x)) ≤ A * distRatio s x y := by
    calc Real.log (1 + L / (2 * boundaryDist s x))
        ≤ Real.log (1 + A * u) :=
          Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (by positivity))
            (add_le_add_right hquot_le 1)
      _ ≤ A * Real.log (1 + u) := log_one_add_mul_le hA (div_nonneg dist_nonneg hmin_pos.le)
      _ = A * distRatio s x y := by rw [distRatio_eq_log]
  rw [hg_eval] at hint_le
  linarith [hint_le, mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ 2 * A + 1)]

/-- **Gehring--Osgood quasihyperbolic upper bound along smooth uniform curves**: for any open proper
subset $s \subsetneq E$ of a real normed space $E$ and any $C^1$ curve $\gamma : [0, 1] \to s$ from
$x$ to $y$ with speed bounded by $L \le A\,\mathrm{dist}(x, y)$ ($1 \le A$, $0 \le L$) and cigar
clearance $\min(t, 1 - t) L \le A\,\delta_s(\gamma(t))$, one has
$k_s(\gamma; 0, 1) \le 2 A (2 A + 1)\,j_s(x, y)$. -/
theorem quasihyperbolicLength_le_of_uniform_speed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) {A L : ℝ} (hA : 1 ≤ A)
    (hL_nonneg : 0 ≤ L) {γ γ' : ℝ → E} {x y : E} (hx : γ 0 = x) (hy : γ 1 = y)
    (hL : L ≤ A * dist x y) (hγ : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s) (hspeed : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ' t‖ ≤ L)
    (hcigar : ∀ t ∈ Icc (0 : ℝ) 1, min t (1 - t) * L ≤ A * boundaryDist s (γ t)) :
    quasihyperbolicLength s γ 0 1 ≤ 2 * A * (2 * A + 1) * distRatio s x y := by
  have hfirst : quasihyperbolicLength s γ 0 (1 / 2) ≤ A * (2 * A + 1) * distRatio s x y :=
    quasihyperbolicLength_zero_half_le_of_uniform_speed hs hne hA hL_nonneg hx hy hL hγ hderiv
      hγ' hmem hspeed hcigar
  let φ : ℝ → ℝ := fun t ↦ -1 * t + 1
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_Icc : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hφ_Ioo : MapsTo φ (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun t ht ↦
    ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hrev_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (γ ∘ φ) (-γ' (φ t)) t := fun t ht ↦ by
    have hφ_d : HasDerivAt φ (-1) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-1 : ℝ)).add_const 1
    simpa only [neg_one_smul] using (hderiv (φ t) (hφ_Ioo ht)).scomp t hφ_d
  have hrev := quasihyperbolicLength_zero_half_le_of_uniform_speed hs hne hA hL_nonneg
    (x := y) (y := x) (by simpa [φ] using hy) (by simpa [φ] using hx) (dist_comm x y ▸ hL)
    (hγ.comp hφ_cont.continuousOn hφ_Icc) hrev_deriv ((hγ'.comp hφ_cont.continuousOn hφ_Icc).neg)
    (fun t ht ↦ hmem (φ t) (hφ_Icc ht))
    (fun t ht ↦ by simpa only [norm_neg] using hspeed (φ t) (hφ_Ioo ht)) fun t ht ↦ by
      have hmin_eq : min t (1 - t) = min (φ t) (1 - φ t) := by
        rw [show 1 - φ t = t by dsimp [φ]; ring, show φ t = 1 - t by dsimp [φ]; ring, min_comm]
      simpa only [Function.comp_apply, hmin_eq] using hcigar (φ t) (hφ_Icc ht)
  have hrev_eq : quasihyperbolicLength s (γ ∘ φ) 0 (1 / 2) =
      quasihyperbolicLength s γ (1 / 2) 1 := by
    change quasihyperbolicLength s (fun t ↦ γ (-1 * t + 1)) 0 (1 / 2) = _
    rw [quasihyperbolicLength_comp_mul_add, show (-1 : ℝ) * 0 + 1 = 1 by ring,
      show (-1 : ℝ) * (1 / 2) + 1 = 1 / 2 by ring, quasihyperbolicLength_symm]
  rw [hrev_eq, distRatio_comm s y x] at hrev
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint : IntervalIntegrable
      (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume 0 1 :=
    intervalIntegrable_quasihyperbolicSpeed hs hne (uIcc_of_le h01 ▸ hγ)
      (uIoo_of_le h01 ▸ hderiv) (uIcc_of_le h01 ▸ hγ') (uIcc_of_le h01 ▸ hmem)
  have hhalf_mem : (1 / 2 : ℝ) ∈ uIcc 0 1 := by rw [uIcc_of_le h01, mem_Icc]; norm_num
  linarith [quasihyperbolicLength_add hhalf_mem hint]

/-- **Gehring--Osgood two-sided quasihyperbolic bound along smooth uniform curves**: under the
hypotheses of `Metric.quasihyperbolicLength_le_of_uniform_speed`, the quasihyperbolic path length
satisfies both the Gehring--Palka lower bound and the Gehring--Osgood upper bound:
$j_s(x, y) \le k_s(\gamma; 0, 1) \le 2 A (2 A + 1)\,j_s(x, y)$. -/
theorem gehring_osgood_uniform_curve_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) {A L : ℝ} (hA : 1 ≤ A) (hL_nonneg : 0 ≤ L)
    {γ γ' : ℝ → E} {x y : E} (hx : γ 0 = x) (hy : γ 1 = y) (hL : L ≤ A * dist x y)
    (hγ : ContinuousOn γ (Icc 0 1)) (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ' t‖ ≤ L)
    (hcigar : ∀ t ∈ Icc (0 : ℝ) 1, min t (1 - t) * L ≤ A * boundaryDist s (γ t)) :
    distRatio s x y ≤ quasihyperbolicLength s γ 0 1 ∧
      quasihyperbolicLength s γ 0 1 ≤ 2 * A * (2 * A + 1) * distRatio s x y := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ⟨?_, quasihyperbolicLength_le_of_uniform_speed hs hne hA hL_nonneg hx hy hL hγ hderiv
    hγ' hmem hspeed hcigar⟩
  rw [← hx, ← hy]
  exact distRatio_le_quasihyperbolicLength hs hne (uIcc_of_le h01 ▸ hγ)
    (uIoo_of_le h01 ▸ hderiv) (uIcc_of_le h01 ▸ hγ') (uIcc_of_le h01 ▸ hmem)

end GehringOsgood

/-! ### Non-vacuity and non-tautology witnesses -/

section NonVacuityWitnesses

/-- Positive and negative witnesses for `Metric.IsJohnDomain` on $\mathbb{R}$: $(0, 1)$ is a
$1$-John domain, whereas $(0, \infty)$ is not. -/
theorem exists_and_not_isJohnDomain_real :
    (∃ s : Set ℝ, IsJohnDomain s 1) ∧ (∃ s : Set ℝ, ¬ IsJohnDomain s 1) :=
  ⟨⟨Ioo 0 1, isJohnDomain_Ioo zero_lt_one⟩, ⟨Ioi 0, not_isJohnDomain_Ioi_zero 1⟩⟩

/-- Positive witness for `Metric.IsUniformDomain` among nonempty proper open subsets of
$\mathbb{R}$: the upper half-line $(0, \infty)$ is $1$-uniform. -/
theorem exists_isUniformDomain_real :
    ∃ s : Set ℝ, IsOpen s ∧ s.Nonempty ∧ sᶜ.Nonempty ∧ IsUniformDomain s 1 :=
  ⟨Ioi 0, isOpen_Ioi, ⟨1, zero_lt_one⟩, ⟨0, by simp⟩, isUniformDomain_Ioi_zero⟩

/-- Negative witness for `Metric.IsUniformDomain` among open, nonempty, proper, convex subsets of
$\mathbb{R}^2$. -/
theorem exists_not_isUniformDomain_euclideanPlane :
    ∃ s : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen s ∧ Convex ℝ s ∧ s.Nonempty ∧ sᶜ.Nonempty ∧ ¬ IsUniformDomain s 1 :=
  ⟨planarInfiniteStrip, isOpen_planarInfiniteStrip, convex_planarInfiniteStrip,
    planarInfiniteStrip_nonempty, planarInfiniteStrip_compl_nonempty,
    not_isUniformDomain_planarInfiniteStrip 1⟩

end NonVacuityWitnesses

end

end Metric
