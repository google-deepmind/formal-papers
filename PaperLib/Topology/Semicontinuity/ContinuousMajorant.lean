module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.TietzeExtension

/-!
# Continuous Majorant Cones and Semicontinuous Majorant Interpolation

This module develops continuous majorant and minorant cones in $C(X, \mathbb{R})$ for arbitrary
functions $g : X \to \mathbb{R}$ on a topological space $X$, together with normal-space and
compact-normal-space continuous majorant interpolation across decompositions $X = U \sqcup A$ with
closed $A \subseteq X$ and $U = X \setminus A$.

Given bounded upper semicontinuous $\varphi : X \to \mathbb{R}$ whose restrictions $\varphi|_U$ and
$\varphi|_A$ are continuous, a subset $U' \subseteq X$ with $\overline{U'} \subseteq U$, and
$\varepsilon > 0$, Tietze extension and Urysohn separation construct $\psi \in C(X, \mathbb{R})$
such that $\varphi \le \psi$ everywhere, $\psi = \varphi$ on $U'$,
$|\psi - \varphi| \le \varepsilon$ on $A$, and $|\psi(x)| \le M + \varepsilon$ for every global
bound $|\varphi| \le M$ (equivalently $|\psi(x)| \le \sup_{y \in X} |\varphi(y)| + \varepsilon$
when $|\varphi|$ is bounded above).

## Main declarations

- `continuousMajorantSet`, `continuousMinorantSet`: cones of continuous majorants and minorants in
  $C(X, \mathbb{R})$, with negation duality, order monotonicity, additive/conic closure, and
  evaluation bounds.
- `UpperSemicontinuous.bddAbove_range`, `LowerSemicontinuous.bddBelow_range`: compactness bounds for
  real-valued semicontinuous functions on compact spaces.
- `IsContinuousMajorantInterpolant`, `isContinuousMajorantInterpolant_iff_sSup`:
  totalized-value-safe continuous majorant interpolation predicate and its guarded `sSup`
  characterization.
- `exists_isContinuousMajorantInterpolant_of_normalSpace`,
  `exists_isContinuousMajorantInterpolant`, `continuousMajorantInterpolant`: existence and chosen
  interpolant on normal and compact normal spaces.
- `iccClosedRight`, `iccOpenFarLeft`, `iccRightIndicator`,
  `exists_isContinuousMajorantInterpolant_iccRightIndicator`,
  `not_isContinuousMajorantInterpolant_iccRightIndicator_zero`,
  `exists_not_isContinuousMajorantInterpolant_iccRightIndicator`: concrete non-vacuity and
  non-tautology witnesses on $[-1, 1]$.
-/

@[expose] public section

section BoundedImageHelpers

open Set

private lemma exists_abs_le_of_bddBelow_image_of_bddAbove_image {α : Type*} {s : Set α}
    {g : α → ℝ} (hbelow : BddBelow (g '' s)) (habove : BddAbove (g '' s)) :
    ∃ C : ℝ, ∀ y ∈ s, |g y| ≤ C := by
  obtain ⟨m, hm⟩ := hbelow
  obtain ⟨M, hM⟩ := habove
  refine ⟨max |m| |M|, fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (le_max_left |m| |M|)).trans ((neg_abs_le m).trans (hm ⟨y, hy, rfl⟩))
  · exact (hM ⟨y, hy, rfl⟩).trans ((le_abs_self M).trans (le_max_right |m| |M|))

end BoundedImageHelpers

section ContinuousMajorantSet

open Set

variable {X : Type*} [TopologicalSpace X]

/-- The set $C^0(X, \ge g) := \{\varphi \in C(X, \mathbb{R}) \mid g \le \varphi\}$ of continuous
real-valued majorants of $g : X \to \mathbb{R}$. -/
def continuousMajorantSet (g : X → ℝ) : Set C(X, ℝ) :=
  {φ : C(X, ℝ) | g ≤ φ}

/-- Explicit set-builder unfolding of `continuousMajorantSet`. -/
theorem continuousMajorantSet_def (g : X → ℝ) :
    continuousMajorantSet g = {φ : C(X, ℝ) | g ≤ φ} :=
  rfl

/-- Membership characterization for `continuousMajorantSet`: $\varphi \in C^0(X, \ge g)$ iff
$g \le \varphi$. -/
@[simp, grind =] theorem mem_continuousMajorantSet_iff {g : X → ℝ} {φ : C(X, ℝ)} :
    φ ∈ continuousMajorantSet g ↔ g ≤ φ :=
  Iff.rfl

/-- The set $C^0(X, \le g) := \{\varphi \in C(X, \mathbb{R}) \mid \varphi \le g\}$ of continuous
real-valued minorants of $g : X \to \mathbb{R}$. -/
def continuousMinorantSet (g : X → ℝ) : Set C(X, ℝ) :=
  {φ : C(X, ℝ) | (φ : X → ℝ) ≤ g}

/-- Explicit set-builder unfolding of `continuousMinorantSet`. -/
theorem continuousMinorantSet_def (g : X → ℝ) :
    continuousMinorantSet g = {φ : C(X, ℝ) | (φ : X → ℝ) ≤ g} :=
  rfl

/-- Membership characterization for `continuousMinorantSet`: $\varphi \in C^0(X, \le g)$ iff
$\varphi \le g$. -/
@[simp, grind =] theorem mem_continuousMinorantSet_iff {g : X → ℝ} {φ : C(X, ℝ)} :
    φ ∈ continuousMinorantSet g ↔ (φ : X → ℝ) ≤ g :=
  Iff.rfl

/-- Negation duality between continuous minorants of $g$ and continuous majorants of $-g$. -/
theorem neg_mem_continuousMinorantSet_iff {g : X → ℝ} {φ : C(X, ℝ)} :
    -φ ∈ continuousMinorantSet g ↔ φ ∈ continuousMajorantSet (-g) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx : (-φ : C(X, ℝ)) x ≤ g x := h x
    simp only [neg_apply] at hx
    simp only [Pi.neg_apply]
    linarith
  · have hx : (-g) x ≤ φ x := h x
    simp only [Pi.neg_apply] at hx
    change (-φ : C(X, ℝ)) x ≤ g x
    simp only [neg_apply]
    linarith

/-- Negation duality between continuous majorants of $g$ and continuous minorants of $-g$. -/
theorem neg_mem_continuousMajorantSet_iff {g : X → ℝ} {φ : C(X, ℝ)} :
    -φ ∈ continuousMajorantSet g ↔ φ ∈ continuousMinorantSet (-g) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx : g x ≤ (-φ : C(X, ℝ)) x := h x
    simp only [neg_apply] at hx
    simp only [Pi.neg_apply]
    linarith
  · have hx : φ x ≤ (-g) x := h x
    simp only [Pi.neg_apply] at hx
    change g x ≤ (-φ : C(X, ℝ)) x
    simp only [neg_apply]
    linarith

/-- Membership in `continuousMajorantSet (-g)` corresponds to `-φ ∈ continuousMinorantSet g`. -/
theorem mem_continuousMajorantSet_neg_iff {g : X → ℝ} {φ : C(X, ℝ)} :
    φ ∈ continuousMajorantSet (-g) ↔ -φ ∈ continuousMinorantSet g :=
  neg_mem_continuousMinorantSet_iff.symm

/-- Membership in `continuousMinorantSet (-g)` corresponds to `-φ ∈ continuousMajorantSet g`. -/
theorem mem_continuousMinorantSet_neg_iff {g : X → ℝ} {φ : C(X, ℝ)} :
    φ ∈ continuousMinorantSet (-g) ↔ -φ ∈ continuousMajorantSet g :=
  neg_mem_continuousMajorantSet_iff.symm

/-- A constant function bounded below by $g$ belongs to `continuousMajorantSet g`. -/
theorem const_mem_continuousMajorantSet {g : X → ℝ} {M : ℝ} (hM : ∀ x, g x ≤ M) :
    ContinuousMap.const X M ∈ continuousMajorantSet g :=
  hM

/-- A constant function bounded above by $g$ belongs to `continuousMinorantSet g`. -/
theorem const_mem_continuousMinorantSet {g : X → ℝ} {m : ℝ} (hm : ∀ x, m ≤ g x) :
    ContinuousMap.const X m ∈ continuousMinorantSet g :=
  hm

/-- If $g : X \to \mathbb{R}$ is bounded above, then `continuousMajorantSet g` is nonempty. -/
theorem continuousMajorantSet_nonempty_of_bddAbove {g : X → ℝ} (hg : BddAbove (range g)) :
    (continuousMajorantSet g).Nonempty := by
  obtain ⟨M, hM⟩ := hg
  exact ⟨ContinuousMap.const X M, const_mem_continuousMajorantSet fun x ↦ hM ⟨x, rfl⟩⟩

/-- If $g : X \to \mathbb{R}$ is bounded below, then `continuousMinorantSet g` is nonempty. -/
theorem continuousMinorantSet_nonempty_of_bddBelow {g : X → ℝ} (hg : BddBelow (range g)) :
    (continuousMinorantSet g).Nonempty := by
  obtain ⟨m, hm⟩ := hg
  exact ⟨ContinuousMap.const X m, const_mem_continuousMinorantSet fun x ↦ hm ⟨x, rfl⟩⟩

/-- At each point $x \in X$, the set of evaluations $\{\varphi(x) \mid \varphi \in C^0(X, \ge g)\}$
is bounded below by $g(x)$. -/
theorem bddBelow_image_eval_continuousMajorantSet (g : X → ℝ) (x : X) :
    BddBelow ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMajorantSet g) := by
  refine ⟨g x, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact hφ x

/-- At each point $x \in X$, the set of evaluations $\{\varphi(x) \mid \varphi \in C^0(X, \le g)\}$
is bounded above by $g(x)$. -/
theorem bddAbove_image_eval_continuousMinorantSet (g : X → ℝ) (x : X) :
    BddAbove ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMinorantSet g) := by
  refine ⟨g x, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact hφ x

/-- If $g : X \to \mathbb{R}$ is bounded above, then the evaluation image
$\{\varphi(x) \mid \varphi \in C^0(X, \ge g)\}$ at any $x \in X$ is nonempty. -/
theorem image_eval_continuousMajorantSet_nonempty {g : X → ℝ} (hg : BddAbove (range g)) (x : X) :
    ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMajorantSet g).Nonempty :=
  (continuousMajorantSet_nonempty_of_bddAbove hg).image _

/-- If $g : X \to \mathbb{R}$ is bounded below, then the evaluation image
$\{\varphi(x) \mid \varphi \in C^0(X, \le g)\}$ at any $x \in X$ is nonempty. -/
theorem image_eval_continuousMinorantSet_nonempty {g : X → ℝ} (hg : BddBelow (range g)) (x : X) :
    ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMinorantSet g).Nonempty :=
  (continuousMinorantSet_nonempty_of_bddBelow hg).image _

/-- Antitonicity of `continuousMajorantSet`: if $g_1 \le g_2$, then
$C^0(X, \ge g_2) \subseteq C^0(X, \ge g_1)$. -/
theorem continuousMajorantSet_anti {g₁ g₂ : X → ℝ} (h : g₁ ≤ g₂) :
    continuousMajorantSet g₂ ⊆ continuousMajorantSet g₁ := fun _ hφ x ↦
  (h x).trans (hφ x)

/-- Monotonicity of `continuousMinorantSet`: if $g_1 \le g_2$, then
$C^0(X, \le g_1) \subseteq C^0(X, \le g_2)$. -/
theorem continuousMinorantSet_mono {g₁ g₂ : X → ℝ} (h : g₁ ≤ g₂) :
    continuousMinorantSet g₁ ⊆ continuousMinorantSet g₂ := fun _ hφ x ↦
  (hφ x).trans (h x)

/-- Pointwise addition of continuous majorants preserves membership in `continuousMajorantSet`. -/
theorem add_mem_continuousMajorantSet {g₁ g₂ : X → ℝ} {φ₁ φ₂ : C(X, ℝ)}
    (h₁ : φ₁ ∈ continuousMajorantSet g₁) (h₂ : φ₂ ∈ continuousMajorantSet g₂) :
    φ₁ + φ₂ ∈ continuousMajorantSet (g₁ + g₂) := fun x ↦
  add_le_add (h₁ x) (h₂ x)

/-- Pointwise addition of continuous minorants preserves membership in `continuousMinorantSet`. -/
theorem add_mem_continuousMinorantSet {g₁ g₂ : X → ℝ} {φ₁ φ₂ : C(X, ℝ)}
    (h₁ : φ₁ ∈ continuousMinorantSet g₁) (h₂ : φ₂ ∈ continuousMinorantSet g₂) :
    φ₁ + φ₂ ∈ continuousMinorantSet (g₁ + g₂) := fun x ↦
  add_le_add (h₁ x) (h₂ x)

/-- Non-negative scalar multiplication preserves membership in `continuousMajorantSet`. -/
theorem smul_mem_continuousMajorantSet_of_nonneg {g : X → ℝ} {φ : C(X, ℝ)}
    (hφ : φ ∈ continuousMajorantSet g) {c : ℝ} (hc : 0 ≤ c) :
    c • φ ∈ continuousMajorantSet (fun x ↦ c * g x) := fun x ↦
  mul_le_mul_of_nonneg_left (hφ x) hc

/-- Non-negative scalar multiplication preserves membership in `continuousMinorantSet`. -/
theorem smul_mem_continuousMinorantSet_of_nonneg {g : X → ℝ} {φ : C(X, ℝ)}
    (hφ : φ ∈ continuousMinorantSet g) {c : ℝ} (hc : 0 ≤ c) :
    c • φ ∈ continuousMinorantSet (fun x ↦ c * g x) := fun x ↦
  mul_le_mul_of_nonneg_left (hφ x) hc

/-- Every real-valued upper semicontinuous function on a compact space has bounded-above range. -/
theorem UpperSemicontinuous.bddAbove_range [CompactSpace X] {g : X → ℝ}
    (hg : UpperSemicontinuous g) :
    BddAbove (range g) := by
  simpa only [image_univ] using (hg.upperSemicontinuousOn univ).bddAbove_of_isCompact isCompact_univ

/-- Every real-valued lower semicontinuous function on a compact space has bounded-below range. -/
theorem LowerSemicontinuous.bddBelow_range [CompactSpace X] {g : X → ℝ}
    (hg : LowerSemicontinuous g) :
    BddBelow (range g) := by
  simpa only [image_univ] using (hg.lowerSemicontinuousOn univ).bddBelow_of_isCompact isCompact_univ

end ContinuousMajorantSet

section ContinuousMajorantInterpolation

open Set

variable {X : Type*} [TopologicalSpace X]

/-- Predicate asserting that $\psi \in C(X, \mathbb{R})$ is a continuous majorant interpolant of
$\varphi : X \to \mathbb{R}$ relative to $(U', A, \varepsilon)$:
(1) $\varphi \le \psi$ on $X$;
(2) $\psi = \varphi$ on $U'$;
(3) $|\psi(x) - \varphi(x)| \le \varepsilon$ for all $x \in A$; and
(4) for every uniform bound $M \in \mathbb{R}$ with $|\varphi(y)| \le M$ on $X$,
$|\psi(x)| \le M + \varepsilon$ for all $x \in X$. -/
def IsContinuousMajorantInterpolant
    (φ : X → ℝ) (U' A : Set X) (ε : ℝ) (ψ : C(X, ℝ)) : Prop :=
  φ ≤ ψ ∧ EqOn ψ φ U' ∧ (∀ x ∈ A, |ψ x - φ x| ≤ ε) ∧
    ∀ M : ℝ, (∀ y : X, |φ y| ≤ M) → ∀ x : X, |ψ x| ≤ M + ε

/-- Equivalence characterization of `IsContinuousMajorantInterpolant`. -/
@[grind =] theorem isContinuousMajorantInterpolant_iff
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)} :
    IsContinuousMajorantInterpolant φ U' A ε ψ ↔
      φ ≤ ψ ∧ EqOn ψ φ U' ∧ (∀ x ∈ A, |ψ x - φ x| ≤ ε) ∧
        ∀ M : ℝ, (∀ y : X, |φ y| ≤ M) → ∀ x : X, |ψ x| ≤ M + ε :=
  Iff.rfl

/-- Any `IsContinuousMajorantInterpolant` majorizes $\varphi$ everywhere on $X$. -/
theorem IsContinuousMajorantInterpolant.le
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ) :
    φ ≤ ψ :=
  h.1

/-- Any `IsContinuousMajorantInterpolant` belongs to `continuousMajorantSet φ`. -/
theorem IsContinuousMajorantInterpolant.mem_continuousMajorantSet
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ) :
    ψ ∈ continuousMajorantSet φ :=
  h.1

/-- Any `IsContinuousMajorantInterpolant` agrees with $\varphi$ on $U'$. -/
theorem IsContinuousMajorantInterpolant.eqOn
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ) :
    EqOn ψ φ U' :=
  h.2.1

/-- Pointwise evaluation on $U'$ for an `IsContinuousMajorantInterpolant`. -/
theorem IsContinuousMajorantInterpolant.apply_eq_of_mem
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ) {x : X} (hx : x ∈ U') :
    ψ x = φ x :=
  h.2.1 hx

/-- Error bound $|\psi(x) - \varphi(x)| \le \varepsilon$ on $A$ for an
`IsContinuousMajorantInterpolant`. -/
theorem IsContinuousMajorantInterpolant.abs_sub_le
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ) {x : X} (hx : x ∈ A) :
    |ψ x - φ x| ≤ ε :=
  h.2.2.1 x hx

/-- Uniform amplitude bound $|\psi(x)| \le M + \varepsilon$ from any global bound
$|\varphi(y)| \le M$ on $X$. -/
theorem IsContinuousMajorantInterpolant.abs_le_add_of_forall_abs_le
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ) {M : ℝ} (hM : ∀ y : X, |φ y| ≤ M) (x : X) :
    |ψ x| ≤ M + ε :=
  h.2.2.2 M hM x

/-- Guarded supremum bound $|\psi(x)| \le \sup_{y \in X} |\varphi(y)| + \varepsilon$ when
$|\varphi|$ has bounded-above range. -/
theorem IsContinuousMajorantInterpolant.abs_le_sSup_add
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (h : IsContinuousMajorantInterpolant φ U' A ε ψ)
    (hbdd : BddAbove (range fun y : X ↦ |φ y|)) (x : X) :
    |ψ x| ≤ sSup (range fun y : X ↦ |φ y|) + ε :=
  h.abs_le_add_of_forall_abs_le (fun y ↦ le_csSup hbdd ⟨y, rfl⟩) x

/-- When $|\varphi|$ is bounded above on $X$, `IsContinuousMajorantInterpolant` is equivalent to
the supremum-norm formulation $|\psi(x)| \le \sup_{y \in X} |\varphi(y)| + \varepsilon$. -/
theorem isContinuousMajorantInterpolant_iff_sSup
    {φ : X → ℝ} {U' A : Set X} {ε : ℝ} {ψ : C(X, ℝ)}
    (hbdd : BddAbove (range fun y : X ↦ |φ y|)) :
    IsContinuousMajorantInterpolant φ U' A ε ψ ↔
      φ ≤ ψ ∧ EqOn ψ φ U' ∧ (∀ x ∈ A, |ψ x - φ x| ≤ ε) ∧
        ∀ x : X, |ψ x| ≤ sSup (range fun y : X ↦ |φ y|) + ε := by
  refine ⟨fun h ↦ ⟨h.le, h.eqOn, fun _ hx ↦ h.abs_sub_le hx, h.abs_le_sSup_add hbdd⟩, ?_⟩
  rintro ⟨hle, heq, habsA, hsSup⟩
  refine ⟨hle, heq, habsA, fun M hM x ↦ (hsSup x).trans ?_⟩
  have hle_M : sSup (range fun y : X ↦ |φ y|) ≤ M := by
    refine csSup_le ⟨|φ x|, x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact hM y
  linarith

/-- Continuous majorant interpolation on a normal topological space $X$: if $A \subseteq X$ is
closed, $\overline{U'} \subseteq X \setminus A$, $\varphi : X \to \mathbb{R}$ is bounded and upper
semicontinuous on $X$ with $\varphi|_{X \setminus A}$ and $\varphi|_A$ continuous, and
$\varepsilon > 0$, then there exists $\psi \in C(X, \mathbb{R})$ satisfying
`IsContinuousMajorantInterpolant φ U' A ε ψ`. -/
theorem exists_isContinuousMajorantInterpolant_of_normalSpace [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ Aᶜ) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (habove : BddAbove (range φ))
    (husc : UpperSemicontinuous φ) (hφU : ContinuousOn φ Aᶜ) (hφA : ContinuousOn φ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : C(X, ℝ), IsContinuousMajorantInterpolant φ U' A ε ψ := by
  rw [← image_univ] at hbelow habove
  obtain ⟨C, hC⟩ := exists_abs_le_of_bddBelow_image_of_bddAbove_image hbelow habove
  have hbdd_abs : BddAbove (range fun y : X ↦ |φ y|) :=
    ⟨C, by rintro r ⟨y, rfl⟩; exact hC y (mem_univ y)⟩
  set B : ℝ := sSup (range fun y : X ↦ |φ y|)
  have hφ_abs_le : ∀ x : X, |φ x| ≤ B := fun x ↦ le_csSup hbdd_abs ⟨x, rfl⟩
  let φA_map : C(A, ℝ) := ⟨A.domRestrict φ, continuousOn_iff_continuous_domRestrict.mp hφA⟩
  obtain ⟨hA_ext, hhA_ext⟩ := φA_map.exists_restrict_eq hA
  have hhA_apply : ∀ x (hx : x ∈ A), hA_ext x = φ x := fun x hx ↦
    congr_arg (fun f : C(A, ℝ) ↦ f ⟨x, hx⟩) hhA_ext
  let W : Set X := (fun x ↦ φ x - hA_ext x) ⁻¹' Iio (ε / 2)
  have hW_open : IsOpen W := by
    have husc_diff : UpperSemicontinuous (fun x ↦ φ x + -hA_ext x) :=
      husc.add hA_ext.continuous.neg.upperSemicontinuous
    simpa only [W, sub_eq_add_neg] using husc_diff.isOpen_preimage (ε / 2)
  have hAW : A ⊆ W ∩ (closure U')ᶜ := fun x hx ↦
    ⟨by
      change φ x - hA_ext x < ε / 2
      rw [hhA_apply x hx, sub_self]
      exact half_pos hε, fun hxcl ↦ hU' hxcl hx⟩
  obtain ⟨V₂, hV₂_open, hAV₂, hclV₂⟩ :=
    normal_exists_closure_subset hA (hW_open.inter isClosed_closure.isOpen_compl) hAW
  obtain ⟨V₁, hV₁_open, hAV₁, hclV₁⟩ := normal_exists_closure_subset hA hV₂_open hAV₂
  let K : Set X := V₁ᶜ
  let φK_map : C(K, ℝ) :=
    ⟨K.domRestrict φ,
      continuousOn_iff_continuous_domRestrict.mp (hφU.mono (compl_subset_compl.mpr hAV₁))⟩
  obtain ⟨f₁, hf₁⟩ := φK_map.exists_restrict_eq hV₁_open.isClosed_compl
  have hf₁_apply : ∀ x (hx : x ∈ K), f₁ x = φ x := fun x hx ↦
    congr_arg (fun f : C(K, ℝ) ↦ f ⟨x, hx⟩) hf₁
  obtain ⟨τ, hτ0, hτ1, hτ_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hV₂_open.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.mpr hclV₁)
  let ψ₀ : C(X, ℝ) := ⟨fun x ↦ (1 - τ x) * f₁ x + τ x * (hA_ext x + ε), by fun_prop⟩
  have hψ₀_ge : φ ≤ ψ₀ := by
    rw [Pi.le_def]
    intro x
    simp only [ψ₀, ContinuousMap.coe_mk]
    by_cases hx₁ : x ∈ V₁
    · have hxcl₁ : x ∈ closure V₁ := subset_closure hx₁
      have hτx : τ x = 1 := hτ1 hxcl₁
      have hxW : φ x - hA_ext x < ε / 2 := (hclV₂ (subset_closure (hclV₁ hxcl₁))).1
      rw [hτx]
      linarith
    · have hf₁x : f₁ x = φ x := hf₁_apply x hx₁
      by_cases hx₂ : x ∈ V₂
      · have hxW : φ x - hA_ext x < ε / 2 := (hclV₂ (subset_closure hx₂)).1
        have hτ_nonneg : 0 ≤ τ x := (hτ_Icc x).1
        have hτ_le_one : τ x ≤ 1 := (hτ_Icc x).2
        rw [hf₁x]
        nlinarith
      · have hτx : τ x = 0 := hτ0 hx₂
        rw [hτx, hf₁x]
        linarith
  let ψ : C(X, ℝ) := ⟨fun x ↦ min (ψ₀ x) (B + ε), ψ₀.continuous.min continuous_const⟩
  have hφ_le_ψ : φ ≤ ψ := fun x ↦
    le_min (hψ₀_ge x) ((le_abs_self (φ x)).trans ((hφ_abs_le x).trans (by linarith)))
  refine ⟨ψ, (isContinuousMajorantInterpolant_iff_sSup hbdd_abs).mpr ⟨hφ_le_ψ, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hx_not_V₂ : x ∉ V₂ := fun hx₂ ↦ (hclV₂ (subset_closure hx₂)).2 (subset_closure hx)
    have hx_not_V₁ : x ∉ V₁ := fun hx₁ ↦ hx_not_V₂ (hclV₁ (subset_closure hx₁))
    have hψ₀x : ψ₀ x = φ x := by
      have hτx : τ x = 0 := hτ0 hx_not_V₂
      simp only [ψ₀, ContinuousMap.coe_mk, hτx, hf₁_apply x hx_not_V₁]
      ring
    simp only [ψ, ContinuousMap.coe_mk, hψ₀x]
    exact min_eq_left ((le_abs_self (φ x)).trans ((hφ_abs_le x).trans (by linarith)))
  · intro x hx
    have hψ₀x : ψ₀ x = φ x + ε := by
      have hτx : τ x = 1 := hτ1 (subset_closure (hAV₁ hx))
      simp only [ψ₀, ContinuousMap.coe_mk, hτx, hhA_apply x hx]
      ring
    have hψ_le_ψ₀ : ψ x ≤ φ x + ε := hψ₀x ▸ min_le_left (ψ₀ x) (B + ε)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith [hφ_le_ψ x]⟩
  · intro x
    have hneg : -(B + ε) ≤ φ x := by linarith [(abs_le.mp (hφ_abs_le x)).1]
    exact abs_le.mpr ⟨hneg.trans (hφ_le_ψ x), min_le_right (ψ₀ x) (B + ε)⟩

/-- Continuous majorant interpolation on a compact normal space (in particular, any compact metric
or pseudometric space): given closed $A \subseteq X$, $U = X \setminus A$, bounded-below upper
semicontinuous $\varphi : X \to \mathbb{R}$ continuous on $U$ and on $A$,
$\overline{U'} \subseteq U$, and $\varepsilon > 0$, there exists $\psi \in C(X, \mathbb{R})$
satisfying `IsContinuousMajorantInterpolant φ U' A ε ψ`. -/
theorem exists_isContinuousMajorantInterpolant [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : C(X, ℝ), IsContinuousMajorantInterpolant φ U' A ε ψ := by
  rw [← compl_eq_univ_sdiff] at hU' hφU
  exact exists_isContinuousMajorantInterpolant_of_normalSpace hA hU' hbelow husc.bddAbove_range
    husc hφU hφA hε

/-- Chosen continuous majorant interpolant on a compact normal space. -/
noncomputable def continuousMajorantInterpolant [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) :
    C(X, ℝ) :=
  (exists_isContinuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε).choose

/-- Explicit unfolding of `continuousMajorantInterpolant`. -/
theorem continuousMajorantInterpolant_def [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) :
    continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε =
      (exists_isContinuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε).choose :=
  rfl

/-- Specification of `continuousMajorantInterpolant`. -/
theorem continuousMajorantInterpolant_spec [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) :
    IsContinuousMajorantInterpolant φ U' A ε
      (continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε) :=
  (exists_isContinuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε).choose_spec

/-- Global majorization $\varphi \le \psi$ for `continuousMajorantInterpolant`. -/
theorem le_continuousMajorantInterpolant [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) :
    φ ≤ continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε :=
  (continuousMajorantInterpolant_spec hA hU' hbelow husc hφU hφA hε).le

/-- Membership of `continuousMajorantInterpolant` in `continuousMajorantSet φ`. -/
theorem continuousMajorantInterpolant_mem_continuousMajorantSet [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) :
    continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε ∈ continuousMajorantSet φ :=
  (continuousMajorantInterpolant_spec hA hU' hbelow husc hφU hφA hε).mem_continuousMajorantSet

/-- Exact agreement $\psi(x) = \varphi(x)$ on $U'$ for `continuousMajorantInterpolant`. -/
theorem continuousMajorantInterpolant_eq_of_mem [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε)
    {x : X} (hx : x ∈ U') :
    continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε x = φ x :=
  (continuousMajorantInterpolant_spec hA hU' hbelow husc hφU hφA hε).apply_eq_of_mem hx

/-- Uniform $\varepsilon$-approximation $|\psi(x) - \varphi(x)| \le \varepsilon$ on $A$ for
`continuousMajorantInterpolant`. -/
theorem abs_continuousMajorantInterpolant_sub_le [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε)
    {x : X} (hx : x ∈ A) :
    |continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε x - φ x| ≤ ε :=
  (continuousMajorantInterpolant_spec hA hU' hbelow husc hφU hφA hε).abs_sub_le hx

/-- Uniform amplitude bound $|\psi(x)| \le M + \varepsilon$ for `continuousMajorantInterpolant`
from any global bound $|\varphi(y)| \le M$ on $X$. -/
theorem abs_continuousMajorantInterpolant_le_add [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε)
    {M : ℝ} (hM : ∀ y : X, |φ y| ≤ M) (x : X) :
    |continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε x| ≤ M + ε :=
  (continuousMajorantInterpolant_spec hA hU' hbelow husc hφU hφA hε).abs_le_add_of_forall_abs_le
    hM x

/-- Global supremum norm bound $|\psi(x)| \le \sup_{y \in X} |\varphi(y)| + \varepsilon$ for
`continuousMajorantInterpolant` on a compact normal space. -/
theorem abs_continuousMajorantInterpolant_le_sSup_add [CompactSpace X] [NormalSpace X]
    {A U' : Set X} (hA : IsClosed A) (hU' : closure U' ⊆ univ \ A) {φ : X → ℝ}
    (hbelow : BddBelow (range φ)) (husc : UpperSemicontinuous φ)
    (hφU : ContinuousOn φ (univ \ A)) (hφA : ContinuousOn φ A) {ε : ℝ} (hε : 0 < ε) (x : X) :
    |continuousMajorantInterpolant hA hU' hbelow husc hφU hφA hε x| ≤
      sSup (range fun y : X ↦ |φ y|) + ε := by
  have hbelow' : BddBelow (φ '' univ) := by simpa only [image_univ] using hbelow
  have habove' : BddAbove (φ '' univ) := by simpa only [image_univ] using husc.bddAbove_range
  obtain ⟨C, hC⟩ := exists_abs_le_of_bddBelow_image_of_bddAbove_image hbelow' habove'
  have hbdd : BddAbove (range fun y : X ↦ |φ y|) :=
    ⟨C, by rintro r ⟨y, rfl⟩; exact hC y (mem_univ y)⟩
  exact (continuousMajorantInterpolant_spec hA hU' hbelow husc hφU hφA hε).abs_le_sSup_add hbdd x

end ContinuousMajorantInterpolation

section ConcreteMajorantWitnesses

open Set

/-- Closed right subinterval $[0, 1]$ inside $[-1, 1]$. -/
def iccClosedRight : Set (Icc (-1 : ℝ) 1) :=
  {x : Icc (-1 : ℝ) 1 | 0 ≤ (x : ℝ)}

/-- Explicit set-builder unfolding of `iccClosedRight`. -/
theorem iccClosedRight_def : iccClosedRight = {x : Icc (-1 : ℝ) 1 | 0 ≤ (x : ℝ)} :=
  rfl

/-- Membership characterization for `iccClosedRight`: $x \in [0, 1]$ iff
$0 \le (x : \mathbb{R})$. -/
@[simp, grind =] theorem mem_iccClosedRight_iff {x : Icc (-1 : ℝ) 1} :
    x ∈ iccClosedRight ↔ 0 ≤ (x : ℝ) :=
  Iff.rfl

/-- Open left subinterval $[-1, -1/2)$ inside $[-1, 1]$. -/
def iccOpenFarLeft : Set (Icc (-1 : ℝ) 1) :=
  {x : Icc (-1 : ℝ) 1 | (x : ℝ) < -1 / 2}

/-- Explicit set-builder unfolding of `iccOpenFarLeft`. -/
theorem iccOpenFarLeft_def : iccOpenFarLeft = {x : Icc (-1 : ℝ) 1 | (x : ℝ) < -1 / 2} :=
  rfl

/-- Membership characterization for `iccOpenFarLeft`: $x \in [-1, -1/2)$ iff
$(x : \mathbb{R}) < -1 / 2$. -/
@[simp, grind =] theorem mem_iccOpenFarLeft_iff {x : Icc (-1 : ℝ) 1} :
    x ∈ iccOpenFarLeft ↔ (x : ℝ) < -1 / 2 :=
  Iff.rfl

/-- Discontinuous upper semicontinuous indicator $\mathbf{1}_{[0, 1]} : [-1, 1] \to \mathbb{R}$ of
`iccClosedRight`. -/
noncomputable def iccRightIndicator : Icc (-1 : ℝ) 1 → ℝ :=
  indicator iccClosedRight 1

/-- Explicit indicator unfolding of `iccRightIndicator`. -/
theorem iccRightIndicator_def :
    iccRightIndicator = indicator iccClosedRight (1 : Icc (-1 : ℝ) 1 → ℝ) :=
  rfl

/-- Evaluation of `iccRightIndicator` on $[0, 1]$ equals $1$. -/
@[simp, grind =] theorem iccRightIndicator_of_nonneg {x : Icc (-1 : ℝ) 1} (hx : 0 ≤ (x : ℝ)) :
    iccRightIndicator x = 1 :=
  indicator_of_mem (mem_iccClosedRight_iff.mpr hx) (1 : Icc (-1 : ℝ) 1 → ℝ)

/-- Evaluation of `iccRightIndicator` on $[-1, 0)$ equals $0$. -/
@[simp, grind =] theorem iccRightIndicator_of_neg {x : Icc (-1 : ℝ) 1} (hx : (x : ℝ) < 0) :
    iccRightIndicator x = 0 :=
  indicator_of_notMem (fun h ↦ not_le_of_gt hx (mem_iccClosedRight_iff.mp h))
    (1 : Icc (-1 : ℝ) 1 → ℝ)

/-- Upper semicontinuity of `iccRightIndicator` on $[-1, 1]$. -/
theorem upperSemicontinuous_iccRightIndicator : UpperSemicontinuous iccRightIndicator :=
  (isClosed_Ici.preimage continuous_subtypeVal).upperSemicontinuous_indicator zero_le_one

/-- Positive non-vacuity witness for `IsContinuousMajorantInterpolant` on the nontrivial compact
metric space $[-1, 1]$ for the discontinuous indicator `iccRightIndicator`. -/
theorem exists_isContinuousMajorantInterpolant_iccRightIndicator :
    ∃ ψ : C(Icc (-1 : ℝ) 1, ℝ),
      IsContinuousMajorantInterpolant
        iccRightIndicator iccOpenFarLeft iccClosedRight (1 / 4) ψ := by
  have hA : IsClosed iccClosedRight := isClosed_Ici.preimage continuous_subtypeVal
  have hU' : closure iccOpenFarLeft ⊆ univ \ iccClosedRight := by
    have hcl_sub : closure iccOpenFarLeft ⊆ {x : Icc (-1 : ℝ) 1 | (x : ℝ) ≤ -1 / 2} :=
      closure_minimal (fun _ hx ↦ (mem_iccOpenFarLeft_iff.mp hx).le)
        (isClosed_Iic.preimage continuous_subtypeVal)
    intro x hx
    have hx_le : (x : ℝ) ≤ -1 / 2 := hcl_sub hx
    exact ⟨mem_univ x, fun hx_nonneg ↦ by linarith [mem_iccClosedRight_iff.mp hx_nonneg]⟩
  have hbelow : BddBelow (range iccRightIndicator) := ⟨0, by
    rintro r ⟨x, rfl⟩
    by_cases hx : 0 ≤ (x : ℝ)
    · rw [iccRightIndicator_of_nonneg hx]
      exact zero_le_one
    · rw [iccRightIndicator_of_neg (not_le.mp hx)]⟩
  have hφU : ContinuousOn iccRightIndicator (univ \ iccClosedRight) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦
      iccRightIndicator_of_neg (not_le.mp (by simpa using hx.2))
  have hφA : ContinuousOn iccRightIndicator iccClosedRight :=
    (continuousOn_const (c := (1 : ℝ))).congr fun _ hx ↦
      iccRightIndicator_of_nonneg (mem_iccClosedRight_iff.mp hx)
  exact exists_isContinuousMajorantInterpolant hA hU' hbelow upperSemicontinuous_iccRightIndicator
    hφU hφA (by norm_num)

/-- The constant zero map `0 ∈ C([-1, 1], ℝ)` is not a continuous majorant interpolant for
`(iccRightIndicator, iccOpenFarLeft, iccClosedRight, 1 / 4)`. -/
theorem not_isContinuousMajorantInterpolant_iccRightIndicator_zero :
    ¬ IsContinuousMajorantInterpolant
      iccRightIndicator iccOpenFarLeft iccClosedRight (1 / 4) (ContinuousMap.const _ 0) := by
  intro h
  let x₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hle : iccRightIndicator x₀ ≤ 0 := h.le x₀
  have h1 : iccRightIndicator x₀ = 1 := iccRightIndicator_of_nonneg (x := x₀) le_rfl
  linarith

/-- Negative non-tautology witness showing `IsContinuousMajorantInterpolant` is non-trivial on
$[-1, 1]$. -/
theorem exists_not_isContinuousMajorantInterpolant_iccRightIndicator :
    ∃ ψ : C(Icc (-1 : ℝ) 1, ℝ),
      ¬ IsContinuousMajorantInterpolant
        iccRightIndicator iccOpenFarLeft iccClosedRight (1 / 4) ψ :=
  ⟨ContinuousMap.const _ 0, not_isContinuousMajorantInterpolant_iccRightIndicator_zero⟩

end ConcreteMajorantWitnesses
