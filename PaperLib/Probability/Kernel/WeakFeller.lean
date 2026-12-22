module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Weak Feller Continuity and Irreducibility of Transition Kernels

This module formalizes the weak Feller continuity property for finite transition kernels (guarded by
kernel finiteness and Bochner integrability), real transition-mass positivity and two-step singleton
bounds on top of `TauCeti`'s iterated kernel power API, the positive-horizon hierarchy of kernel
irreducibility conditions ($\pi$-irreducibility, singleton accessibility, discrete irreducibility,
topological reachability, open-set irreducibility, and weak irreducibility), clean bridges to
`TauCeti`'s reflexive `ProbabilityTheory.Kernel.Reaches`, `ProbabilityTheory.Kernel.Communicates`,
and `ProbabilityTheory.Kernel.IsIrreducible Measure.count`, and multi-step Markov witnesses and
counterexamples on $\mathbb{R}$ and $\mathrm{Fin}\,3$.

## Main declarations

- `ProbabilityTheory.IsWeakFellerKernel`, `ProbabilityTheory.isWeakFellerKernel_def`,
  `ProbabilityTheory.isWeakFellerKernel_iff`,
  `ProbabilityTheory.isWeakFellerKernel_iff_forall_continuous`: weak Feller continuity of a finite
  transition kernel $Q$ and its `OpensMeasurableSpace` characterization.
- `ProbabilityTheory.IsPiIrreducible`, `ProbabilityTheory.IsKernelAccessible`,
  `ProbabilityTheory.IsDiscretelyIrreducible`, `ProbabilityTheory.IsKernelReachable`,
  `ProbabilityTheory.IsOpenSetIrreducible`, `ProbabilityTheory.IsWeaklyIrreducible`:
  positive-horizon transition kernel irreducibility and accessibility predicates formulated via
  $Q^n(x, B) > 0$ in $\mathbb{R}_{\ge 0}^\infty$, together with `_def`, `@[simp, grind =]` `_iff`,
  and `measureReal` characterizations.
- `ProbabilityTheory.IsKernelAccessible.reaches`,
  `ProbabilityTheory.isKernelAccessible_iff_reaches_of_ne`,
  `ProbabilityTheory.IsDiscretelyIrreducible.communicates`,
  `ProbabilityTheory.IsDiscretelyIrreducible.isIrreducible_count`,
  `ProbabilityTheory.isDiscretelyIrreducible_iff_isIrreducible_count`: bridges between positive-step
  accessibility / discrete irreducibility and `TauCeti`'s `Kernel.Reaches`, `Kernel.Communicates`,
  and counting-measure irreducibility.
- `ProbabilityTheory.affineRealKernel`, `ProbabilityTheory.thresholdRealKernel`,
  `ProbabilityTheory.unitClampBCF`, `TauCeti.Probability.cycleKernel`: model Markov kernels on
  $\mathbb{R}$ and $\mathrm{Fin}\,3$ and associated test observables.
-/

@[expose] public section

section MarkovKernelFellerIrreducibility

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For a finite transition kernel $Q$ on $X$, the real-valued $n$-step transition mass
$m_{Q^n}(x, B)$ is strictly positive if and only if $Q^n(x, B) > 0$. -/
@[simp, grind =]
lemma measureReal_pow_pos_iff {Q : Kernel X X} [IsFiniteKernel Q] (n : ℕ) (x : X) (B : Set X) :
    0 < ((Q ^ n) x).real B ↔ 0 < (Q ^ n) x B := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top ((Q ^ n) x) B⟩⟩

/-- Positive powers $(Q_{\mathrm{const}, \mu})^{n+1}$ of a constant Markov kernel associated with a
probability measure $\mu$ on $X$ equal $Q_{\mathrm{const}, \mu}$. -/
lemma pow_const_succ (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    (Kernel.const X μ) ^ (n + 1) = Kernel.const X μ := by
  induction n with
  | zero => exact pow_one _
  | succ n ih =>
    rw [Kernel.pow_add, ih, pow_one]
    ext x s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.const_apply]
    simp [Kernel.const_apply, lintegral_const, measure_univ]

/-- Two-step singleton transition lower bound $\kappa(x, \{y\})\,\kappa(y, \{z\}) \le
\kappa^2(x, \{z\})$ in $\mathbb{R}_{\ge 0}^\infty$ on a measurable space $X$. -/
lemma mul_le_pow_two_singleton (κ : Kernel X X) (x y z : X) :
    κ x {y} * κ y {z} ≤ (κ ^ 2) x {z} := by
  simpa only [pow_one] using Kernel.pow_apply_singleton_mul_le_pow_add_apply κ 1 1 x y (s := {z})

/-- Real-valued two-step singleton transition lower bound
$m_\kappa(x, \{y\})\,m_\kappa(y, \{z\}) \le m_{\kappa^2}(x, \{z\})$ for any finite transition
kernel $\kappa$ on a measurable space $X$. -/
lemma mul_le_pow_two_real_singleton (κ : Kernel X X) [IsFiniteKernel κ] (x y z : X) :
    (κ x).real {y} * (κ y).real {z} ≤ ((κ ^ 2) x).real {z} := by
  have hreal := ENNReal.toReal_mono (measure_ne_top ((κ ^ 2) x) {z})
    (mul_le_pow_two_singleton κ x y z)
  rwa [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at hreal

/-- A transition kernel $Q$ from a topological measurable space $X$ to a topological measurable
space $Y$ satisfies the weak Feller property if $Q$ is a finite transition kernel and, for every
$f \in C_b(Y, \mathbb{R})$, $f$ is Bochner integrable against $Q(x)$ at every $x \in X$ and the
map $x \mapsto \int_Y f(y)\,Q(x, dy)$ is continuous on $X$. -/
def IsWeakFellerKernel [TopologicalSpace X] [TopologicalSpace Y] (Q : Kernel X Y) : Prop :=
  IsFiniteKernel Q ∧
    ∀ f : BoundedContinuousFunction Y ℝ,
      (∀ x : X, Integrable f (Q x)) ∧ Continuous (fun x : X ↦ ∫ y, f y ∂(Q x))

/-- Explicit equational unfolding of `ProbabilityTheory.IsWeakFellerKernel`. -/
lemma isWeakFellerKernel_def [TopologicalSpace X] [TopologicalSpace Y] (Q : Kernel X Y) :
    IsWeakFellerKernel Q =
      (IsFiniteKernel Q ∧
        ∀ f : BoundedContinuousFunction Y ℝ,
          (∀ x : X, Integrable f (Q x)) ∧ Continuous (fun x : X ↦ ∫ y, f y ∂(Q x))) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsWeakFellerKernel`. -/
@[simp, grind =]
lemma isWeakFellerKernel_iff [TopologicalSpace X] [TopologicalSpace Y] {Q : Kernel X Y} :
    IsWeakFellerKernel Q ↔
      IsFiniteKernel Q ∧
        ∀ f : BoundedContinuousFunction Y ℝ,
          (∀ x : X, Integrable f (Q x)) ∧ Continuous (fun x : X ↦ ∫ y, f y ∂(Q x)) :=
  Iff.rfl

/-- Every weakly Feller transition kernel is a finite transition kernel. -/
lemma IsWeakFellerKernel.isFiniteKernel [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Kernel X Y} (hQ : IsWeakFellerKernel Q) : IsFiniteKernel Q :=
  hQ.1

/-- No non-finite transition kernel satisfies the weak Feller property. -/
lemma not_isWeakFellerKernel_of_not_isFiniteKernel [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Kernel X Y} (hQ : ¬ IsFiniteKernel Q) : ¬ IsWeakFellerKernel Q :=
  fun h ↦ hQ h.isFiniteKernel

/-- For a weakly Feller transition kernel $Q$, every bounded continuous function
$f \in C_b(Y, \mathbb{R})$ is Bochner integrable with respect to $Q(x)$ at every $x \in X$. -/
lemma IsWeakFellerKernel.integrable [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Kernel X Y} (hQ : IsWeakFellerKernel Q) (f : BoundedContinuousFunction Y ℝ) (x : X) :
    Integrable f (Q x) :=
  (hQ.2 f).1 x

/-- For a weakly Feller transition kernel $Q$, the expectation map
$x \mapsto \int_Y f(y)\,Q(x, dy)$ is continuous on $X$ for every $f \in C_b(Y, \mathbb{R})$. -/
lemma IsWeakFellerKernel.continuous_integral [TopologicalSpace X] [TopologicalSpace Y]
    {Q : Kernel X Y} (hQ : IsWeakFellerKernel Q) (f : BoundedContinuousFunction Y ℝ) :
    Continuous (fun x : X ↦ ∫ y, f y ∂(Q x)) :=
  (hQ.2 f).2

/-- When every open subset of $Y$ is measurable and $Q$ is a finite transition kernel from $X$ to
$Y$, every $f \in C_b(Y, \mathbb{R})$ is Bochner integrable against $Q(x)$, so $Q$ is weakly Feller
if and only if $x \mapsto \int_Y f(y)\,Q(x, dy)$ is continuous for every $f \in C_b(Y, \mathbb{R})$.
-/
theorem isWeakFellerKernel_iff_forall_continuous [TopologicalSpace X] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {Q : Kernel X Y} [hQ : IsFiniteKernel Q] :
    IsWeakFellerKernel Q ↔
      ∀ f : BoundedContinuousFunction Y ℝ, Continuous (fun x : X ↦ ∫ y, f y ∂(Q x)) :=
  ⟨fun h f ↦ h.continuous_integral f,
    fun h ↦ ⟨hQ, fun f ↦ ⟨fun x ↦ f.integrable (Q x), h f⟩⟩⟩

/-- Every constant transition kernel associated with a finite measure $\mu$ on a topological
measurable space $Y$ whose $\sigma$-algebra contains all open subsets satisfies the weak Feller
property. -/
lemma isWeakFellerKernel_const [TopologicalSpace X] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] :
    IsWeakFellerKernel (Kernel.const X μ) := by
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  simpa [Kernel.const_apply] using continuous_const

/-- For any continuous map $g : X \to Y$ from a topological measurable space $X$ whose
$\sigma$-algebra contains all open subsets into a Borel space $Y$, the deterministic Markov kernel
$x \mapsto \delta_{g(x)}$ is weakly Feller. -/
lemma isWeakFellerKernel_deterministic [TopologicalSpace X] [TopologicalSpace Y]
    [OpensMeasurableSpace X] [BorelSpace Y] {g : X → Y} (hg : Continuous g) :
    IsWeakFellerKernel (Kernel.deterministic g hg.measurable) := by
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  have h_eq : (fun x : X ↦ ∫ y, f y ∂(Kernel.deterministic g hg.measurable x)) =
      fun x : X ↦ f (g x) := by
    ext x
    rw [Kernel.deterministic_apply,
      integral_dirac' (f : Y → ℝ) (g x) f.continuous.measurable.stronglyMeasurable]
  rw [h_eq]
  exact f.continuous.comp hg

/-- A transition kernel $Q$ on $X$ is $\pi$-irreducible if for every $x \in X$ and measurable
$B \subseteq X$ with $\pi(B) > 0$, there exists an integer $n > 0$ such that $Q^n(x, B) > 0$. -/
def IsPiIrreducible (Q : Kernel X X) (π : Measure X) : Prop :=
  ∀ x : X, ∀ B : Set X, MeasurableSet B → 0 < π B → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x B

/-- Explicit equational unfolding of `ProbabilityTheory.IsPiIrreducible`. -/
lemma isPiIrreducible_def (Q : Kernel X X) (π : Measure X) :
    IsPiIrreducible Q π =
      (∀ x : X, ∀ B : Set X, MeasurableSet B → 0 < π B → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x B) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsPiIrreducible`. -/
@[simp, grind =]
lemma isPiIrreducible_iff {Q : Kernel X X} {π : Measure X} :
    IsPiIrreducible Q π ↔
      ∀ x : X, ∀ B : Set X, MeasurableSet B → 0 < π B → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x B :=
  Iff.rfl

/-- For a finite transition kernel $Q$, $\pi$-irreducibility is equivalent to strict positivity of
the real-valued $n$-step transition mass $m_{Q^n}(x, B) > 0$ at some $n > 0$. -/
lemma isPiIrreducible_iff_measureReal {Q : Kernel X X} [IsFiniteKernel Q] {π : Measure X} :
    IsPiIrreducible Q π ↔
      ∀ x : X, ∀ B : Set X, MeasurableSet B → 0 < π B →
        ∃ n : ℕ, 0 < n ∧ 0 < ((Q ^ n) x).real B := by
  simp only [isPiIrreducible_iff, measureReal_pow_pos_iff]

/-- Every $\pi$-irreducible transition kernel is irreducible with respect to $\pi$ in the standard
measure-theoretic sense (`ProbabilityTheory.Kernel.IsIrreducible`). -/
lemma IsPiIrreducible.isIrreducible {Q : Kernel X X} {π : Measure X}
    (hQ : IsPiIrreducible Q π) : Kernel.IsIrreducible π Q where
  irreducible B hB hπB x := by
    obtain ⟨n, _, hn_pos⟩ := hQ x B hB hπB
    exact ⟨n, hn_pos⟩

/-- A state $y \in X$ is $Q$-accessible from $x \in X$ if there exists $m > 0$ such that
$Q^m(x, \{y\}) > 0$. -/
def IsKernelAccessible (Q : Kernel X X) (x y : X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ 0 < (Q ^ m) x {y}

/-- Explicit equational unfolding of `ProbabilityTheory.IsKernelAccessible`. -/
lemma isKernelAccessible_def (Q : Kernel X X) (x y : X) :
    IsKernelAccessible Q x y = (∃ m : ℕ, 0 < m ∧ 0 < (Q ^ m) x {y}) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsKernelAccessible`. -/
@[simp, grind =]
lemma isKernelAccessible_iff {Q : Kernel X X} {x y : X} :
    IsKernelAccessible Q x y ↔ ∃ m : ℕ, 0 < m ∧ 0 < (Q ^ m) x {y} :=
  Iff.rfl

/-- For a finite transition kernel $Q$, $Q$-accessibility of $y$ from $x$ is equivalent to strict
positivity of the real-valued singleton transition mass $m_{Q^m}(x, \{y\}) > 0$ for some $m > 0$.
-/
lemma isKernelAccessible_iff_measureReal {Q : Kernel X X} [IsFiniteKernel Q] {x y : X} :
    IsKernelAccessible Q x y ↔ ∃ m : ℕ, 0 < m ∧ 0 < ((Q ^ m) x).real {y} := by
  simp only [isKernelAccessible_iff, measureReal_pow_pos_iff]

/-- Positive-horizon $Q$-accessibility implies reflexive reachability
`ProbabilityTheory.Kernel.Reaches`. -/
theorem IsKernelAccessible.reaches {Q : Kernel X X} {x y : X}
    (h : IsKernelAccessible Q x y) : Q.Reaches x y := by
  obtain ⟨m, _, hm⟩ := h
  exact (Kernel.reaches_def x y).mpr ⟨m, hm⟩

/-- On a measurable singleton space, for distinct states $x \ne y$, positive-horizon
$Q$-accessibility is equivalent to `ProbabilityTheory.Kernel.Reaches`. -/
theorem isKernelAccessible_iff_reaches_of_ne [MeasurableSingletonClass X]
    {Q : Kernel X X} {x y : X} (hxy : x ≠ y) :
    IsKernelAccessible Q x y ↔ Q.Reaches x y := by
  refine ⟨IsKernelAccessible.reaches, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Kernel.reaches_def x y).mp h
  refine ⟨n, Nat.pos_of_ne_zero fun hn0 ↦ ?_, hn⟩
  subst hn0
  rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x (.singleton y)] at hn
  simp [hxy] at hn

/-- A transition kernel $Q$ on $X$ is discretely irreducible if every pair $(x, y) \in X \times X$
is mutually $Q$-accessible. -/
def IsDiscretelyIrreducible (Q : Kernel X X) : Prop :=
  ∀ x y : X, IsKernelAccessible Q x y ∧ IsKernelAccessible Q y x

/-- Explicit equational unfolding of `ProbabilityTheory.IsDiscretelyIrreducible`. -/
lemma isDiscretelyIrreducible_def (Q : Kernel X X) :
    IsDiscretelyIrreducible Q = (∀ x y : X, IsKernelAccessible Q x y ∧ IsKernelAccessible Q y x) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsDiscretelyIrreducible`. -/
@[simp, grind =]
lemma isDiscretelyIrreducible_iff {Q : Kernel X X} :
    IsDiscretelyIrreducible Q ↔ ∀ x y : X, IsKernelAccessible Q x y ∧ IsKernelAccessible Q y x :=
  Iff.rfl

/-- Discrete irreducibility is equivalent to $Q$-accessibility of every ordered pair $(x, y)$. -/
theorem isDiscretelyIrreducible_iff_forall_isKernelAccessible {Q : Kernel X X} :
    IsDiscretelyIrreducible Q ↔ ∀ x y : X, IsKernelAccessible Q x y :=
  ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, h y x⟩⟩

/-- For a finite transition kernel $Q$, discrete irreducibility is equivalent to strict positivity
of the real-valued singleton transition mass $m_{Q^m}(x, \{y\}) > 0$ for every ordered pair
$(x, y)$. -/
lemma isDiscretelyIrreducible_iff_measureReal {Q : Kernel X X} [IsFiniteKernel Q] :
    IsDiscretelyIrreducible Q ↔
      ∀ x y : X, ∃ m : ℕ, 0 < m ∧ 0 < ((Q ^ m) x).real {y} := by
  simp only [isDiscretelyIrreducible_iff_forall_isKernelAccessible, isKernelAccessible_iff,
    measureReal_pow_pos_iff]

/-- Under a discretely irreducible kernel, every pair of states communicates in the sense of
`ProbabilityTheory.Kernel.Communicates`. -/
theorem IsDiscretelyIrreducible.communicates {Q : Kernel X X}
    (hQ : IsDiscretelyIrreducible Q) (x y : X) : Q.Communicates x y :=
  (Kernel.communicates_def x y).mpr ⟨(hQ x y).1.reaches, (hQ x y).2.reaches⟩

/-- Every discretely irreducible kernel is irreducible with respect to the counting measure. -/
theorem IsDiscretelyIrreducible.isIrreducible_count {Q : Kernel X X}
    (hQ : IsDiscretelyIrreducible Q) : Kernel.IsIrreducible Measure.count Q :=
  Kernel.isIrreducible_count_iff_forall_communicates.mpr hQ.communicates

/-- On a nontrivial measurable singleton space, discrete irreducibility is equivalent to
counting-measure irreducibility `ProbabilityTheory.Kernel.IsIrreducible Measure.count`. -/
theorem isDiscretelyIrreducible_iff_isIrreducible_count
    [Nontrivial X] [MeasurableSingletonClass X] {Q : Kernel X X} :
    IsDiscretelyIrreducible Q ↔ Kernel.IsIrreducible Measure.count Q := by
  refine ⟨IsDiscretelyIrreducible.isIrreducible_count, fun hQ ↦ ?_⟩
  rw [isDiscretelyIrreducible_iff_forall_isKernelAccessible]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨z, hxz⟩ := exists_ne x
    have hxz_acc : IsKernelAccessible Q x z :=
      (isKernelAccessible_iff_reaches_of_ne hxz.symm).mpr
        (Kernel.isIrreducible_count_iff_forall_reaches.mp hQ x z)
    have hzx_acc : IsKernelAccessible Q z x :=
      (isKernelAccessible_iff_reaches_of_ne hxz).mpr
        (Kernel.isIrreducible_count_iff_forall_reaches.mp hQ z x)
    obtain ⟨m, hm_pos, hm⟩ := hxz_acc
    obtain ⟨n, _, hn⟩ := hzx_acc
    exact ⟨m + n, Nat.add_pos_left hm_pos n, Kernel.pow_add_apply_pos hm hn⟩
  · exact (isKernelAccessible_iff_reaches_of_ne hxy).mpr
      (Kernel.isIrreducible_count_iff_forall_reaches.mp hQ x y)

variable [TopologicalSpace X]

/-- A state $y \in X$ is topologically $Q$-reachable from $x \in X$ if for every open neighborhood
$G \subseteq X$ of $y$ there exists $n > 0$ such that $Q^n(x, G) > 0$. -/
def IsKernelReachable (Q : Kernel X X) (x y : X) : Prop :=
  ∀ G : Set X, IsOpen G → y ∈ G → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x G

/-- Explicit equational unfolding of `ProbabilityTheory.IsKernelReachable`. -/
lemma isKernelReachable_def (Q : Kernel X X) (x y : X) :
    IsKernelReachable Q x y =
      (∀ G : Set X, IsOpen G → y ∈ G → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x G) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsKernelReachable`. -/
@[simp, grind =]
lemma isKernelReachable_iff {Q : Kernel X X} {x y : X} :
    IsKernelReachable Q x y ↔
      ∀ G : Set X, IsOpen G → y ∈ G → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x G :=
  Iff.rfl

/-- For a finite transition kernel $Q$, topological $Q$-reachability of $y$ from $x$ is equivalent
to strict positivity of the real-valued $n$-step transition mass $m_{Q^n}(x, G) > 0$ for every open
neighborhood $G$ of $y$. -/
lemma isKernelReachable_iff_measureReal {Q : Kernel X X} [IsFiniteKernel Q] {x y : X} :
    IsKernelReachable Q x y ↔
      ∀ G : Set X, IsOpen G → y ∈ G → ∃ n : ℕ, 0 < n ∧ 0 < ((Q ^ n) x).real G := by
  simp only [isKernelReachable_iff, measureReal_pow_pos_iff]

/-- A transition kernel $Q$ on a topological space $X$ is open-set irreducible if every $y \in X$
is topologically $Q$-reachable from every $x \in X$. -/
def IsOpenSetIrreducible (Q : Kernel X X) : Prop :=
  ∀ x y : X, IsKernelReachable Q x y

/-- Explicit equational unfolding of `ProbabilityTheory.IsOpenSetIrreducible`. -/
lemma isOpenSetIrreducible_def (Q : Kernel X X) :
    IsOpenSetIrreducible Q = (∀ x y : X, IsKernelReachable Q x y) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsOpenSetIrreducible`. -/
@[simp, grind =]
lemma isOpenSetIrreducible_iff {Q : Kernel X X} :
    IsOpenSetIrreducible Q ↔ ∀ x y : X, IsKernelReachable Q x y :=
  Iff.rfl

/-- Open-set irreducibility is equivalent to positivity of $Q^n(x, G)$ at some $n > 0$ for every
state $x \in X$ and every nonempty open set $G \subseteq X$. -/
theorem isOpenSetIrreducible_iff_forall_isOpen_nonempty {Q : Kernel X X} :
    IsOpenSetIrreducible Q ↔
      ∀ x : X, ∀ G : Set X, IsOpen G → G.Nonempty → ∃ n : ℕ, 0 < n ∧ 0 < (Q ^ n) x G :=
  ⟨fun h x G hG ⟨y, hy⟩ ↦ h x y G hG hy, fun h x y G hG hy ↦ h x G hG ⟨y, hy⟩⟩

/-- For a finite transition kernel $Q$, open-set irreducibility is equivalent to strict positivity
of the real-valued $n$-step transition mass $m_{Q^n}(x, G) > 0$ at some $n > 0$ for every $x \in X$
and nonempty open $G \subseteq X$. -/
lemma isOpenSetIrreducible_iff_measureReal {Q : Kernel X X} [IsFiniteKernel Q] :
    IsOpenSetIrreducible Q ↔
      ∀ x : X, ∀ G : Set X, IsOpen G → G.Nonempty →
        ∃ n : ℕ, 0 < n ∧ 0 < ((Q ^ n) x).real G := by
  simp only [isOpenSetIrreducible_iff_forall_isOpen_nonempty, measureReal_pow_pos_iff]

/-- A transition kernel $Q$ on a topological space $X$ is weakly irreducible if there exists a
measure $\pi$ on $X$ assigning strictly positive measure to every nonempty open subset such that
$Q$ is $\pi$-irreducible. -/
def IsWeaklyIrreducible (Q : Kernel X X) : Prop :=
  ∃ π : Measure X, π.IsOpenPosMeasure ∧ IsPiIrreducible Q π

/-- Explicit equational unfolding of `ProbabilityTheory.IsWeaklyIrreducible`. -/
lemma isWeaklyIrreducible_def (Q : Kernel X X) :
    IsWeaklyIrreducible Q = (∃ π : Measure X, π.IsOpenPosMeasure ∧ IsPiIrreducible Q π) :=
  rfl

/-- Definitional characterization of `ProbabilityTheory.IsWeaklyIrreducible`. -/
@[simp, grind =]
lemma isWeaklyIrreducible_iff {Q : Kernel X X} :
    IsWeaklyIrreducible Q ↔ ∃ π : Measure X, π.IsOpenPosMeasure ∧ IsPiIrreducible Q π :=
  Iff.rfl

/-- Every $Q$-accessible state $y \in X$ from $x \in X$ is topologically $Q$-reachable from $x$. -/
lemma IsKernelAccessible.isKernelReachable {Q : Kernel X X} {x y : X}
    (h : IsKernelAccessible Q x y) : IsKernelReachable Q x y := by
  obtain ⟨m, hm_pos, hm_meas⟩ := h
  exact fun _ _ hy ↦ ⟨m, hm_pos, hm_meas.trans_le (measure_mono (singleton_subset_iff.mpr hy))⟩

/-- Every discretely irreducible transition kernel on a topological space $X$ is open-set
irreducible. -/
lemma IsDiscretelyIrreducible.isOpenSetIrreducible {Q : Kernel X X}
    (hQ : IsDiscretelyIrreducible Q) : IsOpenSetIrreducible Q :=
  fun x y ↦ (hQ x y).1.isKernelReachable

/-- When every open subset of $X$ is measurable, every weakly irreducible transition kernel on $X$
is open-set irreducible. -/
theorem IsWeaklyIrreducible.isOpenSetIrreducible [OpensMeasurableSpace X] {Q : Kernel X X}
    (hQ : IsWeaklyIrreducible Q) : IsOpenSetIrreducible Q := by
  obtain ⟨π, _, hπ_irr⟩ := hQ
  exact fun x y G hG hy ↦ hπ_irr x G hG.measurableSet (hG.measure_pos π ⟨y, hy⟩)

/-- The non-constant affine deterministic Markov kernel $K_{\mathrm{aff}}(x) = \delta_{2x + 1}$ on
$\mathbb{R}$. -/
noncomputable def affineRealKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x : ℝ ↦ 2 * x + 1) (by fun_prop)

/-- Explicit equational unfolding of `ProbabilityTheory.affineRealKernel`. -/
lemma affineRealKernel_def :
    affineRealKernel = Kernel.deterministic (fun x : ℝ ↦ 2 * x + 1) (by fun_prop) :=
  rfl

/-- The affine deterministic kernel $K_{\mathrm{aff}}$ on $\mathbb{R}$ is a Markov kernel. -/
instance instIsMarkovKernelAffineRealKernel : IsMarkovKernel affineRealKernel := by
  rw [affineRealKernel_def]
  infer_instance

/-- Pointwise evaluation of the affine deterministic kernel $K_{\mathrm{aff}}$ on $\mathbb{R}$ as
the Dirac measure $\delta_{2x + 1}$. -/
@[simp, grind =]
lemma affineRealKernel_apply (x : ℝ) : affineRealKernel x = Measure.dirac (2 * x + 1) := by
  rw [affineRealKernel_def, Kernel.deterministic_apply]

/-- On $\mathbb{R}$, the non-constant affine deterministic Markov kernel $K_{\mathrm{aff}}$
satisfies the weak Feller property. -/
theorem isWeakFellerKernel_affineRealKernel : IsWeakFellerKernel affineRealKernel :=
  isWeakFellerKernel_deterministic (by fun_prop)

/-- Non-vacuity witness: there exists a nontrivial topological measurable space carrying a Markov
kernel that satisfies the weak Feller property. -/
theorem exists_isWeakFellerKernel :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (Q : Kernel E E), IsMarkovKernel Q ∧ IsWeakFellerKernel Q :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, affineRealKernel, inferInstance,
    isWeakFellerKernel_affineRealKernel⟩

/-- The discontinuous threshold deterministic Markov kernel $K_{\mathrm{thr}}$ on $\mathbb{R}$
sending $x > 0$ to $\delta_1$ and $x \le 0$ to $\delta_0$. -/
noncomputable def thresholdRealKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0)
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Explicit equational unfolding of `ProbabilityTheory.thresholdRealKernel`. -/
lemma thresholdRealKernel_def :
    thresholdRealKernel =
      Kernel.deterministic (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0)
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const) :=
  rfl

/-- The threshold deterministic kernel $K_{\mathrm{thr}}$ on $\mathbb{R}$ is a Markov kernel. -/
instance instIsMarkovKernelThresholdRealKernel : IsMarkovKernel thresholdRealKernel := by
  rw [thresholdRealKernel_def]
  infer_instance

/-- Pointwise evaluation of the threshold deterministic kernel $K_{\mathrm{thr}}$ on $\mathbb{R}$.
-/
@[simp, grind =]
lemma thresholdRealKernel_apply (x : ℝ) :
    thresholdRealKernel x = Measure.dirac (if 0 < x then (1 : ℝ) else 0) := by
  rw [thresholdRealKernel_def, Kernel.deterministic_apply]

/-- The bounded continuous unit clamping function $\varphi(y) = \max(0, \min(1, y))$ on
$\mathbb{R}$. -/
def unitClampBCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y : ℝ ↦ max 0 (min 1 y))
    (continuous_const.max (continuous_const.min continuous_id)) 1
    (fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 y))

/-- Explicit equational unfolding of `ProbabilityTheory.unitClampBCF` as a function. -/
lemma unitClampBCF_def : (unitClampBCF : ℝ → ℝ) = fun y ↦ max 0 (min 1 y) :=
  rfl

/-- Pointwise evaluation of the unit clamping function $\varphi(y) = \max(0, \min(1, y))$. -/
@[simp, grind =]
lemma unitClampBCF_apply (y : ℝ) : unitClampBCF y = max 0 (min 1 y) := rfl

/-- On $\mathbb{R}$, the discontinuous threshold deterministic Markov kernel $K_{\mathrm{thr}}$
fails the weak Feller property. -/
theorem not_isWeakFellerKernel_thresholdRealKernel : ¬ IsWeakFellerKernel thresholdRealKernel := by
  intro h
  have hcont := h.continuous_integral unitClampBCF
  have heq : (fun x : ℝ ↦ ∫ y, unitClampBCF y ∂(thresholdRealKernel x)) =
      fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0 := by
    ext x
    rw [thresholdRealKernel_apply,
      integral_dirac' (unitClampBCF : ℝ → ℝ) (if 0 < x then (1 : ℝ) else 0)
        unitClampBCF.continuous.measurable.stronglyMeasurable]
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx]
  rw [heq] at hcont
  have hopen : IsOpen ((fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ⁻¹' Ioo (-1 : ℝ) (1 / 2)) :=
    isOpen_Ioo.preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
  have hmem : δ / 2 ∈ (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ⁻¹' Ioo (-1 : ℝ) (1 / 2) :=
    hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
  simp only [mem_preimage, half_pos hδ, ↓reduceIte, mem_Ioo] at hmem
  linarith [hmem.2]

/-- Non-tautology witness: there exists a nontrivial topological measurable space carrying a Markov
kernel that fails the weak Feller property. -/
theorem exists_not_isWeakFellerKernel :
    ∃ (E : Type) (_ : Nontrivial E) (_ : TopologicalSpace E) (_ : MeasurableSpace E)
      (Q : Kernel E E), IsMarkovKernel Q ∧ ¬ IsWeakFellerKernel Q :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, thresholdRealKernel, inferInstance,
    not_isWeakFellerKernel_thresholdRealKernel⟩

/-- The uniform measure `uniformOn univ` on $\mathrm{Fin}\,3$ assigns mass $1/3$ to every singleton
$\{y\}$. -/
theorem uniformOn_univ_finThree_singleton (y : Fin 3) :
    uniformOn (Set.univ : Set (Fin 3)) {y} = 1 / 3 := by
  simp [uniformOn_univ]

/-- The uniform probability measure `uniformOn univ` on $\mathrm{Fin}\,3$ assigns strictly positive
measure to every nonempty open subset. -/
theorem isOpenPosMeasure_uniformOn_univ_finThree :
    (uniformOn (Set.univ : Set (Fin 3))).IsOpenPosMeasure := by
  refine ⟨fun U _ ⟨y, hy⟩ ↦ ne_of_gt ?_⟩
  calc (0 : ℝ≥0∞) < 1 / 3 := by simp
    _ = uniformOn (Set.univ : Set (Fin 3)) {y} := (uniformOn_univ_finThree_singleton y).symm
    _ ≤ uniformOn (Set.univ : Set (Fin 3)) U := measure_mono (singleton_subset_iff.mpr hy)

/-- Under `TauCeti.Probability.cycleKernel 3`, the distinct state $2 \ne 0$ has zero one-step
transition probability $(K_{\mathrm{cyc}})^1(0, \{2\}) = 0$. -/
theorem cycleKernel_three_pow_one_zero_two_eq_zero :
    (TauCeti.Probability.cycleKernel 3 ^ 1) 0 ({2} : Set (Fin 3)) = 0 := by
  rw [TauCeti.Probability.cycleKernel_pow_apply_singleton]
  exact ite_eq_right (by decide)

/-- Under `TauCeti.Probability.cycleKernel 3`, the distinct state $2 \ne 0$ has unit two-step
transition probability $(K_{\mathrm{cyc}})^2(0, \{2\}) = 1$. -/
theorem cycleKernel_three_pow_two_zero_two_eq_one :
    (TauCeti.Probability.cycleKernel 3 ^ 2) 0 ({2} : Set (Fin 3)) = 1 := by
  rw [TauCeti.Probability.cycleKernel_pow_apply_singleton]
  exact ite_eq_left (by decide)

/-- Multi-step non-vacuity witness: on $\mathrm{Fin}\,3$, the distinct state $2 \ne 0$ is
accessible from $0$ under `TauCeti.Probability.cycleKernel 3` at horizon $m = 2 \ge 2$. -/
theorem isKernelAccessible_cycleKernel_three_zero_two :
    IsKernelAccessible (TauCeti.Probability.cycleKernel 3) (0 : Fin 3) (2 : Fin 3) := by
  refine ⟨2, by decide, ?_⟩
  rw [cycleKernel_three_pow_two_zero_two_eq_one]
  exact zero_lt_one

/-- Multi-step non-vacuity witness: on $\mathrm{Fin}\,3$, the distinct state $2 \ne 0$ is
topologically reachable from $0$ under `TauCeti.Probability.cycleKernel 3`. -/
theorem isKernelReachable_cycleKernel_three_zero_two :
    IsKernelReachable (TauCeti.Probability.cycleKernel 3) (0 : Fin 3) (2 : Fin 3) :=
  isKernelAccessible_cycleKernel_three_zero_two.isKernelReachable

/-- Non-vacuity witness: on the three-state space $\mathrm{Fin}\,3$,
`TauCeti.Probability.cycleKernel 3` is discretely irreducible. -/
theorem isDiscretelyIrreducible_cycleKernel_three :
    IsDiscretelyIrreducible (TauCeti.Probability.cycleKernel 3) :=
  isDiscretelyIrreducible_iff_isIrreducible_count.mpr inferInstance

/-- Non-vacuity witness: on $\mathrm{Fin}\,3$, `TauCeti.Probability.cycleKernel 3` is positively
irreducible with respect to `uniformOn univ`. -/
theorem isPiIrreducible_cycleKernel_three_uniformOn :
    IsPiIrreducible (TauCeti.Probability.cycleKernel 3) (uniformOn (Set.univ : Set (Fin 3))) := by
  intro x B _ hBpos
  have hBne : B.Nonempty := ne_empty_iff_nonempty.mp fun h_empty ↦ by simp [h_empty] at hBpos
  obtain ⟨y, hy⟩ := hBne
  obtain ⟨m, hm_pos, hm_meas⟩ := (isDiscretelyIrreducible_cycleKernel_three x y).1
  exact ⟨m, hm_pos, hm_meas.trans_le (measure_mono (singleton_subset_iff.mpr hy))⟩

/-- Non-vacuity witness: on $\mathrm{Fin}\,3$, `TauCeti.Probability.cycleKernel 3` is weakly
irreducible. -/
theorem isWeaklyIrreducible_cycleKernel_three :
    IsWeaklyIrreducible (TauCeti.Probability.cycleKernel 3) :=
  ⟨uniformOn Set.univ, isOpenPosMeasure_uniformOn_univ_finThree,
    isPiIrreducible_cycleKernel_three_uniformOn⟩

/-- Non-vacuity witness: on $\mathrm{Fin}\,3$, `TauCeti.Probability.cycleKernel 3` is open-set
irreducible. -/
theorem isOpenSetIrreducible_cycleKernel_three :
    IsOpenSetIrreducible (TauCeti.Probability.cycleKernel 3) :=
  isDiscretelyIrreducible_cycleKernel_three.isOpenSetIrreducible

/-- Non-tautology witness: under the absorbing constant Markov kernel $Q_{\mathrm{const}, \delta_0}$
on $\mathrm{Fin}\,3$, the distinct state $1 \ne 0$ is not accessible from $0$. -/
theorem not_isKernelAccessible_const_dirac_finThree :
    ¬ IsKernelAccessible (Kernel.const (Fin 3) (Measure.dirac (0 : Fin 3))) 0 1 := by
  rintro ⟨m, hm_pos, hm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [pow_const_succ, Kernel.const_apply] at hm
  simp at hm

/-- Non-tautology witness: under the absorbing constant Markov kernel $Q_{\mathrm{const}, \delta_0}$
on $\mathrm{Fin}\,3$, the distinct state $1 \ne 0$ is not topologically reachable from $0$. -/
theorem not_isKernelReachable_const_dirac_finThree :
    ¬ IsKernelReachable (Kernel.const (Fin 3) (Measure.dirac (0 : Fin 3))) 0 1 := by
  intro h
  obtain ⟨n, hn_pos, hn⟩ := h {1} (isOpen_discrete _) (mem_singleton 1)
  exact not_isKernelAccessible_const_dirac_finThree ⟨n, hn_pos, hn⟩

/-- Non-tautology witness: the absorbing constant Markov kernel $Q_{\mathrm{const}, \delta_0}$ on
$\mathrm{Fin}\,3$ fails discrete irreducibility. -/
theorem not_isDiscretelyIrreducible_const_dirac_finThree :
    ¬ IsDiscretelyIrreducible (Kernel.const (Fin 3) (Measure.dirac (0 : Fin 3))) :=
  fun h ↦ not_isKernelAccessible_const_dirac_finThree (h 0 1).1

/-- Non-tautology witness: the absorbing constant Markov kernel $Q_{\mathrm{const}, \delta_0}$ on
$\mathrm{Fin}\,3$ fails open-set irreducibility. -/
theorem not_isOpenSetIrreducible_const_dirac_finThree :
    ¬ IsOpenSetIrreducible (Kernel.const (Fin 3) (Measure.dirac (0 : Fin 3))) :=
  fun h ↦ not_isKernelReachable_const_dirac_finThree (h 0 1)

/-- Non-tautology witness: the absorbing constant Markov kernel $Q_{\mathrm{const}, \delta_0}$ on
$\mathrm{Fin}\,3$ fails weak irreducibility. -/
theorem not_isWeaklyIrreducible_const_dirac_finThree :
    ¬ IsWeaklyIrreducible (Kernel.const (Fin 3) (Measure.dirac (0 : Fin 3))) :=
  fun h ↦ not_isOpenSetIrreducible_const_dirac_finThree h.isOpenSetIrreducible

/-- Non-tautology witness: the absorbing constant Markov kernel $Q_{\mathrm{const}, \delta_0}$ on
$\mathrm{Fin}\,3$ fails positive `uniformOn univ`-irreducibility. -/
theorem not_isPiIrreducible_const_dirac_finThree :
    ¬ IsPiIrreducible (Kernel.const (Fin 3) (Measure.dirac (0 : Fin 3)))
      (uniformOn (Set.univ : Set (Fin 3))) :=
  fun h ↦ not_isWeaklyIrreducible_const_dirac_finThree ⟨uniformOn Set.univ,
    isOpenPosMeasure_uniformOn_univ_finThree, h⟩

end ProbabilityTheory

end MarkovKernelFellerIrreducibility
