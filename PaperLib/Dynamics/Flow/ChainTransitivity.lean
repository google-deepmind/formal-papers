module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Dynamics.Flow.Basic

/-!
# Chain Transitivity, $\omega$-Limit Sets, Product Flows, and Trapping Regions

This module develops Conley's chain-transitivity theory for continuous-time flows and semiflows on
metric spaces:

1. **Pseudo-orbits, chain reachability, and chain transitivity (`Flow.IsPseudoOrbit`,
   `Flow.ChainReachable`, `Flow.IsChainTransitive`)**:
   $(\varepsilon, T)$-pseudo-orbits in $K \subseteq X$, monotonicity in $(K, \varepsilon, T)$,
   concatenation (`Flow.IsPseudoOrbit.append`), periodic repetition (`Flow.IsPseudoOrbit.repeat`),
   exact orbit segments, stationary points, periodic orbits, and uniformly continuous conjugacy
   invariance.
2. **Chain transitivity of $\omega$-limit sets (`Flow.omegaLimit_isChainTransitive`)**:
   for any continuous semiflow $\varphi : \mathbb{R} \to X \to X$ on a metric space $X$ whose
   forward orbit from $x$ lies in a compact set $C$, the $\omega$-limit set
   $\omega_\varphi(x) = \mathrm{omegaLimit}\ \mathrm{atTop}\ \varphi\ \{x\}$ is nonempty, compact,
   forward invariant (and invariant for `Flow ℝ X`), and chain transitive.
3. **Product chain transitivity (`Flow.isChainTransitive_prod`,
   `Flow.isChainTransitive_prod_flow`)**:
   compatibility of `Flow.prod` with reversal and Conley's product chain-transitivity theorem
   via the elementary jittered-loop duration-interpolation construction.
4. **Trapping regions and attractor-basin exclusion
   (`Flow.subset_of_isChainTransitive_of_ball_subset`,
   `Flow.subset_of_isChainTransitive_of_trapping`,
   `Flow.disjoint_attractor_of_isChainTransitive`)**:
   a chain-transitive set meeting an open trapping region must remain inside it, and any
   chain-transitive set meeting its complement is disjoint from both the trapping region and
   every attractor contained therein.
5. **Examples**:
   equilibrium singletons and closed intervals versus discrete pairs under `Flow.id ℝ ℝ`,
   unit-speed rotation on `UnitAddCircle` and its product on `UnitAddCircle × UnitAddCircle`,
   translation flow on $\mathbb{R}$, and exponential contraction trapping regions on $\mathbb{R}$.

## Main declarations

* `Flow.IsPseudoOrbit`, `Flow.ChainReachable`, `Flow.IsChainTransitive`
* `Flow.appendPts`, `Flow.appendTimes`, `Flow.IsPseudoOrbit.append`, `Flow.IsPseudoOrbit.repeat`
* `Flow.ChainReachable.trans`, `Flow.ChainReachable.mono`,
  `Flow.isChainTransitive_orbit_of_isPeriodic`
* `Flow.nonempty_omegaLimit_atTop`, `Flow.isCompact_omegaLimit_atTop`,
  `Flow.isForwardInvariant_omegaLimit_atTop`, `Flow.isInvariant_omegaLimit_atTop_flow`,
  `Flow.omegaLimit_isChainTransitive`, `Flow.omegaLimit_isChainTransitive_flow`
* `Flow.prod_def`, `Flow.prod_reverse`, `Flow.isChainTransitive_prod`,
  `Flow.isChainTransitive_prod_flow`
* `Flow.subset_of_isChainTransitive_of_ball_subset`,
  `Flow.subset_of_isChainTransitive_of_trapping`, `Flow.disjoint_attractor_of_isChainTransitive`
* `Flow.addCircleRotFlow`, `Flow.realShiftFlow`, `Flow.expNegFlow` and examples

## References

* Lin Niu, Yi Wang, *Generic behavior of differentially positive systems on a globally orderable
  Riemannian manifold*, arXiv:2405.11434 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

namespace Flow

/-! ### Concatenation helpers -/

section Helpers

/-- Concatenating point sequences at step count `n₁`. -/
def appendPts {X : Type*} (n₁ : ℕ) (pts₁ pts₂ : ℕ → X) (i : ℕ) : X :=
  if i ≤ n₁ then pts₁ i else pts₂ (i - n₁)

lemma appendPts_def {X : Type*} (n₁ : ℕ) (pts₁ pts₂ : ℕ → X) :
    appendPts n₁ pts₁ pts₂ = fun i ↦ if i ≤ n₁ then pts₁ i else pts₂ (i - n₁) := rfl

@[simp, grind =]
lemma appendPts_apply {X : Type*} (n₁ : ℕ) (pts₁ pts₂ : ℕ → X) (i : ℕ) :
    appendPts n₁ pts₁ pts₂ i = if i ≤ n₁ then pts₁ i else pts₂ (i - n₁) := rfl

lemma appendPts_of_le {X : Type*} {n₁ : ℕ} (pts₁ pts₂ : ℕ → X) {i : ℕ} (hi : i ≤ n₁) :
    appendPts n₁ pts₁ pts₂ i = pts₁ i := by simp [hi]

lemma appendPts_add_of_pos {X : Type*} (n₁ : ℕ) (pts₁ pts₂ : ℕ → X) {j : ℕ} (hj : 0 < j) :
    appendPts n₁ pts₁ pts₂ (n₁ + j) = pts₂ j := by
  have hnot : ¬ n₁ + j ≤ n₁ := by omega
  simp [hnot]

/-- Concatenating step-time sequences at step count `n₁`. -/
def appendTimes (n₁ : ℕ) (times₁ times₂ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n₁ then times₁ i else times₂ (i - n₁)

lemma appendTimes_def (n₁ : ℕ) (times₁ times₂ : ℕ → ℝ) :
    appendTimes n₁ times₁ times₂ = fun i ↦ if i < n₁ then times₁ i else times₂ (i - n₁) := rfl

@[simp, grind =]
lemma appendTimes_apply (n₁ : ℕ) (times₁ times₂ : ℕ → ℝ) (i : ℕ) :
    appendTimes n₁ times₁ times₂ i = if i < n₁ then times₁ i else times₂ (i - n₁) := rfl

lemma sum_range_appendTimes (n₁ n₂ : ℕ) (times₁ times₂ : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n₁ + n₂), appendTimes n₁ times₁ times₂ i =
      (∑ i ∈ Finset.range n₁, times₁ i) + ∑ j ∈ Finset.range n₂, times₂ j := by
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [hi]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ n₁ + j < n₁ := by omega
    simp [hnot]

lemma sum_range_mul_mod {n m : ℕ} (times : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m * n), times (i % n) = m * ∑ r ∈ Finset.range n, times r := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]

end Helpers

/-! ### Pseudo-orbits, concatenation, and repetition -/

section PseudoOrbit

variable {X : Type*} [MetricSpace X]

/-- An $(\varepsilon, T)$-pseudo-orbit (or $(\varepsilon, T)$-chain) of length $n \ge 1$ in
$K \subseteq X$ under $\varphi : \mathbb{R} \to X \to X$, given by points `pts 0, ..., pts n ∈ K`
and step times `times 0, ..., times (n - 1) ≥ T` with `dist (φ (times i) (pts i)) (pts (i + 1)) < ε`
for all $i < n$. -/
def IsPseudoOrbit (φ : ℝ → X → X) (K : Set X) (ε T : ℝ) (n : ℕ)
    (pts : ℕ → X) (times : ℕ → ℝ) : Prop :=
  1 ≤ n ∧ (∀ i ≤ n, pts i ∈ K) ∧
    ∀ i < n, T ≤ times i ∧ dist (φ (times i) (pts i)) (pts (i + 1)) < ε

/-- Definitional equality for `Flow.IsPseudoOrbit`. -/
lemma isPseudoOrbit_def (φ : ℝ → X → X) (K : Set X) (ε T : ℝ) (n : ℕ)
    (pts : ℕ → X) (times : ℕ → ℝ) :
    IsPseudoOrbit φ K ε T n pts times =
      (1 ≤ n ∧ (∀ i ≤ n, pts i ∈ K) ∧
        ∀ i < n, T ≤ times i ∧ dist (φ (times i) (pts i)) (pts (i + 1)) < ε) := rfl

/-- Characterization of `Flow.IsPseudoOrbit`. -/
lemma isPseudoOrbit_iff {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} :
    IsPseudoOrbit φ K ε T n pts times ↔
      1 ≤ n ∧ (∀ i ≤ n, pts i ∈ K) ∧
        ∀ i < n, T ≤ times i ∧ dist (φ (times i) (pts i)) (pts (i + 1)) < ε := Iff.rfl

lemma IsPseudoOrbit.one_le {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsPseudoOrbit φ K ε T n pts times) :
    1 ≤ n := h.1

lemma IsPseudoOrbit.mem {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsPseudoOrbit φ K ε T n pts times)
    {i : ℕ} (hi : i ≤ n) : pts i ∈ K := h.2.1 i hi

lemma IsPseudoOrbit.le_time {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsPseudoOrbit φ K ε T n pts times)
    {i : ℕ} (hi : i < n) : T ≤ times i := (h.2.2 i hi).1

lemma IsPseudoOrbit.dist_lt {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsPseudoOrbit φ K ε T n pts times)
    {i : ℕ} (hi : i < n) : dist (φ (times i) (pts i)) (pts (i + 1)) < ε := (h.2.2 i hi).2

/-- Monotonicity of `Flow.IsPseudoOrbit` in the ambient set, jump tolerance, and step-time bound. -/
theorem IsPseudoOrbit.mono {φ : ℝ → X → X} {K K' : Set X} {ε ε' T T' : ℝ} {n : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsPseudoOrbit φ K ε T n pts times)
    (hK : K ⊆ K') (hε : ε ≤ ε') (hT : T' ≤ T) :
    IsPseudoOrbit φ K' ε' T' n pts times :=
  ⟨h.one_le, fun _ hi ↦ hK (h.mem hi),
    fun _ hi ↦ ⟨hT.trans (h.le_time hi), (h.dist_lt hi).trans_le hε⟩⟩

/-- Concatenation of two matching $(\varepsilon, T)$-pseudo-orbits in $K$. -/
theorem IsPseudoOrbit.append {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n₁ n₂ : ℕ}
    {pts₁ pts₂ : ℕ → X} {times₁ times₂ : ℕ → ℝ}
    (h₁ : IsPseudoOrbit φ K ε T n₁ pts₁ times₁)
    (h₂ : IsPseudoOrbit φ K ε T n₂ pts₂ times₂)
    (hjoin : pts₁ n₁ = pts₂ 0) :
    IsPseudoOrbit φ K ε T (n₁ + n₂) (appendPts n₁ pts₁ pts₂) (appendTimes n₁ times₁ times₂) := by
  refine ⟨by have := h₁.one_le; omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hin : i ≤ n₁
    · simp [hin, h₁.mem hin]
    · simp only [appendPts_apply, hin, ↓reduceIte]
      exact h₂.mem (i := i - n₁) (by omega)
  · by_cases hin : i < n₁
    · have hi1 : i + 1 ≤ n₁ := hin
      simp only [appendTimes_apply, hin, ↓reduceIte, appendPts_apply, hin.le, hi1]
      exact ⟨h₁.le_time hin, h₁.dist_lt hin⟩
    · have hj : i - n₁ < n₂ := by omega
      have hnot1 : ¬ i + 1 ≤ n₁ := by omega
      have hsub1 : i + 1 - n₁ = i - n₁ + 1 := by omega
      simp only [appendTimes_apply, hin, ↓reduceIte]
      by_cases heq : i = n₁
      · subst heq
        have hnot_succ : ¬ i + 1 ≤ i := by omega
        simp only [appendPts_apply, le_refl, ↓reduceIte, hnot_succ, Nat.sub_self,
          add_tsub_cancel_left]
        rw [hjoin]
        exact ⟨h₂.le_time h₂.one_le, h₂.dist_lt h₂.one_le⟩
      · have hnot0 : ¬ i ≤ n₁ := by omega
        simp only [appendPts_apply, hnot0, ↓reduceIte, hnot1, hsub1]
        exact ⟨h₂.le_time hj, h₂.dist_lt hj⟩

/-- Periodic repetition of a closed $(\varepsilon, T)$-pseudo-orbit `m ≥ 1` times. -/
theorem IsPseudoOrbit.repeat {φ : ℝ → X → X} {K : Set X} {ε T : ℝ} {n m : ℕ}
    {pts : ℕ → X} {times : ℕ → ℝ} (h : IsPseudoOrbit φ K ε T n pts times)
    (hclosed : pts n = pts 0) (hm : 1 ≤ m) :
    IsPseudoOrbit φ K ε T (m * n) (fun i ↦ pts (i % n)) (fun i ↦ times (i % n)) := by
  have hn : 0 < n := h.one_le
  refine ⟨Nat.mul_pos hm hn, fun i _ ↦ h.mem (Nat.mod_lt i hn).le, fun i _ ↦ ?_⟩
  refine ⟨h.le_time (Nat.mod_lt i hn), ?_⟩
  dsimp only
  have hstep := h.dist_lt (Nat.mod_lt i hn)
  have hmod : (i + 1) % n = (i % n + 1) % n := by simp [Nat.add_mod]
  rw [hmod]
  rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt (Nat.mod_lt i hn)) with hlt | heq
  · rwa [Nat.mod_eq_of_lt hlt]
  · rw [heq, Nat.mod_self, ← hclosed]
    have hgoal : pts n = pts (i % n + 1) := by rw [heq]
    rw [hgoal]
    exact hstep

/-- A single orbit step of duration `t ≥ T` staying in $K$ forms a length-$1$
$(\varepsilon, T)$-chain. -/
theorem isPseudoOrbit_single_step {φ : ℝ → X → X} {K : Set X} {ε T t : ℝ} {x : X}
    (hε : 0 < ε) (ht : T ≤ t) (hx : x ∈ K) (hfx : φ t x ∈ K) :
    IsPseudoOrbit φ K ε T 1 (fun i ↦ if i = 0 then x else φ t x) (fun _ ↦ t) := by
  refine ⟨le_rfl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi0 : i = 0
    · simp [hi0, hx]
    · simp [hi0, hfx]
  · have hi0 : i = 0 := by omega
    subst hi0
    simp [ht, hε]

/-- A multi-step orbit segment along constant step time `t ≥ T` forms an
$(\varepsilon, T)$-chain. -/
theorem isPseudoOrbit_orbit_segment {φ : ℝ → X → X} {K : Set X} {ε T t : ℝ} {n : ℕ} {x : X}
    (hφ_add : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → 0 ≤ s₂ → ∀ y, φ (s₁ + s₂) y = φ s₁ (φ s₂ y))
    (hε : 0 < ε) (ht0 : 0 ≤ t) (ht : T ≤ t) (hn : 1 ≤ n)
    (hmem : ∀ i ≤ n, φ ((i : ℝ) * t) x ∈ K) :
    IsPseudoOrbit φ K ε T n (fun i ↦ φ ((i : ℝ) * t) x) (fun _ ↦ t) := by
  refine ⟨hn, hmem, fun i _ ↦ ⟨ht, ?_⟩⟩
  dsimp only
  have hcast : ((i + 1 : ℕ) : ℝ) * t = t + (i : ℝ) * t := by push_cast; ring
  have hi0 : 0 ≤ (i : ℝ) * t := mul_nonneg (Nat.cast_nonneg i) ht0
  rw [hcast, hφ_add ht0 hi0 x, dist_self]
  exact hε

end PseudoOrbit

/-! ### Chain reachability and chain transitivity -/

section ChainTransitivityDefs

variable {X : Type*} [MetricSpace X]

/-- Point $y$ is chain reachable from $x$ within $K$ under $\varphi$ if for every $\varepsilon > 0$
and $T > 0$ there is an $(\varepsilon, T)$-pseudo-orbit in $K$ starting at $x$ and ending at $y$. -/
def ChainReachable (φ : ℝ → X → X) (K : Set X) (x y : X) : Prop :=
  ∀ ε > 0, ∀ T > 0, ∃ n pts times,
    IsPseudoOrbit φ K ε T n pts times ∧ pts 0 = x ∧ pts n = y

/-- Definitional equality for `Flow.ChainReachable`. -/
lemma chainReachable_def (φ : ℝ → X → X) (K : Set X) (x y : X) :
    ChainReachable φ K x y =
      (∀ ε > 0, ∀ T > 0, ∃ n pts times,
        IsPseudoOrbit φ K ε T n pts times ∧ pts 0 = x ∧ pts n = y) := rfl

/-- Characterization of `Flow.ChainReachable`. -/
lemma chainReachable_iff {φ : ℝ → X → X} {K : Set X} {x y : X} :
    ChainReachable φ K x y ↔
      ∀ ε > 0, ∀ T > 0, ∃ n pts times,
        IsPseudoOrbit φ K ε T n pts times ∧ pts 0 = x ∧ pts n = y := Iff.rfl

/-- Chain reachability is transitive. -/
theorem ChainReachable.trans {φ : ℝ → X → X} {K : Set X} {x y z : X}
    (hxy : ChainReachable φ K x y) (hyz : ChainReachable φ K y z) :
    ChainReachable φ K x z := by
  intro ε hε T hT
  obtain ⟨n₁, pts₁, times₁, hpo₁, h0₁, hn₁⟩ := hxy ε hε T hT
  obtain ⟨n₂, pts₂, times₂, hpo₂, h0₂, hn₂⟩ := hyz ε hε T hT
  refine ⟨n₁ + n₂, appendPts n₁ pts₁ pts₂, appendTimes n₁ times₁ times₂,
    hpo₁.append hpo₂ (hn₁.trans h0₂.symm), ?_, ?_⟩
  · simp [h0₁]
  · rw [appendPts_add_of_pos n₁ pts₁ pts₂ hpo₂.one_le, hn₂]

/-- Chain reachability is monotone in the ambient subset $K$. -/
theorem ChainReachable.mono {φ : ℝ → X → X} {K K' : Set X} (hK : K ⊆ K') {x y : X}
    (h : ChainReachable φ K x y) : ChainReachable φ K' x y := by
  intro ε hε T hT
  obtain ⟨n, pts, times, hpo, h0, hn⟩ := h ε hε T hT
  exact ⟨n, pts, times, hpo.mono hK le_rfl le_rfl, h0, hn⟩

/-- Arbitrarily late hits `φ t x = y` inside $K$ yield chain reachability
`ChainReachable φ K x y`. -/
theorem ChainReachable.of_forall_exists_ge_apply {φ : ℝ → X → X} {K : Set X} {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) (hret : ∀ T > 0, ∃ t ≥ T, φ t x = y) :
    ChainReachable φ K x y := by
  intro ε hε T hT
  obtain ⟨t, ht, htx⟩ := hret T hT
  refine ⟨1, fun i ↦ if i = 0 then x else φ t x, fun _ ↦ t,
    isPseudoOrbit_single_step hε ht hx (htx.symm ▸ hy), rfl, ?_⟩
  simp [htx]

/-- A subset $K \subseteq X$ is chain transitive under $\varphi$ if every pair of points in $K$ is
mutually chain reachable within $K$. -/
def IsChainTransitive (φ : ℝ → X → X) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ChainReachable φ K x y

/-- Definitional equality for `Flow.IsChainTransitive`. -/
lemma isChainTransitive_def (φ : ℝ → X → X) (K : Set X) :
    IsChainTransitive φ K = (∀ x ∈ K, ∀ y ∈ K, ChainReachable φ K x y) := rfl

/-- Characterization of `Flow.IsChainTransitive`. -/
lemma isChainTransitive_iff {φ : ℝ → X → X} {K : Set X} :
    IsChainTransitive φ K ↔ ∀ x ∈ K, ∀ y ∈ K, ChainReachable φ K x y := Iff.rfl

/-- The empty set is vacuously chain transitive. -/
theorem isChainTransitive_empty (φ : ℝ → X → X) : IsChainTransitive φ (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- Any fixed-point singleton $\{p\}$ is chain transitive. -/
theorem isChainTransitive_singleton {φ : ℝ → X → X} {p : X} (hp : ∀ t > 0, φ t p = p) :
    IsChainTransitive φ {p} := by
  intro x hx y hy
  rcases mem_singleton_iff.mp hx with rfl
  rcases mem_singleton_iff.mp hy with rfl
  exact ChainReachable.of_forall_exists_ge_apply (mem_singleton _) (mem_singleton _)
    fun T hT ↦ ⟨T, le_rfl, hp T hT⟩

/-- Every periodic orbit of a continuous $\mathbb{R}$-flow is chain transitive. -/
theorem isChainTransitive_orbit_of_isPeriodic (φ : Flow ℝ X) {p : X} {P : ℝ}
    (hP : 0 < P) (hp : φ P p = p) :
    IsChainTransitive φ (orbit φ p) := by
  intro x hx y hy
  have hox : ∃ a : ℝ, φ a p = x := (mem_orbit_iff (ϕ := φ)).mp hx
  have hoy : ∃ b : ℝ, φ b p = y := (mem_orbit_iff (ϕ := φ)).mp hy
  obtain ⟨a, rfl⟩ := hox
  obtain ⟨b, rfl⟩ := hoy
  refine ChainReachable.of_forall_exists_ge_apply hx hy fun T _ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge ((T - (b - a)) / P)
  have ht : T ≤ b - a + (k : ℝ) * P := by
    have := (div_le_iff₀ hP).mp hk
    linarith
  have hper : ∀ m : ℕ, φ ((m : ℝ) * P) p = p := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, φ.map_add, ih, hp]
  refine ⟨b - a + (k : ℝ) * P, ht, ?_⟩
  calc
    φ (b - a + (k : ℝ) * P) (φ a p)
      = φ (b + (k : ℝ) * P) p := by rw [← φ.map_add]; congr 1; ring
    _ = φ b (φ ((k : ℝ) * P) p) := φ.map_add b ((k : ℝ) * P) p
    _ = φ b p := by rw [hper k]

/-- Uniformly continuous semiconjugacies preserve chain transitivity. -/
theorem IsChainTransitive.image_of_uniformContinuous {Y : Type*} [MetricSpace Y]
    {φ : ℝ → X → X} {ψ : ℝ → Y → Y} {K : Set X} {h : X → Y}
    (hK : IsChainTransitive φ K)
    (hunif : UniformContinuous h)
    (hconj : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x ∈ K, h (φ t x) = ψ t (h x)) :
    IsChainTransitive ψ (h '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ε hε T hT
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  obtain ⟨n, pts, times, hpo, h0, hn⟩ := hK x hx y hy δ hδ T hT
  refine ⟨n, fun i ↦ h (pts i), times, ⟨hpo.one_le, fun i hi ↦ mem_image_of_mem h (hpo.mem hi),
    fun i hi ↦ ⟨hpo.le_time hi, ?_⟩⟩, by simp [h0], by simp [hn]⟩
  have ht_pos : 0 < times i := hT.trans_le (hpo.le_time hi)
  rw [← hconj ht_pos (pts i) (hpo.mem hi.le)]
  exact hδ_unif (hpo.dist_lt hi)

end ChainTransitivityDefs

/-! ### Chain transitivity of $\omega$-limit sets -/

section OmegaLimit

variable {X : Type*} [MetricSpace X]

/-- If the forward orbit of $x$ under $\varphi$ lies in a compact set $C$, then
$\omega_\varphi(x) = \mathrm{omegaLimit}\ \mathrm{atTop}\ \varphi\ \{x\}$ is contained in $C$. -/
theorem omegaLimit_atTop_subset {φ : ℝ → X → X} {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C) :
    omegaLimit atTop φ {x} ⊆ C := by
  refine (omegaLimit_subset_closure_image2 atTop φ {x} (Ici_mem_atTop 0)).trans ?_
  refine closure_minimal ?_ hC.isClosed
  rintro _ ⟨t, ht, y, rfl, rfl⟩
  exact hforb t ht

/-- If the forward orbit of $x$ under $\varphi$ lies in a compact set $C$, then
$\omega_\varphi(x)$ is nonempty. -/
theorem nonempty_omegaLimit_atTop {φ : ℝ → X → X} {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C) :
    (omegaLimit atTop φ {x}).Nonempty := by
  refine nonempty_omegaLimit_of_isCompact_absorbing atTop φ {x} hC ?_ (singleton_nonempty x)
  refine ⟨Ici 0, Ici_mem_atTop 0, closure_minimal ?_ hC.isClosed⟩
  rintro _ ⟨t, ht, y, rfl, rfl⟩
  exact hforb t ht

/-- If the forward orbit of $x$ under $\varphi$ lies in a compact set $C$, then
$\omega_\varphi(x)$ is compact. -/
theorem isCompact_omegaLimit_atTop {φ : ℝ → X → X} {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C) :
    IsCompact (omegaLimit atTop φ {x}) :=
  hC.of_isClosed_subset (isClosed_omegaLimit atTop φ {x}) (omegaLimit_atTop_subset hC hforb)

/-- Sequential characterization of $\omega_\varphi(x)$ for a general map
$\varphi : \mathbb{R} \to X \to X$ on a metric space. -/
theorem mem_omegaLimit_atTop_iff_exists_seq {φ : ℝ → X → X} {x y : X} :
    y ∈ omegaLimit atTop φ {x} ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ φ (t n) x) atTop (𝓝 y) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  constructor
  · intro h
    have hstep : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ φ r x ∈ Metric.ball y (1 / ((n : ℝ) + 1)) :=
      fun n ↦ frequently_atTop.mp
        (h (Metric.ball y (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds y (by positivity))) (n : ℝ)
    choose t ht_ge ht_ball using hstep
    refine ⟨t, tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (Metric.mem_ball.mp (ht_ball n)).trans_le (hlt.trans hN.le)
  · rintro ⟨t, ht_top, ht_lim⟩ s hs
    rw [frequently_atTop]
    intro a
    obtain ⟨n, hna, hns⟩ :=
      ((ht_top.eventually (eventually_ge_atTop a)).and (ht_lim.eventually hs)).exists
    exact ⟨t n, hna, hns⟩

/-- Forward invariance of $\omega_\varphi(x)$ for any semiflow continuous on $[0, \infty) \times C$
along a forward orbit in compact $C$. -/
theorem isForwardInvariant_omegaLimit_atTop {φ : ℝ → X → X} {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C)
    (hφ_add : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φ (s + t) y = φ s (φ t y))
    (hφ_cont : ∀ ⦃s : ℝ⦄, 0 ≤ s → ContinuousOn (φ s) C) :
    IsForwardInvariant φ (omegaLimit atTop φ {x}) := by
  intro s hs y hy
  obtain ⟨t, ht_top, ht_lim⟩ := mem_omegaLimit_atTop_iff_exists_seq.mp hy
  have hyC : y ∈ C := omegaLimit_atTop_subset hC hforb hy
  refine mem_omegaLimit_atTop_iff_exists_seq.mpr ⟨fun n ↦ s + t n,
    tendsto_atTop_add_const_left atTop s ht_top, ?_⟩
  have hev : ∀ᶠ n in atTop, φ (s + t n) x = φ s (φ (t n) x) := by
    filter_upwards [ht_top.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    exact hφ_add hs hn x
  have hmem : ∀ᶠ n in atTop, φ (t n) x ∈ C := by
    filter_upwards [ht_top.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
    exact hforb (t n) hn
  have htend : Tendsto (fun n ↦ φ s (φ (t n) x)) atTop (𝓝 (φ s y)) :=
    ((hφ_cont hs y hyC).tendsto).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ht_lim hmem)
  exact htend.congr' (hev.mono fun _ h ↦ h.symm)

private lemma exists_time_forall_exists_dist_lt_omegaLimit {φ : ℝ → X → X} {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ ≥ 0, ∀ t ≥ t₀, ∃ w ∈ omegaLimit atTop φ {x}, dist (φ t x) w < δ := by
  by_contra hneg
  push Not at hneg
  have hseq : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
      ∀ w ∈ omegaLimit atTop φ {x}, δ ≤ dist (φ t x) w := fun n ↦ hneg n (Nat.cast_nonneg n)
  choose t ht_ge ht_dist using hseq
  have hmemC : ∀ n : ℕ, φ (t n) x ∈ C := fun n ↦ hforb (t n) ((Nat.cast_nonneg n).trans (ht_ge n))
  obtain ⟨w₀, _, sub, hsub_mono, hsub_lim⟩ := hC.tendsto_subseq hmemC
  have hw₀ : w₀ ∈ omegaLimit atTop φ {x} :=
    mem_omegaLimit_atTop_iff_exists_seq.mpr
      ⟨t ∘ sub, (tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop).comp hsub_mono.tendsto_atTop,
        hsub_lim⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub_lim δ hδ
  exact not_lt_of_ge (ht_dist (sub N) w₀ hw₀) (hN N le_rfl)

/-- **Conley's $\omega$-limit chain-transitivity theorem**: for any semiflow $\varphi$ continuous on
$[0, \infty) \times C$ where $C$ is compact and contains the forward orbit of $x$, the
$\omega$-limit set $\omega_\varphi(x)$ is chain transitive. -/
theorem omegaLimit_isChainTransitive {φ : ℝ → X → X} {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C)
    (hφ_add : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φ (s + t) y = φ s (φ t y))
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Set.Ici (0 : ℝ) ×ˢ C)) :
    IsChainTransitive φ (omegaLimit atTop φ {x}) := by
  intro y hy z hz ε hε T hT
  have hbox_sub : Set.Icc T (2 * T) ×ˢ C ⊆ Set.Ici (0 : ℝ) ×ˢ C :=
    prod_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT.le)) Subset.rfl
  have hunif : UniformContinuousOn (Function.uncurry φ) (Set.Icc T (2 * T) ×ˢ C) :=
    (isCompact_Icc.prod hC).uniformContinuousOn_of_continuous (hφ_cont.mono hbox_sub)
  obtain ⟨δ', hδ', hδ'_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 3) (by linarith)
  let δ : ℝ := min δ' (ε / 3)
  have hδ : 0 < δ := lt_min hδ' (by linarith)
  obtain ⟨t₀, ht₀, ht₀_att⟩ := exists_time_forall_exists_dist_lt_omegaLimit hC hforb hδ
  obtain ⟨ty, hty_top, hty_lim⟩ := mem_omegaLimit_atTop_iff_exists_seq.mp hy
  have hty_ev : ∀ᶠ k in atTop, t₀ ≤ ty k ∧ dist (φ (ty k) x) y < δ :=
    (hty_top.eventually (eventually_ge_atTop t₀)).and
      (Metric.tendsto_atTop.mp (hty_lim) δ hδ |> fun ⟨K, hK⟩ ↦
        eventually_atTop.mpr ⟨K, hK⟩)
  obtain ⟨N₁, hN₁⟩ := hty_ev.exists
  let t₁ : ℝ := ty N₁
  have ht₁_ge : t₀ ≤ t₁ := hN₁.1
  have ht₁_dist : dist (φ t₁ x) y < δ := hN₁.2
  obtain ⟨tz, htz_top, htz_lim⟩ := mem_omegaLimit_atTop_iff_exists_seq.mp hz
  have htz_ev : ∀ᶠ k in atTop, t₁ + T ≤ tz k ∧ dist (φ (tz k) x) z < δ :=
    (htz_top.eventually (eventually_ge_atTop (t₁ + T))).and
      (Metric.tendsto_atTop.mp htz_lim δ hδ |> fun ⟨K, hK⟩ ↦
        eventually_atTop.mpr ⟨K, hK⟩)
  obtain ⟨N₂, hN₂⟩ := htz_ev.exists
  let t₂ : ℝ := tz N₂
  have ht₂_ge : t₁ + T ≤ t₂ := hN₂.1
  have ht₂_dist : dist (φ t₂ x) z < δ := hN₂.2
  let n : ℕ := Nat.floor ((t₂ - t₁) / T)
  have hdiv_ge : (1 : ℝ) ≤ (t₂ - t₁) / T := (one_le_div hT).mpr (by linarith)
  have hn_pos : 1 ≤ n := Nat.le_floor (by exact_mod_cast hdiv_ge)
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let s : ℝ := (t₂ - t₁) / (n : ℝ)
  have hs_ge : T ≤ s := by
    have hfl : (n : ℝ) ≤ (t₂ - t₁) / T := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hn_cast_pos]
    calc
      T * (n : ℝ) ≤ T * ((t₂ - t₁) / T) := mul_le_mul_of_nonneg_left hfl hT.le
      _ = t₂ - t₁ := mul_div_cancel₀ _ hT.ne'
  have hs_le : s ≤ 2 * T := by
    have hlt : (t₂ - t₁) / T < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnum : t₂ - t₁ < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    rw [div_le_iff₀ hn_cast_pos]
    calc
      t₂ - t₁ ≤ ((n : ℝ) + 1) * T := hnum.le
      _ ≤ 2 * (n : ℝ) * T := mul_le_mul_of_nonneg_right hn1 hT.le
      _ = 2 * T * (n : ℝ) := by ring
  let τ : ℕ → ℝ := fun i ↦ t₁ + (i : ℝ) * s
  have hτ_ge : ∀ i : ℕ, t₀ ≤ τ i := fun i ↦ by
    have hi : 0 ≤ (i : ℝ) * s := mul_nonneg (Nat.cast_nonneg i) (hT.le.trans hs_ge)
    dsimp only [τ]; linarith
  have hmid : ∀ i : ℕ, ∃ w ∈ omegaLimit atTop φ {x}, dist (φ (τ i) x) w < δ :=
    fun i ↦ ht₀_att (τ i) (hτ_ge i)
  choose mid hmid_mem hmid_dist using hmid
  let pts : ℕ → X := fun i ↦ if i = 0 then y else if i = n then z else mid i
  have hpts_mem : ∀ i ≤ n, pts i ∈ omegaLimit atTop φ {x} := fun i _ ↦ by
    dsimp only [pts]
    split_ifs
    · exact hy
    · exact hz
    · exact hmid_mem i
  have hpts_dist : ∀ i ≤ n, dist (φ (τ i) x) (pts i) < δ := fun i _ ↦ by
    dsimp only [pts]
    split_ifs with hi0 hin
    · simp only [τ, hi0, Nat.cast_zero, zero_mul, add_zero]; exact ht₁_dist
    · subst hin
      have hτn : τ n = t₂ := by
        dsimp only [τ, s]
        rw [mul_div_cancel₀ _ hn_cast_pos.ne']
        ring
      rwa [hτn]
    · exact hmid_dist i
  refine ⟨n, pts, fun _ ↦ s, ⟨hn_pos, hpts_mem, fun i hi ↦ ⟨hs_ge, ?_⟩⟩, ?_, ?_⟩
  · have hpts_C : pts i ∈ C := omegaLimit_atTop_subset hC hforb (hpts_mem i hi.le)
    have hτ_nonneg : 0 ≤ τ i := ht₀.trans (hτ_ge i)
    have horb_C : φ (τ i) x ∈ C := hforb (τ i) hτ_nonneg
    have hpair_dist : dist (s, pts i) (s, φ (τ i) x) < δ' := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact (hpts_dist i hi.le).trans_le (min_le_left _ _)
    have hstep_flow : dist (φ s (pts i)) (φ s (φ (τ i) x)) < ε / 3 :=
      hδ'_unif (s, pts i) ⟨⟨hs_ge, hs_le⟩, hpts_C⟩ (s, φ (τ i) x) ⟨⟨hs_ge, hs_le⟩, horb_C⟩
        hpair_dist
    have hτ_step : τ (i + 1) = s + τ i := by
      dsimp only [τ]; push_cast; ring
    have heq : φ s (φ (τ i) x) = φ (τ (i + 1)) x := by
      rw [hτ_step, hφ_add (hT.le.trans hs_ge) hτ_nonneg x]
    have hnext_dist : dist (φ (τ (i + 1)) x) (pts (i + 1)) < ε / 3 :=
      (hpts_dist (i + 1) hi).trans_le (min_le_right _ _)
    calc
      dist (φ s (pts i)) (pts (i + 1))
        ≤ dist (φ s (pts i)) (φ s (φ (τ i) x)) + dist (φ s (φ (τ i) x)) (pts (i + 1)) :=
          dist_triangle _ _ _
      _ = dist (φ s (pts i)) (φ s (φ (τ i) x)) + dist (φ (τ (i + 1)) x) (pts (i + 1)) := by
          rw [heq]
      _ < ε / 3 + ε / 3 := add_lt_add hstep_flow hnext_dist
      _ < ε := by linarith
  · simp [pts]
  · have hn0 : n ≠ 0 := by omega
    simp [pts, hn0]

/-- For a continuous flow `φ : Flow ℝ X`, the $\omega$-limit set `omegaLimit atTop φ s` is
strictly invariant under `φ`. -/
theorem isInvariant_omegaLimit_atTop_flow (φ : Flow ℝ X) (s : Set X) :
    IsInvariant φ (omegaLimit atTop φ s) :=
  isInvariant_omegaLimit atTop φ s fun t ↦ tendsto_atTop_add_const_left atTop t tendsto_id

/-- Specialization of `Flow.omegaLimit_isChainTransitive` to a continuous flow `φ : Flow ℝ X`. -/
theorem omegaLimit_isChainTransitive_flow (φ : Flow ℝ X) {C : Set X} {x : X}
    (hC : IsCompact C) (hforb : ∀ t : ℝ, 0 ≤ t → φ t x ∈ C) :
    IsChainTransitive φ (omegaLimit atTop φ {x}) :=
  omegaLimit_isChainTransitive hC hforb (fun s t _ _ y ↦ φ.map_add s t y)
    φ.cont'.continuousOn

end OmegaLimit

/-! ### Product flows and product chain transitivity -/

section ProductChainTransitivity

lemma prod_def {τ X₁ X₂ : Type*} [TopologicalSpace τ] [TopologicalSpace X₁] [TopologicalSpace X₂]
    [AddZero τ] (φ₁ : Flow τ X₁) (φ₂ : Flow τ X₂) :
    φ₁.prod φ₂ =
      { toFun := fun t p ↦ (φ₁ t p.1, φ₂ t p.2)
        cont' := (φ₁.continuous continuous_fst (continuous_fst.comp continuous_snd)).prodMk
          (φ₂.continuous continuous_fst (continuous_snd.comp continuous_snd))
        map_add' := fun t₁ t₂ p ↦ Prod.ext (φ₁.map_add t₁ t₂ p.1) (φ₂.map_add t₁ t₂ p.2)
        map_zero' := fun p ↦ Prod.ext (φ₁.map_zero_apply p.1) (φ₂.map_zero_apply p.2) } := by
  ext t p <;> simp

@[simp, grind =]
lemma prod_reverse {τ X₁ X₂ : Type*} [TopologicalSpace τ] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [SubtractionCommMonoid τ] [ContinuousNeg τ]
    (φ₁ : Flow τ X₁) (φ₂ : Flow τ X₂) :
    (φ₁.prod φ₂).reverse = φ₁.reverse.prod φ₂.reverse := by
  ext t p <;> simp

variable {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]

private lemma exists_closed_pseudoOrbit_exact_duration
    {φ₁ : ℝ → X₁ → X₁} {K₁ : Set X₁} (hK₁ : IsCompact K₁)
    (hcont₁ : ContinuousOn (Function.uncurry φ₁) (Set.Ici (0 : ℝ) ×ˢ K₁))
    (hct₁ : IsChainTransitive φ₁ K₁) {y₁ : X₁} (hy₁ : y₁ ∈ K₁)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∃ L₀ > 0, ∀ L ≥ L₀, ∃ n pts times,
      IsPseudoOrbit φ₁ K₁ ε T n pts times ∧
        pts 0 = y₁ ∧ pts n = y₁ ∧ ∑ i ∈ Finset.range n, times i = L := by
  obtain ⟨n₀, u, r, hpo₀, hu0, hun⟩ :=
    hct₁ y₁ hy₁ y₁ hy₁ (ε / 2) (by linarith) (2 * T) (by linarith)
  let S₁ : ℝ := ∑ i ∈ Finset.range n₀, r i
  have hS₁_ge : 2 * T ≤ S₁ := by
    have hsplit : S₁ = (∑ i ∈ Finset.range (n₀ - 1), r i) + r (n₀ - 1) := by
      dsimp only [S₁]
      have hpos : 0 < n₀ := hpo₀.one_le
      conv_lhs => rw [← Nat.sub_add_cancel hpos]
      exact Finset.sum_range_succ r (n₀ - 1)
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n₀ - 1), r i :=
      Finset.sum_nonneg fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact (by linarith : 0 ≤ 2 * T).trans (hpo₀.le_time (by omega))
    have hlast : 2 * T ≤ r (n₀ - 1) := hpo₀.le_time (by have := hpo₀.one_le; omega)
    linarith
  have hlast_le : r (n₀ - 1) ≤ S₁ := by
    have hnonneg : ∀ i ∈ Finset.range n₀, 0 ≤ r i := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact (by linarith : 0 ≤ 2 * T).trans (hpo₀.le_time hi)
    exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr (by have := hpo₀.one_le; omega))
  let B : ℝ := 2 * T + S₁
  have hunif : UniformContinuousOn (Function.uncurry φ₁) (Set.Icc (0 : ℝ) B ×ˢ K₁) :=
    (isCompact_Icc.prod hK₁).uniformContinuousOn_of_continuous
      (hcont₁.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  obtain ⟨δ', hδ', hδ'_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by linarith)
  let δ : ℝ := min (δ' / 2) (T / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hjitter : ∀ η ∈ Set.Icc (-δ) δ,
      IsPseudoOrbit φ₁ K₁ ε T n₀ u (fun i ↦ if i = n₀ - 1 then r i + η else r i) := by
    intro η hη
    refine ⟨hpo₀.one_le, fun i hi ↦ hpo₀.mem hi, fun i hi ↦ ?_⟩
    dsimp only
    by_cases hlast : i = n₀ - 1
    · subst hlast
      have htime : T ≤ r (n₀ - 1) + η := by
        have hri : 2 * T ≤ r (n₀ - 1) := hpo₀.le_time hi
        have hη_ge : -(T / 2) ≤ η := (neg_le_neg (min_le_right _ _)).trans hη.1
        linarith
      have hri_box : r (n₀ - 1) ∈ Set.Icc (0 : ℝ) B :=
        ⟨(by linarith : 0 ≤ 2 * T).trans (hpo₀.le_time hi),
          hlast_le.trans (by dsimp only [B]; linarith)⟩
      have hriη_box : r (n₀ - 1) + η ∈ Set.Icc (0 : ℝ) B :=
        ⟨(by linarith : 0 ≤ T).trans htime,
          by have hη_le : η ≤ T / 2 := hη.2.trans (min_le_right _ _)
             dsimp only [B]; linarith⟩
      have hpair_dist : dist (r (n₀ - 1) + η, u (n₀ - 1)) (r (n₀ - 1), u (n₀ - 1)) < δ' := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, add_sub_cancel_left]
        exact (abs_le.mpr hη).trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      have hpert : dist (φ₁ (r (n₀ - 1) + η) (u (n₀ - 1))) (φ₁ (r (n₀ - 1)) (u (n₀ - 1))) < ε / 2 :=
        hδ'_unif (r (n₀ - 1) + η, u (n₀ - 1)) ⟨hriη_box, hpo₀.mem hi.le⟩
          (r (n₀ - 1), u (n₀ - 1)) ⟨hri_box, hpo₀.mem hi.le⟩ hpair_dist
      refine ⟨by simp [htime], ?_⟩
      simp only [↓reduceIte]
      calc
        dist (φ₁ (r (n₀ - 1) + η) (u (n₀ - 1))) (u (n₀ - 1 + 1))
          ≤ dist (φ₁ (r (n₀ - 1) + η) (u (n₀ - 1))) (φ₁ (r (n₀ - 1)) (u (n₀ - 1))) +
              dist (φ₁ (r (n₀ - 1)) (u (n₀ - 1))) (u (n₀ - 1 + 1)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hpert (hpo₀.dist_lt hi)
        _ = ε := add_halves ε
    · simp only [hlast, ↓reduceIte]
      exact ⟨(by linarith : T ≤ 2 * T).trans (hpo₀.le_time hi),
        (hpo₀.dist_lt hi).trans (by linarith)⟩
  obtain ⟨m₀_raw, hm₀_raw⟩ := exists_nat_ge (S₁ / δ)
  let m₀ : ℕ := max 1 m₀_raw
  have hm₀_pos : 1 ≤ m₀ := le_max_left _ _
  have hm₀_mul : S₁ ≤ (m₀ : ℝ) * δ := by
    have : (m₀_raw : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast le_max_right 1 m₀_raw
    exact (div_le_iff₀ hδ).mp (hm₀_raw.trans this)
  have hstep_pos : 0 < S₁ - δ := by
    have : δ ≤ T / 2 := min_le_right _ _
    linarith
  let L₀ : ℝ := (m₀ : ℝ) * (S₁ - δ)
  have hL₀_pos : 0 < L₀ := mul_pos (by exact_mod_cast hm₀_pos) hstep_pos
  refine ⟨L₀, hL₀_pos, fun L hL ↦ ?_⟩
  have hL_nonneg : 0 ≤ L := hL₀_pos.le.trans hL
  let m : ℕ := Nat.floor (L / (S₁ - δ))
  have hm_ge : m₀ ≤ m := Nat.le_floor ((le_div_iff₀ hstep_pos).mpr hL)
  have hm_pos : 1 ≤ m := hm₀_pos.trans hm_ge
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_lower : (m : ℝ) * (S₁ - δ) ≤ L :=
    (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hL_nonneg hstep_pos.le))
  have hm_upper_raw : L < ((m : ℝ) + 1) * (S₁ - δ) :=
    (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
  have hm_mul_δ : S₁ ≤ (m : ℝ) * δ :=
    hm₀_mul.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge) hδ.le)
  have hm_upper : L ≤ (m : ℝ) * (S₁ + δ) := by nlinarith
  let η : ℝ := L / (m : ℝ) - S₁
  have hη_mem : η ∈ Set.Icc (-δ) δ := by
    dsimp only [η]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hm_cast_pos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hm_cast_pos]; linarith
  let rη : ℕ → ℝ := fun i ↦ if i = n₀ - 1 then r i + η else r i
  have hloop := (hjitter η hη_mem).repeat (hun.trans hu0.symm) hm_pos
  have hsum_rη : ∑ i ∈ Finset.range n₀, rη i = S₁ + η := by
    have hpos : 0 < n₀ := hpo₀.one_le
    conv_lhs => rw [← Nat.sub_add_cancel hpos]
    rw [Finset.sum_range_succ]
    have hhead : ∑ i ∈ Finset.range (n₀ - 1), rη i = ∑ i ∈ Finset.range (n₀ - 1), r i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hne : i ≠ n₀ - 1 := by omega
      simp [rη, hne]
    rw [hhead]
    have hlast_eq : rη (n₀ - 1) = r (n₀ - 1) + η := by simp [rη]
    rw [hlast_eq]
    have hS : S₁ = (∑ i ∈ Finset.range (n₀ - 1), r i) + r (n₀ - 1) := by
      dsimp only [S₁]
      conv_lhs => rw [← Nat.sub_add_cancel hpos]
      exact Finset.sum_range_succ r (n₀ - 1)
    linarith
  refine ⟨m * n₀, fun i ↦ u (i % n₀), fun i ↦ rη (i % n₀), hloop, by simp [hu0], ?_, ?_⟩
  · have hmod : (m * n₀) % n₀ = 0 := Nat.mul_mod_left m n₀
    simp [hmod, hu0]
  · rw [sum_range_mul_mod rη, hsum_rη]
    dsimp only [η]
    rw [add_sub_cancel, mul_div_cancel₀ _ hm_cast_pos.ne']

private lemma isPseudoOrbit_prodLift {φ₁ : ℝ → X₁ → X₁} {φ₂ : ℝ → X₂ → X₂}
    {K₁ : Set X₁} {K₂ : Set X₂} {ε T : ℝ} {n : ℕ} {u : ℕ → X₁} {t : ℕ → ℝ}
    {v₀ v₁ : X₂}
    (hT : 0 < T)
    (hφ₂_add : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → 0 ≤ s₂ → ∀ z ∈ K₂, φ₂ (s₁ + s₂) z = φ₂ s₁ (φ₂ s₂ z))
    (hinv₂ : IsForwardInvariant φ₂ K₂)
    (hu : IsPseudoOrbit φ₁ K₁ ε T n u t)
    (hv₀ : v₀ ∈ K₂) (hv₁ : v₁ ∈ K₂)
    (hjump : dist (φ₂ (∑ i ∈ Finset.range n, t i) v₀) v₁ < ε) :
    let P : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, t i
    let pts : ℕ → X₁ × X₂ := fun i ↦ if i < n then (u i, φ₂ (P i) v₀) else (u i, v₁)
    IsPseudoOrbit (fun s p ↦ (φ₁ s p.1, φ₂ s p.2)) (K₁ ×ˢ K₂) ε T n pts t := by
  intro P pts
  have hP_nonneg : ∀ k ≤ n, 0 ≤ P k := fun k hk ↦
    Finset.sum_nonneg fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact hT.le.trans (hu.le_time (hj.trans_le hk))
  have hε : 0 < ε := dist_nonneg.trans_lt (hu.dist_lt hu.one_le)
  refine ⟨hu.one_le, fun i hi ↦ ?_, fun i hi ↦ ⟨hu.le_time hi, ?_⟩⟩
  · dsimp only [pts]
    split_ifs with hin
    · exact ⟨hu.mem hi, hinv₂ (hP_nonneg i hi) hv₀⟩
    · exact ⟨hu.mem hi, hv₁⟩
  · dsimp only [pts]
    simp only [hi, ↓reduceIte, Prod.dist_eq, max_lt_iff]
    refine ⟨by split_ifs <;> exact hu.dist_lt hi, ?_⟩
    have hti : 0 ≤ t i := hT.le.trans (hu.le_time hi)
    have hPi : 0 ≤ P i := hP_nonneg i hi.le
    have hadd : φ₂ (t i) (φ₂ (P i) v₀) = φ₂ (P (i + 1)) v₀ := by
      have hsum : P (i + 1) = t i + P i := by
        dsimp only [P]
        rw [Finset.sum_range_succ, add_comm]
      rw [hsum, hφ₂_add hti hPi v₀ hv₀]
    split_ifs with hi1
    · rw [hadd, dist_self]
      exact hε
    · have hin_eq : i + 1 = n := by omega
      rw [hadd, hin_eq]
      exact hjump

/-- **Product Chain-Transitivity Theorem (Conley; Hirsch--Smith)**: if $K_1 \subseteq X_1$ is
compact and chain transitive for $\varphi_1$ (jointly continuous on $[0, \infty) \times K_1$) and
$K_2 \subseteq X_2$ is forward invariant and chain transitive for semiflow $\varphi_2$, then
$K_1 \times K_2$ is chain transitive for the product system $(t, (x_1, x_2)) \mapsto
(\varphi_1(t, x_1), \varphi_2(t, x_2))$. -/
theorem isChainTransitive_prod
    {φ₁ : ℝ → X₁ → X₁} {φ₂ : ℝ → X₂ → X₂} {K₁ : Set X₁} {K₂ : Set X₂}
    (hK₁ : IsCompact K₁)
    (hcont₁ : ContinuousOn (Function.uncurry φ₁) (Set.Ici (0 : ℝ) ×ˢ K₁))
    (hφ₂_zero : ∀ z ∈ K₂, φ₂ 0 z = z)
    (hφ₂_add : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → 0 ≤ s₂ → ∀ z ∈ K₂, φ₂ (s₁ + s₂) z = φ₂ s₁ (φ₂ s₂ z))
    (hinv₂ : IsForwardInvariant φ₂ K₂)
    (hct₁ : IsChainTransitive φ₁ K₁) (hct₂ : IsChainTransitive φ₂ K₂) :
    IsChainTransitive (fun t p ↦ (φ₁ t p.1, φ₂ t p.2)) (K₁ ×ˢ K₂) := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ε hε T hT
  obtain ⟨L₀, hL₀, hloop⟩ :=
    exists_closed_pseudoOrbit_exact_duration hK₁ hcont₁ hct₁ hy₁ hε hT
  obtain ⟨n_init, u_init, t_init, hpo_init, hu_init0, hu_init_end⟩ :=
    hct₁ x₁ hx₁ y₁ hy₁ ε hε T hT
  let D₀ : ℝ := ∑ i ∈ Finset.range n_init, t_init i
  have hD₀_ge : T ≤ D₀ := by
    have hpos : 0 < n_init := hpo_init.one_le
    have hsplit : D₀ = (∑ i ∈ Finset.range (n_init - 1), t_init i) + t_init (n_init - 1) := by
      dsimp only [D₀]
      conv_lhs => rw [← Nat.sub_add_cancel hpos]
      exact Finset.sum_range_succ t_init (n_init - 1)
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n_init - 1), t_init i :=
      Finset.sum_nonneg fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact hT.le.trans (hpo_init.le_time (by omega))
    have hlast : T ≤ t_init (n_init - 1) := hpo_init.le_time (by have := hpo_init.one_le; omega)
    linarith
  let L₁ : ℝ := D₀ + L₀
  have hxy_exact : ∀ L ≥ L₁, ∃ n pts times,
      IsPseudoOrbit φ₁ K₁ ε T n pts times ∧
        pts 0 = x₁ ∧ pts n = y₁ ∧ ∑ i ∈ Finset.range n, times i = L := by
    intro L hL
    obtain ⟨n_loop, u_loop, t_loop, hpo_loop, hu_loop0, hu_loop_end, hsum_loop⟩ :=
      hloop (L - D₀) (by linarith)
    refine ⟨n_init + n_loop, appendPts n_init u_init u_loop, appendTimes n_init t_init t_loop,
      hpo_init.append hpo_loop (hu_init_end.trans hu_loop0.symm), ?_, ?_, ?_⟩
    · simp [hu_init0]
    · rw [appendPts_add_of_pos n_init u_init u_loop hpo_loop.one_le, hu_loop_end]
    · rw [sum_range_appendTimes, ← show D₀ = ∑ i ∈ Finset.range n_init, t_init i from rfl,
        hsum_loop, add_sub_cancel]
  let T₂ : ℝ := max T (max L₀ L₁)
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT (le_max_left _ _)
  obtain ⟨m, v, s, hpo₂, hv0, hvm⟩ := hct₂ x₂ hx₂ y₂ hy₂ ε hε T₂ hT₂
  have hprefix : ∀ k, 1 ≤ k → k ≤ m → ∃ N pts times,
      IsPseudoOrbit (fun t p ↦ (φ₁ t p.1, φ₂ t p.2)) (K₁ ×ˢ K₂) ε T N pts times ∧
        pts 0 = (x₁, x₂) ∧ pts N = (y₁, v k) := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hs0 : L₁ ≤ s 0 :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (hpo₂.le_time hkm))
        obtain ⟨n₀, u₀, t₀, hpo_u₀, hu₀0, hu₀n, hsum_u₀⟩ := hxy_exact (s 0) hs0
        have hlifted := isPseudoOrbit_prodLift hT hφ₂_add hinv₂ hpo_u₀
          (hpo₂.mem (Nat.zero_le m)) (hpo₂.mem hkm)
          (by rw [hsum_u₀]; exact hpo₂.dist_lt hkm)
        refine ⟨n₀, _, t₀, hlifted, ?_, ?_⟩
        · have h0pos : 0 < n₀ := hpo_u₀.one_le
          simp only [h0pos, ↓reduceIte, Finset.range_zero, Finset.sum_empty]
          rw [hu₀0, hφ₂_zero (v 0) (hpo₂.mem (Nat.zero_le m)), hv0]
        · have hnnot : ¬ n₀ < n₀ := lt_irrefl n₀
          simp only [hnnot, ↓reduceIte, hu₀n]
      · have hk_pos : 1 ≤ k := by omega
        obtain ⟨N_prev, pts_prev, times_prev, hpo_prev, hprev0, hprev_end⟩ :=
          ih hk_pos (Nat.le_of_succ_le hkm)
        have hk_lt : k < m := hkm
        have hsk : L₀ ≤ s k :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (hpo₂.le_time hk_lt))
        obtain ⟨n_k, u_k, t_k, hpo_uk, huk0, hukn, hsum_uk⟩ := hloop (s k) hsk
        have hlifted := isPseudoOrbit_prodLift hT hφ₂_add hinv₂ hpo_uk
          (hpo₂.mem hk_lt.le) (hpo₂.mem hkm)
          (by rw [hsum_uk]; exact hpo₂.dist_lt hk_lt)
        have hjoin : pts_prev N_prev =
            (if 0 < n_k then (u_k 0, φ₂ (∑ i ∈ Finset.range 0, t_k i) (v k))
             else (u_k 0, v (k + 1))) := by
          have hnpos : 0 < n_k := hpo_uk.one_le
          simp only [hnpos, ↓reduceIte, Finset.range_zero, Finset.sum_empty]
          rw [hprev_end, huk0, hφ₂_zero (v k) (hpo₂.mem hk_lt.le)]
        refine ⟨N_prev + n_k, _, _, hpo_prev.append hlifted hjoin, ?_, ?_⟩
        · simp [hprev0]
        · rw [appendPts_add_of_pos N_prev _ _ hpo_uk.one_le]
          simp [hukn]
  obtain ⟨N, pts, times, hpo_prod, h0, hN⟩ := hprefix m hpo₂.one_le le_rfl
  exact ⟨N, pts, times, hpo_prod, h0, hvm ▸ hN⟩

/-- Specialization of `Flow.isChainTransitive_prod` to continuous flows `φ₁ : Flow ℝ X₁` and
`φ₂ : Flow ℝ X₂`. -/
theorem isChainTransitive_prod_flow (φ₁ : Flow ℝ X₁) (φ₂ : Flow ℝ X₂)
    {K₁ : Set X₁} {K₂ : Set X₂}
    (hK₁ : IsCompact K₁) (hinv₂ : IsForwardInvariant φ₂ K₂)
    (hct₁ : IsChainTransitive φ₁ K₁) (hct₂ : IsChainTransitive φ₂ K₂) :
    IsChainTransitive (φ₁.prod φ₂) (K₁ ×ˢ K₂) := by
  have heq : (⇑(φ₁.prod φ₂) : ℝ → X₁ × X₂ → X₁ × X₂) = fun t p ↦ (φ₁ t p.1, φ₂ t p.2) :=
    funext fun t ↦ funext fun p ↦ prod_apply φ₁ φ₂ t p
  rw [heq]
  exact isChainTransitive_prod hK₁ φ₁.cont'.continuousOn (fun z _ ↦ φ₂.map_zero_apply z)
    (fun s₁ s₂ _ _ z _ ↦ φ₂.map_add s₁ s₂ z) hinv₂ hct₁ hct₂

end ProductChainTransitivity

/-! ### Trapping regions and attractor-basin exclusion -/

section TrappingRegions

variable {X : Type*} [MetricSpace X]

/-- **Buffer criterion for trapping regions**: if $K$ is chain transitive under $\varphi$, meets
$U$, and `Metric.ball (φ t z) ε₀ ⊆ U` for all $z \in K \cap U$ and $t \ge T_0$, then
$K \subseteq U$. -/
theorem subset_of_isChainTransitive_of_ball_subset {φ : ℝ → X → X} {K U : Set X}
    {ε₀ T₀ : ℝ} (hε₀ : 0 < ε₀) (hT₀ : 0 < T₀)
    (hK : IsChainTransitive φ K)
    (htrap : ∀ z ∈ K ∩ U, ∀ t ≥ T₀, Metric.ball (φ t z) ε₀ ⊆ U)
    (hne : (K ∩ U).Nonempty) :
    K ⊆ U := by
  obtain ⟨x, hxK, hxU⟩ := hne
  intro y hyK
  obtain ⟨n, pts, times, hpo, h0, hn⟩ := hK x hxK y hyK ε₀ hε₀ T₀ hT₀
  have hmemU : ∀ i ≤ n, pts i ∈ U := fun i hi ↦ by
    induction i with
    | zero => simpa [h0] using hxU
    | succ k ih =>
      have hk_lt : k < n := hi
      have hkU : pts k ∈ U := ih hk_lt.le
      have hk_ball := htrap (pts k) ⟨hpo.mem hk_lt.le, hkU⟩ (times k) (hpo.le_time hk_lt)
      exact hk_ball (Metric.mem_ball'.mpr (hpo.dist_lt hk_lt))
  simpa [hn] using hmemU n le_rfl

private lemma exists_ball_subset_of_isCompact_of_isOpen {C U : Set X}
    (hC : IsCompact C) (hCU : C ⊆ U) (hU : IsOpen U) (hne : C.Nonempty) :
    ∃ ε₀ > 0, ∀ w ∈ C, Metric.ball w ε₀ ⊆ U := by
  classical
  have hrad : ∀ w ∈ C, ∃ r > 0, Metric.ball w (2 * r) ⊆ U := fun w hw ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w (hCU hw)
    exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀] using hball⟩
  choose r hr_pos hr_ball using hrad
  let rad : X → ℝ := fun w ↦ if hw : w ∈ C then r w hw else 1
  have hrad_pos : ∀ w : X, 0 < rad w := fun w ↦ by
    dsimp only [rad]; split_ifs with hw
    · exact hr_pos w hw
    · exact one_pos
  obtain ⟨t, htC, htfin, hsub⟩ :=
    hC.elim_finite_subcover_image (fun w _ ↦ Metric.isOpen_ball) fun w hw ↦
      Set.mem_biUnion hw (Metric.mem_ball_self (hrad_pos w))
  let tf : Finset X := htfin.toFinset
  have htfne : tf.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨w₁, hw₁t, _⟩ := Set.mem_iUnion₂.mp (hsub hw₀)
    exact ⟨w₁, htfin.mem_toFinset.mpr hw₁t⟩
  let ε₀ : ℝ := tf.inf' htfne rad
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff htfne).mpr fun w _ ↦ hrad_pos w
  refine ⟨ε₀, hε₀_pos, fun w hwC z hz ↦ ?_⟩
  obtain ⟨w₁, hw₁t, hw₁ball⟩ := Set.mem_iUnion₂.mp (hsub hwC)
  have hw₁C : w₁ ∈ C := htC hw₁t
  have hε₀_le : ε₀ ≤ r w₁ hw₁C := by
    have hle := Finset.inf'_le rad (htfin.mem_toFinset.mpr hw₁t)
    simpa [rad, hw₁C] using hle
  have hz_ball : dist z w₁ < 2 * r w₁ hw₁C := by
    have hw₁_lt : dist w w₁ < r w₁ hw₁C := by
      simpa [rad, hw₁C] using Metric.mem_ball.mp hw₁ball
    calc
      dist z w₁ ≤ dist z w + dist w w₁ := dist_triangle z w w₁
      _ < ε₀ + r w₁ hw₁C := add_lt_add (Metric.mem_ball.mp hz) hw₁_lt
      _ ≤ r w₁ hw₁C + r w₁ hw₁C := add_le_add hε₀_le le_rfl
      _ = 2 * r w₁ hw₁C := (two_mul _).symm
  exact hr_ball w₁ hw₁C (Metric.mem_ball.mpr hz_ball)

/-- **Trapping-region inclusion**: if $K$ is compact, forward invariant, and chain transitive,
$U$ is an open forward-invariant trapping region ($\varphi_{t_0}(K \cap \overline{U}) \subseteq U$
for some $t_0 > 0$), and $K$ meets $U$, then $K \subseteq U$. -/
theorem subset_of_isChainTransitive_of_trapping {φ : ℝ → X → X} {K U : Set X} {t₀ : ℝ}
    (hK_comp : IsCompact K) (hK_inv : IsForwardInvariant φ K) (hK_ct : IsChainTransitive φ K)
    (hU_open : IsOpen U) (hU_inv : IsForwardInvariant φ U)
    (ht₀ : 0 < t₀) (hcont : Continuous (φ t₀))
    (hφ_add : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → 0 ≤ s₂ → ∀ z ∈ K ∩ U, φ (s₁ + s₂) z = φ s₁ (φ s₂ z))
    (htrap : MapsTo (φ t₀) (K ∩ closure U) U)
    (hne : (K ∩ U).Nonempty) :
    K ⊆ U := by
  let C : Set X := K ∩ closure U
  have hC_comp : IsCompact C := hK_comp.inter_right isClosed_closure
  have hC_ne : C.Nonempty := hne.mono (inter_subset_inter_right K subset_closure)
  obtain ⟨ε₀, hε₀, hball⟩ := exists_ball_subset_of_isCompact_of_isOpen
    (hC_comp.image hcont) (mapsTo_iff_image_subset.mp htrap) hU_open (hC_ne.image _)
  refine subset_of_isChainTransitive_of_ball_subset hε₀ ht₀ hK_ct (fun z hz t ht ↦ ?_) hne
  have hsub : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have hz' : φ (t - t₀) z ∈ C :=
    ⟨hK_inv hsub hz.1, subset_closure (hU_inv hsub hz.2)⟩
  have heq : φ t z = φ t₀ (φ (t - t₀) z) := by
    rw [← hφ_add ht₀.le hsub z hz, add_sub_cancel]
  rw [heq]
  exact hball (φ t₀ (φ (t - t₀) z)) (mem_image_of_mem (φ t₀) hz')

/-- **Attractor-basin exclusion**: if $K$ is compact, forward invariant, and chain transitive,
$U$ is an open forward-invariant trapping region containing $A \subseteq U$, and $K$ meets $U^c$,
then $K$ is disjoint from both $U$ and $A$. -/
theorem disjoint_attractor_of_isChainTransitive {φ : ℝ → X → X} {K U A : Set X} {t₀ : ℝ}
    (hK_comp : IsCompact K) (hK_inv : IsForwardInvariant φ K) (hK_ct : IsChainTransitive φ K)
    (hU_open : IsOpen U) (hU_inv : IsForwardInvariant φ U)
    (ht₀ : 0 < t₀) (hcont : Continuous (φ t₀))
    (hφ_add : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → 0 ≤ s₂ → ∀ z ∈ K ∩ U, φ (s₁ + s₂) z = φ s₁ (φ s₂ z))
    (htrap : MapsTo (φ t₀) (K ∩ closure U) U)
    (hAU : A ⊆ U) (hnot : (K ∩ Uᶜ).Nonempty) :
    Disjoint K U ∧ Disjoint K A := by
  have hdisjU : Disjoint K U := by
    rw [Set.disjoint_left]
    intro x hxK hxU
    have hsub := subset_of_isChainTransitive_of_trapping hK_comp hK_inv hK_ct hU_open hU_inv
      ht₀ hcont hφ_add htrap ⟨x, hxK, hxU⟩
    obtain ⟨y, hyK, hyUc⟩ := hnot
    exact hyUc (hsub hyK)
  exact ⟨hdisjU, hdisjU.mono_right hAU⟩

end TrappingRegions

/-! ### Examples -/

section Witnesses

/-- Unit-speed rotation flow $(t, [x]) \mapsto [t] + [x]$ on `UnitAddCircle`. -/
noncomputable def addCircleRotFlow : Flow ℝ UnitAddCircle where
  toFun (t : ℝ) (y : UnitAddCircle) := (t : UnitAddCircle) + y
  cont' := ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).add continuous_snd
  map_add' t₁ t₂ y := by rw [AddCircle.coe_add, add_assoc]
  map_zero' y := by rw [AddCircle.coe_zero, zero_add]

lemma addCircleRotFlow_def :
    (addCircleRotFlow : ℝ → UnitAddCircle → UnitAddCircle) =
      fun (t : ℝ) (y : UnitAddCircle) ↦ (t : UnitAddCircle) + y := rfl

@[simp, grind =]
lemma addCircleRotFlow_apply (t : ℝ) (y : UnitAddCircle) :
    addCircleRotFlow t y = (t : UnitAddCircle) + y := rfl

/-- Unit-speed shift flow $(t, x) \mapsto t + x$ on $\mathbb{R}$. -/
def realShiftFlow : Flow ℝ ℝ where
  toFun t x := t + x
  cont' := continuous_fst.add continuous_snd
  map_add' t₁ t₂ x := add_assoc t₁ t₂ x
  map_zero' x := zero_add x

lemma realShiftFlow_def :
    (realShiftFlow : ℝ → ℝ → ℝ) = fun t x ↦ t + x := rfl

@[simp, grind =]
lemma realShiftFlow_apply (t x : ℝ) :
    realShiftFlow t x = t + x := rfl

/-- Exponential contraction flow $(t, x) \mapsto e^{-t} x$ on $\mathbb{R}$. -/
noncomputable def expNegFlow : Flow ℝ ℝ where
  toFun t x := Real.exp (-t) * x
  cont' := (Real.continuous_exp.comp continuous_fst.neg).mul continuous_snd
  map_add' t₁ t₂ x := by
    rw [neg_add, Real.exp_add, mul_assoc]
  map_zero' x := by simp

lemma expNegFlow_def :
    (expNegFlow : ℝ → ℝ → ℝ) = fun t x ↦ Real.exp (-t) * x := rfl

@[simp, grind =]
lemma expNegFlow_apply (t x : ℝ) :
    expNegFlow t x = Real.exp (-t) * x := rfl

/-- Under `Flow.id ℝ ℝ`, every singleton `{p}` is chain transitive. -/
theorem isChainTransitive_id_singleton (p : ℝ) :
    IsChainTransitive (Flow.id ℝ ℝ) ({p} : Set ℝ) :=
  isChainTransitive_singleton fun _ _ ↦ rfl

/-- Under `Flow.id ℝ ℝ`, the closed interval `Set.Icc 0 1` is chain transitive. -/
theorem isChainTransitive_id_Icc :
    IsChainTransitive (Flow.id ℝ ℝ) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb ε hε T _
  obtain ⟨n_raw, hn_raw⟩ := exists_nat_gt (|b - a| / ε)
  let n : ℕ := max 1 n_raw
  have hn_pos : 1 ≤ n := le_max_left _ _
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_gt : |b - a| / ε < (n : ℝ) :=
    lt_of_lt_of_le hn_raw (by exact_mod_cast le_max_right 1 n_raw)
  have hstep_lt : |b - a| / (n : ℝ) < ε := (div_lt_iff₀ hn_cast_pos).mpr <|
    by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn_gt
  let pts : ℕ → ℝ :=
    fun i ↦ if i ≤ n then (1 - (i : ℝ) / (n : ℝ)) * a + ((i : ℝ) / (n : ℝ)) * b else b
  refine ⟨n, pts, fun _ ↦ T, ⟨hn_pos, fun i _ ↦ ?_, fun i hi ↦ ⟨le_rfl, ?_⟩⟩, ?_, ?_⟩
  · dsimp only [pts]
    by_cases hin : i ≤ n
    · simp only [hin, ↓reduceIte]
      have hi0 : 0 ≤ (i : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg i) hn_cast_pos.le
      have hi1 : (i : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_cast_pos).mpr (by exact_mod_cast hin)
      constructor
      · nlinarith [ha.1, hb.1]
      · nlinarith [ha.2, hb.2]
    · simp only [hin, ↓reduceIte]
      exact hb
  · have hi0 : i ≤ n := hi.le
    have hi1 : i + 1 ≤ n := hi
    dsimp only [pts]
    simp only [hi0, ↓reduceIte, hi1, Flow.id_apply, id_eq, Real.dist_eq]
    have hdiff : ((1 - (i : ℝ) / (n : ℝ)) * a + ((i : ℝ) / (n : ℝ)) * b) -
        ((1 - ((i + 1 : ℕ) : ℝ) / (n : ℝ)) * a + (((i + 1 : ℕ) : ℝ) / (n : ℝ)) * b) =
        -(b - a) / (n : ℝ) := by
      push_cast; field_simp [hn_cast_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, Nat.abs_cast]
    exact hstep_lt
  · simp [pts]
  · simp [pts, hn_cast_pos.ne']

/-- Under `Flow.id ℝ ℝ`, the discrete pair `{0, 1}` is not chain transitive. -/
theorem not_isChainTransitive_id_pair :
    ¬ IsChainTransitive (Flow.id ℝ ℝ) ({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  obtain ⟨n, pts, _, hpo, h0, hn⟩ :=
    h 0 (mem_insert 0 _) 1 (mem_insert_of_mem 0 rfl) (1 / 2) (by norm_num) 1 one_pos
  have hzero : ∀ i ≤ n, pts i = 0 := fun i hi ↦ by
    induction i with
    | zero => exact h0
    | succ k ih =>
      have hk : k < n := hi
      have hpk : pts k = 0 := ih hk.le
      have hdist : dist (pts k) (pts (k + 1)) < 1 / 2 := by
        simpa using hpo.dist_lt hk
      rw [hpk, Real.dist_eq, zero_sub, abs_neg] at hdist
      rcases hpo.mem hi with hmem0 | hmem1
      · exact hmem0
      · rw [hmem1] at hdist
        norm_num at hdist
  have h1 : (1 : ℝ) = 0 := hn.symm.trans (hzero n le_rfl)
  norm_num at h1

/-- Positive `[Nontrivial]` witness: under `Flow.addCircleRotFlow`, all of `UnitAddCircle` is
chain transitive. -/
theorem isChainTransitive_univ_addCircleRotFlow :
    IsChainTransitive addCircleRotFlow (Set.univ : Set UnitAddCircle) := by
  intro x _ y _
  refine ChainReachable.of_forall_exists_ge_apply (mem_univ x) (mem_univ y) fun T _ ↦ ?_
  obtain ⟨b, _, hb⟩ := AddCircle.eq_coe_Ico (y - x)
  obtain ⟨k, hk⟩ := exists_nat_ge (T - b)
  refine ⟨b + (k : ℝ), by linarith, ?_⟩
  rw [addCircleRotFlow_apply, AddCircle.coe_add]
  have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [hk0, add_zero, hb, sub_add_cancel]

/-- Positive `[Nontrivial]` witness via `Flow.isChainTransitive_prod_flow`: the torus
`UnitAddCircle × UnitAddCircle` is chain transitive under the product rotation flow. -/
theorem isChainTransitive_univ_addCircleProdRotFlow :
    IsChainTransitive (addCircleRotFlow.prod addCircleRotFlow)
      ((Set.univ : Set UnitAddCircle) ×ˢ (Set.univ : Set UnitAddCircle)) :=
  isChainTransitive_prod_flow addCircleRotFlow addCircleRotFlow isCompact_univ
    (fun _ _ _ _ ↦ mem_univ _) isChainTransitive_univ_addCircleRotFlow
    isChainTransitive_univ_addCircleRotFlow

/-- Negative `[Nontrivial]` witness: under `Flow.realShiftFlow`, `Set.univ : Set ℝ` is not chain
transitive. -/
theorem not_isChainTransitive_univ_realShiftFlow :
    ¬ IsChainTransitive realShiftFlow (Set.univ : Set ℝ) := by
  intro h
  obtain ⟨n, pts, times, hpo, h0, hn⟩ :=
    h 1 (mem_univ 1) 0 (mem_univ 0) (1 / 2) (by norm_num) 1 one_pos
  have hmono : ∀ i ≤ n, 1 ≤ pts i := fun i hi ↦ by
    induction i with
    | zero => rw [h0]
    | succ k ih =>
      have hk : k < n := hi
      have hk1 : 1 ≤ pts k := ih hk.le
      have htk : 1 ≤ times k := hpo.le_time hk
      have hdist := hpo.dist_lt hk
      rw [realShiftFlow_apply, Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
  linarith [hmono n le_rfl, hn]

/-- Trapping-region witness for `Flow.expNegFlow`: `Set.Ioo (-1) 1` is forward invariant and
maps `closure (Set.Ioo (-1) 1)` into `Set.Ioo (-1) 1` at time `t₀ = 1`, trapping `{0}`. -/
theorem expNegFlow_trapping_Ioo :
    IsForwardInvariant expNegFlow (Set.Ioo (-1 : ℝ) 1) ∧
      MapsTo (expNegFlow 1) (closure (Set.Ioo (-1 : ℝ) 1)) (Set.Ioo (-1 : ℝ) 1) ∧
      ({(0 : ℝ)} ⊆ Set.Ioo (-1 : ℝ) 1) := by
  have hinv : IsForwardInvariant expNegFlow (Set.Ioo (-1 : ℝ) 1) := fun t ht x hx ↦ by
    have hexp : 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1 :=
      ⟨Real.exp_pos (-t), Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [mem_Ioo] at hx ⊢
    rw [expNegFlow_apply]
    constructor <;> nlinarith
  have htrap : MapsTo (expNegFlow 1) (closure (Set.Ioo (-1 : ℝ) 1)) (Set.Ioo (-1 : ℝ) 1) := by
    intro x hx
    rw [closure_Ioo (by norm_num), mem_Icc] at hx
    rw [mem_Ioo, expNegFlow_apply]
    have hexp1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp0 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    constructor <;> nlinarith
  refine ⟨hinv, htrap, ?_⟩
  exact subset_of_isChainTransitive_of_trapping isCompact_singleton
    (fun _ _ _ hx ↦ by simp [mem_singleton_iff.mp hx])
    (isChainTransitive_singleton fun _ _ ↦ by simp) isOpen_Ioo hinv one_pos
    (expNegFlow.continuous_toFun 1) (fun s₁ s₂ _ _ z _ ↦ expNegFlow.map_add s₁ s₂ z)
    (htrap.mono_left inter_subset_right) ⟨0, mem_singleton 0, by norm_num⟩

/-- Attractor-basin exclusion witness: under `Flow.id ℝ ℝ`, `{2}` meets the complement of the
trapping region `U = Set.Ioo (-1) 1`, so `{2}` is disjoint from both `U` and `{0}`. -/
theorem disjoint_singleton_two_id_Ioo :
    Disjoint ({(2 : ℝ)} : Set ℝ) (Set.Ioo (-1 : ℝ) 1) ∧
      Disjoint ({(2 : ℝ)} : Set ℝ) ({(0 : ℝ)} : Set ℝ) :=
  disjoint_attractor_of_isChainTransitive isCompact_singleton
    (fun _ _ _ hx ↦ hx) (isChainTransitive_id_singleton 2)
    isOpen_Ioo (fun _ _ _ hx ↦ hx) one_pos continuous_id
    (fun _ _ _ _ _ _ ↦ rfl)
    (fun x hx ↦ by
      have hxcl : (2 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := hx.1 ▸ hx.2
      rw [closure_Ioo (by norm_num), mem_Icc] at hxcl
      norm_num at hxcl)
    (by norm_num : ({(0 : ℝ)} : Set ℝ) ⊆ Set.Ioo (-1 : ℝ) 1)
    ⟨2, mem_singleton 2, by norm_num⟩

end Witnesses

end Flow
