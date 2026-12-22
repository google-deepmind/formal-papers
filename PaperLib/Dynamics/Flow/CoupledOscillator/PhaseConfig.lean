module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Phase Configurations, Half-Circle Concentration, and Graph Displacement Matrices

Foundational infrastructure for coupled phase and color oscillators on graphs, covering:
1. **Synchronization and absorbing indicator limits**: vertex-uniform phase configurations
   `PaperLib.Dynamics.IsSynchronized`, restrictions to subsets and subgraphs
   (`PaperLib.Dynamics.restrictPhase`, `PaperLib.Dynamics.subgraphPhase`), eventual
   synchronization of discrete-time trajectories (`PaperLib.Dynamics.IsEventuallySynchronized`),
   synchronization indicator observables (`PaperLib.Dynamics.syncIndicator`,
   `PaperLib.Dynamics.eventuallySyncIndicator`), and pathwise convergence
   `PaperLib.Dynamics.tendsto_syncIndicator_atTop` under absorbing dynamics.
2. **Continuous and discrete open half-circle concentration**: strict open-semicircle arc
   concentration `PaperLib.Dynamics.IsHalfCircleConcentrated` on `AddCircle p` and
   `PaperLib.Dynamics.IsDiscreteHalfCircle` on `ZMod κ`, shift and pullback invariances,
   synchronization implications, and sharp antipodal / $3$-color negative witnesses.
3. **Graph phase-displacement matrices**: modular cyclic distance `PaperLib.Dynamics.cyclicDist`
   on `ZMod κ`, $\mathbb{N}$-valued and `ZMod κ`-valued discrete color displacement matrices
   (`PaperLib.Dynamics.colorDisplacementMatrix`, `PaperLib.Dynamics.colorDisplacementZModMatrix`),
   real circle displacement matrices (`PaperLib.Dynamics.circleDisplacementMatrix`) on
   `AddCircle p`, fractional-part geodesic norm formula
   `PaperLib.Dynamics.norm_sub_addCircle_eq_min`, preconnected-graph zero-displacement
   synchronization characterizations, and disconnected-graph sharpness counterexamples on `Fin 2`.

## Main declarations

- `PaperLib.Dynamics.IsSynchronized`, `PaperLib.Dynamics.restrictPhase`,
  `PaperLib.Dynamics.subgraphPhase`, `PaperLib.Dynamics.IsEventuallySynchronized`,
  `PaperLib.Dynamics.syncIndicator`, `PaperLib.Dynamics.eventuallySyncIndicator`,
  `PaperLib.Dynamics.tendsto_syncIndicator_atTop`
- `PaperLib.Dynamics.IsHalfCircleConcentrated`,
  `PaperLib.Dynamics.not_isHalfCircleConcentrated_antipodal`,
  `PaperLib.Dynamics.IsDiscreteHalfCircle`,
  `PaperLib.Dynamics.not_isDiscreteHalfCircle_id_zmod_three`
- `PaperLib.Dynamics.cyclicDist`, `PaperLib.Dynamics.colorDisplacementMatrix`,
  `PaperLib.Dynamics.colorDisplacementZModMatrix`, `PaperLib.Dynamics.circleDisplacementMatrix`,
  `PaperLib.Dynamics.norm_sub_addCircle_eq_min`,
  `PaperLib.Dynamics.colorDisplacementMatrix_eq_zero_iff_isSynchronized`,
  `PaperLib.Dynamics.colorDisplacementZModMatrix_eq_zero_iff_isSynchronized`,
  `PaperLib.Dynamics.circleDisplacementMatrix_eq_zero_iff_isSynchronized`

## References

* Hardeep Bassi, Richard P. Yim, Joshua Vendrow, Rohith Koduluka, Cherlin Zhu, et al., *Learning
  to predict synchronization of coupled oscillators on randomly generated graphs*,
  arXiv:2012.14048 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Phase configurations, synchronization, and absorbing indicator limits -/

section Sync

variable {V Ω : Type*}

/-- A phase configuration $X : V \to \Omega$ is synchronized if all vertices carry equal phase. -/
@[expose]
def IsSynchronized (X : V → Ω) : Prop :=
  ∀ u v : V, X u = X v

/-- Definitional unfolding of `PaperLib.Dynamics.IsSynchronized`. -/
theorem isSynchronized_def (X : V → Ω) :
    IsSynchronized X ↔ ∀ u v : V, X u = X v :=
  Iff.rfl

/-- Every constant phase configuration is synchronized. -/
@[simp]
theorem isSynchronized_const (c : Ω) : IsSynchronized (fun _ : V ↦ c) :=
  fun _ _ ↦ rfl

/-- On a subsingleton vertex set, every phase configuration is synchronized. -/
theorem isSynchronized_of_subsingleton [Subsingleton V] (X : V → Ω) : IsSynchronized X :=
  fun u v ↦ congrArg X (Subsingleton.elim u v)

/-- Into a subsingleton phase space, every phase configuration is synchronized. -/
theorem isSynchronized_of_subsingleton_codomain [Subsingleton Ω] (X : V → Ω) :
    IsSynchronized X :=
  fun u v ↦ Subsingleton.elim (X u) (X v)

/-- On a nonempty vertex set, a configuration is synchronized if and only if it is constant. -/
theorem isSynchronized_iff_exists_const [Nonempty V] {X : V → Ω} :
    IsSynchronized X ↔ ∃ c : Ω, ∀ v : V, X v = c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ u v ↦ (hc u).trans (hc v).symm⟩
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  exact ⟨X u₀, fun v ↦ h v u₀⟩

/-- Into a nonempty phase space, a configuration is synchronized if and only if it is constant. -/
theorem isSynchronized_iff_exists_const' [Nonempty Ω] {X : V → Ω} :
    IsSynchronized X ↔ ∃ c : Ω, ∀ v : V, X v = c := by
  by_cases hV : Nonempty V
  · exact isSynchronized_iff_exists_const
  · rw [not_nonempty_iff] at hV
    obtain ⟨c₀⟩ := (inferInstance : Nonempty Ω)
    exact ⟨fun _ ↦ ⟨c₀, fun v ↦ hV.elim v⟩, fun _ u ↦ hV.elim u⟩

/-- Precomposing a synchronized phase configuration with any vertex map preserves
synchronization. -/
theorem IsSynchronized.comp {W : Type*} {X : V → Ω} (h : IsSynchronized X) (f : W → V) :
    IsSynchronized (X ∘ f) :=
  fun u v ↦ h (f u) (f v)

/-- Synchronization is invariant under precomposition by a bijection of vertex sets. -/
@[simp]
theorem isSynchronized_comp_equiv_iff {W : Type*} (e : W ≃ V) (X : V → Ω) :
    IsSynchronized (X ∘ e) ↔ IsSynchronized X :=
  ⟨fun h u v ↦ by simpa using h (e.symm u) (e.symm v), fun h ↦ h.comp e⟩

/-- Shifting a synchronized configuration on the right by a constant preserves synchronization. -/
theorem IsSynchronized.add_const [Add Ω] {X : V → Ω} (h : IsSynchronized X) (c : Ω) :
    IsSynchronized (fun v ↦ X v + c) :=
  fun u v ↦ congrArg (· + c) (h u v)

/-- Right-cancellative constant phase shifts preserve synchronization as an equivalence. -/
@[simp]
theorem isSynchronized_add_const_iff [AddRightCancelSemigroup Ω] (X : V → Ω) (c : Ω) :
    IsSynchronized (fun v ↦ X v + c) ↔ IsSynchronized X :=
  ⟨fun h u v ↦ add_right_cancel (h u v), fun h ↦ h.add_const c⟩

/-- Subtracting a constant phase in an additive group preserves synchronization as an
equivalence. -/
@[simp]
theorem isSynchronized_sub_const_iff [AddGroup Ω] (X : V → Ω) (c : Ω) :
    IsSynchronized (fun v ↦ X v - c) ↔ IsSynchronized X := by
  simpa only [sub_eq_add_neg] using isSynchronized_add_const_iff X (-c)

/-- Restriction of a phase configuration $X : V \to \Omega$ to a vertex subset $s \subseteq V$. -/
@[expose]
def restrictPhase (s : Set V) (X : V → Ω) : s → Ω :=
  fun v ↦ X v.val

/-- Definitional unfolding of `PaperLib.Dynamics.restrictPhase`. -/
theorem restrictPhase_def (s : Set V) (X : V → Ω) :
    restrictPhase s X = fun v ↦ X v.val :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.restrictPhase`. -/
@[simp, grind =]
theorem restrictPhase_apply (s : Set V) (X : V → Ω) (v : s) :
    restrictPhase s X v = X v.val :=
  rfl

/-- Restricting a synchronized phase configuration to any vertex subset yields a synchronized
configuration. -/
theorem IsSynchronized.restrictPhase {X : V → Ω} (h : IsSynchronized X) (s : Set V) :
    IsSynchronized (restrictPhase s X) :=
  h.comp Subtype.val

/-- Restriction of a phase configuration $X : V \to \Omega$ to the vertex set of a subgraph $H$
of $G$. -/
@[expose]
def subgraphPhase {G : SimpleGraph V} (H : G.Subgraph) (X : V → Ω) : H.verts → Ω :=
  fun v ↦ X v.val

/-- Definitional unfolding of `PaperLib.Dynamics.subgraphPhase`. -/
theorem subgraphPhase_def {G : SimpleGraph V} (H : G.Subgraph) (X : V → Ω) :
    subgraphPhase H X = fun v ↦ X v.val :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.subgraphPhase`. -/
@[simp, grind =]
theorem subgraphPhase_apply {G : SimpleGraph V} (H : G.Subgraph) (X : V → Ω) (v : H.verts) :
    subgraphPhase H X v = X v.val :=
  rfl

/-- Restricting a synchronized phase configuration to the vertex set of any subgraph yields a
synchronized configuration. -/
theorem IsSynchronized.subgraphPhase {G : SimpleGraph V} {X : V → Ω}
    (h : IsSynchronized X) (H : G.Subgraph) :
    IsSynchronized (subgraphPhase H X) :=
  h.comp Subtype.val

/-- A discrete-time phase trajectory $X : \mathbb{N} \to V \to \Omega$ is eventually synchronized
if there exists a time $S$ after which every configuration $X_t$ ($t \ge S$) is synchronized. -/
@[expose]
def IsEventuallySynchronized (X : ℕ → V → Ω) : Prop :=
  ∃ S : ℕ, ∀ t ≥ S, IsSynchronized (X t)

/-- Definitional unfolding of `PaperLib.Dynamics.IsEventuallySynchronized`. -/
theorem isEventuallySynchronized_def (X : ℕ → V → Ω) :
    IsEventuallySynchronized X ↔ ∃ S : ℕ, ∀ t ≥ S, IsSynchronized (X t) :=
  Iff.rfl

/-- When synchronization is one-step absorbing, eventual synchronization is equivalent to
synchronization at some finite time $s \in \mathbb{N}$. -/
theorem isEventuallySynchronized_iff_exists_of_absorbing {X : ℕ → V → Ω}
    (habs : ∀ t, IsSynchronized (X t) → IsSynchronized (X (t + 1))) :
    IsEventuallySynchronized X ↔ ∃ s : ℕ, IsSynchronized (X s) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, hS S le_rfl⟩, fun ⟨s, hs⟩ ↦ ⟨s, fun t ht ↦ ?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => exact habs k ih

/-- Real $\{0, 1\}$-valued indicator of instantaneous synchronization for a phase configuration
$X : V \to \Omega$. -/
@[expose]
noncomputable def syncIndicator (X : V → Ω) : ℝ :=
  Set.indicator {Y : V → Ω | IsSynchronized Y} 1 X

/-- Real $\{0, 1\}$-valued indicator of eventual synchronization for a discrete-time phase
trajectory $X : \mathbb{N} \to V \to \Omega$. -/
@[expose]
noncomputable def eventuallySyncIndicator (X : ℕ → V → Ω) : ℝ :=
  Set.indicator {Y : ℕ → V → Ω | IsEventuallySynchronized Y} 1 X

/-- Definitional unfolding of `PaperLib.Dynamics.syncIndicator`. -/
theorem syncIndicator_def (X : V → Ω) :
    syncIndicator X = Set.indicator {Y : V → Ω | IsSynchronized Y} 1 X :=
  rfl

/-- `PaperLib.Dynamics.syncIndicator` equals $1$ if and only if the configuration is
synchronized. -/
@[simp]
theorem syncIndicator_eq_one_iff (X : V → Ω) :
    syncIndicator X = 1 ↔ IsSynchronized X := by
  classical
  rw [syncIndicator, Set.indicator_apply]
  split_ifs with h <;> simpa using h

/-- `PaperLib.Dynamics.syncIndicator` equals $0$ if and only if the configuration is not
synchronized. -/
@[simp]
theorem syncIndicator_eq_zero_iff (X : V → Ω) :
    syncIndicator X = 0 ↔ ¬ IsSynchronized X := by
  classical
  rw [syncIndicator, Set.indicator_apply]
  split_ifs with h <;> simpa using h

/-- `PaperLib.Dynamics.syncIndicator` takes values in $\{0, 1\}$. -/
theorem syncIndicator_mem_zero_one (X : V → Ω) :
    syncIndicator X ∈ ({0, 1} : Set ℝ) := by
  by_cases h : IsSynchronized X
  · exact Or.inr ((syncIndicator_eq_one_iff X).mpr h)
  · exact Or.inl ((syncIndicator_eq_zero_iff X).mpr h)

/-- Definitional unfolding of `PaperLib.Dynamics.eventuallySyncIndicator`. -/
theorem eventuallySyncIndicator_def (X : ℕ → V → Ω) :
    eventuallySyncIndicator X = Set.indicator {Y : ℕ → V → Ω | IsEventuallySynchronized Y} 1 X :=
  rfl

/-- `PaperLib.Dynamics.eventuallySyncIndicator` equals $1$ if and only if the trajectory is
eventually synchronized. -/
@[simp]
theorem eventuallySyncIndicator_eq_one_iff (X : ℕ → V → Ω) :
    eventuallySyncIndicator X = 1 ↔ IsEventuallySynchronized X := by
  classical
  rw [eventuallySyncIndicator, Set.indicator_apply]
  split_ifs with h <;> simpa using h

/-- `PaperLib.Dynamics.eventuallySyncIndicator` equals $0$ if and only if the trajectory is not
eventually synchronized. -/
@[simp]
theorem eventuallySyncIndicator_eq_zero_iff (X : ℕ → V → Ω) :
    eventuallySyncIndicator X = 0 ↔ ¬ IsEventuallySynchronized X := by
  classical
  rw [eventuallySyncIndicator, Set.indicator_apply]
  split_ifs with h <;> simpa using h

/-- `PaperLib.Dynamics.eventuallySyncIndicator` takes values in $\{0, 1\}$. -/
theorem eventuallySyncIndicator_mem_zero_one (X : ℕ → V → Ω) :
    eventuallySyncIndicator X ∈ ({0, 1} : Set ℝ) := by
  by_cases h : IsEventuallySynchronized X
  · exact Or.inr ((eventuallySyncIndicator_eq_one_iff X).mpr h)
  · exact Or.inl ((eventuallySyncIndicator_eq_zero_iff X).mpr h)

/-- Under one-step absorbing synchronization, the time-$T$ synchronization indicator converges as
$T \to \infty$ to the eventual-synchronization indicator. -/
theorem tendsto_syncIndicator_atTop {X : ℕ → V → Ω}
    (habs : ∀ t, IsSynchronized (X t) → IsSynchronized (X (t + 1))) :
    Filter.Tendsto (fun T ↦ syncIndicator (X T)) Filter.atTop
      (nhds (eventuallySyncIndicator X)) := by
  by_cases h : IsEventuallySynchronized X
  · rw [(eventuallySyncIndicator_eq_one_iff X).mpr h]
    obtain ⟨S, hS⟩ := h
    exact tendsto_atTop_of_eventually_const fun T hT ↦
      (syncIndicator_eq_one_iff (X T)).mpr (hS T hT)
  · rw [(eventuallySyncIndicator_eq_zero_iff X).mpr h]
    have hnone : ∀ T : ℕ, ¬ IsSynchronized (X T) := by
      intro T hT
      exact h ((isEventuallySynchronized_iff_exists_of_absorbing habs).mpr ⟨T, hT⟩)
    have hzero : (fun T ↦ syncIndicator (X T)) = fun _ ↦ (0 : ℝ) :=
      funext fun T ↦ (syncIndicator_eq_zero_iff (X T)).mpr (hnone T)
    rw [hzero]
    exact tendsto_const_nhds

end Sync

/-! ### Continuous and discrete open half-circle concentration -/

section HalfCircle

/-- A circle phase configuration $X : V \to \mathrm{AddCircle}(p)$ is concentrated in an open
half-circle if all phases lift to a closed real interval $[a, b]$ of length $0 \le b - a < p / 2$.
-/
@[expose]
def IsHalfCircleConcentrated {V : Type*} (p : ℝ) (X : V → AddCircle p) : Prop :=
  ∃ a b : ℝ, 0 ≤ b - a ∧ b - a < p / 2 ∧
    ∀ v : V, ∃ θ ∈ Set.Icc a b, (θ : AddCircle p) = X v

/-- Definitional unfolding of `PaperLib.Dynamics.IsHalfCircleConcentrated`. -/
theorem isHalfCircleConcentrated_def {V : Type*} (p : ℝ) (X : V → AddCircle p) :
    IsHalfCircleConcentrated p X ↔
      ∃ a b : ℝ, 0 ≤ b - a ∧ b - a < p / 2 ∧
        ∀ v : V, ∃ θ ∈ Set.Icc a b, (θ : AddCircle p) = X v :=
  Iff.rfl

/-- Every synchronized configuration on `AddCircle p` ($p > 0$) is concentrated in an open
half-circle. -/
theorem IsSynchronized.isHalfCircleConcentrated {V : Type*} {p : ℝ} (hp : 0 < p)
    {X : V → AddCircle p} (h : IsSynchronized X) :
    IsHalfCircleConcentrated p X := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    obtain ⟨θ₀, hθ₀⟩ := Quotient.exists_rep (X v₀)
    refine ⟨θ₀, θ₀, sub_self θ₀ ▸ le_rfl, by linarith, fun v ↦ ⟨θ₀, ⟨le_rfl, le_rfl⟩, ?_⟩⟩
    exact hθ₀.trans (h v₀ v)
  · rw [not_nonempty_iff] at hV
    exact ⟨0, 0, by norm_num, by linarith, fun v ↦ hV.elim v⟩

/-- Shifting a circle phase configuration by a constant rotation preserves open half-circle
concentration. -/
theorem IsHalfCircleConcentrated.add_const {V : Type*} {p : ℝ} {X : V → AddCircle p}
    (h : IsHalfCircleConcentrated p X) (c : AddCircle p) :
    IsHalfCircleConcentrated p (fun v ↦ X v + c) := by
  obtain ⟨a, b, h0, hp, hX⟩ := h
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
  refine ⟨a + γ, b + γ, by linarith, by linarith, fun v ↦ ?_⟩
  obtain ⟨θ, ⟨ha, hb⟩, hθ⟩ := hX v
  refine ⟨θ + γ, ⟨by linarith, by linarith⟩, ?_⟩
  rw [AddCircle.coe_add, hθ]

/-- Open half-circle concentration on `AddCircle p` is invariant under constant phase shifts. -/
@[simp]
theorem isHalfCircleConcentrated_add_const_iff {V : Type*} {p : ℝ}
    (X : V → AddCircle p) (c : AddCircle p) :
    IsHalfCircleConcentrated p (fun v ↦ X v + c) ↔ IsHalfCircleConcentrated p X :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Open half-circle concentration is preserved under precomposition by any vertex map. -/
theorem IsHalfCircleConcentrated.comp {V W : Type*} {p : ℝ} {X : V → AddCircle p}
    (h : IsHalfCircleConcentrated p X) (f : W → V) :
    IsHalfCircleConcentrated p (X ∘ f) := by
  obtain ⟨a, b, h0, hp, hX⟩ := h
  exact ⟨a, b, h0, hp, fun w ↦ hX (f w)⟩

/-- Restricting an open-half-circle concentrated configuration to a vertex subset preserves open
half-circle concentration. -/
theorem IsHalfCircleConcentrated.restrictPhase {V : Type*} {p : ℝ} {X : V → AddCircle p}
    (h : IsHalfCircleConcentrated p X) (s : Set V) :
    IsHalfCircleConcentrated p (restrictPhase s X) :=
  h.comp Subtype.val

/-- Restricting an open-half-circle concentrated configuration to a subgraph preserves open
half-circle concentration. -/
theorem IsHalfCircleConcentrated.subgraphPhase {V : Type*} {p : ℝ} {G : SimpleGraph V}
    {X : V → AddCircle p} (h : IsHalfCircleConcentrated p X) (H : G.Subgraph) :
    IsHalfCircleConcentrated p (subgraphPhase H X) :=
  h.comp Subtype.val

/-- An antipodal two-oscillator configuration $[0, p/2]$ on `AddCircle p` ($p > 0$) is not
concentrated in any open half-circle. -/
theorem not_isHalfCircleConcentrated_antipodal {p : ℝ} (hp : 0 < p) :
    ¬ IsHalfCircleConcentrated p ![0, ((p / 2 : ℝ) : AddCircle p)] := by
  rintro ⟨a, b, _, hbap, hX⟩
  obtain ⟨θ₀, ⟨ha₀, h₀b⟩, hθ₀⟩ := hX 0
  obtain ⟨θ₁, ⟨ha₁, h₁b⟩, hθ₁⟩ := hX 1
  have habs : |θ₁ - θ₀| < p / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hle : |θ₁ - θ₀| ≤ |p| / 2 := by
    rw [abs_of_pos hp]
    exact habs.le
  have hnorm : ‖((θ₁ - θ₀ : ℝ) : AddCircle p)‖ = |θ₁ - θ₀| :=
    (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr hle
  have hcoe : ((θ₁ - θ₀ : ℝ) : AddCircle p) = ((p / 2 : ℝ) : AddCircle p) := by
    rw [AddCircle.coe_sub, hθ₀, hθ₁]
    simp
  rw [hcoe, AddCircle.norm_half_period_eq, abs_of_pos hp] at hnorm
  linarith

/-- A discrete $\kappa$-color configuration $X : V \to \mathrm{ZMod}(\kappa)$ lies in a discrete
open half-circle if there exist a base color $a$ and an integer arc length $d$ with $2d < \kappa$
such that every vertex color has the form $a + k$ for some $0 \le k \le d$. -/
@[expose]
def IsDiscreteHalfCircle {V : Type*} {κ : ℕ} (X : V → ZMod κ) : Prop :=
  ∃ (a : ZMod κ) (d : ℕ), 2 * d < κ ∧ ∀ v : V, ∃ k ≤ d, X v = a + (k : ZMod κ)

/-- Definitional unfolding of `PaperLib.Dynamics.IsDiscreteHalfCircle`. -/
theorem isDiscreteHalfCircle_def {V : Type*} {κ : ℕ} (X : V → ZMod κ) :
    IsDiscreteHalfCircle X ↔
      ∃ (a : ZMod κ) (d : ℕ), 2 * d < κ ∧ ∀ v : V, ∃ k ≤ d, X v = a + (k : ZMod κ) :=
  Iff.rfl

/-- For $\kappa > 0$, the strict discrete half-circle condition $2d < \kappa$ is equivalent to
$d \le (\kappa - 1) / 2$. -/
theorem isDiscreteHalfCircle_iff_le_pred_div {V : Type*} {κ : ℕ} (hκ : 0 < κ)
    (X : V → ZMod κ) :
    IsDiscreteHalfCircle X ↔
      ∃ (a : ZMod κ) (d : ℕ), d ≤ (κ - 1) / 2 ∧ ∀ v : V, ∃ k ≤ d, X v = a + (k : ZMod κ) := by
  refine exists_congr fun a ↦ exists_congr fun d ↦ and_congr_left fun _ ↦ ?_
  omega

/-- Every synchronized configuration in `ZMod κ` ($\kappa > 0$) lies in a discrete open
half-circle of length $d = 0$. -/
theorem IsSynchronized.isDiscreteHalfCircle {V : Type*} {κ : ℕ} (hκ : 0 < κ)
    {X : V → ZMod κ} (h : IsSynchronized X) :
    IsDiscreteHalfCircle X := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    refine ⟨X v₀, 0, by omega, fun v ↦ ⟨0, le_rfl, ?_⟩⟩
    simpa using h v v₀
  · rw [not_nonempty_iff] at hV
    exact ⟨0, 0, by omega, fun v ↦ hV.elim v⟩

/-- If every vertex color lies among $m$ consecutive colors $a, a + 1, \dots, a + (m - 1)$ with
$0 < m$ and $2m < \kappa$, then the configuration lies in a discrete open half-circle. -/
theorem isDiscreteHalfCircle_of_lt_half_consecutive {V : Type*} {κ m : ℕ}
    (hm : 0 < m) (h2m : 2 * m < κ) (a : ZMod κ) {X : V → ZMod κ}
    (hX : ∀ v, ∃ k < m, X v = a + (k : ZMod κ)) :
    IsDiscreteHalfCircle X := by
  refine ⟨a, m - 1, by omega, fun v ↦ ?_⟩
  obtain ⟨k, hkm, hv⟩ := hX v
  exact ⟨k, Nat.lt_iff_le_pred hm |>.mp hkm, hv⟩

/-- Shifting a $\kappa$-color configuration by a constant color preserves the discrete open
half-circle property. -/
theorem IsDiscreteHalfCircle.add_const {V : Type*} {κ : ℕ} {X : V → ZMod κ}
    (h : IsDiscreteHalfCircle X) (c : ZMod κ) :
    IsDiscreteHalfCircle (fun v ↦ X v + c) := by
  obtain ⟨a, d, hd, hX⟩ := h
  refine ⟨a + c, d, hd, fun v ↦ ?_⟩
  obtain ⟨k, hk, hv⟩ := hX v
  refine ⟨k, hk, ?_⟩
  dsimp only
  rw [hv]
  ring

/-- Discrete open half-circle concentration is invariant under adding a constant color. -/
@[simp]
theorem isDiscreteHalfCircle_add_const_iff {V : Type*} {κ : ℕ}
    (X : V → ZMod κ) (c : ZMod κ) :
    IsDiscreteHalfCircle (fun v ↦ X v + c) ↔ IsDiscreteHalfCircle X :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Discrete open half-circle concentration is invariant under subtracting a constant color. -/
@[simp]
theorem isDiscreteHalfCircle_sub_const_iff {V : Type*} {κ : ℕ}
    (X : V → ZMod κ) (c : ZMod κ) :
    IsDiscreteHalfCircle (fun v ↦ X v - c) ↔ IsDiscreteHalfCircle X := by
  simpa only [sub_eq_add_neg] using isDiscreteHalfCircle_add_const_iff X (-c)

/-- Discrete open half-circle concentration is preserved under precomposition by any vertex map. -/
theorem IsDiscreteHalfCircle.comp {V W : Type*} {κ : ℕ} {X : V → ZMod κ}
    (h : IsDiscreteHalfCircle X) (f : W → V) :
    IsDiscreteHalfCircle (X ∘ f) := by
  obtain ⟨a, d, hd, hX⟩ := h
  exact ⟨a, d, hd, fun w ↦ hX (f w)⟩

/-- Restricting a discrete-half-circle configuration to a vertex subset preserves the discrete open
half-circle property. -/
theorem IsDiscreteHalfCircle.restrictPhase {V : Type*} {κ : ℕ} {X : V → ZMod κ}
    (h : IsDiscreteHalfCircle X) (s : Set V) :
    IsDiscreteHalfCircle (restrictPhase s X) :=
  h.comp Subtype.val

/-- Restricting a discrete-half-circle configuration to a subgraph preserves the discrete open
half-circle property. -/
theorem IsDiscreteHalfCircle.subgraphPhase {V : Type*} {κ : ℕ} {G : SimpleGraph V}
    {X : V → ZMod κ} (h : IsDiscreteHalfCircle X) (H : G.Subgraph) :
    IsDiscreteHalfCircle (subgraphPhase H X) :=
  h.comp Subtype.val

/-- Surjective $3$-coloring $\mathrm{id} : \mathrm{ZMod}(3) \to \mathrm{ZMod}(3)$ is not contained
in any discrete open half-circle (since $2d < 3$ forces $d \le 1$, covering at most $2$ colors). -/
theorem not_isDiscreteHalfCircle_id_zmod_three :
    ¬ IsDiscreteHalfCircle (id : ZMod 3 → ZMod 3) := by
  rintro ⟨a, d, hd, hX⟩
  obtain ⟨k, hk, hk_eq⟩ := hX (a + 2)
  have h2 : (2 : ZMod 3) = (k : ZMod 3) := add_left_cancel hk_eq
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)

end HalfCircle

/-! ### Graph phase-displacement matrices and synchronization -/

section Displacement

/-- Symmetric cyclic distance $\min((x - y).\mathrm{val},\, (y - x).\mathrm{val})$ on
`ZMod κ`. -/
@[expose]
def cyclicDist {κ : ℕ} (x y : ZMod κ) : ℕ :=
  min (x - y).val (y - x).val

/-- Definitional unfolding of `PaperLib.Dynamics.cyclicDist`. -/
theorem cyclicDist_def {κ : ℕ} (x y : ZMod κ) :
    cyclicDist x y = min (x - y).val (y - x).val :=
  rfl

/-- The cyclic distance from any color to itself vanishes. -/
@[simp, grind =]
theorem cyclicDist_self {κ : ℕ} (x : ZMod κ) : cyclicDist x x = 0 := by
  simp [cyclicDist]

/-- `PaperLib.Dynamics.cyclicDist` is symmetric. -/
theorem cyclicDist_comm {κ : ℕ} (x y : ZMod κ) : cyclicDist x y = cyclicDist y x :=
  min_comm _ _

/-- `PaperLib.Dynamics.cyclicDist` vanishes if and only if the two colors coincide. -/
@[simp, grind =]
theorem cyclicDist_eq_zero_iff {κ : ℕ} (x y : ZMod κ) :
    cyclicDist x y = 0 ↔ x = y := by
  rw [cyclicDist_def, Nat.min_eq_zero_iff, ZMod.val_eq_zero, ZMod.val_eq_zero,
    sub_eq_zero, sub_eq_zero, @eq_comm _ y x, or_self]

/-- For $\kappa > 0$, twice the cyclic distance on `ZMod κ` never exceeds $\kappa$. -/
theorem two_mul_cyclicDist_le {κ : ℕ} (hκ : 0 < κ) (x y : ZMod κ) :
    2 * cyclicDist x y ≤ κ := by
  have : NeZero κ := ⟨hκ.ne'⟩
  have hneg : (y - x).val = if x - y = 0 then 0 else κ - (x - y).val := by
    rw [← neg_sub x y, ZMod.neg_val]
  rw [cyclicDist_def, hneg]
  split_ifs with h
  · rw [h, ZMod.val_zero]
    omega
  · have hlt : (x - y).val < κ := ZMod.val_lt (x - y)
    omega

/-- For $\kappa \ge 2$, the cyclic distance on `ZMod κ` is strictly less than $\kappa$. -/
theorem cyclicDist_lt_of_two_le {κ : ℕ} (hκ : 2 ≤ κ) (x y : ZMod κ) :
    cyclicDist x y < κ := by
  have hle := two_mul_cyclicDist_le (by omega : 0 < κ) x y
  omega

/-- `PaperLib.Dynamics.cyclicDist` is invariant under adding a constant color on the right. -/
@[simp]
theorem cyclicDist_add_right {κ : ℕ} (x y c : ZMod κ) :
    cyclicDist (x + c) (y + c) = cyclicDist x y := by
  simp only [cyclicDist, add_sub_add_right_eq_sub]

/-- `PaperLib.Dynamics.cyclicDist` is invariant under subtracting a constant color on the right.
-/
@[simp]
theorem cyclicDist_sub_right {κ : ℕ} (x y c : ZMod κ) :
    cyclicDist (x - c) (y - c) = cyclicDist x y := by
  simp only [cyclicDist, sub_sub_sub_cancel_right]

private lemma isSynchronized_of_adj_eq {V Ω : Type*} {G : SimpleGraph V} (hG : G.Preconnected)
    {X : V → Ω} (hadj : ∀ u v, G.Adj u v → X u = X v) : IsSynchronized X := by
  intro u v
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-- Natural-number edge color-displacement matrix of $X : V \to \mathrm{ZMod}(\kappa)$ on a simple
graph $G$, recording `cyclicDist (X i) (X j)` on edges and $0$ on non-edges. -/
@[expose]
def colorDisplacementMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℕ}
    (X : V → ZMod κ) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ if G.Adj i j then cyclicDist (X i) (X j) else 0

/-- Modular `ZMod κ`-valued edge color-displacement matrix of $X : V \to \mathrm{ZMod}(\kappa)$ on
a simple graph $G$, casting `cyclicDist (X i) (X j)` into `ZMod κ` on edges and $0$ on non-edges. -/
@[expose]
def colorDisplacementZModMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℕ}
    (X : V → ZMod κ) : Matrix V V (ZMod κ) :=
  Matrix.of fun i j ↦ if G.Adj i j then (cyclicDist (X i) (X j) : ZMod κ) else 0

/-- Definitional unfolding of `PaperLib.Dynamics.colorDisplacementMatrix`. -/
theorem colorDisplacementMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) :
    colorDisplacementMatrix G X =
      Matrix.of fun i j ↦ if G.Adj i j then cyclicDist (X i) (X j) else 0 :=
  rfl

/-- Definitional unfolding of `PaperLib.Dynamics.colorDisplacementZModMatrix`. -/
theorem colorDisplacementZModMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) :
    colorDisplacementZModMatrix G X =
      Matrix.of fun i j ↦ if G.Adj i j then (cyclicDist (X i) (X j) : ZMod κ) else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.colorDisplacementMatrix`. -/
@[simp, grind =]
theorem colorDisplacementMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) (i j : V) :
    colorDisplacementMatrix G X i j = if G.Adj i j then cyclicDist (X i) (X j) else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.colorDisplacementZModMatrix`. -/
@[simp, grind =]
theorem colorDisplacementZModMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) (i j : V) :
    colorDisplacementZModMatrix G X i j =
      if G.Adj i j then (cyclicDist (X i) (X j) : ZMod κ) else 0 :=
  rfl

/-- Diagonal of `PaperLib.Dynamics.colorDisplacementMatrix` vanishes on any simple graph. -/
@[simp]
theorem colorDisplacementMatrix_diag {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) :
    (colorDisplacementMatrix G X).diag = 0 := by
  ext i
  simp

/-- Diagonal of `PaperLib.Dynamics.colorDisplacementZModMatrix` vanishes on any simple graph. -/
@[simp]
theorem colorDisplacementZModMatrix_diag {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) :
    (colorDisplacementZModMatrix G X).diag = 0 := by
  ext i
  simp

/-- `PaperLib.Dynamics.colorDisplacementMatrix` is a symmetric matrix. -/
@[simp]
theorem isSymm_colorDisplacementMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) :
    (colorDisplacementMatrix G X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [SimpleGraph.adj_comm, cyclicDist_comm]

/-- `PaperLib.Dynamics.colorDisplacementZModMatrix` is a symmetric matrix. -/
@[simp]
theorem isSymm_colorDisplacementZModMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) :
    (colorDisplacementZModMatrix G X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [SimpleGraph.adj_comm, cyclicDist_comm]

/-- `PaperLib.Dynamics.colorDisplacementMatrix` is invariant under uniform additive color shifts.
-/
@[simp]
theorem colorDisplacementMatrix_add_const {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) (c : ZMod κ) :
    colorDisplacementMatrix G (fun v ↦ X v + c) = colorDisplacementMatrix G X := by
  ext i j
  simp

/-- `PaperLib.Dynamics.colorDisplacementMatrix` is invariant under uniform subtractive color
shifts. -/
@[simp]
theorem colorDisplacementMatrix_sub_const {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) (c : ZMod κ) :
    colorDisplacementMatrix G (fun v ↦ X v - c) = colorDisplacementMatrix G X := by
  ext i j
  simp

/-- Reindexing `PaperLib.Dynamics.colorDisplacementMatrix` along a vertex equivalence
$e : W \simeq V$ equals the displacement matrix of $X \circ e$ on the pullback graph
$G.\mathrm{comap}(e)$. -/
theorem colorDisplacementMatrix_submatrix_equiv {V W : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (X : V → ZMod κ) (e : W ≃ V) :
    (colorDisplacementMatrix G X).submatrix e e =
      colorDisplacementMatrix (G.comap e) (X ∘ e) :=
  rfl

/-- `PaperLib.Dynamics.colorDisplacementZModMatrix` is invariant under uniform additive color
shifts. -/
@[simp]
theorem colorDisplacementZModMatrix_add_const {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (X : V → ZMod κ) (c : ZMod κ) :
    colorDisplacementZModMatrix G (fun v ↦ X v + c) = colorDisplacementZModMatrix G X := by
  ext i j
  simp

/-- `PaperLib.Dynamics.colorDisplacementZModMatrix` is invariant under uniform subtractive color
shifts. -/
@[simp]
theorem colorDisplacementZModMatrix_sub_const {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (X : V → ZMod κ) (c : ZMod κ) :
    colorDisplacementZModMatrix G (fun v ↦ X v - c) = colorDisplacementZModMatrix G X := by
  ext i j
  simp

/-- Reindexing `PaperLib.Dynamics.colorDisplacementZModMatrix` along a vertex equivalence
$e : W \simeq V$ equals the modular displacement matrix of $X \circ e$ on $G.\mathrm{comap}(e)$.
-/
theorem colorDisplacementZModMatrix_submatrix_equiv {V W : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (X : V → ZMod κ) (e : W ≃ V) :
    (colorDisplacementZModMatrix G X).submatrix e e =
      colorDisplacementZModMatrix (G.comap e) (X ∘ e) :=
  rfl

/-- Entry $(i, j)$ of `PaperLib.Dynamics.colorDisplacementMatrix` is nonzero if and only if $i$
and $j$ are adjacent and have distinct colors. -/
theorem colorDisplacementMatrix_ne_zero_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ : ℕ} (X : V → ZMod κ) (i j : V) :
    colorDisplacementMatrix G X i j ≠ 0 ↔ G.Adj i j ∧ X i ≠ X j := by
  rw [colorDisplacementMatrix_apply]
  split_ifs with hadj
  · simp [hadj]
  · simp [hadj]

/-- Entry $(i, j)$ of `PaperLib.Dynamics.colorDisplacementZModMatrix` is nonzero if and only if
$i$ and $j$ are adjacent and have distinct colors. -/
theorem colorDisplacementZModMatrix_ne_zero_iff {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} (X : V → ZMod κ) (i j : V) :
    colorDisplacementZModMatrix G X i j ≠ 0 ↔ G.Adj i j ∧ X i ≠ X j := by
  rw [colorDisplacementZModMatrix_apply]
  split_ifs with hadj
  · simp only [hadj, true_and, ne_eq]
    rcases eq_or_ne κ 0 with rfl | hκ0
    · simp
    · rcases eq_or_ne κ 1 with rfl | hκ1
      · exact ⟨fun h ↦ absurd (Subsingleton.elim _ _) h,
          fun h ↦ absurd (Subsingleton.elim _ _) h⟩
      · rw [CharP.cast_eq_zero_iff (ZMod κ) κ]
        have hlt : cyclicDist (X i) (X j) < κ :=
          cyclicDist_lt_of_two_le (by omega) (X i) (X j)
        refine not_congr ⟨fun hdvd ↦ ?_, fun h0 ↦ ?_⟩
        · have hzero : cyclicDist (X i) (X j) = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd hlt
          exact (cyclicDist_eq_zero_iff (X i) (X j)).mp hzero
        · rw [h0, cyclicDist_self]
          exact dvd_zero _
  · simp [hadj]

/-- Every synchronized color configuration has zero `PaperLib.Dynamics.colorDisplacementMatrix`. -/
theorem colorDisplacementMatrix_eq_zero_of_isSynchronized {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} {X : V → ZMod κ} (hX : IsSynchronized X) :
    colorDisplacementMatrix G X = 0 := by
  ext i j
  simp [hX i j]

/-- Every synchronized color configuration has zero
`PaperLib.Dynamics.colorDisplacementZModMatrix`. -/
theorem colorDisplacementZModMatrix_eq_zero_of_isSynchronized {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {κ : ℕ} {X : V → ZMod κ} (hX : IsSynchronized X) :
    colorDisplacementZModMatrix G X = 0 := by
  ext i j
  simp [hX i j]

/-- On a preconnected graph, `PaperLib.Dynamics.colorDisplacementMatrix` vanishes if and only if
the color configuration is synchronized. -/
theorem colorDisplacementMatrix_eq_zero_iff_isSynchronized {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) {κ : ℕ} (X : V → ZMod κ) :
    colorDisplacementMatrix G X = 0 ↔ IsSynchronized X := by
  refine ⟨fun h0 ↦ isSynchronized_of_adj_eq hG fun u v hadj ↦ ?_,
    colorDisplacementMatrix_eq_zero_of_isSynchronized G⟩
  by_contra hne
  have hnz : colorDisplacementMatrix G X u v ≠ 0 :=
    (colorDisplacementMatrix_ne_zero_iff G X u v).mpr ⟨hadj, hne⟩
  exact hnz (by rw [h0]; rfl)

/-- On a preconnected graph, `PaperLib.Dynamics.colorDisplacementZModMatrix` vanishes if and only
if the color configuration is synchronized. -/
theorem colorDisplacementZModMatrix_eq_zero_iff_isSynchronized {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) {κ : ℕ} (X : V → ZMod κ) :
    colorDisplacementZModMatrix G X = 0 ↔ IsSynchronized X := by
  refine ⟨fun h0 ↦ isSynchronized_of_adj_eq hG fun u v hadj ↦ ?_,
    colorDisplacementZModMatrix_eq_zero_of_isSynchronized G⟩
  by_contra hne
  have hnz : colorDisplacementZModMatrix G X u v ≠ 0 :=
    (colorDisplacementZModMatrix_ne_zero_iff G X u v).mpr ⟨hadj, hne⟩
  exact hnz (by rw [h0]; rfl)

/-- Real geodesic edge phase-displacement matrix of $X : V \to \mathrm{AddCircle}(p)$ on a simple
graph $G$, recording $\|X_i - X_j\|$ on edges and $0$ on non-edges. -/
@[expose]
noncomputable def circleDisplacementMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then ‖X i - X j‖ else 0

/-- Definitional unfolding of `PaperLib.Dynamics.circleDisplacementMatrix`. -/
theorem circleDisplacementMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) :
    circleDisplacementMatrix G p X =
      Matrix.of fun i j ↦ if G.Adj i j then ‖X i - X j‖ else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.circleDisplacementMatrix`. -/
@[simp, grind =]
theorem circleDisplacementMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) (i j : V) :
    circleDisplacementMatrix G p X i j = if G.Adj i j then ‖X i - X j‖ else 0 :=
  rfl

/-- Diagonal of `PaperLib.Dynamics.circleDisplacementMatrix` vanishes on any simple graph. -/
@[simp]
theorem circleDisplacementMatrix_diag {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) :
    (circleDisplacementMatrix G p X).diag = 0 := by
  ext i
  simp

/-- `PaperLib.Dynamics.circleDisplacementMatrix` is a symmetric matrix. -/
@[simp]
theorem isSymm_circleDisplacementMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) :
    (circleDisplacementMatrix G p X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [SimpleGraph.adj_comm, norm_sub_rev]

/-- `PaperLib.Dynamics.circleDisplacementMatrix` is invariant under uniform additive phase
shifts. -/
@[simp]
theorem circleDisplacementMatrix_add_const {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) (c : AddCircle p) :
    circleDisplacementMatrix G p (fun v ↦ X v + c) = circleDisplacementMatrix G p X := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- `PaperLib.Dynamics.circleDisplacementMatrix` is invariant under uniform subtractive phase
shifts. -/
@[simp]
theorem circleDisplacementMatrix_sub_const {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) (X : V → AddCircle p) (c : AddCircle p) :
    circleDisplacementMatrix G p (fun v ↦ X v - c) = circleDisplacementMatrix G p X := by
  ext i j
  simp [sub_sub_sub_cancel_right]

/-- Reindexing `PaperLib.Dynamics.circleDisplacementMatrix` along a vertex equivalence
$e : W \simeq V$ equals the circle displacement matrix of $X \circ e$ on $G.\mathrm{comap}(e)$.
-/
theorem circleDisplacementMatrix_submatrix_equiv {V W : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) (X : V → AddCircle p) (e : W ≃ V) :
    (circleDisplacementMatrix G p X).submatrix e e =
      circleDisplacementMatrix (G.comap e) p (X ∘ e) :=
  rfl

/-- On `AddCircle p` with $p > 0$, the quotient norm of $(x : \mathrm{AddCircle}(p)) -
(y : \mathrm{AddCircle}(p))$ equals the minimum of the two scaled fractional displacements
$\mathrm{fract}((x - y)/p) \cdot p$ and $\mathrm{fract}((y - x)/p) \cdot p$. -/
theorem norm_sub_addCircle_eq_min {p : ℝ} [Fact (0 < p)] (x y : ℝ) :
    ‖(x : AddCircle p) - (y : AddCircle p)‖ =
      min (Int.fract ((x - y) / p) * p) (Int.fract ((y - x) / p) * p) := by
  have hp : 0 < p := Fact.out
  have hdiv : p⁻¹ * (x - y) = (x - y) / p := by ring
  have hneg : (y - x) / p = -((x - y) / p) := by ring
  rw [← AddCircle.coe_sub, AddCircle.norm_eq' p hp, hdiv, abs_sub_round_eq_min, hneg]
  by_cases hf : Int.fract ((x - y) / p) = 0
  · have hf' : Int.fract (-((x - y) / p)) = 0 := Int.fract_neg_eq_zero.mpr hf
    simp [hf, hf']
  · rw [Int.fract_neg hf, mul_comm p, min_mul_of_nonneg _ _ hp.le]

/-- Entry $(i, j)$ of `PaperLib.Dynamics.circleDisplacementMatrix` on `AddCircle p` ($p > 0$) is
nonzero if and only if $i$ and $j$ are adjacent and have distinct phases. -/
theorem circleDisplacementMatrix_ne_zero_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) [Fact (0 < p)] (X : V → AddCircle p) (i j : V) :
    circleDisplacementMatrix G p X i j ≠ 0 ↔ G.Adj i j ∧ X i ≠ X j := by
  have hp : 0 < p := Fact.out
  rw [circleDisplacementMatrix_apply]
  split_ifs with hadj
  · simp only [hadj, true_and, ne_eq]
    obtain ⟨x, hx⟩ := Quotient.exists_rep (X i)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (X j)
    rw [← hx, ← hy]
    change ‖(x : AddCircle p) - (y : AddCircle p)‖ ≠ 0 ↔
      (x : AddCircle p) ≠ (y : AddCircle p)
    refine not_congr ⟨fun h0 ↦ ?_, fun heq ↦ by rw [heq, sub_self, norm_zero]⟩
    rw [norm_sub_addCircle_eq_min, min_eq_iff] at h0
    have hfract : Int.fract ((x - y) / p) = 0 := by
      rcases h0 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (mul_eq_zero.mp h1).resolve_right hp.ne'
      · exact Int.fract_neg_eq_zero.mp <|
          by simpa [show (y - x) / p = -((x - y) / p) by ring] using
            (mul_eq_zero.mp h2).resolve_right hp.ne'
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨⌊(x - y) / p⌋, ?_⟩
    have hfl : (⌊(x - y) / p⌋ : ℝ) = (x - y) / p := by
      have := Int.floor_add_fract ((x - y) / p)
      linarith
    rw [zsmul_eq_mul, hfl, div_mul_cancel₀ _ hp.ne']
  · simp [hadj]

/-- Every synchronized circle configuration has zero
`PaperLib.Dynamics.circleDisplacementMatrix`. -/
theorem circleDisplacementMatrix_eq_zero_of_isSynchronized {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) {X : V → AddCircle p} (hX : IsSynchronized X) :
    circleDisplacementMatrix G p X = 0 := by
  ext i j
  simp [hX i j]

/-- On a preconnected graph, `PaperLib.Dynamics.circleDisplacementMatrix` on `AddCircle p`
($p > 0$) vanishes if and only if the circle phase configuration is synchronized. -/
theorem circleDisplacementMatrix_eq_zero_iff_isSynchronized {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) (p : ℝ) [Fact (0 < p)]
    (X : V → AddCircle p) :
    circleDisplacementMatrix G p X = 0 ↔ IsSynchronized X := by
  refine ⟨fun h0 ↦ isSynchronized_of_adj_eq hG fun u v hadj ↦ ?_,
    circleDisplacementMatrix_eq_zero_of_isSynchronized G p⟩
  by_contra hne
  have hnz : circleDisplacementMatrix G p X u v ≠ 0 :=
    (circleDisplacementMatrix_ne_zero_iff G p X u v).mpr ⟨hadj, hne⟩
  exact hnz (by rw [h0]; rfl)

/-- Disconnected-graph sharpness witness on `Fin 2`: on the edgeless graph $\bot$, the distinct
$2$-color configuration $[0, 1]$ has identically zero
`PaperLib.Dynamics.colorDisplacementMatrix` without being synchronized, showing `G.Preconnected`
cannot be omitted. -/
theorem colorDisplacementMatrix_bot_eq_zero_and_not_isSynchronized {κ : ℕ} (hκ : 2 ≤ κ) :
    colorDisplacementMatrix (⊥ : SimpleGraph (Fin 2)) (![0, 1] : Fin 2 → ZMod κ) = 0 ∧
      ¬ IsSynchronized (![0, 1] : Fin 2 → ZMod κ) := by
  refine ⟨by ext i j; simp, fun hsync ↦ ?_⟩
  have h01 : (0 : ZMod κ) = (1 : ZMod κ) := hsync 0 1
  have : Fact (1 < κ) := ⟨by omega⟩
  exact zero_ne_one h01

/-- Disconnected-graph sharpness witness on `Fin 2` for `AddCircle p` ($p > 0$): on the edgeless
graph $\bot$, the antipodal configuration $[0, p/2]$ has identically zero
`PaperLib.Dynamics.circleDisplacementMatrix` without being synchronized, showing `G.Preconnected`
cannot be omitted. -/
theorem circleDisplacementMatrix_bot_eq_zero_and_not_isSynchronized {p : ℝ} (hp : 0 < p) :
    circleDisplacementMatrix (⊥ : SimpleGraph (Fin 2)) p
        ![0, ((p / 2 : ℝ) : AddCircle p)] = 0 ∧
      ¬ IsSynchronized (![0, ((p / 2 : ℝ) : AddCircle p)]) :=
  ⟨by ext i j; simp,
    fun hsync ↦ not_isHalfCircleConcentrated_antipodal hp (hsync.isHalfCircleConcentrated hp)⟩

end Displacement

end PaperLib.Dynamics
