module

public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Firefly Cellular Automata on Graphs

Discrete-time $\kappa$-color Firefly Cellular Automata (Lyu, 2015) on undirected simple graphs:
1. **Firefly Cellular Automata and centered colorings**: blinking color
   `PaperLib.Dynamics.fcaBlinkColor`, post-blinking inhibition `PaperLib.Dynamics.fcaIsInhibited`,
   update map `PaperLib.Dynamics.fcaStep` and trajectory `PaperLib.Dynamics.fcaTrajectory` with
   graph-isomorphism equivariance, and co-rotating centered colorings
   `PaperLib.Dynamics.fcaCentered`.
2. **Absorbing synchronization and stationary centered colorings**: uniform $+1 \bmod \kappa$
   advance of synchronized states, forward invariance of synchronization, stationarity of centered
   colorings after synchronization, convergence of `PaperLib.Dynamics.syncIndicator`, and
   characterization of eventual synchronization via stationary synchronized centered colorings.
3. **Discrete half-circle contraction and finite-time synchronization**: canonical integer lift
   `PaperLib.Dynamics.fcaIntLift` with monotone extremes (`m_{t+1} = m_t + 1`, `M_{t+1} ≤ M_t + 1`,
   antitone span `M_t - m_t`), forward invariance of `PaperLib.Dynamics.IsDiscreteHalfCircle`,
   Lyapunov potential `PaperLib.Dynamics.fcaLyapunov` with $\kappa$-step strict drop on finite
   connected graphs, and explicit synchronization bound
   $t_0 + \kappa (|V| - 1) d \le t_0 + \kappa (|V| - 1) b(\kappa)$.
4. **Periodic non-synchronizing traveling waves on cycle graphs**: template
   `PaperLib.Dynamics.fcaCycleWaveTemplate` and initial coloring
   `PaperLib.Dynamics.fcaCycleWaveInit` on `SimpleGraph.cycleGraph N` whenever $(\kappa + 1) \mid N$
   ($N \ge 1$, $\kappa \ge 3$), proving unit-speed rotation, $(\kappa + 1)$-periodicity, and
   permanent non-synchronization.

## Main declarations

- `PaperLib.Dynamics.fcaBlinkColor`, `PaperLib.Dynamics.fcaIsInhibited`,
  `PaperLib.Dynamics.fcaStep`, `PaperLib.Dynamics.fcaTrajectory`,
  `PaperLib.Dynamics.fcaCentered`
- `PaperLib.Dynamics.fcaStep_of_isSynchronized`, `PaperLib.Dynamics.IsSynchronized.fcaStep`,
  `PaperLib.Dynamics.IsSynchronized.fcaTrajectory`,
  `PaperLib.Dynamics.fcaCentered_eq_of_isSynchronized`,
  `PaperLib.Dynamics.tendsto_syncIndicator_fcaTrajectory`,
  `PaperLib.Dynamics.isEventuallySynchronized_fcaTrajectory_iff_centered`
- `PaperLib.Dynamics.fcaIntLift`, `PaperLib.Dynamics.fcaIntLiftMin`,
  `PaperLib.Dynamics.fcaIntLiftMax`, `PaperLib.Dynamics.min_fcaIntLift_succ`,
  `PaperLib.Dynamics.max_fcaIntLift_succ_le`, `PaperLib.Dynamics.span_fcaIntLift_antitone`,
  `PaperLib.Dynamics.IsDiscreteHalfCircle.fcaStep`,
  `PaperLib.Dynamics.IsDiscreteHalfCircle.fcaTrajectory`, `PaperLib.Dynamics.fcaLyapunov`,
  `PaperLib.Dynamics.isSynchronized_fcaTrajectory_of_halfCircle_span`,
  `PaperLib.Dynamics.isSynchronized_fcaTrajectory_of_isDiscreteHalfCircle`,
  `PaperLib.Dynamics.isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle`
- `PaperLib.Dynamics.fcaCycleWaveTemplate`, `PaperLib.Dynamics.fcaCycleWaveInit`,
  `PaperLib.Dynamics.fcaStep_fcaCycleWaveInit`,
  `PaperLib.Dynamics.fcaTrajectory_fcaCycleWaveInit`,
  `PaperLib.Dynamics.fcaTrajectory_fcaCycleWaveInit_periodic`,
  `PaperLib.Dynamics.not_isSynchronized_fcaTrajectory_fcaCycleWaveInit`,
  `PaperLib.Dynamics.not_isEventuallySynchronized_fcaCycleWaveInit`,
  `PaperLib.Dynamics.not_isDiscreteHalfCircle_fcaCycleWaveInit`

## References

* Hardeep Bassi, Richard P. Yim, Joshua Vendrow, Rohith Koduluka, Cherlin Zhu, et al., *Learning
  to predict synchronization of coupled oscillators on randomly generated graphs*,
  arXiv:2012.14048 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Firefly Cellular Automata and centered colorings -/

section Defs

/-- Blinking color $b(\kappa) = \lfloor (\kappa - 1) / 2 \rfloor$ of the $\kappa$-color Firefly
Cellular Automaton. -/
@[expose] def fcaBlinkColor (κ : ℕ) : ℕ := (κ - 1) / 2

/-- Definitional unfolding of `PaperLib.Dynamics.fcaBlinkColor`. -/
theorem fcaBlinkColor_def (κ : ℕ) : fcaBlinkColor κ = (κ - 1) / 2 := rfl

theorem fcaBlinkColor_three : fcaBlinkColor 3 = 1 := rfl

theorem fcaBlinkColor_five : fcaBlinkColor 5 = 2 := rfl

/-- For $\kappa \ge 3$, the blinking color satisfies $1 \le b(\kappa)$. -/
theorem one_le_fcaBlinkColor {κ : ℕ} (hκ : 3 ≤ κ) : 1 ≤ fcaBlinkColor κ := by
  rw [fcaBlinkColor]; omega

/-- For $\kappa \ge 1$, twice the blinking color is strictly less than $\kappa$. -/
theorem two_mul_fcaBlinkColor_lt {κ : ℕ} (hκ : 1 ≤ κ) : 2 * fcaBlinkColor κ < κ := by
  rw [fcaBlinkColor]; omega

/-- For $\kappa \ge 2$, the blinking color is strictly less than $\kappa$. -/
theorem fcaBlinkColor_lt {κ : ℕ} (hκ : 2 ≤ κ) : fcaBlinkColor κ < κ := by
  rw [fcaBlinkColor]; omega

/-- For $\kappa \ge 3$, the blinking color satisfies $b(\kappa) + 1 < \kappa$. -/
theorem fcaBlinkColor_add_one_lt {κ : ℕ} (hκ : 3 ≤ κ) : fcaBlinkColor κ + 1 < κ := by
  rw [fcaBlinkColor]; omega

@[simp]
theorem fcaBlinkColor_mod (κ : ℕ) : fcaBlinkColor κ % κ = fcaBlinkColor κ := by
  rcases eq_or_ne κ 0 with rfl | hκ0
  · rfl
  · exact Nat.mod_eq_of_lt (by have := two_mul_fcaBlinkColor_lt (κ := κ) (by omega); omega)

/-- The least nonnegative residue of `(fcaBlinkColor κ : ZMod κ)` equals `fcaBlinkColor κ` for
every $\kappa \in \mathbb{N}$. -/
theorem val_natCast_fcaBlinkColor (κ : ℕ) :
    ((fcaBlinkColor κ : ZMod κ)).val = fcaBlinkColor κ := by
  rw [ZMod.val_natCast, fcaBlinkColor_mod]

/-- Vertex $v$ is inhibited under the $\kappa$-color Firefly Cellular Automaton on $G$ if its phase
is strictly post-blinking ($\mathrm{rep}_\kappa(X(v)) > b(\kappa)$) and at least one neighbor of
$v$ in $G$ currently occupies the blinking color $b(\kappa) \bmod \kappa$. -/
@[expose] def fcaIsInhibited {V : Type*} (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ)
    (v : V) : Prop :=
  fcaBlinkColor κ < (X v).val ∧ ∃ u : V, G.Adj v u ∧ X u = (fcaBlinkColor κ : ZMod κ)

/-- Definitional unfolding of `PaperLib.Dynamics.fcaIsInhibited`. -/
theorem fcaIsInhibited_def {V : Type*} (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ) (v : V) :
    fcaIsInhibited G κ X v ↔
      fcaBlinkColor κ < (X v).val ∧ ∃ u : V, G.Adj v u ∧ X u = (fcaBlinkColor κ : ZMod κ) :=
  Iff.rfl

/-- Characterization of `PaperLib.Dynamics.fcaIsInhibited` on a finite vertex set via
`G.neighborFinset`. -/
theorem fcaIsInhibited_iff_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (κ : ℕ) (X : V → ZMod κ) (v : V) :
    fcaIsInhibited G κ X v ↔
      fcaBlinkColor κ < (X v).val ∧
        ∃ u ∈ G.neighborFinset v, X u = (fcaBlinkColor κ : ZMod κ) := by
  simp only [fcaIsInhibited_def, SimpleGraph.mem_neighborFinset]

/-- Graph-isomorphism equivariance of `PaperLib.Dynamics.fcaIsInhibited`. -/
theorem fcaIsInhibited_comp_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G' ≃g G) (κ : ℕ) (X : V → ZMod κ) (v : V') :
    fcaIsInhibited G' κ (X ∘ f) v ↔ fcaIsInhibited G κ X (f v) := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨u, hadj, hu⟩ ↦ ⟨f u, f.map_adj_iff.mpr hadj, hu⟩,
    fun ⟨u, hadj, hu⟩ ↦ ⟨f.symm u, ?_, by simpa using hu⟩⟩
  rw [← f.map_adj_iff]; simpa using hadj

/-- One-step update map $\mathrm{FCA}_{G, \kappa} : (\mathbb{Z}/\kappa\mathbb{Z})^V \to
(\mathbb{Z}/\kappa\mathbb{Z})^V$ of the $\kappa$-color Firefly Cellular Automaton: inhibited
vertices pause for one step and all other vertices advance by $+1 \bmod \kappa$. -/
@[expose] noncomputable def fcaStep {V : Type*} (G : SimpleGraph V) (κ : ℕ)
    (X : V → ZMod κ) (v : V) : ZMod κ := by
  classical
  exact if fcaIsInhibited G κ X v then X v else X v + 1

/-- Function-level unfolding of `PaperLib.Dynamics.fcaStep` under a decidability instance on
inhibition. -/
theorem fcaStep_def {V : Type*} (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ)
    [DecidablePred (fcaIsInhibited G κ X)] :
    fcaStep G κ X = fun v ↦ if fcaIsInhibited G κ X v then X v else X v + 1 := by
  ext v; rw [fcaStep]; congr

/-- Pointwise evaluation of `PaperLib.Dynamics.fcaStep` under a decidability instance on
inhibition. -/
theorem fcaStep_apply {V : Type*} (G : SimpleGraph V) (κ : ℕ) (X : V → ZMod κ) (v : V)
    [Decidable (fcaIsInhibited G κ X v)] :
    fcaStep G κ X v = if fcaIsInhibited G κ X v then X v else X v + 1 := by
  rw [fcaStep]; congr

/-- An inhibited vertex remains at its current color under `PaperLib.Dynamics.fcaStep`. -/
theorem fcaStep_of_inhibited {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    {X : V → ZMod κ} {v : V} (h : fcaIsInhibited G κ X v) :
    fcaStep G κ X v = X v := by
  simp only [fcaStep, h, ↓reduceIte]

/-- An uninhibited vertex advances by $+1 \bmod \kappa$ under `PaperLib.Dynamics.fcaStep`. -/
theorem fcaStep_of_not_inhibited {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    {X : V → ZMod κ} {v : V} (h : ¬ fcaIsInhibited G κ X v) :
    fcaStep G κ X v = X v + 1 := by
  simp only [fcaStep, h, ↓reduceIte]

/-- `PaperLib.Dynamics.fcaStep` is equivariant under graph isomorphisms $f : G' \simeq_g G$. -/
theorem fcaStep_comp_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G' ≃g G) (κ : ℕ) (X : V → ZMod κ) :
    fcaStep G' κ (X ∘ f) = fcaStep G κ X ∘ f := by
  ext v
  by_cases h : fcaIsInhibited G κ X (f v)
  · have h' := (fcaIsInhibited_comp_iso f κ X v).mpr h
    simp only [Function.comp_apply, fcaStep_of_inhibited h, fcaStep_of_inhibited h']
  · have h' : ¬ fcaIsInhibited G' κ (X ∘ f) v :=
      fun hc ↦ h ((fcaIsInhibited_comp_iso f κ X v).mp hc)
    simp only [Function.comp_apply, fcaStep_of_not_inhibited h, fcaStep_of_not_inhibited h']

/-- Trajectory $t \mapsto \mathrm{FCA}_{G, \kappa}^t(X_0)$ of the $\kappa$-color Firefly Cellular
Automaton from initial coloring $X_0 : V \to \mathbb{Z}/\kappa\mathbb{Z}$. -/
@[expose] noncomputable def fcaTrajectory {V : Type*} (G : SimpleGraph V) (κ : ℕ)
    (X₀ : V → ZMod κ) (t : ℕ) : V → ZMod κ :=
  (fcaStep G κ)^[t] X₀

/-- Definitional unfolding of `PaperLib.Dynamics.fcaTrajectory`. -/
theorem fcaTrajectory_def {V : Type*} (G : SimpleGraph V) (κ : ℕ)
    (X₀ : V → ZMod κ) (t : ℕ) :
    fcaTrajectory G κ X₀ t = (fcaStep G κ)^[t] X₀ := rfl

@[simp, grind =]
theorem fcaTrajectory_zero {V : Type*} (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) :
    fcaTrajectory G κ X₀ 0 = X₀ := rfl

@[simp, grind =]
theorem fcaTrajectory_succ {V : Type*} (G : SimpleGraph V) (κ : ℕ)
    (X₀ : V → ZMod κ) (t : ℕ) :
    fcaTrajectory G κ X₀ (t + 1) = fcaStep G κ (fcaTrajectory G κ X₀ t) :=
  Function.iterate_succ_apply' (fcaStep G κ) t X₀

/-- Semigroup property $X_{s + t} = \mathrm{FCA}_{G, \kappa}^t(X_s)$ of
`PaperLib.Dynamics.fcaTrajectory`. -/
theorem fcaTrajectory_add {V : Type*} (G : SimpleGraph V) (κ : ℕ)
    (X₀ : V → ZMod κ) (s t : ℕ) :
    fcaTrajectory G κ X₀ (s + t) = fcaTrajectory G κ (fcaTrajectory G κ X₀ s) t := by
  rw [fcaTrajectory_def, add_comm, Function.iterate_add_apply]; rfl

/-- `PaperLib.Dynamics.fcaTrajectory` is equivariant under graph isomorphisms
$f : G' \simeq_g G$. -/
theorem fcaTrajectory_comp_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G' ≃g G) (κ : ℕ) (X₀ : V → ZMod κ) (t : ℕ) :
    fcaTrajectory G' κ (X₀ ∘ f) t = fcaTrajectory G κ X₀ t ∘ f := by
  induction t with
  | zero => rfl
  | succ t ih => rw [fcaTrajectory_succ, fcaTrajectory_succ, ih, fcaStep_comp_iso]

/-- Co-rotating centered coloring $\bar{X}_t(v) = X(v) - (t \bmod \kappa)$ subtracting the free
rotation speed at discrete time $t \in \mathbb{N}$. -/
@[expose] def fcaCentered {V : Type*} (κ t : ℕ) (X : V → ZMod κ) (v : V) : ZMod κ :=
  X v - (t : ZMod κ)

/-- Definitional unfolding of `PaperLib.Dynamics.fcaCentered`. -/
theorem fcaCentered_def {V : Type*} (κ t : ℕ) (X : V → ZMod κ) :
    fcaCentered κ t X = fun v ↦ X v - (t : ZMod κ) := rfl

@[simp, grind =]
theorem fcaCentered_apply {V : Type*} (κ t : ℕ) (X : V → ZMod κ) (v : V) :
    fcaCentered κ t X v = X v - (t : ZMod κ) := rfl

@[simp]
theorem fcaCentered_zero {V : Type*} (κ : ℕ) (X : V → ZMod κ) :
    fcaCentered κ 0 X = X := by ext v; simp

end Defs

/-! ### Absorbing synchronization and stationary centered colorings -/

section Sync

/-- No vertex is inhibited in a synchronized configuration under
`PaperLib.Dynamics.fcaIsInhibited`. -/
theorem not_fcaIsInhibited_of_isSynchronized {V : Type*} (G : SimpleGraph V) {κ : ℕ}
    {X : V → ZMod κ} (hX : IsSynchronized X) (v : V) :
    ¬ fcaIsInhibited G κ X v := by
  rintro ⟨hlt, u, _, hu⟩
  have hv : X v = (fcaBlinkColor κ : ZMod κ) := ((isSynchronized_def X).mp hX v u).trans hu
  rw [hv, val_natCast_fcaBlinkColor] at hlt
  exact lt_irrefl _ hlt

/-- Every synchronized configuration advances uniformly by $+1 \bmod \kappa$ under
`PaperLib.Dynamics.fcaStep`. -/
theorem fcaStep_of_isSynchronized {V : Type*} (G : SimpleGraph V) {κ : ℕ}
    {X : V → ZMod κ} (hX : IsSynchronized X) (v : V) :
    fcaStep G κ X v = X v + 1 :=
  fcaStep_of_not_inhibited (not_fcaIsInhibited_of_isSynchronized G hX v)

/-- Synchronization is preserved under one step of `PaperLib.Dynamics.fcaStep`. -/
theorem IsSynchronized.fcaStep {V : Type*} (G : SimpleGraph V) {κ : ℕ}
    {X : V → ZMod κ} (hX : IsSynchronized X) :
    IsSynchronized (fcaStep G κ X) := by
  rw [funext (fcaStep_of_isSynchronized G hX)]
  exact hX.add_const 1

/-- Synchronization is forward-invariant along `PaperLib.Dynamics.fcaTrajectory` for all
$t \ge s$. -/
theorem IsSynchronized.fcaTrajectory {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    {X₀ : V → ZMod κ} {s t : ℕ}
    (hs : IsSynchronized (fcaTrajectory G κ X₀ s)) (hst : s ≤ t) :
    IsSynchronized (fcaTrajectory G κ X₀ t) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => rw [fcaTrajectory_succ]; exact ih.fcaStep G

/-- Once `PaperLib.Dynamics.fcaTrajectory` is synchronized at time $s$, all subsequent states
$t \ge s$ advance uniformly as $X_t(v) = X_s(v) + (t - s) \bmod \kappa$. -/
theorem fcaTrajectory_eq_add_of_isSynchronized {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    {X₀ : V → ZMod κ} {s t : ℕ}
    (hs : IsSynchronized (fcaTrajectory G κ X₀ s)) (hst : s ≤ t) (v : V) :
    fcaTrajectory G κ X₀ t v = fcaTrajectory G κ X₀ s v + ((t - s : ℕ) : ZMod κ) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hsk ih =>
    have hsub : k + 1 - s = (k - s) + 1 := Nat.succ_sub hsk
    rw [fcaTrajectory_succ, fcaStep_of_isSynchronized G (hs.fcaTrajectory hsk) v, ih, hsub,
      Nat.cast_add, Nat.cast_one, add_assoc]

/-- Once `PaperLib.Dynamics.fcaTrajectory` is synchronized at time $s$, its centered coloring
`PaperLib.Dynamics.fcaCentered` remains constant for all $t \ge s$. -/
theorem fcaCentered_eq_of_isSynchronized {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    {X₀ : V → ZMod κ} {s t : ℕ}
    (hs : IsSynchronized (fcaTrajectory G κ X₀ s)) (hst : s ≤ t) :
    fcaCentered κ t (fcaTrajectory G κ X₀ t) =
      fcaCentered κ s (fcaTrajectory G κ X₀ s) := by
  ext v
  have hts : (t : ZMod κ) = (s : ZMod κ) + ((t - s : ℕ) : ZMod κ) := by
    conv_lhs => rw [← Nat.add_sub_of_le hst]
    rw [Nat.cast_add]
  rw [fcaCentered_apply, fcaCentered_apply, fcaTrajectory_eq_add_of_isSynchronized hs hst v, hts]
  ring

/-- A Firefly Cellular Automaton trajectory is eventually synchronized if and only if it is
synchronized at some finite time $s \in \mathbb{N}$. -/
theorem isEventuallySynchronized_fcaTrajectory_iff_exists {V : Type*}
    (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) :
    IsEventuallySynchronized (fcaTrajectory G κ X₀) ↔
      ∃ s : ℕ, IsSynchronized (fcaTrajectory G κ X₀ s) :=
  isEventuallySynchronized_iff_exists_of_absorbing fun t ht ↦ by
    simpa only [fcaTrajectory_succ] using ht.fcaStep G

/-- Pathwise convergence of the instantaneous synchronization indicator along
`PaperLib.Dynamics.fcaTrajectory` to the eventual-synchronization indicator as $T \to \infty$. -/
theorem tendsto_syncIndicator_fcaTrajectory {V : Type*}
    (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) :
    Filter.Tendsto (fun T ↦ syncIndicator (fcaTrajectory G κ X₀ T)) Filter.atTop
      (nhds (eventuallySyncIndicator (fcaTrajectory G κ X₀))) :=
  tendsto_syncIndicator_atTop fun t ht ↦ by
    simpa only [fcaTrajectory_succ] using ht.fcaStep G

/-- A Firefly Cellular Automaton trajectory eventually synchronizes if and only if its centered
coloring stabilizes after some time $t_0$ to a synchronized coloring
$C : V \to \mathbb{Z}/\kappa\mathbb{Z}$. -/
theorem isEventuallySynchronized_fcaTrajectory_iff_centered {V : Type*}
    (G : SimpleGraph V) (κ : ℕ) (X₀ : V → ZMod κ) :
    IsEventuallySynchronized (fcaTrajectory G κ X₀) ↔
      ∃ (t₀ : ℕ) (C : V → ZMod κ), IsSynchronized C ∧
        ∀ t ≥ t₀, fcaCentered κ t (fcaTrajectory G κ X₀ t) = C := by
  refine ⟨fun h ↦ ?_, fun ⟨t₀, C, hC, hCe⟩ ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := (isEventuallySynchronized_fcaTrajectory_iff_exists G κ X₀).mp h
    refine ⟨t₀, fcaCentered κ t₀ (fcaTrajectory G κ X₀ t₀), ?_, fun t ht ↦
      fcaCentered_eq_of_isSynchronized ht₀ ht⟩
    rwa [fcaCentered_def, isSynchronized_sub_const_iff]
  · refine (isEventuallySynchronized_def _).mpr ⟨t₀, fun t ht ↦ ?_⟩
    rwa [← isSynchronized_sub_const_iff (fcaTrajectory G κ X₀ t) (t : ZMod κ), ← fcaCentered_def,
      hCe t ht]

end Sync

/-! ### Discrete half-circle contraction and finite-time synchronization -/

section HalfCircle

private lemma int_lift_blink_lt_of_sub_le {κ : ℕ} (hκ : 1 ≤ κ) {yu yv : ℤ}
    (hu : (yu : ZMod κ) = (fcaBlinkColor κ : ZMod κ))
    (hv : fcaBlinkColor κ < (yv : ZMod κ).val) (hdiff : yu - yv ≤ fcaBlinkColor κ) :
    yu + 1 ≤ yv := by
  have : NeZero κ := ⟨by omega⟩
  have hru : yu % (κ : ℤ) = fcaBlinkColor κ := by
    rw [← ZMod.val_intCast, hu, val_natCast_fcaBlinkColor]
  have hrv_eq : yv % (κ : ℤ) = (yv : ZMod κ).val := (ZMod.val_intCast yv).symm
  have hrv_lt : (yv : ZMod κ).val < κ := ZMod.val_lt _
  have hdiv_u := Int.mul_ediv_add_emod yu κ
  have hdiv_v := Int.mul_ediv_add_emod yv κ
  have hq : yu / (κ : ℤ) ≤ yv / (κ : ℤ) := by
    by_contra hlt; push Not at hlt
    have hmul := Int.mul_le_mul_of_nonneg_left (a := 1) (b := yu / κ - yv / κ) (c := κ)
      (by omega) (by omega)
    linarith
  have hmul_nonneg := Int.mul_nonneg (a := (κ : ℤ)) (b := yv / κ - yu / κ) (by omega) (by omega)
  linarith

/-- Canonical integer phase lift $\widetilde{X}_t : V \to \mathbb{Z}$ of
`PaperLib.Dynamics.fcaTrajectory` anchored at base color $a \in \mathbb{Z}/\kappa\mathbb{Z}$,
initializing $\widetilde{X}_0(v) = \mathrm{rep}_\kappa(a) + \mathrm{rep}_\kappa(X_0(v) - a)$ and
incrementing uninhibited vertices by $+1$ at each step. -/
@[expose] noncomputable def fcaIntLift {V : Type*} (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ)
    (X₀ : V → ZMod κ) : ℕ → V → ℤ
  | 0, v => (a.val : ℤ) + ((X₀ v - a).val : ℤ)
  | t + 1, v => by
    classical
    exact if fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v then
      fcaIntLift G κ a X₀ t v
    else
      fcaIntLift G κ a X₀ t v + 1

@[simp, grind =]
theorem fcaIntLift_zero {V : Type*} (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ)
    (X₀ : V → ZMod κ) (v : V) :
    fcaIntLift G κ a X₀ 0 v = (a.val : ℤ) + ((X₀ v - a).val : ℤ) := rfl

/-- At an inhibited vertex, `PaperLib.Dynamics.fcaIntLift` pauses at its current integer phase. -/
theorem fcaIntLift_succ_of_inhibited {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    (a : ZMod κ) {X₀ : V → ZMod κ} {t : ℕ} {v : V}
    (h : fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v) :
    fcaIntLift G κ a X₀ (t + 1) v = fcaIntLift G κ a X₀ t v := by
  simp only [fcaIntLift, h, ↓reduceIte]

/-- At an uninhibited vertex, `PaperLib.Dynamics.fcaIntLift` advances by $+1$. -/
theorem fcaIntLift_succ_of_not_inhibited {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    (a : ZMod κ) {X₀ : V → ZMod κ} {t : ℕ} {v : V}
    (h : ¬ fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v) :
    fcaIntLift G κ a X₀ (t + 1) v = fcaIntLift G κ a X₀ t v + 1 := by
  simp only [fcaIntLift, h, ↓reduceIte]

private lemma fcaIntLift_succ_le {V : Type*} (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ)
    (X₀ : V → ZMod κ) (t : ℕ) (v : V) :
    fcaIntLift G κ a X₀ (t + 1) v ≤ fcaIntLift G κ a X₀ t v + 1 := by
  by_cases h : fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v
  · rw [fcaIntLift_succ_of_inhibited a h]; omega
  · rw [fcaIntLift_succ_of_not_inhibited a h]

/-- Residue reduction modulo $\kappa$ ($\kappa \ge 1$) of `PaperLib.Dynamics.fcaIntLift` recovers
`PaperLib.Dynamics.fcaTrajectory` at every time $t \in \mathbb{N}$ and vertex $v \in V$. -/
theorem fcaIntLift_mod_eq {V : Type*} (G : SimpleGraph V) {κ : ℕ} (hκ : 1 ≤ κ)
    (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) (v : V) :
    (fcaIntLift G κ a X₀ t v : ZMod κ) = fcaTrajectory G κ X₀ t v := by
  have : NeZero κ := ⟨by omega⟩
  induction t with
  | zero =>
    simp only [fcaIntLift_zero, fcaTrajectory_zero, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, add_sub_cancel]
  | succ t ih =>
    rw [fcaTrajectory_succ]
    by_cases h : fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v
    · rw [fcaIntLift_succ_of_inhibited a h, fcaStep_of_inhibited h, ih]
    · rw [fcaIntLift_succ_of_not_inhibited a h, fcaStep_of_not_inhibited h, Int.cast_add,
        Int.cast_one, ih]

private lemma fcaIntLift_zero_bounds {V : Type*} (G : SimpleGraph V) {κ d : ℕ} (hd : 2 * d < κ)
    {a : ZMod κ} {X₀ : V → ZMod κ} (hX₀ : ∀ v : V, ∃ k ≤ d, X₀ v = a + (k : ZMod κ)) (v : V) :
    (a.val : ℤ) ≤ fcaIntLift G κ a X₀ 0 v ∧ fcaIntLift G κ a X₀ 0 v ≤ (a.val : ℤ) + d := by
  obtain ⟨k, hkd, hXv⟩ := hX₀ v
  have hval : (X₀ v - a).val = k := by
    rw [hXv, add_sub_cancel_left]; exact ZMod.val_natCast_of_lt (by omega)
  simp only [fcaIntLift_zero, hval]; omega

/-- Discrete open half-circle concentration is forward-invariant under one step of
`PaperLib.Dynamics.fcaStep` on any simple graph. -/
theorem IsDiscreteHalfCircle.fcaStep {V : Type*} (G : SimpleGraph V) {κ : ℕ}
    {X : V → ZMod κ} (hX : IsDiscreteHalfCircle X) :
    IsDiscreteHalfCircle (fcaStep G κ X) := by
  obtain ⟨a, d, hd, hXd⟩ := (isDiscreteHalfCircle_def X).mp hX
  have hκ : 1 ≤ κ := by omega
  have : NeZero κ := ⟨by omega⟩
  have hdb : (d : ℤ) ≤ fcaBlinkColor κ := by rw [fcaBlinkColor]; omega
  rw [isDiscreteHalfCircle_def]
  refine ⟨a + 1, d, hd, fun v ↦ ?_⟩
  by_cases hinh : fcaIsInhibited G κ X v
  · have hstep := fcaStep_of_inhibited hinh
    obtain ⟨hv_lt, u, _, hu_eq⟩ := hinh
    have hub := fcaIntLift_zero_bounds G hd hXd u
    have hvb := fcaIntLift_zero_bounds G hd hXd v
    have huv := int_lift_blink_lt_of_sub_le hκ
      (by rw [fcaIntLift_mod_eq G hκ a X 0 u, fcaTrajectory_zero, hu_eq])
      (by rwa [fcaIntLift_mod_eq G hκ a X 0 v, fcaTrajectory_zero]) (by omega)
    let k : ℕ := (fcaIntLift G κ a X 0 v - ((a.val : ℤ) + 1)).toNat
    refine ⟨k, by omega, ?_⟩
    have hcast : (k : ℤ) = fcaIntLift G κ a X 0 v - ((a.val : ℤ) + 1) :=
      Int.toNat_of_nonneg (by omega)
    have hYv : fcaIntLift G κ a X 0 v = (a.val : ℤ) + 1 + k := by linarith
    rw [hstep, ← fcaTrajectory_zero G κ X, ← fcaIntLift_mod_eq G hκ a X 0 v, hYv]
    push_cast; rw [ZMod.natCast_zmod_val]
  · obtain ⟨k, hkd, hXv⟩ := hXd v
    exact ⟨k, hkd, by rw [fcaStep_of_not_inhibited hinh, hXv]; ring⟩

/-- Discrete open half-circle concentration is forward-invariant along
`PaperLib.Dynamics.fcaTrajectory` for all $t \ge s$ on any simple graph. -/
theorem IsDiscreteHalfCircle.fcaTrajectory {V : Type*} {G : SimpleGraph V} {κ : ℕ}
    {X₀ : V → ZMod κ} {s t : ℕ}
    (hs : IsDiscreteHalfCircle (fcaTrajectory G κ X₀ s)) (hst : s ≤ t) :
    IsDiscreteHalfCircle (fcaTrajectory G κ X₀ t) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => rw [fcaTrajectory_succ]; exact ih.fcaStep G

/-- Minimum integer phase $m_t = \min_{v \in V} \widetilde{X}_t(v)$ of
`PaperLib.Dynamics.fcaIntLift` on a finite nonempty vertex set. -/
@[expose] noncomputable def fcaIntLiftMin {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fcaIntLift G κ a X₀ t)

/-- Definitional unfolding of `PaperLib.Dynamics.fcaIntLiftMin`. -/
theorem fcaIntLiftMin_def {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) :
    fcaIntLiftMin G κ a X₀ t =
      Finset.univ.inf' Finset.univ_nonempty (fcaIntLift G κ a X₀ t) := rfl

/-- Maximum integer phase $M_t = \max_{v \in V} \widetilde{X}_t(v)$ of
`PaperLib.Dynamics.fcaIntLift` on a finite nonempty vertex set. -/
@[expose] noncomputable def fcaIntLiftMax {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fcaIntLift G κ a X₀ t)

/-- Definitional unfolding of `PaperLib.Dynamics.fcaIntLiftMax`. -/
theorem fcaIntLiftMax_def {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) :
    fcaIntLiftMax G κ a X₀ t =
      Finset.univ.sup' Finset.univ_nonempty (fcaIntLift G κ a X₀ t) := rfl

private lemma fcaIntLiftMin_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) (v : V) :
    fcaIntLiftMin G κ a X₀ t ≤ fcaIntLift G κ a X₀ t v :=
  Finset.inf'_le _ (Finset.mem_univ v)

private lemma le_fcaIntLiftMax {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) (v : V) :
    fcaIntLift G κ a X₀ t v ≤ fcaIntLiftMax G κ a X₀ t :=
  Finset.le_sup' (fcaIntLift G κ a X₀ t) (Finset.mem_univ v)

/-- The maximum lifted phase increases by at most $1$ per step: $M_{t+1} \le M_t + 1$. -/
theorem max_fcaIntLift_succ_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) :
    fcaIntLiftMax G κ a X₀ (t + 1) ≤ fcaIntLiftMax G κ a X₀ t + 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦
    (fcaIntLift_succ_le G κ a X₀ t v).trans
      (Int.add_le_add_right (le_fcaIntLiftMax G κ a X₀ t v) 1)

/-- Whenever the lifted phase span satisfies $M_t - m_t \le b(\kappa)$ ($\kappa \ge 1$), no vertex
attaining $m_t$ can be inhibited and the minimum lifted phase advances strictly: $m_{t+1} =
m_t + 1$. -/
theorem min_fcaIntLift_succ {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {κ : ℕ} (hκ : 1 ≤ κ) {a : ZMod κ} {X₀ : V → ZMod κ} {t : ℕ}
    (hspan : fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ fcaBlinkColor κ) :
    fcaIntLiftMin G κ a X₀ (t + 1) = fcaIntLiftMin G κ a X₀ t + 1 := by
  apply le_antisymm
  · obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fcaIntLift G κ a X₀ t)
    have hw_min : fcaIntLift G κ a X₀ t w = fcaIntLiftMin G κ a X₀ t := hw.symm
    exact (fcaIntLiftMin_le G κ a X₀ (t + 1) w).trans
      ((fcaIntLift_succ_le G κ a X₀ t w).trans (by omega))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ ?_
    by_cases hinh : fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v
    · rw [fcaIntLift_succ_of_inhibited a hinh]
      obtain ⟨hv_lt, u, _, hu_eq⟩ := hinh
      have hmin_u := fcaIntLiftMin_le G κ a X₀ t u
      have hmax_u := le_fcaIntLiftMax G κ a X₀ t u
      have hmin_v := fcaIntLiftMin_le G κ a X₀ t v
      have huv := int_lift_blink_lt_of_sub_le hκ
        (by rw [fcaIntLift_mod_eq G hκ a X₀ t u, hu_eq])
        (by rwa [fcaIntLift_mod_eq G hκ a X₀ t v]) (by omega)
      omega
    · rw [fcaIntLift_succ_of_not_inhibited a hinh]
      exact Int.add_le_add_right (fcaIntLiftMin_le G κ a X₀ t v) 1

/-- Whenever $M_t - m_t \le b(\kappa)$ ($\kappa \ge 1$), the lifted phase span does not increase
over step $t$: $M_{t+1} - m_{t+1} \le M_t - m_t$. -/
theorem span_fcaIntLift_succ_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {κ : ℕ} (hκ : 1 ≤ κ) {a : ZMod κ} {X₀ : V → ZMod κ} {t : ℕ}
    (hspan : fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ fcaBlinkColor κ) :
    fcaIntLiftMax G κ a X₀ (t + 1) - fcaIntLiftMin G κ a X₀ (t + 1) ≤
      fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t := by
  have := max_fcaIntLift_succ_le G κ a X₀ t
  have := min_fcaIntLift_succ hκ hspan
  omega

private lemma span_fcaIntLift_zero_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {κ d : ℕ} (hd : 2 * d < κ) {a : ZMod κ} {X₀ : V → ZMod κ}
    (hX₀ : ∀ v : V, ∃ k ≤ d, X₀ v = a + (k : ZMod κ)) :
    fcaIntLiftMax G κ a X₀ 0 - fcaIntLiftMin G κ a X₀ 0 ≤ d := by
  have hmax : fcaIntLiftMax G κ a X₀ 0 ≤ (a.val : ℤ) + d :=
    Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ (fcaIntLift_zero_bounds G hd hX₀ v).2
  have hmin : (a.val : ℤ) ≤ fcaIntLiftMin G κ a X₀ 0 :=
    Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ (fcaIntLift_zero_bounds G hd hX₀ v).1
  omega

private lemma span_fcaIntLift_le_of_halfCircle {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {κ d : ℕ} (hd : 2 * d < κ) {a : ZMod κ} {X₀ : V → ZMod κ}
    (hX₀ : ∀ v : V, ∃ k ≤ d, X₀ v = a + (k : ZMod κ)) (t : ℕ) :
    fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ d := by
  have hκ : 1 ≤ κ := by omega
  have hdb : (d : ℤ) ≤ fcaBlinkColor κ := by rw [fcaBlinkColor]; omega
  induction t with
  | zero => exact span_fcaIntLift_zero_le G hd hX₀
  | succ t ih => exact (span_fcaIntLift_succ_le hκ (ih.trans hdb)).trans ih

/-- If $X_0$ lies in a discrete open half-circle of base $a$ and span $d$ ($2d < \kappa$), the
lifted phase span $t \mapsto M_t - m_t$ is antitone on $\mathbb{N}$. -/
theorem span_fcaIntLift_antitone {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {κ d : ℕ} (hd : 2 * d < κ) {a : ZMod κ} {X₀ : V → ZMod κ}
    (hX₀ : ∀ v : V, ∃ k ≤ d, X₀ v = a + (k : ZMod κ)) :
    Antitone (fun t ↦ fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t) := by
  have hdb : (d : ℤ) ≤ fcaBlinkColor κ := by rw [fcaBlinkColor]; omega
  exact antitone_nat_of_succ_le fun t ↦
    span_fcaIntLift_succ_le (by omega) ((span_fcaIntLift_le_of_halfCircle G hd hX₀ t).trans hdb)

/-- Integer Lyapunov potential $\Phi_t = \sum_{v \in V} (\widetilde{X}_t(v) - m_t)$ measuring total
phase excess above the minimum lifted phase on a finite nonempty vertex set. -/
@[expose] noncomputable def fcaLyapunov {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) : ℤ :=
  ∑ v : V, (fcaIntLift G κ a X₀ t v - fcaIntLiftMin G κ a X₀ t)

/-- Definitional unfolding of `PaperLib.Dynamics.fcaLyapunov`. -/
theorem fcaLyapunov_def {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) :
    fcaLyapunov G κ a X₀ t =
      ∑ v : V, (fcaIntLift G κ a X₀ t v - fcaIntLiftMin G κ a X₀ t) := rfl

/-- `PaperLib.Dynamics.fcaLyapunov` is nonnegative at every time $t \in \mathbb{N}$. -/
theorem fcaLyapunov_nonneg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (κ : ℕ) (a : ZMod κ) (X₀ : V → ZMod κ) (t : ℕ) :
    0 ≤ fcaLyapunov G κ a X₀ t :=
  Finset.sum_nonneg fun v _ ↦ sub_nonneg.mpr (fcaIntLiftMin_le G κ a X₀ t v)

/-- Initial bound $\Phi_0 \le (|V| - 1) d$ when $X_0$ lies in an arc of base $a$ and span $d$ with
$2d < \kappa$. -/
theorem fcaLyapunov_zero_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {κ d : ℕ} (hd : 2 * d < κ) {a : ZMod κ} {X₀ : V → ZMod κ}
    (hX₀ : ∀ v : V, ∃ k ≤ d, X₀ v = a + (k : ZMod κ)) :
    fcaLyapunov G κ a X₀ 0 ≤ ((Fintype.card V - 1 : ℕ) : ℤ) * d := by
  classical
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fcaIntLift G κ a X₀ 0)
  have hspan := span_fcaIntLift_zero_le G hd hX₀
  rw [fcaLyapunov_def, ← Finset.add_sum_erase _ _ hu₀_mem]
  have hzero : fcaIntLift G κ a X₀ 0 u₀ - fcaIntLiftMin G κ a X₀ 0 = 0 := by
    rw [fcaIntLiftMin_def, ← hu₀_eq, sub_self]
  rw [hzero, zero_add]
  refine (Finset.sum_le_sum (g := fun _ ↦ (d : ℤ)) fun v _ ↦ ?_).trans ?_
  · have := le_fcaIntLiftMax G κ a X₀ 0 v; omega
  · rw [Finset.sum_const, Finset.card_erase_of_mem hu₀_mem, Finset.card_univ, nsmul_eq_mul]

private lemma fcaIntLift_sub_min_succ_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {κ : ℕ} (hκ : 1 ≤ κ) {a : ZMod κ} {X₀ : V → ZMod κ} {t : ℕ}
    (hspan : fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ fcaBlinkColor κ) (v : V)
    [Decidable (fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v)] :
    fcaIntLift G κ a X₀ (t + 1) v - fcaIntLiftMin G κ a X₀ (t + 1) =
      if fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v then
        fcaIntLift G κ a X₀ t v - fcaIntLiftMin G κ a X₀ t - 1
      else
        fcaIntLift G κ a X₀ t v - fcaIntLiftMin G κ a X₀ t := by
  rw [min_fcaIntLift_succ hκ hspan]
  split_ifs with h
  · rw [fcaIntLift_succ_of_inhibited a h]; ring
  · rw [fcaIntLift_succ_of_not_inhibited a h]; ring

/-- Whenever $M_t - m_t \le b(\kappa)$ ($\kappa \ge 1$), `PaperLib.Dynamics.fcaLyapunov` is
nonincreasing: $\Phi_{t+1} \le \Phi_t$. -/
theorem fcaLyapunov_succ_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {κ : ℕ} (hκ : 1 ≤ κ) {a : ZMod κ} {X₀ : V → ZMod κ} {t : ℕ}
    (hspan : fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ fcaBlinkColor κ) :
    fcaLyapunov G κ a X₀ (t + 1) ≤ fcaLyapunov G κ a X₀ t := by
  classical
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [fcaIntLift_sub_min_succ_eq hκ hspan v]; split_ifs <;> omega

private lemma fcaLyapunov_succ_lt_of_inhibited {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {κ : ℕ} (hκ : 1 ≤ κ) {a : ZMod κ} {X₀ : V → ZMod κ} {t : ℕ}
    (hspan : fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ fcaBlinkColor κ)
    {v₀ : V} (hv₀ : fcaIsInhibited G κ (fcaTrajectory G κ X₀ t) v₀) :
    fcaLyapunov G κ a X₀ (t + 1) + 1 ≤ fcaLyapunov G κ a X₀ t := by
  classical
  rw [fcaLyapunov_def, fcaLyapunov_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
  have hv₀_eq := fcaIntLift_sub_min_succ_eq hκ hspan v₀
  simp only [hv₀, ↓reduceIte] at hv₀_eq
  have hrest :
      ∑ v ∈ Finset.univ.erase v₀,
          (fcaIntLift G κ a X₀ (t + 1) v - fcaIntLiftMin G κ a X₀ (t + 1)) ≤
        ∑ v ∈ Finset.univ.erase v₀,
          (fcaIntLift G κ a X₀ t v - fcaIntLiftMin G κ a X₀ t) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [fcaIntLift_sub_min_succ_eq hκ hspan v]; split_ifs <;> omega
  linarith

private lemma exists_adj_eq_of_walk_ne {V : Type*} {G : SimpleGraph V} (f : V → ℤ) (m : ℤ)
    {x y : V} (p : G.Walk x y) (hx : f x = m) (hy : f y ≠ m) :
    ∃ u v : V, G.Adj u v ∧ f u = m ∧ f v ≠ m := by
  induction p with
  | nil => exact absurd hx hy
  | @cons x z _ hadj _ ih =>
    by_cases hz : f z = m
    · exact ih hz hy
    · exact ⟨x, z, hadj, hx, hz⟩

/-- On a finite nonempty preconnected graph with $\kappa \ge 3$ and initial half-circle span
$2d < \kappa$, whenever $X_s$ is not synchronized, `PaperLib.Dynamics.fcaLyapunov` decreases by at
least $1$ over $\kappa$ steps: $\Phi_{s + \kappa} + 1 \le \Phi_s$. -/
theorem fcaLyapunov_add_kappa_lt_of_not_isSynchronized {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Preconnected) {κ d : ℕ} (hκ : 3 ≤ κ) (hd : 2 * d < κ)
    {a : ZMod κ} {X₀ : V → ZMod κ} (hX₀ : ∀ v : V, ∃ k ≤ d, X₀ v = a + (k : ZMod κ))
    {s : ℕ} (hnsync : ¬ IsSynchronized (fcaTrajectory G κ X₀ s)) :
    fcaLyapunov G κ a X₀ (s + κ) + 1 ≤ fcaLyapunov G κ a X₀ s := by
  have hκ1 : 1 ≤ κ := by omega
  have : NeZero κ := ⟨by omega⟩
  have hdb : (d : ℤ) ≤ fcaBlinkColor κ := by rw [fcaBlinkColor]; omega
  have hspan_all : ∀ t : ℕ,
      fcaIntLiftMax G κ a X₀ t - fcaIntLiftMin G κ a X₀ t ≤ fcaBlinkColor κ :=
    fun t ↦ (span_fcaIntLift_le_of_halfCircle G hd hX₀ t).trans hdb
  have hanti : Antitone (fcaLyapunov G κ a X₀) :=
    antitone_nat_of_succ_le fun t ↦ fcaLyapunov_succ_le hκ1 (hspan_all t)
  by_cases hex : ∃ j < κ, ∃ v : V, fcaIsInhibited G κ (fcaTrajectory G κ X₀ (s + j)) v
  · obtain ⟨j, hj, v₀, hv₀⟩ := hex
    have h1 := hanti (a := s + j + 1) (b := s + κ) (by omega)
    have h2 := fcaLyapunov_succ_lt_of_inhibited hκ1 (hspan_all (s + j)) hv₀
    have h3 := hanti (Nat.le_add_right s j)
    linarith
  · exfalso; push Not at hex
    have hshift : ∀ j ≤ κ, ∀ w : V,
        fcaIntLift G κ a X₀ (s + j) w = fcaIntLift G κ a X₀ s w + j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        intro w
        rw [Nat.add_succ, fcaIntLift_succ_of_not_inhibited a (hex j (by omega) w),
          ih (by omega) w]
        push_cast; ring
    let m := fcaIntLiftMin G κ a X₀ s
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fcaIntLift G κ a X₀ s)
    have hex_ne : ∃ v₀ : V, fcaIntLift G κ a X₀ s v₀ ≠ m := by
      by_contra hall; push Not at hall
      refine hnsync ((isSynchronized_def _).mpr fun x y ↦ ?_)
      rw [← fcaIntLift_mod_eq G hκ1 a X₀ s x, ← fcaIntLift_mod_eq G hκ1 a X₀ s y, hall x, hall y]
    obtain ⟨v₀, hv₀_ne⟩ := hex_ne
    obtain ⟨p⟩ := hG u₀ v₀
    obtain ⟨u, v, hadj, hu_eq, hv_ne⟩ :=
      exists_adj_eq_of_walk_ne (fcaIntLift G κ a X₀ s) m p hu₀.symm hv₀_ne
    have hv_gt : m + 1 ≤ fcaIntLift G κ a X₀ s v := by
      have := fcaIntLiftMin_le G κ a X₀ s v; omega
    have hv_max := le_fcaIntLiftMax G κ a X₀ s v
    have hspan_s := hspan_all s
    let δ : ℕ := (fcaIntLift G κ a X₀ s v - m).toNat
    have hδ_cast : (δ : ℤ) = fcaIntLift G κ a X₀ s v - m := Int.toNat_of_nonneg (by omega)
    let j : ℕ := ((fcaBlinkColor κ : ZMod κ) - (m : ZMod κ)).val
    have hj_lt : j < κ := ZMod.val_lt _
    have hj_mod : (m : ZMod κ) + (j : ZMod κ) = (fcaBlinkColor κ : ZMod κ) := by
      simp only [j, ZMod.natCast_zmod_val, add_sub_cancel]
    have hXu : fcaTrajectory G κ X₀ (s + j) u = (fcaBlinkColor κ : ZMod κ) := by
      rw [← fcaIntLift_mod_eq G hκ1 a X₀ (s + j) u, hshift j hj_lt.le u, hu_eq,
        Int.cast_add, Int.cast_natCast, hj_mod]
    have hXv : fcaTrajectory G κ X₀ (s + j) v = ((fcaBlinkColor κ + δ : ℕ) : ZMod κ) := by
      have hv_eq : fcaIntLift G κ a X₀ (s + j) v = m + j + δ := by
        rw [hshift j hj_lt.le v]; linarith
      rw [← fcaIntLift_mod_eq G hκ1 a X₀ (s + j) v, hv_eq]; push_cast; rw [hj_mod]
    have hbδ_lt : fcaBlinkColor κ + δ < κ := by
      have := two_mul_fcaBlinkColor_lt hκ1; omega
    have hv_val : fcaBlinkColor κ < (fcaTrajectory G κ X₀ (s + j) v).val := by
      rw [hXv, ZMod.val_natCast_of_lt hbδ_lt]; omega
    exact hex j hj_lt v ⟨hv_val, u, hadj.symm, hXu⟩

/-- Finite-time synchronization on any finite connected graph with $\kappa \ge 3$: if $X_{t_0}$
lies in an arc of base $a$ and span $d$ satisfying $2d < \kappa$, then $X_t$ is synchronized for
all $t \ge t_0 + \kappa (|V| - 1) d$. -/
theorem isSynchronized_fcaTrajectory_of_halfCircle_span {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {κ d : ℕ} (hκ : 3 ≤ κ) (hd : 2 * d < κ)
    {X₀ : V → ZMod κ} {t₀ : ℕ} {a : ZMod κ}
    (hXt₀ : ∀ v : V, ∃ k ≤ d, fcaTrajectory G κ X₀ t₀ v = a + (k : ZMod κ))
    {t : ℕ} (ht : t₀ + κ * (Fintype.card V - 1) * d ≤ t) :
    IsSynchronized (fcaTrajectory G κ X₀ t) := by
  let _ : Nonempty V := hG.nonempty
  have hκ1 : 1 ≤ κ := by omega
  let Y₀ : V → ZMod κ := fcaTrajectory G κ X₀ t₀
  have hiter : ∀ q : ℕ, IsSynchronized (fcaTrajectory G κ Y₀ (κ * q)) ∨
      fcaLyapunov G κ a Y₀ (κ * q) + q ≤ fcaLyapunov G κ a Y₀ 0 := by
    intro q
    induction q with
    | zero => exact Or.inr (by simp)
    | succ q ih =>
      rcases ih with hsync | hbound
      · exact Or.inl (hsync.fcaTrajectory (by nlinarith))
      · by_cases hsync : IsSynchronized (fcaTrajectory G κ Y₀ (κ * q))
        · exact Or.inl (hsync.fcaTrajectory (by nlinarith))
        · have hdrop :=
            fcaLyapunov_add_kappa_lt_of_not_isSynchronized hG.preconnected hκ hd hXt₀ hsync
          refine Or.inr ?_
          rw [Nat.mul_succ]; push_cast; linarith
  let q₀ : ℕ := (Fintype.card V - 1) * d
  have hsync_q₀ : IsSynchronized (fcaTrajectory G κ Y₀ (κ * q₀)) := by
    rcases hiter q₀ with hsync | hbound
    · exact hsync
    · have h0_le : fcaLyapunov G κ a Y₀ 0 ≤ q₀ := by
        simpa [q₀, Nat.cast_mul] using fcaLyapunov_zero_le G hd hXt₀
      have hnonneg := fcaLyapunov_nonneg G κ a Y₀ (κ * q₀)
      have hzero : fcaLyapunov G κ a Y₀ (κ * q₀) = 0 := by omega
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr (fcaIntLiftMin_le G κ a Y₀ (κ * q₀) v)).mp hzero
      refine (isSynchronized_def _).mpr fun u v ↦ ?_
      rw [← fcaIntLift_mod_eq G hκ1 a Y₀ (κ * q₀) u, ← fcaIntLift_mod_eq G hκ1 a Y₀ (κ * q₀) v,
        sub_eq_zero.mp (hall_zero u (Finset.mem_univ u)),
        sub_eq_zero.mp (hall_zero v (Finset.mem_univ v))]
  have hsync_base : IsSynchronized (fcaTrajectory G κ X₀ (t₀ + κ * (Fintype.card V - 1) * d)) := by
    simpa only [fcaTrajectory_add, q₀, mul_assoc] using hsync_q₀
  exact hsync_base.fcaTrajectory ht

/-- Finite-time synchronization on any finite connected graph with $\kappa \ge 3$: if $X_{t_0}$ is
discrete open half-circle concentrated, then $X_t$ is synchronized for all
$t \ge t_0 + \kappa (|V| - 1) b(\kappa)$. -/
theorem isSynchronized_fcaTrajectory_of_isDiscreteHalfCircle {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {κ : ℕ} (hκ : 3 ≤ κ)
    {X₀ : V → ZMod κ} {t₀ : ℕ} (hXt₀ : IsDiscreteHalfCircle (fcaTrajectory G κ X₀ t₀))
    {t : ℕ} (ht : t₀ + κ * (Fintype.card V - 1) * fcaBlinkColor κ ≤ t) :
    IsSynchronized (fcaTrajectory G κ X₀ t) := by
  obtain ⟨a, d, hd, hX⟩ := (isDiscreteHalfCircle_def _).mp hXt₀
  have hdb : d ≤ fcaBlinkColor κ := by rw [fcaBlinkColor]; omega
  exact isSynchronized_fcaTrajectory_of_halfCircle_span hG hκ hd hX
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hdb) t₀).trans ht)

/-- Every Firefly Cellular Automaton trajectory on a finite connected graph ($\kappa \ge 3$) that
enters `PaperLib.Dynamics.IsDiscreteHalfCircle` at some time $t_0$ eventually synchronizes. -/
theorem isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {κ : ℕ} (hκ : 3 ≤ κ)
    {X₀ : V → ZMod κ} {t₀ : ℕ} (hXt₀ : IsDiscreteHalfCircle (fcaTrajectory G κ X₀ t₀)) :
    IsEventuallySynchronized (fcaTrajectory G κ X₀) := by
  cases nonempty_fintype V
  exact ⟨t₀ + κ * (Fintype.card V - 1) * fcaBlinkColor κ, fun _ ht ↦
    isSynchronized_fcaTrajectory_of_isDiscreteHalfCircle hG hκ hXt₀ ht⟩

end HalfCircle

/-! ### Periodic non-synchronizing traveling waves on cycle graphs -/

section CycleWave

/-- Length-$(\kappa + 1)$ traveling-wave color template repeating
$(0, 1, \dots, b(\kappa), b(\kappa) + 1, b(\kappa) + 1, b(\kappa) + 2, \dots, \kappa - 1)$ on
`ZMod κ`. -/
@[expose] def fcaCycleWaveTemplate (κ r : ℕ) : ZMod κ :=
  if r ≤ fcaBlinkColor κ + 1 then (r : ZMod κ) else ((r - 1 : ℕ) : ZMod κ)

/-- Definitional unfolding of `PaperLib.Dynamics.fcaCycleWaveTemplate`. -/
theorem fcaCycleWaveTemplate_def (κ r : ℕ) :
    fcaCycleWaveTemplate κ r =
      if r ≤ fcaBlinkColor κ + 1 then (r : ZMod κ) else ((r - 1 : ℕ) : ZMod κ) := rfl

/-- Periodic traveling-wave initial coloring $X_0(i) = w(i \bmod (\kappa + 1))$ on `Fin N`. -/
@[expose] def fcaCycleWaveInit (κ N : ℕ) (i : Fin N) : ZMod κ :=
  fcaCycleWaveTemplate κ (i.val % (κ + 1))

/-- Definitional unfolding of `PaperLib.Dynamics.fcaCycleWaveInit`. -/
theorem fcaCycleWaveInit_def (κ N : ℕ) :
    fcaCycleWaveInit κ N = fun i : Fin N ↦ fcaCycleWaveTemplate κ (i.val % (κ + 1)) := rfl

@[simp, grind =]
theorem fcaCycleWaveInit_apply (κ N : ℕ) (i : Fin N) :
    fcaCycleWaveInit κ N i = fcaCycleWaveTemplate κ (i.val % (κ + 1)) := rfl

private lemma val_fcaCycleWaveTemplate {κ r : ℕ} (hκ : 3 ≤ κ) (hr : r ≤ κ) :
    (fcaCycleWaveTemplate κ r).val = if r ≤ fcaBlinkColor κ + 1 then r else r - 1 := by
  have := fcaBlinkColor_add_one_lt hκ
  rw [fcaCycleWaveTemplate]; split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

private lemma fcaCycleWaveTemplate_eq_blink_iff {κ r : ℕ} (hκ : 3 ≤ κ) (hr : r ≤ κ) :
    fcaCycleWaveTemplate κ r = (fcaBlinkColor κ : ZMod κ) ↔ r = fcaBlinkColor κ := by
  have : NeZero κ := ⟨by omega⟩
  rw [← (ZMod.val_injective κ).eq_iff, val_fcaCycleWaveTemplate hκ hr, val_natCast_fcaBlinkColor]
  split_ifs <;> omega

private lemma fcaBlinkColor_lt_val_fcaCycleWaveTemplate_iff {κ r : ℕ} (hκ : 3 ≤ κ) (hr : r ≤ κ) :
    fcaBlinkColor κ < (fcaCycleWaveTemplate κ r).val ↔ fcaBlinkColor κ + 1 ≤ r := by
  rw [val_fcaCycleWaveTemplate hκ hr]; split_ifs <;> omega

private lemma fin_add_one_eq {n : ℕ} (u : Fin (n + 2)) :
    (⟨(u.val + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = u + 1 := by
  ext; simp [Fin.add_def]

private def cycleGraphShiftIso {N : ℕ} (hN : 2 ≤ N) :
    SimpleGraph.cycleGraph N ≃g SimpleGraph.cycleGraph N where
  toFun i := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext; dsimp only
    rw [show (i.val + 1) % N + N - 1 = (i.val + 1) % N + (N - 1) by omega, Nat.mod_add_mod,
      show i.val + 1 + (N - 1) = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; dsimp only
    rw [show (i.val + N - 1) % N + 1 = (i.val + N - 1) % N + 1 % N by
        rw [Nat.mod_eq_of_lt (by omega : 1 < N)],
      ← Nat.add_mod, show i.val + N - 1 + 1 = i.val + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  map_rel_iff' {u v} := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    change (SimpleGraph.cycleGraph (n + 2)).Adj
      ⟨(u.val + 1) % (n + 2), _⟩ ⟨(v.val + 1) % (n + 2), _⟩ ↔
      (SimpleGraph.cycleGraph (n + 2)).Adj u v
    rw [fin_add_one_eq u, fin_add_one_eq v, SimpleGraph.cycleGraph_adj,
      SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private lemma cycleGraph_adj_iff_prev_or_next {N : ℕ} (hN : 2 ≤ N) (i u : Fin N) :
    (SimpleGraph.cycleGraph N).Adj i u ↔
      u = ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ ∨
        u = ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hprev : i - 1 = ⟨(i.val + (n + 2) - 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
    apply add_right_cancel (b := (1 : Fin (n + 2)))
    rw [sub_add_cancel]; ext; simp only [Fin.add_def, Fin.val_one]
    rw [Nat.mod_add_mod, show i.val + (n + 2) - 1 + 1 = i.val + (n + 2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, hprev, ← fin_add_one_eq i]

private lemma fcaIsInhibited_fcaCycleWaveInit_iff {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) (i : Fin N) :
    fcaIsInhibited (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) i ↔
      i.val % (κ + 1) = fcaBlinkColor κ + 1 := by
  have hN4 : 4 ≤ N := by have := Nat.le_of_dvd hN hdvd; omega
  set r := i.val % (κ + 1)
  have hr_le : r ≤ κ := by have := Nat.mod_lt i.val (by omega : 0 < κ + 1); omega
  have hb1 := one_le_fcaBlinkColor hκ
  have hb2 := fcaBlinkColor_add_one_lt hκ
  have hnext_mod : ((i.val + 1) % N) % (κ + 1) = (r + 1) % (κ + 1) := by
    rw [Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod]
  have hprev_mod : ((i.val + N - 1) % N) % (κ + 1) = (r + κ) % (κ + 1) := by
    rw [Nat.mod_mod_of_dvd _ hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | _
      · simp at hN
      · omega
    have hmul : (κ + 1) * m = (κ + 1) + (κ + 1) * (m - 1) := by
      conv_lhs => rw [← Nat.add_sub_of_le hm1, add_comm 1 (m - 1), Nat.mul_add, mul_one, add_comm]
    rw [show i.val + (κ + 1) * m - 1 = i.val + κ + (κ + 1) * (m - 1) by omega,
      Nat.add_mul_mod_self_left, ← Nat.mod_add_mod]
  rw [fcaIsInhibited_def, fcaCycleWaveInit_apply,
    fcaBlinkColor_lt_val_fcaCycleWaveTemplate_iff hκ hr_le]
  refine ⟨fun ⟨_hr_ge, u, hadj, hu⟩ ↦ ?_, fun hr_eq ↦ ⟨by omega, ?_⟩⟩
  · rw [cycleGraph_adj_iff_prev_or_next (by omega) i u] at hadj
    rcases hadj with rfl | rfl
    · simp only [fcaCycleWaveInit_apply, hprev_mod] at hu
      have hrk_le : (r + κ) % (κ + 1) ≤ κ := by
        have := Nat.mod_lt (r + κ) (by omega : 0 < κ + 1); omega
      rw [fcaCycleWaveTemplate_eq_blink_iff hκ hrk_le,
        show r + κ = (r - 1) + (κ + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hu
      omega
    · simp only [fcaCycleWaveInit_apply, hnext_mod] at hu
      have hr1_le : (r + 1) % (κ + 1) ≤ κ := by
        have := Nat.mod_lt (r + 1) (by omega : 0 < κ + 1); omega
      rw [fcaCycleWaveTemplate_eq_blink_iff hκ hr1_le] at hu
      rcases eq_or_lt_of_le hr_le with hrek | hrlt
      · rw [hrek, Nat.mod_self] at hu; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
  · refine ⟨⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩,
      (cycleGraph_adj_iff_prev_or_next (by omega) i _).mpr (Or.inl rfl), ?_⟩
    simp only [fcaCycleWaveInit_apply, hprev_mod, hr_eq]
    rw [show fcaBlinkColor κ + 1 + κ = fcaBlinkColor κ + (κ + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), (fcaCycleWaveTemplate_eq_blink_iff hκ (by omega)).mpr rfl]

/-- One step of `PaperLib.Dynamics.fcaStep` on `SimpleGraph.cycleGraph N` ($\kappa \ge 3$,
$N \ge 1$, $(\kappa + 1) \mid N$) shifts `PaperLib.Dynamics.fcaCycleWaveInit` by one cyclic unit:
$X_1(i) = X_0((i + 1) \bmod N)$. -/
theorem fcaStep_fcaCycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) (i : Fin N) :
    fcaStep (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) i =
      fcaCycleWaveInit κ N ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  set r := i.val % (κ + 1)
  have hr_lt : r < κ + 1 := Nat.mod_lt _ (by omega)
  have hb2 := fcaBlinkColor_add_one_lt hκ
  have hnext_mod : ((i.val + 1) % N) % (κ + 1) = (r + 1) % (κ + 1) := by
    rw [Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod]
  simp only [fcaCycleWaveInit_apply, hnext_mod]
  by_cases hr_eq : r = fcaBlinkColor κ + 1
  · rw [fcaStep_of_inhibited ((fcaIsInhibited_fcaCycleWaveInit_iff hκ hN hdvd i).mpr hr_eq),
      fcaCycleWaveInit_apply]
    change fcaCycleWaveTemplate κ r = fcaCycleWaveTemplate κ ((r + 1) % (κ + 1))
    have hnot : ¬ fcaBlinkColor κ + 2 ≤ fcaBlinkColor κ + 1 := by omega
    rw [hr_eq, Nat.mod_eq_of_lt (by omega : fcaBlinkColor κ + 1 + 1 < κ + 1),
      fcaCycleWaveTemplate, fcaCycleWaveTemplate]
    simp only [le_refl, hnot, ↓reduceIte]; rfl
  · have hninh : ¬ fcaIsInhibited (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) i :=
      fun h ↦ hr_eq ((fcaIsInhibited_fcaCycleWaveInit_iff hκ hN hdvd i).mp h)
    rw [fcaStep_of_not_inhibited hninh, fcaCycleWaveInit_apply]
    change fcaCycleWaveTemplate κ r + 1 = fcaCycleWaveTemplate κ ((r + 1) % (κ + 1))
    by_cases hr_le : r ≤ fcaBlinkColor κ
    · have h1 : r ≤ fcaBlinkColor κ + 1 := by omega
      have h2 : r + 1 ≤ fcaBlinkColor κ + 1 := by omega
      rw [Nat.mod_eq_of_lt (by omega : r + 1 < κ + 1), fcaCycleWaveTemplate, fcaCycleWaveTemplate]
      simp only [h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    · by_cases hr_ek : r = κ
      · have hnot : ¬ κ ≤ fcaBlinkColor κ + 1 := by omega
        have hcast : ((κ - 1 : ℕ) : ZMod κ) + 1 = ((κ - 1 + 1 : ℕ) : ZMod κ) := by push_cast; rfl
        rw [hr_ek, Nat.mod_self, fcaCycleWaveTemplate, fcaCycleWaveTemplate]
        simp only [hnot, Nat.zero_le, ↓reduceIte, Nat.cast_zero, hcast,
          show κ - 1 + 1 = κ by omega, ZMod.natCast_self]
      · have hnot1 : ¬ r ≤ fcaBlinkColor κ + 1 := by omega
        have hnot2 : ¬ r + 1 ≤ fcaBlinkColor κ + 1 := by omega
        have hcast : ((r - 1 : ℕ) : ZMod κ) + 1 = ((r - 1 + 1 : ℕ) : ZMod κ) := by push_cast; rfl
        rw [Nat.mod_eq_of_lt (by omega : r + 1 < κ + 1), fcaCycleWaveTemplate,
          fcaCycleWaveTemplate]
        simp only [hnot1, hnot2, ↓reduceIte, hcast,
          show r - 1 + 1 = r by omega, show r + 1 - 1 = r by omega]

/-- Along `SimpleGraph.cycleGraph N` ($\kappa \ge 3$, $N \ge 1$, $(\kappa + 1) \mid N$),
`PaperLib.Dynamics.fcaCycleWaveInit` propagates as a rigid traveling wave
$X_t(i) = X_0((i + t) \bmod N)$ for every $t \in \mathbb{N}$ and $i \in \mathrm{Fin}(N)$. -/
theorem fcaTrajectory_fcaCycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) (t : ℕ) (i : Fin N) :
    fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t i =
      fcaCycleWaveInit κ N ⟨(i.val + t) % N, Nat.mod_lt _ hN⟩ := by
  have hN2 : 2 ≤ N := by have := Nat.le_of_dvd hN hdvd; omega
  induction t generalizing i with
  | zero =>
    rw [fcaTrajectory_zero]; congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    have hstep_eq : fcaStep (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) =
        fcaCycleWaveInit κ N ∘ cycleGraphShiftIso hN2 :=
      funext (fcaStep_fcaCycleWaveInit hκ hN hdvd)
    have hiter : fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) (t + 1) =
        fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t ∘
          cycleGraphShiftIso hN2 := by
      rw [fcaTrajectory_def, Function.iterate_succ_apply, ← fcaTrajectory_def, hstep_eq,
        fcaTrajectory_comp_iso]
    rw [hiter, Function.comp_apply, ih]; congr 1; ext
    simp [cycleGraphShiftIso, Nat.mod_add_mod, add_assoc, add_comm 1 t]

/-- Step-shift relation $X_{t+1}(i) = X_t((i + 1) \bmod N)$ for the cycle traveling wave. -/
theorem fcaTrajectory_succ_fcaCycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) (t : ℕ) (i : Fin N) :
    fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) (t + 1) i =
      fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t
        ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  rw [fcaTrajectory_fcaCycleWaveInit hκ hN hdvd, fcaTrajectory_fcaCycleWaveInit hκ hN hdvd]
  congr 1; ext; simp [Nat.mod_add_mod, add_assoc, add_comm 1 t]

/-- The cycle traveling-wave trajectory is $(\kappa + 1)$-periodic:
$X_{t + \kappa + 1} = X_t$ for all $t \in \mathbb{N}$. -/
theorem fcaTrajectory_fcaCycleWaveInit_periodic {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) (t : ℕ) :
    fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) (t + κ + 1) =
      fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t := by
  ext i
  rw [fcaTrajectory_fcaCycleWaveInit hκ hN hdvd, fcaTrajectory_fcaCycleWaveInit hκ hN hdvd,
    fcaCycleWaveInit_apply, fcaCycleWaveInit_apply, Nat.mod_mod_of_dvd _ hdvd,
    Nat.mod_mod_of_dvd _ hdvd, show i.val + (t + κ + 1) = i.val + t + (κ + 1) by omega,
    Nat.add_mod_right]

/-- At every discrete time $t \in \mathbb{N}$, the cycle traveling wave is not synchronized. -/
theorem not_isSynchronized_fcaTrajectory_fcaCycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) (t : ℕ) :
    ¬ IsSynchronized (fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t) := by
  have hN4 : 4 ≤ N := by have := Nat.le_of_dvd hN hdvd; omega
  intro hsync
  let i₀ : Fin N := ⟨(N - t % N) % N, Nat.mod_lt _ hN⟩
  let i₁ : Fin N := ⟨(N - t % N + 1) % N, Nat.mod_lt _ hN⟩
  have hdiv := Nat.div_add_mod t N
  have hlt := Nat.mod_lt t hN
  have h0 : (i₀.val + t) % N = 0 := by
    rw [Nat.mod_add_mod, show N - t % N + t = N * (t / N) + N by omega, ← Nat.mul_succ,
      Nat.mul_mod_right]
  have h1 : (i₁.val + t) % N = 1 := by
    rw [Nat.mod_add_mod, show N - t % N + 1 + t = 1 + (N * (t / N) + N) by omega,
      ← Nat.mul_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hXi₀ : fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t i₀ = 0 := by
    rw [fcaTrajectory_fcaCycleWaveInit hκ hN hdvd]
    simp only [fcaCycleWaveInit_apply, h0, Nat.zero_mod, fcaCycleWaveTemplate, Nat.zero_le,
      ↓reduceIte, Nat.cast_zero]
  have hXi₁ : fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N) t i₁ = 1 := by
    have h1_le : 1 ≤ fcaBlinkColor κ + 1 := by omega
    rw [fcaTrajectory_fcaCycleWaveInit hκ hN hdvd]
    simp only [fcaCycleWaveInit_apply, h1, Nat.mod_eq_of_lt (by omega : 1 < κ + 1),
      fcaCycleWaveTemplate, h1_le, ↓reduceIte, Nat.cast_one]
  have : Fact (1 < κ) := ⟨by omega⟩
  exact zero_ne_one (hXi₀ ▸ hXi₁ ▸ (isSynchronized_def _).mp hsync i₀ i₁)

/-- The cycle traveling wave never eventually synchronizes under
`PaperLib.Dynamics.fcaTrajectory`. -/
theorem not_isEventuallySynchronized_fcaCycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) :
    ¬ IsEventuallySynchronized
        (fcaTrajectory (SimpleGraph.cycleGraph N) κ (fcaCycleWaveInit κ N)) :=
  fun ⟨S, hS⟩ ↦ not_isSynchronized_fcaTrajectory_fcaCycleWaveInit hκ hN hdvd S (hS S le_rfl)

/-- `PaperLib.Dynamics.fcaCycleWaveInit` is not discrete open half-circle concentrated on any cycle
of length $N \ge 1$ divisible by $\kappa + 1$ ($\kappa \ge 3$). -/
theorem not_isDiscreteHalfCircle_fcaCycleWaveInit {κ N : ℕ} (hκ : 3 ≤ κ) (hN : 1 ≤ N)
    (hdvd : κ + 1 ∣ N) :
    ¬ IsDiscreteHalfCircle (fcaCycleWaveInit κ N) := by
  intro hhc
  have hconn : (SimpleGraph.cycleGraph N).Connected := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact SimpleGraph.connected_cycleGraph_add_one
  exact not_isEventuallySynchronized_fcaCycleWaveInit hκ hN hdvd
    (isEventuallySynchronized_fcaTrajectory_of_isDiscreteHalfCircle hconn hκ (t₀ := 0) hhc)

/-- $6$-periodic $5$-color Firefly Cellular Automaton traveling wave on `SimpleGraph.cycleGraph 30`
($m = 5$, $\kappa = 5$). -/
theorem fcaTrajectory_fcaCycleWaveInit_five_thirty_periodic (t : ℕ) :
    fcaTrajectory (SimpleGraph.cycleGraph 30) 5 (fcaCycleWaveInit 5 30) (t + 6) =
      fcaTrajectory (SimpleGraph.cycleGraph 30) 5 (fcaCycleWaveInit 5 30) t :=
  fcaTrajectory_fcaCycleWaveInit_periodic (by decide) (by decide) (by decide) t

/-- The $5$-color traveling wave on `SimpleGraph.cycleGraph 30` never eventually synchronizes. -/
theorem not_isEventuallySynchronized_fcaCycleWaveInit_five_thirty :
    ¬ IsEventuallySynchronized
        (fcaTrajectory (SimpleGraph.cycleGraph 30) 5 (fcaCycleWaveInit 5 30)) :=
  not_isEventuallySynchronized_fcaCycleWaveInit (by decide) (by decide) (by decide)

/-- The $5$-color traveling-wave initial state on `SimpleGraph.cycleGraph 30` is not discrete open
half-circle concentrated. -/
theorem not_isDiscreteHalfCircle_fcaCycleWaveInit_five_thirty :
    ¬ IsDiscreteHalfCircle (fcaCycleWaveInit 5 30) :=
  not_isDiscreteHalfCircle_fcaCycleWaveInit (by decide) (by decide) (by decide)

/-- $6$-periodic $5$-color Firefly Cellular Automaton traveling wave on
`SimpleGraph.cycleGraph 600` ($m = 100$, $\kappa = 5$). -/
theorem fcaTrajectory_fcaCycleWaveInit_five_sixHundred_periodic (t : ℕ) :
    fcaTrajectory (SimpleGraph.cycleGraph 600) 5 (fcaCycleWaveInit 5 600) (t + 6) =
      fcaTrajectory (SimpleGraph.cycleGraph 600) 5 (fcaCycleWaveInit 5 600) t :=
  fcaTrajectory_fcaCycleWaveInit_periodic (κ := 5) (N := 600) (by omega) (by omega) ⟨100, rfl⟩ t

/-- The $5$-color traveling wave on `SimpleGraph.cycleGraph 600` never eventually synchronizes. -/
theorem not_isEventuallySynchronized_fcaCycleWaveInit_five_sixHundred :
    ¬ IsEventuallySynchronized
        (fcaTrajectory (SimpleGraph.cycleGraph 600) 5 (fcaCycleWaveInit 5 600)) :=
  not_isEventuallySynchronized_fcaCycleWaveInit (κ := 5) (N := 600) (by omega) (by omega)
    ⟨100, rfl⟩

/-- The $5$-color traveling-wave initial state on `SimpleGraph.cycleGraph 600` is not discrete open
half-circle concentrated. -/
theorem not_isDiscreteHalfCircle_fcaCycleWaveInit_five_sixHundred :
    ¬ IsDiscreteHalfCircle (fcaCycleWaveInit 5 600) :=
  not_isDiscreteHalfCircle_fcaCycleWaveInit (κ := 5) (N := 600) (by omega) (by omega) ⟨100, rfl⟩

end CycleWave

end PaperLib.Dynamics
