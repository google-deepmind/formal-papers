module

public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Graph Kuramoto Dynamics and Half-Circle Synchronization

Continuous-time and forward-Euler Kuramoto coupled oscillator networks on finite undirected simple
graphs, proved under standard Lean axioms: weighted and uniform vector fields, ODE/Euler dynamics
and torus descents on `AddCircle (2 * Real.pi)`, global Lipschitz flow via `ODE.nonautFlowGlobal`,
rotating-frame reduction, phase conservation, continuous-time and forward-Euler half-circle
synchronization on connected graphs, and non-synchronizing twisted/splay equilibria on $K_n$
($n \ge 2$) and $C_n$ ($n \ge 3$). -/

public section

namespace PaperLib.Dynamics

open Finset (mem_univ sum_congr sum_add_distrib sum_sub_distrib sum_neg_distrib sum_mul mul_sum
  sum_comm sum_nonneg sum_nonpos sum_le_sum sum_le_sum_of_subset_of_nonneg sum_const single_le_sum
  inf'_le le_sup' le_inf'_iff sup'_le_iff sum_pair subset_univ mem_filter mem_erase
  abs_sum_le_sum_abs sum_filter add_sum_erase sum_eq_single sum_eq_zero sum_const_zero
  univ_nonempty card_univ)

private lemma exists_int_mul_two_pi_eq_sub {x y : ℝ}
    (h : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))) :
    ∃ m : ℤ, x = y + (m : ℝ) * (2 * Real.pi) := by
  have hsub : ((x - y : ℝ) : AddCircle (2 * Real.pi)) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hsub
  rw [zsmul_eq_mul] at hm; exact ⟨m, by linarith⟩
private lemma coe_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    ((x + (m : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.coe_add, ← zsmul_eq_mul, (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨m, rfl⟩,
    add_zero]
private lemma exists_lift_addCircle {V : Type*} (X : V → AddCircle (2 * Real.pi)) :
    ∃ θ : V → ℝ, X = fun w ↦ (θ w : AddCircle (2 * Real.pi)) := by
  choose θ hθ using fun w ↦ Quotient.exists_rep (X w); exact ⟨θ, funext fun w ↦ (hθ w).symm⟩
private lemma circle_rep_eq_add_int_mul_two_pi {V : Type*} (θ : V → ℝ) :
    ∃ m : V → ℤ, (fun w ↦ (Quotient.exists_rep (θ w : AddCircle (2 * Real.pi))).choose) =
      fun w ↦ θ w + (m w : ℝ) * (2 * Real.pi) := by
  choose m hm using fun w ↦ exists_int_mul_two_pi_eq_sub
    (Quotient.exists_rep (θ w : AddCircle (2 * Real.pi))).choose_spec; exact ⟨m, funext hm⟩
private lemma eq_mean_of_card_lt_two {V : Type*} [Fintype V] (hcard : ¬ 2 ≤ Fintype.card V)
    (θ : V → ℝ) (v : V) : θ v = (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ w := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have h1 : Fintype.card V = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge hcard)) (Fintype.card_pos_iff.mpr ⟨v⟩)
  have hsum : ∑ w : V, θ w = θ v :=
    sum_eq_single v (fun w _ h ↦ absurd (Subsingleton.elim w v) h) (fun h ↦ absurd (mem_univ v) h)
  simp [h1, hsum]

/-- Synchronization on `AddCircle p` iff pairwise phase differences lie in $p\mathbb{Z}$. -/
theorem isSynchronized_coe_addCircle_iff {V : Type*} {p : ℝ} (θ : V → ℝ) :
    IsSynchronized (fun v ↦ (θ v : AddCircle p)) ↔ ∀ u v : V, ∃ k : ℤ, θ u - θ v = p * k := by
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k ↦ by rw [zsmul_eq_mul, mul_comm, eq_comm]

/-! ### Definitions, symmetries, and forward-Euler dynamics -/

section Defs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open Classical in
/-- Weighted Kuramoto vector field $\omega_v + \sum_{u \sim v} w(v,u) \sin(\theta_u - \theta_v)$. -/
@[expose] noncomputable def weightedKuramotoVectorField (w : V → V → ℝ) (ω θ : V → ℝ) (v : V) :
    ℝ := ω v + ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0
/-- Function-level unfolding of `PaperLib.Dynamics.weightedKuramotoVectorField`. -/
theorem weightedKuramotoVectorField_def [DecidableRel G.Adj] (w : V → V → ℝ) (ω θ : V → ℝ) :
    weightedKuramotoVectorField G w ω θ =
      fun v ↦ ω v + ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0 := by
  ext v; simp only [weightedKuramotoVectorField]; congr 1
  exact sum_congr rfl fun u _ ↦ by split_ifs <;> rfl
/-- Pointwise evaluation of `PaperLib.Dynamics.weightedKuramotoVectorField`. -/
theorem weightedKuramotoVectorField_apply [DecidableRel G.Adj] (w : V → V → ℝ) (ω θ : V → ℝ)
    (v : V) : weightedKuramotoVectorField G w ω θ v =
      ω v + ∑ u : V, if G.Adj v u then w v u * Real.sin (θ u - θ v) else 0 :=
  congrFun (weightedKuramotoVectorField_def G w ω θ) v
/-- Neighborhood-sum form of `PaperLib.Dynamics.weightedKuramotoVectorField`. -/
@[simp] theorem weightedKuramotoVectorField_apply_neighborFinset [DecidableRel G.Adj]
    (w : V → V → ℝ) (ω θ : V → ℝ) (v : V) : weightedKuramotoVectorField G w ω θ v =
      ω v + ∑ u ∈ G.neighborFinset v, w v u * Real.sin (θ u - θ v) := by
  rw [weightedKuramotoVectorField_apply, ← sum_filter]; congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl; ext u; simp [SimpleGraph.mem_neighborFinset]
/-- `PaperLib.Dynamics.weightedKuramotoVectorField` is invariant under constant phase shifts. -/
@[simp] theorem weightedKuramotoVectorField_add_const (w : V → V → ℝ) (ω θ : V → ℝ) (c : ℝ) :
    weightedKuramotoVectorField G w ω (fun v ↦ θ v + c) =
      weightedKuramotoVectorField G w ω θ := by classical
  ext v; simp [weightedKuramotoVectorField_apply_neighborFinset]
/-- `PaperLib.Dynamics.weightedKuramotoVectorField` is invariant under $2\pi\mathbb{Z}$-shifts. -/
@[simp] theorem weightedKuramotoVectorField_add_int_mul_two_pi (w : V → V → ℝ) (ω θ : V → ℝ)
    (m : V → ℤ) : weightedKuramotoVectorField G w ω (fun v ↦ θ v + (m v : ℝ) * (2 * Real.pi)) =
      weightedKuramotoVectorField G w ω θ := by classical
  ext v; simp only [weightedKuramotoVectorField_apply_neighborFinset]; congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  rw [show θ u + (m u : ℝ) * (2 * Real.pi) - (θ v + (m v : ℝ) * (2 * Real.pi)) =
      (θ u - θ v) + ((m u - m v : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi]
/-- On synchronized states, `PaperLib.Dynamics.weightedKuramotoVectorField` reduces to $\omega$. -/
theorem weightedKuramotoVectorField_of_isSynchronized (w : V → V → ℝ) (ω : V → ℝ) {θ : V → ℝ}
    (hθ : IsSynchronized θ) : weightedKuramotoVectorField G w ω θ = ω := by classical
  ext v; simp [weightedKuramotoVectorField_apply_neighborFinset, hθ _ v]
/-- On circle-synchronized states, `weightedKuramotoVectorField` reduces to $\omega$. -/
theorem weightedKuramotoVectorField_of_isSynchronized_circle (w : V → V → ℝ) (ω : V → ℝ)
    {θ : V → ℝ} (hθ : IsSynchronized (fun v ↦ (θ v : AddCircle (2 * Real.pi)))) :
    weightedKuramotoVectorField G w ω θ = ω := by classical
  rw [isSynchronized_coe_addCircle_iff] at hθ; ext v
  simp only [weightedKuramotoVectorField_apply_neighborFinset]; rw [sum_eq_zero fun u _ ↦ by
    obtain ⟨k, hk⟩ := hθ u v; rw [show θ u - θ v = 0 + (k : ℝ) * (2 * Real.pi) by linarith,
      Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero], add_zero]
/-- `PaperLib.Dynamics.weightedKuramotoVectorField` is equivariant under graph isomorphisms. -/
theorem weightedKuramotoVectorField_comp_iso {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (w : V → V → ℝ) (ω θ : V → ℝ) :
    weightedKuramotoVectorField G' (fun u v ↦ w (f u) (f v)) (ω ∘ f) (θ ∘ f) =
      weightedKuramotoVectorField G w ω θ ∘ f := by classical
  ext v; simp only [Function.comp_apply, weightedKuramotoVectorField_apply]; congr 1
  refine Fintype.sum_equiv f.toEquiv _ _ fun u ↦ ?_
  by_cases h : G'.Adj v u <;> simp [h, f.map_adj_iff]
/-- Zero-frequency `PaperLib.Dynamics.weightedKuramotoVectorField` is an odd map in $\theta$. -/
theorem weightedKuramotoVectorField_neg_zero (w : V → V → ℝ) (θ : V → ℝ) :
    weightedKuramotoVectorField G w 0 (-θ) = -weightedKuramotoVectorField G w 0 θ := by classical
  ext v; simp only [Pi.neg_apply, weightedKuramotoVectorField_apply, Pi.zero_apply, zero_add,
    ← sum_neg_distrib]; refine sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> [rw [show -θ u - -θ v = -(θ u - θ v) by ring, Real.sin_neg, mul_neg]; simp]
/-- Symmetrized pairing identity for zero-frequency `weightedKuramotoVectorField`. -/
theorem sum_mul_weightedKuramotoVectorField_zero [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) (f θ : V → ℝ) :
    ∑ v : V, f v * weightedKuramotoVectorField G w 0 θ v =
      -(1 / 2 : ℝ) * ∑ v : V, ∑ u ∈ G.neighborFinset v,
        w v u * (f u - f v) * Real.sin (θ u - θ v) := by
  set S := ∑ v : V, ∑ u : V, if G.Adj v u then w v u * f v * Real.sin (θ u - θ v) else 0
  set T := ∑ v : V, ∑ u : V, if G.Adj v u then w v u * f u * Real.sin (θ u - θ v) else 0
  have h1 : ∑ v : V, f v * weightedKuramotoVectorField G w 0 θ v = S := sum_congr rfl fun v _ ↦ by
    rw [weightedKuramotoVectorField_apply, Pi.zero_apply, zero_add, mul_sum]
    exact sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  have hST : S = -T := by
    dsimp only [S, T]; rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun v _ ↦ ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun u _ ↦ ?_; by_cases h : G.Adj u v
    · simp only [h, h.symm, ↓reduceIte, hw u v, show θ v - θ u = -(θ u - θ v) by ring, Real.sin_neg]
      ring
    · simp [h, show ¬ G.Adj v u from fun h' ↦ h h'.symm]
  have hTS : T - S =
      ∑ v : V, ∑ u ∈ G.neighborFinset v, w v u * (f u - f v) * Real.sin (θ u - θ v) := by
    dsimp only [T, S]; rw [← sum_sub_distrib]; refine sum_congr rfl fun v _ ↦ ?_
    rw [← sum_sub_distrib]
    trans ∑ u ∈ Finset.univ.filter (G.Adj v), w v u * (f u - f v) * Real.sin (θ u - θ v)
    · rw [sum_filter]; exact sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    · exact sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  rw [h1, ← hTS, hST]; ring
/-- Under symmetric weights, the vertex sum of `weightedKuramotoVectorField` is $\sum \omega_v$. -/
theorem sum_weightedKuramotoVectorField {w : V → V → ℝ} (hw : ∀ u v : V, w u v = w v u)
    (ω θ : V → ℝ) : ∑ v : V, weightedKuramotoVectorField G w ω θ v = ∑ v : V, ω v := by classical
  have h0 := sum_mul_weightedKuramotoVectorField_zero G hw (fun _ ↦ (1 : ℝ)) θ
  simp only [one_mul, sub_self, mul_zero, zero_mul, sum_const_zero] at h0
  rw [show ∑ v : V, weightedKuramotoVectorField G w ω θ v =
      (∑ v : V, ω v) + ∑ v : V, weightedKuramotoVectorField G w 0 θ v by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ ↦ by simp, h0, add_zero]
/-- Under symmetric weights, the sum of zero-frequency `weightedKuramotoVectorField` is $0$. -/
theorem sum_weightedKuramotoVectorField_zero {w : V → V → ℝ} (hw : ∀ u v : V, w u v = w v u)
    (θ : V → ℝ) : ∑ v : V, weightedKuramotoVectorField G w 0 θ v = 0 := by
  simpa using sum_weightedKuramotoVectorField G hw 0 θ
/-- Kuramoto vector field $\omega_v + \sum_{u \sim v} K \sin(\theta_u - \theta_v)$ on $G$. -/
@[expose] noncomputable def kuramotoVectorField (K : ℝ) (ω θ : V → ℝ) (v : V) : ℝ :=
  weightedKuramotoVectorField G (fun _ _ ↦ K) ω θ v
/-- Function-level unfolding of `PaperLib.Dynamics.kuramotoVectorField`. -/
theorem kuramotoVectorField_def (K : ℝ) [DecidableRel G.Adj] (ω θ : V → ℝ) :
    kuramotoVectorField G K ω θ =
      fun v ↦ ω v + ∑ u : V, if G.Adj v u then K * Real.sin (θ u - θ v) else 0 :=
  weightedKuramotoVectorField_def G (fun _ _ ↦ K) ω θ
/-- Pointwise evaluation of `PaperLib.Dynamics.kuramotoVectorField`. -/
theorem kuramotoVectorField_apply (K : ℝ) [DecidableRel G.Adj] (ω θ : V → ℝ) (v : V) :
    kuramotoVectorField G K ω θ v =
      ω v + ∑ u : V, if G.Adj v u then K * Real.sin (θ u - θ v) else 0 :=
  weightedKuramotoVectorField_apply G (fun _ _ ↦ K) ω θ v
/-- Neighborhood-sum form of `PaperLib.Dynamics.kuramotoVectorField` via `G.neighborFinset`. -/
@[simp] theorem kuramotoVectorField_apply_neighborFinset (K : ℝ) [DecidableRel G.Adj]
    (ω θ : V → ℝ) (v : V) : kuramotoVectorField G K ω θ v =
      ω v + ∑ u ∈ G.neighborFinset v, K * Real.sin (θ u - θ v) :=
  weightedKuramotoVectorField_apply_neighborFinset G (fun _ _ ↦ K) ω θ v
/-- `PaperLib.Dynamics.kuramotoVectorField` is invariant under uniform constant phase shifts. -/
@[simp] theorem kuramotoVectorField_add_const (K : ℝ) (ω θ : V → ℝ) (c : ℝ) :
    kuramotoVectorField G K ω (fun v ↦ θ v + c) = kuramotoVectorField G K ω θ :=
  weightedKuramotoVectorField_add_const G (fun _ _ ↦ K) ω θ c
/-- `PaperLib.Dynamics.kuramotoVectorField` is invariant under $2\pi\mathbb{Z}$-shifts. -/
@[simp] theorem kuramotoVectorField_add_int_mul_two_pi (K : ℝ) (ω θ : V → ℝ) (m : V → ℤ) :
    kuramotoVectorField G K ω (fun v ↦ θ v + (m v : ℝ) * (2 * Real.pi)) =
      kuramotoVectorField G K ω θ :=
  weightedKuramotoVectorField_add_int_mul_two_pi G (fun _ _ ↦ K) ω θ m
/-- On synchronized states, `PaperLib.Dynamics.kuramotoVectorField` reduces to $\omega$. -/
theorem kuramotoVectorField_of_isSynchronized (K : ℝ) (ω : V → ℝ) {θ : V → ℝ}
    (hθ : IsSynchronized θ) : kuramotoVectorField G K ω θ = ω :=
  weightedKuramotoVectorField_of_isSynchronized G (fun _ _ ↦ K) ω hθ
/-- `PaperLib.Dynamics.kuramotoVectorField` is equivariant under graph isomorphisms. -/
theorem kuramotoVectorField_comp_iso {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (K : ℝ) (ω θ : V → ℝ) :
    kuramotoVectorField G' K (ω ∘ f) (θ ∘ f) = kuramotoVectorField G K ω θ ∘ f :=
  weightedKuramotoVectorField_comp_iso f (fun _ _ ↦ K) ω θ
/-- The vertex sum of the zero-frequency Kuramoto vector field vanishes identically. -/
@[simp] theorem sum_kuramotoVectorField_zero (K : ℝ) (θ : V → ℝ) :
    ∑ v : V, kuramotoVectorField G K 0 θ v = 0 :=
  sum_weightedKuramotoVectorField_zero G (fun _ _ ↦ rfl) θ
/-- Predicate that $\theta : \mathbb{R} \to V \to \mathbb{R}$ solves the weighted Kuramoto ODE. -/
@[expose] def IsWeightedKuramotoSolution (w : V → V → ℝ) (ω : V → ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ v : V, HasDerivAt (fun s ↦ θ s v) (weightedKuramotoVectorField G w ω (θ t) v) t
/-- Predicate that $\theta : \mathbb{R} \to V \to \mathbb{R}$ solves the Kuramoto ODE. -/
@[expose] def IsKuramotoSolution (K : ℝ) (ω : V → ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ v : V, HasDerivAt (fun s ↦ θ s v) (kuramotoVectorField G K ω (θ t) v) t
/-- Definitional unfolding of `PaperLib.Dynamics.IsKuramotoSolution`. -/
theorem isKuramotoSolution_def (K : ℝ) (ω : V → ℝ) (θ : ℝ → V → ℝ) :
    IsKuramotoSolution G K ω θ ↔
      ∀ t : ℝ, ∀ v : V, HasDerivAt (fun s ↦ θ s v) (kuramotoVectorField G K ω (θ t) v) t := Iff.rfl
/-- Coordinatewise vs vector-valued `HasDerivAt` for `PaperLib.Dynamics.IsKuramotoSolution`. -/
theorem isKuramotoSolution_iff_hasDerivAt (K : ℝ) (ω : V → ℝ) (θ : ℝ → V → ℝ) :
    IsKuramotoSolution G K ω θ ↔ ∀ t : ℝ, HasDerivAt θ (kuramotoVectorField G K ω (θ t)) t := by
  simp only [isKuramotoSolution_def, hasDerivAt_pi]
/-- Zero-drift forward-Euler Kuramoto update map $E_{G, K, h}$. -/
@[expose] noncomputable def kuramotoEulerStep (K : ℝ) (h : ℝ) (θ : V → ℝ) (v : V) : ℝ :=
  θ v + h * kuramotoVectorField G K 0 θ v
/-- Function-level unfolding of `PaperLib.Dynamics.kuramotoEulerStep`. -/
theorem kuramotoEulerStep_def (K : ℝ) [DecidableRel G.Adj] (h : ℝ) (θ : V → ℝ) :
    kuramotoEulerStep G K h θ =
      fun v ↦ θ v + h * ∑ u : V, if G.Adj v u then K * Real.sin (θ u - θ v) else 0 := by
  ext v; rw [kuramotoEulerStep, kuramotoVectorField_apply]; simp
/-- Neighborhood-sum evaluation of `PaperLib.Dynamics.kuramotoEulerStep` via `G.neighborFinset`. -/
@[simp] theorem kuramotoEulerStep_apply_neighborFinset (K : ℝ) [DecidableRel G.Adj] (h : ℝ)
    (θ : V → ℝ) (v : V) : kuramotoEulerStep G K h θ v =
      θ v + h * ∑ u ∈ G.neighborFinset v, K * Real.sin (θ u - θ v) := by simp [kuramotoEulerStep]
/-- Uniform constant phase shifts commute with `PaperLib.Dynamics.kuramotoEulerStep`. -/
theorem kuramotoEulerStep_add_const (K : ℝ) (h : ℝ) (θ : V → ℝ) (c : ℝ) :
    kuramotoEulerStep G K h (fun v ↦ θ v + c) = fun v ↦ kuramotoEulerStep G K h θ v + c := by
  ext v; rw [kuramotoEulerStep, kuramotoEulerStep, kuramotoVectorField_add_const]; ring
/-- Vertexwise $2\pi\mathbb{Z}$-shifts commute with `PaperLib.Dynamics.kuramotoEulerStep`. -/
theorem kuramotoEulerStep_add_int_mul_two_pi (K : ℝ) (h : ℝ) (θ : V → ℝ) (m : V → ℤ) :
    kuramotoEulerStep G K h (fun v ↦ θ v + (m v : ℝ) * (2 * Real.pi)) =
      fun v ↦ kuramotoEulerStep G K h θ v + (m v : ℝ) * (2 * Real.pi) := by
  ext v; rw [kuramotoEulerStep, kuramotoEulerStep, kuramotoVectorField_add_int_mul_two_pi]; ring
/-- Every synchronized configuration is fixed by `PaperLib.Dynamics.kuramotoEulerStep`. -/
theorem kuramotoEulerStep_of_isSynchronized (K : ℝ) (h : ℝ) {θ : V → ℝ}
    (hθ : IsSynchronized θ) : kuramotoEulerStep G K h θ = θ := by
  ext v; simp [kuramotoEulerStep, kuramotoVectorField_of_isSynchronized G K 0 hθ]
/-- Synchronization is preserved by `PaperLib.Dynamics.kuramotoEulerStep`. -/
theorem IsSynchronized.kuramotoEulerStep (K : ℝ) (h : ℝ) {θ : V → ℝ} (hθ : IsSynchronized θ) :
    IsSynchronized (kuramotoEulerStep G K h θ) := by
  rw [kuramotoEulerStep_of_isSynchronized G K h hθ]; exact hθ
/-- `PaperLib.Dynamics.kuramotoEulerStep` is equivariant under graph isomorphisms. -/
theorem kuramotoEulerStep_comp_iso {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (K h : ℝ) (θ : V → ℝ) :
    kuramotoEulerStep G' K h (θ ∘ f) = kuramotoEulerStep G K h θ ∘ f := by
  ext v; simp only [Function.comp_apply, kuramotoEulerStep]
  simpa using congrArg (fun x ↦ θ (f v) + h * x) (congrFun (kuramotoVectorField_comp_iso f K 0 θ) v)
/-- `PaperLib.Dynamics.kuramotoEulerStep` conserves total phase $\sum_{v \in V} \theta(v)$. -/
@[simp] theorem sum_kuramotoEulerStep (K : ℝ) (h : ℝ) (θ : V → ℝ) :
    ∑ v : V, kuramotoEulerStep G K h θ v = ∑ v : V, θ v := by
  simp [kuramotoEulerStep, sum_add_distrib, ← mul_sum]
/-- Forward-Euler Kuramoto trajectory $k \mapsto E_{G, K, h}^k(\theta_0)$. -/
@[expose] noncomputable def kuramotoEulerTrajectory (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    V → ℝ := (kuramotoEulerStep G K h)^[k] θ₀
/-- Definitional unfolding of `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem kuramotoEulerTrajectory_def (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    kuramotoEulerTrajectory G K h θ₀ k = (kuramotoEulerStep G K h)^[k] θ₀ := rfl
@[simp, grind =] theorem kuramotoEulerTrajectory_zero (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) :
    kuramotoEulerTrajectory G K h θ₀ 0 = θ₀ := rfl
@[simp, grind =] theorem kuramotoEulerTrajectory_succ (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    kuramotoEulerTrajectory G K h θ₀ (k + 1) =
      kuramotoEulerStep G K h (kuramotoEulerTrajectory G K h θ₀ k) :=
  Function.iterate_succ_apply' (kuramotoEulerStep G K h) k θ₀
/-- Semigroup property of `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem kuramotoEulerTrajectory_add (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) (m k : ℕ) :
    kuramotoEulerTrajectory G K h θ₀ (m + k) =
      kuramotoEulerTrajectory G K h (kuramotoEulerTrajectory G K h θ₀ m) k := by
  rw [kuramotoEulerTrajectory_def, add_comm, Function.iterate_add_apply]; rfl
/-- `PaperLib.Dynamics.kuramotoEulerTrajectory` is equivariant under graph isomorphisms. -/
theorem kuramotoEulerTrajectory_comp_iso {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (K h : ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    kuramotoEulerTrajectory G' K h (θ₀ ∘ f) k = kuramotoEulerTrajectory G K h θ₀ k ∘ f := by
  induction k with | zero => rfl | succ k ih =>
    rw [kuramotoEulerTrajectory_succ, kuramotoEulerTrajectory_succ, ih, kuramotoEulerStep_comp_iso]
/-- Total phase conservation along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
@[simp] theorem sum_kuramotoEulerTrajectory (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    ∑ v : V, kuramotoEulerTrajectory G K h θ₀ k v = ∑ v : V, θ₀ v := by
  induction k with | zero => rfl | succ k ih =>
    rw [kuramotoEulerTrajectory_succ, sum_kuramotoEulerStep, ih]
/-- Synchronization is forward-invariant along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem IsSynchronized.kuramotoEulerTrajectory (K : ℝ) (h : ℝ) {θ₀ : V → ℝ}
    (hθ₀ : IsSynchronized θ₀) (k : ℕ) : IsSynchronized (kuramotoEulerTrajectory G K h θ₀ k) := by
  induction k with | zero => exact hθ₀ | succ k ih =>
    rw [kuramotoEulerTrajectory_succ]; exact ih.kuramotoEulerStep G K h
/-- Synchronization indicator convergence along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem tendsto_syncIndicator_kuramotoEulerTrajectory (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) :
    Filter.Tendsto (fun T ↦ syncIndicator (kuramotoEulerTrajectory G K h θ₀ T))
      Filter.atTop (nhds (eventuallySyncIndicator (kuramotoEulerTrajectory G K h θ₀))) :=
  tendsto_syncIndicator_atTop fun k hk ↦ by
    rw [kuramotoEulerTrajectory_succ]; exact hk.kuramotoEulerStep G K h
/-- Torus descent $\overline{E}_{G, K, h}$ of the forward-Euler Kuramoto update map. -/
@[expose] noncomputable def kuramotoEulerStepCircle (K : ℝ) (h : ℝ)
    (X : V → AddCircle (2 * Real.pi)) (v : V) : AddCircle (2 * Real.pi) :=
  (kuramotoEulerStep G K h (fun w ↦ (Quotient.exists_rep (X w)).choose) v : AddCircle (2 * Real.pi))
/-- `PaperLib.Dynamics.kuramotoEulerStepCircle` commutes with circle projection. -/
@[simp] theorem kuramotoEulerStepCircle_coe (K : ℝ) (h : ℝ) (θ : V → ℝ) (v : V) :
    kuramotoEulerStepCircle G K h (fun w ↦ (θ w : AddCircle (2 * Real.pi))) v =
      (kuramotoEulerStep G K h θ v : AddCircle (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := circle_rep_eq_add_int_mul_two_pi θ; unfold kuramotoEulerStepCircle
  rw [hm, kuramotoEulerStep_add_int_mul_two_pi, coe_add_int_mul_two_pi]
/-- Iterated torus forward-Euler Kuramoto trajectory on `AddCircle (2 * Real.pi)`. -/
@[expose] noncomputable def kuramotoEulerTrajectoryCircle (K : ℝ) (h : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) (k : ℕ) : V → AddCircle (2 * Real.pi) :=
  (kuramotoEulerStepCircle G K h)^[k] X₀
@[simp, grind =] theorem kuramotoEulerTrajectoryCircle_zero (K : ℝ) (h : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) : kuramotoEulerTrajectoryCircle G K h X₀ 0 = X₀ := rfl
@[simp, grind =] theorem kuramotoEulerTrajectoryCircle_succ (K : ℝ) (h : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) (k : ℕ) : kuramotoEulerTrajectoryCircle G K h X₀ (k + 1) =
      kuramotoEulerStepCircle G K h (kuramotoEulerTrajectoryCircle G K h X₀ k) :=
  Function.iterate_succ_apply' (kuramotoEulerStepCircle G K h) k X₀
/-- `PaperLib.Dynamics.kuramotoEulerTrajectoryCircle` commutes with projection to the circle. -/
@[simp] theorem kuramotoEulerTrajectoryCircle_coe (K : ℝ) (h : ℝ) (θ₀ : V → ℝ) (k : ℕ) (v : V) :
    kuramotoEulerTrajectoryCircle G K h (fun w ↦ (θ₀ w : AddCircle (2 * Real.pi))) k v =
      (kuramotoEulerTrajectory G K h θ₀ k v : AddCircle (2 * Real.pi)) := by
  induction k generalizing v with | zero => rfl | succ k ih =>
    rw [kuramotoEulerTrajectoryCircle_succ, kuramotoEulerTrajectory_succ,
      show kuramotoEulerTrajectoryCircle G K h (fun w ↦ (θ₀ w : AddCircle (2 * Real.pi))) k =
        fun w ↦ (kuramotoEulerTrajectory G K h θ₀ k w : AddCircle (2 * Real.pi)) from funext ih,
      kuramotoEulerStepCircle_coe]
/-- Synchronization is preserved along `PaperLib.Dynamics.kuramotoEulerTrajectoryCircle`. -/
theorem IsSynchronized.kuramotoEulerTrajectoryCircle (K : ℝ) (h : ℝ)
    {X₀ : V → AddCircle (2 * Real.pi)} (hX₀ : IsSynchronized X₀) (k : ℕ) :
    IsSynchronized (kuramotoEulerTrajectoryCircle G K h X₀ k) := by
  obtain ⟨c, hc⟩ := isSynchronized_iff_exists_const'.mp hX₀
  obtain ⟨r, rfl⟩ := Quotient.exists_rep c; rw [funext hc]; intro u v
  have hst := (isSynchronized_const (V := V) r).kuramotoEulerTrajectory G K h k u v
  rw [kuramotoEulerTrajectoryCircle_coe, kuramotoEulerTrajectoryCircle_coe, hst]
/-- Sync-indicator convergence along `PaperLib.Dynamics.kuramotoEulerTrajectoryCircle`. -/
theorem tendsto_syncIndicator_kuramotoEulerTrajectoryCircle (K : ℝ) (h : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) :
    Filter.Tendsto (fun T ↦ syncIndicator (kuramotoEulerTrajectoryCircle G K h X₀ T))
      Filter.atTop (nhds (eventuallySyncIndicator (kuramotoEulerTrajectoryCircle G K h X₀))) :=
  tendsto_syncIndicator_atTop fun k hk ↦ by
    rw [kuramotoEulerTrajectoryCircle_succ]
    simpa [kuramotoEulerTrajectoryCircle_succ] using hk.kuramotoEulerTrajectoryCircle G K h 1

end Defs

/-! ### Global Lipschitz flow, torus descent, rotating frame, and conservation -/

section Flow

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private lemma abs_sin_sub_sin_le_two_norm {V : Type*} [Fintype V] (θ η : V → ℝ) (u v : V) :
    |Real.sin (θ u - θ v) - Real.sin (η u - η v)| ≤ 2 * ‖θ - η‖ :=
  (Real.abs_sin_sub_sin_le _ _).trans <| by
    rw [show (θ u - θ v) - (η u - η v) = (θ u - η u) - (θ v - η v) by ring]
    have hu : |θ u - η u| ≤ ‖θ - η‖ := by simpa using norm_le_pi_norm (θ - η) u
    have hv : |θ v - η v| ≤ ‖θ - η‖ := by simpa using norm_le_pi_norm (θ - η) v
    exact (abs_sub _ _).trans (by linarith)
/-- Global Lipschitz bound for `PaperLib.Dynamics.weightedKuramotoVectorField`. -/
theorem weightedKuramotoVectorField_lipschitz (w : V → V → ℝ) (ω θ₁ θ₂ : V → ℝ) :
    ‖weightedKuramotoVectorField G w ω θ₁ - weightedKuramotoVectorField G w ω θ₂‖ ≤
      (2 * ∑ v : V, ∑ u : V, |w v u|) * ‖θ₁ - θ₂‖ := by classical
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun v ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, weightedKuramotoVectorField_apply,
    weightedKuramotoVectorField_apply, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (g := fun u ↦ |w v u| * (2 * ‖θ₁ - θ₂‖)) fun u _ ↦ ?_).trans ?_
  · split_ifs
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le_two_norm θ₁ θ₂ u v) (abs_nonneg _)
    · rw [sub_self, abs_zero]; positivity
  · rw [← sum_mul, ← mul_assoc, mul_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun v ↦ ∑ u : V, |w v u|) (fun _ _ ↦ by positivity) (mem_univ v)) (by positivity))
      (norm_nonneg _)
private lemma continuous_snd_weightedKuramotoVectorField (w : V → V → ℝ) (ω : V → ℝ) :
    Continuous (Function.uncurry fun _ : ℝ ↦ weightedKuramotoVectorField G w ω) :=
  ((LipschitzWith.of_dist_le_mul
    (K := (⟨2 * ∑ v : V, ∑ u : V, |w v u|, by positivity⟩ : NNReal)) fun θ₁ θ₂ ↦ by
      have hl := weightedKuramotoVectorField_lipschitz G w ω θ₁ θ₂
      rwa [← dist_eq_norm, ← dist_eq_norm] at hl).continuous).comp continuous_snd
/-- Global Lipschitz bound $2|K|\Delta_{\max}(G)$ for `PaperLib.Dynamics.kuramotoVectorField`. -/
theorem kuramotoVectorField_lipschitz (K : ℝ) [DecidableRel G.Adj] (ω : V → ℝ) :
    LipschitzWith ⟨2 * |K| * (G.maxDegree : ℝ), by positivity⟩ (kuramotoVectorField G K ω) := by
  refine LipschitzWith.of_dist_le_mul fun θ η ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr
    fun v ↦ ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, kuramotoVectorField_apply_neighborFinset,
    add_sub_add_left_eq_sub, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (g := fun _ ↦ 2 * |K| * ‖θ - η‖) fun u _ ↦ by
      rw [abs_mul]; nlinarith [abs_sin_sub_sin_le_two_norm θ η u v, abs_nonneg K]).trans <| by
      rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree v
      change _ ≤ 2 * |K| * (G.maxDegree : ℝ) * ‖θ - η‖
      nlinarith [mul_nonneg (abs_nonneg K) (norm_nonneg (θ - η))]
/-- Uniform supremum-norm bound on `PaperLib.Dynamics.kuramotoVectorField`. -/
theorem kuramotoVectorField_norm_le (K : ℝ) [DecidableRel G.Adj] (ω θ : V → ℝ) :
    ‖kuramotoVectorField G K ω θ‖ ≤ ‖ω‖ + |K| * (G.maxDegree : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun v ↦ ?_
  rw [Real.norm_eq_abs, kuramotoVectorField_apply_neighborFinset]
  have hω : |ω v| ≤ ‖ω‖ := by simpa using norm_le_pi_norm ω v
  have hsum : |∑ u ∈ G.neighborFinset v, K * Real.sin (θ u - θ v)| ≤ |K| * (G.maxDegree : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (g := fun _ ↦ |K|) fun u _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg K) (Real.abs_sin_le_one _)).trans <| by
      rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
      gcongr; exact_mod_cast G.degree_le_maxDegree v
  linarith [abs_add_le (ω v) (∑ u ∈ G.neighborFinset v, K * Real.sin (θ u - θ v))]
/-- Global weighted Kuramoto flow $\Phi_{G, w, \omega}(t, \theta_0)$ on $\mathbb{R}^V$. -/
noncomputable def weightedKuramotoFlow (w : V → V → ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) :
    V → ℝ := ODE.nonautFlowGlobal (fun _ ↦ weightedKuramotoVectorField G w ω) 0 θ₀ t
/-- At $t = 0$, `PaperLib.Dynamics.weightedKuramotoFlow` is the identity map. -/
@[simp] theorem weightedKuramotoFlow_zero (w : V → V → ℝ) (ω θ₀ : V → ℝ) :
    weightedKuramotoFlow G w ω 0 θ₀ = θ₀ := ODE.nonautFlowGlobal_init _ 0 θ₀
/-- Every trajectory of `weightedKuramotoFlow` solves the weighted Kuramoto ODE globally. -/
theorem hasDerivAt_weightedKuramotoFlow (w : V → V → ℝ) (ω θ₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedKuramotoFlow G w ω s θ₀)
      (weightedKuramotoVectorField G w ω (weightedKuramotoFlow G w ω t θ₀)) t :=
  ODE.hasDerivAt_nonautFlowGlobal (continuous_snd_weightedKuramotoVectorField G w ω)
    (fun _ ↦ weightedKuramotoVectorField_lipschitz G w ω) 0 θ₀ t
/-- Global solution property of `PaperLib.Dynamics.weightedKuramotoFlow`. -/
theorem weightedKuramotoFlow_isSolution (w : V → V → ℝ) (ω θ₀ : V → ℝ) :
    IsWeightedKuramotoSolution G w ω (fun t ↦ weightedKuramotoFlow G w ω t θ₀) := fun t ↦
  hasDerivAt_pi.mp (hasDerivAt_weightedKuramotoFlow G w ω θ₀ t)
/-- Global uniqueness on $\mathbb{R}$ for solutions of the weighted Kuramoto ODE from $\theta_0$. -/
theorem eq_weightedKuramotoFlow_of_hasDerivAt (w : V → V → ℝ) (ω : V → ℝ) {θ₀ : V → ℝ}
    {γ : ℝ → V → ℝ} (hγ0 : γ 0 = θ₀)
    (hγd : ∀ t : ℝ, HasDerivAt γ (weightedKuramotoVectorField G w ω (γ t)) t) (t : ℝ) :
    γ t = weightedKuramotoFlow G w ω t θ₀ :=
  ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_snd_weightedKuramotoVectorField G w ω)
    (fun _ ↦ weightedKuramotoVectorField_lipschitz G w ω) hγ0 hγd t
/-- Global uniqueness of weighted Kuramoto ODE solutions with value at $t_0 \in \mathbb{R}$. -/
theorem weightedKuramoto_solution_unique (w : V → V → ℝ) (ω : V → ℝ) {θ₁ θ₂ : ℝ → V → ℝ}
    {t₀ : ℝ} (h₁ : IsWeightedKuramotoSolution G w ω θ₁)
    (h₂ : IsWeightedKuramotoSolution G w ω θ₂) (heq : θ₁ t₀ = θ₂ t₀) : θ₁ = θ₂ := by
  have hd : ∀ (θ : ℝ → V → ℝ), IsWeightedKuramotoSolution G w ω θ → ∀ s : ℝ, HasDerivAt
      (fun r ↦ θ (r + t₀)) (weightedKuramotoVectorField G w ω (θ (s + t₀))) s := fun θ hθ s ↦ by
    simpa [Function.comp_def] using
      (hasDerivAt_pi.mpr (hθ (s + t₀))).scomp s ((hasDerivAt_id s).add_const t₀)
  ext t v
  have hs1 := eq_weightedKuramotoFlow_of_hasDerivAt G w ω (θ₀ := θ₁ t₀) (by simp) (hd θ₁ h₁)
    (t - t₀)
  have hs2 := eq_weightedKuramotoFlow_of_hasDerivAt G w ω (θ₀ := θ₁ t₀) (by simpa using heq.symm)
    (hd θ₂ h₂) (t - t₀)
  simpa [sub_add_cancel] using congrFun (hs1.trans hs2.symm) v
/-- Group law $\Phi_{s + t} = \Phi_s \circ \Phi_t$ of `PaperLib.Dynamics.weightedKuramotoFlow`. -/
theorem weightedKuramotoFlow_add (w : V → V → ℝ) (ω : V → ℝ) (s t : ℝ) (θ₀ : V → ℝ) :
    weightedKuramotoFlow G w ω (s + t) θ₀ =
      weightedKuramotoFlow G w ω s (weightedKuramotoFlow G w ω t θ₀) :=
  eq_weightedKuramotoFlow_of_hasDerivAt G w ω
    (γ := fun u ↦ weightedKuramotoFlow G w ω (u + t) θ₀) (by rw [zero_add]) (fun u ↦ by
      simpa [Function.comp_def] using (hasDerivAt_weightedKuramotoFlow G w ω θ₀ (u + t)).scomp u
        ((hasDerivAt_id u).add_const t)) s
/-- Every zero of `weightedKuramotoVectorField` is stationary under `weightedKuramotoFlow`. -/
theorem weightedKuramotoFlow_of_vectorField_eq_zero (w : V → V → ℝ) (ω : V → ℝ) {θ₀ : V → ℝ}
    (hθ : weightedKuramotoVectorField G w ω θ₀ = 0) (t : ℝ) :
    weightedKuramotoFlow G w ω t θ₀ = θ₀ :=
  (eq_weightedKuramotoFlow_of_hasDerivAt G w ω (γ := fun _ ↦ θ₀) rfl
    (fun s ↦ by rw [hθ]; exact hasDerivAt_const s θ₀) t).symm
/-- Constant-shift equivariance for `PaperLib.Dynamics.weightedKuramotoFlow`. -/
theorem weightedKuramotoFlow_add_const (w : V → V → ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) (c : ℝ) :
    weightedKuramotoFlow G w ω t (fun v ↦ θ₀ v + c) =
      fun v ↦ weightedKuramotoFlow G w ω t θ₀ v + c :=
  (eq_weightedKuramotoFlow_of_hasDerivAt G w ω
    (γ := fun s v ↦ weightedKuramotoFlow G w ω s θ₀ v + c) (by simp) (fun s ↦ by
      rw [weightedKuramotoVectorField_add_const]; exact hasDerivAt_pi.mpr fun v ↦
        (hasDerivAt_pi.mp (hasDerivAt_weightedKuramotoFlow G w ω θ₀ s) v).add_const c) t).symm
/-- Lattice equivariance for `PaperLib.Dynamics.weightedKuramotoFlow`. -/
theorem weightedKuramotoFlow_add_int_mul_two_pi (w : V → V → ℝ) (ω : V → ℝ) (t : ℝ)
    (θ₀ : V → ℝ) (m : V → ℤ) :
    weightedKuramotoFlow G w ω t (fun v ↦ θ₀ v + (m v : ℝ) * (2 * Real.pi)) =
      fun v ↦ weightedKuramotoFlow G w ω t θ₀ v + (m v : ℝ) * (2 * Real.pi) :=
  (eq_weightedKuramotoFlow_of_hasDerivAt G w ω
    (γ := fun s v ↦ weightedKuramotoFlow G w ω s θ₀ v + (m v : ℝ) * (2 * Real.pi)) (by simp)
    (fun s ↦ by rw [weightedKuramotoVectorField_add_int_mul_two_pi]; exact hasDerivAt_pi.mpr fun v ↦
        (hasDerivAt_pi.mp (hasDerivAt_weightedKuramotoFlow G w ω θ₀ s) v).add_const _) t).symm
/-- `PaperLib.Dynamics.weightedKuramotoFlow` is equivariant under graph isomorphisms. -/
theorem weightedKuramotoFlow_comp_iso {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (w : V → V → ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) :
    weightedKuramotoFlow G' (fun u v ↦ w (f u) (f v)) (ω ∘ f) t (θ₀ ∘ f) =
      weightedKuramotoFlow G w ω t θ₀ ∘ f :=
  (eq_weightedKuramotoFlow_of_hasDerivAt G' (fun u v ↦ w (f u) (f v)) (ω ∘ f)
    (γ := fun s ↦ weightedKuramotoFlow G w ω s θ₀ ∘ f) (by simp) (fun s ↦ hasDerivAt_pi.mpr fun v ↦
      by simpa only [Function.comp_apply, congrFun (weightedKuramotoVectorField_comp_iso f w ω
        (weightedKuramotoFlow G w ω s θ₀)) v] using
        weightedKuramotoFlow_isSolution G w ω θ₀ s (f v)) t).symm
/-- Total phase conservation along symmetric zero-frequency weighted Kuramoto solutions. -/
theorem sum_eq_of_isWeightedKuramotoSolution_zero {w : V → V → ℝ}
    (hw : ∀ u v : V, w u v = w v u) {ψ : ℝ → V → ℝ}
    (hψ : IsWeightedKuramotoSolution G w 0 ψ) (t t₀ : ℝ) : ∑ v : V, ψ t v = ∑ v : V, ψ t₀ v := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ ∑ v : V, ψ u v) 0 s := fun s ↦ by
    simpa [sum_weightedKuramotoVectorField_zero G hw] using
      HasDerivAt.fun_sum (u := Finset.univ) fun v _ ↦ hψ s v
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀
/-- Total phase conservation along zero-frequency `weightedKuramotoFlow`. -/
theorem sum_weightedKuramotoFlow_zero {w : V → V → ℝ} (hw : ∀ u v : V, w u v = w v u)
    (t : ℝ) (θ₀ : V → ℝ) : ∑ v : V, weightedKuramotoFlow G w 0 t θ₀ v = ∑ v : V, θ₀ v := by
  simpa using sum_eq_of_isWeightedKuramotoSolution_zero G hw
    (weightedKuramotoFlow_isSolution G w 0 θ₀) t 0
/-- Global one-parameter Kuramoto flow $\Phi_t(\theta_0)$ on $\mathbb{R}^V$. -/
noncomputable def kuramotoFlow (K : ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) : V → ℝ :=
  weightedKuramotoFlow G (fun _ _ ↦ K) ω t θ₀
/-- Global uniqueness of Kuramoto ODE solutions with a prescribed value at $t_0 \in \mathbb{R}$. -/
theorem kuramoto_solution_unique (K : ℝ) (ω : V → ℝ) {θ₁ θ₂ : ℝ → V → ℝ} {t₀ : ℝ}
    (h₁ : IsKuramotoSolution G K ω θ₁) (h₂ : IsKuramotoSolution G K ω θ₂) (heq : θ₁ t₀ = θ₂ t₀) :
    θ₁ = θ₂ := weightedKuramoto_solution_unique G (fun _ _ ↦ K) ω h₁ h₂ heq
/-- For every $\theta_0$, $t \mapsto \Phi_t(\theta_0)$ solves the Kuramoto ODE. -/
theorem kuramotoFlow_isKuramotoSolution (K : ℝ) (ω θ₀ : V → ℝ) :
    IsKuramotoSolution G K ω (fun t ↦ kuramotoFlow G K ω t θ₀) :=
  weightedKuramotoFlow_isSolution G (fun _ _ ↦ K) ω θ₀
private lemma kuramotoFlow_shift_isKuramotoSolution (K : ℝ) (ω : V → ℝ) (t₀ : ℝ) (θ₀ : V → ℝ) :
    IsKuramotoSolution G K ω (fun s ↦ kuramotoFlow G K ω (s - t₀) θ₀) := fun s v ↦ by
  simpa [Function.comp_def] using
    (kuramotoFlow_isKuramotoSolution G K ω θ₀ (s - t₀) v).scomp s ((hasDerivAt_id s).sub_const t₀)
/-- Global existence and uniqueness of the Kuramoto initial-value problem on all of $\mathbb{R}$. -/
theorem exists_unique_kuramotoSolution (K : ℝ) (ω : V → ℝ) (t₀ : ℝ) (θ₀ : V → ℝ) :
    ∃! θ : ℝ → V → ℝ, IsKuramotoSolution G K ω θ ∧ θ t₀ = θ₀ :=
  ⟨fun t ↦ kuramotoFlow G K ω (t - t₀) θ₀, ⟨kuramotoFlow_shift_isKuramotoSolution G K ω t₀ θ₀,
    by simp [kuramotoFlow]⟩, fun _ ⟨hη, hη0⟩ ↦ kuramoto_solution_unique G K ω (t₀ := t₀) hη
      (kuramotoFlow_shift_isKuramotoSolution G K ω t₀ θ₀) (hη0.trans (by simp [kuramotoFlow]))⟩
/-- At $t = 0$, `PaperLib.Dynamics.kuramotoFlow` is the identity map. -/
@[simp] theorem kuramotoFlow_zero (K : ℝ) (ω θ₀ : V → ℝ) : kuramotoFlow G K ω 0 θ₀ = θ₀ :=
  weightedKuramotoFlow_zero G (fun _ _ ↦ K) ω θ₀
/-- Group law $\Phi_{s + t} = \Phi_s \circ \Phi_t$ of `PaperLib.Dynamics.kuramotoFlow`. -/
theorem kuramotoFlow_add (K : ℝ) (ω : V → ℝ) (s t : ℝ) (θ₀ : V → ℝ) :
    kuramotoFlow G K ω (s + t) θ₀ = kuramotoFlow G K ω s (kuramotoFlow G K ω t θ₀) :=
  weightedKuramotoFlow_add G (fun _ _ ↦ K) ω s t θ₀
/-- Lattice equivariance $\Phi_t(\theta_0 + 2\pi m) = \Phi_t(\theta_0) + 2\pi m$. -/
theorem kuramotoFlow_add_int_mul_two_pi (K : ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) (m : V → ℤ) :
    kuramotoFlow G K ω t (fun v ↦ θ₀ v + (m v : ℝ) * (2 * Real.pi)) =
      fun v ↦ kuramotoFlow G K ω t θ₀ v + (m v : ℝ) * (2 * Real.pi) :=
  weightedKuramotoFlow_add_int_mul_two_pi G (fun _ _ ↦ K) ω t θ₀ m
/-- `PaperLib.Dynamics.kuramotoFlow` is equivariant under graph isomorphisms. -/
theorem kuramotoFlow_comp_iso {V' : Type*} [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (f : G' ≃g G) (K : ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) :
    kuramotoFlow G' K (ω ∘ f) t (θ₀ ∘ f) = kuramotoFlow G K ω t θ₀ ∘ f :=
  weightedKuramotoFlow_comp_iso f (fun _ _ ↦ K) ω t θ₀
/-- Global torus flow $\overline{\Phi}_t$ on `AddCircle (2 * Real.pi)`. -/
@[expose] noncomputable def kuramotoFlowCircle (K : ℝ) (ω : V → ℝ) (t : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) (v : V) : AddCircle (2 * Real.pi) :=
  (kuramotoFlow G K ω t (fun w ↦ (Quotient.exists_rep (X₀ w)).choose) v : AddCircle (2 * Real.pi))
/-- `PaperLib.Dynamics.kuramotoFlowCircle` commutes with circle projection. -/
@[simp] theorem kuramotoFlowCircle_coe (K : ℝ) (ω : V → ℝ) (t : ℝ) (θ₀ : V → ℝ) (v : V) :
    kuramotoFlowCircle G K ω t (fun w ↦ (θ₀ w : AddCircle (2 * Real.pi))) v =
      (kuramotoFlow G K ω t θ₀ v : AddCircle (2 * Real.pi)) := by
  obtain ⟨m, hm⟩ := circle_rep_eq_add_int_mul_two_pi θ₀; unfold kuramotoFlowCircle
  rw [hm, kuramotoFlow_add_int_mul_two_pi, coe_add_int_mul_two_pi]
/-- At $t = 0$, `PaperLib.Dynamics.kuramotoFlowCircle` is the identity map. -/
@[simp] theorem kuramotoFlowCircle_zero (K : ℝ) (ω : V → ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) : kuramotoFlowCircle G K ω 0 X₀ = X₀ := by
  obtain ⟨θ₀, rfl⟩ := exists_lift_addCircle X₀; ext v; simp [kuramotoFlowCircle_coe]
/-- One-parameter group law for `PaperLib.Dynamics.kuramotoFlowCircle`. -/
theorem kuramotoFlowCircle_add (K : ℝ) (ω : V → ℝ) (s t : ℝ)
    (X₀ : V → AddCircle (2 * Real.pi)) : kuramotoFlowCircle G K ω (s + t) X₀ =
      kuramotoFlowCircle G K ω s (kuramotoFlowCircle G K ω t X₀) := by
  obtain ⟨θ₀, rfl⟩ := exists_lift_addCircle X₀; ext v
  rw [show kuramotoFlowCircle G K ω t (fun w ↦ (θ₀ w : AddCircle _)) = fun w ↦
      (kuramotoFlow G K ω t θ₀ w : AddCircle _) from funext (kuramotoFlowCircle_coe G K ω t θ₀),
    kuramotoFlowCircle_coe, kuramotoFlowCircle_coe, kuramotoFlow_add]
/-- Rotating-frame reduction between homogeneous and zero-frequency Kuramoto solutions. -/
theorem isKuramotoSolution_homog_iff_corotating (K : ℝ) (ω₀ t₀ : ℝ) (θ : ℝ → V → ℝ) :
    IsKuramotoSolution G K (fun _ ↦ ω₀) θ ↔
      IsKuramotoSolution G K 0 (fun t v ↦ θ t v - ω₀ * (t - t₀)) := by classical
  have hlin : ∀ t, HasDerivAt (fun s : ℝ ↦ ω₀ * (s - t₀)) ω₀ t :=
    fun t ↦ by simpa using ((hasDerivAt_id t).sub_const t₀).const_mul ω₀
  constructor <;> intro h t v
  · rw [show kuramotoVectorField G K 0 (fun w ↦ θ t w - ω₀ * (t - t₀)) v =
        kuramotoVectorField G K (fun _ ↦ ω₀) (θ t) v - ω₀ by
      simp [kuramotoVectorField_apply_neighborFinset]]; exact (h t v).fun_sub (hlin t)
  · rw [show kuramotoVectorField G K (fun _ ↦ ω₀) (θ t) v =
        kuramotoVectorField G K 0 (fun w ↦ θ t w - ω₀ * (t - t₀)) v + ω₀ by
      simp [kuramotoVectorField_apply_neighborFinset, add_comm]]
    convert (h t v).fun_add (hlin t) using 1; ext s; ring
/-- Along any zero-frequency Kuramoto solution, $\sum_{v \in V} \psi_t(v)$ is constant in $t$. -/
theorem sum_eq_of_isKuramotoSolution_zero (K : ℝ) {ψ : ℝ → V → ℝ}
    (hψ : IsKuramotoSolution G K 0 ψ) (t t₀ : ℝ) : ∑ v : V, ψ t v = ∑ v : V, ψ t₀ v :=
  sum_eq_of_isWeightedKuramotoSolution_zero G (fun _ _ ↦ rfl) hψ t t₀
/-- Any initially synchronized homogeneous Kuramoto solution rotates uniformly at $\omega_0$. -/
theorem isSynchronized_of_isKuramotoSolution_homog (K : ℝ) (ω₀ t₀ : ℝ) {θ : ℝ → V → ℝ}
    (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ) (hsync : IsSynchronized (θ t₀)) (t : ℝ) :
    (∀ v : V, θ t v = θ t₀ v + ω₀ * (t - t₀)) ∧ IsSynchronized (θ t) := by
  let η : ℝ → V → ℝ := fun s w ↦ θ t₀ w + ω₀ * (s - t₀)
  have hη : IsKuramotoSolution G K (fun _ ↦ ω₀) η := fun s w ↦ by
    rw [kuramotoVectorField_of_isSynchronized G K (fun _ ↦ ω₀) (hsync.add_const _)]
    exact (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ω₀ :
      HasDerivAt (fun u : ℝ ↦ ω₀ * (u - t₀)) ω₀ s).const_add (θ t₀ w)
  have hrot : ∀ v : V, θ t v = θ t₀ v + ω₀ * (t - t₀) := fun v ↦
    congrFun (congrFun (kuramoto_solution_unique G K _ (t₀ := t₀) hθ hη (by ext; simp [η])) t) v
  exact ⟨hrot, fun u v ↦ by rw [hrot u, hrot v, hsync u v]⟩
/-- Synchronization is preserved along the torus flow `PaperLib.Dynamics.kuramotoFlowCircle`. -/
theorem IsSynchronized.kuramotoFlowCircle (K : ℝ) (ω₀ : ℝ)
    {X₀ : V → AddCircle (2 * Real.pi)} (hX₀ : IsSynchronized X₀) (t : ℝ) :
    IsSynchronized (kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀) := by
  obtain ⟨c, hc⟩ := isSynchronized_iff_exists_const'.mp hX₀
  obtain ⟨r, rfl⟩ := Quotient.exists_rep c; rw [funext hc]
  have hsync := (isSynchronized_of_isKuramotoSolution_homog G K ω₀ 0
    (kuramotoFlow_isKuramotoSolution G K (fun _ ↦ ω₀) (fun _ ↦ r)) (by simp) t).2
  intro u v; rw [kuramotoFlowCircle_coe, kuramotoFlowCircle_coe, hsync u v]

end Flow

/-! ### Continuous-time half-circle concentration and exponential synchronization -/

section WalkAux

private def walkEdgeSqSum {V : Type*} {G : SimpleGraph V} (θ : V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ q => (θ w - θ u) ^ 2 + walkEdgeSqSum θ q
private lemma sq_sub_le_length_mul_walkEdgeSqSum {V : Type*} {G : SimpleGraph V} (θ : V → ℝ)
    {u v : V} (p : G.Walk u v) : (θ v - θ u) ^ 2 ≤ (p.length : ℝ) * walkEdgeSqSum θ p := by
  induction p with
  | nil => simp [walkEdgeSqSum]
  | @cons u w v _ q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkEdgeSqSum]
    set a := θ w - θ u; set b := θ v - θ w; set r : ℝ := (q.length : ℝ)
    set S := walkEdgeSqSum θ q; rw [show θ v - θ u = a + b by ring]
    rcases eq_or_ne q.length 0 with hq0 | hqpos
    · cases q with | nil => simp [b, r, S, walkEdgeSqSum] | cons _ _ => simp at hq0
    · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hqpos)
      have := le_of_mul_le_mul_left (by nlinarith [sq_nonneg (r * a - b)] :
        r * (2 * a * b) ≤ r * (r * a ^ 2 + S)) hrpos; nlinarith

end WalkAux

section HalfCircleODE

variable {V : Type*} [Fintype V]

/-- Secant-concavity factor $\alpha(D) = (\sin D) / D$ for $D \neq 0$ and $\alpha(0) = 1$. -/
@[expose] noncomputable def kuramotoSecantFactor (D : ℝ) : ℝ := if D = 0 then 1 else Real.sin D / D
/-- Definitional unfolding of `PaperLib.Dynamics.kuramotoSecantFactor`. -/
theorem kuramotoSecantFactor_def (D : ℝ) :
    kuramotoSecantFactor D = if D = 0 then 1 else Real.sin D / D := rfl
/-- For $0 \le D < \pi$, `PaperLib.Dynamics.kuramotoSecantFactor` is strictly positive. -/
theorem kuramotoSecantFactor_pos {D : ℝ} (hD0 : 0 ≤ D) (hDpi : D < Real.pi) :
    0 < kuramotoSecantFactor D := by
  rw [kuramotoSecantFactor_def]; split_ifs with h0; · exact zero_lt_one
  · have hDp := lt_of_le_of_ne hD0 (Ne.symm h0)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hDp hDpi) hDp
/-- For $0 \le D$, `PaperLib.Dynamics.kuramotoSecantFactor` is at most $1$. -/
theorem kuramotoSecantFactor_le_one {D : ℝ} (hD0 : 0 ≤ D) : kuramotoSecantFactor D ≤ 1 := by
  rw [kuramotoSecantFactor_def]; split_ifs with h0; · exact le_rfl
  · exact (div_le_one (lt_of_le_of_ne hD0 (Ne.symm h0))).mpr (Real.sin_le hD0)
private lemma kuramotoSecantFactor_mul_le_sin {D y : ℝ} (hDpi : D < Real.pi)
    (hy0 : 0 ≤ y) (hyD : y ≤ D) : kuramotoSecantFactor D * y ≤ Real.sin y := by
  rw [kuramotoSecantFactor_def]; split_ifs with h0
  · simp [le_antisymm (h0 ▸ hyD) hy0]
  · have hDpos : 0 < D := lt_of_le_of_ne (hy0.trans hyD) (Ne.symm h0)
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hDpos.le, hDpi.le⟩ (sub_nonneg.mpr ((div_le_one hDpos).mpr hyD))
      (div_nonneg hy0 hDpos.le) (sub_add_cancel 1 (y / D))
    rw [show (1 - y / D) • (0 : ℝ) + (y / D) • D = y by
        simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ y hDpos.ne',
      Real.sin_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconc
    linarith [show Real.sin D / D * y = y / D * Real.sin D by ring]
/-- Secant concavity bound $\alpha(D) x^2 \le x \sin x$ for $|x| \le D < \pi$. -/
theorem kuramotoSecantFactor_mul_sq_le_mul_sin {D x : ℝ} (hDpi : D < Real.pi) (hx : |x| ≤ D) :
    kuramotoSecantFactor D * x ^ 2 ≤ x * Real.sin x := by
  have h1 := mul_le_mul_of_nonneg_left
    (kuramotoSecantFactor_mul_le_sin hDpi (abs_nonneg x) hx) (abs_nonneg x)
  have hlhs : |x| * (kuramotoSecantFactor D * |x|) = kuramotoSecantFactor D * x ^ 2 := by
    rw [← mul_assoc, mul_comm |x|, mul_assoc, ← sq, sq_abs]
  have hrhs : |x| * Real.sin |x| = x * Real.sin x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg]; ring
  linarith
private lemma kuramotoSecantFactor_abs_mul (x : ℝ) : kuramotoSecantFactor |x| * x = Real.sin x := by
  rw [kuramotoSecantFactor_def]; split_ifs with h0
  · simp [abs_eq_zero.mp h0]
  · rcases lt_or_gt_of_ne (abs_ne_zero.mp h0) with hx | hx
    · rw [abs_of_neg hx, Real.sin_neg]; field_simp [hx.ne]
    · rw [abs_of_pos hx]; exact div_mul_cancel₀ _ hx.ne'
private lemma kuramotoSecantFactor_le_abs {D x : ℝ} (hDpi : D < Real.pi) (hx : |x| ≤ D) :
    kuramotoSecantFactor D ≤ kuramotoSecantFactor |x| := by
  by_cases h0 : x = 0
  · subst h0; simpa [kuramotoSecantFactor_def] using kuramotoSecantFactor_le_one (by simpa using hx)
  · have hxpos : 0 < |x| := abs_pos.mpr h0
    rw [show kuramotoSecantFactor |x| = Real.sin |x| / |x| by
      simp [kuramotoSecantFactor_def, hxpos.ne'], le_div_iff₀ hxpos]
    exact kuramotoSecantFactor_mul_le_sin hDpi hxpos.le hx
/-- Centered quadratic Lyapunov energy $\mathcal{V}(\theta)$ on a finite vertex set. -/
@[expose] noncomputable def kuramotoEnergy (θ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, (θ v - (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ w) ^ 2
/-- Definitional unfolding of `PaperLib.Dynamics.kuramotoEnergy`. -/
theorem kuramotoEnergy_def (θ : V → ℝ) : kuramotoEnergy θ =
    (1 / 2 : ℝ) * ∑ v : V, (θ v - (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ w) ^ 2 := rfl
/-- `PaperLib.Dynamics.kuramotoEnergy` is nonnegative. -/
theorem kuramotoEnergy_nonneg (θ : V → ℝ) : 0 ≤ kuramotoEnergy θ :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Pairwise-difference formula for `PaperLib.Dynamics.kuramotoEnergy` on nonempty sets. -/
theorem kuramotoEnergy_eq_sum_sq_sub [Nonempty V] (θ : V → ℝ) :
    kuramotoEnergy θ = (4 * (Fintype.card V : ℝ))⁻¹ * ∑ u : V, ∑ v : V, (θ u - θ v) ^ 2 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set n : ℝ := (Fintype.card V : ℝ); set S : ℝ := ∑ w : V, θ w; set Q : ℝ := ∑ w : V, (θ w) ^ 2
  have h1 : ∑ v : V, (θ v - n⁻¹ * S) ^ 2 = Q - n⁻¹ * S ^ 2 := by
    simp_rw [show ∀ v : V, (θ v - n⁻¹ * S) ^ 2 = (θ v) ^ 2 - 2 * (n⁻¹ * S) * θ v + (n⁻¹ * S) ^ 2
        from fun _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    change Q - 2 * (n⁻¹ * S) * S + n * (n⁻¹ * S) ^ 2 = Q - n⁻¹ * S ^ 2; field_simp [hcard]; ring
  have h2 : ∑ u : V, ∑ v : V, (θ u - θ v) ^ 2 = 2 * n * Q - 2 * S ^ 2 := by
    simp_rw [show ∀ u v : V, (θ u - θ v) ^ 2 = (θ u) ^ 2 - 2 * (θ u * θ v) + (θ v) ^ 2 from
        fun _ _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]; simp_rw [← mul_sum, ← sum_mul]
    change n * Q - 2 * (S * S) + n * Q = 2 * n * Q - 2 * S ^ 2; ring
  rw [kuramotoEnergy_def, h1, h2]; field_simp [hcard]; ring
private lemma sq_sub_le_four_mul_kuramotoEnergy (θ : V → ℝ) (u v : V) :
    (θ u - θ v) ^ 2 ≤ 4 * kuramotoEnergy θ := by classical
  set m : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ w
  by_cases huv : u = v
  · subst huv; simp [kuramotoEnergy_nonneg θ]
  · have hpair : (θ u - m) ^ 2 + (θ v - m) ^ 2 ≤ ∑ w : V, (θ w - m) ^ 2 := by
      simpa [sum_pair huv] using sum_le_sum_of_subset_of_nonneg
        (subset_univ ({u, v} : Finset V)) fun w _ _ ↦ sq_nonneg (θ w - m)
    rw [kuramotoEnergy_def]; nlinarith [sq_nonneg ((θ u - m) + (θ v - m))]
private lemma sq_sub_mean_le_two_mul_kuramotoEnergy (θ : V → ℝ) (v : V) :
    (θ v - (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ w) ^ 2 ≤ 2 * kuramotoEnergy θ := by
  have h := single_le_sum (f := fun w ↦ (θ w - (Fintype.card V : ℝ)⁻¹ * ∑ x : V, θ x) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ v)
  rw [kuramotoEnergy_def]; linarith
private lemma kuramotoEnergy_le_card_mul_sq_div_four {a b : ℝ} {θ : V → ℝ}
    (hθ : ∀ v, θ v ∈ Set.Icc a b) : kuramotoEnergy θ ≤ (Fintype.card V : ℝ) * (b - a) ^ 2 / 4 := by
  by_cases hV : Nonempty V
  · rw [kuramotoEnergy_eq_sum_sq_sub]
    have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ u : V, ∑ v : V, (θ u - θ v) ^ 2 ≤
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) * (b - a) ^ 2 :=
      (sum_le_sum fun u _ ↦ sum_le_sum (g := fun _ ↦ (b - a) ^ 2) fun v _ ↦ by
        have habs : |θ u - θ v| ≤ b - a :=
          abs_le.mpr ⟨by linarith [(hθ u).1, (hθ v).2], by linarith [(hθ u).2, (hθ v).1]⟩
        nlinarith [sq_abs (θ u - θ v), abs_nonneg (θ u - θ v)]).trans_eq <| by simp [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard.ne'])
  · rw [not_nonempty_iff] at hV; simp [kuramotoEnergy_def]
private lemma two_mul_walkEdgeSqSum_le {G : SimpleGraph V} [DecidableRel G.Adj] (θ : V → ℝ)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    2 * walkEdgeSqSum θ p ≤ ∑ x : V, ∑ y ∈ G.neighborFinset x, (θ y - θ x) ^ 2 := by classical
  let g (P : Sym2 V → Prop) [DecidablePred P] : ℝ :=
    ∑ x : V, ∑ y ∈ G.neighborFinset x, if P s(x, y) then (θ y - θ x) ^ 2 else 0
  have hind : ∀ {a b : V} (q : G.Walk a b), q.IsPath → 2 * walkEdgeSqSum θ q ≤ g (· ∈ q.edges) := by
    intro a b q hq; induction q with
    | nil => simp [walkEdgeSqSum, g]
    | @cons a w b hadj q ih =>
      have hnot : s(a, w) ∉ q.edges := (List.nodup_cons.mp hq.edges_nodup).1
      have hsplit : g (· ∈ s(a, w) :: q.edges) = g (· = s(a, w)) + g (· ∈ q.edges) := by
        simp only [g, ← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        by_cases h2 : s(x, y) = s(a, w) <;> simp [h2, hnot]
      have h1 : (θ w - θ a) ^ 2 ≤
          ∑ y ∈ G.neighborFinset a, if s(a, y) = s(a, w) then (θ y - θ a) ^ 2 else 0 := by
        simpa using single_le_sum (f := fun y ↦ if s(a, y) = s(a, w) then (θ y - θ a) ^ 2 else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) ((G.mem_neighborFinset a w).mpr hadj)
      have h2 : (θ a - θ w) ^ 2 ≤
          ∑ y ∈ G.neighborFinset w, if s(w, y) = s(a, w) then (θ y - θ w) ^ 2 else 0 := by
        simpa [Sym2.eq_swap] using single_le_sum (f := fun y ↦
          if s(w, y) = s(a, w) then (θ y - θ w) ^ 2 else 0) (fun _ _ ↦ by split_ifs <;> positivity)
          ((G.mem_neighborFinset w a).mpr hadj.symm)
      have h3 := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, w} : Finset V))
        (f := fun x ↦ ∑ y ∈ G.neighborFinset x, if s(x, y) = s(a, w) then (θ y - θ x) ^ 2 else 0)
        fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      rw [sum_pair (G.ne_of_adj hadj)] at h3; rw [walkEdgeSqSum, SimpleGraph.Walk.edges_cons]
      exact hsplit ▸ by nlinarith [ih hq.of_cons]
  exact (hind p hp).trans <| sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ by
    by_cases h : s(x, y) ∈ p.edges <;> simp [h, sq_nonneg]
/-- Graph Poincaré inequality on a finite connected simple graph. -/
theorem kuramotoEnergy_le_poincare {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (θ : V → ℝ) :
    kuramotoEnergy θ ≤ ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 8) *
        ∑ v : V, ∑ u ∈ G.neighborFinset v, (θ u - θ v) ^ 2 := by classical
  have : Nonempty V := hconn.nonempty
  set E_sum := ∑ x : V, ∑ y ∈ G.neighborFinset x, (θ y - θ x) ^ 2
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hpair : ∀ u v : V, (θ u - θ v) ^ 2 ≤ (((Fintype.card V : ℝ) - 1) / 2) * E_sum := fun u v ↦ by
    obtain ⟨w⟩ := hconn u v; let p := w.toPath
    have hlen : (p.val.length : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (p.val.length : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast p.property.length_lt
      linarith
    have hw_nn : ∀ {a b : V} (q : G.Walk a b), 0 ≤ walkEdgeSqSum θ q := fun q ↦ by
      induction q with | nil => exact le_rfl | cons _ _ ih => exact add_nonneg (sq_nonneg _) ih
    rw [show (θ u - θ v) ^ 2 = (θ v - θ u) ^ 2 by ring]
    have h1 := (sq_sub_le_length_mul_walkEdgeSqSum θ p.val).trans
      (mul_le_mul_of_nonneg_right hlen (hw_nn p.val))
    have h2 := two_mul_walkEdgeSqSum_le θ p.property; nlinarith
  rw [kuramotoEnergy_eq_sum_sq_sub]; have hsum : ∑ u : V, ∑ v : V, (θ u - θ v) ^ 2 ≤
      (Fintype.card V : ℝ) * (Fintype.card V : ℝ) * ((((Fintype.card V : ℝ) - 1) / 2) * E_sum) :=
    (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ hpair u v).trans_eq <| by simp [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard.ne']; ring)
private lemma deriv_nonneg_of_lt_on_Ico {g : ℝ → ℝ} {t₀ τ g' : ℝ}
    (ht : t₀ < τ) (hg : HasDerivAt g g' τ) (h0 : g τ = 0)
    (hlt : ∀ s ∈ Set.Ico t₀ τ, g s < 0) : 0 ≤ g' := by
  by_contra hneg; push Not at hneg
  have hev := (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hg)) (-g') (neg_pos.mpr hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev; set s := max t₀ (τ - δ / 2)
  have hs_lt : s < τ := max_lt ht (by linarith); have hdist : dist s τ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right t₀ (τ - δ / 2)]
  have hslope := hball hdist (ne_of_lt hs_lt)
  rw [Real.dist_eq, slope_def_field, h0, sub_zero] at hslope; have hpos : 0 < g s / (s - τ) :=
    div_pos_of_neg_of_neg (hlt s ⟨le_max_left _ _, hs_lt⟩) (sub_neg.mpr hs_lt)
  linarith [(abs_lt.mp hslope).2]
private lemma tendsto_mul_exp_neg_mul_sub (C : ℝ) {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-c * (t - t₀))) Filter.atTop (nhds 0) :=
  ((Real.tendsto_exp_atBot.comp <| (Filter.tendsto_id.atTop_add
    tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).const_mul C).trans_eq (by simp)
private lemma norm_sub_addCircle_eq_abs_of_mem_Icc {a b x y : ℝ} (hpi : b - a < Real.pi)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖(x : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi))‖ = |x - y| := by
  rw [← AddCircle.coe_sub, AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_div_cancel_left₀ _ two_ne_zero]
  exact (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩).trans hpi.le
private lemma abs_le_of_sq_le_mul_exp {x A c dt : ℝ} (hA : 0 ≤ A)
    (hsq : x ^ 2 ≤ A * Real.exp (-2 * c * dt)) : |x| ≤ Real.sqrt A * Real.exp (-c * dt) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hA, ← Real.exp_natCast_mul,
    show (2 : ℕ) * (-c * dt) = -2 * c * dt by push_cast; ring]; exact hsq

variable {G : SimpleGraph V} {K ω₀ t₀ a b : ℝ} {θ : ℝ → V → ℝ}

/-- Forward invariance of $[a, b]$ ($b - a < \pi$) along homogeneous Kuramoto ODE solutions. -/
theorem kuramoto_halfCircle_invariant (hK : 0 < K) (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ)
    (hpi : b - a < Real.pi) (hinit : ∀ v : V, θ t₀ v ∈ Set.Icc a b)
    {t : ℝ} (ht : t₀ ≤ t) (v : V) : θ t v - ω₀ * (t - t₀) ∈ Set.Icc a b := by classical
  let ψ : ℝ → V → ℝ := fun s w ↦ θ s w - ω₀ * (s - t₀)
  have hψ := (isKuramotoSolution_homog_iff_corotating G K ω₀ t₀ θ).mp hθ
  have hψ0 : ∀ w : V, ψ t₀ w ∈ Set.Icc a b := fun w ↦ by simpa [ψ] using hinit w
  rcases eq_or_lt_of_le ht with rfl | hlt; · exact hψ0 v
  set T := t - t₀; have _hT : 0 < T := sub_pos.mpr hlt
  have hbe : ∀ ε > 0, (b - a) + 2 * ε * (1 + T) < Real.pi →
      a - ε * (1 + T) < ψ t v ∧ ψ t v < b + ε * (1 + T) := fun ε hε _ ↦ by
    let aε := fun s ↦ a - ε * (1 + (s - t₀)); let bε := fun s ↦ b + ε * (1 + (s - t₀))
    let S := Set.Icc t₀ (t₀ + T) ∩ ⋃ w : V, ({s : ℝ | ψ s w ≤ aε s} ∪ {s : ℝ | bε s ≤ ψ s w})
    suffices ∀ s ∈ Set.Icc t₀ (t₀ + T), ∀ w : V, aε s < ψ s w ∧ ψ s w < bε s from
      this t ⟨ht, by simp [T]⟩ v
    by_contra hnot; push Not at hnot; obtain ⟨s₀, hs₀, w₀, hw₀⟩ := hnot
    have hSne : S.Nonempty := ⟨s₀, hs₀, Set.mem_iUnion.mpr ⟨w₀,
      if h1 : ψ s₀ w₀ ≤ aε s₀ then Or.inl h1 else Or.inr (hw₀ (lt_of_not_ge h1))⟩⟩
    have hψc : ∀ w : V, Continuous (ψ · w) := fun w ↦
      continuous_iff_continuousAt.mpr fun s ↦ (hψ s w).continuousAt
    have hScl : IsClosed S := isClosed_Icc.inter <| isClosed_iUnion_of_finite fun w ↦
      (isClosed_le (hψc w) (by fun_prop)).union (isClosed_le (by fun_prop) (hψc w))
    have hSb : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    set τ := sInf S; have hτm : τ ∈ S := hScl.csInf_mem hSne hSb
    have hτgt : t₀ < τ := lt_of_le_of_ne hτm.1.1 fun h ↦ by
      obtain ⟨w, hw | hw⟩ := Set.mem_iUnion.mp (h ▸ hτm).2 <;>
        [simp only [Set.mem_ofPred_eq, aε] at hw; simp only [Set.mem_ofPred_eq, bε] at hw] <;>
        linarith [(hψ0 w).1, (hψ0 w).2]
    have hstr : ∀ s ∈ Set.Ico t₀ τ, ∀ u : V, aε s < ψ s u ∧ ψ s u < bε s := fun s hs u ↦ by
      have hns : s ∉ S := fun hm ↦ not_le.mpr hs.2 (csInf_le hSb hm)
      have hi : s ∈ Set.Icc t₀ (t₀ + T) := ⟨hs.1, hs.2.le.trans hτm.1.2⟩
      exact ⟨by_contra fun hb ↦ hns ⟨hi, Set.mem_iUnion.mpr ⟨u, Or.inl (le_of_not_gt hb)⟩⟩,
        by_contra fun hb ↦ hns ⟨hi, Set.mem_iUnion.mpr ⟨u, Or.inr (le_of_not_gt hb)⟩⟩⟩
    have hcl : τ ∈ closure (Set.Ico t₀ τ) := (closure_Ico hτgt.ne).symm ▸ ⟨hτgt.le, le_rfl⟩
    have hτb : ∀ u : V, aε τ ≤ ψ τ u ∧ ψ τ u ≤ bε τ := fun u ↦
      ⟨(isClosed_le (by fun_prop) (hψc u)).closure_subset_iff.mpr
          (fun s hs ↦ (hstr s hs u).1.le) hcl,
        (isClosed_le (hψc u) (by fun_prop)).closure_subset_iff.mpr
          (fun s hs ↦ (hstr s hs u).2.le) hcl⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ ε * (1 + (s - t₀))) ε τ := by
      simpa using (((hasDerivAt_id τ).sub_const t₀).const_add 1).const_mul ε
    have hspan : bε τ - aε τ < Real.pi := by
      have : bε τ - aε τ = (b - a) + 2 * ε * (1 + (τ - t₀)) := by simp [aε, bε]; ring
      nlinarith [hτm.1.2]
    obtain ⟨w, hw | hw⟩ := Set.mem_iUnion.mp hτm.2
    · have hweq : ψ τ w = aε τ := le_antisymm hw (hτb w).1
      have hge0 := deriv_nonneg_of_lt_on_Ico hτgt ((hlin.const_sub a).fun_sub (hψ τ w))
        (sub_eq_zero.mpr hweq.symm) fun s hs ↦ sub_neg.mpr (hstr s hs w).1
      have hvf : 0 ≤ kuramotoVectorField G K 0 (ψ τ) w := by
        rw [kuramotoVectorField_apply_neighborFinset, Pi.zero_apply, zero_add]
        exact sum_nonneg fun u _ ↦ mul_nonneg hK.le (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [(hτb u).1, hweq]) (by linarith [(hτb u).2, hweq]))
      linarith
    · have hweq : ψ τ w = bε τ := le_antisymm (hτb w).2 hw
      have hge0 := deriv_nonneg_of_lt_on_Ico hτgt ((hψ τ w).fun_sub (hlin.const_add b))
        (sub_eq_zero.mpr hweq) fun s hs ↦ sub_neg.mpr (hstr s hs w).2
      have hvf : kuramotoVectorField G K 0 (ψ τ) w ≤ 0 := by
        rw [kuramotoVectorField_apply_neighborFinset, Pi.zero_apply, zero_add]
        refine sum_nonpos fun u _ ↦ mul_nonpos_of_nonneg_of_nonpos hK.le ?_
        have hn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(ψ τ u - ψ τ w))
          (by linarith [(hτb u).2, hweq]) (by linarith [(hτb u).1, hweq])
        rw [Real.sin_neg] at hn; linarith
      dsimp only [ψ] at hvf; linarith
  have hle_bar : ∀ x c : ℝ, (∀ ε > 0, (b - a) + 2 * ε * (1 + T) < Real.pi →
      x < c + ε * (1 + T)) → x ≤ c := fun x c hx ↦ by
    by_contra hgt; push Not at hgt
    set ε := min ((Real.pi - (b - a)) / (4 * (1 + T))) ((x - c) / (2 * (1 + T)))
    have hε : 0 < ε :=
      lt_min (div_pos (sub_pos.mpr hpi) (by positivity)) (div_pos (sub_pos.mpr hgt) (by positivity))
    have := (le_div_iff₀ (show 0 < 4 * (1 + T) by positivity)).mp (min_le_left _ _ : ε ≤ _)
    have := (le_div_iff₀ (show 0 < 2 * (1 + T) by positivity)).mp (min_le_right _ _ : ε ≤ _)
    nlinarith [hx ε hε (by nlinarith)]
  exact ⟨by linarith [hle_bar (-ψ t v) (-a) fun ε hε hεpi ↦ by linarith [(hbe ε hε hεpi).1]],
    hle_bar (ψ t v) b fun ε hε hεpi ↦ (hbe ε hε hεpi).2⟩
/-- Forward invariance of `PaperLib.Dynamics.IsHalfCircleConcentrated` along Kuramoto ODEs. -/
theorem kuramoto_halfCircle_concentrated (hK : 0 < K) (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ)
    (hab : a ≤ b) (hpi : b - a < Real.pi) (hinit : ∀ v : V, θ t₀ v ∈ Set.Icc a b)
    {t : ℝ} (ht : t₀ ≤ t) :
    IsHalfCircleConcentrated (2 * Real.pi) (fun v ↦ (θ t v : AddCircle (2 * Real.pi))) :=
  ⟨a + ω₀ * (t - t₀), b + ω₀ * (t - t₀), by linarith, by linarith, fun v ↦
    have hm := kuramoto_halfCircle_invariant hK hθ hpi hinit ht v
    ⟨θ t v, ⟨by linarith [hm.1], by linarith [hm.2]⟩, rfl⟩⟩
/-- Exponential decay of `PaperLib.Dynamics.kuramotoEnergy` on connected graphs ($|V| \ge 2$). -/
theorem kuramoto_halfCircle_energy_decay (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hK : 0 < K) (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ)
    (hab : a ≤ b) (hpi : b - a < Real.pi) (hinit : ∀ v : V, θ t₀ v ∈ Set.Icc a b)
    {t : ℝ} (ht : t₀ ≤ t) :
    kuramotoEnergy (fun v ↦ θ t v - ω₀ * (t - t₀)) ≤
      kuramotoEnergy (θ t₀) * Real.exp (-2 * (2 * K * kuramotoSecantFactor (b - a) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) * (t - t₀)) := by classical
  let ψ : ℝ → V → ℝ := fun s w ↦ θ s w - ω₀ * (s - t₀)
  have hψ := (isKuramotoSolution_homog_iff_corotating G K ω₀ t₀ θ).mp hθ
  set m : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ t₀ w
  have hmean : ∀ s : ℝ, (Fintype.card V : ℝ)⁻¹ * ∑ w : V, ψ s w = m := fun s ↦ by
    rw [sum_eq_of_isKuramotoSolution_zero G K hψ s t₀]; simp [m]
  set α := kuramotoSecantFactor (b - a)
  set c := 2 * K * α / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
  let E : ℝ → ℝ := fun s ↦ kuramotoEnergy (ψ s)
  let F : ℝ → ℝ := fun s ↦ E s * Real.exp (2 * c * (s - t₀))
  have hFd : ∀ s : ℝ, HasDerivAt F ((-(K / 2) * ∑ v : V, ∑ u ∈ G.neighborFinset v,
      (ψ s u - ψ s v) * Real.sin (ψ s u - ψ s v) + 2 * c * E s) *
      Real.exp (2 * c * (s - t₀))) s := fun s ↦ by
    have hEd : HasDerivAt E (-(K / 2) * ∑ v : V, ∑ u ∈ G.neighborFinset v,
        (ψ s u - ψ s v) * Real.sin (ψ s u - ψ s v)) s := by
      have hd1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ∑ v : V, (ψ r v - m) ^ 2)
          ((1 / 2 : ℝ) * ∑ v : V, 2 * (ψ s v - m) * kuramotoVectorField G K 0 (ψ s) v) s := by
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun v _ ↦ ?_).const_mul (1 / 2 : ℝ)
        have hm := ((hψ s v).sub_const m).fun_mul ((hψ s v).sub_const m)
        simp_rw [← sq] at hm; convert hm using 1; ring
      have hsym := sum_mul_weightedKuramotoVectorField_zero G (w := fun _ _ ↦ K)
        (fun _ _ ↦ rfl) (fun v ↦ ψ s v - m) (ψ s)
      simp only [sub_sub_sub_cancel_right] at hsym
      have hEfun : (fun r ↦ (1 / 2 : ℝ) * ∑ v : V, (ψ r v - m) ^ 2) = E := funext fun r ↦ by
        simp [E, kuramotoEnergy_def, hmean r]
      have hder : (1 / 2 : ℝ) * ∑ v : V, 2 * (ψ s v - m) * kuramotoVectorField G K 0 (ψ s) v =
          -(K / 2) * ∑ v : V, ∑ u ∈ G.neighborFinset v,
            (ψ s u - ψ s v) * Real.sin (ψ s u - ψ s v) := by
        rw [mul_sum, show ∑ v : V, (1 / 2 : ℝ) * (2 * (ψ s v - m) *
            kuramotoVectorField G K 0 (ψ s) v) = ∑ v : V, (ψ s v - m) *
            kuramotoVectorField G K 0 (ψ s) v from sum_congr rfl fun _ _ ↦ by ring]
        simpa [kuramotoVectorField, mul_assoc, ← mul_sum] using
          hsym.trans (by simp_rw [mul_assoc, ← mul_sum]; ring)
      rwa [hEfun, hder] at hd1
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * c * (r - t₀)))
        (Real.exp (2 * c * (s - t₀)) * (2 * c)) s :=
      HasDerivAt.exp (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (2 * c))
    convert hEd.mul hexp using 1; ring
  have hF_anti : AntitoneOn F (Set.Ici t₀) := antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    (fun s _ ↦ (hFd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hFd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hFd s).deriv]; refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hsec : α * ∑ v : V, ∑ u ∈ G.neighborFinset v, (ψ s u - ψ s v) ^ 2 ≤
          ∑ v : V, ∑ u ∈ G.neighborFinset v, (ψ s u - ψ s v) * Real.sin (ψ s u - ψ s v) := by
        simp_rw [mul_sum]; refine sum_le_sum fun v _ ↦ sum_le_sum fun u _ ↦
          kuramotoSecantFactor_mul_sq_le_mul_sin hpi ?_
        have hv := kuramoto_halfCircle_invariant hK hθ hpi hinit (interior_subset hs) v
        have hu := kuramoto_halfCircle_invariant hK hθ hpi hinit (interior_subset hs) u
        exact abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      have hα : 0 < α := kuramotoSecantFactor_pos (sub_nonneg.mpr hab) hpi
      have : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
      have h2cE : 2 * c * E s ≤
          (K / 2) * (α * ∑ v : V, ∑ u ∈ G.neighborFinset v, (ψ s u - ψ s v) ^ 2) :=
        (mul_le_mul_of_nonneg_left (kuramotoEnergy_le_poincare hconn (ψ s))
          (by dsimp [c]; positivity)).trans_eq <| by
          dsimp only [c]; field_simp [show (Fintype.card V : ℝ) ≠ 0 by linarith,
            show (Fintype.card V : ℝ) - 1 ≠ 0 by linarith]; ring
      nlinarith
  have hFt := hF_anti (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [F, E, sub_self, mul_zero, Real.exp_zero, mul_one,
    show ψ t₀ = θ t₀ from by ext v; simp [ψ]] at hFt
  have hmul := mul_le_mul_of_nonneg_right hFt (Real.exp_pos (-2 * c * (t - t₀))).le
  rw [mul_assoc, ← Real.exp_add] at hmul
  simpa [show 2 * c * (t - t₀) + -2 * c * (t - t₀) = 0 by ring] using hmul
/-- Explicit exponential phase-difference bound on a finite connected graph ($|V| \ge 2$). -/
theorem kuramoto_halfCircle_exp_sync_explicit (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hK : 0 < K) (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ)
    (hab : a ≤ b) (hpi : b - a < Real.pi) (hinit : ∀ v : V, θ t₀ v ∈ Set.Icc a b)
    {t : ℝ} (ht : t₀ ≤ t) (u v : V) :
    |θ t u - θ t v| ≤ (b - a) * Real.sqrt (Fintype.card V : ℝ) *
      Real.exp (-(2 * K * kuramotoSecantFactor (b - a) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) * (t - t₀)) := by
  let ψt : V → ℝ := fun w ↦ θ t w - ω₀ * (t - t₀)
  set c := 2 * K * kuramotoSecantFactor (b - a) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
  rw [show θ t u - θ t v = ψt u - ψt v by simp [ψt]]
  have hb := abs_le_of_sq_le_mul_exp (x := ψt u - ψt v) (A := (b - a) ^ 2 * (Fintype.card V : ℝ))
    (c := c) (dt := t - t₀) (by positivity) <| by
      have := sq_sub_le_four_mul_kuramotoEnergy ψt u v
      have := kuramoto_halfCircle_energy_decay hconn hcard hK hθ hab hpi hinit ht
      have := kuramotoEnergy_le_card_mul_sq_div_four hinit
      nlinarith [Real.exp_pos (-2 * c * (t - t₀))]
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hab)] at hb
/-- Exponential synchronization of half-circle concentrated homogeneous Kuramoto ODE solutions. -/
theorem kuramoto_halfCircle_exp_sync (hconn : G.Connected) (hK : 0 < K)
    (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hinit : ∀ v : V, θ t₀ v ∈ Set.Icc a b) :
    ∃ C ≥ 0, ∃ c > 0, ∀ t ≥ t₀, ∀ u v : V, |θ t u - θ t v| ≤ C * Real.exp (-c * (t - t₀)) := by
  by_cases hcard : 2 ≤ Fintype.card V
  · have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    exact ⟨(b - a) * Real.sqrt (Fintype.card V : ℝ), by positivity, 2 * K *
      kuramotoSecantFactor (b - a) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)),
      div_pos (mul_pos (mul_pos two_pos hK) (kuramotoSecantFactor_pos (sub_nonneg.mpr hab) hpi))
        (by nlinarith), fun t ht u v ↦
        kuramoto_halfCircle_exp_sync_explicit hconn hcard hK hθ hab hpi hinit ht u v⟩
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨0, le_rfl, 1, zero_lt_one, fun t _ u v ↦ by rw [Subsingleton.elim u v]; simp⟩
/-- Convergence of the co-rotating phase profile to the initial mean phase on connected graphs. -/
theorem kuramoto_halfCircle_tendsto_mean (hconn : G.Connected) (hK : 0 < K)
    (hθ : IsKuramotoSolution G K (fun _ ↦ ω₀) θ) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hinit : ∀ v : V, θ t₀ v ∈ Set.Icc a b) (v : V) :
    Filter.Tendsto (fun t ↦ θ t v - ω₀ * (t - t₀)) Filter.atTop
      (nhds ((Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ t₀ w)) := by
  set m : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ t₀ w
  let ψ : ℝ → V → ℝ := fun t w ↦ θ t w - ω₀ * (t - t₀)
  have hψ := (isKuramotoSolution_homog_iff_corotating G K ω₀ t₀ θ).mp hθ
  have hmean : ∀ t : ℝ, (Fintype.card V : ℝ)⁻¹ * ∑ w : V, ψ t w = m := fun t ↦ by
    rw [sum_eq_of_isKuramotoSolution_zero G K hψ t t₀]; simp [m]
  by_cases hcard : 2 ≤ Fintype.card V
  · set c := 2 * K * kuramotoSecantFactor (b - a) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    have hc : 0 < c := by
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      exact div_pos (mul_pos (mul_pos two_pos hK)
        (kuramotoSecantFactor_pos (sub_nonneg.mpr hab) hpi)) (by nlinarith)
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
      (tendsto_mul_exp_neg_mul_sub (Real.sqrt (2 * kuramotoEnergy (θ t₀))) hc t₀)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_mul_exp (mul_nonneg two_pos.le (kuramotoEnergy_nonneg (θ t₀))) ?_
    have h1 : (ψ t v - m) ^ 2 ≤ 2 * kuramotoEnergy (ψ t) := by
      simpa [hmean t] using sq_sub_mean_le_two_mul_kuramotoEnergy (ψ t) v
    have h2 := kuramoto_halfCircle_energy_decay hconn hcard hK hθ hab hpi hinit ht; nlinarith
  · have hconst : ∀ t : ℝ, ψ t v = m := fun t ↦
      (eq_mean_of_card_lt_two hcard (ψ t) v).trans (hmean t)
    simp [ψ, hconst]
/-- Torus Half-Circle Concentration Principle for `PaperLib.Dynamics.kuramotoFlowCircle`. -/
theorem kuramotoFlowCircle_halfCircle_sync (hconn : G.Connected)
    {X₀ : V → AddCircle (2 * Real.pi)} (hK : 0 < K)
    (hhc : IsHalfCircleConcentrated (2 * Real.pi)
      (kuramotoFlowCircle G K (fun _ ↦ ω₀) t₀ X₀)) :
    (∀ t ≥ t₀, IsHalfCircleConcentrated (2 * Real.pi)
      (kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀)) ∧
    ∀ u v : V, Filter.Tendsto (fun t ↦
      ‖kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀ u - kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀ v‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨a, b, hab0, hpi', hlift⟩ := hhc
  have hab : a ≤ b := sub_nonneg.mp hab0; have hpi : b - a < Real.pi := by linarith
  choose θ₀ hθ₀_mem hθ₀_coe using hlift
  let θ : ℝ → V → ℝ := fun t ↦ kuramotoFlow G K (fun _ ↦ ω₀) (t - t₀) θ₀
  have hθ_sol := kuramotoFlow_shift_isKuramotoSolution G K (fun _ ↦ ω₀) t₀ θ₀
  have hθ_init : ∀ v : V, θ t₀ v ∈ Set.Icc a b := fun v ↦ by simpa [θ] using hθ₀_mem v
  have hproj : ∀ t v, kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀ v =
      (θ t v : AddCircle (2 * Real.pi)) := fun t v ↦ by
    conv_lhs => rw [show t = (t - t₀) + t₀ by ring, kuramotoFlowCircle_add,
      show kuramotoFlowCircle G K (fun _ ↦ ω₀) t₀ X₀ = fun w ↦ (θ₀ w : AddCircle (2 * Real.pi))
        from funext fun w ↦ (hθ₀_coe w).symm, kuramotoFlowCircle_coe]
  refine ⟨fun t ht ↦ ?_, fun u v ↦ ?_⟩
  · rw [show kuramotoFlowCircle G K (fun _ ↦ ω₀) t X₀ =
      fun w ↦ (θ t w : AddCircle (2 * Real.pi)) from funext (hproj t)]
    exact kuramoto_halfCircle_concentrated hK hθ_sol hab hpi hθ_init ht
  · obtain ⟨C, _, c, hc, hexp⟩ := kuramoto_halfCircle_exp_sync hconn hK hθ_sol hab hpi hθ_init
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩) (tendsto_mul_exp_neg_mul_sub C hc t₀)
    rw [hproj t u, hproj t v]
    have hu := kuramoto_halfCircle_invariant hK hθ_sol hpi hθ_init ht u
    have hv := kuramoto_halfCircle_invariant hK hθ_sol hpi hθ_init ht v
    rw [norm_sub_addCircle_eq_abs_of_mem_Icc (a := a + ω₀ * (t - t₀)) (b := b + ω₀ * (t - t₀))
      (by linarith) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    exact hexp t ht u v
end HalfCircleODE
/-! ### Forward-Euler half-circle contraction and synchronization -/
section HalfCircleEuler
variable {V : Type*} [Fintype V]
section Weights
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (K h : ℝ)
private noncomputable def kuramotoWeight (θ : V → ℝ) (v u : V) : ℝ :=
  if u = v then 1 - ∑ w ∈ G.neighborFinset v, h * K * kuramotoSecantFactor |θ w - θ v|
  else if G.Adj v u then h * K * kuramotoSecantFactor |θ u - θ v| else 0
private lemma kuramotoWeight_symm (θ : V → ℝ) (v u : V) :
    kuramotoWeight G K h θ v u = kuramotoWeight G K h θ u v := by
  by_cases huv : u = v; · subst huv; rfl
  · simp only [kuramotoWeight, huv, Ne.symm huv, ↓reduceIte, SimpleGraph.adj_comm, abs_sub_comm]
private lemma sum_erase_eq_neighborFinset (v : V) (f : V → ℝ) :
    ∑ u ∈ Finset.univ.erase v, (if G.Adj v u then f u else 0) = ∑ u ∈ G.neighborFinset v, f u := by
  rw [← sum_filter]; refine sum_congr (by
    ext u; simp only [mem_filter, mem_erase, ne_eq, mem_univ, and_true,
      SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]; exact fun h ↦ (G.ne_of_adj h).symm)
    fun _ _ ↦ rfl
private lemma sum_kuramotoWeight (θ : V → ℝ) (v : V) : ∑ u : V, kuramotoWeight G K h θ v u = 1 := by
  have her : ∑ u ∈ Finset.univ.erase v, kuramotoWeight G K h θ v u =
      ∑ u ∈ G.neighborFinset v, h * K * kuramotoSecantFactor |θ u - θ v| := by
    rw [← sum_erase_eq_neighborFinset]
    exact sum_congr rfl fun u hu ↦ by simp [kuramotoWeight, (mem_erase.mp hu).1]
  rw [← add_sum_erase _ _ (mem_univ v), her]; simp only [kuramotoWeight, ↓reduceIte]; ring
private lemma kuramotoWeight_mul_vec (θ : V → ℝ) (v : V) :
    ∑ u : V, kuramotoWeight G K h θ v u * θ u = kuramotoEulerStep G K h θ v := by
  rw [← add_sum_erase _ _ (mem_univ v), kuramotoEulerStep_apply_neighborFinset]
  have her : ∑ u ∈ Finset.univ.erase v, kuramotoWeight G K h θ v u * θ u =
      ∑ u ∈ G.neighborFinset v, h * K * kuramotoSecantFactor |θ u - θ v| * θ u := by
    rw [← sum_erase_eq_neighborFinset]; refine sum_congr rfl fun u hu ↦ ?_
    simp [kuramotoWeight, (mem_erase.mp hu).1, apply_ite (· * θ u)]
  rw [her]; simp only [kuramotoWeight, ↓reduceIte, sub_mul, one_mul, sum_mul, mul_sum]
  rw [sub_eq_add_neg, add_assoc, add_comm (-_), ← sub_eq_add_neg, ← sum_sub_distrib]; congr 1
  exact sum_congr rfl fun w _ ↦ by rw [show h * K * kuramotoSecantFactor |θ w - θ v| * θ w -
    h * K * kuramotoSecantFactor |θ w - θ v| * θ v = h * (K * (kuramotoSecantFactor |θ w - θ v| *
      (θ w - θ v))) by ring, kuramotoSecantFactor_abs_mul]
private lemma kuramotoWeight_diag_ge (θ : V → ℝ) (hK : 0 < K) (hh : 0 < h) (v : V) :
    1 - h * K * (G.maxDegree : ℝ) ≤ kuramotoWeight G K h θ v v := by
  simp only [kuramotoWeight, ↓reduceIte]
  have hsum : ∑ w ∈ G.neighborFinset v, h * K * kuramotoSecantFactor |θ w - θ v| ≤
      h * K * (G.maxDegree : ℝ) :=
    (sum_le_sum (g := fun _ ↦ h * K) fun w _ ↦ mul_le_of_le_one_right (by positivity)
      (kuramotoSecantFactor_le_one (abs_nonneg _))).trans <| by
      rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
      gcongr; exact_mod_cast G.degree_le_maxDegree v
  linarith
private lemma kuramotoWeight_adj_ge {a b : ℝ} {θ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hpi : b - a < Real.pi) (hθ : ∀ v, θ v ∈ Set.Icc a b) {v u : V} (hadj : G.Adj v u) :
    h * K * kuramotoSecantFactor (b - a) ≤ kuramotoWeight G K h θ v u := by
  simp only [kuramotoWeight, (G.ne_of_adj hadj).symm, hadj, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left (kuramotoSecantFactor_le_abs hpi (abs_le.mpr
    ⟨by linarith [(hθ u).1, (hθ v).2], by linarith [(hθ u).2, (hθ v).1]⟩)) (by positivity)
private lemma kuramotoWeight_nonneg {a b : ℝ} {θ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) ≤ 1) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hθ : ∀ v, θ v ∈ Set.Icc a b) (v u : V) : 0 ≤ kuramotoWeight G K h θ v u := by
  by_cases huv : u = v; · subst huv; linarith [kuramotoWeight_diag_ge G K h θ hK hh u]
  · by_cases hadj : G.Adj v u
    · have := (kuramotoSecantFactor_pos (sub_nonneg.mpr hab) hpi).le
      exact le_trans (by positivity) (kuramotoWeight_adj_ge G K h hK hh hpi hθ hadj)
    · simp [kuramotoWeight, huv, hadj]
end Weights
variable {G : SimpleGraph V} [DecidableRel G.Adj] {K h a b : ℝ}

/-- Convex-combination extremum non-expansion of a forward-Euler step under $h K \Delta \le 1$. -/
theorem kuramotoEulerStep_mem_Icc_min_max [Nonempty V] {θ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) ≤ 1) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hθ : ∀ v, θ v ∈ Set.Icc a b) (v : V) :
    Finset.univ.inf' univ_nonempty θ ≤ kuramotoEulerStep G K h θ v ∧
      kuramotoEulerStep G K h θ v ≤ Finset.univ.sup' univ_nonempty θ := by classical
  rw [← kuramotoWeight_mul_vec G K h θ v]
  set m := Finset.univ.inf' univ_nonempty θ; set M := Finset.univ.sup' univ_nonempty θ
  have h1 := sum_kuramotoWeight G K h θ v
  have hnn := kuramotoWeight_nonneg G K h hK hh hstep hab hpi hθ v
  exact ⟨(by rw [← sum_mul, h1, one_mul] : m = ∑ u, kuramotoWeight G K h θ v u * m).trans_le
      (sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (inf'_le θ (mem_univ u)) (hnn u)),
    (sum_le_sum (g := fun u ↦ kuramotoWeight G K h θ v u * M) fun u _ ↦
      mul_le_mul_of_nonneg_left (le_sup' θ (mem_univ u)) (hnn u)).trans_eq <|
      by rw [← sum_mul, h1, one_mul]⟩
/-- Invariance of $[a, b]$ ($b - a < \pi$) along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem kuramotoEulerTrajectory_halfCircle_invariant {θ₀ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) ≤ 1) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hinit : ∀ v, θ₀ v ∈ Set.Icc a b) (k : ℕ) (v : V) :
    kuramotoEulerTrajectory G K h θ₀ k v ∈ Set.Icc a b := by
  induction k generalizing v with | zero => exact hinit v | succ k ih =>
    have : Nonempty V := ⟨v⟩; rw [kuramotoEulerTrajectory_succ]
    have hmm := kuramotoEulerStep_mem_Icc_min_max hK hh hstep hab hpi ih v
    exact ⟨((le_inf'_iff _ _).mpr fun u _ ↦ (ih u).1).trans hmm.1,
      hmm.2.trans ((sup'_le_iff _ _).mpr fun u _ ↦ (ih u).2)⟩
/-- Monotone nondecreasing minimum phase along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem kuramotoEulerTrajectory_min_mono [Nonempty V] {θ₀ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) ≤ 1) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hinit : ∀ v, θ₀ v ∈ Set.Icc a b) :
    Monotone fun k ↦ Finset.univ.inf' univ_nonempty (kuramotoEulerTrajectory G K h θ₀ k) :=
  monotone_nat_of_le_succ fun k ↦ (le_inf'_iff _ _).mpr fun v _ ↦ by
    rw [kuramotoEulerTrajectory_succ]; exact (kuramotoEulerStep_mem_Icc_min_max hK hh hstep hab hpi
      (kuramotoEulerTrajectory_halfCircle_invariant hK hh hstep hab hpi hinit k) v).1
/-- Monotone nonincreasing maximum phase along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem kuramotoEulerTrajectory_max_antitone [Nonempty V] {θ₀ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) ≤ 1) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hinit : ∀ v, θ₀ v ∈ Set.Icc a b) :
    Antitone fun k ↦ Finset.univ.sup' univ_nonempty (kuramotoEulerTrajectory G K h θ₀ k) :=
  antitone_nat_of_succ_le fun k ↦ (sup'_le_iff _ _).mpr fun v _ ↦ by
    rw [kuramotoEulerTrajectory_succ]; exact (kuramotoEulerStep_mem_Icc_min_max hK hh hstep hab hpi
      (kuramotoEulerTrajectory_halfCircle_invariant hK hh hstep hab hpi hinit k) v).2
/-- One-step contraction of `PaperLib.Dynamics.kuramotoEnergy` under $h K \Delta < 1$. -/
theorem kuramotoEulerStep_energy_contraction (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {θ : V → ℝ} (hK : 0 < K) (hh : 0 < h) (hstep : h * K * (G.maxDegree : ℝ) < 1)
    (hab : a ≤ b) (hpi : b - a < Real.pi) (hθ : ∀ v, θ v ∈ Set.Icc a b) :
    let δ := 1 - h * K * (G.maxDegree : ℝ)
    let γ := 4 * δ * h * K * kuramotoSecantFactor (b - a) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    0 < γ ∧ γ < 1 ∧
      kuramotoEnergy (kuramotoEulerStep G K h θ) ≤ (1 - γ) * kuramotoEnergy θ := by classical
  set δ := 1 - h * K * (G.maxDegree : ℝ); set α := kuramotoSecantFactor (b - a)
  set γ := 4 * δ * h * K * α / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
  have hδ : 0 < δ := sub_pos.mpr hstep
  have hα : 0 < α := kuramotoSecantFactor_pos (sub_nonneg.mpr hab) hpi
  have hα1 : α ≤ 1 := kuramotoSecantFactor_le_one (sub_nonneg.mpr hab)
  have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hden : (2 : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
  have hmax_pos : (1 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.one_le_cast.mpr <|
    Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
      obtain ⟨p⟩ := hconn u v; have hbot := SimpleGraph.maxDegree_eq_zero_iff.mp h0
      cases p with | nil => exact huv rfl | cons h _ => simp [hbot] at h
  have hγ_pos : 0 < γ := div_pos (by positivity) (by linarith)
  have hγ_lt : γ < 1 := (div_lt_one (by linarith)).mpr <| by
    have h1 : δ ≤ 1 - h * K := by nlinarith [mul_pos hh hK]
    have h4 : 4 * δ * h * K ≤ 1 := by nlinarith [sq_nonneg (2 * (h * K) - 1), mul_pos hh hK]
    linarith [mul_le_of_le_one_right (show 0 ≤ 4 * δ * h * K by positivity) hα1]
  refine ⟨hγ_pos, hγ_lt, ?_⟩
  let W := kuramotoWeight G K h θ; let S : V → V → ℝ := fun v u ↦ ∑ z : V, W v z * W z u
  have hW_nn : ∀ v u, 0 ≤ W v u := kuramotoWeight_nonneg G K h hK hh hstep.le hab hpi hθ
  have hW_symm : ∀ v u, W v u = W u v := kuramotoWeight_symm G K h θ
  have hW_row : ∀ v, ∑ u : V, W v u = 1 := sum_kuramotoWeight G K h θ
  have hS_nn : ∀ v u, 0 ≤ S v u := fun v u ↦ sum_nonneg fun z _ ↦ mul_nonneg (hW_nn v z) (hW_nn z u)
  have hS_symm : ∀ v u, S v u = S u v :=
    fun v u ↦ sum_congr rfl fun z _ ↦ by rw [hW_symm v z, hW_symm z u, mul_comm]
  have hS_row : ∀ v, ∑ u : V, S v u = 1 :=
    fun v ↦ by simp only [S]; rw [sum_comm]; simp_rw [← mul_sum, hW_row, mul_one]; exact hW_row v
  set m : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ w; let x : V → ℝ := fun v ↦ θ v - m
  have hx_step : ∀ v, kuramotoEulerStep G K h θ v - m = ∑ u : V, W v u * x u := fun v ↦ by
    rw [← kuramotoWeight_mul_vec G K h θ v]
    simp [x, mul_sub, sum_sub_distrib, ← sum_mul, hW_row v, W]
  have hE2 : 2 * kuramotoEnergy (kuramotoEulerStep G K h θ) = ∑ a, ∑ b, S a b * (x a * x b) := by
    rw [show 2 * kuramotoEnergy (kuramotoEulerStep G K h θ) = ∑ v, (∑ u, W v u * x u) ^ 2 by
      simp only [kuramotoEnergy_def, sum_kuramotoEulerStep, ← hx_step]; ring]
    simp_rw [sq, sum_mul, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
    simp_rw [S, sum_mul]; exact sum_congr rfl fun v _ ↦ by rw [hW_symm v a]; ring
  have hrhs : ∑ v, ∑ u, S v u * (x v - x u) ^ 2 =
      2 * ∑ v, (x v) ^ 2 - 2 * ∑ v, ∑ u, S v u * (x v * x u) := by
    have hS1 : ∑ v, ∑ u, S v u * (x v) ^ 2 = ∑ v, (x v) ^ 2 :=
      sum_congr rfl fun v _ ↦ by rw [← sum_mul, hS_row v, one_mul]
    have hS2 : ∑ v, ∑ u, S v u * (x u) ^ 2 = ∑ u, (x u) ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun u _ ↦ by
        rw [sum_congr rfl fun v _ ↦ by rw [hS_symm v u], ← sum_mul, hS_row u, one_mul]
    simp_rw [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]; rw [hS1, hS2]
    linarith [show ∑ v, ∑ u, S v u * (2 * x v * x u) = 2 * ∑ v, ∑ u, S v u * (x v * x u) from by
      simp_rw [mul_sum]; exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ by ring]
  have hE1 : 2 * kuramotoEnergy θ = ∑ v, (x v) ^ 2 := by simp [kuramotoEnergy_def, x, m]
  have h1 : (2 * δ * h * K * α) * ∑ v, ∑ u ∈ G.neighborFinset v, (θ u - θ v) ^ 2 ≤
      ∑ v, ∑ u, S v u * (x v - x u) ^ 2 := by
    simp_rw [mul_sum]; refine sum_le_sum fun v _ ↦ (sum_le_sum fun u hu ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ ↦ mul_nonneg (hS_nn _ _) (sq_nonneg _))
    have hadj := (G.mem_neighborFinset v u).mp hu
    have : W v v * W v u + W v u * W u u ≤ S v u := by
      simpa [S, sum_pair (G.ne_of_adj hadj)] using sum_le_sum_of_subset_of_nonneg
        (subset_univ ({v, u} : Finset V)) fun z _ _ ↦ mul_nonneg (hW_nn v z) (hW_nn z u)
    have := kuramotoWeight_diag_ge G K h θ hK hh v; have := kuramotoWeight_diag_ge G K h θ hK hh u
    have := kuramotoWeight_adj_ge G K h hK hh hpi hθ hadj
    rw [show (x v - x u) ^ 2 = (θ u - θ v) ^ 2 by simp [x]; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 < h * K * α by positivity]) (sq_nonneg _)
  have hγE : γ * kuramotoEnergy θ ≤
      (δ * h * K * α / 2) * ∑ v, ∑ u ∈ G.neighborFinset v, (θ u - θ v) ^ 2 :=
    (mul_le_mul_of_nonneg_left (kuramotoEnergy_le_poincare hconn θ) hγ_pos.le).trans_eq <| by
      dsimp only [γ]; field_simp [show (Fintype.card V : ℝ) ≠ 0 by linarith,
        show (Fintype.card V : ℝ) - 1 ≠ 0 by linarith]; ring
  linarith
private lemma kuramotoEulerTrajectory_energy_le (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {θ₀ : V → ℝ} (hK : 0 < K) (hh : 0 < h) (hstep : h * K * (G.maxDegree : ℝ) < 1)
    (hab : a ≤ b) (hpi : b - a < Real.pi) (hinit : ∀ v, θ₀ v ∈ Set.Icc a b) :
    let δ := 1 - h * K * (G.maxDegree : ℝ)
    let γ := 4 * δ * h * K * kuramotoSecantFactor (b - a) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    0 < γ ∧ γ < 1 ∧ ∀ k : ℕ,
      kuramotoEnergy (kuramotoEulerTrajectory G K h θ₀ k) ≤ (1 - γ) ^ k * kuramotoEnergy θ₀ := by
  dsimp only; have h0 := kuramotoEulerStep_energy_contraction hconn hcard hK hh hstep hab hpi hinit
  refine ⟨h0.1, h0.2.1, fun k ↦ ?_⟩; induction k with | zero => simp | succ k ih =>
    rw [kuramotoEulerTrajectory_succ, pow_succ', mul_assoc]
    exact (kuramotoEulerStep_energy_contraction hconn hcard hK hh hstep hab hpi
      (kuramotoEulerTrajectory_halfCircle_invariant hK hh hstep.le hab hpi hinit k)).2.2.trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h0.2.1.le))
/-- Geometric phase-difference contraction along `PaperLib.Dynamics.kuramotoEulerTrajectory`. -/
theorem kuramotoEulerTrajectory_halfCircle_geom_sync (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {θ₀ : V → ℝ} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) < 1) (hab : a ≤ b) (hpi : b - a < Real.pi)
    (hinit : ∀ v, θ₀ v ∈ Set.Icc a b) (k : ℕ) (u v : V) :
    let δ := 1 - h * K * (G.maxDegree : ℝ)
    let γ := 4 * δ * h * K * kuramotoSecantFactor (b - a) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    |kuramotoEulerTrajectory G K h θ₀ k u - kuramotoEulerTrajectory G K h θ₀ k v| ≤
      (b - a) * Real.sqrt (Fintype.card V : ℝ) * Real.sqrt ((1 - γ) ^ k) := by
  dsimp only; have he := kuramotoEulerTrajectory_energy_le hconn hcard hK hh hstep hab hpi hinit
  have h1γ := sub_nonneg.mpr he.2.1.le; refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (pow_nonneg h1γ k)]
  have := sq_sub_le_four_mul_kuramotoEnergy (kuramotoEulerTrajectory G K h θ₀ k) u v
  have := he.2.2 k; have := kuramotoEnergy_le_card_mul_sq_div_four hinit
  nlinarith [pow_nonneg h1γ k]
/-- Convergence of `PaperLib.Dynamics.kuramotoEulerTrajectory` to the initial mean phase. -/
theorem kuramotoEulerTrajectory_halfCircle_tendsto_mean (hconn : G.Connected) {θ₀ : V → ℝ}
    (hK : 0 < K) (hh : 0 < h) (hstep : h * K * (G.maxDegree : ℝ) < 1)
    (hab : a ≤ b) (hpi : b - a < Real.pi) (hinit : ∀ v, θ₀ v ∈ Set.Icc a b) (v : V) :
    Filter.Tendsto (fun k ↦ kuramotoEulerTrajectory G K h θ₀ k v) Filter.atTop
      (nhds ((Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ₀ w)) := by
  set m : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ w : V, θ₀ w
  by_cases hcard : 2 ≤ Fintype.card V
  · have he := kuramotoEulerTrajectory_energy_le hconn hcard hK hh hstep hab hpi hinit
    have h1γ := sub_nonneg.mpr he.2.1.le; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h1γ (sub_lt_self 1 he.1)
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0 |>.comp hp).const_mul
        (Real.sqrt (2 * kuramotoEnergy θ₀)))
    rw [Real.norm_eq_abs]; refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (kuramotoEnergy_nonneg θ₀),
      Real.sq_sqrt (pow_nonneg h1γ k)]
    have h1 : (kuramotoEulerTrajectory G K h θ₀ k v - m) ^ 2 ≤
        2 * kuramotoEnergy (kuramotoEulerTrajectory G K h θ₀ k) := by
      simpa [m, sum_kuramotoEulerTrajectory] using
        sq_sub_mean_le_two_mul_kuramotoEnergy (kuramotoEulerTrajectory G K h θ₀ k) v
    have h2 := he.2.2 k; nlinarith
  · have hconst : ∀ k : ℕ, kuramotoEulerTrajectory G K h θ₀ k v = m := fun k ↦ by
      simpa [m, sum_kuramotoEulerTrajectory] using
        eq_mean_of_card_lt_two hcard (kuramotoEulerTrajectory G K h θ₀ k) v
    simp [hconst]
/-- Torus forward-Euler half-circle synchronization on `AddCircle (2 * Real.pi)`. -/
theorem kuramotoEulerTrajectoryCircle_halfCircle_sync (hconn : G.Connected)
    {X₀ : V → AddCircle (2 * Real.pi)} (hK : 0 < K) (hh : 0 < h)
    (hstep : h * K * (G.maxDegree : ℝ) < 1) (hhc : IsHalfCircleConcentrated (2 * Real.pi) X₀) :
    (∀ k : ℕ,
      IsHalfCircleConcentrated (2 * Real.pi) (kuramotoEulerTrajectoryCircle G K h X₀ k)) ∧
    ∀ u v : V, Filter.Tendsto (fun k ↦
      ‖kuramotoEulerTrajectoryCircle G K h X₀ k u - kuramotoEulerTrajectoryCircle G K h X₀ k v‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨a, b, hab0, hpi', hlift⟩ := hhc
  have hab : a ≤ b := sub_nonneg.mp hab0; have hpi : b - a < Real.pi := by linarith
  choose θ₀ hθ₀_mem hθ₀_coe using hlift
  rw [show X₀ = fun w ↦ (θ₀ w : AddCircle (2 * Real.pi)) from funext fun w ↦ (hθ₀_coe w).symm]
  have hinv := kuramotoEulerTrajectory_halfCircle_invariant hK hh hstep.le hab hpi hθ₀_mem
  refine ⟨fun k ↦ ⟨a, b, hab0, hpi', fun v ↦ ⟨kuramotoEulerTrajectory G K h θ₀ k v,
    hinv k v, (kuramotoEulerTrajectoryCircle_coe G K h θ₀ k v).symm⟩⟩, fun u v ↦ ?_⟩
  have hsub : Filter.Tendsto (fun k ↦
      |kuramotoEulerTrajectory G K h θ₀ k u - kuramotoEulerTrajectory G K h θ₀ k v|)
      Filter.atTop (nhds 0) := by
    have hu := kuramotoEulerTrajectory_halfCircle_tendsto_mean hconn hK hh hstep hab hpi hθ₀_mem u
    have hv := kuramotoEulerTrajectory_halfCircle_tendsto_mean hconn hK hh hstep hab hpi hθ₀_mem v
    simpa [sub_self] using (hu.sub hv).abs
  convert hsub using 1; ext k
  rw [kuramotoEulerTrajectoryCircle_coe, kuramotoEulerTrajectoryCircle_coe]
  exact norm_sub_addCircle_eq_abs_of_mem_Icc hpi (hinv k u) (hinv k v)

end HalfCircleEuler

/-! ### Non-synchronizing twisted and splay equilibria on cycles and complete graphs -/

section TwistedEquilibria

/-- Uniformly spaced twisted/splay configuration $\theta^*(j) = 2\pi j / n$ on `Fin n`. -/
@[expose] noncomputable def kuramotoTwistedCycle (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.pi * (j : ℝ) / (n : ℝ)
/-- Definitional unfolding of `PaperLib.Dynamics.kuramotoTwistedCycle`. -/
theorem kuramotoTwistedCycle_def (n : ℕ) :
    kuramotoTwistedCycle n = fun j : Fin n ↦ 2 * Real.pi * (j : ℝ) / (n : ℝ) := rfl
/-- Pointwise evaluation of `PaperLib.Dynamics.kuramotoTwistedCycle`. -/
@[simp, grind =] theorem kuramotoTwistedCycle_apply (n : ℕ) (j : Fin n) :
    kuramotoTwistedCycle n j = 2 * Real.pi * (j : ℝ) / (n : ℝ) := rfl
/-- On $K_n$ ($n \ge 2$), `PaperLib.Dynamics.kuramotoTwistedCycle` is a zero-drift equilibrium. -/
theorem kuramotoVectorField_top_kuramotoTwistedCycle {n : ℕ} (hn : 2 ≤ n) (K : ℝ) :
    kuramotoVectorField (⊤ : SimpleGraph (Fin n)) K 0 (kuramotoTwistedCycle n) = 0 := by classical
  ext v; simp only [kuramotoVectorField_def, Pi.zero_apply, zero_add]
  have hKsum : ∑ u : Fin n, (if (⊤ : SimpleGraph (Fin n)).Adj v u then
        K * Real.sin (kuramotoTwistedCycle n u - kuramotoTwistedCycle n v) else 0) =
      K * ∑ u : Fin n, Real.sin (kuramotoTwistedCycle n u - kuramotoTwistedCycle n v) := by
    rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_; simp only [SimpleGraph.top_adj]
    split_ifs with h <;> [rfl; rw [not_ne_iff.mp h, sub_self, Real.sin_zero, mul_zero]]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hkn : (k : ℂ) * (n : ℂ) = 1 := mul_right_cancel₀ h2piI <| by
      have hm := congrArg (· * (n : ℂ)) hk; rw [div_mul_cancel₀ _ hn_ne] at hm
      linear_combination -hm
    have hki : k * (n : ℤ) = 1 := by exact_mod_cast hkn
    have := Int.le_of_dvd zero_lt_one ⟨k, by rw [mul_comm, hki]⟩; omega
  have hgeom : ∑ u : Fin n, Complex.exp (Complex.I * (kuramotoTwistedCycle n u : ℂ)) = 0 := by
    simp_rw [show ∀ u : Fin n,
        Complex.exp (Complex.I * (kuramotoTwistedCycle n u : ℂ)) = ζ ^ (u : ℕ) from fun u ↦ by
      rw [← Complex.exp_natCast_mul]; congr 1; simp [kuramotoTwistedCycle_apply]; ring]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ζ ^ j), geom_sum_eq hζ_ne, ← Complex.exp_natCast_mul,
      show (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I by
        field_simp [hn_ne], Complex.exp_two_pi_mul_I, sub_self, zero_div]
  have him : ∑ u : Fin n, Real.sin (kuramotoTwistedCycle n u - kuramotoTwistedCycle n v) =
      (Complex.exp (-(Complex.I * (kuramotoTwistedCycle n v : ℂ))) *
        ∑ u : Fin n, Complex.exp (Complex.I * (kuramotoTwistedCycle n u : ℂ))).im := by
    rw [mul_sum, Complex.im_sum]; refine sum_congr rfl fun u _ ↦ ?_
    rw [← Complex.exp_add, show -(Complex.I * (kuramotoTwistedCycle n v : ℂ)) +
        Complex.I * (kuramotoTwistedCycle n u : ℂ) =
        ((kuramotoTwistedCycle n u - kuramotoTwistedCycle n v : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
  rw [hKsum, him, hgeom, mul_zero, Complex.zero_im, mul_zero]
/-- On $K_n$ ($n \ge 2$), `PaperLib.Dynamics.kuramotoTwistedCycle` is fixed by Euler steps. -/
theorem kuramotoEulerStep_top_kuramotoTwistedCycle {n : ℕ} (hn : 2 ≤ n) (K h : ℝ) :
    kuramotoEulerStep (⊤ : SimpleGraph (Fin n)) K h (kuramotoTwistedCycle n) =
      kuramotoTwistedCycle n := by
  ext v; rw [kuramotoEulerStep, kuramotoVectorField_top_kuramotoTwistedCycle hn K]; simp
/-- On $K_n$ ($n \ge 2$), `PaperLib.Dynamics.kuramotoTwistedCycle` is a flow equilibrium. -/
theorem kuramotoFlow_top_kuramotoTwistedCycle {n : ℕ} (hn : 2 ≤ n) (K t : ℝ) :
    kuramotoFlow (⊤ : SimpleGraph (Fin n)) K 0 t (kuramotoTwistedCycle n) =
      kuramotoTwistedCycle n :=
  congrFun (kuramoto_solution_unique (⊤ : SimpleGraph (Fin n)) K 0 (t₀ := 0)
    (θ₂ := fun _ ↦ kuramotoTwistedCycle n) (kuramotoFlow_isKuramotoSolution _ K 0 _)
    (fun s _ ↦ (kuramotoVectorField_top_kuramotoTwistedCycle hn K).symm ▸ hasDerivAt_const s _)
    (by simp)) t
/-- For $n \ge 2$, `PaperLib.Dynamics.kuramotoTwistedCycle` is unsynchronized on the circle. -/
theorem not_isSynchronized_kuramotoTwistedCycle_circle_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsSynchronized (fun j : Fin n ↦ (kuramotoTwistedCycle n j : AddCircle (2 * Real.pi))) := by
  intro hsync; obtain ⟨m, hm⟩ := exists_int_mul_two_pi_eq_sub (hsync ⟨1, by omega⟩ ⟨0, by omega⟩)
  simp only [kuramotoTwistedCycle_apply, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div,
    zero_add, mul_one] at hm
  have hdiv : (1 : ℝ) / (n : ℝ) = (m : ℝ) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by rw [mul_one_div, hm, mul_comm])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm1 : (0 : ℤ) < m := Int.cast_pos.mp (hdiv ▸ div_pos one_pos hn_pos)
  have hm2 : m < (1 : ℤ) := Int.cast_lt.mp <| by
    simpa using hdiv ▸ (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 1 < n))
  omega
/-- For $n \ge 3$, `PaperLib.Dynamics.kuramotoTwistedCycle` is unsynchronized in $\mathbb{R}^n$. -/
theorem not_isSynchronized_kuramotoTwistedCycle {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsSynchronized (kuramotoTwistedCycle n) := fun hsync ↦
  not_isSynchronized_kuramotoTwistedCycle_circle_of_two_le (by omega)
    fun u v ↦ congrArg (fun r : ℝ ↦ (r : AddCircle (2 * Real.pi))) (hsync u v)
/-- For $n \ge 3$, `PaperLib.Dynamics.kuramotoTwistedCycle` is unsynchronized on the circle. -/
theorem not_isSynchronized_kuramotoTwistedCycle_circle {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsSynchronized (fun j : Fin n ↦ (kuramotoTwistedCycle n j : AddCircle (2 * Real.pi))) :=
  not_isSynchronized_kuramotoTwistedCycle_circle_of_two_le (by omega)
/-- For $n \ge 3$, `PaperLib.Dynamics.kuramotoTwistedCycle` is not half-circle concentrated. -/
theorem not_isHalfCircleConcentrated_kuramotoTwistedCycle_circle {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsHalfCircleConcentrated (2 * Real.pi)
      (fun j : Fin n ↦ (kuramotoTwistedCycle n j : AddCircle (2 * Real.pi))) := by
  intro hhc; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected :=
    ⟨fun u v ↦ if huv : u = v then ⟨huv ▸ .nil⟩ else ⟨.cons huv .nil⟩⟩
  set X : Fin n → AddCircle (2 * Real.pi) := fun j ↦ (kuramotoTwistedCycle n j : AddCircle _)
  have hstat : ∀ t : ℝ, kuramotoFlowCircle (⊤ : SimpleGraph (Fin n)) 1 (fun _ ↦ 0) t X = X :=
    fun t ↦ funext fun j ↦ by
      rw [kuramotoFlowCircle_coe]
      exact congrArg (fun r : ℝ ↦ (r : AddCircle (2 * Real.pi)))
        (congrFun (kuramotoFlow_top_kuramotoTwistedCycle (n := n) (by omega) 1 t) j)
  have hsync := (kuramotoFlowCircle_halfCircle_sync hconn (K := 1) (ω₀ := 0) (t₀ := 0)
    (X₀ := X) zero_lt_one (by rw [hstat]; exact hhc)).2
  apply not_isSynchronized_kuramotoTwistedCycle_circle hn; intro u v
  have h0 : Filter.Tendsto (fun _ : ℝ ↦ ‖X u - X v‖) Filter.atTop (nhds 0) := by
    convert hsync u v using 2; simp [hstat]
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h0))
/-- On $C_n$ ($n \ge 3$), `PaperLib.Dynamics.kuramotoTwistedCycle` is a zero-drift equilibrium. -/
theorem kuramotoVectorField_kuramotoTwistedCycle {n : ℕ} (hn : 3 ≤ n) (K : ℝ) :
    kuramotoVectorField (SimpleGraph.cycleGraph n) K 0 (kuramotoTwistedCycle n) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; ext j
  rw [kuramotoVectorField_apply_neighborFinset, Pi.zero_apply, zero_add,
    SimpleGraph.cycleGraph_neighborFinset, sum_pair (by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc j, left_eq_add]; exact ne_of_beq_false rfl),
    ← mul_add]
  have hn_pos : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hplus : ∀ k : Fin (m + 3),
      Real.sin (kuramotoTwistedCycle (m + 3) (k + 1) - kuramotoTwistedCycle (m + 3) k) =
        Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := fun k ↦ by
    by_cases hk : k.val + 1 < m + 3
    · have hv : (k + 1).val = k.val + 1 := by rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hk]
      congr 1; simp only [kuramotoTwistedCycle_apply, hv, Nat.cast_add, Nat.cast_one]
      field_simp [hn_pos]; ring
    · have hk_eq : k.val = m + 2 := by omega
      have hv : (k + 1).val = 0 := by rw [Fin.val_add, Fin.val_one, hk_eq]; simp
      rw [show kuramotoTwistedCycle (m + 3) (k + 1) - kuramotoTwistedCycle (m + 3) k =
          2 * Real.pi / ((m + 3 : ℕ) : ℝ) - 2 * Real.pi by
        simp [kuramotoTwistedCycle_apply, hv, hk_eq]; field_simp [hn_pos]; ring,
        Real.sin_sub_two_pi]
  rw [show kuramotoTwistedCycle (m + 3) (j - 1) - kuramotoTwistedCycle (m + 3) j =
      -(kuramotoTwistedCycle (m + 3) ((j - 1) + 1) - kuramotoTwistedCycle (m + 3) (j - 1)) by
      simp [sub_add_cancel], Real.sin_neg, hplus (j - 1), hplus j, neg_add_cancel, mul_zero]
/-- On $C_n$ ($n \ge 3$), `PaperLib.Dynamics.kuramotoTwistedCycle` is fixed by Euler steps. -/
theorem kuramotoEulerStep_kuramotoTwistedCycle {n : ℕ} (hn : 3 ≤ n) (K h : ℝ) :
    kuramotoEulerStep (SimpleGraph.cycleGraph n) K h (kuramotoTwistedCycle n) =
      kuramotoTwistedCycle n := by
  ext j; rw [kuramotoEulerStep, kuramotoVectorField_kuramotoTwistedCycle hn K]; simp
/-- On $C_n$ ($n \ge 3$), `PaperLib.Dynamics.kuramotoTwistedCycle` is fixed by Euler flow. -/
theorem kuramotoEulerTrajectory_kuramotoTwistedCycle {n : ℕ} (hn : 3 ≤ n) (K h : ℝ) (k : ℕ) :
    kuramotoEulerTrajectory (SimpleGraph.cycleGraph n) K h (kuramotoTwistedCycle n) k =
      kuramotoTwistedCycle n := by
  induction k with | zero => rfl | succ k ih =>
    rw [kuramotoEulerTrajectory_succ, ih, kuramotoEulerStep_kuramotoTwistedCycle hn]
/-- On $C_n$ ($n \ge 3$), `PaperLib.Dynamics.kuramotoTwistedCycle` is a flow equilibrium. -/
theorem kuramotoFlow_kuramotoTwistedCycle {n : ℕ} (hn : 3 ≤ n) (K t : ℝ) :
    kuramotoFlow (SimpleGraph.cycleGraph n) K 0 t (kuramotoTwistedCycle n) =
      kuramotoTwistedCycle n :=
  congrFun (kuramoto_solution_unique (SimpleGraph.cycleGraph n) K 0 (t₀ := 0)
    (θ₂ := fun _ ↦ kuramotoTwistedCycle n) (kuramotoFlow_isKuramotoSolution _ K 0 _)
    (fun s _ ↦ (kuramotoVectorField_kuramotoTwistedCycle hn K).symm ▸ hasDerivAt_const s _)
    (by simp)) t

end TwistedEquilibria

end PaperLib.Dynamics
