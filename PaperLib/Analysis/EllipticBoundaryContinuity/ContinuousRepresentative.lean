module

public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Continuous Zero-Boundary Sobolev Representatives and Global Hölder Patching

This module develops continuous zero-boundary representatives for homogeneous Dirichlet Sobolev
classes `W^{1,p}_0(Ω, μ)` on finite-dimensional real inner product spaces, establishes the
converse zero-trace characterization and essential supremum norm identity on bounded open domains,
proves the geometric global Hölder patching theorem combining interior Hölder oscillation bounds
with boundary power-law decay, and constructs the canonical one-dimensional `W^{1,2}_0((a, b))`
continuous zero-boundary representative with sharp `1/2`-Hölder and uniform gradient bounds.

## Main declarations

* `TauCeti.closureSupNorm`: the closure supremum norm `sup_{x ∈ closure S} |g x|`.
* `TauCeti.W1p0.IsContinuousRepresentative`: predicate asserting that `uc : E → ℝ` is continuous on
  `closure Ω`, vanishes outside `Ω`, and agrees `μ`-almost everywhere on `Ω` with `u ∈ W^{1,p}_0`.
* `TauCeti.W1p0.dirichletSupNorm`: combined Dirichlet--uniform norm `‖u‖_{W^{1,p}} + ‖uc‖_{C(Ω̄)}`.
* `TauCeti.W1p0.IsContinuousRepresentative.continuous`,
  `TauCeti.W1p0.IsContinuousRepresentative.unique`: global continuity on `E` and pointwise
  uniqueness of continuous zero-boundary representatives.
* `TauCeti.W1p.exists_mem_w1p0Submodule_and_isContinuousRepresentative`: converse zero-trace
  characterization on bounded open sets for `1 ≤ p < ∞`.
* `TauCeti.W1p0.IsContinuousRepresentative.memLp_top`,
  `TauCeti.W1p0.IsContinuousRepresentative.toReal_eLpNorm_top_eq`: `L^∞(Ω, μ)` membership and
  equality `‖u‖_{L^∞(Ω, μ)} = ‖uc‖_{C(Ω̄)}` on bounded open sets.
* `TauCeti.exists_holderWith_of_interior_and_boundary_decay`,
  `TauCeti.exists_holderWith_of_interior_and_min_boundary_decay`: global `α`-Hölder regularity on
  all of `E` from interior ball Hölder estimates and boundary power-law decay.
* `TauCeti.W1p0.exists_isContinuousRepresentative_Ioo`: existence, global `1/2`-Hölder bound, and
  sharp `√((b - a) / 2)` uniform bound for `u ∈ W^{1,2}_0((a, b))`.
-/

public section

open _root_.MeasureTheory Set Filter TopologicalSpace
open scoped Distributions ENNReal NNReal Pointwise Topology

namespace TauCeti

/-! ### Closure supremum norm -/

section ClosureSupNorm

variable {X : Type*} [TopologicalSpace X]

/-- The supremum of `|g x|` over `closure S`, equal to `0` when `S = ∅` or when `|g|` is unbounded
above on `closure S` under the real `sSup` convention, and coinciding with the uniform norm on
`closure S` whenever `closure S` is compact and `g` is continuous on `closure S`. -/
noncomputable def closureSupNorm (S : Set X) (g : X → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' closure S)

/-- Defining formula for `TauCeti.closureSupNorm`. -/
theorem closureSupNorm_def (S : Set X) (g : X → ℝ) :
    closureSupNorm S g = sSup ((fun x ↦ |g x|) '' closure S) := by rfl

/-- The closure supremum norm over the empty set is zero. -/
@[simp, grind =]
theorem closureSupNorm_empty (g : X → ℝ) : closureSupNorm (∅ : Set X) g = 0 := by
  simp [closureSupNorm]

/-- The closure supremum norm of the zero function is zero. -/
@[simp, grind =]
theorem closureSupNorm_zero (S : Set X) : closureSupNorm S (0 : X → ℝ) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
  · rintro _ ⟨_, -, rfl⟩
    simp
  · rintro _ ⟨_, -, rfl⟩
    simp

/-- The closure supremum norm is invariant under negation. -/
@[simp, grind =]
theorem closureSupNorm_neg (S : Set X) (g : X → ℝ) :
    closureSupNorm S (-g) = closureSupNorm S g := by
  simp [closureSupNorm]

/-- The closure supremum norm is always nonnegative. -/
theorem closureSupNorm_nonneg (S : Set X) (g : X → ℝ) : 0 ≤ closureSupNorm S g := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact abs_nonneg (g x)

/-- Real scalar homogeneity of the closure supremum norm. -/
theorem closureSupNorm_smul (S : Set X) (c : ℝ) (g : X → ℝ) :
    closureSupNorm S (c • g) = |c| * closureSupNorm S g := by
  rw [closureSupNorm, closureSupNorm]
  have himg : ((fun x ↦ |(c • g) x|) '' closure S) = |c| • ((fun x ↦ |g x|) '' closure S) := by
    ext y
    simp only [mem_image, Pi.smul_apply, smul_eq_mul, abs_mul, Set.mem_smul_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨|g x|, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Pointwise bound `|g x| ≤ closureSupNorm S g` for `x ∈ closure S` when `|g|` is bounded above on
`closure S`. -/
theorem abs_le_closureSupNorm {S : Set X} {g : X → ℝ}
    (hbdd : BddAbove ((fun x ↦ |g x|) '' closure S)) {x : X} (hx : x ∈ closure S) :
    |g x| ≤ closureSupNorm S g :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- When `|g|` is bounded above on `closure S` and `0 ≤ M`, `closureSupNorm S g ≤ M` holds if and
only if `|g x| ≤ M` for all `x ∈ closure S`. -/
theorem closureSupNorm_le_iff {S : Set X} {g : X → ℝ}
    (hbdd : BddAbove ((fun x ↦ |g x|) '' closure S)) {M : ℝ} (hM : 0 ≤ M) :
    closureSupNorm S g ≤ M ↔ ∀ x ∈ closure S, |g x| ≤ M := by
  refine ⟨fun h x hx ↦ (abs_le_closureSupNorm hbdd hx).trans h, fun h ↦ ?_⟩
  refine Real.sSup_le ?_ hM
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Triangle inequality for `TauCeti.closureSupNorm` on functions bounded on `closure S`. -/
theorem closureSupNorm_add_le {S : Set X} {f g : X → ℝ}
    (hf : BddAbove ((fun x ↦ |f x|) '' closure S))
    (hg : BddAbove ((fun x ↦ |g x|) '' closure S)) :
    closureSupNorm S (f + g) ≤ closureSupNorm S f + closureSupNorm S g := by
  refine Real.sSup_le ?_ (add_nonneg (closureSupNorm_nonneg S f) (closureSupNorm_nonneg S g))
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_add_le (f x) (g x)).trans
    (add_le_add (abs_le_closureSupNorm hf hx) (abs_le_closureSupNorm hg hx))

end ClosureSupNorm

/-! ### Continuous zero-boundary Dirichlet representatives -/

section ContinuousRepresentative

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A function `uc : E → ℝ` is a continuous zero-boundary representative of
`u ∈ W^{1,p}_0(Ω, μ)` if `uc` is continuous on `closure Ω`, vanishes identically outside `Ω`, and
agrees `μ`-almost everywhere on `Ω` with `u`. -/
def W1p0.IsContinuousRepresentative (u : W1p0 mu Omega p) (uc : E → ℝ) : Prop :=
  ContinuousOn uc (closure (Omega : Set E)) ∧
    (∀ x ∉ (Omega : Set E), uc x = 0) ∧
    uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega p)

/-- Unfolding equation for `TauCeti.W1p0.IsContinuousRepresentative`. -/
theorem W1p0.isContinuousRepresentative_def (u : W1p0 mu Omega p) (uc : E → ℝ) :
    W1p0.IsContinuousRepresentative u uc =
      (ContinuousOn uc (closure (Omega : Set E)) ∧
        (∀ x ∉ (Omega : Set E), uc x = 0) ∧
        uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega p)) := by rfl

/-- Characterization of `TauCeti.W1p0.IsContinuousRepresentative` by continuity on `closure Ω`,
vanishing outside `Ω`, and `μ`-almost everywhere agreement on `Ω`. -/
@[simp, grind =]
theorem W1p0.isContinuousRepresentative_iff {u : W1p0 mu Omega p} {uc : E → ℝ} :
    W1p0.IsContinuousRepresentative u uc ↔
      ContinuousOn uc (closure (Omega : Set E)) ∧
        (∀ x ∉ (Omega : Set E), uc x = 0) ∧
        uc =ᵐ[mu.restrict Omega] W1p.value (u : W1p mu Omega p) := by rfl

/-- Combined Dirichlet--uniform norm `‖u‖_{W^{1,p}(Ω, μ)} + ‖uc‖_{C(closure Ω)}` for a zero-trace
Sobolev element `u` and a function `uc : E → ℝ`. -/
noncomputable def W1p0.dirichletSupNorm (u : W1p0 mu Omega p) (uc : E → ℝ) : ℝ :=
  ‖(u : W1p mu Omega p)‖ + closureSupNorm (Omega : Set E) uc

/-- Evaluation formula for the combined Dirichlet--uniform norm `TauCeti.W1p0.dirichletSupNorm`. -/
@[simp, grind =]
theorem W1p0.dirichletSupNorm_apply (u : W1p0 mu Omega p) (uc : E → ℝ) :
    W1p0.dirichletSupNorm u uc =
      ‖(u : W1p mu Omega p)‖ + closureSupNorm (Omega : Set E) uc := by rfl

/-- Nonnegativity of the combined Dirichlet--uniform norm. -/
theorem W1p0.dirichletSupNorm_nonneg (u : W1p0 mu Omega p) (uc : E → ℝ) :
    0 ≤ W1p0.dirichletSupNorm u uc :=
  add_nonneg (norm_nonneg _) (closureSupNorm_nonneg _ _)

/-- The Sobolev norm of `u` is bounded by `TauCeti.W1p0.dirichletSupNorm`. -/
theorem W1p0.norm_le_dirichletSupNorm (u : W1p0 mu Omega p) (uc : E → ℝ) :
    ‖(u : W1p mu Omega p)‖ ≤ W1p0.dirichletSupNorm u uc :=
  le_add_of_nonneg_right (closureSupNorm_nonneg _ _)

/-- The closure supremum norm of `uc` is bounded by `TauCeti.W1p0.dirichletSupNorm`. -/
theorem W1p0.closureSupNorm_le_dirichletSupNorm (u : W1p0 mu Omega p) (uc : E → ℝ) :
    closureSupNorm (Omega : Set E) uc ≤ W1p0.dirichletSupNorm u uc :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- Every continuous zero-boundary representative vanishes on `frontier Ω`. -/
theorem W1p0.IsContinuousRepresentative.eq_zero_on_frontier {u : W1p0 mu Omega p} {uc : E → ℝ}
    (h : W1p0.IsContinuousRepresentative u uc) {x : E} (hx : x ∈ frontier (Omega : Set E)) :
    uc x = 0 := by
  rw [Omega.isOpen.frontier_eq] at hx
  exact h.2.1 x hx.2

/-- A function continuous on `closure U` for an open set `U` and vanishing outside `U` is
continuous on the entire ambient space. -/
private lemma continuous_of_continuousOn_closure_of_eq_zero_compl {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {g : X → ℝ} (hg : ContinuousOn g (closure U))
    (hg0 : ∀ x ∉ U, g x = 0) : Continuous g := by
  rw [← continuousOn_univ]
  have hcov : closure U ∪ closure Uᶜ = univ := by
    rw [← closure_union, union_compl_self, closure_univ]
  rw [← hcov]
  refine ContinuousOn.union_of_isClosed hg ?_ isClosed_closure isClosed_closure
  refine (continuousOn_const (c := (0 : ℝ))).congr ?_
  rw [hU.isClosed_compl.closure_eq]
  intro x hx
  exact hg0 x hx

/-- Every continuous zero-boundary representative of `u ∈ W^{1,p}_0(Ω, μ)` is globally continuous
on all of `E`. -/
theorem W1p0.IsContinuousRepresentative.continuous {u : W1p0 mu Omega p} {uc : E → ℝ}
    (h : W1p0.IsContinuousRepresentative u uc) : Continuous uc :=
  continuous_of_continuousOn_closure_of_eq_zero_compl Omega.isOpen h.1 h.2.1

/-- Pointwise uniqueness on `E` of continuous zero-boundary representatives of a given
`u ∈ W^{1,p}_0(Ω, μ)`. -/
theorem W1p0.IsContinuousRepresentative.unique {u : W1p0 mu Omega p} {uc₁ uc₂ : E → ℝ}
    (h₁ : W1p0.IsContinuousRepresentative u uc₁)
    (h₂ : W1p0.IsContinuousRepresentative u uc₂) : uc₁ = uc₂ := by
  have hae : uc₁ =ᵐ[mu.restrict Omega] uc₂ := h₁.2.2.trans h₂.2.2.symm
  have heqOn : EqOn uc₁ uc₂ (Omega : Set E) :=
    Measure.eqOn_open_of_ae_eq hae Omega.isOpen
      h₁.continuous.continuousOn h₂.continuous.continuousOn
  funext x
  by_cases hx : x ∈ (Omega : Set E)
  · exact heqOn hx
  · rw [h₁.2.1 x hx, h₂.2.1 x hx]

/-- The zero function on `E` is the continuous zero-boundary representative of `0 ∈ W^{1,p}_0`. -/
theorem W1p0.isContinuousRepresentative_zero :
    W1p0.IsContinuousRepresentative (0 : W1p0 mu Omega p) (0 : E → ℝ) := by
  refine ⟨continuousOn_const, fun _ _ ↦ rfl, ?_⟩
  rw [Submodule.coe_zero, map_zero]
  exact (Lp.coeFn_zero ℝ p (mu.restrict Omega)).symm

/-- Closure of continuous zero-boundary representatives under addition. -/
theorem W1p0.IsContinuousRepresentative.add {u v : W1p0 mu Omega p} {uc vc : E → ℝ}
    (hu : W1p0.IsContinuousRepresentative u uc)
    (hv : W1p0.IsContinuousRepresentative v vc) :
    W1p0.IsContinuousRepresentative (u + v) (uc + vc) := by
  refine ⟨hu.1.add hv.1, fun x hx ↦ by simp [hu.2.1 x hx, hv.2.1 x hx], ?_⟩
  rw [Submodule.coe_add]
  exact (hu.2.2.add hv.2.2).trans (W1p.value_add_ae _ _).symm

/-- Closure of continuous zero-boundary representatives under negation. -/
theorem W1p0.IsContinuousRepresentative.neg {u : W1p0 mu Omega p} {uc : E → ℝ}
    (hu : W1p0.IsContinuousRepresentative u uc) :
    W1p0.IsContinuousRepresentative (-u) (-uc) := by
  refine ⟨hu.1.neg, fun x hx ↦ by simp [hu.2.1 x hx], ?_⟩
  rw [Submodule.coe_neg]
  exact hu.2.2.neg.trans (W1p.value_neg_ae _).symm

/-- Closure of continuous zero-boundary representatives under real scalar multiplication. -/
theorem W1p0.IsContinuousRepresentative.smul (c : ℝ) {u : W1p0 mu Omega p} {uc : E → ℝ}
    (hu : W1p0.IsContinuousRepresentative u uc) :
    W1p0.IsContinuousRepresentative (c • u) (c • uc) := by
  refine ⟨continuousOn_const.smul hu.1, fun x hx ↦ by simp [hu.2.1 x hx], ?_⟩
  rw [Submodule.coe_smul]
  exact (hu.2.2.const_smul c).trans (W1p.value_smul_ae c _).symm

/-- Closure of continuous zero-boundary representatives under subtraction. -/
theorem W1p0.IsContinuousRepresentative.sub {u v : W1p0 mu Omega p} {uc vc : E → ℝ}
    (hu : W1p0.IsContinuousRepresentative u uc)
    (hv : W1p0.IsContinuousRepresentative v vc) :
    W1p0.IsContinuousRepresentative (u - v) (uc - vc) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hu.add hv.neg

/-- Every compactly supported smooth test function `φ ∈ C_c^∞(Ω)` is the continuous zero-boundary
representative of its canonical class in `W^{1,p}_0(Ω, μ)`. -/
theorem W1p0.isContinuousRepresentative_ofTestFunction (phi : 𝓓(Omega, ℝ)) :
    W1p0.IsContinuousRepresentative
      (⟨W1p.ofTestFunctionₗ mu Omega p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ :
        W1p0 mu Omega p)
      (phi : E → ℝ) :=
  ⟨phi.continuous.continuousOn,
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun hc ↦ hx (phi.tsupport_subset hc),
    (W1p.value_ofTestFunctionₗ_ae phi).symm⟩

/-- Whenever `Ω ≠ E`, the constant function `1` never represents any `u ∈ W^{1,p}_0(Ω, μ)`. -/
theorem W1p0.not_isContinuousRepresentative_const_one (hOmega : (Omega : Set E) ≠ univ)
    (u : W1p0 mu Omega p) :
    ¬ W1p0.IsContinuousRepresentative u (Function.const E (1 : ℝ)) := by
  intro h
  obtain ⟨x, hx⟩ := nonempty_compl.2 hOmega
  have h0 : Function.const E (1 : ℝ) x = 0 := h.2.1 x hx
  simp at h0

/-- On the open unit ball of any nontrivial finite-dimensional real inner product space, there
exists a nonzero `u ∈ W^{1,p}_0(B_1(0), μ)` admitting a nonzero continuous zero-boundary
representative, while the constant function `1` represents no element of `W^{1,p}_0(B_1(0), μ)`. -/
theorem W1p0.exists_nonzero_isContinuousRepresentative_unitBall [Nontrivial E] :
    (∃ (u : W1p0 mu ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ p) (uc : E → ℝ),
      u ≠ 0 ∧ uc ≠ 0 ∧ W1p0.IsContinuousRepresentative u uc) ∧
    (∀ u : W1p0 mu ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ p,
      ¬ W1p0.IsContinuousRepresentative u (Function.const E (1 : ℝ))) := by
  let B : Opens E := ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩
  constructor
  · obtain ⟨g, hgs, hgc, hg, -, hg0⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one) :
          Metric.ball (0 : E) 1 ∈ 𝓝 (0 : E))
    let phi : 𝓓(B, ℝ) := ⟨g, hg, hgc, hgs⟩
    let u : W1p0 mu B p :=
      ⟨W1p.ofTestFunctionₗ mu B p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have hg_ne : g ≠ 0 := by
      intro hzero
      have hval : g 0 = 0 := by simp [hzero]
      linarith
    have hu_ne : u ≠ 0 := by
      intro hzero
      have hphi : phi = 0 := by
        apply W1p.ofTestFunctionₗ_injective (mu := mu) (Omega := B) (p := p)
        simpa [u] using congrArg Subtype.val hzero
      apply hg_ne
      ext x
      exact congrArg (fun q : 𝓓(B, ℝ) ↦ q x) hphi
    exact ⟨u, g, hu_ne, hg_ne, W1p0.isContinuousRepresentative_ofTestFunction phi⟩
  · refine W1p0.not_isContinuousRepresentative_const_one ?_
    intro huniv
    have hb : Bornology.IsBounded (univ : Set E) := by
      rw [← huniv]
      exact Metric.isBounded_ball
    exact NormedSpace.unbounded_univ ℝ E hb

/-- Converse zero-trace characterization on bounded open domains: for `1 ≤ p < ∞`, if
`w ∈ W^{1,p}(Ω, μ)` agrees `μ`-almost everywhere on `Ω` with a function `g : E → ℝ` continuous on
`closure Ω` and vanishing outside `Ω`, then `w ∈ W^{1,p}_0(Ω, μ)` and `g` is its continuous
zero-boundary representative. -/
theorem W1p.exists_mem_w1p0Submodule_and_isContinuousRepresentative (hp : p ≠ ∞)
    (hb : Bornology.IsBounded (Omega : Set E)) {w : W1p mu Omega p} {g : E → ℝ}
    (hg : ContinuousOn g (closure (Omega : Set E)))
    (hg0 : ∀ x ∉ (Omega : Set E), g x = 0)
    (hw : g =ᵐ[mu.restrict Omega] W1p.value w) :
    ∃ hw0 : w ∈ w1p0Submodule mu Omega p,
      W1p0.IsContinuousRepresentative (⟨w, hw0⟩ : W1p0 mu Omega p) g := by
  have hg_fr : ∀ x ∈ frontier (Omega : Set E), g x = 0 := by
    intro x hx
    rw [Omega.isOpen.frontier_eq] at hx
    exact hg0 x hx.2
  have hw0 : w ∈ w1p0Submodule mu Omega p :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure hp hb hg hg_fr hw.symm
  exact ⟨hw0, hg, hg0, hw⟩

/-- On a bounded open set `Ω`, every `u ∈ W^{1,p}_0(Ω, μ)` admitting a continuous zero-boundary
representative `uc` belongs to `L^∞(Ω, μ)`. -/
theorem W1p0.IsContinuousRepresentative.memLp_top
    (hb : Bornology.IsBounded (Omega : Set E)) {u : W1p0 mu Omega p} {uc : E → ℝ}
    (h : W1p0.IsContinuousRepresentative u uc) :
    MemLp (W1p.value (u : W1p mu Omega p)) ∞ (mu.restrict Omega) := by
  have hbdd : BddAbove ((fun x ↦ |uc x|) '' closure (Omega : Set E)) :=
    hb.isCompact_closure.bddAbove_image h.continuous.abs.continuousOn
  refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (closureSupNorm (Omega : Set E) uc) ?_
  filter_upwards [h.2.2.symm, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
  rw [hx, Real.norm_eq_abs]
  exact abs_le_closureSupNorm hbdd (subset_closure hxO)

/-- On a bounded open set `Ω`, the essential supremum norm `‖u‖_{L^∞(Ω, μ)}` of any
`u ∈ W^{1,p}_0(Ω, μ)` with continuous zero-boundary representative `uc` equals the closure supremum
norm `closureSupNorm Ω uc`. -/
theorem W1p0.IsContinuousRepresentative.toReal_eLpNorm_top_eq
    (hb : Bornology.IsBounded (Omega : Set E)) {u : W1p0 mu Omega p} {uc : E → ℝ}
    (h : W1p0.IsContinuousRepresentative u uc) :
    (eLpNorm (W1p.value (u : W1p mu Omega p)) ∞ (mu.restrict Omega)).toReal =
      closureSupNorm (Omega : Set E) uc := by
  have hcont := h.continuous
  have hbdd : BddAbove ((fun x ↦ |uc x|) '' closure (Omega : Set E)) :=
    hb.isCompact_closure.bddAbove_image hcont.abs.continuousOn
  have hae_le : ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.value (u : W1p mu Omega p) x‖ ≤ closureSupNorm (Omega : Set E) uc := by
    filter_upwards [h.2.2.symm, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
    rw [hx, Real.norm_eq_abs]
    exact abs_le_closureSupNorm hbdd (subset_closure hxO)
  have hmem := h.memLp_top hb
  refine le_antisymm ?_ ?_
  · rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact ENNReal.toReal_le_of_le_ofReal (closureSupNorm_nonneg _ _)
      (eLpNormEssSup_le_of_ae_bound hae_le)
  · refine (closureSupNorm_le_iff hbdd ENNReal.toReal_nonneg).2 fun x hx ↦ ?_
    by_contra hgt
    push Not at hgt
    set M := (eLpNorm (W1p.value (u : W1p mu Omega p)) ∞ (mu.restrict Omega)).toReal
    have hVopen : IsOpen {z : E | M < |uc z|} := isOpen_lt continuous_const hcont.abs
    have hne : ({z : E | M < |uc z|} ∩ (Omega : Set E)).Nonempty :=
      mem_closure_iff.1 hx _ hVopen hgt
    have hpos : 0 < mu ({z : E | M < |uc z|} ∩ (Omega : Set E)) :=
      (hVopen.inter Omega.isOpen).measure_pos mu hne
    have hae_uc : ∀ᵐ z ∂mu.restrict Omega, |uc z| ≤ M := by
      have h1 : eLpNorm uc ∞ (mu.restrict Omega) =
          eLpNorm (W1p.value (u : W1p mu Omega p)) ∞ (mu.restrict Omega) :=
        eLpNorm_congr_ae h.2.2
      filter_upwards [ae_le_eLpNormEssSup (f := uc) (μ := mu.restrict Omega)] with z hz
      rw [← eLpNorm_exponent_top hcont.aestronglyMeasurable, h1] at hz
      have hz' := ENNReal.toReal_mono hmem.eLpNorm_ne_top hz
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hz'
    have hnull : mu ({z : E | M < |uc z|} ∩ (Omega : Set E)) = 0 := by
      rw [← Measure.restrict_apply hVopen.measurableSet]
      exact measure_mono_null (fun z (hz : M < |uc z|) ↦ hz.not_ge) (ae_iff.1 hae_uc)
    exact hpos.ne' hnull

end ContinuousRepresentative

/-! ### Global Hölder patching from interior oscillation and boundary power decay -/

section GlobalHolderPatching

/-- If `x ∈ Ω` and `y ∉ Ω` for an open set `Ω` in a real normed space, the segment `[x, y]` meets
`frontier Ω` at a point `z` with `dist x z ≤ dist x y`. -/
private lemma exists_mem_frontier_dist_le_of_mem_of_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Omega : Set E} (hOpen : IsOpen Omega) {x y : E}
    (hx : x ∈ Omega) (hy : y ∉ Omega) :
    ∃ z ∈ frontier Omega, dist x z ≤ dist x y := by
  by_contra h
  push Not at h
  have hdisj : Disjoint (frontier Omega) (segment ℝ x y) := by
    rw [disjoint_left]
    intro z hz hzs
    exact (h z hz).not_ge (Metric.mem_closedBall'.1 (segment_subset_closedBall_left x y hzs))
  have hcl : IsClopen ((Subtype.val : segment ℝ x y → E) ⁻¹' Omega) :=
    isClopen_preimage_val hOpen hdisj
  have : PreconnectedSpace (segment ℝ x y) :=
    Subtype.preconnectedSpace (convex_segment x y).isPreconnected
  have huniv : ((Subtype.val : segment ℝ x y → E) ⁻¹' Omega) = univ :=
    hcl.eq_univ ⟨⟨x, left_mem_segment ℝ x y⟩, hx⟩
  have hy_mem : (⟨y, right_mem_segment ℝ x y⟩ : segment ℝ x y) ∈
      ((Subtype.val : segment ℝ x y → E) ⁻¹' Omega) := by
    rw [huniv]
    exact mem_univ _
  exact hy hy_mem

/-- On a nonempty bounded open subset `Ω` of a nontrivial finite-dimensional real normed space,
every `x ∈ Ω` has positive distance `R = infDist x (frontier Ω)` to `frontier Ω`, attained at some
`x₀ ∈ frontier Ω`, with `Metric.ball x R ⊆ Ω`. -/
private lemma exists_frontier_minimizer_and_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {Omega : Set E}
    (hOpen : IsOpen Omega) (hb : Bornology.IsBounded Omega) {x : E} (hx : x ∈ Omega) :
    0 < Metric.infDist x (frontier Omega) ∧
      (∃ x₀ ∈ frontier Omega, Metric.infDist x (frontier Omega) = dist x x₀) ∧
      Metric.ball x (Metric.infDist x (frontier Omega)) ⊆ Omega := by
  have hne_univ : Omega ≠ univ := fun huniv ↦
    NormedSpace.unbounded_univ ℝ E (huniv ▸ hb)
  have hfr_ne : (frontier Omega).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x, hx⟩, hne_univ⟩
  have hfr_comp : IsCompact (frontier Omega) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hx_not_fr : x ∉ frontier Omega := by
    rw [hOpen.frontier_eq]
    exact fun h ↦ h.2 hx
  have hd_pos : 0 < Metric.infDist x (frontier Omega) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).1 hx_not_fr
  obtain ⟨x₀, hx₀, hx₀_dist⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne x
  refine ⟨hd_pos, ⟨x₀, hx₀, hx₀_dist⟩, fun z hz ↦ ?_⟩
  by_contra hzO
  obtain ⟨w, hw_fr, hxw⟩ := exists_mem_frontier_dist_le_of_mem_of_notMem hOpen hx hzO
  have hle : Metric.infDist x (frontier Omega) ≤ dist x w := Metric.infDist_le_dist_of_mem hw_fr
  have hlt : dist x z < Metric.infDist x (frontier Omega) := Metric.mem_ball'.1 hz
  linarith

/-- Interior two-point `α`-Hölder bound when `v` is at least as close to `frontier Ω` as `u`. -/
private lemma abs_sub_le_of_mem_of_infDist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {α : ℝ≥0} (hα1 : α ≤ 1)
    {C₂ K₁ : ℝ} (hC₂ : 0 ≤ C₂) (hK₁ : 0 ≤ K₁) {Omega : Set E} {B : ℝ} {g : E → ℝ}
    (hOpen : IsOpen Omega) (hb : Bornology.IsBounded Omega) (hB : 0 ≤ B)
    (hg_dist : ∀ x ∈ Omega, |g x| ≤ K₁ * Metric.infDist x (frontier Omega) ^ (α : ℝ) * B)
    (hg_int : ∀ x ∈ Omega, ∀ R : ℝ, 0 < R → Metric.ball x R ⊆ Omega →
      ∀ y ∈ Metric.closedBall x (R / 2),
        |g x - g y| ≤ C₂ * (dist x y / R) ^ (α : ℝ) *
          (sSup ((fun z ↦ |g z|) '' Metric.ball x R) + R ^ (α : ℝ) * B))
    {u v : E} (hu : u ∈ Omega) (hv : v ∈ Omega)
    (hduv : Metric.infDist v (frontier Omega) ≤ Metric.infDist u (frontier Omega)) :
    |g u - g v| ≤
      max (4 * K₁ + 1) (C₂ * (2 * K₁ + 1) + 1) * B * dist u v ^ (α : ℝ) := by
  have h2α_le : (2 : ℝ) ^ (α : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (NNReal.coe_le_coe.2 hα1)).trans_eq
      (Real.rpow_one 2)
  set K : ℝ := max (4 * K₁ + 1) (C₂ * (2 * K₁ + 1) + 1)
  obtain ⟨hdu_pos, ⟨u₀, hu₀_fr, hu₀_eq⟩, hball_u⟩ :=
    exists_frontier_minimizer_and_ball_subset hOpen hb hu
  set R := Metric.infDist u (frontier Omega)
  by_cases huv : R / 2 ≤ dist u v
  · have hRu : R ≤ 2 * dist u v := by linarith
    have hRv : Metric.infDist v (frontier Omega) ≤ 2 * dist u v := hduv.trans hRu
    have hgu : |g u| ≤ K₁ * (2 * dist u v) ^ (α : ℝ) * B :=
      (hg_dist u hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdu_pos.le hRu α.coe_nonneg) hK₁) hB)
    have hgv : |g v| ≤ K₁ * (2 * dist u v) ^ (α : ℝ) * B :=
      (hg_dist v hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow Metric.infDist_nonneg hRv α.coe_nonneg) hK₁) hB)
    have h2pow : (2 * dist u v) ^ (α : ℝ) = (2 : ℝ) ^ (α : ℝ) * dist u v ^ (α : ℝ) :=
      Real.mul_rpow zero_le_two dist_nonneg
    have hsum : |g u - g v| ≤ (2 * (2 : ℝ) ^ (α : ℝ) * K₁) * B * dist u v ^ (α : ℝ) := by
      calc
        |g u - g v| = |g u + (-g v)| := by ring_nf
        _ ≤ |g u| + |-g v| := abs_add_le _ _
        _ = |g u| + |g v| := by rw [abs_neg]
        _ ≤ K₁ * (2 * dist u v) ^ (α : ℝ) * B + K₁ * (2 * dist u v) ^ (α : ℝ) * B :=
            add_le_add hgu hgv
        _ = (2 * (2 : ℝ) ^ (α : ℝ) * K₁) * B * dist u v ^ (α : ℝ) := by
            rw [h2pow]
            ring
    have hK_le : 2 * (2 : ℝ) ^ (α : ℝ) * K₁ ≤ K :=
      (by nlinarith : 2 * (2 : ℝ) ^ (α : ℝ) * K₁ ≤ 4 * K₁ + 1).trans (le_max_left _ _)
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le hB) (Real.rpow_nonneg dist_nonneg _))
  · push Not at huv
    have hv_cb : v ∈ Metric.closedBall u (R / 2) := Metric.mem_closedBall'.2 huv.le
    have hsup : sSup ((fun z ↦ |g z|) '' Metric.ball u R) ≤
        (2 : ℝ) ^ (α : ℝ) * K₁ * R ^ (α : ℝ) * B := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨z, hz, rfl⟩
      have hdz : Metric.infDist z (frontier Omega) ≤ 2 * R := by
        have hz_lt : dist z u < R := Metric.mem_ball.1 hz
        calc
          Metric.infDist z (frontier Omega) ≤ dist z u₀ :=
            Metric.infDist_le_dist_of_mem hu₀_fr
          _ ≤ dist z u + dist u u₀ := dist_triangle z u u₀
          _ ≤ R + R := add_le_add hz_lt.le hu₀_eq.symm.le
          _ = 2 * R := by ring
      calc
        |g z| ≤ K₁ * Metric.infDist z (frontier Omega) ^ (α : ℝ) * B := hg_dist z (hball_u hz)
        _ ≤ K₁ * (2 * R) ^ (α : ℝ) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow Metric.infDist_nonneg hdz α.coe_nonneg) hK₁) hB
        _ = (2 : ℝ) ^ (α : ℝ) * K₁ * R ^ (α : ℝ) * B := by
            rw [Real.mul_rpow zero_le_two hdu_pos.le]
            ring
    have hint := hg_int u hu R hdu_pos hball_u v hv_cb
    have hdiv_pow : (dist u v / R) ^ (α : ℝ) = dist u v ^ (α : ℝ) / R ^ (α : ℝ) :=
      Real.div_rpow dist_nonneg hdu_pos.le (α : ℝ)
    have hR_ne : R ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hdu_pos _).ne'
    have hbound : |g u - g v| ≤
        (C₂ * ((2 : ℝ) ^ (α : ℝ) * K₁ + 1)) * B * dist u v ^ (α : ℝ) := by
      calc
        |g u - g v| ≤ C₂ * (dist u v / R) ^ (α : ℝ) *
            (sSup ((fun z ↦ |g z|) '' Metric.ball u R) + R ^ (α : ℝ) * B) := hint
        _ ≤ C₂ * (dist u v / R) ^ (α : ℝ) *
            ((2 : ℝ) ^ (α : ℝ) * K₁ * R ^ (α : ℝ) * B + R ^ (α : ℝ) * B) := by
            gcongr
        _ = C₂ * (dist u v ^ (α : ℝ) / R ^ (α : ℝ)) *
            (R ^ (α : ℝ) * (((2 : ℝ) ^ (α : ℝ) * K₁ + 1) * B)) := by
            rw [hdiv_pow]
            ring
        _ = (C₂ * ((2 : ℝ) ^ (α : ℝ) * K₁ + 1)) * B * dist u v ^ (α : ℝ) := by
            field_simp [hR_ne]
    have hK_le : C₂ * ((2 : ℝ) ^ (α : ℝ) * K₁ + 1) ≤ K :=
      ((mul_le_mul_of_nonneg_left (by nlinarith) hC₂).trans
        (le_add_of_nonneg_right zero_le_one)).trans (le_max_right _ _)
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le hB) (Real.rpow_nonneg dist_nonneg _))

/-- Core symmetric interior-and-boundary patching step once
`|g x| ≤ K₁ * infDist x (frontier Ω)^α * B` holds on `Ω`. -/
private lemma holderWith_of_infDist_rpow_and_ball_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {α : ℝ≥0} (hα1 : α ≤ 1)
    {C₂ K₁ : ℝ} (hC₂ : 0 ≤ C₂) (hK₁ : 0 ≤ K₁) {Omega : Set E} {B : ℝ} {g : E → ℝ}
    (hOpen : IsOpen Omega) (hb : Bornology.IsBounded Omega) (hB : 0 ≤ B)
    (hg_out : ∀ x ∉ Omega, g x = 0)
    (hg_dist : ∀ x ∈ Omega, |g x| ≤ K₁ * Metric.infDist x (frontier Omega) ^ (α : ℝ) * B)
    (hg_int : ∀ x ∈ Omega, ∀ R : ℝ, 0 < R → Metric.ball x R ⊆ Omega →
      ∀ y ∈ Metric.closedBall x (R / 2),
        |g x - g y| ≤ C₂ * (dist x y / R) ^ (α : ℝ) *
          (sSup ((fun z ↦ |g z|) '' Metric.ball x R) + R ^ (α : ℝ) * B)) :
    HolderWith ((max (4 * K₁ + 1) (C₂ * (2 * K₁ + 1) + 1)) * B).toNNReal α g := by
  set K : ℝ := max (4 * K₁ + 1) (C₂ * (2 * K₁ + 1) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKB_nonneg : 0 ≤ K * B := mul_nonneg hK_pos.le hB
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  rw [Real.coe_toNNReal _ hKB_nonneg, Real.dist_eq]
  have hcross : ∀ u v : E, u ∈ Omega → v ∉ Omega →
      |g u| ≤ K * B * dist u v ^ (α : ℝ) := by
    intro u v hu hv
    obtain ⟨z, hz_fr, hxz⟩ := exists_mem_frontier_dist_le_of_mem_of_notMem hOpen hu hv
    have hd_le : Metric.infDist u (frontier Omega) ≤ dist u v :=
      (Metric.infDist_le_dist_of_mem hz_fr).trans hxz
    have hK₁_le : K₁ ≤ K := (by linarith : K₁ ≤ 4 * K₁ + 1).trans (le_max_left _ _)
    calc
      |g u| ≤ K₁ * Metric.infDist u (frontier Omega) ^ (α : ℝ) * B := hg_dist u hu
      _ ≤ K₁ * dist u v ^ (α : ℝ) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow Metric.infDist_nonneg hd_le α.coe_nonneg) hK₁) hB
      _ = K₁ * B * dist u v ^ (α : ℝ) := by ring
      _ ≤ K * B * dist u v ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁_le hB)
            (Real.rpow_nonneg dist_nonneg _)
  by_cases hx : x ∈ Omega
  · by_cases hy : y ∈ Omega
    · rcases le_total (Metric.infDist y (frontier Omega))
        (Metric.infDist x (frontier Omega)) with hle | hle
      · exact abs_sub_le_of_mem_of_infDist_le hα1 hC₂ hK₁ hOpen hb hB hg_dist hg_int hx hy hle
      · rw [abs_sub_comm, dist_comm]
        exact abs_sub_le_of_mem_of_infDist_le hα1 hC₂ hK₁ hOpen hb hB hg_dist hg_int hy hx hle
    · rw [hg_out y hy, sub_zero]
      exact hcross x y hx hy
  · by_cases hy : y ∈ Omega
    · rw [hg_out x hx, zero_sub, abs_neg, dist_comm]
      exact hcross y x hy hx
    · rw [hg_out x hx, hg_out y hy, sub_self, abs_zero]
      positivity

/-- Global `α`-Hölder regularity on all of `E` from interior ball `α`-Hölder oscillation estimates,
uniform boundedness `|g x| ≤ C₁ B`, and near-boundary power-law decay
`|g x| ≤ C₁ (dist x x₀ / R₀)^α B` for `dist x x₀ ≤ R₀ / 2`. -/
theorem exists_holderWith_of_interior_and_boundary_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {R₀ C₁ C₂ : ℝ} (hR₀ : 0 < R₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Set E} {B : ℝ} {g : E → ℝ},
      IsOpen Omega → Bornology.IsBounded Omega → 0 ≤ B →
      (∀ x ∉ Omega, g x = 0) →
      (∀ x ∈ Omega, |g x| ≤ C₁ * B) →
      (∀ x ∈ Omega, ∀ x₀ ∈ frontier Omega, dist x x₀ ≤ R₀ / 2 →
        |g x| ≤ C₁ * (dist x x₀ / R₀) ^ (α : ℝ) * B) →
      (∀ x ∈ Omega, ∀ R : ℝ, 0 < R → Metric.ball x R ⊆ Omega →
        ∀ y ∈ Metric.closedBall x (R / 2),
          |g x - g y| ≤ C₂ * (dist x y / R) ^ (α : ℝ) *
            (sSup ((fun z ↦ |g z|) '' Metric.ball x R) + R ^ (α : ℝ) * B)) →
      HolderWith (K * B).toNNReal α g := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα0
  set K₁ : ℝ := C₁ * (R₀ / 2) ^ (-(α : ℝ))
  have hK₁ : 0 ≤ K₁ := by positivity
  set K : ℝ := max (4 * K₁ + 1) (C₂ * (2 * K₁ + 1) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {Omega B g} hOpen hb hB hg_out hg_sup hg_bdry hg_int ↦ ?_⟩
  refine holderWith_of_infDist_rpow_and_ball_oscillation hα1 hC₂ hK₁ hOpen hb hB hg_out ?_ hg_int
  intro x hx
  obtain ⟨hd_pos, ⟨x₀, hx₀_fr, hx₀_eq⟩, -⟩ :=
    exists_frontier_minimizer_and_ball_subset hOpen hb hx
  set d := Metric.infDist x (frontier Omega)
  by_cases hd : d ≤ R₀ / 2
  · have hbd := hg_bdry x hx x₀ hx₀_fr (hx₀_eq ▸ hd)
    rw [← hx₀_eq] at hbd
    have hscale : (d / R₀) ^ (α : ℝ) ≤ (R₀ / 2) ^ (-(α : ℝ)) * d ^ (α : ℝ) := by
      rw [Real.div_rpow hd_pos.le hR₀.le, div_eq_mul_inv, ← Real.rpow_neg hR₀.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le _)
      rw [Real.rpow_neg hR₀.le, Real.rpow_neg (half_pos hR₀).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hR₀) _)
        (Real.rpow_le_rpow (half_pos hR₀).le (by linarith) hα_pos.le)
    exact hbd.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale hC₁) hB).trans_eq (by ring))
  · push Not at hd
    have hone : 1 ≤ (R₀ / 2) ^ (-(α : ℝ)) * d ^ (α : ℝ) := by
      have hquot : 1 < d / (R₀ / 2) := (one_lt_div (half_pos hR₀)).2 hd
      calc
        1 ≤ (d / (R₀ / 2)) ^ (α : ℝ) := (Real.one_lt_rpow hquot hα_pos).le
        _ = d ^ (α : ℝ) / (R₀ / 2) ^ (α : ℝ) := Real.div_rpow hd_pos.le (half_pos hR₀).le _
        _ = (R₀ / 2) ^ (-(α : ℝ)) * d ^ (α : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (half_pos hR₀).le, mul_comm]
    calc
      |g x| ≤ C₁ * B := hg_sup x hx
      _ = C₁ * 1 * B := by ring
      _ ≤ C₁ * ((R₀ / 2) ^ (-(α : ℝ)) * d ^ (α : ℝ)) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone hC₁) hB
      _ = K₁ * d ^ (α : ℝ) * B := by ring

/-- Global `α`-Hölder regularity on all of `E` in the combined boundary-decay form
`|g x| ≤ C₁ min(1, (dist x x₀ / R₀)^α) B` for all `x ∈ Ω` and `x₀ ∈ frontier Ω`. -/
theorem exists_holderWith_of_interior_and_min_boundary_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {R₀ C₁ C₂ : ℝ} (hR₀ : 0 < R₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Set E} {B : ℝ} {g : E → ℝ},
      IsOpen Omega → Bornology.IsBounded Omega → 0 ≤ B →
      (∀ x ∉ Omega, g x = 0) →
      (∀ x ∈ Omega, |g x| ≤ C₁ * B) →
      (∀ x ∈ Omega, ∀ x₀ ∈ frontier Omega,
        |g x| ≤ C₁ * min 1 ((dist x x₀ / R₀) ^ (α : ℝ)) * B) →
      (∀ x ∈ Omega, ∀ R : ℝ, 0 < R → Metric.ball x R ⊆ Omega →
        ∀ y ∈ Metric.closedBall x (R / 2),
          |g x - g y| ≤ C₂ * (dist x y / R) ^ (α : ℝ) *
            (sSup ((fun z ↦ |g z|) '' Metric.ball x R) + R ^ (α : ℝ) * B)) →
      HolderWith (K * B).toNNReal α g := by
  obtain ⟨K, hK, hmain⟩ :=
    exists_holderWith_of_interior_and_boundary_decay (E := E) hα0 hα1 hR₀ hC₁ hC₂
  refine ⟨K, hK, fun hOpen hb hB hg_out hg_sup hg_min hg_int ↦
    hmain hOpen hb hB hg_out hg_sup (fun x hx x₀ hx₀ _ ↦ ?_) hg_int⟩
  exact (hg_min x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right 1 _) hC₁) hB)

end GlobalHolderPatching

/-! ### One-dimensional Sobolev continuous zero-boundary representative -/

section Dim1Interval

/-- Cauchy--Schwarz `1/2`-Hölder estimate on `[a, b]` for the continuous interval representative of
any `u ∈ W^{1,2}((a, b))`. -/
private lemma abs_intervalRepresentativeL_sub_le_sqrt_mul_norm_gradient {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (s t : Icc a b) :
    |W1p.intervalRepresentativeL hab u t - W1p.intervalRepresentativeL hab u s| ≤
      Real.sqrt |t.val - s.val| * ‖W1p.gradient u‖ := by
  have hmono : ∀ p q : Icc a b, p.val ≤ q.val →
      |W1p.intervalRepresentativeL hab u q - W1p.intervalRepresentativeL hab u p| ≤
        Real.sqrt (q.val - p.val) * ‖W1p.gradient u‖ := by
    intro p q hpq
    rw [← W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u p q, ← Real.norm_eq_abs]
    have hsub : Ioo p.val q.val ⊆ Ioo a b := Ioo_subset_Ioo p.property.1 q.property.2
    have : IsFiniteMeasure (volume.restrict (Ioo p.val q.val)) :=
      isFiniteMeasure_restrict.2 (by simp)
    have hg_mem : MemLp (W1p.gradient u) 2 (volume.restrict (Ioo p.val q.val)) := by
      have h := (Lp.memLp (W1p.gradient u)).restrict (Ioo p.val q.val)
      simpa [Opens.coe_mk, Measure.restrict_restrict_of_subset hsub] using h
    have hcs := hg_mem.integral_norm_le_mul_eLpNorm (by norm_num)
    have hvol : ((volume.restrict (Ioo p.val q.val)) univ ^
        (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (q.val - p.val) := by
      have hexp : (1 - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, hexp, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (sub_nonneg.2 hpq), Real.sqrt_eq_rpow]
    have hel : (eLpNorm (W1p.gradient u) 2 (volume.restrict (Ioo p.val q.val))).toReal ≤
        ‖W1p.gradient u‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    calc
      ‖∫ r in p.val..q.val, W1p.gradient u r‖
        ≤ ∫ r in p.val..q.val, ‖W1p.gradient u r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpq
      _ = ∫ r in Ioo p.val q.val, ‖W1p.gradient u r‖ := by
          rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
      _ ≤ ((volume.restrict (Ioo p.val q.val)) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal *
            (eLpNorm (W1p.gradient u) 2 (volume.restrict (Ioo p.val q.val))).toReal := hcs
      _ = Real.sqrt (q.val - p.val) *
            (eLpNorm (W1p.gradient u) 2 (volume.restrict (Ioo p.val q.val))).toReal := by
          rw [hvol]
      _ ≤ Real.sqrt (q.val - p.val) * ‖W1p.gradient u‖ :=
          mul_le_mul_of_nonneg_left hel (Real.sqrt_nonneg _)
  rcases le_total s.val t.val with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact hmono s t hst
  · rw [abs_sub_comm, abs_sub_comm t.val s.val, abs_of_nonneg (sub_nonneg.2 hts)]
    exact hmono t s hts

/-- Every `u ∈ W^{1,2}_0((a, b))` on a nonempty bounded open interval `a < b` admits a continuous
zero-boundary representative `uc : ℝ → ℝ` satisfying the global `1/2`-Hölder estimate
`|uc z - uc x| ≤ √|z - x| ‖u'‖_{L^2((a, b))}` for all `x, z ∈ ℝ` and the sharp endpoint-anchored
uniform bound `‖uc‖_{C([a, b])} ≤ √((b - a) / 2) ‖u'‖_{L^2((a, b))}`. -/
theorem W1p0.exists_isContinuousRepresentative_Ioo {a b : ℝ} (hab : a < b)
    (u : W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) :
    ∃ uc : ℝ → ℝ,
      W1p0.IsContinuousRepresentative u uc ∧
      (∀ x z : ℝ,
        |uc z - uc x| ≤
          Real.sqrt |z - x| *
            ‖W1p.gradient (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2)‖) ∧
      closureSupNorm (Set.Ioo a b) uc ≤
        Real.sqrt ((b - a) / 2) *
          ‖W1p.gradient (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2)‖ := by
  let u1 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
  let U : C(Icc a b, ℝ) := W1p.intervalRepresentativeL hab u1
  let uc : ℝ → ℝ := fun t ↦ U (projIcc a b hab.le t)
  have htr : W1p.intervalTraceL hab u1 = 0 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab u1).1 u.property
  rw [W1p.intervalTraceL_apply] at htr
  have hUa : U ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := congrArg Prod.fst htr
  have hUb : U ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := congrArg Prod.snd htr
  have hcont : Continuous uc := U.continuous.comp continuous_projIcc
  have hout : ∀ t ∉ Ioo a b, uc t = 0 := by
    intro t ht
    by_cases hta : t ≤ a
    · simp only [uc, projIcc_of_le_left hab.le hta, hUa]
    · push Not at hta
      have hbt : b ≤ t := le_of_not_gt fun htb ↦ ht ⟨hta, htb⟩
      simp only [uc, projIcc_of_right_le hab.le hbt, hUb]
  have hae : uc =ᵐ[volume.restrict (Ioo a b)] W1p.value u1 :=
    (W1p.value_ae_eq_intervalRepresentativeL hab u1).symm
  have hrep : W1p0.IsContinuousRepresentative u uc :=
    ⟨hcont.continuousOn, hout, hae⟩
  have hholder : ∀ x z : ℝ,
      |uc z - uc x| ≤ Real.sqrt |z - x| * ‖W1p.gradient u1‖ := by
    intro x z
    have hclamp : |(projIcc a b hab.le z : ℝ) - (projIcc a b hab.le x : ℝ)| ≤ |z - x| := by
      simpa [Real.dist_eq, Subtype.dist_eq] using
        (LipschitzWith.projIcc hab.le).dist_le_mul z x
    calc
      |uc z - uc x|
        ≤ Real.sqrt |(projIcc a b hab.le z : ℝ) - (projIcc a b hab.le x : ℝ)| *
            ‖W1p.gradient u1‖ :=
          abs_intervalRepresentativeL_sub_le_sqrt_mul_norm_gradient hab u1 _ _
      _ ≤ Real.sqrt |z - x| * ‖W1p.gradient u1‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hclamp) (norm_nonneg _)
  have hsup : closureSupNorm (Ioo a b) uc ≤ Real.sqrt ((b - a) / 2) * ‖W1p.gradient u1‖ := by
    have hbdd : BddAbove ((fun x ↦ |uc x|) '' closure (Ioo a b)) :=
      (Metric.isBounded_Ioo a b).isCompact_closure.bddAbove_image hcont.abs.continuousOn
    refine (closureSupNorm_le_iff hbdd (by positivity)).2 fun x hx ↦ ?_
    rw [closure_Ioo hab.ne] at hx
    have huca : uc a = 0 := hout a (fun h ↦ h.1.ne rfl)
    have hucb : uc b = 0 := hout b (fun h ↦ h.2.ne rfl)
    rcases le_total (x - a) ((b - a) / 2) with hleft | hright
    · have hxa : |x - a| ≤ (b - a) / 2 := by
        rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
        exact hleft
      calc
        |uc x| = |uc x - uc a| := by rw [huca, sub_zero]
        _ ≤ Real.sqrt |x - a| * ‖W1p.gradient u1‖ := hholder a x
        _ ≤ Real.sqrt ((b - a) / 2) * ‖W1p.gradient u1‖ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxa) (norm_nonneg _)
    · have hbx_le : b - x ≤ (b - a) / 2 := by linarith
      have hbx : |b - x| ≤ (b - a) / 2 := by
        rw [abs_of_nonneg (sub_nonneg.2 hx.2)]
        exact hbx_le
      calc
        |uc x| = |uc b - uc x| := by rw [hucb, zero_sub, abs_neg]
        _ ≤ Real.sqrt |b - x| * ‖W1p.gradient u1‖ := hholder x b
        _ ≤ Real.sqrt ((b - a) / 2) * ‖W1p.gradient u1‖ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbx) (norm_nonneg _)
  exact ⟨uc, hrep, hholder, hsup⟩

end Dim1Interval

end TauCeti
