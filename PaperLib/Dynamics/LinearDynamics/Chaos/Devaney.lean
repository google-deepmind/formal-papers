module

public import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Devaney Chaos, Contraction Obstructions, and the Godefroy--Shapiro Chaos Criterion

This module develops Devaney chaos for discrete dynamical systems and continuous linear operators,
inversion symmetries of topological transitivity, topological mixing, periodic points, Devaney
chaos, and Banach-space hypercyclicity, norm-contraction and inverse-contraction obstructions, the
Godefroy--Shapiro eigenvector-span criteria for Devaney chaos, and Rolewicz's scaled backward-shift
realization on $\ell^1(\mathbb{N}, \mathbb{C})$.

## Main declarations

- `Dynamics.IsDevaneyChaotic`, `Dynamics.isDevaneyChaotic_def`, `Dynamics.isDevaneyChaotic_iff`,
  `Dynamics.IsDevaneyChaotic.isTopologicallyTransitive`,
  `Dynamics.IsDevaneyChaotic.dense_periodicPts`, `Dynamics.IsDevaneyChaotic.isHypercyclic`:
  Devaney chaos for discrete maps $f : X \to X$ and hypercyclicity of Devaney-chaotic continuous
  linear operators on second-countable Baire topological modules.
- `Dynamics.isTopologicallyTransitive_homeomorph_symm_iff`,
  `Dynamics.isTopologicallyMixing_homeomorph_symm_iff`,
  `Dynamics.periodicPts_homeomorph_symm`, `Dynamics.isDevaneyChaotic_homeomorph_symm_iff`,
  `Dynamics.isHypercyclic_symm_iff`: inversion symmetries for homeomorphisms and continuous linear
  equivalences on Banach spaces.
- `Dynamics.not_isTopologicallyTransitive_of_opNorm_le_one`,
  `Dynamics.not_isDevaneyChaotic_of_opNorm_le_one`,
  `Dynamics.not_isHypercyclic_of_opNorm_le_one`,
  `Dynamics.not_isDevaneyChaotic_of_symm_opNorm_le_one`,
  `Dynamics.not_isHypercyclic_of_symm_opNorm_le_one`: norm-contraction and inverse-contraction
  obstructions on nontrivial normed spaces.
- `Dynamics.mem_periodicPts_of_mem_span_rootsOfUnity_eigenvectors`,
  `Dynamics.exp_rat_mul_pi_mul_I_pow_eq_one`,
  `Dynamics.isDevaneyChaotic_of_dense_span_rootsOfUnity_eigenvectors`,
  `Dynamics.isDevaneyChaotic_of_dense_span_rat_exp_eigenvectors`: periodic eigenvector spans and
  the Godefroy--Shapiro Devaney-chaos criteria.
- `Dynamics.opNorm_lpOneBackwardShift_le_one`, `Dynamics.opNorm_lpOneBackwardShift`,
  `Dynamics.not_isDevaneyChaotic_lpOneBackwardShift`,
  `Dynamics.isDevaneyChaotic_two_smul_lpOneBackwardShift`,
  `Dynamics.isTopologicallyMixing_two_smul_lpOneBackwardShift`,
  `Dynamics.isHypercyclic_two_smul_lpOneBackwardShift`,
  `Dynamics.exists_nontrivial_banach_isDevaneyChaotic`,
  `Dynamics.exists_nontrivial_banach_not_isDevaneyChaotic`: concrete `[Nontrivial]` realizations on
  $\ell^1(\mathbb{N}, \mathbb{C})$.

## References

* Zhen Rong, *The dynamic behavior of conjugate multipliers on some reflexive Banach spaces of
  analytic functions*, arXiv:2209.12187 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Dynamics

section DevaneyChaosDefs

variable {X : Type*} [TopologicalSpace X]

/-- A discrete dynamical system $f : X \to X$ on a topological space $X$ is Devaney chaotic if $f$
is topologically transitive and its set of periodic points `Function.periodicPts f` is dense in
$X$. -/
def IsDevaneyChaotic (f : X → X) : Prop :=
  IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f)

/-- Definitional equality for `Dynamics.IsDevaneyChaotic`. -/
lemma isDevaneyChaotic_def (f : X → X) :
    IsDevaneyChaotic f = (IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsDevaneyChaotic`. -/
@[simp, grind =]
lemma isDevaneyChaotic_iff {f : X → X} :
    IsDevaneyChaotic f ↔ IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f) :=
  Iff.rfl

/-- Every Devaney-chaotic map $f : X \to X$ is topologically transitive. -/
lemma IsDevaneyChaotic.isTopologicallyTransitive {f : X → X} (h : IsDevaneyChaotic f) :
    IsTopologicallyTransitive f :=
  h.1

/-- Every Devaney-chaotic map $f : X \to X$ has a dense set of periodic points in $X$. -/
lemma IsDevaneyChaotic.dense_periodicPts {f : X → X} (h : IsDevaneyChaotic f) :
    Dense (Function.periodicPts f) :=
  h.2

end DevaneyChaosDefs

section DevaneyChaosHypercyclic

/-- On a second-countable Baire topological module $X$, every Devaney-chaotic continuous linear
operator $T : X \to_L[\mathbb{K}] X$ is hypercyclic. -/
theorem IsDevaneyChaotic.isHypercyclic {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (h : IsDevaneyChaotic (⇑T)) :
    IsHypercyclic T :=
  h.isTopologicallyTransitive.isHypercyclic

end DevaneyChaosHypercyclic

section HomeomorphInversionSymmetries

variable {X : Type*} [TopologicalSpace X]

private lemma homeomorph_symm_iterate_apply (e : X ≃ₜ X) (n : ℕ) (x : X) :
    (⇑e.symm)^[n] ((⇑e)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.symm_apply_apply, ih]

private lemma homeomorph_symm_iterate_image_inter_nonempty_iff (e : X ≃ₜ X) (n : ℕ)
    (U V : Set X) :
    ((⇑e.symm)^[n] '' U ∩ V).Nonempty ↔ ((⇑e)^[n] '' V ∩ U).Nonempty := by
  constructor
  · rintro ⟨y, ⟨x, hxU, rfl⟩, hyV⟩
    exact ⟨x, ⟨(⇑e.symm)^[n] x, hyV, homeomorph_symm_iterate_apply e.symm n x⟩, hxU⟩
  · rintro ⟨x, ⟨y, hyV, rfl⟩, hxU⟩
    exact ⟨y, ⟨(⇑e)^[n] y, hxU, homeomorph_symm_iterate_apply e n y⟩, hyV⟩

/-- The inverse of a homeomorphism $e : X \simeq_t X$ is topologically transitive if and only if
$e$ is topologically transitive. -/
theorem isTopologicallyTransitive_homeomorph_symm_iff (e : X ≃ₜ X) :
    IsTopologicallyTransitive (⇑e.symm) ↔ IsTopologicallyTransitive (⇑e) := by
  simp only [isTopologicallyTransitive_iff, homeomorph_symm_iterate_image_inter_nonempty_iff]
  exact ⟨fun h U V hU hUne hV hVne ↦ h V U hV hVne hU hUne,
    fun h U V hU hUne hV hVne ↦ h V U hV hVne hU hUne⟩

/-- The inverse of a homeomorphism $e : X \simeq_t X$ is topologically mixing if and only if $e$ is
topologically mixing. -/
theorem isTopologicallyMixing_homeomorph_symm_iff (e : X ≃ₜ X) :
    IsTopologicallyMixing (⇑e.symm) ↔ IsTopologicallyMixing (⇑e) := by
  simp only [isTopologicallyMixing_iff, homeomorph_symm_iterate_image_inter_nonempty_iff]
  exact ⟨fun h U V hU hUne hV hVne ↦ h V U hV hVne hU hUne,
    fun h U V hU hUne hV hVne ↦ h V U hV hVne hU hUne⟩

/-- A homeomorphism $e : X \simeq_t X$ and its inverse $e^{-1}$ have the exact same set of periodic
points. -/
theorem periodicPts_homeomorph_symm (e : X ≃ₜ X) :
    Function.periodicPts (⇑e.symm) = Function.periodicPts (⇑e) := by
  ext x
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt]
  refine ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, ?_⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, ?_⟩⟩
  · calc
      (⇑e)^[n] x = (⇑e)^[n] ((⇑e.symm)^[n] x) := by rw [hx]
      _ = x := homeomorph_symm_iterate_apply e.symm n x
  · calc
      (⇑e.symm)^[n] x = (⇑e.symm)^[n] ((⇑e)^[n] x) := by rw [hx]
      _ = x := homeomorph_symm_iterate_apply e n x

/-- The inverse of a homeomorphism $e : X \simeq_t X$ is Devaney chaotic if and only if $e$ is
Devaney chaotic. -/
theorem isDevaneyChaotic_homeomorph_symm_iff (e : X ≃ₜ X) :
    IsDevaneyChaotic (⇑e.symm) ↔ IsDevaneyChaotic (⇑e) := by
  simp only [isDevaneyChaotic_iff, isTopologicallyTransitive_homeomorph_symm_iff,
    periodicPts_homeomorph_symm]

end HomeomorphInversionSymmetries

section BanachInversionHypercyclicity

private lemma isHypercyclic_symm_of_isHypercyclic {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {e : X ≃L[𝕜] X}
    (he : IsHypercyclic (e : X →L[𝕜] X)) :
    IsHypercyclic (e.symm : X →L[𝕜] X) := by
  have : TopologicalSpace.SeparableSpace X := he.separableSpace
  have htrans : IsTopologicallyTransitive ⇑(e.symm : X →L[𝕜] X) :=
    (isTopologicallyTransitive_homeomorph_symm_iff e.toHomeomorph).mpr he.isTopologicallyTransitive
  exact htrans.isHypercyclic

/-- On a Banach space $X$ over a nontrivially normed field $\mathbb{K}$, the inverse of a
continuous linear equivalence $e : X \simeq_L[\mathbb{K}] X$ is hypercyclic if and only if $e$ is
hypercyclic. -/
theorem isHypercyclic_symm_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (e : X ≃L[𝕜] X) :
    IsHypercyclic (e.symm : X →L[𝕜] X) ↔ IsHypercyclic (e : X →L[𝕜] X) :=
  ⟨fun h ↦ isHypercyclic_symm_of_isHypercyclic (e := e.symm) h, isHypercyclic_symm_of_isHypercyclic⟩

end BanachInversionHypercyclicity

section ContractionObstructions

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_pow_apply_le_of_opNorm_le_one {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) (n : ℕ) (x : X) :
    ‖(T ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply', ← clm_pow_apply_eq_iterate]
    calc
      ‖T ((T ^ n) x)‖ ≤ ‖T‖ * ‖(T ^ n) x‖ := T.le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul hT ih (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _

variable [Nontrivial X]

/-- On a nontrivial normed space $X$ over a nontrivially normed field $\mathbb{K}$, no continuous
linear contraction $T : X \to_L[\mathbb{K}] X$ satisfying $\|T\| \le 1$ is topologically
transitive. -/
theorem not_isTopologicallyTransitive_of_opNorm_le_one {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) :
    ¬ IsTopologicallyTransitive (⇑T) := by
  rw [isTopologicallyTransitive_clm_iff]
  intro htrans
  obtain ⟨v, hv0⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (2 / ‖v‖)
  have hcv : 2 < ‖c • v‖ := by
    rw [norm_smul]
    exact (div_lt_iff₀ hv_pos).mp hc
  obtain ⟨n, _, ⟨u, huU, rfl⟩, huV⟩ := htrans
    (Metric.ball (0 : X) 1) (Metric.ball (c • v) 1)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
    Metric.isOpen_ball ⟨c • v, Metric.mem_ball_self zero_lt_one⟩
  have hu_lt : ‖(T ^ n) u‖ < 1 :=
    (norm_pow_apply_le_of_opNorm_le_one hT n u).trans_lt (by simpa using huU)
  have hdist_lt : dist (c • v) ((T ^ n) u) < 1 := by
    rw [dist_comm]; exact Metric.mem_ball.mp huV
  have htri : ‖c • v‖ ≤ dist (c • v) ((T ^ n) u) + ‖(T ^ n) u‖ := by
    simpa [dist_zero_right] using dist_triangle (c • v) ((T ^ n) u) 0
  linarith

/-- On a nontrivial normed space $X$ over a nontrivially normed field $\mathbb{K}$, no continuous
linear contraction $T : X \to_L[\mathbb{K}] X$ satisfying $\|T\| \le 1$ is Devaney chaotic. -/
theorem not_isDevaneyChaotic_of_opNorm_le_one {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) :
    ¬ IsDevaneyChaotic (⇑T) :=
  fun h ↦ not_isTopologicallyTransitive_of_opNorm_le_one hT h.isTopologicallyTransitive

/-- On a nontrivial normed space $X$ over a nontrivially normed field $\mathbb{K}$, no continuous
linear contraction $T : X \to_L[\mathbb{K}] X$ satisfying $\|T\| \le 1$ is hypercyclic. -/
theorem not_isHypercyclic_of_opNorm_le_one {T : X →L[𝕜] X} (hT : ‖T‖ ≤ 1) :
    ¬ IsHypercyclic T :=
  fun h ↦ not_isTopologicallyTransitive_of_opNorm_le_one hT h.isTopologicallyTransitive

/-- On a nontrivial normed space $X$ over a nontrivially normed field $\mathbb{K}$, if a continuous
linear equivalence $e : X \simeq_L[\mathbb{K}] X$ has a contractive inverse $\|e^{-1}\| \le 1$, then
$e$ is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_of_symm_opNorm_le_one {e : X ≃L[𝕜] X}
    (he : ‖(e.symm : X →L[𝕜] X)‖ ≤ 1) :
    ¬ IsDevaneyChaotic (e : X →L[𝕜] X) :=
  fun h ↦ not_isDevaneyChaotic_of_opNorm_le_one he
    ((isDevaneyChaotic_homeomorph_symm_iff e.toHomeomorph).mpr h)

/-- On a nontrivial normed space $X$ over a nontrivially normed field $\mathbb{K}$, if a continuous
linear equivalence $e : X \simeq_L[\mathbb{K}] X$ has a contractive inverse $\|e^{-1}\| \le 1$, then
$e$ is not hypercyclic. -/
theorem not_isHypercyclic_of_symm_opNorm_le_one {e : X ≃L[𝕜] X}
    (he : ‖(e.symm : X →L[𝕜] X)‖ ≤ 1) :
    ¬ IsHypercyclic (e : X →L[𝕜] X) :=
  fun h ↦ not_isTopologicallyTransitive_of_opNorm_le_one he
    ((isTopologicallyTransitive_homeomorph_symm_iff e.toHomeomorph).mpr h.isTopologicallyTransitive)

end ContractionObstructions

section GodefroyShapiroDevaneyChaos

private lemma clm_pow_smul_of_eigenvec {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {v : X} {μ : 𝕜}
    (hv : T v = μ • v) (k : ℕ) :
    (T ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply', ← clm_pow_apply_eq_iterate, ih,
      map_smul, hv, smul_smul, ← pow_succ]

/-- Every vector in the linear span of eigenvectors of $T : X \to_L[\mathbb{K}] X$ associated with
root-of-unity eigenvalues ($\mu^n = 1$ with $n > 0$) is a periodic point of $T$. -/
theorem mem_periodicPts_of_mem_span_rootsOfUnity_eigenvectors {𝕜 X : Type*} [CommSemiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {v : X}
    (hv : v ∈ Submodule.span 𝕜 {x : X | ∃ (μ : 𝕜) (n : ℕ), 0 < n ∧ μ ^ n = 1 ∧ T x = μ • x}) :
    v ∈ Function.periodicPts (⇑T) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, n, hn_pos, hμn, hTx⟩ := hx
    refine ⟨n, hn_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate,
      clm_pow_smul_of_eigenvec hTx n, hμn, one_smul]
  | zero =>
    exact ⟨1, zero_lt_one, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm_pos, hxm⟩ := hx
    obtain ⟨n, hn_pos, hyn⟩ := hy
    have hxmn : Function.IsPeriodicPt (⇑T) (m * n) x := hxm.mul_const n
    have hymn : Function.IsPeriodicPt (⇑T) (m * n) y := hyn.const_mul m
    refine ⟨m * n, Nat.mul_pos hm_pos hn_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate, map_add,
      clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate, hxmn.eq, hymn.eq]
  | smul c x _ hx =>
    obtain ⟨n, hn_pos, hxn⟩ := hx
    refine ⟨n, hn_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate, map_smul,
      clm_pow_apply_eq_iterate, hxn.eq]

/-- For every rational number $\alpha \in \mathbb{Q}$, the unimodular complex scalar
$\exp(\alpha \pi i)$ is a root of unity, i.e., $\exp(\alpha \pi i)^n = 1$ for some integer
$n > 0$. -/
theorem exp_rat_mul_pi_mul_I_pow_eq_one (α : ℚ) :
    ∃ n : ℕ, 0 < n ∧ Complex.exp ((α : ℂ) * Real.pi * Complex.I) ^ n = 1 := by
  refine ⟨2 * α.den, Nat.mul_pos zero_lt_two α.den_pos, ?_⟩
  rw [← Complex.exp_natCast_mul]
  have hden_ne : (α.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.den_nz
  have harg : ((2 * α.den : ℕ) : ℂ) * ((α : ℂ) * Real.pi * Complex.I) =
      (α.num : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Rat.cast_def, Nat.cast_mul, Nat.cast_ofNat]
    calc
      (2 : ℂ) * (α.den : ℂ) * ((α.num : ℂ) / (α.den : ℂ) * Real.pi * Complex.I)
          = (2 : ℂ) * ((α.den : ℂ) * ((α.num : ℂ) / (α.den : ℂ))) * Real.pi * Complex.I := by ring
      _ = (2 : ℂ) * (α.num : ℂ) * Real.pi * Complex.I := by rw [mul_div_cancel₀ _ hden_ne]
      _ = (α.num : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I α.num

/-- **Godefroy--Shapiro Devaney-chaos criterion (roots-of-unity form)**: if a continuous linear
operator $T : X \to_L[\mathbb{K}] X$ on a normed space over a nontrivially normed field
$\mathbb{K}$ has dense linear spans of eigenvectors for eigenvalues of norm $< 1$, of norm $> 1$,
and of roots of unity ($\mu^n = 1$, $n > 0$), then $T$ is Devaney chaotic. -/
theorem isDevaneyChaotic_of_dense_span_rootsOfUnity_eigenvectors {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (h_lt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (h_gt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X))
    (h_per : Dense (Submodule.span 𝕜
      {x : X | ∃ (μ : 𝕜) (n : ℕ), 0 < n ∧ μ ^ n = 1 ∧ T x = μ • x} : Set X)) :
    IsDevaneyChaotic (⇑T) :=
  isDevaneyChaotic_iff.mpr
    ⟨(isTopologicallyMixing_of_dense_span_eigenvectors h_lt h_gt).isTopologicallyTransitive,
      h_per.mono fun _ hv ↦ mem_periodicPts_of_mem_span_rootsOfUnity_eigenvectors hv⟩

/-- **Godefroy--Shapiro Devaney-chaos criterion (rational unimodular form)**: if a continuous
$\mathbb{C}$-linear operator $T : X \to_L[\mathbb{C}] X$ on a complex normed space has dense linear
spans of eigenvectors for eigenvalues of modulus $< 1$, of modulus $> 1$, and of rational phases
$\exp(\alpha \pi i)$ ($\alpha \in \mathbb{Q}$), then $T$ is Devaney chaotic. -/
theorem isDevaneyChaotic_of_dense_span_rat_exp_eigenvectors {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (h_lt : Dense (Submodule.span ℂ {x : X | ∃ μ : ℂ, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (h_gt : Dense (Submodule.span ℂ {x : X | ∃ μ : ℂ, 1 < ‖μ‖ ∧ T x = μ • x} : Set X))
    (h_rot : Dense (Submodule.span ℂ
      {x : X | ∃ α : ℚ, T x = Complex.exp ((α : ℂ) * Real.pi * Complex.I) • x} : Set X)) :
    IsDevaneyChaotic (⇑T) := by
  refine isDevaneyChaotic_of_dense_span_rootsOfUnity_eigenvectors h_lt h_gt
    (h_rot.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_)))
  rintro x ⟨α, hTx⟩
  obtain ⟨n, hn_pos, hn_pow⟩ := exp_rat_mul_pi_mul_I_pow_eq_one α
  exact ⟨Complex.exp ((α : ℂ) * Real.pi * Complex.I), n, hn_pos, hn_pow, hTx⟩

end GodefroyShapiroDevaneyChaos

section RolewiczShiftWitnesses

private lemma lpOne_nontrivial : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 1) :=
  ⟨⟨lp.single 1 0 1, 0, fun h ↦ by
    simpa using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 1 ↦ x 0) h⟩⟩

private noncomputable abbrev lp1Basis (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 1 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 1 n 1

/-- The unweighted backward shift `Dynamics.lpOneBackwardShift` on $\ell^1(\mathbb{N}, \mathbb{C})$
is a norm contraction: $\|B\| \le 1$. -/
theorem opNorm_lpOneBackwardShift_le_one : ‖lpOneBackwardShift‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, lpOneBackwardShift_apply]
    have hx : Summable fun n : ℕ ↦ ‖x n‖ := by
      simpa using (memℓp_gen_iff (by norm_num)).mp x.memℓp
    rw [← hx.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- The unweighted backward shift `Dynamics.lpOneBackwardShift` on $\ell^1(\mathbb{N}, \mathbb{C})$
has operator norm equal to $1$. -/
theorem opNorm_lpOneBackwardShift : ‖lpOneBackwardShift‖ = 1 := by
  refine le_antisymm opNorm_lpOneBackwardShift_le_one ?_
  have hshift : lpOneBackwardShift (lp1Basis 1) = lp1Basis 0 := by
    ext n
    by_cases hn : n = 0 <;> simp [lp1Basis, lp.single_apply, hn]
  have hnorm1 : ‖lp1Basis 1‖ = 1 := by simp [lp1Basis, lp.norm_single zero_lt_one]
  have hnorm0 : ‖lp1Basis 0‖ = 1 := by simp [lp1Basis, lp.norm_single zero_lt_one]
  have hle := lpOneBackwardShift.le_opNorm (lp1Basis 1)
  rwa [hshift, hnorm0, hnorm1, mul_one] at hle

/-- The unweighted backward shift `Dynamics.lpOneBackwardShift` on $\ell^1(\mathbb{N}, \mathbb{C})$
is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_lpOneBackwardShift :
    ¬ IsDevaneyChaotic ⇑lpOneBackwardShift := by
  have := lpOne_nontrivial
  exact not_isDevaneyChaotic_of_opNorm_le_one opNorm_lpOneBackwardShift_le_one

private noncomputable def geomEigenvec (μ : ℂ) : lp (fun _ : ℕ ↦ ℂ) 1 := by
  classical
  exact if hμ : ‖μ‖ < 2 then
    ⟨fun n : ℕ ↦ (μ / 2) ^ n, by
      rw [memℓp_gen_iff (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, norm_pow, norm_div, Complex.norm_ofNat]
      exact summable_geometric_of_lt_one (by positivity) ((div_lt_one zero_lt_two).mpr hμ)⟩
  else 0

private lemma geomEigenvec_apply_of_norm_lt_two {μ : ℂ} (hμ : ‖μ‖ < 2) (n : ℕ) :
    geomEigenvec μ n = (μ / 2) ^ n := by
  simp [geomEigenvec, hμ]

private lemma two_smul_lpOneBackwardShift_geomEigenvec {μ : ℂ} (hμ : ‖μ‖ < 2) :
    ((2 : ℂ) • lpOneBackwardShift) (geomEigenvec μ) = μ • geomEigenvec μ := by
  ext n
  simp only [smul_apply, smul_eq_mul, lpOneBackwardShift_apply,
    geomEigenvec_apply_of_norm_lt_two hμ, pow_succ']
  ring

private lemma dual_apply_geomEigenvec (φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) {μ : ℂ}
    (hμ : ‖μ‖ < 2) :
    φ (geomEigenvec μ) = ∑' n : ℕ, (φ (lp1Basis n) * (2⁻¹ : ℂ) ^ n) * μ ^ n := by
  have hsingle : ∀ n : ℕ, lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (geomEigenvec μ n) =
      (μ / 2) ^ n • lp1Basis n := fun n ↦ by
    ext k
    by_cases hk : k = n <;>
      simp [lp1Basis, lp.single_apply, geomEigenvec_apply_of_norm_lt_two hμ, hk]
  have hhas : HasSum (fun n : ℕ ↦ (μ / 2) ^ n • lp1Basis n) (geomEigenvec μ) :=
    (lp.hasSum_single ENNReal.one_ne_top (geomEigenvec μ)).congr_fun fun n ↦ (hsingle n).symm
  rw [← (hhas.map φ φ.continuous).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Function.comp_apply, map_smul, smul_eq_mul, div_eq_mul_inv, mul_pow]
  ring

private lemma dense_span_geomEigenvec_of_seq {S : Set ℂ}
    (hS_sub : ∀ μ ∈ S, ‖μ‖ < 2) {μ₀ : ℂ} (hμ₀_lt : ‖μ₀‖ < 2)
    {a : ℕ → ℂ} (ha_S : ∀ k : ℕ, a k ∈ S) (ha_ne : ∀ k : ℕ, a k ≠ μ₀)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds μ₀)) :
    Dense (Submodule.span ℂ (geomEigenvec '' S) : Set (lp (fun _ : ℕ ↦ ℂ) 1)) := by
  let W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := Submodule.span ℂ (geomEigenvec '' S)
  rw [Dense]
  intro z
  by_contra hz
  let Wc : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := W.topologicalClosure
  have hWc_closed : IsClosed (Wc : Set (lp (fun _ : ℕ ↦ ℂ) 1)) := W.isClosed_topologicalClosure
  have hmk_ne : Wc.mkQL z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero Wc).mp h0)
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℂ (Wc.mkQL z) (norm_ne_zero_iff.mpr hmk_ne)
  let φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := ψ.comp Wc.mkQL
  have hφ_z : φ z ≠ 0 := by
    change ψ (Wc.mkQL z) ≠ 0; rw [hψ_eq]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmk_ne)
  have hφ_S : ∀ μ ∈ S, φ (geomEigenvec μ) = 0 := fun μ hμ ↦ by
    have hmem : geomEigenvec μ ∈ W := Submodule.subset_span ⟨μ, hμ, rfl⟩
    simp [φ, (Submodule.Quotient.mk_eq_zero Wc).mpr (W.le_topologicalClosure hmem)]
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ φ (lp1Basis n) * (2⁻¹ : ℂ) ^ n
  let r₀ : ℝ≥0 := 2
  have hrad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound ‖φ‖ fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
    have hbasis_norm : ‖lp1Basis n‖ = 1 := by simp [lp1Basis, lp.norm_single zero_lt_one]
    calc
      ‖φ (lp1Basis n)‖ * (2⁻¹ : ℝ) ^ n * (r₀ : ℝ) ^ n
          ≤ (‖φ‖ * ‖lp1Basis n‖) * ((2⁻¹ : ℝ) * 2) ^ n := by
            rw [NNReal.coe_ofNat, mul_assoc, ← mul_pow]
            exact mul_le_mul_of_nonneg_right (φ.le_opNorm _) (by positivity)
      _ = ‖φ‖ := by rw [hbasis_norm, mul_one, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr zero_lt_two) hrad
  have hp_sum_eq : ∀ μ : ℂ, p.sum μ = ∑' n : ℕ, (φ (lp1Basis n) * (2⁻¹ : ℂ) ^ n) * μ ^ n :=
    fun μ ↦ tsum_congr fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hμ₀_eb : μ₀ ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hμ₀_lt : (‖μ₀‖₊ : ℝ≥0∞) < r₀) hrad
  have htw : Filter.Tendsto a Filter.atTop (nhdsWithin μ₀ {μ₀}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Filter.Eventually.of_forall ha_ne⟩
  have hfreq : ∃ᶠ μ in nhdsWithin μ₀ {μ₀}ᶜ, p.sum μ = 0 := by
    refine htw.frequently (Filter.Frequently.of_forall fun k ↦ ?_)
    rw [hp_sum_eq (a k), ← dual_apply_geomEigenvec φ (hS_sub (a k) (ha_S k))]
    exact hφ_S (a k) (ha_S k)
  have heqOn :=
    (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball (0 : ℂ) p.radius).isPreconnected hμ₀_eb hfreq
  have hp0 : HasFPowerSeriesAt 0 p 0 := ((p.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt).congr
    (Filter.eventually_of_mem (Metric.eball_mem_nhds (0 : ℂ) hp_pos) heqOn)
  have hcoeff :=
    congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0.eq_zero)
  have hφ_basis : ∀ n : ℕ, φ (lp1Basis n) = 0 := fun n ↦ by
    have hn : φ (lp1Basis n) * (2⁻¹ : ℂ) ^ n = 0 := hcoeff n
    exact (mul_eq_zero.mp hn).resolve_right (pow_ne_zero n (inv_ne_zero (by norm_num)))
  have hz_sum : HasSum (fun n : ℕ ↦ z n • lp1Basis n) z :=
    (lp.hasSum_single ENNReal.one_ne_top z).congr_fun fun n ↦ by
      ext k; by_cases hk : k = n <;> simp [lp1Basis, lp.single_apply, hk]
  have hφz_eq : φ z = 0 := by
    rw [← (hz_sum.map φ φ.continuous).tsum_eq]
    simp [Function.comp_apply, map_smul, hφ_basis]
  exact hφ_z hφz_eq

private lemma dense_span_lt_two_smul_lpOneBackwardShift :
    Dense (Submodule.span ℂ
      {x : lp (fun _ : ℕ ↦ ℂ) 1 |
        ∃ μ : ℂ, ‖μ‖ < 1 ∧ ((2 : ℂ) • lpOneBackwardShift) x = μ • x} :
      Set (lp (fun _ : ℕ ↦ ℂ) 1)) := by
  let S : Set ℂ := {μ : ℂ | ‖μ‖ < 1}
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (2⁻¹ : ℂ) ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(2⁻¹ : ℂ)‖ < 1)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hd := dense_span_geomEigenvec_of_seq (S := S)
    (fun μ hμ ↦ lt_trans hμ one_lt_two) (by norm_num : ‖(0 : ℂ)‖ < 2)
    (a := fun k : ℕ ↦ (2⁻¹ : ℂ) ^ (k + 1))
    (fun k ↦ by
      change ‖(2⁻¹ : ℂ) ^ (k + 1)‖ < 1
      rw [norm_pow, norm_inv, Complex.norm_ofNat]
      exact pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero k))
    (fun k ↦ pow_ne_zero (k + 1) (inv_ne_zero (by norm_num)))
    hlim
  refine hd.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨μ, hμ, two_smul_lpOneBackwardShift_geomEigenvec (lt_trans hμ one_lt_two)⟩

private lemma dense_span_gt_two_smul_lpOneBackwardShift :
    Dense (Submodule.span ℂ
      {x : lp (fun _ : ℕ ↦ ℂ) 1 |
        ∃ μ : ℂ, 1 < ‖μ‖ ∧ ((2 : ℂ) • lpOneBackwardShift) x = μ • x} :
      Set (lp (fun _ : ℕ ↦ ℂ) 1)) := by
  let S : Set ℂ := {μ : ℂ | 1 < ‖μ‖ ∧ ‖μ‖ < 2}
  let r : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) + (4⁻¹ : ℝ) ^ (k + 1)
  let a : ℕ → ℂ := fun k ↦ (r k : ℂ)
  have ha_norm : ∀ k : ℕ, ‖a k‖ = r k := fun k ↦ by
    dsimp only [a, r]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha_S : ∀ k : ℕ, a k ∈ S := fun k ↦ by
    rw [Set.mem_ofPred_eq, ha_norm k]
    dsimp only [r]
    have hpow_pos : (0 : ℝ) < (4⁻¹ : ℝ) ^ (k + 1) := by positivity
    have hpow_le : (4⁻¹ : ℝ) ^ (k + 1) ≤ 4⁻¹ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    exact ⟨by linarith, by linarith⟩
  have ha_ne : ∀ k : ℕ, a k ≠ (3 / 2 : ℂ) := fun k hk ↦ by
    have h1 : r k = (3 / 2 : ℝ) := Complex.ofReal_injective (by simpa [a] using hk)
    dsimp only [r] at h1
    have hpos : (0 : ℝ) < (4⁻¹ : ℝ) ^ (k + 1) := by positivity
    linarith
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds (3 / 2 : ℂ)) := by
    have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (4⁻¹ : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4⁻¹ : ℝ)) (by positivity)
        (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)
    have hreal : Filter.Tendsto r Filter.atTop (nhds (3 / 2 : ℝ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).add hpow0
    have hcomp := (Complex.continuous_ofReal.tendsto (3 / 2 : ℝ)).comp hreal
    exact (by simpa using hcomp : Filter.Tendsto (Complex.ofReal ∘ r) Filter.atTop
      (nhds (3 / 2 : ℂ))).congr fun _ ↦ rfl
  have hd := dense_span_geomEigenvec_of_seq (S := S)
    (fun _ hμ ↦ hμ.2) (by norm_num : ‖(3 / 2 : ℂ)‖ < 2) ha_S ha_ne ha_lim
  refine hd.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
  rintro _ ⟨μ, hμ, rfl⟩
  exact ⟨μ, hμ.1, two_smul_lpOneBackwardShift_geomEigenvec hμ.2⟩

private lemma dense_span_rot_two_smul_lpOneBackwardShift :
    Dense (Submodule.span ℂ
      {x : lp (fun _ : ℕ ↦ ℂ) 1 |
        ∃ α : ℚ,
          ((2 : ℂ) • lpOneBackwardShift) x = Complex.exp ((α : ℂ) * Real.pi * Complex.I) • x} :
      Set (lp (fun _ : ℕ ↦ ℂ) 1)) := by
  let S : Set ℂ := Set.range fun α : ℚ ↦ Complex.exp ((α : ℂ) * Real.pi * Complex.I)
  have hS_norm : ∀ μ ∈ S, ‖μ‖ < 2 := by
    rintro _ ⟨α, rfl⟩
    dsimp only
    have heq : (α : ℂ) * Real.pi * Complex.I = (((α : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
    exact one_lt_two
  let a : ℕ → ℂ := fun k ↦ Complex.exp ((((2⁻¹ : ℚ) ^ k : ℚ) : ℂ) * Real.pi * Complex.I)
  have ha_S : ∀ k : ℕ, a k ∈ S := fun k ↦ ⟨(2⁻¹ : ℚ) ^ k, rfl⟩
  have ha_ne : ∀ k : ℕ, a k ≠ 1 := fun k hk ↦ by
    have hpow1 : a k ^ (2 ^ k) = 1 := by rw [hk, one_pow]
    have hpow2 : a k ^ (2 ^ k) = -1 := by
      dsimp only [a]
      rw [← Complex.exp_natCast_mul]
      have h2 : (2 : ℂ) ^ k * (2⁻¹ : ℂ) ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have harg : ((2 ^ k : ℕ) : ℂ) * ((((2⁻¹ : ℚ) ^ k : ℚ) : ℂ) * Real.pi * Complex.I) =
          Real.pi * Complex.I := by
        push_cast
        calc
          (2 : ℂ) ^ k * ((2⁻¹ : ℂ) ^ k * ↑Real.pi * Complex.I)
              = ((2 : ℂ) ^ k * (2⁻¹ : ℂ) ^ k) * ↑Real.pi * Complex.I := by ring
          _ = ↑Real.pi * Complex.I := by rw [h2, one_mul]
      rw [harg, Complex.exp_pi_mul_I]
    have h1 : (1 : ℂ) = -1 := hpow1.symm.trans hpow2
    norm_num at h1
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds 1) := by
    have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (2⁻¹ : ℂ) ^ k * Real.pi * Complex.I)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(2⁻¹ : ℂ)‖ < 1)).mul_const
          (Real.pi : ℂ)).mul_const Complex.I
    have hexp : Filter.Tendsto
        (Complex.exp ∘ fun k : ℕ ↦ (2⁻¹ : ℂ) ^ k * Real.pi * Complex.I)
        Filter.atTop (nhds 1) := by
      simpa only [Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp hpow0
    exact hexp.congr fun k ↦ by dsimp only [Function.comp_apply, a]; push_cast; rfl
  have hd := dense_span_geomEigenvec_of_seq (S := S) hS_norm (by norm_num : ‖(1 : ℂ)‖ < 2)
    ha_S ha_ne ha_lim
  refine hd.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
  rintro _ ⟨μ, ⟨α, rfl⟩, rfl⟩
  refine ⟨α, two_smul_lpOneBackwardShift_geomEigenvec (hS_norm _ ⟨α, rfl⟩)⟩

/-- Rolewicz's scaled backward shift `(2 : ℂ) • Dynamics.lpOneBackwardShift` on
$\ell^1(\mathbb{N}, \mathbb{C})$ is Devaney chaotic. -/
theorem isDevaneyChaotic_two_smul_lpOneBackwardShift :
    IsDevaneyChaotic ⇑((2 : ℂ) • lpOneBackwardShift) :=
  isDevaneyChaotic_of_dense_span_rat_exp_eigenvectors
    dense_span_lt_two_smul_lpOneBackwardShift
    dense_span_gt_two_smul_lpOneBackwardShift
    dense_span_rot_two_smul_lpOneBackwardShift

/-- Rolewicz's scaled backward shift `(2 : ℂ) • Dynamics.lpOneBackwardShift` on
$\ell^1(\mathbb{N}, \mathbb{C})$ is topologically mixing. -/
theorem isTopologicallyMixing_two_smul_lpOneBackwardShift :
    IsTopologicallyMixing ⇑((2 : ℂ) • lpOneBackwardShift) :=
  isTopologicallyMixing_of_dense_span_eigenvectors
    dense_span_lt_two_smul_lpOneBackwardShift
    dense_span_gt_two_smul_lpOneBackwardShift

/-- Rolewicz's scaled backward shift `(2 : ℂ) • Dynamics.lpOneBackwardShift` on
$\ell^1(\mathbb{N}, \mathbb{C})$ is hypercyclic. -/
theorem isHypercyclic_two_smul_lpOneBackwardShift :
    IsHypercyclic ((2 : ℂ) • lpOneBackwardShift) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 1) := separableSpace_lpOne
  exact isDevaneyChaotic_two_smul_lpOneBackwardShift.isHypercyclic

/-- Joint `[Nontrivial]` witness realizing a Devaney-chaotic, topologically mixing, and hypercyclic
continuous $\mathbb{C}$-linear operator on the separable complex Banach space
$\ell^1(\mathbb{N}, \mathbb{C})$. -/
theorem exists_nontrivial_banach_isDevaneyChaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X) (T : X →L[ℂ] X),
      IsDevaneyChaotic (⇑T) ∧ IsTopologicallyMixing (⇑T) ∧ IsHypercyclic T :=
  ⟨lp (fun _ : ℕ ↦ ℂ) 1, lpOne_nontrivial, inferInstance, inferInstance, inferInstance,
    separableSpace_lpOne, (2 : ℂ) • lpOneBackwardShift,
    isDevaneyChaotic_two_smul_lpOneBackwardShift,
    isTopologicallyMixing_two_smul_lpOneBackwardShift,
    isHypercyclic_two_smul_lpOneBackwardShift⟩

/-- Joint `[Nontrivial]` witness realizing a surjective norm-contraction (`‖T‖ ≤ 1`) on the
separable complex Banach space $\ell^1(\mathbb{N}, \mathbb{C})$ that is neither Devaney chaotic nor
hypercyclic. -/
theorem exists_nontrivial_banach_not_isDevaneyChaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X)
      (_ : CompleteSpace X) (_ : TopologicalSpace.SeparableSpace X) (T : X →L[ℂ] X),
      Function.Surjective T ∧ ‖T‖ ≤ 1 ∧ ¬ IsDevaneyChaotic (⇑T) ∧ ¬ IsHypercyclic T :=
  ⟨lp (fun _ : ℕ ↦ ℂ) 1, lpOne_nontrivial, inferInstance, inferInstance, inferInstance,
    separableSpace_lpOne, lpOneBackwardShift, surjective_lpOneBackwardShift,
    opNorm_lpOneBackwardShift_le_one, not_isDevaneyChaotic_lpOneBackwardShift,
    not_isHypercyclic_lpOneBackwardShift⟩

end RolewiczShiftWitnesses

end Dynamics
