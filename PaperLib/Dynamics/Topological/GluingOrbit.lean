module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.VietorisTopology

import PaperLib.Dynamics.Topological.SubsystemSpace
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sensitivity, Uniform Rigidity, Gluing-Orbit Property, and Induced Hyperspace Maps

This module develops forward local stable sets, metric sensitivity, uniform rigidity, minimal maps,
the Bomfim–Varandas gluing-orbit property, and induced Vietoris hyperspace homeomorphisms on
`TopologicalSpace.NonemptyCompacts`:

1. **Forward local stable sets and metric sensitivity**:
   `Dynamics.forwardLocalStableSet` (`W^s_c(x)` for arbitrary self-maps `f : X → X` on pseudometric
   spaces), reflexivity, symmetry, monotonicity, closedness under continuous `f`, agreement with
   `Dynamics.localStableSet` for self-homeomorphisms, and `Dynamics.IsSensitiveWith` /
   `Dynamics.IsSensitive` together with ball-exclusion and uniform/compact-conjugacy invariance.
2. **Uniform rigidity, minimal maps, and equicontinuity bridges**:
   `Dynamics.IsUniformlyRigid` with its single-iterate telescoping characterization
   (`∀ γ > 0, ∃ m ≥ 1, ∀ x, dist (f^[m] x) x ≤ γ`), periodicity, homeomorphism-inversion symmetry,
   and uniform/compact-conjugacy invariance; `Dynamics.IsMinimalMap` with unconditional topological
   transitivity and equivalence to `Dynamics.IsMinimalSubset f Set.univ`; and the compact-space
   characterization of iterate equicontinuity via `Metric.ball x δ ⊆ forwardLocalStableSet f ε x`.
3. **Gluing-orbit property and single periodic orbit dichotomy**:
   `Dynamics.gluingStartTime`, `Dynamics.TracesOrbitSeq`, `Dynamics.HasGluingOrbit`, and their
   finite counterparts `Dynamics.finGluingStartTime` and `Dynamics.TracesFinOrbitSeq`; the Tychonoff
   compactness equivalence `Dynamics.hasGluingOrbit_iff_finite` on compact pseudometric spaces;
   implications from `Dynamics.HasSpecification` and from `Dynamics.IsTopologicallyTransitive` plus
   `Dynamics.HasTwoSidedShadowing`; uniform/compact-conjugacy invariance; homeomorphism-inversion
   symmetry (`Dynamics.hasGluingOrbit_symm_iff`); implication to
   `Dynamics.IsTopologicallyTransitive`; and `Dynamics.IsSinglePeriodicOrbit` with the
   isolated-point dichotomy `Dynamics.HasGluingOrbit.perfectSpace_or_isSinglePeriodicOrbit`.
4. **Induced hyperspace homeomorphism**:
   `Homeomorph.nonemptyCompactsMap` inducing `2^f : NonemptyCompacts X ≃ₜ NonemptyCompacts Y` from
   `f : X ≃ₜ Y` with full functorial, singleton, membership, and iterate `@[simp]` API.
5. **Concrete nontrivial witnesses**:
   `Dynamics.zmodDiscreteMetricSpace`, cyclic shift `x ↦ x + 1` on `ZMod 3` satisfying
   `HasGluingOrbit`, `IsSinglePeriodicOrbit`, and `¬ IsSensitive`, and `id` failing `HasGluingOrbit`
   on every nontrivial metric space (in particular `Bool`).

## Main declarations

- `Dynamics.forwardLocalStableSet`, `Dynamics.IsSensitiveWith`, `Dynamics.IsSensitive`: forward
  local stable plaques and metric sensitivity.
- `Dynamics.IsUniformlyRigid`, `Dynamics.isUniformlyRigid_iff_forall_pos_exists_pos_iterate`,
  `Dynamics.IsMinimalMap`, `Dynamics.equicontinuous_iterate_iff_ball_subset_forwardLocalStableSet`:
  uniform rigidity, minimal maps, and equicontinuity characterization.
- `Dynamics.gluingStartTime`, `Dynamics.TracesOrbitSeq`, `Dynamics.HasGluingOrbit`,
  `Dynamics.finGluingStartTime`, `Dynamics.TracesFinOrbitSeq`, `Dynamics.hasGluingOrbit_iff_finite`,
  `Dynamics.HasSpecification.hasGluingOrbit`, `Dynamics.hasGluingOrbit_symm_iff`,
  `Dynamics.HasGluingOrbit.isTopologicallyTransitive`,
  `Dynamics.HasTwoSidedShadowing.hasGluingOrbit`:
  the gluing-orbit property and its structural equivalences and implications.
- `Dynamics.IsSinglePeriodicOrbit`, `Dynamics.HasGluingOrbit.perfectSpace_or_isSinglePeriodicOrbit`:
  single periodic orbits and the isolated-point gluing dichotomy.
- `Homeomorph.nonemptyCompactsMap`: induced homeomorphism on `TopologicalSpace.NonemptyCompacts`.

## References

* Mayara Antunes, Bernardo Carvalho, Welington Cordeiro, José Cueto, *Gluing-orbit property,
  local stable/unstable sets, and induced dynamics on hyperspace*, arXiv:2405.17574 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Forward local stable sets and metric sensitivity -/

section ForwardLocalStableAndSensitivity

variable {X : Type*} [PseudoMetricSpace X]

/-- The forward local stable set $W^s_c(x; f)$ of radius $c \in \mathbb{R}$ at $x \in X$ under an
arbitrary map $f : X \to X$, consisting of all $y \in X$ whose forward iterates remain within
distance $c$ of those of $x$ for every $k \in \mathbb{N}$. -/
def forwardLocalStableSet (f : X → X) (c : ℝ) (x : X) : Set X :=
  {y : X | ∀ k : ℕ, dist (f^[k] y) (f^[k] x) ≤ c}

/-- Definitional unfolding of `Dynamics.forwardLocalStableSet`. -/
lemma forwardLocalStableSet_def (f : X → X) (c : ℝ) (x : X) :
    forwardLocalStableSet f c x = {y : X | ∀ k : ℕ, dist (f^[k] y) (f^[k] x) ≤ c} := rfl

/-- Membership characterization for `Dynamics.forwardLocalStableSet`. -/
@[simp, grind =]
lemma mem_forwardLocalStableSet_iff {f : X → X} {c : ℝ} {x y : X} :
    y ∈ forwardLocalStableSet f c x ↔ ∀ k : ℕ, dist (f^[k] y) (f^[k] x) ≤ c := Iff.rfl

/-- Every point belongs to its own forward local stable set of nonnegative radius `0 ≤ c`. -/
theorem self_mem_forwardLocalStableSet {f : X → X} {c : ℝ} (hc : 0 ≤ c) (x : X) :
    x ∈ forwardLocalStableSet f c x := fun _ ↦ by simpa only [dist_self] using hc

/-- Membership in `Dynamics.forwardLocalStableSet` is symmetric in `x` and `y`. -/
theorem mem_forwardLocalStableSet_comm {f : X → X} {c : ℝ} {x y : X} :
    y ∈ forwardLocalStableSet f c x ↔ x ∈ forwardLocalStableSet f c y := by
  simp only [mem_forwardLocalStableSet_iff, dist_comm]

/-- Forward local stable sets are monotone with respect to the radius `c`. -/
theorem forwardLocalStableSet_mono {f : X → X} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : X) :
    forwardLocalStableSet f c₁ x ⊆ forwardLocalStableSet f c₂ x :=
  fun _ hy k ↦ (hy k).trans hc

/-- When `f : X → X` is continuous, every `forwardLocalStableSet f c x` is closed in `X`. -/
theorem isClosed_forwardLocalStableSet {f : X → X} (hf : Continuous f) (c : ℝ) (x : X) :
    IsClosed (forwardLocalStableSet f c x) := by
  have heq : forwardLocalStableSet f c x = ⋂ k : ℕ, {y : X | dist (f^[k] y) (f^[k] x) ≤ c} := by
    ext y; simp
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_le ((hf.iterate k).dist continuous_const) continuous_const

/-- For any self-homeomorphism `g : X ≃ₜ X`, `forwardLocalStableSet (⇑g) c x` coincides with
`Dynamics.localStableSet g c x`. -/
@[simp]
theorem forwardLocalStableSet_homeomorph (g : X ≃ₜ X) (c : ℝ) (x : X) :
    forwardLocalStableSet (⇑g) c x = localStableSet g c x := by
  ext y
  simp only [mem_forwardLocalStableSet_iff, mem_localStableSet_iff,
    homeomorph_zpow_natCast_eq_iterate, dist_comm]

/-- Metric sensitivity of `f : X → X` with sensitivity constant `ε : ℝ`: `0 < ε` and every open ball
`B(x, δ)` (`δ > 0`) contains a point `y` separating from `x` by strictly more than `ε` at some
forward iterate `n : ℕ`. -/
def IsSensitiveWith (f : X → X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ y : X, dist y x < δ ∧ ∃ n : ℕ, ε < dist (f^[n] x) (f^[n] y)

/-- Definitional unfolding of `Dynamics.IsSensitiveWith`. -/
lemma isSensitiveWith_def (f : X → X) (ε : ℝ) :
    IsSensitiveWith f ε =
      (0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ y : X, dist y x < δ ∧ ∃ n : ℕ, ε < dist (f^[n] x) (f^[n] y)) :=
  rfl

/-- Characterization of `Dynamics.IsSensitiveWith`. -/
@[simp, grind =]
lemma isSensitiveWith_iff {f : X → X} {ε : ℝ} :
    IsSensitiveWith f ε ↔
      0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ y : X, dist y x < δ ∧ ∃ n : ℕ, ε < dist (f^[n] x) (f^[n] y) :=
  Iff.rfl

/-- Metric sensitivity of `f : X → X`: existence of `ε` satisfying `IsSensitiveWith f ε`. -/
def IsSensitive (f : X → X) : Prop := ∃ ε : ℝ, IsSensitiveWith f ε

/-- Definitional unfolding of `Dynamics.IsSensitive`. -/
lemma isSensitive_def (f : X → X) : IsSensitive f = ∃ ε : ℝ, IsSensitiveWith f ε := rfl

/-- Characterization of `Dynamics.IsSensitive`. -/
@[simp, grind =]
lemma isSensitive_iff {f : X → X} : IsSensitive f ↔ ∃ ε : ℝ, IsSensitiveWith f ε := Iff.rfl

/-- The sensitivity constant of `Dynamics.IsSensitiveWith` is strictly positive. -/
theorem IsSensitiveWith.pos {f : X → X} {ε : ℝ} (h : IsSensitiveWith f ε) : 0 < ε := h.1

/-- `Dynamics.IsSensitiveWith f ε` implies `Dynamics.IsSensitive f`. -/
theorem IsSensitiveWith.isSensitive {f : X → X} {ε : ℝ} (h : IsSensitiveWith f ε) :
    IsSensitive f := ⟨ε, h⟩

/-- Decreasing a positive sensitivity constant preserves `Dynamics.IsSensitiveWith`. -/
theorem IsSensitiveWith.mono {f : X → X} {ε₁ ε₂ : ℝ} (hpos : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (h : IsSensitiveWith f ε₂) : IsSensitiveWith f ε₁ :=
  ⟨hpos, fun x δ hδ ↦ let ⟨y, hyδ, n, hn⟩ := h.2 x δ hδ; ⟨y, hyδ, n, hle.trans_lt hn⟩⟩

/-- Ball-exclusion characterization of `Dynamics.IsSensitiveWith`: `f` is `ε`-sensitive if and only
if `0 < ε` and no open ball `Metric.ball x δ` (`δ > 0`) is contained in
`forwardLocalStableSet f ε x`. -/
theorem isSensitiveWith_iff_not_ball_subset {f : X → X} {ε : ℝ} :
    IsSensitiveWith f ε ↔
      0 < ε ∧ ∀ x : X, ∀ δ > 0, ¬ Metric.ball x δ ⊆ forwardLocalStableSet f ε x := by
  constructor
  · rintro ⟨hε, h⟩
    refine ⟨hε, fun x δ hδ hsub ↦ ?_⟩
    obtain ⟨y, hyδ, n, hfn⟩ := h x δ hδ
    have hle := hsub (Metric.mem_ball.mpr hyδ) n
    rw [dist_comm] at hle
    exact (hfn.trans_le hle).false
  · rintro ⟨hε, h⟩
    refine ⟨hε, fun x δ hδ ↦ ?_⟩
    obtain ⟨y, hyball, hy_not⟩ := Set.not_subset.mp (h x δ hδ)
    rw [mem_forwardLocalStableSet_iff] at hy_not
    push Not at hy_not
    obtain ⟨n, hfn⟩ := hy_not
    rw [dist_comm] at hfn
    exact ⟨y, Metric.mem_ball.mp hyball, n, hfn⟩

end ForwardLocalStableAndSensitivity

section SensitivityConjugacy

private lemma semiconj_symm_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) : Semiconj e.symm g f :=
  fun y ↦ e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma isSensitive_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    (hf : IsSensitive f) : IsSensitive g := by
  obtain ⟨ε, hε_pos, hε⟩ := hf
  obtain ⟨η, hη_pos, huc_symm⟩ := Metric.uniformContinuous_iff.mp e.symm.uniformContinuous ε hε_pos
  refine ⟨η / 2, half_pos hη_pos, fun y₀ δ hδ ↦ ?_⟩
  obtain ⟨δ', hδ'_pos, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous δ hδ
  obtain ⟨x, hxδ', n, hfn⟩ := hε (e.symm y₀) δ' hδ'_pos
  refine ⟨e x, by simpa only [e.apply_symm_apply] using huc hxδ', n, ?_⟩
  by_contra! hle
  have hcontr := huc_symm (hle.trans_lt (half_lt_self hη_pos))
  rw [(semiconj_symm_of_uniformEquiv hconj).iterate_right n y₀, ← hconj.iterate_right n x,
    e.symm_apply_apply] at hcontr
  exact (hfn.trans hcontr).false

/-- Metric sensitivity is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem isSensitive_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    IsSensitive f ↔ IsSensitive g :=
  ⟨isSensitive_of_uniformEquiv_left hconj,
    isSensitive_of_uniformEquiv_left (e := e.symm) (semiconj_symm_of_uniformEquiv hconj)⟩

private def homeomorphUniformEquivOfCompact {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (h : X ≃ₜ Y) : X ≃ᵤ Y where
  toEquiv := h.toEquiv
  uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
  uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous

/-- On compact pseudometric spaces, metric sensitivity is invariant under topological conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem isSensitive_iff_of_homeomorph_compactSpace {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Semiconj h f g) : IsSensitive f ↔ IsSensitive g :=
  isSensitive_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

end SensitivityConjugacy

/-! ### 2. Uniform rigidity, minimal maps, and equicontinuity bridges -/

section UniformRigidityAndMinimality

variable {X : Type*} [PseudoMetricSpace X]

/-- A map `f : X → X` on a pseudometric space is uniformly rigid if there exists a strictly
increasing sequence `n : ℕ → ℕ` along which `f^[n k]` converges uniformly to the identity on `X`. -/
def IsUniformlyRigid (f : X → X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : X, dist (f^[n k] x) x < ε

/-- Definitional unfolding of `Dynamics.IsUniformlyRigid`. -/
lemma isUniformlyRigid_def (f : X → X) :
    IsUniformlyRigid f =
      (∃ n : ℕ → ℕ, StrictMono n ∧ ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : X, dist (f^[n k] x) x < ε) := rfl

/-- Characterization of `Dynamics.IsUniformlyRigid`. -/
@[simp, grind =]
lemma isUniformlyRigid_iff {f : X → X} :
    IsUniformlyRigid f ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : X, dist (f^[n k] x) x < ε :=
  Iff.rfl

private lemma dist_iterate_mul_le {f : X → X} {m : ℕ} {η : ℝ}
    (h : ∀ x : X, dist (f^[m] x) x ≤ η) (r : ℕ) (x : X) :
    dist (f^[r * m] x) x ≤ (r : ℝ) * η := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : f^[(r + 1) * m] x = f^[m] (f^[r * m] x) := by
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
    rw [hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((r : ℝ) * η) η]
    exact (dist_triangle (f^[m] (f^[r * m] x)) (f^[r * m] x) x).trans
      (add_le_add (h (f^[r * m] x)) ih)

/-- Single-iterate telescoping characterization of `Dynamics.IsUniformlyRigid`: `f` is uniformly
rigid if and only if for every `γ > 0` there exists `m ≥ 1` with `dist (f^[m] x) x ≤ γ` for all
`x : X`. -/
theorem isUniformlyRigid_iff_forall_pos_exists_pos_iterate {f : X → X} :
    IsUniformlyRigid f ↔ ∀ γ > 0, ∃ m ≥ 1, ∀ x : X, dist (f^[m] x) x ≤ γ := by
  constructor
  · rintro ⟨n, hn, hunif⟩ γ hγ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif γ hγ)
    let k := max N 1
    exact ⟨n k, (le_max_right N 1).trans (hn.id_le k), fun x ↦ (hN k (le_max_left N 1) x).le⟩
  · intro h
    classical
    have hstep : ∀ (N j : ℕ), ∃ M ≥ max N 1, ∀ x : X,
        dist (f^[M] x) x < 1 / ((j + 1 : ℕ) : ℝ) := by
      intro N j
      let N' := max N 1
      have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (le_max_right N 1)
      let ε : ℝ := 1 / ((j + 1 : ℕ) : ℝ)
      have hε : 0 < ε := by positivity
      obtain ⟨m, hm1, hm⟩ := h (ε / (2 * (N' : ℝ))) (by positivity)
      refine ⟨N' * m, le_mul_of_one_le_right (Nat.zero_le N') hm1, fun x ↦ ?_⟩
      calc dist (f^[N' * m] x) x
        _ ≤ (N' : ℝ) * (ε / (2 * (N' : ℝ))) := dist_iterate_mul_le hm N' x
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    choose M hM_ge hM_dist using hstep
    let n : ℕ → ℕ := Nat.rec (M 1 0) fun j prev ↦ M (prev + 1) (j + 1)
    have hn_succ : ∀ k : ℕ, n k < n (k + 1) := fun k ↦
      (le_max_left (n k + 1) 1).trans (hM_ge (n k + 1) (k + 1))
    have hn_bound : ∀ (k : ℕ) (x : X), dist (f^[n k] x) x < 1 / ((k + 1 : ℕ) : ℝ) := by
      rintro (_ | j) x
      · exact hM_dist 1 0 x
      · exact hM_dist (n j + 1) (j + 1) x
    refine ⟨n, strictMono_nat_of_lt_succ hn_succ, fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk x
    refine (hn_bound k x).trans_le ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hk_pos]
    have hK_le : (K : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hk
    have h1 : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    nlinarith

/-- From `Dynamics.IsUniformlyRigid`, for every lower bound `N : ℕ` and tolerance `ε > 0` there
exists `m ≥ max N 1` such that `dist (f^[m] x) x < ε` for all `x : X`. -/
theorem IsUniformlyRigid.exists_ge_forall_dist_lt {f : X → X} (hf : IsUniformlyRigid f)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧ ∀ x : X, dist (f^[m] x) x < ε := by
  obtain ⟨n, hn, hunif⟩ := hf
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hunif ε hε)
  let k := max (max K N) 1
  have hk_id : k ≤ n k := hn.id_le k
  exact ⟨n k, ((le_max_right K N).trans (le_max_left _ 1)).trans hk_id,
    (le_max_right _ 1).trans hk_id, hK k ((le_max_left K N).trans (le_max_left _ 1))⟩

/-- Every periodic map satisfying `f^[m] x = x` for all `x : X` (`1 ≤ m`) is uniformly rigid. -/
theorem isUniformlyRigid_of_iterate_eq_id {f : X → X} {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ x : X, f^[m] x = x) : IsUniformlyRigid f :=
  isUniformlyRigid_iff_forall_pos_exists_pos_iterate.mpr fun _ hγ ↦
    ⟨m, hm, fun x ↦ by rw [h x, dist_self]; exact hγ.le⟩

private lemma iterate_symm_iterate_apply {Y : Type*} [TopologicalSpace Y] (g : Y ≃ₜ Y)
    (m : ℕ) (x : Y) : (⇑g.symm)^[m] ((⇑g)^[m] x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', g.symm_apply_apply, ih]

private lemma iterate_iterate_symm_apply {Y : Type*} [TopologicalSpace Y] (g : Y ≃ₜ Y)
    (m : ℕ) (x : Y) : (⇑g)^[m] ((⇑g.symm)^[m] x) = x :=
  iterate_symm_iterate_apply g.symm m x

/-- Uniform rigidity of a self-homeomorphism `g : X ≃ₜ X` passes to its inverse `g.symm`. -/
theorem IsUniformlyRigid.symm {g : X ≃ₜ X} (hg : IsUniformlyRigid (⇑g)) :
    IsUniformlyRigid (⇑g.symm) := by
  rw [isUniformlyRigid_iff_forall_pos_exists_pos_iterate] at hg ⊢
  intro γ hγ
  obtain ⟨m, hm, hdist⟩ := hg γ hγ
  refine ⟨m, hm, fun x ↦ ?_⟩
  have h1 := hdist ((⇑g.symm)^[m] x)
  rwa [iterate_iterate_symm_apply, dist_comm] at h1

/-- Inversion symmetry of `Dynamics.IsUniformlyRigid` for self-homeomorphisms. -/
theorem isUniformlyRigid_symm_iff {g : X ≃ₜ X} :
    IsUniformlyRigid (⇑g.symm) ↔ IsUniformlyRigid (⇑g) :=
  ⟨fun h ↦ h.symm, IsUniformlyRigid.symm⟩

private lemma isUniformlyRigid_of_uniformEquiv_left {Y : Type*} [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) (hf : IsUniformlyRigid f) :
    IsUniformlyRigid g := by
  rw [isUniformlyRigid_iff_forall_pos_exists_pos_iterate] at hf ⊢
  intro γ hγ
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous γ hγ
  obtain ⟨m, hm, hdist⟩ := hf (δ / 2) (half_pos hδ_pos)
  refine ⟨m, hm, fun y ↦ ?_⟩
  have hres := (huc ((hdist (e.symm y)).trans_lt (half_lt_self hδ_pos))).le
  rwa [hconj.iterate_right m (e.symm y), e.apply_symm_apply] at hres

/-- Uniform rigidity is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem isUniformlyRigid_iff_of_uniformEquiv {Y : Type*} [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    IsUniformlyRigid f ↔ IsUniformlyRigid g :=
  ⟨isUniformlyRigid_of_uniformEquiv_left hconj,
    isUniformlyRigid_of_uniformEquiv_left (e := e.symm) (semiconj_symm_of_uniformEquiv hconj)⟩

/-- On compact pseudometric spaces, uniform rigidity is invariant under topological conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem isUniformlyRigid_iff_of_homeomorph_compactSpace {Y : Type*} [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Semiconj h f g) : IsUniformlyRigid f ↔ IsUniformlyRigid g :=
  isUniformlyRigid_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

/-- On a compact pseudometric space, equicontinuity of `n ↦ f^[n]` is equivalent to every `ε > 0`
admitting `δ > 0` with `Metric.ball x δ ⊆ forwardLocalStableSet f ε x` for all `x : X`. -/
theorem equicontinuous_iterate_iff_ball_subset_forwardLocalStableSet [CompactSpace X] {f : X → X} :
    Equicontinuous (fun n : ℕ ↦ f^[n]) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, Metric.ball x δ ⊆ forwardLocalStableSet f ε x := by
  constructor
  · intro heq ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformEquicontinuous_iff.mp
      (CompactSpace.uniformEquicontinuous_of_equicontinuous heq) ε hε
    exact ⟨δ, hδ_pos, fun x y hy k ↦ (hδ y x (Metric.mem_ball.mp hy) k).le⟩
  · intro h
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    obtain ⟨δ, hδ_pos, hsub⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun x y hxy n ↦ ?_⟩
    have hy := hsub x (Metric.mem_ball.mpr (by rwa [dist_comm])) n
    rw [dist_comm]
    exact hy.trans_lt (half_lt_self hε)

/-- On any nonempty pseudometric space, an equicontinuous iterate family `n ↦ f^[n]` cannot be
sensitive. -/
theorem not_isSensitive_of_equicontinuous [Nonempty X] {f : X → X}
    (heq : Equicontinuous (fun n : ℕ ↦ f^[n])) : ¬ IsSensitive f := by
  rintro ⟨ε, hε_pos, hsens⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (heq x₀) ε hε_pos
  obtain ⟨y, hyδ, n, hfn⟩ := hsens x₀ δ hδ_pos
  exact (hfn.trans (hδ y hyδ n)).false

end UniformRigidityAndMinimality

section MinimalMap

variable {X : Type*} [TopologicalSpace X]

/-- A map `f : X → X` on a topological space is a minimal map if every point `x : X` has dense
forward orbit (`Dynamics.IsTransitivePoint f x`). -/
def IsMinimalMap (f : X → X) : Prop := ∀ x : X, IsTransitivePoint f x

/-- Definitional unfolding of `Dynamics.IsMinimalMap`. -/
lemma isMinimalMap_def (f : X → X) : IsMinimalMap f = ∀ x : X, IsTransitivePoint f x := rfl

/-- Characterization of `Dynamics.IsMinimalMap`. -/
@[simp, grind =]
lemma isMinimalMap_iff {f : X → X} : IsMinimalMap f ↔ ∀ x : X, IsTransitivePoint f x := Iff.rfl

/-- Every minimal map on a topological space is topologically transitive, unconditionally. -/
theorem IsMinimalMap.isTopologicallyTransitive {f : X → X} (h : IsMinimalMap f) :
    IsTopologicallyTransitive f := by
  rw [isTopologicallyTransitive_iff]
  intro U V _ ⟨u, hu⟩ hV hVne
  obtain ⟨_, hvV, ⟨n, rfl⟩⟩ := (isTransitivePoint_iff.mp (h u)).inter_open_nonempty V hV hVne
  exact ⟨n, f^[n] u, ⟨u, hu, rfl⟩, hvV⟩

/-- On a nonempty topological space, a continuous map `f : X → X` is a minimal map if and only if
`Set.univ` is a minimal subset for `f` (`Dynamics.IsMinimalSubset f Set.univ`). -/
theorem isMinimalMap_iff_isMinimalSubset_univ [Nonempty X] {f : X → X} (hf : Continuous f) :
    IsMinimalMap f ↔ IsMinimalSubset f (Set.univ : Set X) := by
  rw [isMinimalSubset_univ_iff hf, isMinimalMap_iff]
  simp only [‹Nonempty X›, true_and, isTransitivePoint_iff]

end MinimalMap

/-! ### 3. Gluing-orbit property and single periodic orbit dichotomy -/

section GluingOrbitDefs

/-- Cumulative start time `s_j = ∑_{i < j} (m_i + t_i)` of the `j`-th block for block-length
sequence `m : ℕ → ℕ` and gap sequence `t : ℕ → ℕ`. -/
def gluingStartTime (m t : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (m i + t i)

/-- Definitional unfolding of `Dynamics.gluingStartTime`. -/
lemma gluingStartTime_def (m t : ℕ → ℕ) (j : ℕ) :
    gluingStartTime m t j = ∑ i ∈ Finset.range j, (m i + t i) := rfl

/-- At `j = 0`, `Dynamics.gluingStartTime` is `0`. -/
@[simp]
theorem gluingStartTime_zero (m t : ℕ → ℕ) : gluingStartTime m t 0 = 0 := by simp [gluingStartTime]

/-- Recurrence step `s_{j+1} = s_j + (m_j + t_j)` for `Dynamics.gluingStartTime`. -/
@[simp]
theorem gluingStartTime_succ (m t : ℕ → ℕ) (j : ℕ) :
    gluingStartTime m t (j + 1) = gluingStartTime m t j + (m j + t j) :=
  Finset.sum_range_succ _ j

/-- Cumulative start time `s_j = ∑_{i < j} (m_i + t_i)` for finite block-length and gap sequences
`m t : Fin k → ℕ`. -/
def finGluingStartTime {k : ℕ} (m t : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i : Fin j.val, (m ⟨i.val, i.isLt.trans j.isLt⟩ + t ⟨i.val, i.isLt.trans j.isLt⟩)

/-- Definitional unfolding of `Dynamics.finGluingStartTime`. -/
lemma finGluingStartTime_def {k : ℕ} (m t : Fin k → ℕ) (j : Fin k) :
    finGluingStartTime m t j =
      ∑ i : Fin j.val, (m ⟨i.val, i.isLt.trans j.isLt⟩ + t ⟨i.val, i.isLt.trans j.isLt⟩) := rfl

/-- At `⟨0, hk⟩`, `Dynamics.finGluingStartTime` is `0`. -/
@[simp]
theorem finGluingStartTime_zero {k : ℕ} (hk : 0 < k) (m t : Fin k → ℕ) :
    finGluingStartTime m t ⟨0, hk⟩ = 0 := by simp [finGluingStartTime]

/-- Recurrence step `s_{j+1} = s_j + (m_j + t_j)` for `Dynamics.finGluingStartTime`. -/
theorem finGluingStartTime_succ {k : ℕ} (m t : Fin k → ℕ) {j : ℕ} (hj : j + 1 < k) :
    finGluingStartTime m t ⟨j + 1, hj⟩ =
      finGluingStartTime m t ⟨j, Nat.lt_of_succ_lt hj⟩ +
        (m ⟨j, Nat.lt_of_succ_lt hj⟩ + t ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  dsimp only [finGluingStartTime]; rw [Fin.sum_univ_castSucc]; rfl

private lemma finGluingStartTime_eq_gluingStartTime {k : ℕ} {m t : Fin k → ℕ} {m' t' : ℕ → ℕ}
    {j : Fin k} (hm : ∀ (i : ℕ) (hi : i < j.val), m' i = m ⟨i, hi.trans j.isLt⟩)
    (ht : ∀ (i : ℕ) (hi : i < j.val), t' i = t ⟨i, hi.trans j.isLt⟩) :
    finGluingStartTime m t j = gluingStartTime m' t' j.val := by
  rw [finGluingStartTime_def, gluingStartTime_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i.val i.isLt, ht i.val i.isLt]

variable {X : Type*} [PseudoMetricSpace X]

/-- A point `z : X` `ε`-traces an infinite orbit sequence `C : ℕ → X × ℕ` with gap sequence
`t : ℕ → ℕ` under `f : X → X` if `dist (f^[s_j + l] z) (f^[l] (C j).1) ≤ ε` for all `j : ℕ` and
`l ≤ (C j).2`. -/
def TracesOrbitSeq (f : X → X) (ε : ℝ) (C : ℕ → X × ℕ) (t : ℕ → ℕ) (z : X) : Prop :=
  ∀ j : ℕ, ∀ l ≤ (C j).2,
    dist (f^[gluingStartTime (fun i ↦ (C i).2) t j + l] z) (f^[l] (C j).1) ≤ ε

/-- Definitional unfolding of `Dynamics.TracesOrbitSeq`. -/
lemma tracesOrbitSeq_def (f : X → X) (ε : ℝ) (C : ℕ → X × ℕ) (t : ℕ → ℕ) (z : X) :
    TracesOrbitSeq f ε C t z =
      (∀ j : ℕ, ∀ l ≤ (C j).2,
        dist (f^[gluingStartTime (fun i ↦ (C i).2) t j + l] z) (f^[l] (C j).1) ≤ ε) := rfl

/-- Characterization of `Dynamics.TracesOrbitSeq`. -/
@[simp, grind =]
lemma tracesOrbitSeq_iff {f : X → X} {ε : ℝ} {C : ℕ → X × ℕ} {t : ℕ → ℕ} {z : X} :
    TracesOrbitSeq f ε C t z ↔
      ∀ j : ℕ, ∀ l ≤ (C j).2,
        dist (f^[gluingStartTime (fun i ↦ (C i).2) t j + l] z) (f^[l] (C j).1) ≤ ε := Iff.rfl

/-- A point `z : X` `ε`-traces a finite orbit sequence `C : Fin k → X × ℕ` with gap sequence
`t : Fin k → ℕ` under `f : X → X`. -/
def TracesFinOrbitSeq (f : X → X) (ε : ℝ) {k : ℕ} (C : Fin k → X × ℕ) (t : Fin k → ℕ)
    (z : X) : Prop :=
  ∀ (j : Fin k), ∀ l ≤ (C j).2,
    dist (f^[finGluingStartTime (fun i ↦ (C i).2) t j + l] z) (f^[l] (C j).1) ≤ ε

/-- Definitional unfolding of `Dynamics.TracesFinOrbitSeq`. -/
lemma tracesFinOrbitSeq_def (f : X → X) (ε : ℝ) {k : ℕ} (C : Fin k → X × ℕ) (t : Fin k → ℕ)
    (z : X) :
    TracesFinOrbitSeq f ε C t z =
      (∀ (j : Fin k), ∀ l ≤ (C j).2,
        dist (f^[finGluingStartTime (fun i ↦ (C i).2) t j + l] z) (f^[l] (C j).1) ≤ ε) := rfl

/-- Characterization of `Dynamics.TracesFinOrbitSeq`. -/
@[simp, grind =]
lemma tracesFinOrbitSeq_iff {f : X → X} {ε : ℝ} {k : ℕ} {C : Fin k → X × ℕ} {t : Fin k → ℕ}
    {z : X} :
    TracesFinOrbitSeq f ε C t z ↔
      ∀ (j : Fin k), ∀ l ≤ (C j).2,
        dist (f^[finGluingStartTime (fun i ↦ (C i).2) t j + l] z) (f^[l] (C j).1) ≤ ε := Iff.rfl

/-- The Bomfim–Varandas gluing-orbit property for `f : X → X` on a pseudometric space: for every
`ε > 0` there exists `M > 0` such that every infinite orbit sequence `C : ℕ → X × ℕ` admits a gap
sequence `t : ℕ → ℕ` in `[1, M]` and a tracing point `z : X` satisfying
`TracesOrbitSeq f ε C t z`. -/
def HasGluingOrbit (f : X → X) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ C : ℕ → X × ℕ, ∃ t : ℕ → ℕ,
    (∀ j : ℕ, 1 ≤ t j ∧ t j ≤ M) ∧ ∃ z : X, TracesOrbitSeq f ε C t z

/-- Definitional unfolding of `Dynamics.HasGluingOrbit`. -/
lemma hasGluingOrbit_def (f : X → X) :
    HasGluingOrbit f =
      (∀ ε > 0, ∃ M > 0, ∀ C : ℕ → X × ℕ, ∃ t : ℕ → ℕ,
        (∀ j : ℕ, 1 ≤ t j ∧ t j ≤ M) ∧ ∃ z : X, TracesOrbitSeq f ε C t z) := rfl

/-- Characterization of `Dynamics.HasGluingOrbit`. -/
@[simp, grind =]
lemma hasGluingOrbit_iff {f : X → X} :
    HasGluingOrbit f ↔
      ∀ ε > 0, ∃ M > 0, ∀ C : ℕ → X × ℕ, ∃ t : ℕ → ℕ,
        (∀ j : ℕ, 1 ≤ t j ∧ t j ≤ M) ∧ ∃ z : X, TracesOrbitSeq f ε C t z := Iff.rfl

/-- Finite orbit-sequence `ε`-tracing extracted uniformly in `M` from `Dynamics.HasGluingOrbit`. -/
theorem HasGluingOrbit.trace_fin {f : X → X} (h : HasGluingOrbit f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ (k : ℕ), 1 ≤ k → ∀ C : Fin k → X × ℕ, ∃ t : Fin k → ℕ,
      (∀ j : Fin k, 1 ≤ t j ∧ t j ≤ M) ∧ ∃ z : X, TracesFinOrbitSeq f ε C t z := by
  obtain ⟨M, hM_pos, htrace⟩ := h ε hε
  refine ⟨M, hM_pos, fun k hk C ↦ ?_⟩
  let C' : ℕ → X × ℕ := fun i ↦ if hi : i < k then C ⟨i, hi⟩ else C ⟨0, hk⟩
  obtain ⟨t', ht', z, hz⟩ := htrace C'
  let t : Fin k → ℕ := fun j ↦ t' j.val
  refine ⟨t, fun j ↦ ht' j.val, z, fun j l hl ↦ ?_⟩
  have hstart : finGluingStartTime (fun i ↦ (C i).2) t j =
      gluingStartTime (fun i ↦ (C' i).2) t' j.val :=
    finGluingStartTime_eq_gluingStartTime (fun i hi ↦ by simp [C', hi.trans j.isLt]) (fun _ _ ↦ rfl)
  have hCj : C' j.val = C j := dite_eq_left j.isLt
  rw [hstart]
  have hstep := hz j.val l (by simpa only [hCj] using hl)
  rwa [hCj] at hstep

/-- Two-piece orbit-segment `ε`-tracing extracted uniformly in `M` from `Dynamics.HasGluingOrbit`:
for every `(x₁, m₁)` and `(x₂, m₂)`, there exist `t ∈ [1, M]` and `z : X` tracing `(x₁, m₁)` on
`[0, m₁]` and `(x₂, m₂)` on `[m₁ + t, m₁ + t + m₂]`. -/
theorem HasGluingOrbit.trace_pair {f : X → X} (h : HasGluingOrbit f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ (x₁ : X) (m₁ : ℕ) (x₂ : X) (m₂ : ℕ), ∃ t : ℕ, 1 ≤ t ∧ t ≤ M ∧ ∃ z : X,
      (∀ l ≤ m₁, dist (f^[l] z) (f^[l] x₁) ≤ ε) ∧
        (∀ l ≤ m₂, dist (f^[m₁ + t + l] z) (f^[l] x₂) ≤ ε) := by
  obtain ⟨M, hM_pos, hfin⟩ := h.trace_fin hε
  refine ⟨M, hM_pos, fun x₁ m₁ x₂ m₂ ↦ ?_⟩
  let C : Fin 2 → X × ℕ := fun j ↦ if j.val = 0 then (x₁, m₁) else (x₂, m₂)
  obtain ⟨t, ht, z, hz⟩ := hfin 2 (by omega) C
  have hs0 : finGluingStartTime (fun i ↦ (C i).2) t 0 = 0 :=
    finGluingStartTime_zero (by omega) _ _
  refine ⟨t 0, (ht 0).1, (ht 0).2, z, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have h0 := hz 0 l (by simpa [C] using hl)
    rw [hs0, zero_add] at h0
    simpa [C] using h0
  · have h1 := hz 1 l (by simpa [C] using hl)
    have hsucc := finGluingStartTime_succ (fun i ↦ (C i).2) t (j := 0) (by omega)
    change finGluingStartTime (fun i ↦ (C i).2) t 1 =
      finGluingStartTime (fun i ↦ (C i).2) t 0 + ((C 0).2 + t 0) at hsucc
    rw [hs0, zero_add] at hsucc
    rw [hsucc] at h1
    simpa [C] using h1

end GluingOrbitDefs

section GluingOrbitCompactAndBridges

/-- On a compact pseudometric space `X`, a continuous map `f : X → X` satisfies
`Dynamics.HasGluingOrbit` if and only if for every `ε > 0` there exists `M > 0` such that every
finite orbit sequence (`k ≥ 1`) can be `ε`-traced with gaps in `[1, M]`. -/
theorem hasGluingOrbit_iff_finite {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) :
    HasGluingOrbit f ↔
      ∀ ε > 0, ∃ M > 0, ∀ (k : ℕ), 1 ≤ k → ∀ C : Fin k → X × ℕ, ∃ t : Fin k → ℕ,
        (∀ j : Fin k, 1 ≤ t j ∧ t j ≤ M) ∧ ∃ z : X, TracesFinOrbitSeq f ε C t z := by
  refine ⟨fun h _ hε ↦ h.trace_fin hε, fun hfin ε hε ↦ ?_⟩
  obtain ⟨M, hM_pos, htrace⟩ := hfin ε hε
  refine ⟨M, hM_pos, fun C ↦ ?_⟩
  have hM_ne : NeZero M := ⟨hM_pos.ne'⟩
  let gapVal : ZMod M → ℕ := fun a ↦ ZMod.val a + 1
  have hgap_bounds : ∀ a : ZMod M, 1 ≤ gapVal a ∧ gapVal a ≤ M := fun a ↦
    ⟨Nat.succ_pos _, Nat.succ_le_of_lt (ZMod.val_lt a)⟩
  let S : ℕ → ℕ → Set (X × (ℕ → ZMod M)) := fun j l ↦
    {p | dist (f^[gluingStartTime (fun i ↦ (C i).2) (fun i ↦ gapVal (p.2 i)) j + l] p.1)
      (f^[l] (C j).1) ≤ ε}
  have hS_closed : ∀ j l : ℕ, IsClosed (S j l) := by
    intro j l
    let proj : (ℕ → ZMod M) → (Fin j → ZMod M) := fun τ i ↦ τ i.val
    have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply i.val
    let sFin : (Fin j → ZMod M) → ℕ := fun σ ↦ ∑ i : Fin j, ((C i.val).2 + gapVal (σ i))
    have hs_eq : ∀ τ : ℕ → ZMod M,
        gluingStartTime (fun i ↦ (C i).2) (fun i ↦ gapVal (τ i)) j = sFin (proj τ) := fun τ ↦ by
      rw [gluingStartTime_def, ← Fin.sum_univ_eq_sum_range]
    have hS_union : S j l = ⋃ σ : Fin j → ZMod M,
        ({x : X | dist (f^[sFin σ + l] x) (f^[l] (C j).1) ≤ ε}) ×ˢ (proj ⁻¹' {σ}) := by
      ext ⟨x, τ⟩
      simp only [S, Set.mem_ofPred_eq, hs_eq τ, mem_iUnion, mem_prod, mem_preimage,
        mem_singleton_iff]
      exact ⟨fun h ↦ ⟨proj τ, h, rfl⟩, fun ⟨σ, h, hσ⟩ ↦ hσ ▸ h⟩
    rw [hS_union]
    exact isClosed_iUnion_of_finite fun σ ↦
      (isClosed_le ((hf.iterate _).dist continuous_const) continuous_const).prod
        ((isClosed_singleton (x := σ)).preimage hproj_cont)
  let F : ℕ → Set (X × (ℕ → ZMod M)) := fun N ↦
    ⋂ j ∈ Finset.range (N + 1), ⋂ l ∈ Finset.range ((C j).2 + 1), S j l
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := fun N ↦
    isClosed_biInter fun j _ ↦ isClosed_biInter fun l _ ↦ hS_closed j l
  have hF_anti : Antitone F := fun N₁ N₂ hle p hp ↦ by
    simp only [F, mem_iInter, Finset.mem_range] at hp ⊢
    exact fun j hj l hl ↦ hp j (by omega) l hl
  have hF_nonempty : ∀ N : ℕ, (F N).Nonempty := by
    intro N
    let Cfin : Fin (N + 1) → X × ℕ := fun j ↦ C j.val
    obtain ⟨tfin, htfin, z, hz⟩ := htrace (N + 1) (Nat.succ_pos N) Cfin
    let τ : ℕ → ZMod M := fun i ↦ if hi : i < N + 1 then ((tfin ⟨i, hi⟩ - 1 : ℕ) : ZMod M) else 0
    have hgap_τ : ∀ (i : ℕ) (hi : i < N + 1), gapVal (τ i) = tfin ⟨i, hi⟩ := by
      intro i hi
      have hti := htfin ⟨i, hi⟩
      have hlt : tfin ⟨i, hi⟩ - 1 < M := by omega
      dsimp only [τ, gapVal]
      rw [dite_eq_left hi, ZMod.val_natCast_of_lt hlt]
      omega
    refine ⟨(z, τ), ?_⟩
    simp only [F, mem_iInter, Finset.mem_range]
    intro j hj l hl
    have hstart : gluingStartTime (fun i ↦ (C i).2) (fun i ↦ gapVal (τ i)) j =
        finGluingStartTime (fun i ↦ (Cfin i).2) tfin ⟨j, hj⟩ :=
      (finGluingStartTime_eq_gluingStartTime (j := ⟨j, hj⟩) (fun _ _ ↦ rfl)
        (fun i hi ↦ hgap_τ i (hi.trans hj))).symm
    simp only [S, Set.mem_ofPred_eq, hstart]
    exact hz ⟨j, hj⟩ l (Nat.lt_succ_iff.mp hl)
  obtain ⟨⟨z, τ⟩, hmem⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun N ↦ hF_anti (Nat.le_succ N)) hF_nonempty (hF_closed 0).isCompact hF_closed
  refine ⟨fun i ↦ gapVal (τ i), fun i ↦ hgap_bounds (τ i), z, fun j l hl ↦ ?_⟩
  have hj := mem_iInter.mp hmem j
  simp only [F, mem_iInter, Finset.mem_range] at hj
  exact hj j (Nat.lt_succ_self j) l (Nat.lt_succ_of_le hl)

/-- On a compact pseudometric space, every continuous map satisfying `Dynamics.HasSpecification`
satisfies `Dynamics.HasGluingOrbit`. -/
theorem HasSpecification.hasGluingOrbit {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) : HasGluingOrbit f := by
  rw [hasGluingOrbit_iff_finite hf]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hasSpecification_iff_exists_gap.mp hspec ε hε
  let M := max M₀ 1
  refine ⟨M, Nat.lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun k hk C ↦ ?_⟩
  let t : Fin k → ℕ := fun _ ↦ M
  let a : Fin k → ℕ := finGluingStartTime (fun i ↦ (C i).2) t
  let b : Fin k → ℕ := fun j ↦ a j + (C j).2
  obtain ⟨z, hz⟩ := hM₀ k hk (fun j ↦ (C j).1) a b (fun j ↦ Nat.le_add_right _ _) fun j hj ↦ by
    have hs := finGluingStartTime_succ (fun i ↦ (C i).2) t hj
    have hle : M₀ ≤ M := le_max_left M₀ 1
    dsimp only [a, b, t] at hs ⊢; omega
  refine ⟨t, fun _ ↦ ⟨le_max_right M₀ 1, le_rfl⟩, z, fun j l hl ↦ ?_⟩
  have hstep := hz j (a j + l) (Nat.le_add_right _ _) (Nat.add_le_add_left hl (a j))
  rw [Nat.add_sub_cancel_left] at hstep
  exact hstep.le

private lemma hasGluingOrbit_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g)
    (hf : HasGluingOrbit f) : HasGluingOrbit g := by
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
  obtain ⟨M, hM_pos, htrace⟩ := hf (δ / 2) (half_pos hδ_pos)
  refine ⟨M, hM_pos, fun C ↦ ?_⟩
  obtain ⟨t, ht, z₀, hz₀⟩ := htrace fun j ↦ (e.symm (C j).1, (C j).2)
  refine ⟨t, ht, e z₀, fun j l hl ↦ ?_⟩
  have hres := (huc ((hz₀ j l hl).trans_lt (half_lt_self hδ_pos))).le
  rwa [hconj.iterate_right _ z₀, hconj.iterate_right l (e.symm (C j).1),
    e.apply_symm_apply] at hres

/-- `Dynamics.HasGluingOrbit` is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem hasGluingOrbit_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Semiconj e f g) :
    HasGluingOrbit f ↔ HasGluingOrbit g :=
  ⟨hasGluingOrbit_of_uniformEquiv_left hconj,
    hasGluingOrbit_of_uniformEquiv_left (e := e.symm) (semiconj_symm_of_uniformEquiv hconj)⟩

/-- On compact pseudometric spaces, `Dynamics.HasGluingOrbit` is invariant under topological
conjugacy by a homeomorphism `h : X ≃ₜ Y`. -/
theorem hasGluingOrbit_iff_of_homeomorph_compactSpace {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Semiconj h f g) : HasGluingOrbit f ↔ HasGluingOrbit g :=
  hasGluingOrbit_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

/-- On a compact pseudometric space, `Dynamics.HasGluingOrbit` for a self-homeomorphism `f : X ≃ₜ X`
passes to its inverse `f.symm`. -/
theorem HasGluingOrbit.symm {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hf : HasGluingOrbit (⇑f)) : HasGluingOrbit (⇑f.symm) := by
  rw [hasGluingOrbit_iff_finite f.symm.continuous]
  intro ε hε
  obtain ⟨M, hM_pos, hfin⟩ := hf.trace_fin hε
  refine ⟨M, hM_pos, fun k hk C ↦ ?_⟩
  let m : Fin k → ℕ := fun j ↦ (C j).2
  let rev : Fin k → Fin k := fun j ↦ ⟨k - 1 - j.val, by omega⟩
  let C' : Fin k → X × ℕ := fun j' ↦ ((⇑f.symm)^[m (rev j')] (C (rev j')).1, m (rev j'))
  obtain ⟨t', ht', z, hz⟩ := hfin k hk C'
  let t : Fin k → ℕ := fun j ↦
    if hj : j.val + 1 < k then t' ⟨k - 1 - (j.val + 1), by omega⟩ else t' ⟨0, hk⟩
  have ht_bounds : ∀ j : Fin k, 1 ≤ t j ∧ t j ≤ M := fun j ↦ by
    dsimp only [t]; split_ifs with hj <;> exact ht' _
  let s : Fin k → ℕ := finGluingStartTime m t
  let s' : Fin k → ℕ := finGluingStartTime (fun i ↦ (C' i).2) t'
  have hsum_inv : ∀ (j : ℕ) (hj : j < k),
      s ⟨j, hj⟩ + s' ⟨k - 1 - j, by omega⟩ + m ⟨j, hj⟩ =
        s' ⟨k - 1, by omega⟩ + m ⟨0, hk⟩ := by
    intro j
    induction j with
    | zero => intro hj; simp [s, finGluingStartTime_zero hk m t]
    | succ j ih =>
      intro hj1
      have hj : j < k := Nat.lt_of_succ_lt hj1
      have hs_succ : s ⟨j + 1, hj1⟩ = s ⟨j, hj⟩ + (m ⟨j, hj⟩ + t ⟨j, hj⟩) :=
        finGluingStartTime_succ m t hj1
      have ht_eq : t ⟨j, hj⟩ = t' ⟨k - 1 - (j + 1), by omega⟩ := dite_eq_left hj1
      have hs'_succ : s' ⟨k - 1 - j, by omega⟩ = s' ⟨k - 1 - (j + 1), by omega⟩ +
          ((C' ⟨k - 1 - (j + 1), by omega⟩).2 + t' ⟨k - 1 - (j + 1), by omega⟩) := by
        have hidx_eq : (⟨k - 1 - j, by omega⟩ : Fin k) =
            ⟨(k - 1 - (j + 1)) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx_eq]
        exact finGluingStartTime_succ (fun i ↦ (C' i).2) t' (j := k - 1 - (j + 1)) (by omega)
      have hm'_eq : (C' ⟨k - 1 - (j + 1), by omega⟩).2 = m ⟨j + 1, hj1⟩ :=
        congrArg m (Fin.ext (by simp [rev]; omega))
      have hprev := ih hj
      rw [hs'_succ, hm'_eq] at hprev
      rw [hs_succ, ht_eq]
      omega
  let S := s' ⟨k - 1, by omega⟩ + m ⟨0, hk⟩
  refine ⟨t, ht_bounds, (⇑f)^[S] z, fun j l hl ↦ ?_⟩
  change l ≤ m j at hl
  have hrev_rev : rev (rev j) = j := by ext; dsimp only [rev]; omega
  have hS_eq : (s j + l) + (s' (rev j) + (m j - l)) = S := by
    have hinv := hsum_inv j.val j.isLt
    change s j + s' (rev j) + m j = S at hinv
    omega
  have hlhs : (⇑f.symm)^[s j + l] ((⇑f)^[S] z) = (⇑f)^[s' (rev j) + (m j - l)] z := by
    have hsplit_f : (⇑f)^[S] z = (⇑f)^[s j + l] ((⇑f)^[s' (rev j) + (m j - l)] z) := by
      rw [← hS_eq, Function.iterate_add_apply]
    rw [hsplit_f, iterate_symm_iterate_apply]
  have hrhs : (⇑f)^[m j - l] ((C' (rev j)).1) = (⇑f.symm)^[l] (C j).1 := by
    have hsplit_symm : (⇑f.symm)^[m j] (C j).1 =
        (⇑f.symm)^[m j - l] ((⇑f.symm)^[l] (C j).1) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hl]
    dsimp only [C']
    rw [hrev_rev, hsplit_symm, iterate_iterate_symm_apply]
  rw [hlhs, ← hrhs]
  refine hz (rev j) (m j - l) ?_
  dsimp only [C']; rw [hrev_rev]; omega

/-- Inversion symmetry of `Dynamics.HasGluingOrbit` for self-homeomorphisms on compact pseudometric
spaces (`f.symm` satisfies gluing-orbit if and only if `f` does). -/
theorem hasGluingOrbit_symm_iff {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {f : X ≃ₜ X} :
    HasGluingOrbit (⇑f.symm) ↔ HasGluingOrbit (⇑f) :=
  ⟨fun h ↦ h.symm, HasGluingOrbit.symm⟩

/-- Every map satisfying `Dynamics.HasGluingOrbit` hits every nonempty open target set from every
nonempty open source set at a strictly positive iterate `n > 0`. -/
theorem HasGluingOrbit.exists_pos_hitting {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : HasGluingOrbit f) {U V : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V)
    (hVne : V.Nonempty) : ∃ n : ℕ, 0 < n ∧ (f^[n] '' U ∩ V).Nonempty := by
  obtain ⟨u, hu⟩ := hUne; obtain ⟨v, hv⟩ := hVne
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hV v hv
  have hr_pos : 0 < min r₁ r₂ := lt_min hr₁_pos hr₂_pos
  obtain ⟨_, _, hpair⟩ := hf.trace_pair (half_pos hr_pos)
  obtain ⟨t, ht1, _, z, hz0, hzt⟩ := hpair u 0 v 0
  have hzu : z ∈ U := hr₁ (Metric.mem_ball.mpr
    ((hz0 0 le_rfl).trans_lt ((half_lt_self hr_pos).trans_le (min_le_left _ _))))
  have hftv : f^[t] z ∈ V := by
    have ht0 := hzt 0 le_rfl
    simp only [zero_add, add_zero, Function.iterate_zero, id_eq] at ht0
    exact hr₂ (Metric.mem_ball.mpr
      (ht0.trans_lt ((half_lt_self hr_pos).trans_le (min_le_right _ _))))
  exact ⟨t, ht1, f^[t] z, ⟨z, hzu, rfl⟩, hftv⟩

/-- Every map satisfying `Dynamics.HasGluingOrbit` on a pseudometric space is topologically
transitive. -/
theorem HasGluingOrbit.isTopologicallyTransitive {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : HasGluingOrbit f) : IsTopologicallyTransitive f := by
  rw [isTopologicallyTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨n, _, hn⟩ := hf.exists_pos_hitting hU hUne hV hVne
  exact ⟨n, hn⟩

/-- On a compact metric space, every topologically transitive self-homeomorphism `f : X ≃ₜ X` with
`Dynamics.HasTwoSidedShadowing` satisfies `Dynamics.HasGluingOrbit`. -/
theorem HasTwoSidedShadowing.hasGluingOrbit {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (htrans : IsTopologicallyTransitive (⇑f)) (hshad : HasTwoSidedShadowing f) :
    HasGluingOrbit (⇑f) := by
  by_cases hsub : Subsingleton X
  · intro ε hε
    refine ⟨1, zero_lt_one, fun C ↦ ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, le_rfl⟩, (C 0).1, fun j l _ ↦ ?_⟩⟩
    have heq := Subsingleton.elim
      ((⇑f)^[gluingStartTime (fun i ↦ (C i).2) (fun _ ↦ 1) j + l] (C 0).1) ((⇑f)^[l] (C j).1)
    rw [heq, dist_self]; exact hε.le
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  rw [hasGluingOrbit_iff_finite f.continuous]
  intro ε hε
  classical
  obtain ⟨δ, hδ_pos, hδ_shad⟩ := hasTwoSidedShadowing_iff.mp hshad (ε / 2) (half_pos hε)
  obtain ⟨η₀, hη₀_pos, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ / 2) (half_pos hδ_pos)
  let η := min (η₀ / 2) (δ / 4)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by positivity)
  have h2η_η₀ : 2 * η ≤ η₀ := by have : η ≤ η₀ / 2 := min_le_left _ _; linarith
  have h2η_δ : 2 * η ≤ δ / 2 := by have : η ≤ δ / 4 := min_le_right _ _; linarith
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover (fun p : X ↦ Metric.ball p η)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hη_pos⟩)
  have hcov : ∀ x : X, ∃ p ∈ F, dist x p < η := fun x ↦ by
    have hx := hF_cov (mem_univ x)
    simp only [mem_iUnion, Metric.mem_ball] at hx
    obtain ⟨p, hpF, hxp⟩ := hx
    exact ⟨p, hpF, hxp⟩
  have hhit_pos := isTopologicallyTransitive_iff_exists_pos.mp htrans
  have hbridge_ex : ∀ (p q : F), ∃ tw : ℕ × X,
      1 ≤ tw.1 ∧ dist tw.2 p.val < η ∧ dist ((⇑f)^[tw.1] tw.2) q.val < η := fun p q ↦ by
    obtain ⟨τ, hτ_pos, _, ⟨w, hw, rfl⟩, hfw⟩ := hhit_pos (Metric.ball p.val η) (Metric.ball q.val η)
      Metric.isOpen_ball ⟨p.val, Metric.mem_ball_self hη_pos⟩
      Metric.isOpen_ball ⟨q.val, Metric.mem_ball_self hη_pos⟩
    exact ⟨(τ, w), hτ_pos, Metric.mem_ball.mp hw, Metric.mem_ball.mp hfw⟩
  choose bridgePair hbridge_ge1 hbridge_start hbridge_end using hbridge_ex
  let bridgeTime : F → F → ℕ := fun p q ↦ (bridgePair p q).1
  let bridgePt : F → F → X := fun p q ↦ (bridgePair p q).2
  let M : ℕ := max 1 ((Finset.univ : Finset (F × F)).sup fun pq ↦ bridgeTime pq.1 pq.2)
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbridge_le_M : ∀ p q : F, bridgeTime p q ≤ M := fun p q ↦
    (Finset.le_sup (f := fun pq : F × F ↦ bridgeTime pq.1 pq.2) (Finset.mem_univ (p, q))).trans
      (le_max_right _ _)
  have hbuild : ∀ (k : ℕ) (hk : 1 ≤ k) (C : Fin k → X × ℕ),
      ∃ (t : Fin k → ℕ), (∀ j : Fin k, 1 ≤ t j ∧ t j ≤ M) ∧
        ∃ ξ_nat : ℕ → X, ξ_nat 0 = (C ⟨0, hk⟩).1 ∧
          (∀ n : ℕ, dist (f (ξ_nat n)) (ξ_nat (n + 1)) < δ) ∧
          (∀ (j : Fin k), ∀ l ≤ (C j).2,
            ξ_nat (finGluingStartTime (fun i ↦ (C i).2) t j + l) = (⇑f)^[l] (C j).1) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ C
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · refine ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, le_max_left _ _⟩, fun n ↦ (⇑f)^[n] (C 0).1,
          rfl, fun n ↦ ?_, fun j l _ ↦ ?_⟩
        · dsimp only
          rw [Function.iterate_succ_apply', dist_self]; exact hδ_pos
        · have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [hj0]
          dsimp only
          rw [finGluingStartTime_zero Nat.zero_lt_one, zero_add]
          rfl
      · let Cinit : Fin k → X × ℕ := fun i ↦ C i.castSucc
        obtain ⟨tinit, htinit, ξinit, hξ0, hξjump, hξval⟩ := ih hk_pos Cinit
        let lastInit : Fin k := ⟨k - 1, by omega⟩
        let E : ℕ := finGluingStartTime (fun i ↦ (Cinit i).2) tinit lastInit + (Cinit lastInit).2
        let u := ξinit E
        let v := (C (Fin.last k)).1
        obtain ⟨p₀, hp₀F, hup₀⟩ := hcov u
        obtain ⟨q₀, hq₀F, hvq₀⟩ := hcov v
        let p : F := ⟨p₀, hp₀F⟩; let q : F := ⟨q₀, hq₀F⟩
        let τ := bridgeTime p q; let w := bridgePt p q
        have hτ1 : 1 ≤ τ := hbridge_ge1 p q
        have hτM : τ ≤ M := hbridge_le_M p q
        let t : Fin (k + 1) → ℕ := fun j ↦
          if hj : j.val < k - 1 then tinit ⟨j.val, by omega⟩ else τ
        have ht_bounds : ∀ j : Fin (k + 1), 1 ≤ t j ∧ t j ≤ M := fun j ↦ by
          dsimp only [t]; split_ifs with hj
          · exact htinit ⟨j.val, by omega⟩
          · exact ⟨hτ1, hτM⟩
        have hs_cast : ∀ j : Fin k, finGluingStartTime (fun i ↦ (C i).2) t j.castSucc =
            finGluingStartTime (fun i ↦ (Cinit i).2) tinit j := by
          intro j
          dsimp only [finGluingStartTime]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : i.val < j.val := i.isLt
          have hi_lt : i.val < k - 1 := by have := j.isLt; omega
          have ht_i : t ⟨i.val, by omega⟩ = tinit ⟨i.val, by omega⟩ := dite_eq_left hi_lt
          simp only [Cinit, Fin.castSucc_mk, ht_i]
        have hs_last : finGluingStartTime (fun i ↦ (C i).2) t (Fin.last k) = E + τ := by
          have hsucc := finGluingStartTime_succ (fun i ↦ (C i).2) t (j := k - 1) (by omega)
          have hlast_eq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
            Fin.ext (by simp; omega)
          have hcast_last : (⟨k - 1, by omega⟩ : Fin (k + 1)) = lastInit.castSucc := Fin.ext rfl
          have ht_last : t ⟨k - 1, by omega⟩ = τ := dite_eq_right (by simp)
          rw [hlast_eq, hcast_last, hs_cast lastInit] at hsucc
          have ht_last' : t lastInit.castSucc = τ := ht_last
          rw [ht_last'] at hsucc
          dsimp only [E, Cinit, lastInit] at hsucc ⊢; omega
        let ξnat : ℕ → X := fun n ↦
          if n ≤ E then ξinit n else if n < E + τ then (⇑f)^[n - E] w else (⇑f)^[n - (E + τ)] v
        refine ⟨t, ht_bounds, ξnat, ?_, ?_, ?_⟩
        · dsimp only [ξnat]; rw [ite_eq_left (Nat.zero_le E), hξ0]; rfl
        · intro n
          rcases lt_trichotomy n E with hnE | rfl | hnE
          · have h1 : ξnat n = ξinit n := ite_eq_left hnE.le
            have h2 : ξnat (n + 1) = ξinit (n + 1) := ite_eq_left (Nat.succ_le_of_lt hnE)
            rw [h1, h2]; exact hξjump n
          · have h1 : ξnat E = u := ite_eq_left le_rfl
            have h2 : ξnat (E + 1) =
                if E + 1 < E + τ then (⇑f)^[E + 1 - E] w else (⇑f)^[E + 1 - (E + τ)] v :=
              ite_eq_right (by omega)
            rw [h1, h2]
            have hfuw : dist (f u) (f w) < δ / 2 := huc (by
              have hwp := hbridge_start p q
              linarith [dist_triangle u p.val w, dist_comm p.val w])
            split_ifs with hlt
            · rw [Nat.add_sub_cancel_left, Function.iterate_one]
              exact hfuw.trans (half_lt_self hδ_pos)
            · have hτ_eq : τ = 1 := by omega
              have hsub0 : E + 1 - (E + τ) = 0 := by omega
              rw [hsub0, Function.iterate_zero, id_eq]
              have hfwq : dist ((⇑f)^[τ] w) q.val < η := hbridge_end p q
              rw [hτ_eq, Function.iterate_one] at hfwq
              linarith [dist_triangle (f u) (f w) v, dist_triangle (f w) q.val v, dist_comm q.val v]
          · have h1 : ξnat n = if n < E + τ then (⇑f)^[n - E] w else (⇑f)^[n - (E + τ)] v :=
              ite_eq_right (by omega)
            have h2 : ξnat (n + 1) =
                if n + 1 < E + τ then (⇑f)^[n + 1 - E] w else (⇑f)^[n + 1 - (E + τ)] v :=
              ite_eq_right (by omega)
            rw [h1, h2]
            by_cases hn_lt : n < E + τ
            · rw [ite_eq_left hn_lt]
              by_cases hn1_lt : n + 1 < E + τ
              · rw [ite_eq_left hn1_lt]
                have hstep : n + 1 - E = (n - E) + 1 := by omega
                rw [hstep, Function.iterate_succ_apply', dist_self]; exact hδ_pos
              · rw [ite_eq_right hn1_lt]
                have hsub0 : n + 1 - (E + τ) = 0 := by omega
                have hsubτ : (n - E) + 1 = τ := by omega
                have hf_iter : f ((⇑f)^[n - E] w) = (⇑f)^[τ] w := by
                  rw [← hsubτ, Function.iterate_succ_apply']
                rw [hsub0, Function.iterate_zero, id_eq, hf_iter]
                have hfwq := hbridge_end p q
                linarith [dist_triangle ((⇑f)^[τ] w) q.val v, dist_comm q.val v]
            · rw [ite_eq_right hn_lt, ite_eq_right (by omega)]
              have hstep : n + 1 - (E + τ) = (n - (E + τ)) + 1 := by omega
              rw [hstep, Function.iterate_succ_apply', dist_self]; exact hδ_pos
        · intro j l
          refine Fin.lastCases ?_ ?_ j
          · intro _
            rw [hs_last]
            have h1 : ξnat (E + τ + l) =
                if E + τ + l < E + τ then (⇑f)^[E + τ + l - E] w
                else (⇑f)^[E + τ + l - (E + τ)] v := ite_eq_right (by omega)
            rw [h1, ite_eq_right (by omega), Nat.add_sub_cancel_left]
          · intro j₀ hl
            rw [hs_cast j₀]
            have hs_mono : ∀ d : ℕ, ∀ b : ℕ, (hb : b < k) → b + d = k - 1 →
                finGluingStartTime (fun i ↦ (Cinit i).2) tinit ⟨b, hb⟩ +
                  (Cinit ⟨b, hb⟩).2 ≤ E := by
              intro d
              induction d with
              | zero =>
                intro b hb hbd
                have hb_eq : (⟨b, hb⟩ : Fin k) = lastInit := Fin.ext (by omega)
                rw [hb_eq]
              | succ d ihd =>
                intro b hb hbd
                have hb1 : b + 1 < k := by omega
                have hnext := ihd (b + 1) hb1 (by omega)
                have hs_b1 := finGluingStartTime_succ (fun i ↦ (Cinit i).2) tinit hb1
                omega
            have hle_E : finGluingStartTime (fun i ↦ (Cinit i).2) tinit j₀ + l ≤ E :=
              (Nat.add_le_add_left hl _).trans (hs_mono (k - 1 - j₀.val) j₀.val j₀.isLt (by omega))
            have h1 : ξnat (finGluingStartTime (fun i ↦ (Cinit i).2) tinit j₀ + l) =
                ξinit (finGluingStartTime (fun i ↦ (Cinit i).2) tinit j₀ + l) :=
              ite_eq_left hle_E
            rw [h1]; exact hξval j₀ l hl
  refine ⟨M, hM_pos, fun k hk C ↦ ?_⟩
  obtain ⟨t, ht, ξnat, _, hξjump, hξval⟩ := hbuild k hk C
  let ξ : ℤ → X := fun n ↦ if 0 ≤ n then ξnat n.toNat else (f ^ n) (ξnat 0)
  have hξ_po : IsTwoSidedPseudoOrbit f δ ξ := by
    rw [isTwoSidedPseudoOrbit_iff]
    refine ⟨hδ_pos, fun n ↦ ?_⟩
    by_cases hn0 : 0 ≤ n
    · have h1 : ξ n = ξnat n.toNat := ite_eq_left hn0
      have h2 : ξ (n + 1) = ξnat (n.toNat + 1) := by
        have htoNat : (n + 1).toNat = n.toNat + 1 := by omega
        simpa only [ξ, htoNat] using ite_eq_left (by omega : 0 ≤ n + 1)
      rw [h1, h2]; exact hξjump n.toNat
    · by_cases hn1 : 0 ≤ n + 1
      · have hn_eq : n = -1 := by omega
        subst hn_eq
        have h1 : ξ (-1) = (f ^ (-1 : ℤ)) (ξnat 0) := ite_eq_right (by omega)
        have h2 : ξ (-1 + 1) = ξnat 0 := by
          simpa only [ξ, neg_add_cancel, Int.toNat_zero] using ite_eq_left (le_refl (0 : ℤ))
        rw [h1, h2, ← homeomorph_symm_zpow_apply, zpow_one, f.apply_symm_apply, dist_self]
        exact hδ_pos
      · have h1 : ξ n = (f ^ n) (ξnat 0) := ite_eq_right hn0
        have h2 : ξ (n + 1) = (f ^ (n + 1)) (ξnat 0) := ite_eq_right hn1
        have hf_step : f ((f ^ n) (ξnat 0)) = (f ^ (n + 1)) (ξnat 0) := by
          rw [add_comm n 1, homeomorph_zpow_add_apply, zpow_one]
        rw [h1, h2, hf_step, dist_self]; exact hδ_pos
  obtain ⟨z, hz_shad⟩ := hδ_shad ξ hξ_po
  have hz := (twoSidedShadows_iff.mp hz_shad).2
  refine ⟨t, ht, z, fun j l hl ↦ ?_⟩
  let N := finGluingStartTime (fun i ↦ (C i).2) t j + l
  have hN := hz (N : ℤ)
  rw [homeomorph_zpow_natCast_eq_iterate] at hN
  have hξN : ξ (N : ℤ) = (⇑f)^[l] (C j).1 := by
    have h1 : ξ (N : ℤ) = ξnat N := by
      simpa only [ξ, Int.toNat_natCast] using ite_eq_left (Nat.cast_nonneg N)
    rw [h1]; exact hξval j l hl
  rw [hξN] at hN
  exact hN.le.trans (half_le_self hε.le)

end GluingOrbitCompactAndBridges

section SinglePeriodicOrbit

/-- A map `f : X → X` is a single periodic orbit if there exist `x : X` and `p ≥ 1` with
`f^[p] x = x` and `Set.univ = {y | ∃ k < p, f^[k] x = y}`. -/
def IsSinglePeriodicOrbit {X : Type*} (f : X → X) : Prop :=
  ∃ x : X, ∃ p ≥ 1, f^[p] x = x ∧ (Set.univ : Set X) = {y : X | ∃ k < p, f^[k] x = y}

/-- Definitional unfolding of `Dynamics.IsSinglePeriodicOrbit`. -/
lemma isSinglePeriodicOrbit_def {X : Type*} (f : X → X) :
    IsSinglePeriodicOrbit f =
      (∃ x : X, ∃ p ≥ 1, f^[p] x = x ∧ (Set.univ : Set X) = {y : X | ∃ k < p, f^[k] x = y}) := rfl

/-- Characterization of `Dynamics.IsSinglePeriodicOrbit`. -/
@[simp, grind =]
lemma isSinglePeriodicOrbit_iff {X : Type*} {f : X → X} :
    IsSinglePeriodicOrbit f ↔
      ∃ x : X, ∃ p ≥ 1, f^[p] x = x ∧ (Set.univ : Set X) = {y : X | ∃ k < p, f^[k] x = y} :=
  Iff.rfl

/-- Every space admitting a single periodic orbit is finite. -/
theorem IsSinglePeriodicOrbit.finite {X : Type*} {f : X → X} (h : IsSinglePeriodicOrbit f) :
    Finite X := by
  obtain ⟨x, p, _, _, huniv⟩ := h
  have heq : {y : X | ∃ k < p, f^[k] x = y} = (fun k : ℕ ↦ f^[k] x) '' {k : ℕ | k < p} := by
    ext y; simp
  exact Set.finite_univ_iff.mp (huniv ▸ heq ▸ (Set.finite_lt_nat p).image _)

/-- On any pseudometric space, every single periodic orbit is uniformly rigid. -/
theorem IsSinglePeriodicOrbit.isUniformlyRigid {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (h : IsSinglePeriodicOrbit f) : IsUniformlyRigid f := by
  obtain ⟨x, p, hp, hfp, huniv⟩ := h
  refine isUniformlyRigid_of_iterate_eq_id hp fun y ↦ ?_
  obtain ⟨k, _, rfl⟩ : y ∈ {z : X | ∃ k < p, f^[k] x = z} := huniv ▸ mem_univ y
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfp]

private lemma iterate_mul_eq_of_fixed {X : Type*} {f : X → X} {x : X} {g : ℕ}
    (hfg : f^[g] x = x) (q : ℕ) : f^[g * q] x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hfg]

/-- On any metric space `X`, if `f : X → X` satisfies `Dynamics.HasGluingOrbit`, then either `X`
is a perfect space (`PerfectSpace X`) or `f` is a single periodic orbit
(`Dynamics.IsSinglePeriodicOrbit f`). -/
theorem HasGluingOrbit.perfectSpace_or_isSinglePeriodicOrbit {X : Type*} [MetricSpace X]
    {f : X → X} (hf : HasGluingOrbit f) : PerfectSpace X ∨ IsSinglePeriodicOrbit f := by
  classical
  by_cases hperf : PerfectSpace X
  · exact Or.inl hperf
  right
  rw [perfectSpace_def, preperfect_iff_nhds] at hperf
  push Not at hperf
  obtain ⟨x, -, U, hU, hisoU⟩ := hperf
  obtain ⟨ε, hε_pos, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have hiso : ∀ y : X, dist y x < ε → y = x := fun y hy ↦
    hisoU y ⟨hballU (Metric.mem_ball.mpr hy), mem_univ y⟩
  obtain ⟨_, _, hpair₁⟩ := hf.trace_pair (half_pos hε_pos)
  obtain ⟨g, hg1, _, z, hz0, hzg⟩ := hpair₁ x 0 x 0
  have hzx : z = x := hiso z (by
    simpa only [Function.iterate_zero, id_eq] using (hz0 0 le_rfl).trans_lt (half_lt_self hε_pos))
  have hfgx : f^[g] x = x := hiso (f^[g] x) (by
    simpa only [zero_add, add_zero, Function.iterate_zero, id_eq, hzx] using
      (hzg 0 le_rfl).trans_lt (half_lt_self hε_pos))
  refine ⟨x, g, hg1, hfgx, Subset.antisymm (fun y _ ↦ ?_) (subset_univ _)⟩
  by_contra hy
  simp only [Set.mem_ofPred_eq, not_exists, not_and] at hy
  let S : Finset ℝ := insert ε ((Finset.univ : Finset (Fin g)).image fun k ↦ dist (f^[k.val] x) y)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hS_pos : 0 < S.min' hS_ne := (S.lt_min'_iff hS_ne).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hε_pos
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr'
      exact dist_pos.mpr (hy k.val k.isLt)
  let δ := S.min' hS_ne / 2
  have hδ_lt_min : δ < S.min' hS_ne := half_lt_self hS_pos
  have hδ_lt_ε : δ < ε := hδ_lt_min.trans_le (Finset.min'_le S ε (Finset.mem_insert_self ε _))
  obtain ⟨_, _, hpair₂⟩ := hf.trace_pair (half_pos hS_pos)
  obtain ⟨g', _, _, z', hz'0, hz'g'⟩ := hpair₂ x 0 y 0
  have hz'x : z' = x := hiso z' (by
    simpa only [Function.iterate_zero, id_eq] using (hz'0 0 le_rfl).trans_lt hδ_lt_ε)
  have hdist_g' : dist (f^[g'] x) y ≤ δ := by
    simpa only [zero_add, add_zero, Function.iterate_zero, id_eq, hz'x] using hz'g' 0 le_rfl
  let k := g' % g
  have hk_lt : k < g := Nat.mod_lt g' hg1
  have hdiv : g' = k + g * (g' / g) := by dsimp only [k]; linarith [Nat.div_add_mod g' g]
  rw [hdiv, Function.iterate_add_apply, iterate_mul_eq_of_fixed hfgx] at hdist_g'
  have hmin_le : S.min' hS_ne ≤ dist (f^[k] x) y := Finset.min'_le S _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, rfl⟩))
  linarith

end SinglePeriodicOrbit

end Dynamics

/-! ### 4. Induced hyperspace homeomorphism on `NonemptyCompacts` -/

namespace Homeomorph

open TopologicalSpace

/-- The Vietoris hyperspace homeomorphism `2^f : NonemptyCompacts X ≃ₜ NonemptyCompacts Y` induced
by a homeomorphism `f : X ≃ₜ Y`, sending each nonempty compact set `K` to `f '' K`. -/
def nonemptyCompactsMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) :
    NonemptyCompacts X ≃ₜ NonemptyCompacts Y where
  toFun := NonemptyCompacts.map f f.continuous
  invFun := NonemptyCompacts.map f.symm f.symm.continuous
  left_inv K := by
    rw [← NonemptyCompacts.map_comp]
    convert NonemptyCompacts.map_id K; ext x; exact f.symm_apply_apply x
  right_inv K := by
    rw [← NonemptyCompacts.map_comp]
    convert NonemptyCompacts.map_id K; ext y; exact f.apply_symm_apply y
  continuous_toFun := f.continuous.nonemptyCompacts_map
  continuous_invFun := f.symm.continuous.nonemptyCompacts_map

/-- Action of `Homeomorph.nonemptyCompactsMap` as `NonemptyCompacts.map`. -/
lemma nonemptyCompactsMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (K : NonemptyCompacts X) :
    f.nonemptyCompactsMap K = K.map f f.continuous := rfl

/-- Underlying set of `f.nonemptyCompactsMap K` is the direct image `f '' K`. -/
@[simp, norm_cast]
theorem coe_nonemptyCompactsMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (K : NonemptyCompacts X) :
    ((f.nonemptyCompactsMap K : NonemptyCompacts Y) : Set Y) = f '' (K : Set X) := rfl

/-- Membership characterization for `f.nonemptyCompactsMap K`. -/
@[simp, grind =]
theorem mem_nonemptyCompactsMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ Y} {K : NonemptyCompacts X} {y : Y} :
    y ∈ f.nonemptyCompactsMap K ↔ ∃ x ∈ K, f x = y := Iff.rfl

/-- Inverse-evaluation membership characterization `y ∈ f.nonemptyCompactsMap K ↔ f.symm y ∈ K`. -/
theorem mem_nonemptyCompactsMap_iff_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ Y} {K : NonemptyCompacts X} {y : Y} :
    y ∈ f.nonemptyCompactsMap K ↔ f.symm y ∈ K := by
  rw [mem_nonemptyCompactsMap_iff]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ hfx ▸ (f.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨f.symm y, hy, f.apply_symm_apply y⟩⟩

/-- Identity homeomorphism induces the identity on `NonemptyCompacts`. -/
@[simp]
theorem nonemptyCompactsMap_refl (X : Type*) [TopologicalSpace X] :
    (Homeomorph.refl X).nonemptyCompactsMap = Homeomorph.refl (NonemptyCompacts X) := by
  ext K x; simp

/-- Inversion commutes with `Homeomorph.nonemptyCompactsMap`. -/
@[simp]
theorem nonemptyCompactsMap_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) : f.symm.nonemptyCompactsMap = f.nonemptyCompactsMap.symm := rfl

/-- Composition of homeomorphisms maps covariantly under `Homeomorph.nonemptyCompactsMap`. -/
@[simp]
theorem nonemptyCompactsMap_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X ≃ₜ Y) (g : Y ≃ₜ Z) :
    (f.trans g).nonemptyCompactsMap = f.nonemptyCompactsMap.trans g.nonemptyCompactsMap := by
  ext K z; simp

/-- `Homeomorph.nonemptyCompactsMap` maps singletons `{x}` to `{f x}`. -/
@[simp]
theorem nonemptyCompactsMap_singleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (x : X) : f.nonemptyCompactsMap {x} = {f x} :=
  NonemptyCompacts.map_singleton f.continuous x

/-- Underlying set of the `n`-th iterate `(f.nonemptyCompactsMap)^[n] K` equals `(⇑f)^[n] '' K`. -/
@[simp]
theorem coe_nonemptyCompactsMap_iterate {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ)
    (K : NonemptyCompacts X) :
    (((f.nonemptyCompactsMap)^[n] K : NonemptyCompacts X) : Set X) = (⇑f)^[n] '' (K : Set X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_nonemptyCompactsMap_apply, ih, Function.iterate_succ',
      Set.image_comp]

/-- Iterates of `f.nonemptyCompactsMap` act on singletons by `(f.nonemptyCompactsMap)^[n] {x} =
{(⇑f)^[n] x}`. -/
@[simp]
theorem nonemptyCompactsMap_iterate_singleton {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℕ) (x : X) : (f.nonemptyCompactsMap)^[n] {x} = {(⇑f)^[n] x} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      nonemptyCompactsMap_singleton]

end Homeomorph

/-! ### 5. Concrete nontrivial positive and negative witnesses -/

namespace Dynamics

open Set

/-- Discrete `0`–`1` metric on `ZMod N`, compatible with `ZMod.instTopologicalSpace`. -/
@[instance_reducible]
def zmodDiscreteMetricSpace (N : ℕ) : MetricSpace (ZMod N) :=
  MetricSpace.ofDistTopology (fun a b : ZMod N ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by
      by_cases h : a = b
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])
    (fun a b c ↦ by
      by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;> simp_all)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by by_contra hne; rw [ite_eq_right hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)

private lemma add_one_zmod_iterate (N : ℕ) (k : ℕ) (x : ZMod N) :
    (fun y : ZMod N ↦ y + 1)^[k] x = x + (k : ZMod N) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one, add_assoc]

/-- The cyclic shift `x ↦ x + 1` on `ZMod 3` is a single periodic orbit of period `3`. -/
theorem isSinglePeriodicOrbit_add_one_zmod_three :
    IsSinglePeriodicOrbit (fun x : ZMod 3 ↦ x + 1) := by
  refine ⟨0, 3, by omega, ?_, Subset.antisymm (fun y _ ↦ ?_) (subset_univ _)⟩
  · rw [add_one_zmod_iterate]; decide
  · refine ⟨ZMod.val y, ZMod.val_lt y, ?_⟩
    rw [add_one_zmod_iterate, zero_add, ZMod.natCast_zmod_val]

/-- On `ZMod 3` equipped with `Dynamics.zmodDiscreteMetricSpace 3`, the cyclic shift `x ↦ x + 1`
satisfies `Dynamics.HasGluingOrbit` (with gap bound `M = 3`). -/
theorem hasGluingOrbit_add_one_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    HasGluingOrbit (fun x : ZMod 3 ↦ x + 1) :=
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  fun ε hε ↦ by
    let f : ZMod 3 → ZMod 3 := fun x ↦ x + 1
    have hreach : ∀ a b : ZMod 3, ∃ t : ℕ, 1 ≤ t ∧ t ≤ 3 ∧ f^[t] a = b := by
      intro a b
      let d := ZMod.val (b - a)
      by_cases hd0 : d = 0
      · refine ⟨3, by omega, le_rfl, ?_⟩
        have hba : b - a = 0 := by
          have := ZMod.natCast_zmod_val (b - a); simpa [d, hd0] using this.symm
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [add_one_zmod_iterate, h3, add_zero, (sub_eq_zero.mp hba).symm]
      · have hd_lt : d < 3 := ZMod.val_lt (b - a)
        refine ⟨d, by omega, by omega, ?_⟩
        rw [add_one_zmod_iterate]; dsimp only [d]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
    refine ⟨3, by omega, fun C ↦ ?_⟩
    choose t ht1 ht3 ht_eq using fun j : ℕ ↦ hreach (f^[(C j).2] (C j).1) (C (j + 1)).1
    refine ⟨t, fun j ↦ ⟨ht1 j, ht3 j⟩, (C 0).1, ?_⟩
    have hhit : ∀ j : ℕ, f^[gluingStartTime (fun i ↦ (C i).2) t j] (C 0).1 = (C j).1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [gluingStartTime_succ, ← add_assoc, add_comm _ (t j), Function.iterate_add_apply,
          add_comm (gluingStartTime _ t j), Function.iterate_add_apply, ih, ht_eq j]
    intro j l _
    rw [add_comm _ l, Function.iterate_add_apply, hhit j, dist_self]; exact hε.le

/-- On `ZMod 3` equipped with `Dynamics.zmodDiscreteMetricSpace 3`, the cyclic shift `x ↦ x + 1`
is not sensitive. -/
theorem not_isSensitive_add_one_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    ¬ IsSensitive (fun x : ZMod 3 ↦ x + 1) :=
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  fun ⟨ε, hε_pos, hsens⟩ ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set (ZMod 3))) 0 rfl
    obtain ⟨y, hyδ, _, hfn⟩ := hsens 0 δ hδ_pos
    have hy0 : y = 0 := mem_singleton_iff.mp (hball (Metric.mem_ball.mpr hyδ))
    subst hy0; rw [dist_self] at hfn; exact (hε_pos.trans hfn).false

/-- Concrete nontrivial ground witness on `ZMod 3`: under `Dynamics.zmodDiscreteMetricSpace 3`, the
cyclic shift `x ↦ x + 1` satisfies `HasGluingOrbit`, `IsSinglePeriodicOrbit`, and `¬ IsSensitive`.
-/
theorem exists_nontrivial_hasGluingOrbit_and_isSinglePeriodicOrbit :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    Nontrivial (ZMod 3) ∧ HasGluingOrbit (fun x : ZMod 3 ↦ x + 1) ∧
      IsSinglePeriodicOrbit (fun x : ZMod 3 ↦ x + 1) ∧
      ¬ IsSensitive (fun x : ZMod 3 ↦ x + 1) :=
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  ⟨inferInstance, hasGluingOrbit_add_one_zmod_three,
    isSinglePeriodicOrbit_add_one_zmod_three, not_isSensitive_add_one_zmod_three⟩

/-- On any nontrivial metric space `X`, the identity map `id : X → X` does not satisfy
`Dynamics.HasGluingOrbit`. -/
theorem not_hasGluingOrbit_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasGluingOrbit (id : X → X) := by
  intro hf
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hd : 0 < dist x₀ x₁ := dist_pos.mpr hne
  obtain ⟨_, _, hpair⟩ := hf.trace_pair (show 0 < dist x₀ x₁ / 3 by positivity)
  obtain ⟨_, _, _, z, hz0, hzt⟩ := hpair x₀ 0 x₁ 0
  have h0 := hz0 0 le_rfl; have h1 := hzt 0 le_rfl
  simp only [Function.iterate_id, id_eq] at h0 h1
  linarith [dist_triangle_left x₀ x₁ z]

/-- Concrete nontrivial ground negative witness on `Bool`: under `Dynamics.boolDiscreteMetricSpace`,
`id : Bool → Bool` fails `Dynamics.HasGluingOrbit`. -/
theorem not_hasGluingOrbit_id_bool :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    ¬ HasGluingOrbit (id : Bool → Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  not_hasGluingOrbit_id

end Dynamics
