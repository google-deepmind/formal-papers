module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Symmetry Orbits, Multi-Soliton Configurations, and Tubular Orbital Stability

Solitary waves and multi-soliton trains in dispersive and Hamiltonian evolution equations are
typically stable only up to continuous symmetries (such as spatial translations, gauge phase
rotations, Lorentz boosts, or scaling transformations) or modulated superpositions of
well-separated solitary-wave profiles. This module develops the metric, algebraic, and topological
foundations of set-orbital and single-orbit stability for continuous real flows on pseudometric
spaces under standard Lean axioms.

## Main definitions

- `PaperLib.MulAction.multiSolitonSum`, `PaperLib.MulAction.multiSolitonSet`: finite modulated
  multi-soliton superpositions and configuration sets under distributive scalar actions.
- `PaperLib.Metric.IsSeparatedConfig`, `PaperLib.Metric.separatedConfigSet`: pairwise
  `L`-separated parameter configurations in a pseudometric space.
- `PaperLib.Flow.IsSetOrbitallyStable`, `PaperLib.Flow.IsTwoSidedSetOrbitallyStable`: forward and
  two-sided set-orbital stability predicates for `Flow ℝ X`.
- `PaperLib.Flow.IsOrbitallyStableAt`, `PaperLib.Flow.IsTwoSidedOrbitallyStableAt`: forward and
  two-sided single-orbit stability predicates relative to a symmetry action.
- `PaperLib.Flow.expDilationFlow`: the hyperbolic exponential dilation flow on `ℝ`.

## Main results

- `PaperLib.MulAction.smul_multiSolitonSum`: diagonal equivariance of finite multi-soliton
  superpositions, together with zero, additivity, and single-soliton collapse.
- `PaperLib.Metric.isSeparatedConfig_natCast_mul`,
  `PaperLib.Metric.separatedConfigSet_fin_real_nonempty`,
  `PaperLib.Metric.not_isSeparatedConfig_const`: arithmetic-progression separation witnesses and
  non-separation of constant configurations.
- `PaperLib.Metric.infDist_smul_orbit`, `PaperLib.Flow.isOrbitallyStableAt_iff_dist_lt`:
  isometric invariance of orbital infimal distances and reduction of forward orbital stability
  under equivariant isometric flows to perturbations of the base profile.
- `PaperLib.Metric.le_of_continuousOn_Icc_of_bootstrap`,
  `PaperLib.Metric.le_of_continuousOn_Ici_of_bootstrap`: connected-interval tubular continuity
  bootstrap principles on `[t₀, T]` and `[t₀, ∞)`.
- `PaperLib.Flow.infDist_le_of_tubular_lyapunov`,
  `PaperLib.Flow.isSetOrbitallyStable_of_tubular_lyapunov`,
  `PaperLib.Flow.isOrbitallyStableAt_of_tubular_lyapunov`: quantitative trajectory-local and
  Weinstein–Lyapunov tubular orbital stability criteria.
- `PaperLib.Flow.isTwoSidedSetOrbitallyStable_id`, `PaperLib.Flow.isSetOrbitallyStable_id`,
  `PaperLib.Flow.not_isOrbitallyStableAt_expDilationFlow_zero`,
  `PaperLib.Flow.exists_isOrbitallyStableAt_real`,
  `PaperLib.Flow.exists_not_isOrbitallyStableAt_real`: domain-authentic positive and negative
  orbital stability witnesses on `ℝ`.

## References

- M. J. Ablowitz, *Nonlinear Dispersive Waves*, Cambridge Univ. Press, 2011,
  DOI:10.1017/cbo9780511998324, ISBN 9780511998324.
- T. B. Benjamin, *The stability of solitary waves*, Proc. R. Soc. Lond. A **328** (1972),
  153–183, DOI:10.1098/rspa.1972.0074.
- J. L. Bona, P. E. Souganidis, and W. A. Strauss, *Stability and instability of solitary waves of
  Korteweg–de Vries type*, Proc. R. Soc. Lond. A **411** (1987), 395–412,
  DOI:10.1098/rspa.1987.0073.
- T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lect. Notes Math. 10, Amer. Math. Soc.,
  2003, DOI:10.1090/cln/010, ISBN 9780821833995.
- T. Cazenave and P.-L. Lions, *Orbital stability of standing waves for some nonlinear
  Schrödinger equations*, Comm. Math. Phys. **85** (1982), 549–561, DOI:10.1007/bf01403504.
- R. Côte, Y. Martel, and F. Merle, *Construction of multi-soliton solutions for the
  $L^2$-supercritical gKdV and NLS equations*, Rev. Mat. Iberoam. **27** (2011), 273–302,
  DOI:10.4171/rmi/636.
- M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), 160–197, DOI:10.1016/0022-1236(87)90044-9.
- G. Perelman, *Asymptotic stability of multi-soliton solutions for nonlinear Schrödinger
  equations*, Comm. Partial Differential Equations **29** (2004), 1051–1095,
  DOI:10.1081/pde-200033754.
- R. Temam, *Navier–Stokes Equations and Nonlinear Functional Analysis*, SIAM, 1995,
  DOI:10.1137/1.9781611970050, ISBN 9780898713404.
* Alexander Komech, Elena Kopylova, *On orbital stability of solitons for 2D Maxwell-Lorentz
  equations*, arXiv:2312.15294 (2023) (source licensed under CC BY 4.0).

## Tags

orbital stability, multi-soliton, symmetry orbit, tubular bootstrap, Lyapunov functional
-/

public section

open Set
open scoped BigOperators Pointwise

namespace PaperLib.MulAction

section MultiSoliton

variable {ι G E : Type*} [Fintype ι] [Monoid G] [AddCommMonoid E] [DistribMulAction G E]

/-- Given a finite profile family `Q : ι → E` and modulation parameters `γ : ι → G` acting
distributively on an additive commutative monoid `E`, the multi-soliton superposition is the finite
sum `∑ i, γ i • Q i`. -/
def multiSolitonSum (Q : ι → E) (γ : ι → G) : E :=
  ∑ i, γ i • Q i

/-- Definitional expansion of `PaperLib.MulAction.multiSolitonSum` as `∑ i, γ i • Q i`. -/
theorem multiSolitonSum_def (Q : ι → E) (γ : ι → G) :
    multiSolitonSum Q γ = ∑ i, γ i • Q i := by
  rfl

/-- The multi-soliton superposition of the zero profile family vanishes identically. -/
@[simp, grind =]
theorem multiSolitonSum_zero (γ : ι → G) :
    multiSolitonSum (0 : ι → E) γ = 0 := by
  simp [multiSolitonSum]

/-- Additivity of `PaperLib.MulAction.multiSolitonSum` in the profile family `Q`. -/
@[simp, grind =]
theorem multiSolitonSum_add (Q R : ι → E) (γ : ι → G) :
    multiSolitonSum (Q + R) γ = multiSolitonSum Q γ + multiSolitonSum R γ := by
  simp [multiSolitonSum, smul_add, Finset.sum_add_distrib]

/-- Over a singleton index type `ι`, `PaperLib.MulAction.multiSolitonSum` collapses to the single
modulated profile `γ default • Q default`. -/
@[simp, grind =]
theorem multiSolitonSum_unique [Unique ι] (Q : ι → E) (γ : ι → G) :
    multiSolitonSum Q γ = γ default • Q default := by
  simp [multiSolitonSum]

/-- Equivariance of `PaperLib.MulAction.multiSolitonSum` under the left diagonal action
`i ↦ h * γ i` of `h : G` on `ι → G`. -/
theorem smul_multiSolitonSum (h : G) (Q : ι → E) (γ : ι → G) :
    h • multiSolitonSum Q γ = multiSolitonSum Q (fun i ↦ h * γ i) := by
  simp [multiSolitonSum, Finset.smul_sum, mul_smul]

/-- Given a finite profile family `Q : ι → E` and a parameter set `Ω : Set (ι → G)`, the associated
multi-soliton configuration set is the image `multiSolitonSum Q '' Ω`. -/
def multiSolitonSet (Q : ι → E) (Ω : Set (ι → G)) : Set E :=
  multiSolitonSum Q '' Ω

/-- Definitional expansion of `PaperLib.MulAction.multiSolitonSet` as the image of `Ω` under
`PaperLib.MulAction.multiSolitonSum Q`. -/
theorem multiSolitonSet_def (Q : ι → E) (Ω : Set (ι → G)) :
    multiSolitonSet Q Ω = multiSolitonSum Q '' Ω := by
  rfl

/-- Membership characterization for `PaperLib.MulAction.multiSolitonSet`. -/
@[grind =]
theorem mem_multiSolitonSet_iff {Q : ι → E} {Ω : Set (ι → G)} {u : E} :
    u ∈ multiSolitonSet Q Ω ↔ ∃ γ ∈ Ω, multiSolitonSum Q γ = u := by
  exact Iff.rfl

/-- A nonempty parameter set `Ω` yields a nonempty multi-soliton configuration set
`PaperLib.MulAction.multiSolitonSet Q Ω`. -/
theorem multiSolitonSet_nonempty {Q : ι → E} {Ω : Set (ι → G)} (hΩ : Ω.Nonempty) :
    (multiSolitonSet Q Ω).Nonempty :=
  hΩ.image (multiSolitonSum Q)

end MultiSoliton

end PaperLib.MulAction

namespace PaperLib.Metric

section SeparatedConfig

variable {ι P : Type*} [PseudoMetricSpace P]

/-- A parameter configuration `z : ι → P` in a pseudometric space `P` is `L`-separated if every pair
of distinct indices `i ≠ j` satisfies `L ≤ dist (z i) (z j)`. -/
def IsSeparatedConfig (L : ℝ) (z : ι → P) : Prop :=
  ∀ i j, i ≠ j → L ≤ dist (z i) (z j)

/-- Definitional expansion of `PaperLib.Metric.IsSeparatedConfig`. -/
theorem isSeparatedConfig_def (L : ℝ) (z : ι → P) :
    IsSeparatedConfig L z = ∀ i j, i ≠ j → L ≤ dist (z i) (z j) := by
  rfl

/-- Pairwise distance characterization of `PaperLib.Metric.IsSeparatedConfig`. -/
@[grind =]
theorem isSeparatedConfig_iff {L : ℝ} {z : ι → P} :
    IsSeparatedConfig L z ↔ ∀ i j, i ≠ j → L ≤ dist (z i) (z j) := by
  exact Iff.rfl

variable (ι P) in
/-- The set `{z : ι → P | PaperLib.Metric.IsSeparatedConfig L z}` of `L`-separated configurations
indexed by `ι` in a pseudometric space `P`. -/
def separatedConfigSet (L : ℝ) : Set (ι → P) :=
  {z : ι → P | IsSeparatedConfig L z}

/-- Definitional expansion of `PaperLib.Metric.separatedConfigSet`. -/
theorem separatedConfigSet_def (L : ℝ) :
    separatedConfigSet ι P L = {z : ι → P | IsSeparatedConfig L z} := by
  rfl

/-- Membership in `PaperLib.Metric.separatedConfigSet` is equivalent to
`PaperLib.Metric.IsSeparatedConfig`. -/
@[simp, grind =]
theorem mem_separatedConfigSet_iff {L : ℝ} {z : ι → P} :
    z ∈ separatedConfigSet ι P L ↔ IsSeparatedConfig L z := by
  exact Iff.rfl

/-- For every `N : ℕ` and separation threshold `L : ℝ`, the arithmetic progression
`k ↦ (k : ℝ) * max L 1` indexed by `Fin N` is `L`-separated in `ℝ`. -/
theorem isSeparatedConfig_natCast_mul (N : ℕ) (L : ℝ) :
    IsSeparatedConfig L (fun k : Fin N ↦ (k : ℝ) * max L 1) := by
  intro i j hij
  have hM_pos : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hM_pos]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hij_int : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
    have hdiff : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hij_int)
    exact_mod_cast hdiff
  calc
    L ≤ 1 * max L 1 := by rw [one_mul]; exact le_max_left L 1
    _ ≤ |(i : ℝ) - (j : ℝ)| * max L 1 := mul_le_mul_of_nonneg_right h1 hM_pos.le

/-- For every `N : ℕ` and `L : ℝ`, the set `PaperLib.Metric.separatedConfigSet (Fin N) ℝ L` of
`L`-separated `N`-center configurations on `ℝ` is nonempty. -/
theorem separatedConfigSet_fin_real_nonempty (N : ℕ) (L : ℝ) :
    (separatedConfigSet (Fin N) ℝ L).Nonempty :=
  ⟨fun k : Fin N ↦ (k : ℝ) * max L 1, isSeparatedConfig_natCast_mul N L⟩

/-- Over any nontrivial index type `ι` and positive threshold `L > 0`, a constant configuration
`fun _ ↦ x` in a pseudometric space `P` is not `L`-separated. -/
theorem not_isSeparatedConfig_const [Nontrivial ι] {L : ℝ} (hL : 0 < L) (x : P) :
    ¬ IsSeparatedConfig L (fun _ : ι ↦ x) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hle := h i j hij
  rw [dist_self] at hle
  exact hL.not_ge hle

/-- Domain-authentic positive separation witness on the nontrivial metric space `ℝ`: for every
`L : ℝ`, there exists an `L`-separated two-center configuration in `Fin 2 → ℝ`. -/
theorem exists_isSeparatedConfig_fin_two_real (L : ℝ) :
    ∃ z : Fin 2 → ℝ, IsSeparatedConfig L z :=
  separatedConfigSet_fin_real_nonempty 2 L

/-- Domain-authentic negative separation witness on the nontrivial metric space `ℝ`: for every
`L > 0`, there exists a two-center configuration in `Fin 2 → ℝ` that is not `L`-separated. -/
theorem exists_not_isSeparatedConfig_fin_two_real {L : ℝ} (hL : 0 < L) :
    ∃ z : Fin 2 → ℝ, ¬ IsSeparatedConfig L z :=
  ⟨fun _ ↦ 0, not_isSeparatedConfig_const hL (0 : ℝ)⟩

end SeparatedConfig

section OrbitalDistance

/-- Quantitative `1`-Lipschitz bound
`|_root_.Metric.infDist x S - _root_.Metric.infDist y S| ≤ dist x y` for the infimal distance to any
subset `S` of a pseudometric space `X`. -/
theorem abs_infDist_sub_infDist_le {X : Type*} [PseudoMetricSpace X] (x y : X) (S : Set X) :
    |_root_.Metric.infDist x S - _root_.Metric.infDist y S| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (_root_.Metric.lipschitz_infDist_pt S).dist_le_mul x y

section MonoidOrbit

variable {G X : Type*} [Monoid G] [_root_.MulAction G X] [PseudoMetricSpace X]

/-- Every point `g • q` on the symmetry orbit `_root_.MulAction.orbit G q` has zero infimal distance
to that orbit. -/
@[simp]
theorem infDist_smul_self_orbit (g : G) (q : X) :
    _root_.Metric.infDist (g • q) (_root_.MulAction.orbit G q) = 0 :=
  _root_.Metric.infDist_zero_of_mem (_root_.MulAction.mem_orbit q g)

/-- The base profile `q` has zero infimal distance to its own symmetry orbit
`_root_.MulAction.orbit G q`. -/
@[simp]
theorem infDist_self_orbit (q : X) :
    _root_.Metric.infDist q (_root_.MulAction.orbit G q) = 0 :=
  _root_.Metric.infDist_zero_of_mem (_root_.MulAction.mem_orbit_self q)

end MonoidOrbit

section IsometricOrbit

variable {G X : Type*} [Group G] [_root_.MulAction G X] [PseudoMetricSpace X] [IsIsometricSMul G X]

/-- If a group `G` acts by isometries on a pseudometric space `X`, the infimal distance to any
`G`-orbit `_root_.MulAction.orbit G q` is invariant under the action of `G`. -/
@[simp]
theorem infDist_smul_orbit (g : G) (x q : X) :
    _root_.Metric.infDist (g • x) (_root_.MulAction.orbit G q) =
      _root_.Metric.infDist x (_root_.MulAction.orbit G q) := by
  have h := _root_.Metric.infEDist_smul g x (_root_.MulAction.orbit G q)
  rw [_root_.MulAction.smul_orbit] at h
  exact congrArg ENNReal.toReal h

end IsometricOrbit

end OrbitalDistance

section Bootstrap

/-- Connected-interval continuity bootstrap on a compact interval `[t₀, T]` (`t₀ ≤ T`): if
`f : ℝ → ℝ` is continuous on `[t₀, T]`, starts at `f t₀ ≤ r₁` with `r₁ < r₂`, and satisfies the
gap implication `f t ≤ r₂ → f t ≤ r₁` at every `t ∈ [t₀, T]`, then `f t ≤ r₁` for all
`t ∈ [t₀, T]`. -/
theorem le_of_continuousOn_Icc_of_bootstrap {f : ℝ → ℝ} {t₀ T r₁ r₂ : ℝ} (ht : t₀ ≤ T)
    (hr : r₁ < r₂) (hcont : ContinuousOn f (Icc t₀ T)) (h0 : f t₀ ≤ r₁)
    (hboot : ∀ t ∈ Icc t₀ T, f t ≤ r₂ → f t ≤ r₁) : ∀ t ∈ Icc t₀ T, f t ≤ r₁ := by
  have h0_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.2 ht
  intro t htI
  by_contra! hgt
  have hgt₂ : r₂ < f t := by
    by_contra! hle
    exact hgt.not_ge (hboot t htI hle)
  have hmem : r₂ ∈ Icc (f t₀) (f t) := ⟨h0.trans hr.le, hgt₂.le⟩
  obtain ⟨s, hs, hfs⟩ := isPreconnected_Icc.intermediate_value h0_mem htI hcont hmem
  exact hr.not_ge (hfs ▸ hboot s hs hfs.le)

/-- Connected-interval continuity bootstrap on the half-line `[t₀, ∞)`: if `f : ℝ → ℝ` is
continuous on `Set.Ici t₀`, starts at `f t₀ ≤ r₁` with `r₁ < r₂`, and satisfies
`f t ≤ r₂ → f t ≤ r₁` for every `t ≥ t₀`, then `f t ≤ r₁` for all `t ≥ t₀`. -/
theorem le_of_continuousOn_Ici_of_bootstrap {f : ℝ → ℝ} {t₀ r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (hcont : ContinuousOn f (Ici t₀)) (h0 : f t₀ ≤ r₁)
    (hboot : ∀ t ≥ t₀, f t ≤ r₂ → f t ≤ r₁) : ∀ t ≥ t₀, f t ≤ r₁ := by
  intro t ht
  exact le_of_continuousOn_Icc_of_bootstrap ht hr (hcont.mono Icc_subset_Ici_self) h0
    (fun s hs ↦ hboot s hs.1) t ⟨ht, le_rfl⟩

end Bootstrap

end PaperLib.Metric

namespace PaperLib.Flow

section OrbitalStabilityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `S : Set X` of a pseudometric space `X` is forward set-orbitally stable under a
continuous real flow `φ : _root_.Flow ℝ X` if `S` is nonempty and for every `ε > 0` there exists
`δ > 0` such that `_root_.Metric.infDist u₀ S < δ` implies `_root_.Metric.infDist (φ t u₀) S < ε`
for all `t ≥ 0`. -/
def IsSetOrbitallyStable (φ : _root_.Flow ℝ X) (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
    _root_.Metric.infDist u₀ S < δ → ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) S < ε

/-- Definitional expansion of `PaperLib.Flow.IsSetOrbitallyStable`. -/
theorem isSetOrbitallyStable_def (φ : _root_.Flow ℝ X) (S : Set X) :
    IsSetOrbitallyStable φ S =
      (S.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ S < δ → ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) S < ε) := by
  rfl

/-- Logical characterization of `PaperLib.Flow.IsSetOrbitallyStable`. -/
@[grind =]
theorem isSetOrbitallyStable_iff {φ : _root_.Flow ℝ X} {S : Set X} :
    IsSetOrbitallyStable φ S ↔
      S.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ S < δ → ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) S < ε := by
  exact Iff.rfl

/-- A subset `S : Set X` is two-sided set-orbitally stable under `φ : _root_.Flow ℝ X` if `S` is
nonempty and for every `ε > 0` there exists `δ > 0` such that `_root_.Metric.infDist u₀ S < δ`
implies `_root_.Metric.infDist (φ t u₀) S < ε` for all `t : ℝ`. -/
def IsTwoSidedSetOrbitallyStable (φ : _root_.Flow ℝ X) (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
    _root_.Metric.infDist u₀ S < δ → ∀ t : ℝ, _root_.Metric.infDist (φ t u₀) S < ε

/-- Definitional expansion of `PaperLib.Flow.IsTwoSidedSetOrbitallyStable`. -/
theorem isTwoSidedSetOrbitallyStable_def (φ : _root_.Flow ℝ X) (S : Set X) :
    IsTwoSidedSetOrbitallyStable φ S =
      (S.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ S < δ → ∀ t : ℝ, _root_.Metric.infDist (φ t u₀) S < ε) := by
  rfl

/-- Logical characterization of `PaperLib.Flow.IsTwoSidedSetOrbitallyStable`. -/
@[grind =]
theorem isTwoSidedSetOrbitallyStable_iff {φ : _root_.Flow ℝ X} {S : Set X} :
    IsTwoSidedSetOrbitallyStable φ S ↔
      S.Nonempty ∧ ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ S < δ → ∀ t : ℝ, _root_.Metric.infDist (φ t u₀) S < ε := by
  exact Iff.rfl

/-- Two-sided set-orbital stability implies forward set-orbital stability. -/
theorem IsTwoSidedSetOrbitallyStable.isSetOrbitallyStable {φ : _root_.Flow ℝ X} {S : Set X}
    (h : IsTwoSidedSetOrbitallyStable φ S) : IsSetOrbitallyStable φ S :=
  ⟨h.1, fun ε hε ↦
    let ⟨δ, hδ, hstab⟩ := h.2 ε hε
    ⟨δ, hδ, fun u₀ hu₀ t _ ↦ hstab u₀ hu₀ t⟩⟩

/-- Given an action of `G` on a pseudometric space `X`, a profile `q : X` is forward orbitally
stable under `φ : _root_.Flow ℝ X` relative to `G` if for every `ε > 0` there exists `δ > 0` such
that `_root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ` implies
`_root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε` for all `t ≥ 0`. -/
def IsOrbitallyStableAt (G : Type*) [Monoid G] [_root_.MulAction G X] (φ : _root_.Flow ℝ X)
    (q : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
    _root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ →
      ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε

/-- Definitional expansion of `PaperLib.Flow.IsOrbitallyStableAt`. -/
theorem isOrbitallyStableAt_def (G : Type*) [Monoid G] [_root_.MulAction G X]
    (φ : _root_.Flow ℝ X) (q : X) :
    IsOrbitallyStableAt G φ q =
      (∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ →
          ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε) := by
  rfl

/-- Logical characterization of `PaperLib.Flow.IsOrbitallyStableAt`. -/
@[grind =]
theorem isOrbitallyStableAt_iff {G : Type*} [Monoid G] [_root_.MulAction G X]
    {φ : _root_.Flow ℝ X} {q : X} :
    IsOrbitallyStableAt G φ q ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ →
          ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε := by
  exact Iff.rfl

/-- Because `_root_.MulAction.orbit G q` contains `q` and is therefore nonempty, forward orbital
stability of `q` relative to `G` coincides with forward set-orbital stability of
`_root_.MulAction.orbit G q`. -/
theorem isOrbitallyStableAt_iff_isSetOrbitallyStable (G : Type*) [Monoid G]
    [_root_.MulAction G X] {φ : _root_.Flow ℝ X} {q : X} :
    IsOrbitallyStableAt G φ q ↔ IsSetOrbitallyStable φ (_root_.MulAction.orbit G q) :=
  ⟨fun h ↦ ⟨_root_.MulAction.nonempty_orbit q, h⟩, fun h ↦ h.2⟩

/-- Given an action of `G` on a pseudometric space `X`, a profile `q : X` is two-sided orbitally
stable under `φ : _root_.Flow ℝ X` relative to `G` if for every `ε > 0` there exists `δ > 0` such
that `_root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ` implies
`_root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε` for all `t : ℝ`. -/
def IsTwoSidedOrbitallyStableAt (G : Type*) [Monoid G] [_root_.MulAction G X]
    (φ : _root_.Flow ℝ X) (q : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
    _root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ →
      ∀ t : ℝ, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε

/-- Definitional expansion of `PaperLib.Flow.IsTwoSidedOrbitallyStableAt`. -/
theorem isTwoSidedOrbitallyStableAt_def (G : Type*) [Monoid G] [_root_.MulAction G X]
    (φ : _root_.Flow ℝ X) (q : X) :
    IsTwoSidedOrbitallyStableAt G φ q =
      (∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ →
          ∀ t : ℝ, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε) := by
  rfl

/-- Logical characterization of `PaperLib.Flow.IsTwoSidedOrbitallyStableAt`. -/
@[grind =]
theorem isTwoSidedOrbitallyStableAt_iff {G : Type*} [Monoid G] [_root_.MulAction G X]
    {φ : _root_.Flow ℝ X} {q : X} :
    IsTwoSidedOrbitallyStableAt G φ q ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X,
        _root_.Metric.infDist u₀ (_root_.MulAction.orbit G q) < δ →
          ∀ t : ℝ, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε := by
  exact Iff.rfl

/-- Two-sided orbital stability of `q` relative to `G` coincides with two-sided set-orbital
stability of `_root_.MulAction.orbit G q`. -/
theorem isTwoSidedOrbitallyStableAt_iff_isTwoSidedSetOrbitallyStable (G : Type*) [Monoid G]
    [_root_.MulAction G X] {φ : _root_.Flow ℝ X} {q : X} :
    IsTwoSidedOrbitallyStableAt G φ q ↔
      IsTwoSidedSetOrbitallyStable φ (_root_.MulAction.orbit G q) :=
  ⟨fun h ↦ ⟨_root_.MulAction.nonempty_orbit q, h⟩, fun h ↦ h.2⟩

/-- Two-sided orbital stability implies forward orbital stability. -/
theorem IsTwoSidedOrbitallyStableAt.isOrbitallyStableAt {G : Type*} [Monoid G]
    [_root_.MulAction G X] {φ : _root_.Flow ℝ X} {q : X}
    (h : IsTwoSidedOrbitallyStableAt G φ q) :
    IsOrbitallyStableAt G φ q :=
  fun ε hε ↦
    let ⟨δ, hδ, hstab⟩ := h ε hε
    ⟨δ, hδ, fun u₀ hu₀ t _ ↦ hstab u₀ hu₀ t⟩

/-- If a group `G` acts by isometries on `X` and `φ : _root_.Flow ℝ X` is `G`-equivariant, forward
orbital stability of `q` relative to `G` is equivalent to orbital stability for initial
perturbations satisfying `dist u₀ q < δ` directly around the base profile `q`. -/
theorem isOrbitallyStableAt_iff_dist_lt {G : Type*} [Group G] [_root_.MulAction G X]
    [IsIsometricSMul G X] {φ : _root_.Flow ℝ X} {q : X}
    (hequiv : ∀ (t : ℝ) (g : G) (x : X), φ t (g • x) = g • φ t x) :
    IsOrbitallyStableAt G φ q ↔
      ∀ ε > 0, ∃ δ > 0, ∀ u₀ : X, dist u₀ q < δ →
        ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun u₀ hu₀ ↦ hstab u₀ ?_⟩
    exact (_root_.Metric.infDist_le_dist_of_mem (_root_.MulAction.mem_orbit_self q)).trans_lt hu₀
  · intro h ε hε
    obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun u₀ hu₀ t ht ↦ ?_⟩
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ :=
      (_root_.Metric.infDist_lt_iff (_root_.MulAction.nonempty_orbit q)).mp hu₀
    have hv : dist (g⁻¹ • u₀) q < δ := by
      simpa only [dist_smul, inv_smul_smul] using
        (show dist (g⁻¹ • u₀) (g⁻¹ • g • q) < δ by rw [dist_smul]; exact hg)
    have htraj := hstab (g⁻¹ • u₀) hv t ht
    have heq : φ t u₀ = g • φ t (g⁻¹ • u₀) := by
      rw [← hequiv t g (g⁻¹ • u₀), smul_inv_smul]
    rwa [heq, PaperLib.Metric.infDist_smul_orbit]

end OrbitalStabilityDefs

section TubularLyapunov

variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative trajectory-local tubular Lyapunov trap: if `W : X → ℝ` satisfies the quadratic
lower bound `c * _root_.Metric.infDist u S ^ 2 ≤ W u` (`c > 0`) on the `r₀`-tube around `S`, and
along the forward trajectory of `u₀` satisfies the history-dependent almost-monotonicity bound
`W (φ T u₀) ≤ W u₀ + Δ` whenever the trajectory remains in the `r₀`-tube on `[0, T]`, then
`0 ≤ r₁ < r₀`, `_root_.Metric.infDist u₀ S ≤ r₁`, and `W u₀ + Δ ≤ c * r₁ ^ 2` trap the trajectory
inside the `r₁`-tube `_root_.Metric.infDist (φ t u₀) S ≤ r₁` for all `t ≥ 0`. -/
theorem infDist_le_of_tubular_lyapunov {φ : _root_.Flow ℝ X} {S : Set X} {W : X → ℝ}
    {r₀ r₁ c Δ : ℝ} {u₀ : X} (hc : 0 < c) (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ < r₀)
    (hcoer : ∀ u : X, _root_.Metric.infDist u S ≤ r₀ → c * _root_.Metric.infDist u S ^ 2 ≤ W u)
    (hmon : ∀ T ≥ 0,
      (∀ t ∈ Icc 0 T, _root_.Metric.infDist (φ t u₀) S ≤ r₀) → W (φ T u₀) ≤ W u₀ + Δ)
    (hu₀ : _root_.Metric.infDist u₀ S ≤ r₁) (hbudget : W u₀ + Δ ≤ c * r₁ ^ 2) :
    ∀ t ≥ 0, _root_.Metric.infDist (φ t u₀) S ≤ r₁ := by
  let f : ℝ → ℝ := fun t ↦ _root_.Metric.infDist (φ t u₀) S
  have hf_cont : Continuous f :=
    (_root_.Metric.continuous_infDist_pt S).comp (φ.continuous continuous_id continuous_const)
  have hf0 : f 0 ≤ r₁ := by simpa only [f, _root_.Flow.map_zero_apply] using hu₀
  have htrap : ∀ s ≥ 0, (∀ τ ∈ Icc 0 s, f τ ≤ r₀) → f s ≤ r₁ := fun s hs htube ↦ by
    have hsq : c * f s ^ 2 ≤ c * r₁ ^ 2 :=
      (hcoer (φ s u₀) (htube s ⟨hs, le_rfl⟩)).trans ((hmon s hs htube).trans hbudget)
    have hsq' : f s ^ 2 ≤ r₁ ^ 2 := le_of_mul_le_mul_left hsq hc
    exact (abs_le_of_sq_le_sq' hsq' hr₁0).2
  intro T hT
  by_contra! hgt
  let r₂ : ℝ := (r₁ + r₀) / 2
  have hr₁₂ : r₁ < r₂ := by dsimp only [r₂]; linarith
  have hr₂₀ : r₂ < r₀ := by dsimp only [r₂]; linarith
  let E : Set ℝ := Icc 0 T ∩ f ⁻¹' Ici r₂
  have hE_closed : IsClosed E := isClosed_Icc.inter (isClosed_Ici.preimage hf_cont)
  have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
  have hE_nonempty : E.Nonempty := by
    by_contra hE_empty
    have htube : ∀ t ∈ Icc 0 T, f t ≤ r₀ := fun t htI ↦ by
      by_contra! hft
      exact hE_empty ⟨t, ⟨htI, hr₂₀.le.trans hft.le⟩⟩
    exact hgt.not_ge (htrap T hT htube)
  let s : ℝ := sInf E
  have hs_mem : s ∈ E := hE_closed.csInf_mem hE_nonempty hE_bdd
  have hfs_le : f s ≤ r₂ := by
    by_contra! hfs_gt
    have hmem : r₂ ∈ Icc (f 0) (f s) := ⟨hf0.trans hr₁₂.le, hfs_gt.le⟩
    obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc hs_mem.1.1 hf_cont.continuousOn hmem
    have hτ_lt : τ < s := lt_of_le_of_ne hτ.2 fun h_eq ↦ hfs_gt.ne (h_eq ▸ hfτ).symm
    exact hτ_lt.not_ge (csInf_le hE_bdd ⟨⟨hτ.1, hτ.2.trans hs_mem.1.2⟩, hfτ.ge⟩)
  have htube_s : ∀ τ ∈ Icc 0 s, f τ ≤ r₀ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
    · exact hfs_le.trans hr₂₀.le
    · by_contra! hf_gt
      exact hτ_lt.not_ge
        (csInf_le hE_bdd ⟨⟨hτ.1, hτ_lt.le.trans hs_mem.1.2⟩, hr₂₀.le.trans hf_gt.le⟩)
  exact hr₁₂.not_ge (hs_mem.2.trans (htrap s hs_mem.1.1 htube_s))

/-- Weinstein–Lyapunov tubular set-orbital stability criterion: if `S` is nonempty and a functional
`W : X → ℝ` is quadratically coercive on the `r₀`-tube around `S`, vanishes uniformly as
`_root_.Metric.infDist u S → 0`, and is nonincreasing on forward trajectory segments remaining
inside the `r₀`-tube, then `S` is forward set-orbitally stable under `φ`. -/
theorem isSetOrbitallyStable_of_tubular_lyapunov {φ : _root_.Flow ℝ X} {S : Set X} {W : X → ℝ}
    {r₀ c : ℝ} (hS : S.Nonempty) (hr₀ : 0 < r₀) (hc : 0 < c)
    (hcoer : ∀ u : X, _root_.Metric.infDist u S ≤ r₀ → c * _root_.Metric.infDist u S ^ 2 ≤ W u)
    (hupper : ∀ η > 0, ∃ δ > 0, ∀ u : X, _root_.Metric.infDist u S < δ → W u < η)
    (hmon : ∀ u₀ : X, ∀ T ≥ 0,
      (∀ t ∈ Icc 0 T, _root_.Metric.infDist (φ t u₀) S ≤ r₀) → W (φ T u₀) ≤ W u₀) :
    IsSetOrbitallyStable φ S := by
  refine ⟨hS, fun ε hε ↦ ?_⟩
  let r₁ : ℝ := min ε r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos (lt_min hε hr₀)
  have hr₁_lt_r₀ : r₁ < r₀ := (half_lt_self (lt_min hε hr₀)).trans_le (min_le_right ε r₀)
  have hr₁_lt_ε : r₁ < ε := (half_lt_self (lt_min hε hr₀)).trans_le (min_le_left ε r₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hupper (c * r₁ ^ 2) (mul_pos hc (sq_pos_of_pos hr₁_pos))
  refine ⟨min δ₁ r₁, lt_min hδ₁_pos hr₁_pos, fun u₀ hu₀ t ht ↦ ?_⟩
  have hu₀_δ₁ : _root_.Metric.infDist u₀ S < δ₁ := hu₀.trans_le (min_le_left δ₁ r₁)
  have hu₀_r₁ : _root_.Metric.infDist u₀ S ≤ r₁ := (hu₀.trans_le (min_le_right δ₁ r₁)).le
  have htrap := infDist_le_of_tubular_lyapunov (Δ := 0) hc hr₁_pos.le hr₁_lt_r₀ hcoer
    (fun T hT htube ↦ by simpa only [add_zero] using hmon u₀ T hT htube) hu₀_r₁
    (by simpa only [add_zero] using (hδ₁ u₀ hu₀_δ₁).le) t ht
  exact htrap.trans_lt hr₁_lt_ε

/-- Weinstein–Lyapunov tubular single-orbit stability criterion: specializing
`PaperLib.Flow.isSetOrbitallyStable_of_tubular_lyapunov` to `S = _root_.MulAction.orbit G q`
yields forward orbital stability of `q` relative to `G`. -/
theorem isOrbitallyStableAt_of_tubular_lyapunov {G : Type*} [Monoid G] [_root_.MulAction G X]
    {φ : _root_.Flow ℝ X} {q : X} {W : X → ℝ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hcoer : ∀ u : X, _root_.Metric.infDist u (_root_.MulAction.orbit G q) ≤ r₀ →
      c * _root_.Metric.infDist u (_root_.MulAction.orbit G q) ^ 2 ≤ W u)
    (hupper : ∀ η > 0, ∃ δ > 0, ∀ u : X,
      _root_.Metric.infDist u (_root_.MulAction.orbit G q) < δ → W u < η)
    (hmon : ∀ u₀ : X, ∀ T ≥ 0,
      (∀ t ∈ Icc 0 T, _root_.Metric.infDist (φ t u₀) (_root_.MulAction.orbit G q) ≤ r₀) →
        W (φ T u₀) ≤ W u₀) :
    IsOrbitallyStableAt G φ q :=
  (isOrbitallyStableAt_iff_isSetOrbitallyStable G).mpr
    (isSetOrbitallyStable_of_tubular_lyapunov (_root_.MulAction.nonempty_orbit q) hr₀ hc
      hcoer hupper hmon)

end TubularLyapunov

section Witnesses

/-- Under the identity flow `_root_.Flow.id ℝ X` on any pseudometric space `X`, every nonempty
subset `S : Set X` is two-sided set-orbitally stable. -/
theorem isTwoSidedSetOrbitallyStable_id {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) :
    IsTwoSidedSetOrbitallyStable (_root_.Flow.id ℝ X) S :=
  ⟨hS, fun ε hε ↦ ⟨ε, hε, fun _ hu₀ _ ↦ hu₀⟩⟩

/-- Under the identity flow `_root_.Flow.id ℝ X` on any pseudometric space `X`, every nonempty
subset `S : Set X` is forward set-orbitally stable. -/
theorem isSetOrbitallyStable_id {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) :
    IsSetOrbitallyStable (_root_.Flow.id ℝ X) S :=
  (isTwoSidedSetOrbitallyStable_id hS).isSetOrbitallyStable

/-- Under the identity flow `_root_.Flow.id ℝ X` on any pseudometric space `X`, every profile
`q : X` is two-sided orbitally stable relative to any monoid action `G`. -/
theorem isTwoSidedOrbitallyStableAt_id (G : Type*) {X : Type*} [Monoid G] [_root_.MulAction G X]
    [PseudoMetricSpace X] (q : X) :
    IsTwoSidedOrbitallyStableAt G (_root_.Flow.id ℝ X) q :=
  fun ε hε ↦ ⟨ε, hε, fun _ hu₀ _ ↦ hu₀⟩

/-- Under the identity flow `_root_.Flow.id ℝ X` on any pseudometric space `X`, every profile
`q : X` is forward orbitally stable relative to any monoid action `G`. -/
theorem isOrbitallyStableAt_id (G : Type*) {X : Type*} [Monoid G] [_root_.MulAction G X]
    [PseudoMetricSpace X] (q : X) :
    IsOrbitallyStableAt G (_root_.Flow.id ℝ X) q :=
  (isTwoSidedOrbitallyStableAt_id G q).isOrbitallyStableAt

end Witnesses

section ExpWitness

/-- The hyperbolic exponential dilation flow `(t, x) ↦ Real.exp t * x` on `ℝ`. -/
noncomputable def expDilationFlow : _root_.Flow ℝ ℝ where
  toFun t x := Real.exp t * x
  cont' := (Real.continuous_exp.comp continuous_fst).mul continuous_snd
  map_add' t₁ t₂ x := by rw [Real.exp_add, mul_assoc]
  map_zero' x := by rw [Real.exp_zero, one_mul]

/-- Definitional characterization of the map underlying `PaperLib.Flow.expDilationFlow`. -/
theorem expDilationFlow_def :
    (expDilationFlow : ℝ → ℝ → ℝ) = fun t x ↦ Real.exp t * x := by
  rfl

/-- Pointwise evaluation of `PaperLib.Flow.expDilationFlow`. -/
@[simp, grind =]
theorem expDilationFlow_apply (t x : ℝ) :
    expDilationFlow t x = Real.exp t * x := by
  rfl

private lemma orbit_unit_eq_singleton {X : Type*} (q : X) :
    _root_.MulAction.orbit Unit q = {q} := by
  ext x
  simp [_root_.MulAction.mem_orbit_iff, eq_comm]

/-- Under the hyperbolic dilation flow `PaperLib.Flow.expDilationFlow` on `ℝ`, the equilibrium
profile `0 : ℝ` is not forward orbitally stable relative to the trivial `Unit` action. -/
theorem not_isOrbitallyStableAt_expDilationFlow_zero :
    ¬ IsOrbitallyStableAt Unit expDilationFlow (0 : ℝ) := by
  intro hstab
  obtain ⟨δ, hδ, h⟩ := hstab 1 zero_lt_one
  let u₀ : ℝ := min δ 1 / 2
  have hu₀_pos : 0 < u₀ := half_pos (lt_min hδ zero_lt_one)
  have hu₀_lt_δ : u₀ < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left δ 1)
  have hu₀_dist : _root_.Metric.infDist u₀ (_root_.MulAction.orbit Unit (0 : ℝ)) < δ := by
    rw [orbit_unit_eq_singleton, _root_.Metric.infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos hu₀_pos]
    exact hu₀_lt_δ
  let t : ℝ := 2 / u₀
  have ht_nonneg : 0 ≤ t := div_nonneg zero_le_two hu₀_pos.le
  have hlt := h u₀ hu₀_dist t ht_nonneg
  rw [orbit_unit_eq_singleton, _root_.Metric.infDist_singleton, expDilationFlow_apply, Real.dist_eq,
    sub_zero, abs_of_pos (mul_pos (Real.exp_pos t) hu₀_pos)] at hlt
  have hge : 1 ≤ Real.exp t * u₀ := by
    have hexp : t ≤ Real.exp t := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)
    calc
      (1 : ℝ) ≤ 2 := by norm_num
      _ = t * u₀ := (div_mul_cancel₀ 2 hu₀_pos.ne').symm
      _ ≤ Real.exp t * u₀ := mul_le_mul_of_nonneg_right hexp hu₀_pos.le
  exact hlt.not_ge hge

/-- Under the hyperbolic dilation flow `PaperLib.Flow.expDilationFlow` on `ℝ`, the singleton subset
`{(0 : ℝ)}` is not forward set-orbitally stable. -/
theorem not_isSetOrbitallyStable_expDilationFlow_singleton_zero :
    ¬ IsSetOrbitallyStable expDilationFlow ({(0 : ℝ)} : Set ℝ) := by
  intro hstab
  exact not_isOrbitallyStableAt_expDilationFlow_zero
    ((isOrbitallyStableAt_iff_isSetOrbitallyStable Unit).mpr (by
      rwa [orbit_unit_eq_singleton]))

/-- Domain-authentic positive witness on the nontrivial metric space `ℝ`: there exists a continuous
real flow on `ℝ` under which `0 : ℝ` is both forward and two-sided orbitally stable. -/
theorem exists_isOrbitallyStableAt_real :
    ∃ φ : _root_.Flow ℝ ℝ,
      IsOrbitallyStableAt Unit φ (0 : ℝ) ∧ IsTwoSidedOrbitallyStableAt Unit φ (0 : ℝ) :=
  ⟨_root_.Flow.id ℝ ℝ, isOrbitallyStableAt_id Unit 0, isTwoSidedOrbitallyStableAt_id Unit 0⟩

/-- Domain-authentic negative witness on the nontrivial metric space `ℝ`: there exists a continuous
real flow on `ℝ` under which `0 : ℝ` is neither forward nor two-sided orbitally stable. -/
theorem exists_not_isOrbitallyStableAt_real :
    ∃ φ : _root_.Flow ℝ ℝ,
      ¬ IsOrbitallyStableAt Unit φ (0 : ℝ) ∧ ¬ IsTwoSidedOrbitallyStableAt Unit φ (0 : ℝ) :=
  ⟨expDilationFlow, not_isOrbitallyStableAt_expDilationFlow_zero,
    fun h ↦ not_isOrbitallyStableAt_expDilationFlow_zero h.isOrbitallyStableAt⟩

/-- Domain-authentic positive set-orbital witness on the nontrivial metric space `ℝ`: there exists a
continuous real flow on `ℝ` under which `{(0 : ℝ)}` is both forward and two-sided set-orbitally
stable. -/
theorem exists_isSetOrbitallyStable_real :
    ∃ φ : _root_.Flow ℝ ℝ,
      IsSetOrbitallyStable φ ({(0 : ℝ)} : Set ℝ) ∧
        IsTwoSidedSetOrbitallyStable φ ({(0 : ℝ)} : Set ℝ) :=
  ⟨_root_.Flow.id ℝ ℝ, isSetOrbitallyStable_id (Set.singleton_nonempty 0),
    isTwoSidedSetOrbitallyStable_id (Set.singleton_nonempty 0)⟩

/-- Domain-authentic negative set-orbital witness on the nontrivial metric space `ℝ`: there exists a
continuous real flow on `ℝ` under which `{(0 : ℝ)}` is neither forward nor two-sided set-orbitally
stable. -/
theorem exists_not_isSetOrbitallyStable_real :
    ∃ φ : _root_.Flow ℝ ℝ,
      ¬ IsSetOrbitallyStable φ ({(0 : ℝ)} : Set ℝ) ∧
        ¬ IsTwoSidedSetOrbitallyStable φ ({(0 : ℝ)} : Set ℝ) :=
  ⟨expDilationFlow, not_isSetOrbitallyStable_expDilationFlow_singleton_zero,
    fun h ↦ not_isSetOrbitallyStable_expDilationFlow_singleton_zero h.isSetOrbitallyStable⟩

end ExpWitness

end PaperLib.Flow
