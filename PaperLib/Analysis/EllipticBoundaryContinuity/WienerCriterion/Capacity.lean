/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Variational Dirichlet 2-Capacity and Dyadic Wiener Capacity Series

This module develops variational Dirichlet $2$-capacity (`MeasureTheory.dirichletCapacity`) and
the normalized dyadic Wiener capacity series (`MeasureTheory.wienerSeries`,
`MeasureTheory.HasWienerConditionAt`) on real inner product spaces under standard Lean axioms.

We establish monotonicity in the condenser set and antimonotonicity in the ambient open set,
vanishing on the empty set, rescaled smooth bump upper bounds and finiteness on closed balls,
the sharp ball Poincaré lower bound and strict positivity of closed-ball capacity, vanishing
capacity of singletons in dimensions $n \ge 3$, domain antimonotonicity and locality of
`MeasureTheory.HasWienerConditionAt`, sufficiency of pointwise exterior measure density (including
all boundary points of Euclidean balls), and the punctured-ball failure counterexample in
dimensions $n \ge 3$.

## Main declarations

* `MeasureTheory.dirichletCapacity`: variational $2$-capacity $\mathrm{cap}_2(K, U)$ in
  $\mathbb{R}_{\ge 0}^\infty$ via smooth compactly supported test functions on $U$.
* `MeasureTheory.dirichletCapacity_def`, `MeasureTheory.dirichletCapacity_le_of_testFunction`,
  `MeasureTheory.dirichletCapacity_empty`, `MeasureTheory.dirichletCapacity_mono_left`,
  `MeasureTheory.dirichletCapacity_anti_right`: unfolding and elementary monotonicity API.
* `MeasureTheory.wienerSeries`, `MeasureTheory.wienerSeries_def`,
  `MeasureTheory.HasWienerConditionAt`, `MeasureTheory.hasWienerConditionAt_def`,
  `MeasureTheory.hasWienerConditionAt_iff`: normalized dyadic Wiener $2$-capacity series and
  divergence condition at $x_0$.
* `MeasureTheory.HasWienerConditionAt.anti_set`,
  `MeasureTheory.hasWienerConditionAt_iff_of_inter_eq`: domain antimonotonicity and locality of
  Wiener's capacity condition.
* `MeasureTheory.dirichletCapacity_closedBall_lt_top`,
  `MeasureTheory.measure_div_four_sq_le_dirichletCapacity_ball`,
  `MeasureTheory.dirichletCapacity_closedBall_pos`,
  `MeasureTheory.dirichletCapacity_singleton_eq_zero`: proved under standard Lean axioms, ball
  capacity bounds, positivity
  witness, and vanishing capacity of singletons in dimensions $n \ge 3$.
* `MeasureTheory.HasExteriorMeasureDensityAt.hasWienerConditionAt`,
  `MeasureTheory.hasWienerConditionAt_ball`,
  `MeasureTheory.not_hasWienerConditionAt_puncturedBall`: exterior-density sufficiency, Euclidean
  ball witness, and punctured-ball sharpness counterexample.

## References

* N. Wiener, *The Dirichlet problem*, J. Math. Phys. 3 (1924), 127--146.
* J. Heinonen, T. Kilpeläinen, O. Martio, *Nonlinear Potential Theory of Degenerate Elliptic
  Equations*, Oxford Univ. Press (1993), Chapters 2 and 6.
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace MeasureTheory

section DirichletCapacityBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Variational Dirichlet $2$-capacity $\mathrm{cap}_2(K, U) \in [0, \infty]$ of a set $K$
relative to an open set $U$, defined as the infimum of $\int_U \|D\varphi(x)\|^2 \, d\mu(x)$ over
smooth compactly supported test functions $\varphi \in C_c^\infty(U)$ satisfying $\varphi \ge 1$
on $K$. -/
@[expose]
def dirichletCapacity (mu : Measure E) (K : Set E) (U : Opens E) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ φ : 𝓓(U, ℝ), (∀ x ∈ K, 1 ≤ φ x) ∧
    c = ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu}

/-- Unfolding equation for variational Dirichlet $2$-capacity `MeasureTheory.dirichletCapacity`. -/
theorem dirichletCapacity_def (mu : Measure E) (K : Set E) (U : Opens E) :
    dirichletCapacity mu K U =
      sInf {c : ℝ≥0∞ | ∃ φ : 𝓓(U, ℝ), (∀ x ∈ K, 1 ≤ φ x) ∧
        c = ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu} := rfl

/-- Upper bound on `dirichletCapacity` from any admissible smooth compactly supported test function
`φ ∈ 𝓓(U, ℝ)` satisfying `1 ≤ φ x` on `K`. -/
theorem dirichletCapacity_le_of_testFunction {mu : Measure E} {K : Set E} {U : Opens E}
    (φ : 𝓓(U, ℝ)) (hφ : ∀ x ∈ K, 1 ≤ φ x) :
    dirichletCapacity mu K U ≤ ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu :=
  sInf_le ⟨φ, hφ, rfl⟩

/-- The Dirichlet $2$-capacity of the empty set vanishes relative to every open set $U$. -/
@[simp]
theorem dirichletCapacity_empty (mu : Measure E) (U : Opens E) :
    dirichletCapacity mu ∅ U = 0 := by
  refine le_antisymm ?_ zero_le
  refine (dirichletCapacity_le_of_testFunction (0 : 𝓓(U, ℝ)) (by simp)).trans_eq ?_
  have h0 : ((0 : 𝓓(U, ℝ)) : E → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  simp [h0]

/-- Monotonicity of Dirichlet $2$-capacity in the condenser set $K$: enlarging $K$ increases
`dirichletCapacity mu K U`. -/
theorem dirichletCapacity_mono_left (mu : Measure E) {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂)
    (U : Opens E) :
    dirichletCapacity mu K₁ U ≤ dirichletCapacity mu K₂ U :=
  sInf_le_sInf fun _ ⟨φ, hφ, hc⟩ ↦ ⟨φ, fun x hx ↦ hφ x (hK hx), hc⟩

/-- Antimonotonicity of Dirichlet $2$-capacity in the ambient open set $U$: enlarging $U$ enlarges
the admissible test-function class and decreases `dirichletCapacity mu K U`. -/
theorem dirichletCapacity_anti_right (mu : Measure E) (K : Set E) {U₁ U₂ : Opens E}
    (hU : U₁ ≤ U₂) :
    dirichletCapacity mu K U₂ ≤ dirichletCapacity mu K U₁ := by
  refine sInf_le_sInf fun c ⟨φ, hφ, hc⟩ ↦ ?_
  let ψ : 𝓓(U₂, ℝ) := ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  refine ⟨ψ, hφ, ?_⟩
  rw [hc]
  have hsupp : Function.support (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2) ⊆ (U₁ : Set E) := by
    intro x hx
    rw [Function.mem_support] at hx
    refine φ.tsupport_subset ?_
    by_contra hnot
    rw [fderiv_of_notMem_tsupport ℝ hnot] at hx
    simp at hx
  have h1 := setLIntegral_eq_of_support_subset (μ := mu) hsupp
  have h2 := setLIntegral_eq_of_support_subset (μ := mu) (hsupp.trans hU)
  exact h1.trans h2.symm

/-- The normalized dyadic Wiener $2$-capacity series of a set $\Omega \subseteq E$ at $x_0$:
$\sum_{k=0}^\infty \mathrm{cap}_2(\Omega^c \cap \overline{B}_{2^{-k}}(x_0),
B_{2 \cdot 2^{-k}}(x_0); \mu) / \mathrm{cap}_2(\overline{B}_{2^{-k}}(x_0),
B_{2 \cdot 2^{-k}}(x_0); \mu) \in [0, \infty]$.
In any finite-dimensional real inner product space $E$ with additive Haar measure $\mu$,
homogeneous rescaling $\mathrm{cap}_2(\overline{B}_r(x_0), B_{2r}(x_0); \mu) =
r^{\dim E - 2} \, \mathrm{cap}_2(\overline{B}_1(0), B_2(0); \mu)$ makes this series a positive
constant multiple of Wiener's classical weighted series
$\sum_{k=0}^\infty (2^{\dim E - 2})^k \, \mathrm{cap}_2(\Omega^c \cap \overline{B}_{2^{-k}}(x_0),
B_{2 \cdot 2^{-k}}(x_0); \mu)$, while remaining completely dimensionless, Haar-scale invariant, and
free of `Module.finrank` totalized defaults. -/
@[expose]
def wienerSeries (mu : Measure E) (Ω : Set E) (x₀ : E) : ℝ≥0∞ :=
  ∑' k : ℕ,
    dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
    dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩

/-- Unfolding equation for the normalized dyadic Wiener capacity series
`MeasureTheory.wienerSeries`. -/
theorem wienerSeries_def (mu : Measure E) (Ω : Set E) (x₀ : E) :
    wienerSeries mu Ω x₀ =
      ∑' k : ℕ,
        dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := rfl

/-- **Wiener's capacity divergence condition** at $x_0$ relative to $\Omega \subseteq E$: the
normalized dyadic Wiener $2$-capacity series diverges to $\infty$. -/
@[expose]
def HasWienerConditionAt (mu : Measure E) (Ω : Set E) (x₀ : E) : Prop :=
  wienerSeries mu Ω x₀ = ⊤

/-- Unfolding equation for `MeasureTheory.HasWienerConditionAt` as divergence of
`MeasureTheory.wienerSeries` to $\infty$. -/
theorem hasWienerConditionAt_def (mu : Measure E) (Ω : Set E) (x₀ : E) :
    HasWienerConditionAt mu Ω x₀ ↔ wienerSeries mu Ω x₀ = ⊤ := Iff.rfl

/-- Explicit dyadic-series characterization of Wiener's capacity divergence condition
`MeasureTheory.HasWienerConditionAt`. -/
theorem hasWienerConditionAt_iff (mu : Measure E) (Ω : Set E) (x₀ : E) :
    HasWienerConditionAt mu Ω x₀ ↔
      ∑' k : ℕ,
        dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ = ⊤ := Iff.rfl

/-- Domain antimonotonicity of Wiener's capacity condition: shrinking $\Omega$ enlarges $\Omega^c$
and preserves divergence of the Wiener series. -/
theorem HasWienerConditionAt.anti_set {mu : Measure E} {Ω₁ Ω₂ : Set E} {x₀ : E}
    (h : HasWienerConditionAt mu Ω₂ x₀) (hsub : Ω₁ ⊆ Ω₂) :
    HasWienerConditionAt mu Ω₁ x₀ := by
  rw [hasWienerConditionAt_def, ← top_le_iff, ← h]
  refine tsum_le_tsum fun k ↦ ENNReal.div_le_div_right ?_ _
  exact dirichletCapacity_mono_left mu (inter_subset_inter_left _ (compl_subset_compl.2 hsub)) _

private lemma wienerTerm_le_one (mu : Measure E) (Ω : Set E) (x₀ : E) (k : ℕ) :
    dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
    dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
      ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ ≤ 1 := by
  set a := dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
    ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
  set b := dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
    ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
  have hle : a ≤ b := dirichletCapacity_mono_left mu inter_subset_right _
  rcases eq_or_ne b 0 with hb0 | hb0
  · have ha0 : a = 0 := le_antisymm (hle.trans_eq hb0) zero_le
    simp [ha0, hb0]
  · rcases eq_or_ne b ⊤ with hbtop | hbtop
    · simp [hbtop]
    · rw [ENNReal.div_le_iff hb0 hbtop, one_mul]
      exact hle

/-- **Locality of Wiener's capacity condition** (under standard Lean axioms): if $\Omega_1$ and
$\Omega_2$ coincide on
a neighborhood $V \in \mathcal{N}(x_0)$, then `HasWienerConditionAt mu Ω₁ x₀` holds if and only if
`HasWienerConditionAt mu Ω₂ x₀`. -/
theorem hasWienerConditionAt_iff_of_inter_eq
    (mu : Measure E) {Ω₁ Ω₂ V : Set E} {x₀ : E}
    (hV : V ∈ 𝓝 x₀) (heq : Ω₁ ∩ V = Ω₂ ∩ V) :
    HasWienerConditionAt mu Ω₁ x₀ ↔ HasWienerConditionAt mu Ω₂ x₀ := by
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hV
  have htail : ∃ K : ℕ, ∀ k ≥ K,
      Ω₁ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k) = Ω₂ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k) := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hball : closedBall x₀ ((2 : ℝ)⁻¹ ^ k) ⊆ V :=
      (closedBall_subset_ball ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans_lt
        hK)).trans hρV
    ext y
    have h12 : y ∈ Ω₁ ∩ V ↔ y ∈ Ω₂ ∩ V := by rw [heq]
    constructor <;> rintro ⟨hyc, hyb⟩
    · exact ⟨fun hy2 ↦ hyc (h12.2 ⟨hy2, hball hyb⟩).1, hyb⟩
    · exact ⟨fun hy1 ↦ hyc (h12.1 ⟨hy1, hball hyb⟩).1, hyb⟩
  obtain ⟨K, hK⟩ := htail
  have hsplit : ∀ Ω : Set E,
      wienerSeries mu Ω x₀ =
        (∑ k ∈ Finset.range K,
          dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
            ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
          dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
            ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩) +
        ∑' k : ℕ,
          dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
            ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩ /
          dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
            ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩ := fun Ω ↦
    (CompleteLattice.summable.sum_add_tsum_nat_add' (k := K)).symm
  have hhead_fin : ∀ Ω : Set E,
      (∑ k ∈ Finset.range K,
        dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩) ≠ ⊤ := fun Ω ↦
    (ENNReal.sum_lt_top.2 fun k _ ↦ (wienerTerm_le_one mu Ω x₀ k).trans_lt ENNReal.one_lt_top).ne
  have htail_eq :
      (∑' k : ℕ,
        dirichletCapacity mu (Ω₁ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩) =
      ∑' k : ℕ,
        dirichletCapacity mu (Ω₂ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩ :=
    tsum_congr fun k ↦ by rw [hK (k + K) (Nat.le_add_left K k)]
  simp only [hasWienerConditionAt_def, hsplit, ENNReal.add_eq_top, hhead_fin, false_or, htail_eq]

end DirichletCapacityBasic

section DirichletCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Explicit rescaled smooth bump upper bound on the Dirichlet $2$-capacity of a closed ball
$\overline{B}_r(x_0)$ inside $B_{2r}(x_0)$: for any additive Haar measure $\mu$ and $r > 0$,
$\mathrm{cap}_2(\overline{B}_r(x_0), B_{2r}(x_0)) \le C_0 r^{n - 2} < \infty$. -/
private lemma exists_const_dirichletCapacity_closedBall_le
    (mu : Measure E) [mu.IsAddHaarMeasure] :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ ≤
        ENNReal.ofReal (C₀ * r ^ ((finrank ℝ E : ℝ) - 2)) := by
  let φ₀ : ContDiffBump (0 : E) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  have hgrad_cont : Continuous (fun y : E ↦ ‖fderiv ℝ (φ₀ : E → ℝ) y‖ ^ 2) :=
    ((φ₀.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.pow 2
  have hgrad_cpt : HasCompactSupport (fun y : E ↦ ‖fderiv ℝ (φ₀ : E → ℝ) y‖ ^ 2) :=
    (φ₀.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  set C₀ : ℝ := ∫ y, ‖fderiv ℝ (φ₀ : E → ℝ) y‖ ^ 2 ∂mu
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨C₀, hC₀_nn, fun x₀ r hr ↦ ?_⟩
  let g : E → ℝ := fun x ↦ φ₀ (r⁻¹ • (x - x₀))
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    φ₀.contDiff.comp (ContDiff.const_smul r⁻¹ (contDiff_id.sub contDiff_const))
  let T : E ≃ₜ E := (Homeomorph.subRight x₀).trans
    (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have hg_cpt : HasCompactSupport g := φ₀.hasCompactSupport.comp_homeomorph T
  have hg_supp : tsupport g ⊆ ball x₀ (2 * r) := by
    have hsub : Function.support g ⊆ ball x₀ (3 / 2 * r) := by
      intro x hx
      rw [Function.mem_support] at hx
      have hmem : r⁻¹ • (x - x₀) ∈ Function.support (φ₀ : E → ℝ) := hx
      rw [φ₀.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        at hmem
      rw [mem_ball, dist_eq_norm]
      exact (inv_mul_lt_iff₀ hr).mp hmem |>.trans_eq (mul_comm _ _)
    exact ((closure_mono hsub).trans closure_ball_subset_closedBall).trans
      (closedBall_subset_ball (by linarith))
  let φ : 𝓓(⟨ball x₀ (2 * r), isOpen_ball⟩, ℝ) := ⟨g, hg_smooth, hg_cpt, hg_supp⟩
  have hφ_ge : ∀ x ∈ closedBall x₀ r, 1 ≤ φ x := by
    intro x hx
    change 1 ≤ φ₀ (r⁻¹ • (x - x₀))
    have hmem : r⁻¹ • (x - x₀) ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        inv_mul_le_iff₀ hr, mul_one]
      simpa [mem_closedBall, dist_eq_norm] using hx
    exact (φ₀.one_of_mem_closedBall hmem).ge
  refine (dirichletCapacity_le_of_testFunction φ hφ_ge).trans ?_
  have hfderiv : ∀ x : E, ‖fderiv ℝ g x‖ = r⁻¹ * ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀))‖ := by
    intro x
    have h1 : HasFDerivAt (fun y : E ↦ r⁻¹ • (y - x₀))
        (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹
    have h2 : HasFDerivAt (φ₀ : E → ℝ) (fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀)))
        (r⁻¹ • (x - x₀)) :=
      (φ₀.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasFDerivAt
    have hcomp := h2.comp x h1
    change ‖fderiv ℝ ((φ₀ : E → ℝ) ∘ fun y : E ↦ r⁻¹ • (y - x₀)) x‖ = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have hlint_le : ∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu ≤
      ∫⁻ x, ENNReal.ofReal ((r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) ∂mu := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    refine lintegral_congr fun x ↦ ?_
    change ‖fderiv ℝ g x‖ₑ ^ 2 = _
    rw [← ofReal_norm, hfderiv x, ← ENNReal.ofReal_pow (by positivity), mul_pow]
  refine hlint_le.trans_eq ?_
  have hscale : ∫ x, (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2 ∂mu =
      C₀ * r ^ ((finrank ℝ E : ℝ) - 2) := by
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun x : E ↦ ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • x)‖ ^ 2) x₀,
      Measure.integral_comp_smul mu (fun y : E ↦ ‖fderiv ℝ (φ₀ : E → ℝ) y‖ ^ 2) r⁻¹,
      smul_eq_mul, inv_pow, inv_pow, inv_inv, abs_of_pos (pow_pos hr _),
      Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_two]
    dsimp only [C₀]
    field_simp [hr.ne']
  have hint_sc : Integrable (fun x : E ↦
      (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) mu := by
    have hcont_sc : Continuous (fun x : E ↦
        (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) :=
      continuous_const.mul
        (hgrad_cont.comp (continuous_const.smul (continuous_id.sub continuous_const)))
    have hcpt_sc : HasCompactSupport (fun x : E ↦
        (r⁻¹) ^ 2 * ‖fderiv ℝ (φ₀ : E → ℝ) (r⁻¹ • (x - x₀))‖ ^ 2) :=
      (hgrad_cpt.comp_homeomorph T).mul_left
    exact hcont_sc.integrable_of_hasCompactSupport hcpt_sc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sc (.of_forall fun _ ↦ by positivity), hscale]

/-- Finiteness of the Dirichlet $2$-capacity of any subset of $\overline{B}_r(x_0)$ relative to
$B_{2r}(x_0)$ for $r > 0$. -/
theorem dirichletCapacity_closedBall_lt_top
    (mu : Measure E) [mu.IsAddHaarMeasure] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ < ⊤ := by
  obtain ⟨C₀, _, hC₀⟩ := exists_const_dirichletCapacity_closedBall_le mu
  exact (hC₀ x₀ hr).trans_lt ENNReal.ofReal_lt_top

/-- **Sharp ball Poincaré lower bound on Dirichlet $2$-capacity** (under standard Lean axioms):
for any nontrivial
finite-dimensional real inner product space $E$, additive Haar measure $\mu$, ball $B_{2r}(x_0)$
($r > 0$), and arbitrary set $K \subseteq B_{2r}(x_0)$,
$\mu(K) / (4 r^2) \le \mathrm{cap}_2(K, B_{2r}(x_0))$. -/
theorem measure_div_four_sq_le_dirichletCapacity_ball [Nontrivial E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x₀ : E) {r : ℝ} (hr : 0 < r)
    {K : Set E} (hK : K ⊆ ball x₀ (2 * r)) :
    mu K / ENNReal.ofReal (4 * r ^ 2) ≤
      dirichletCapacity mu K ⟨ball x₀ (2 * r), isOpen_ball⟩ := by
  have h4r_pos : 0 < 4 * r ^ 2 := by positivity
  refine le_sInf ?_
  rintro c ⟨φ, hφ, rfl⟩
  have hpoin := TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt (μ := mu)
    (u := (φ : E → ℝ)) (Ω := ball x₀ (2 * r)) (p := 2) (q := 2) (δ := 0)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
    (by norm_num) le_rfl (by simp) (inv_pos.mpr (Nat.cast_pos.mpr finrank_pos))
  set n : ℕ := finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr finrank_pos
  set v₀ : ℝ := mu.real (ball (0 : E) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  have hmeas_ball : mu (ball x₀ (2 * r)) = ENNReal.ofReal ((2 * r) ^ n * v₀) := by
    rw [Measure.addHaar_ball_of_pos mu x₀ (by positivity),
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
  have hconst_simp : ENNReal.ofReal ((n : ℝ)⁻¹ * v₀ ^ (-(n : ℝ)⁻¹) *
      ((1 - 0) / ((n : ℝ)⁻¹ - 0)) ^ (1 - (0 : ℝ))) *
      mu (ball x₀ (2 * r)) ^ ((n : ℝ)⁻¹ - 0) = ENNReal.ofReal (2 * r) := by
    rw [hmeas_ball]
    simp only [sub_zero, Real.rpow_one, one_div, inv_inv]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hv₀_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    have hv₀_cancel : v₀ ^ (-(n : ℝ)⁻¹) * v₀ ^ ((n : ℝ)⁻¹) = 1 := by
      rw [← Real.rpow_add hv₀_pos, neg_add_cancel, Real.rpow_zero]
    calc (n : ℝ)⁻¹ * v₀ ^ (-(n : ℝ)⁻¹) * n * (2 * r * v₀ ^ (n : ℝ)⁻¹)
        = ((n : ℝ)⁻¹ * n) * (v₀ ^ (-(n : ℝ)⁻¹) * v₀ ^ (n : ℝ)⁻¹) * (2 * r) := by ring
      _ = 1 * 1 * (2 * r) := by rw [inv_mul_cancel₀ hn_pos.ne', hv₀_cancel]
      _ = 2 * r := by ring
  rw [hconst_simp] at hpoin
  have hL2_phi : eLpNorm (φ : E → ℝ) ((2 : ℝ≥0) : ℝ≥0∞) mu =
      (∫⁻ x in ball x₀ (2 * r), ‖(φ : E → ℝ) x‖ₑ ^ (2 : ℝ) ∂mu) ^ (2 : ℝ)⁻¹ := by
    rw [← eLpNorm_restrict_eq_of_support_subset φ.contDiff.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans φ.tsupport_subset),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.coe_ne_top
        φ.contDiff.continuous.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    simp
  have hL2_df : eLpNorm (fderiv ℝ (φ : E → ℝ)) ((2 : ℝ≥0) : ℝ≥0∞) mu =
      (∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ (2 : ℝ) ∂mu) ^ (2 : ℝ)⁻¹ := by
    have hcont_df : Continuous (fderiv ℝ (φ : E → ℝ)) :=
      (φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
    rw [← eLpNorm_restrict_eq_of_support_subset hcont_df.aestronglyMeasurable
      ((support_fderiv_subset ℝ).trans φ.tsupport_subset),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.coe_ne_top
        hcont_df.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    simp
  rw [hL2_phi, hL2_df] at hpoin
  have hsq : ∫⁻ x in ball x₀ (2 * r), ‖(φ : E → ℝ) x‖ₑ ^ 2 ∂mu ≤
      ENNReal.ofReal (4 * r ^ 2) * ∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
    have hpow := ENNReal.rpow_le_rpow hpoin (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
      show (2 * r) ^ 2 = 4 * r ^ 2 by ring] at hpow
    simpa only [ENNReal.rpow_two] using hpow
  have hmuK : mu K ≤ ∫⁻ x in ball x₀ (2 * r), ‖(φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
    let S : Set E := {x | 1 ≤ |(φ : E → ℝ) x|}
    have hS_meas : MeasurableSet (S ∩ ball x₀ (2 * r)) :=
      (isClosed_le continuous_const φ.contDiff.continuous.abs).measurableSet.inter
        isOpen_ball.measurableSet
    have hKS : K ⊆ S ∩ ball x₀ (2 * r) := fun x hx ↦
      ⟨(hφ x hx).trans (le_abs_self _), hK hx⟩
    calc mu K ≤ mu (S ∩ ball x₀ (2 * r)) := measure_mono hKS
      _ = ∫⁻ _ in S ∩ ball x₀ (2 * r), (1 : ℝ≥0∞) ∂mu := by simp
      _ ≤ ∫⁻ x in S ∩ ball x₀ (2 * r), ‖(φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
          refine setLIntegral_mono_ae' hS_meas (.of_forall fun x hx ↦ ?_)
          exact one_le_pow₀ (by
            rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.one_le_ofReal]
            exact hx.1)
      _ ≤ ∫⁻ x in ball x₀ (2 * r), ‖(φ : E → ℝ) x‖ₑ ^ 2 ∂mu :=
          lintegral_mono_set inter_subset_right
  exact ENNReal.div_le_of_le_mul (hmuK.trans (hsq.trans_eq (mul_comm _ _)))

/-- Under standard Lean axioms, positivity witness: every closed ball $\overline{B}_r(x_0)$ ($r >
0$) has strictly
positive, finite Dirichlet $2$-capacity inside $B_{2r}(x_0)$. -/
theorem dirichletCapacity_closedBall_pos [Nontrivial E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    0 < dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ := by
  have hsub : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hle := measure_div_four_sq_le_dirichletCapacity_ball mu x₀ hr hsub
  have hpos : 0 < mu (closedBall x₀ r) / ENNReal.ofReal (4 * r ^ 2) :=
    ENNReal.div_pos ((measure_ball_pos mu x₀ hr).trans_le (measure_mono ball_subset_closedBall)).ne'
      ENNReal.ofReal_ne_top
  exact hpos.trans_le hle

/-- **Under standard Lean axioms, zero capacity of singletons in dimensions $n \ge 3$**: whenever
$\dim E \ge 3$ and
$x_0 \in U$, the singleton $\{x_0\}$ has vanishing Dirichlet $2$-capacity relative to $U$. -/
theorem dirichletCapacity_singleton_eq_zero
    (mu : Measure E) [mu.IsAddHaarMeasure] (hdim : 3 ≤ finrank ℝ E)
    {U : Opens E} {x₀ : E} (hx₀ : x₀ ∈ (U : Set E)) :
    dirichletCapacity mu {x₀} U = 0 := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_const_dirichletCapacity_closedBall_le mu
  obtain ⟨R, hR, hBR⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hexp : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hdim
    linarith
  have htend : Tendsto (fun r : ℝ ↦ C₀ * r ^ ((finrank ℝ E : ℝ) - 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero, Real.zero_rpow hexp.ne'] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C₀
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε_pos
  set r : ℝ := min (R / 4) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (half_pos hδ)
  have h2r_sub : (⟨ball x₀ (2 * r), isOpen_ball⟩ : Opens E) ≤ U := by
    intro y hy
    exact hBR (ball_subset_ball (by linarith [min_le_left (R / 4) (δ / 2)]) hy)
  have hle_ball : dirichletCapacity mu {x₀} U ≤
      ENNReal.ofReal (C₀ * r ^ ((finrank ℝ E : ℝ) - 2)) :=
    (dirichletCapacity_anti_right mu {x₀} h2r_sub).trans
      ((dirichletCapacity_mono_left mu (singleton_subset_iff.2 (mem_closedBall_self hr_pos.le))
        _).trans (hC₀ x₀ hr_pos))
  refine hle_ball.trans ?_
  have hr_close : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    linarith [min_le_right (R / 4) (δ / 2)]
  have hval_lt := hδ_lt hr_pos hr_close
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hval_lt
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hval_lt.le

/-- **Base-Case (under standard Lean axioms) Witness 1**: exterior measure density at $x_0$ in any
nontrivial
finite-dimensional space ($\dim E \ge 1$) implies Wiener's capacity divergence condition at
$x_0$. -/
theorem HasExteriorMeasureDensityAt.hasWienerConditionAt [Nontrivial E]
    {mu : Measure E} [mu.IsAddHaarMeasure]
    {Ω : Set E} {θ₀ R₀ : ℝ} {x₀ : E} (hdens : HasExteriorMeasureDensityAt mu Ω θ₀ R₀ x₀) :
    HasWienerConditionAt mu Ω x₀ := by
  have hθ₀ : 0 < θ₀ := hdens.theta_pos
  have hR₀ : 0 < R₀ := hdens.scale_pos
  set n : ℕ := finrank ℝ E
  set v₀ : ℝ := mu.real (ball (0 : E) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C₀, _, hC₀⟩ := exists_const_dirichletCapacity_closedBall_le mu
  have hC₀_pos : 0 < C₀ := by
    have hpos := dirichletCapacity_closedBall_pos mu (0 : E) one_pos
    have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal C₀ := by
      simpa [Real.one_rpow] using hpos.trans_le (hC₀ (0 : E) one_pos)
    exact ENNReal.ofReal_pos.mp hlt
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hR₀ (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hterm_ge : ∀ k ≥ K,
      ENNReal.ofReal (θ₀ * v₀ / (4 * C₀)) ≤
        dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := by
    intro k hk
    set r : ℝ := (2 : ℝ)⁻¹ ^ k
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ R₀ :=
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans_lt hK).le
    have hdens_k := hdens.measureReal_ball_le hr_pos hr_le
    have hsub : Ωᶜ ∩ closedBall x₀ r ⊆ ball x₀ (2 * r) :=
      inter_subset_right.trans (closedBall_subset_ball (by linarith))
    have hcap := measure_div_four_sq_le_dirichletCapacity_ball mu x₀ hr_pos hsub
    have hmu_ge : ENNReal.ofReal (θ₀ * v₀ * r ^ n) ≤ mu (Ωᶜ ∩ closedBall x₀ r) := by
      have hmeas_r : mu.real (ball x₀ r) = r ^ n * v₀ := by
        rw [Measure.real, Measure.addHaar_ball_of_pos mu x₀ hr_pos, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        rfl
      have hfin_diff : mu (ball x₀ r \ Ω) ≠ ⊤ :=
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
      have h1 : ENNReal.ofReal (θ₀ * (r ^ n * v₀)) ≤ mu (ball x₀ r \ Ω) := by
        rw [← hmeas_r, ← ofReal_measureReal hfin_diff]
        exact ENNReal.ofReal_le_ofReal hdens_k
      have hsub_cb : ball x₀ r \ Ω ⊆ Ωᶜ ∩ closedBall x₀ r := fun y hy ↦
        ⟨hy.2, ball_subset_closedBall hy.1⟩
      refine (le_of_eq ?_).trans (h1.trans (measure_mono hsub_cb))
      congr 1; ring
    have hnum_ge : ENNReal.ofReal (θ₀ * v₀ / 4 * r ^ ((n : ℝ) - 2)) ≤
        dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ := by
      have hrew : ENNReal.ofReal (θ₀ * v₀ / 4 * r ^ ((n : ℝ) - 2)) =
          ENNReal.ofReal (θ₀ * v₀ * r ^ n) / ENNReal.ofReal (4 * r ^ 2) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        rw [Real.rpow_sub hr_pos, Real.rpow_natCast, Real.rpow_two]
        field_simp [hr_pos.ne']
      rw [hrew]
      exact (ENNReal.div_le_div_right hmu_ge _).trans hcap
    have hden_le : dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ ≤
        ENNReal.ofReal (C₀ * r ^ ((n : ℝ) - 2)) := hC₀ x₀ hr_pos
    have hratio : ENNReal.ofReal (θ₀ * v₀ / (4 * C₀)) =
        ENNReal.ofReal (θ₀ * v₀ / 4 * r ^ ((n : ℝ) - 2)) /
          ENNReal.ofReal (C₀ * r ^ ((n : ℝ) - 2)) := by
      have hrpow_pos : 0 < r ^ ((n : ℝ) - 2) := Real.rpow_pos_of_pos hr_pos _
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp [hC₀_pos.ne', hrpow_pos.ne']
    rw [hratio]
    exact ENNReal.div_le_div hnum_ge hden_le
  rw [hasWienerConditionAt_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have hc_pos : 0 < θ₀ * v₀ / (4 * C₀) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (θ₀ * v₀ / (4 * C₀)))
  set S : Finset ℕ := (Finset.range N).image (· + K)
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ (add_left_injective K), Finset.card_range]
  have hsum_ge : (M : ℝ≥0∞) ≤ ∑ k ∈ S,
      dirichletCapacity mu (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
      dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := by
    have hM_le : (M : ℝ≥0∞) ≤ N * ENNReal.ofReal (θ₀ * v₀ / (4 * C₀)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hc_pos).mp hN).le
    refine hM_le.trans ?_
    calc (N : ℝ≥0∞) * ENNReal.ofReal (θ₀ * v₀ / (4 * C₀))
        = ∑ _ ∈ S, ENNReal.ofReal (θ₀ * v₀ / (4 * C₀)) := by
          rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
          exact hterm_ge (j + K) (Nat.le_add_left K j)
  exact hsum_ge.trans (sum_le_tsum S)

/-- Under standard Lean axioms, concrete witness: every boundary point of an open Euclidean ball
$B_R(c_0)$ in any
dimension $n \ge 1$ satisfies Wiener's capacity divergence condition. -/
theorem hasWienerConditionAt_ball
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (c₀ : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (ball c₀ R)) :
    HasWienerConditionAt mu (ball c₀ R) x₀ := by
  obtain ⟨θ₀, R₀, hdens⟩ := exists_hasExteriorMeasureDensity_ball c₀ hR mu
  exact (hdens.at_frontier hx₀).hasWienerConditionAt

/-- **Hypothesis (under standard Lean axioms)-Sharpness Counterexample 1**: on a punctured ball
$B_R(x_0) \setminus \{x_0\} \subseteq E$ in dimension $n \ge 3$, the center $x_0$ fails Wiener's
capacity divergence condition (`wienerSeries < ⊤`). -/
theorem not_hasWienerConditionAt_puncturedBall
    (mu : Measure E) [mu.IsAddHaarMeasure] (hdim : 3 ≤ finrank ℝ E)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ¬ HasWienerConditionAt mu (ball x₀ R \ {x₀}) x₀ := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hR (by norm_num : (2 : ℝ)⁻¹ < 1)
  have htail_zero : ∀ k ≥ K,
      dirichletCapacity mu ((ball x₀ R \ {x₀})ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
      dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ = 0 := by
    intro k hk
    have hsub : (ball x₀ R \ {x₀})ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k) ⊆ {x₀} := by
      rintro y ⟨hyc, hyb⟩
      by_contra hyne
      have hy_ball : y ∈ ball x₀ R :=
        (closedBall_subset_ball ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans_lt
          hK)) hyb
      exact hyc ⟨hy_ball, hyne⟩
    have hcap0 : dirichletCapacity mu ((ball x₀ R \ {x₀})ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ = 0 :=
      le_antisymm ((dirichletCapacity_mono_left mu hsub _).trans_eq
        (dirichletCapacity_singleton_eq_zero mu hdim (mem_ball_self (by positivity)))) zero_le
    rw [hcap0, ENNReal.zero_div]
  rw [hasWienerConditionAt_def, wienerSeries_def]
  have hfin : (∑' k : ℕ,
      dirichletCapacity mu ((ball x₀ R \ {x₀})ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
      dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
        ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩) < ⊤ := by
    rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := K)]
    have htail : (∑' k : ℕ,
        dirichletCapacity mu ((ball x₀ R \ {x₀})ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩ /
        dirichletCapacity mu (closedBall x₀ ((2 : ℝ)⁻¹ ^ (k + K)))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ (k + K)), isOpen_ball⟩) = 0 :=
      tsum_eq_zero_iff.2 fun k ↦ htail_zero (k + K) (Nat.le_add_left K k)
    rw [htail, add_zero]
    exact ENNReal.sum_lt_top.2 fun k _ ↦
      (wienerTerm_le_one mu (ball x₀ R \ {x₀}) x₀ k).trans_lt ENNReal.one_lt_top
  exact hfin.ne

end DirichletCapacity

end MeasureTheory

end
