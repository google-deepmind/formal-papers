module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Statistics.TimeSeries.MartingaleSmallBall
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Set-Membership Parameter Estimation and Block-Martingale Diameter Bounds

This module formalizes set-membership uncertainty sets for discrete-time linear regression and
dynamical system identification under $\ell_\infty$-bounded additive disturbances, their
extended-nonnegative-real Frobenius diameter, tight boundary-visiting disturbance conditions, and
non-asymptotic diameter tail bounds under block-martingale small-ball excitation, proved under
standard Lean axioms.

## Main declarations

- `ProbabilityTheory.smeUncertaintySet`: intersection of $\ell_\infty$-residual parameter slabs
  over $\{0, \dots, T - 1\}$, with `smeUncertaintySet_def`, `mem_smeUncertaintySet_iff`,
  `mem_smeUncertaintySet_iff_abs_le`, `smeUncertaintySet_zero`, `smeUncertaintySet_succ`,
  `smeUncertaintySet_antitone`, `convex_smeUncertaintySet`, and
  `mem_smeUncertaintySet_of_noise_le`.
- `ProbabilityTheory.smeDiameter`: Frobenius diameter valued in $\mathbb{R}_{\ge 0}^\infty$, with
  `smeDiameter_def`, `smeDiameter_le_ofReal_iff`, `ofReal_lt_smeDiameter_iff`,
  `spectralNorm_sub_le_of_smeDiameter_le`, and `exists_unit_frobenius_ray_mem_of_lt_smeDiameter`.
- `ProbabilityTheory.HasBoundaryVisiting`: coordinatewise boundary-visiting condition for bounded
  disturbances, with `hasBoundaryVisiting_def`, `hasBoundaryVisiting_iff`,
  `HasBoundaryVisiting.q_le_one`, and `HasBoundaryVisiting.one_sub_nonneg`.
- `ProbabilityTheory.measureReal_smeDiameter_gt_cap_le` and
  `ProbabilityTheory.measureReal_smeDiameter_gt_le`: non-asymptotic excitation-cap and
  boundary-visiting tail bounds for the Frobenius diameter of `smeUncertaintySet`.

## References

* Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li, *Finite Sample Identification of
  Analytic Nonlinear Systems*, arXiv:2608.29908 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal

namespace ProbabilityTheory

/-! ### 1. Set-Membership Uncertainty Set and Frobenius Diameter -/

section UncertaintySetAndDiameter

/-- The set-membership estimation (SME) uncertainty set over horizon $T$: the set of parameter
matrices $\Theta \in \mathbb{R}^{n_y \times n_x}$ consistent with $\|y_t - \Theta x_t\|_\infty \le
w_{\max}$ across all times $0 \le t < T$. -/
def smeUncertaintySet {nx ny : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (y : ℕ → EuclideanSpace ℝ (Fin ny)) (w_max : ℝ) (T : ℕ) : Set (Matrix (Fin ny) (Fin nx) ℝ) :=
  ⋂ t ∈ Finset.range T, {Θ | ‖(y t - Θ.toEuclideanLin (x t)).ofLp‖ ≤ w_max}

/-- Definitional unfolding of `ProbabilityTheory.smeUncertaintySet`. -/
theorem smeUncertaintySet_def {nx ny : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (y : ℕ → EuclideanSpace ℝ (Fin ny)) (w_max : ℝ) (T : ℕ) :
    smeUncertaintySet x y w_max T =
      ⋂ t ∈ Finset.range T, {Θ | ‖(y t - Θ.toEuclideanLin (x t)).ofLp‖ ≤ w_max} := by rfl

/-- Membership in `ProbabilityTheory.smeUncertaintySet` holds if and only if every residual up to
time $T - 1$ has $\ell_\infty$ norm at most $w_{\max}$. -/
@[simp, grind =]
theorem mem_smeUncertaintySet_iff {nx ny : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin nx)}
    {y : ℕ → EuclideanSpace ℝ (Fin ny)} {w_max : ℝ} {T : ℕ} {Θ : Matrix (Fin ny) (Fin nx) ℝ} :
    Θ ∈ smeUncertaintySet x y w_max T ↔
      ∀ t < T, ‖(y t - Θ.toEuclideanLin (x t)).ofLp‖ ≤ w_max := by simp [smeUncertaintySet_def]

/-- Coordinatewise characterization of `ProbabilityTheory.smeUncertaintySet` for
$w_{\max} \ge 0$. -/
theorem mem_smeUncertaintySet_iff_abs_le {nx ny : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin nx)}
    {y : ℕ → EuclideanSpace ℝ (Fin ny)} {w_max : ℝ} (hw : 0 ≤ w_max) {T : ℕ}
    {Θ : Matrix (Fin ny) (Fin nx) ℝ} :
    Θ ∈ smeUncertaintySet x y w_max T ↔
      ∀ t < T, ∀ j : Fin ny, |(y t - Θ.toEuclideanLin (x t)).ofLp j| ≤ w_max := by
  rw [mem_smeUncertaintySet_iff]
  exact forall₂_congr fun t _ ↦
    (pi_norm_le_iff_of_nonneg hw).trans (forall_congr' fun _ ↦ by rw [Real.norm_eq_abs])

/-- At horizon $T = 0$, the SME uncertainty set is the entire matrix space. -/
@[simp]
theorem smeUncertaintySet_zero {nx ny : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (y : ℕ → EuclideanSpace ℝ (Fin ny)) (w_max : ℝ) :
    smeUncertaintySet x y w_max 0 = Set.univ := by ext Θ; simp

/-- One-step recursive update of `ProbabilityTheory.smeUncertaintySet` from $T$ to $T + 1$. -/
theorem smeUncertaintySet_succ {nx ny : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (y : ℕ → EuclideanSpace ℝ (Fin ny)) (w_max : ℝ) (T : ℕ) :
    smeUncertaintySet x y w_max (T + 1) =
      smeUncertaintySet x y w_max T ∩ {Θ | ‖(y T - Θ.toEuclideanLin (x T)).ofLp‖ ≤ w_max} := by
  ext Θ
  simp only [mem_smeUncertaintySet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨fun t ht ↦ h t ht.le, h T le_rfl⟩,
    fun ⟨h₁, h₂⟩ t ht ↦ ht.lt_or_eq.elim (h₁ t) (fun heq ↦ heq ▸ h₂)⟩

/-- Additional observations shrink the SME uncertainty set: `smeUncertaintySet` is antitone in
$T$. -/
theorem smeUncertaintySet_antitone {nx ny : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (y : ℕ → EuclideanSpace ℝ (Fin ny)) (w_max : ℝ) :
    Antitone (smeUncertaintySet x y w_max) := fun _ _ hle _ hΘ ↦
  mem_smeUncertaintySet_iff.mpr fun t ht ↦
    mem_smeUncertaintySet_iff.mp hΘ t (lt_of_lt_of_le ht hle)

/-- The SME uncertainty set is convex for every trajectory and disturbance bound. -/
theorem convex_smeUncertaintySet {nx ny : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin nx))
    (y : ℕ → EuclideanSpace ℝ (Fin ny)) (w_max : ℝ) (T : ℕ) :
    Convex ℝ (smeUncertaintySet x y w_max T) := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb hab
  rw [mem_smeUncertaintySet_iff] at h₁ h₂ ⊢; intro t ht
  have hlin : (y t - (a • Θ₁ + b • Θ₂).toEuclideanLin (x t)).ofLp =
      a • (y t - Θ₁.toEuclideanLin (x t)).ofLp + b • (y t - Θ₂.toEuclideanLin (x t)).ofLp := by
    ext j; simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul]
    linarith [show (y t).ofLp j = (a + b) * (y t).ofLp j by rw [hab, one_mul]]
  rw [hlin]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h₁ t ht) ha)
    (mul_le_mul_of_nonneg_left (h₂ t ht) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- **Ground-truth consistency**: if $y_t = \Theta_* x_t + w_t$ and $\|w_t\|_\infty \le w_{\max}$
for all $0 \le t < T$, then $\Theta_* \in \mathrm{smeUncertaintySet}\ x\ y\ w_{\max}\ T$. -/
theorem mem_smeUncertaintySet_of_noise_le {nx ny : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin nx)}
    {y w : ℕ → EuclideanSpace ℝ (Fin ny)} {Θ_star : Matrix (Fin ny) (Fin nx) ℝ} {w_max : ℝ}
    {T : ℕ} (hobs : ∀ t < T, y t = Θ_star.toEuclideanLin (x t) + w t)
    (hw : ∀ t < T, ‖(w t).ofLp‖ ≤ w_max) : Θ_star ∈ smeUncertaintySet x y w_max T :=
  mem_smeUncertaintySet_iff.mpr fun t ht ↦ by rw [hobs t ht, add_sub_cancel_left]; exact hw t ht

/-- Extended-nonnegative-real Frobenius diameter of $U \subseteq \mathbb{R}^{n_y \times n_x}$,
equal to $\top$ when $U$ is unbounded and $0$ when $U$ has at most one element. -/
noncomputable def smeDiameter {nx ny : ℕ} (U : Set (Matrix (Fin ny) (Fin nx) ℝ)) : ℝ≥0∞ :=
  ⨆ Θ₁ ∈ U, ⨆ Θ₂ ∈ U, ENNReal.ofReal ‖Θ₁ - Θ₂‖

/-- Definitional unfolding of `ProbabilityTheory.smeDiameter`. -/
theorem smeDiameter_def {nx ny : ℕ} (U : Set (Matrix (Fin ny) (Fin nx) ℝ)) :
    smeDiameter U = ⨆ Θ₁ ∈ U, ⨆ Θ₂ ∈ U, ENNReal.ofReal ‖Θ₁ - Θ₂‖ := by rfl

/-- The Frobenius diameter of the empty set is zero. -/
@[simp]
theorem smeDiameter_empty {nx ny : ℕ} :
    smeDiameter (∅ : Set (Matrix (Fin ny) (Fin nx) ℝ)) = 0 := by simp [smeDiameter_def]

/-- Any pairwise Frobenius distance within $U$ is bounded above by `smeDiameter U`. -/
theorem ofReal_norm_sub_le_smeDiameter {nx ny : ℕ} {U : Set (Matrix (Fin ny) (Fin nx) ℝ)}
    {Θ₁ Θ₂ : Matrix (Fin ny) (Fin nx) ℝ} (h₁ : Θ₁ ∈ U) (h₂ : Θ₂ ∈ U) :
    ENNReal.ofReal ‖Θ₁ - Θ₂‖ ≤ smeDiameter U :=
  le_iSup₂_of_le Θ₁ h₁ (le_iSup₂_of_le Θ₂ h₂ le_rfl)

/-- `smeDiameter` is monotone under set inclusion. -/
theorem smeDiameter_mono {nx ny : ℕ} {U₁ U₂ : Set (Matrix (Fin ny) (Fin nx) ℝ)} (h : U₁ ⊆ U₂) :
    smeDiameter U₁ ≤ smeDiameter U₂ :=
  iSup₂_le fun _ h₁ ↦ iSup₂_le fun _ h₂ ↦ ofReal_norm_sub_le_smeDiameter (h h₁) (h h₂)

/-- For $\varrho \ge 0$, `smeDiameter U ≤ ENNReal.ofReal ϱ` holds iff every pair in $U$ lies
within Frobenius distance $\varrho$. -/
theorem smeDiameter_le_ofReal_iff {nx ny : ℕ} {U : Set (Matrix (Fin ny) (Fin nx) ℝ)} {ϱ : ℝ}
    (hϱ : 0 ≤ ϱ) :
    smeDiameter U ≤ ENNReal.ofReal ϱ ↔ ∀ Θ₁ ∈ U, ∀ Θ₂ ∈ U, ‖Θ₁ - Θ₂‖ ≤ ϱ := by
  rw [smeDiameter_def, iSup₂_le_iff]
  exact forall₂_congr fun _ _ ↦
    iSup₂_le_iff.trans (forall₂_congr fun _ _ ↦ ENNReal.ofReal_le_ofReal_iff hϱ)

/-- The Frobenius diameter of any singleton parameter set is zero. -/
@[simp]
theorem smeDiameter_singleton {nx ny : ℕ} (Θ : Matrix (Fin ny) (Fin nx) ℝ) :
    smeDiameter ({Θ} : Set (Matrix (Fin ny) (Fin nx) ℝ)) = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero, smeDiameter_le_ofReal_iff le_rfl]; intro Θ₁ h₁ Θ₂ h₂
  rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂, sub_self, norm_zero]

/-- For $\varrho \ge 0$, `ENNReal.ofReal ϱ < smeDiameter U` holds iff two matrices in $U$ are
separated by strictly more than $\varrho$ in Frobenius norm. -/
theorem ofReal_lt_smeDiameter_iff {nx ny : ℕ} {U : Set (Matrix (Fin ny) (Fin nx) ℝ)} {ϱ : ℝ}
    (hϱ : 0 ≤ ϱ) :
    ENNReal.ofReal ϱ < smeDiameter U ↔ ∃ Θ₁ ∈ U, ∃ Θ₂ ∈ U, ϱ < ‖Θ₁ - Θ₂‖ := by
  rw [← not_le, smeDiameter_le_ofReal_iff hϱ]; push Not; rfl

/-- **Point-estimator error bound**: if $\Theta_*, \hat{\Theta} \in U$ and `smeDiameter U ≤
ENNReal.ofReal ϱ` ($\varrho \ge 0$), then both the spectral and Frobenius norms of
$\hat{\Theta} - \Theta_*$ are at most $\varrho$. -/
theorem spectralNorm_sub_le_of_smeDiameter_le {nx ny : ℕ} {U : Set (Matrix (Fin ny) (Fin nx) ℝ)}
    {Θ_star Θ_hat : Matrix (Fin ny) (Fin nx) ℝ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (hstar : Θ_star ∈ U)
    (hhat : Θ_hat ∈ U) (hdiam : smeDiameter U ≤ ENNReal.ofReal ϱ) :
    Matrix.spectralNorm (Θ_hat - Θ_star) ≤ ‖Θ_hat - Θ_star‖ ∧ ‖Θ_hat - Θ_star‖ ≤ ϱ :=
  ⟨Matrix.spectralNorm_le_frobenius_norm (Θ_hat - Θ_star),
    (smeDiameter_le_ofReal_iff hϱ).mp hdiam Θ_hat hhat Θ_star hstar⟩

/-- **Convex unit-ray reduction**: if $\Theta_* \in U$, $U$ is convex, $\varrho > 0$, and
`ENNReal.ofReal ϱ < smeDiameter U`, then there exists $D$ with $\|D\|_F = 1$ and
$\Theta_* + (\varrho / 2) D \in U$. -/
theorem exists_unit_frobenius_ray_mem_of_lt_smeDiameter {nx ny : ℕ}
    {U : Set (Matrix (Fin ny) (Fin nx) ℝ)} {Θ_star : Matrix (Fin ny) (Fin nx) ℝ} {ϱ : ℝ}
    (hstar : Θ_star ∈ U) (hconv : Convex ℝ U) (hϱ : 0 < ϱ)
    (hdiam : ENNReal.ofReal ϱ < smeDiameter U) :
    ∃ D : Matrix (Fin ny) (Fin nx) ℝ, ‖D‖ = 1 ∧ Θ_star + (ϱ / 2) • D ∈ U := by
  obtain ⟨Θ₁, h₁, Θ₂, h₂, hgt⟩ := (ofReal_lt_smeDiameter_iff hϱ.le).mp hdiam
  obtain ⟨Θ, hΘ, hr_gt⟩ : ∃ Θ ∈ U, ϱ / 2 < ‖Θ - Θ_star‖ := by
    have htri : ‖Θ₁ - Θ₂‖ ≤ ‖Θ₁ - Θ_star‖ + ‖Θ₂ - Θ_star‖ := by
      rw [← sub_sub_sub_cancel_right Θ₁ Θ₂ Θ_star]; exact norm_sub_le _ _
    by_contra! hall; linarith [hall Θ₁ h₁, hall Θ₂ h₂]
  set r := ‖Θ - Θ_star‖; have hr_pos : 0 < r := by linarith
  set D : Matrix (Fin ny) (Fin nx) ℝ := r⁻¹ • (Θ - Θ_star)
  have hD_norm : ‖D‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne']
  set t : ℝ := (ϱ / 2) / r
  have ht_pos : 0 < t := div_pos (half_pos hϱ) hr_pos
  have ht_lt_one : t < 1 := (div_lt_one hr_pos).mpr hr_gt
  have hmem := hconv hstar hΘ (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  refine ⟨D, hD_norm, ?_⟩
  rwa [show (1 - t) • Θ_star + t • Θ = Θ_star + (ϱ / 2) • D by
    ext i j; simp [t, D, div_eq_mul_inv]; ring] at hmem

end UncertaintySetAndDiameter

/-! ### 2. Tight Boundary-Visiting Condition -/

section BoundaryVisiting

/-- Coordinatewise tight boundary-visiting condition on $[-w_{\max}, w_{\max}]^{n_y}$ with rate
$q_w : \mathbb{R} \to \mathbb{R}$. -/
def HasBoundaryVisiting {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)) (μ : Measure Ω) (w_max : ℝ) (q_w : ℝ → ℝ) : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → 0 < q_w ℓ ∧ ∀ (t : ℕ) (j : Fin ny),
    q_w ℓ ≤ μ.real {ω | (w t ω).ofLp j + w_max ≤ ℓ} ∧
      q_w ℓ ≤ μ.real {ω | w_max - (w t ω).ofLp j ≤ ℓ}

/-- Definitional unfolding of `ProbabilityTheory.HasBoundaryVisiting`. -/
theorem hasBoundaryVisiting_def {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)) (μ : Measure Ω) (w_max : ℝ) (q_w : ℝ → ℝ) :
    HasBoundaryVisiting w μ w_max q_w =
      (∀ ℓ : ℝ, 0 < ℓ → 0 < q_w ℓ ∧ ∀ (t : ℕ) (j : Fin ny),
        q_w ℓ ≤ μ.real {ω | (w t ω).ofLp j + w_max ≤ ℓ} ∧
          q_w ℓ ≤ μ.real {ω | w_max - (w t ω).ofLp j ≤ ℓ}) := by rfl

/-- Logical equivalence unfolding `ProbabilityTheory.HasBoundaryVisiting`. -/
@[simp, grind =]
theorem hasBoundaryVisiting_iff {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ : Measure Ω} {w_max : ℝ} {q_w : ℝ → ℝ} :
    HasBoundaryVisiting w μ w_max q_w ↔
      ∀ ℓ : ℝ, 0 < ℓ → 0 < q_w ℓ ∧ ∀ (t : ℕ) (j : Fin ny),
        q_w ℓ ≤ μ.real {ω | (w t ω).ofLp j + w_max ≤ ℓ} ∧
          q_w ℓ ≤ μ.real {ω | w_max - (w t ω).ofLp j ≤ ℓ} := by rfl

/-- Strict positivity of $q_w(\ell)$ for $\ell > 0$. -/
theorem HasBoundaryVisiting.pos {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ : Measure Ω} {w_max : ℝ} {q_w : ℝ → ℝ}
    (h : HasBoundaryVisiting w μ w_max q_w) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < q_w ℓ := (h ℓ hℓ).1

/-- Lower-boundary visiting probability bound at time $t$ and coordinate $j$. -/
theorem HasBoundaryVisiting.lower_visit {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ : Measure Ω} {w_max : ℝ} {q_w : ℝ → ℝ}
    (h : HasBoundaryVisiting w μ w_max q_w) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℕ) (j : Fin ny) :
    q_w ℓ ≤ μ.real {ω | (w t ω).ofLp j + w_max ≤ ℓ} := ((h ℓ hℓ).2 t j).1

/-- Upper-boundary visiting probability bound at time $t$ and coordinate $j$. -/
theorem HasBoundaryVisiting.upper_visit {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ : Measure Ω} {w_max : ℝ} {q_w : ℝ → ℝ}
    (h : HasBoundaryVisiting w μ w_max q_w) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℕ) (j : Fin ny) :
    q_w ℓ ≤ μ.real {ω | w_max - (w t ω).ofLp j ≤ ℓ} := ((h ℓ hℓ).2 t j).2

/-- On a probability space with $n_y > 0$, $q_w(\ell) \le 1$ for $\ell > 0$. -/
theorem HasBoundaryVisiting.q_le_one {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w_max : ℝ} {q_w : ℝ → ℝ} (h : HasBoundaryVisiting w μ w_max q_w) (hny : 0 < ny)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : q_w ℓ ≤ 1 :=
  (h.lower_visit hℓ 0 ⟨0, hny⟩).trans
    ((measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ)

/-- On a probability space with $n_y > 0$, $0 \le 1 - q_w(\ell)$ for $\ell > 0$. -/
theorem HasBoundaryVisiting.one_sub_nonneg {Ω : Type*} [MeasurableSpace Ω] {ny : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w_max : ℝ} {q_w : ℝ → ℝ} (h : HasBoundaryVisiting w μ w_max q_w) (hny : 0 < ny)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 ≤ 1 - q_w ℓ := sub_nonneg.mpr (h.q_le_one hny hℓ)

end BoundaryVisiting

/-! ### 3. Non-Asymptotic SME Diameter Bound under BMSB Excitation -/

section DiameterTailBound

private lemma frobenius_sq_eq_sum_sq {nx ny : ℕ} (A : Matrix (Fin ny) (Fin nx) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin ny, ∑ i : Fin nx, (A j i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq (A j i)).symm

private lemma continuous_ofLp_coord {d : ℕ} (j : Fin d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp j) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp j) =
    fun z ↦ ⟪EuclideanSpace.single j (1 : ℝ), z⟫_ℝ by
    ext z; simp [EuclideanSpace.single, PiLp.inner_apply]]
  exact continuous_const.inner continuous_id

private lemma exists_sphere_net_norm_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset E, (N : Set E) ⊆ sphere 0 1 ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E ∧
      ∀ w ∈ sphere (0 : E) 1, ∃ u ∈ N, ‖w - u‖ ≤ ε := by
  obtain ⟨N, hNsub, hNcov, hNcard⟩ := TauCeti.exists_finset_isCover_sphere (E := E)
    (η := ⟨ε, hε.le⟩) (fun h0 ↦ hε.ne' (congrArg NNReal.toReal h0))
  refine ⟨N, hNsub, hNcard, fun w hw ↦ ?_⟩
  obtain ⟨u, huN, hdist⟩ := hNcov hw
  refine ⟨u, Finset.mem_coe.mp huN, ?_⟩
  have hed : edist w u ≤ ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_eq_coe_nnreal hε.le]
    exact hdist
  rw [edist_dist, dist_eq_norm] at hed
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hed

private lemma coord_toEuclideanLin_sub_le {nx ny : ℕ}
    (D' D : Matrix (Fin ny) (Fin nx) ℝ) (z : EuclideanSpace ℝ (Fin nx)) (j : Fin ny) :
    |(D'.toEuclideanLin z).ofLp j - (D.toEuclideanLin z).ofLp j| ≤ ‖D' - D‖ * ‖z‖ := by
  have hcoord : |((D' - D).toEuclideanLin z).ofLp j| ≤ ‖(D' - D).toEuclideanLin z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ((D' - D).toEuclideanLin z) j
  rw [show (D'.toEuclideanLin z).ofLp j - (D.toEuclideanLin z).ofLp j =
    ((D' - D).toEuclideanLin z).ofLp j by simp [map_sub]]
  exact hcoord.trans ((Matrix.norm_toEuclideanLin_le_spectralNorm (D' - D) z).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm (D' - D)) (norm_nonneg z)))

private lemma exists_coord_ge_div_sqrt {ny : ℕ} (hny : 0 < ny)
    (v : EuclideanSpace ℝ (Fin ny)) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ ‖v‖) :
    ∃ j : Fin ny, c / Real.sqrt (ny : ℝ) ≤ |v.ofLp j| := by
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  by_contra! hlt
  have hsq_lt : ∀ j : Fin ny, (v.ofLp j) ^ 2 < c ^ 2 / (ny : ℝ) := fun j ↦ by
    have hj := pow_lt_pow_left₀ (hlt j) (abs_nonneg _) (by decide : 2 ≠ 0)
    rwa [sq_abs, div_pow, Real.sq_sqrt hny_pos.le] at hj
  have hsum_lt := Finset.sum_lt_sum_of_nonempty
    (⟨⟨0, hny⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin ny)).Nonempty) fun j _ ↦ hsq_lt j
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hny_pos.ne'] at hsum_lt
  have h1 : c ^ 2 ≤ ∑ j : Fin ny, (v.ofLp j) ^ 2 := by
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ hc0 hc 2
  linarith

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Set Ω) : 1 - μ.real Aᶜ ≤ μ.real A := by
  have huniv : (1 : ℝ≥0∞) ≤ μ A + μ Aᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self A]; exact measure_union_le A Aᶜ
  have hreal : (1 : ℝ) ≤ (μ A + μ Aᶜ).toReal := by
    simpa using ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ Aᶜ⟩) huniv
  rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)] at hreal
  dsimp only [Measure.real]; linarith

private lemma nonneg_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [SeminormedAddCommGroup E] {f : Ω → E} {c : ℝ}
    (hf : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ c) : 0 ≤ c :=
  let ⟨_, hω⟩ := hf.exists; (norm_nonneg _).trans hω

private lemma measureReal_biUnion_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} (T : ℕ) (hP : ∀ t, ∀ᵐ ω ∂μ, P t ω) :
    μ.real (⋃ t ∈ Finset.range T, {ω | ¬ P t ω}) = 0 := by
  have hnull : μ (⋃ t ∈ (Finset.range T : Set ℕ), {ω | ¬ P t ω}) = 0 :=
    (measure_biUnion_null_iff (Finset.range T).countable_toSet).mpr fun t _ ↦ ae_iff.mp (hP t)
  simpa only [measureReal_def, Finset.mem_coe, ENNReal.toReal_zero] using
    congrArg ENNReal.toReal hnull

private lemma sqrt_quad_smul_one {nx : ℕ} {v : EuclideanSpace ℝ (Fin nx)} {s : ℝ}
    (hv : ‖v‖ = 1) (hs : 0 ≤ s) :
    Real.sqrt ⟪v, ((s ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v⟫_ℝ = s := by
  rw [show ⟪v, ((s ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v⟫_ℝ = s ^ 2 by
    simp [Matrix.toEuclideanLin, real_inner_smul_right, hv], Real.sqrt_sq hs]

private lemma exp_nat_lt_two_pow {n : ℕ} (hn : n ≠ 0) : Real.exp n < (2.72 : ℝ) ^ n := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le hn
  rwa [← exp_natCast_mul, mul_one] at hpow

private lemma a2_gt_64_and_log {nx : ℕ} (hnx : 0 < nx) {s_x p_x x_max : ℝ}
    (hs : 0 < s_x) (hs_le : s_x ≤ x_max) (hp0 : 0 < p_x) (hp1 : p_x < 1) :
    let a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
    64 < a₂ ∧ 4 < Real.log (a₂ * (nx : ℝ)) := by
  dsimp only
  have ha₂ : 64 < 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hp2 : p_x ^ 2 < 1 := by nlinarith
    have hsx2 : s_x ^ 2 ≤ x_max ^ 2 := pow_le_pow_left₀ hs.le hs_le 2
    nlinarith [sq_pos_of_pos hs]
  have he4 : Real.exp 4 < 64 := lt_trans (by simpa using exp_nat_lt_two_pow (n := 4) (by decide))
    (by norm_num)
  refine ⟨ha₂, ?_⟩
  rw [← Real.log_exp 4]
  exact Real.log_lt_log (Real.exp_pos 4)
    (he4.trans (ha₂.trans_le (le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.mpr hnx))))

private lemma a4_gt_16_and_log {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {s_x p_x x_max : ℝ} (hs : 0 < s_x) (hs_le : s_x ≤ x_max) (hp0 : 0 < p_x) (hp1 : p_x < 1) :
    let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1
    16 < a₄ ∧ 2 < Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) ∧
      a₄ = 4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) := by
  dsimp only
  have hny1 : (1 : ℝ) ≤ ny := Nat.one_le_cast.mpr hny
  have hnx1 : (1 : ℝ) ≤ nx := Nat.one_le_cast.mpr hnx
  have hsqrt1 : 1 ≤ Real.sqrt (ny : ℝ) := by simpa using Real.sqrt_le_sqrt hny1
  have hxm : 0 < x_max := lt_of_lt_of_le hs hs_le
  have hraw : 16 < 4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) := by
    rw [show 4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) =
      16 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x) by field_simp [hs.ne', hp0.ne']; ring,
      lt_div_iff₀ (mul_pos hs hp0)]
    have h1 : s_x * p_x < s_x := mul_lt_of_lt_one_right hs hp1
    have h2 : s_x ≤ x_max * Real.sqrt (ny : ℝ) :=
      hs_le.trans (le_mul_of_one_le_right hxm.le hsqrt1)
    linarith
  have ha₄_eq : max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1 =
      4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4) := max_eq_left (by linarith)
  have he2 : Real.exp 2 < 16 := lt_trans (by simpa using exp_nat_lt_two_pow (n := 2) (by decide))
    (by norm_num)
  have hprod : 16 < max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1 *
      (nx : ℝ) * (ny : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hnx1 hny1)
      (by linarith : (0 : ℝ) ≤ max (4 * x_max * Real.sqrt (ny : ℝ) / (s_x * p_x / 4)) 1)
    rw [mul_one] at hm; rw [mul_assoc]; linarith
  refine ⟨by linarith, ?_, ha₄_eq⟩
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) (he2.trans hprod)

private lemma s_x_le_x_max_of_bmsb {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nx : ℕ} (hnx : 0 < nx) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {s_x p_x x_max : ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1
      ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) : s_x ≤ x_max := by
  let v₀ : EuclideanSpace ℝ (Fin nx) := EuclideanSpace.single ⟨0, hnx⟩ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hquad := sqrt_quad_smul_one hv₀ hs_x.le
  have hchern := hbmsb.measureReal_blockSum_le_quarter_le_exp 0 hv₀ 1
  set bad0 : Set Ω := {ω | ∑ j ∈ Finset.range 1, (1 / ((1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Icc 1 1, Set.indicator
        {ω' | Real.sqrt ⟪v₀, ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v₀⟫_ℝ ≤
          |⟪v₀, x (0 + j * 1 + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω) ≤
      (1 / 4 : ℝ) * ((1 : ℕ) : ℝ) * p_x}
  have hexp_lt : Real.exp (-((3 - Real.log 4) / 4) * ((1 : ℕ) : ℝ) * p_x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hlog4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    simp only [Nat.cast_one]; nlinarith [hbmsb.p_pos]
  have hnull_real : μ.real {ω | ¬ ‖x 1 ω‖ ≤ x_max} = 0 := by
    rw [measureReal_def, ae_iff.mp (hx_bound 1), ENNReal.toReal_zero]
  by_contra! hlt
  have hcov : (Set.univ : Set Ω) ⊆ {ω | ¬ ‖x 1 ω‖ ≤ x_max} ∪ bad0 := fun ω _ ↦ by
    by_cases hxω : ‖x 1 ω‖ ≤ x_max
    · right
      have hnot : ω ∉ {ω' | Real.sqrt
          ⟪v₀, ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin v₀⟫_ℝ ≤
            |⟪v₀, x 1 ω'⟫_ℝ|} := by
        simp only [Set.mem_ofPred_eq, hquad, not_le]
        exact (abs_real_inner_le_norm v₀ (x 1 ω)).trans_lt (by rw [hv₀, one_mul]; linarith)
      simp only [bad0, Set.mem_ofPred_eq, Finset.sum_range_one,
        show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl, Finset.sum_singleton,
        Nat.cast_one, div_one, one_mul, zero_add, Set.indicator_of_notMem hnot]
      linarith [hbmsb.p_pos]
    · exact Or.inl hxω
  have h1 : (1 : ℝ) ≤ μ.real ({ω | ¬ ‖x 1 ω‖ ≤ x_max} ∪ bad0) := by
    rw [← probReal_univ (μ := μ)]; exact measureReal_mono hcov (measure_ne_top μ _)
  linarith [h1.trans (measureReal_union_le _ _)]

private lemma m_ge_89_of_term3_lt_one {nx m T : ℕ} (hnx : 0 < nx) (hm : 1 ≤ m) (hT : m < T)
    {s_x p_x x_max : ℝ} (hs_x : 0 < s_x) (hs_le : s_x ≤ x_max) (hp0 : 0 < p_x) (hp1 : p_x < 1)
    {a₂ a₃ : ℝ} (ha₂_def : a₂ = 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) (ha₃_def : a₃ = p_x ^ 2 / 8)
    (ht3 : 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
      Real.log (a₂ * (nx : ℝ)) * a₂ ^ nx * Real.exp (-a₃ * (m : ℝ)) < 1) : 89 ≤ m ∧ 64 < a₂ := by
  obtain ⟨ha₂_gt, hlog_gt⟩ := a2_gt_64_and_log hnx hs_x hs_le hp0 hp1
  rw [← ha₂_def] at ha₂_gt hlog_gt; refine ⟨?_, ha₂_gt⟩
  have hTm_gt : 1 < (T : ℝ) / (m : ℝ) :=
    (one_lt_div (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))).mpr (Nat.cast_lt.mpr hT)
  have hnx_rpow : 1 ≤ (nx : ℝ) ^ (2.5 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hnx) (by norm_num)
  have ha₂_pow : 64 < a₂ ^ nx :=
    (show (64 : ℝ) < a₂ ^ 1 by simpa using ha₂_gt).trans_le (pow_le_pow_right₀ (by linarith) hnx)
  have hprod_gt : 139264 <
      544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) * a₂ ^ nx := by
    have h2 : 544 ≤ 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) := by nlinarith
    have h3 : 2176 ≤ 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
        Real.log (a₂ * (nx : ℝ)) := by nlinarith
    nlinarith
  have hexp_gt : 139264 < Real.exp (a₃ * (m : ℝ)) := by
    have hm2 := lt_trans (mul_lt_mul_of_pos_right hprod_gt (Real.exp_pos (-a₃ * (m : ℝ)))) ht3
    have hm3 := mul_lt_mul_of_pos_right hm2 (Real.exp_pos (a₃ * (m : ℝ)))
    rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hm3
  have hexp11 : Real.exp 11 < 139264 :=
    lt_trans (by simpa using exp_nat_lt_two_pow (n := 11) (by decide)) (by norm_num)
  have ha₃m_gt : 11 < a₃ * (m : ℝ) := Real.exp_lt_exp.mp (lt_trans hexp11 hexp_gt)
  have hm_real : (88 : ℝ) < (m : ℝ) := by
    rw [ha₃_def] at ha₃m_gt; have hp2_lt : p_x ^ 2 < 1 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact Nat.succ_le_of_lt (by exact_mod_cast hm_real)

private lemma block_partition_bounds {m T : ℕ} (hm89 : 89 ≤ m) (hT : m < T) :
    2 ≤ Nat.ceil ((T : ℝ) / (m : ℝ)) ∧ 44 ≤ (T - 1) / Nat.ceil ((T : ℝ) / (m : ℝ)) ∧
      (44 / 89 : ℝ) * (m : ℝ) ≤ (((T - 1) / Nat.ceil ((T : ℝ) / (m : ℝ)) : ℕ) : ℝ) ∧
      (Nat.ceil ((T : ℝ) / (m : ℝ)) : ℝ) < 2 * ((T : ℝ) / (m : ℝ)) ∧
      ∀ r < Nat.ceil ((T : ℝ) / (m : ℝ)),
        ∀ t ∈ Finset.Ico (1 + r * ((T - 1) / Nat.ceil ((T : ℝ) / (m : ℝ))))
            (1 + (r + 1) * ((T - 1) / Nat.ceil ((T : ℝ) / (m : ℝ)))), 1 ≤ t ∧ t < T := by
  set K := Nat.ceil ((T : ℝ) / (m : ℝ)); set L := (T - 1) / K
  have hm_pos : (0 : ℝ) < m := by positivity
  have hTm_gt : 1 < (T : ℝ) / (m : ℝ) := (one_lt_div hm_pos).mpr (Nat.cast_lt.mpr hT)
  have hK_ge2 : 2 ≤ K := by
    by_contra! hlt
    have hK_le1 : (K : ℝ) ≤ 1 := by exact_mod_cast (show K ≤ 1 by omega)
    linarith [Nat.le_ceil ((T : ℝ) / (m : ℝ))]
  have hK_lt : (K : ℝ) < (T : ℝ) / (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_lt2 : (K : ℝ) < 2 * ((T : ℝ) / (m : ℝ)) := by linarith
  have hKm_lt : (K - 1) * m < T := by
    have h1 : ((K - 1 : ℕ) : ℝ) < (T : ℝ) / (m : ℝ) := by rw [Nat.cast_sub (by omega)]; linarith
    exact_mod_cast (lt_div_iff₀ hm_pos).mp h1
  have hdiv : K * L + (T - 1) % K = T - 1 := Nat.div_add_mod (T - 1) K
  have hmod_lt : (T - 1) % K < K := Nat.mod_lt (T - 1) (by omega)
  have hKL_ge : (K - 1) * (m - 1) ≤ K * L := by
    have hsub : (K - 1) * m - (K - 1) = (K - 1) * (m - 1) := by
      cases m with | zero => omega | succ m' => simp [Nat.mul_succ]
    omega
  have h2L_ge : m - 1 ≤ 2 * L := Nat.le_of_mul_le_mul_left (calc
    K * (m - 1) ≤ (2 * (K - 1)) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
    _ = 2 * ((K - 1) * (m - 1)) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (K * L) := Nat.mul_le_mul_left 2 hKL_ge
    _ = K * (2 * L) := by ring) (by omega)
  have hL_real : (44 / 89 : ℝ) * (m : ℝ) ≤ (L : ℝ) := by
    have h2L_r : ((m - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast h2L_ge
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h2L_r
    linarith [show (89 : ℝ) ≤ m by exact_mod_cast hm89]
  refine ⟨hK_ge2, by omega, hL_real, hK_lt2, fun r hr t ht ↦ ?_⟩
  rcases Finset.mem_Ico.mp ht with ⟨ht_lo, ht_hi⟩
  have hKL_le : K * L ≤ T - 1 := Nat.mul_div_le (T - 1) K
  have hr1_le : (r + 1) * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
  exact ⟨by omega, by omega⟩

private lemma block_excitation_transfer {nx ny : ℕ}
    {B : Finset ℕ} (hB : 1 ≤ B.card) {z : ℕ → EuclideanSpace ℝ (Fin nx)}
    {s_x p_x x_max : ℝ} (hs_x : 0 < s_x) (hp0 : 0 < p_x) (hp1 : p_x < 1) (hxm : 0 < x_max)
    (hz_le : ∀ t ∈ B, ‖z t‖ ≤ x_max) {N_x : Finset (EuclideanSpace ℝ (Fin nx))}
    (hNx_cov : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin nx)) 1,
      ∃ v ∈ N_x, ‖w - v‖ ≤ s_x * p_x / (8 * x_max))
    (hNx_sum : ∀ v ∈ N_x, (1 / 4 : ℝ) * (B.card : ℝ) * p_x <
      ∑ t ∈ B, (if s_x ≤ |⟪v, z t⟫_ℝ| then (1 : ℝ) else 0)) :
    ∀ D : Matrix (Fin ny) (Fin nx) ℝ, ‖D‖ = 1 →
      ∃ t ∈ B, (5 / 4 : ℝ) * (s_x * p_x / 4) ≤ ‖D.toEuclideanLin (z t)‖ := by
  set a₁ := s_x * p_x / 4
  have hdir : ∀ u : EuclideanSpace ℝ (Fin nx),
      (7 / 4 : ℝ) * (B.card : ℝ) * a₁ ^ 2 * ‖u‖ ^ 2 ≤ ∑ t ∈ B, ⟪u, z t⟫_ℝ ^ 2 := fun u ↦ by
    by_cases hu0 : u = 0; · simp [hu0]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set w := ‖u‖⁻¹ • u
    have hw_sph : w ∈ sphere (0 : EuclideanSpace ℝ (Fin nx)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hu_pos).le, inv_mul_cancel₀ hu_pos.ne']
    obtain ⟨v, hvN, hwv⟩ := hNx_cov w hw_sph
    have hv_sum : (1 / 4 : ℝ) * (B.card : ℝ) * p_x * s_x ^ 2 < ∑ t ∈ B, ⟪v, z t⟫_ℝ ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right (hNx_sum v hvN) (sq_pos_of_pos hs_x)
      rw [Finset.sum_mul] at hmul; refine hmul.trans_le (Finset.sum_le_sum fun t _ ↦ ?_)
      split_ifs with hge
      · rw [one_mul, ← sq_abs (⟪v, z t⟫_ℝ)]; exact pow_le_pow_left₀ hs_x.le hge 2
      · rw [zero_mul]; exact sq_nonneg _
    have hpt : ∀ t ∈ B,
        (1 / 2 : ℝ) * ⟪v, z t⟫_ℝ ^ 2 - s_x ^ 2 * p_x ^ 2 / 64 ≤ ⟪w, z t⟫_ℝ ^ 2 := fun t ht ↦ by
      have hcs : |⟪v - w, z t⟫_ℝ| ≤ (s_x * p_x / (8 * x_max)) * x_max :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [norm_sub_rev]; exact mul_le_mul hwv (hz_le t ht) (norm_nonneg _) (by positivity))
      have hcs_sq : ⟪v - w, z t⟫_ℝ ^ 2 ≤ s_x ^ 2 * p_x ^ 2 / 64 := by
        rw [← sq_abs, ← show ((s_x * p_x / (8 * x_max)) * x_max) ^ 2 = s_x ^ 2 * p_x ^ 2 / 64 by
          field_simp [hxm.ne']; ring]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [show ⟪v, z t⟫_ℝ = ⟪w, z t⟫_ℝ + ⟪v - w, z t⟫_ℝ by rw [inner_sub_left]; ring]
      nlinarith only [hcs_sq, sq_nonneg (⟪w, z t⟫_ℝ - ⟪v - w, z t⟫_ℝ)]
    have hw_lb : (7 / 4 : ℝ) * (B.card : ℝ) * a₁ ^ 2 ≤ ∑ t ∈ B, ⟪w, z t⟫_ℝ ^ 2 := by
      have hsum_pt := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_pt
      have hp_sq : p_x ^ 2 ≤ p_x := by nlinarith
      have hdeg3 : (B.card : ℝ) * s_x ^ 2 * p_x ^ 2 ≤ (B.card : ℝ) * p_x * s_x ^ 2 :=
        (mul_le_mul_of_nonneg_left hp_sq
          (mul_nonneg (Nat.cast_nonneg B.card) (sq_nonneg s_x))).trans_eq (by ring)
      have h_alg : (7 / 4 : ℝ) * (B.card : ℝ) * a₁ ^ 2 =
          (1 / 8 : ℝ) * ((B.card : ℝ) * s_x ^ 2 * p_x ^ 2) -
            (B.card : ℝ) * (s_x ^ 2 * p_x ^ 2 / 64) := by dsimp only [a₁]; ring
      linarith
    have hsum_scale : ∑ t ∈ B, ⟪u, z t⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ∑ t ∈ B, ⟪w, z t⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      conv_lhs => rw [show u = ‖u‖ • w by simp [w, smul_smul, mul_inv_cancel₀ hu_pos.ne'],
        real_inner_smul_left]
      ring
    rw [hsum_scale]; nlinarith [sq_nonneg ‖u‖]
  intro D hD
  let rowD : Fin ny → EuclideanSpace ℝ (Fin nx) := fun j ↦ WithLp.toLp 2 (D j)
  have hrow_inner : ∀ (t : ℕ) (j : Fin ny), (D.toEuclideanLin (z t)).ofLp j = ⟪rowD j, z t⟫_ℝ :=
    fun t j ↦ by
      simp only [rowD, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hrow_norm_sum : ∑ j : Fin ny, ‖rowD j‖ ^ 2 = 1 := by
    rw [show ∑ j : Fin ny, ‖rowD j‖ ^ 2 = ‖D‖ ^ 2 by
      rw [frobenius_sq_eq_sum_sq]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp [rowD, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs], hD, one_pow]
  have hsum_D : (7 / 4 : ℝ) * (B.card : ℝ) * a₁ ^ 2 ≤ ∑ t ∈ B, ‖D.toEuclideanLin (z t)‖ ^ 2 := by
    have hswap : ∑ t ∈ B, ‖D.toEuclideanLin (z t)‖ ^ 2 =
        ∑ j : Fin ny, ∑ t ∈ B, ⟪rowD j, z t⟫_ℝ ^ 2 := by
      rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, hrow_inner]
    rw [hswap, ← mul_one ((7 / 4 : ℝ) * (B.card : ℝ) * a₁ ^ 2), ← hrow_norm_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hdir (rowD j)
  by_contra! hall
  have hsum_lt := Finset.sum_lt_sum_of_nonempty
    (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)) fun t ht ↦
    pow_lt_pow_left₀ (hall t ht) (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  have : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have : 0 < a₁ ^ 2 := sq_pos_of_pos (by dsimp only [a₁]; positivity)
  nlinarith

private lemma smeDiameter_le_of_unit_excited {nx ny T : ℕ} (hny : 0 < ny)
    {z : ℕ → EuclideanSpace ℝ (Fin nx)} {y_traj : ℕ → EuclideanSpace ℝ (Fin ny)}
    {w_max a₁ : ℝ} (hw_nn : 0 ≤ w_max) (ha₁ : 0 < a₁)
    (hexc : ∀ D : Matrix (Fin ny) (Fin nx) ℝ, ‖D‖ = 1 →
      ∃ t < T, (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (z t)‖) :
    smeDiameter (smeUncertaintySet z y_traj w_max T) ≤
      ENNReal.ofReal (2 * Real.sqrt (ny : ℝ) * w_max / a₁) := by
  have hsqrt_pos : 0 < Real.sqrt (ny : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hny)
  rw [smeDiameter_le_ofReal_iff (by positivity)]; intro Θ₁ h₁ Θ₂ h₂
  by_cases hsub : Θ₁ - Θ₂ = 0; · rw [hsub, norm_zero]; positivity
  have hr_pos : 0 < ‖Θ₁ - Θ₂‖ := norm_pos_iff.mpr hsub
  set D : Matrix (Fin ny) (Fin nx) ℝ := ‖Θ₁ - Θ₂‖⁻¹ • (Θ₁ - Θ₂)
  obtain ⟨t, htT, hDt⟩ := hexc D (by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne'])
  obtain ⟨j, hj⟩ := exists_coord_ge_div_sqrt hny (D.toEuclideanLin (z t)) (by positivity) hDt
  have h1j := (mem_smeUncertaintySet_iff_abs_le hw_nn).mp h₁ t htT j
  have h2j := (mem_smeUncertaintySet_iff_abs_le hw_nn).mp h₂ t htT j
  have hdiff_le : |((Θ₁ - Θ₂).toEuclideanLin (z t)).ofLp j| ≤ 2 * w_max := by
    rw [show ((Θ₁ - Θ₂).toEuclideanLin (z t)).ofLp j = (y_traj t - Θ₂.toEuclideanLin (z t)).ofLp j -
      (y_traj t - Θ₁.toEuclideanLin (z t)).ofLp j by
      simp only [map_sub, LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply]; ring]
    exact (abs_sub _ _).trans (by linarith)
  have hscale : ‖Θ₁ - Θ₂‖ * |(D.toEuclideanLin (z t)).ofLp j| =
      |((Θ₁ - Θ₂).toEuclideanLin (z t)).ofLp j| := by
    conv_rhs => rw [show Θ₁ - Θ₂ = ‖Θ₁ - Θ₂‖ • D by
      simp [D, smul_smul, mul_inv_cancel₀ hr_pos.ne'], map_smul, LinearMap.smul_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
  have hprod : ‖Θ₁ - Θ₂‖ * ((5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ)) ≤ 2 * w_max :=
    (mul_le_mul_of_nonneg_left hj hr_pos.le).trans (hscale.trans_le hdiff_le)
  have h54 : ‖Θ₁ - Θ₂‖ ≤ (8 / 5 : ℝ) * (Real.sqrt (ny : ℝ) * w_max / a₁) :=
    ((le_div_iff₀ (by positivity)).mpr hprod).trans_eq (by
      field_simp [ha₁.ne', hsqrt_pos.ne']; ring)
  rw [show 2 * Real.sqrt (ny : ℝ) * w_max / a₁ = 2 * (Real.sqrt (ny : ℝ) * w_max / a₁) by ring]
  linarith [show 0 ≤ Real.sqrt (ny : ℝ) * w_max / a₁ by positivity]

private def smeCell {Ω : Type*} {nx ny : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (D : Matrix (Fin ny) (Fin nx) ℝ) (a₁ : ℝ) (t₀ t : ℕ) (j : Fin ny) (sgn : Bool) : Set Ω :=
  ({ω | (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x t ω)‖} ∩
      ⋂ s ∈ Finset.Ico t₀ t, {ω | ¬ (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x s ω)‖}) ∩
    ({ω | (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) ≤ |(D.toEuclideanLin (x t ω)).ofLp j|} ∩
      ⋂ j' ∈ Finset.univ.filter (· < j),
        {ω | ¬ (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) ≤ |(D.toEuclideanLin (x t ω)).ofLp j'|}) ∩
    if sgn then {ω | 0 ≤ (D.toEuclideanLin (x t ω)).ofLp j}
    else {ω | (D.toEuclideanLin (x t ω)).ofLp j < 0}

private def smeBlockFail {Ω : Type*} {nx ny : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)) (D : Matrix (Fin ny) (Fin nx) ℝ)
    (a₁ w_max ℓ₀ : ℝ) (L r : ℕ) : Set Ω :=
  ⋃ q ∈ (Finset.Ico (1 + r * L) (1 + (r + 1) * L)) ×ˢ
      ((Finset.univ : Finset (Fin ny)) ×ˢ (Finset.univ : Finset Bool)),
    smeCell x D a₁ (1 + r * L) q.1 q.2.1 q.2.2 ∩
      if q.2.2 then {ω | ℓ₀ < (w q.1 ω).ofLp q.2.1 + w_max}
      else {ω | ℓ₀ < w_max - (w q.1 ω).ofLp q.2.1}

private lemma measurableSet_smeCell {Ω : Type*} {m₀ : MeasurableSpace Ω} {nx ny : ℕ}
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    (hx : StronglyAdapted ℱ x) (D : Matrix (Fin ny) (Fin nx) ℝ) (a₁ : ℝ)
    (t₀ t : ℕ) (j : Fin ny) (sgn : Bool) : MeasurableSet[ℱ t] (smeCell x D a₁ t₀ t j sgn) := by
  have hD : Continuous (LinearMap.toContinuousLinearMap D.toEuclideanLin) :=
    ContinuousLinearMap.continuous _
  have hhit : ∀ s, MeasurableSet[ℱ s] {ω | (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x s ω)‖} := fun s ↦
    measurableSet_le measurable_const ((continuous_norm.comp hD).measurable.comp (hx s).measurable)
  have hcoord : ∀ j' : Fin ny,
      MeasurableSet[ℱ t] {ω | (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) ≤
        |(D.toEuclideanLin (x t ω)).ofLp j'|} := fun j' ↦
    measurableSet_le measurable_const
      ((continuous_abs.comp ((continuous_ofLp_coord j').comp hD)).measurable.comp (hx t).measurable)
  have hfh := (hhit t).inter <| (Finset.Ico t₀ t).measurableSet_biInter fun s hs ↦
    (ℱ.mono (Finset.mem_Ico.mp hs).2.le _ (hhit s)).compl
  have hfc := (hcoord j).inter <| (Finset.univ.filter (· < j)).measurableSet_biInter fun j' _ ↦
    (hcoord j').compl
  have hDx : Measurable[ℱ t] (fun ω ↦ (D.toEuclideanLin (x t ω)).ofLp j) :=
    ((continuous_ofLp_coord j).comp hD).measurable.comp (hx t).measurable
  cases sgn <;> simp only [smeCell, ite_true, Bool.false_eq_true, ite_false]
  · exact (hfh.inter hfc).inter (measurableSet_lt hDx measurable_const)
  · exact (hfh.inter hfc).inter (measurableSet_le measurable_const hDx)

private lemma measurableSet_comap_surv {Ω : Type*} {ny : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)) (w_max ℓ₀ : ℝ) (t : ℕ) (j : Fin ny) (sgn : Bool) :
    MeasurableSet[MeasurableSpace.comap (w t) inferInstance]
      (if sgn then {ω | ℓ₀ < (w t ω).ofLp j + w_max}
      else {ω | ℓ₀ < w_max - (w t ω).ofLp j}) := by
  cases sgn
  · exact ⟨{u : EuclideanSpace ℝ (Fin ny) | ℓ₀ < w_max - u.ofLp j},
      measurableSet_lt measurable_const (measurable_const.sub (continuous_ofLp_coord j).measurable),
      rfl⟩
  · exact ⟨{u : EuclideanSpace ℝ (Fin ny) | ℓ₀ < u.ofLp j + w_max},
      measurableSet_lt measurable_const (((continuous_ofLp_coord j).measurable).add_const w_max),
      rfl⟩

private lemma measurableSet_smeBlockFail {Ω : Type*} {m₀ : MeasurableSpace Ω} {nx ny : ℕ}
    {ℱ : Filtration ℕ m₀} {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)}
    (hx : StronglyAdapted ℱ x) (hw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (D : Matrix (Fin ny) (Fin nx) ℝ) (a₁ w_max ℓ₀ : ℝ) (L r : ℕ) :
    MeasurableSet[ℱ (1 + (r + 1) * L)] (smeBlockFail x w D a₁ w_max ℓ₀ L r) := by
  refine Finset.measurableSet_biUnion _ fun q hq ↦ ?_
  have ht1 : q.1 + 1 ≤ 1 + (r + 1) * L := (Finset.mem_Ico.mp (Finset.mem_product.mp hq).1).2
  rcases measurableSet_comap_surv w w_max ℓ₀ q.1 q.2.1 q.2.2 with ⟨U, hU, hpre⟩
  refine (ℱ.mono (Nat.le_of_succ_le ht1) _
    (measurableSet_smeCell hx D a₁ (1 + r * L) q.1 q.2.1 q.2.2)).inter ?_
  rw [← hpre]; exact ℱ.mono ht1 _ ((hw q.1).measurable hU)

private lemma condExp_smeBlockFail_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nx ny : ℕ} (hny : 0 < ny) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)}
    (hx : StronglyAdapted ℱ x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    {w_max : ℝ} {q_w : ℝ → ℝ} (hbv : HasBoundaryVisiting w μ w_max q_w)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (D : Matrix (Fin ny) (Fin nx) ℝ) (a₁ : ℝ) (L r : ℕ) :
    μ[(smeBlockFail x w D a₁ w_max ℓ₀ L r).indicator (fun _ ↦ (1 : ℝ)) | ℱ (1 + r * L)] ≤ᵐ[μ]
      fun _ ↦ 1 - q_w ℓ₀ := by
  classical
  set Q := (Finset.Ico (1 + r * L) (1 + (r + 1) * L)) ×ˢ
    ((Finset.univ : Finset (Fin ny)) ×ˢ (Finset.univ : Finset Bool))
  let survS : ℕ × Fin ny × Bool → Set Ω := fun q ↦
    if q.2.2 then {ω | ℓ₀ < (w q.1 ω).ofLp q.2.1 + w_max}
    else {ω | ℓ₀ < w_max - (w q.1 ω).ofLp q.2.1}
  let cellFn : ℕ × Fin ny × Bool → Ω → ℝ := fun q ↦
    (smeCell x D a₁ (1 + r * L) q.1 q.2.1 q.2.2).indicator (fun _ ↦ (1 : ℝ))
  let survFn : ℕ × Fin ny × Bool → Ω → ℝ := fun q ↦ (survS q).indicator (fun _ ↦ (1 : ℝ))
  have hcell_m : ∀ q : ℕ × Fin ny × Bool,
      MeasurableSet[ℱ q.1] (smeCell x D a₁ (1 + r * L) q.1 q.2.1 q.2.2) := fun q ↦
    measurableSet_smeCell hx D a₁ (1 + r * L) q.1 q.2.1 q.2.2
  have hcell_int : ∀ q : ℕ × Fin ny × Bool, Integrable (cellFn q) μ := fun q ↦
    (integrable_const (1 : ℝ)).indicator (ℱ.le q.1 _ (hcell_m q))
  have hsurv_m0 : ∀ q : ℕ × Fin ny × Bool, MeasurableSet[m₀] (survS q) := fun q ↦ by
    rcases measurableSet_comap_surv w w_max ℓ₀ q.1 q.2.1 q.2.2 with ⟨U, hU, hpre⟩
    dsimp only [survS]; rw [← hpre]; exact ℱ.le (q.1 + 1) _ ((hw_meas q.1).measurable hU)
  have hprod_int : ∀ q : ℕ × Fin ny × Bool, Integrable (cellFn q * survFn q) μ := fun q ↦ by
    have heq : cellFn q * survFn q =
        (smeCell x D a₁ (1 + r * L) q.1 q.2.1 q.2.2 ∩ survS q).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : ω ∈ smeCell x D a₁ (1 + r * L) q.1 q.2.1 q.2.2 <;>
        by_cases h2 : ω ∈ survS q <;> simp [cellFn, survFn, h1, h2]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator ((ℱ.le q.1 _ (hcell_m q)).inter (hsurv_m0 q))
  have hq_cond : ∀ q ∈ Q, μ[cellFn q * survFn q | ℱ (1 + r * L)] ≤ᵐ[μ]
      (1 - q_w ℓ₀) • μ[cellFn q | ℱ (1 + r * L)] := fun q hq ↦ by
    have ht_lo : 1 + r * L ≤ q.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hq).1).1
    have hmw_le : MeasurableSpace.comap (w q.1) inferInstance ≤ m₀ :=
      fun _ ⟨U, hU, hpre⟩ ↦ hpre ▸ ℱ.le (q.1 + 1) _ ((hw_meas q.1).measurable hU)
    have hsurv_sm : StronglyMeasurable[MeasurableSpace.comap (w q.1) inferInstance] (survFn q) :=
      stronglyMeasurable_const.indicator (measurableSet_comap_surv w w_max ℓ₀ q.1 q.2.1 q.2.2)
    have hindep_eq := MeasureTheory.condExp_indep_eq hmw_le (ℱ.le q.1) hsurv_sm (hw_indep q.1)
    have hint_le : ∫ ω, survFn q ω ∂μ ≤ 1 - q_w ℓ₀ := by
      rw [show survFn q = (survS q).indicator 1 from rfl, integral_indicator_one (hsurv_m0 q)]
      have h1 : μ.real (survS q) + μ.real (survS q)ᶜ = 1 := by
        have hadd := measure_add_measure_compl (μ := μ) (hsurv_m0 q)
        rw [measure_univ] at hadd
        have hr := congrArg ENNReal.toReal hadd
        rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
          ENNReal.toReal_one] at hr
      cases hsgn : q.2.2
      · have hc : (survS q)ᶜ = {ω | w_max - (w q.1 ω).ofLp q.2.1 ≤ ℓ₀} := by
          ext ω; simp [survS, hsgn]
        rw [hc] at h1; linarith [hbv.upper_visit hℓ₀ q.1 q.2.1]
      · have hc : (survS q)ᶜ = {ω | (w q.1 ω).ofLp q.2.1 + w_max ≤ ℓ₀} := by
          ext ω; simp [survS, hsgn]
        rw [hc] at h1; linarith [hbv.lower_visit hℓ₀ q.1 q.2.1]
    have hstep_t : μ[cellFn q * survFn q | ℱ q.1] ≤ᵐ[μ] (1 - q_w ℓ₀) • cellFn q := by
      have hsm : StronglyMeasurable[ℱ q.1] (cellFn q) :=
        stronglyMeasurable_const.indicator (hcell_m q)
      have hsurv_int : Integrable (survFn q) μ :=
        (integrable_const (1 : ℝ)).indicator (hsurv_m0 q)
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm (hprod_int q) hsurv_int,
        hindep_eq] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.smul_apply, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hint_le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have htower1 :=
      condExp_condExp_of_le (μ := μ) (ℱ.mono ht_lo) (ℱ.le q.1) (f := cellFn q * survFn q)
    have hmono := condExp_mono (m := ℱ (1 + r * L)) (integrable_condExp (μ := μ) (m := ℱ q.1))
      ((hcell_int q).smul (1 - q_w ℓ₀)) hstep_t
    filter_upwards [htower1.symm, hmono, condExp_smul (1 - q_w ℓ₀) (cellFn q) (ℱ (1 + r * L))]
      with ω h1 h2 h3
    rw [h1]; exact h2.trans_eq h3
  have hpt_ind : ∀ ω, (smeBlockFail x w D a₁ w_max ℓ₀ L r).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (∑ q ∈ Q, cellFn q * survFn q) ω := fun ω ↦ by
    rw [Finset.sum_apply]
    have hnn : ∀ q ∈ Q, 0 ≤ (cellFn q * survFn q) ω := fun q _ ↦ mul_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    by_cases hmem : ω ∈ smeBlockFail x w D a₁ w_max ℓ₀ L r
    · rw [Set.indicator_of_mem hmem]
      rcases Set.mem_iUnion₂.mp hmem with ⟨q₀, hq₀, hω₀⟩
      rw [← show (cellFn q₀ * survFn q₀) ω = 1 by
        simp [cellFn, survFn, survS, Set.indicator_of_mem hω₀.1, Set.indicator_of_mem hω₀.2]]
      exact Finset.single_le_sum hnn hq₀
    · rw [Set.indicator_of_notMem hmem]; exact Finset.sum_nonneg hnn
  have hcell_sum_le_one : ∀ ω, (∑ q ∈ Q, cellFn q) ω ≤ 1 := fun ω ↦ by
    rw [Finset.sum_apply]
    have huniq : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
        ω ∈ smeCell x D a₁ (1 + r * L) q₁.1 q₁.2.1 q₁.2.2 →
        ω ∈ smeCell x D a₁ (1 + r * L) q₂.1 q₂.2.1 q₂.2.2 → q₁ = q₂ := by
      intro ⟨t₁, j₁, b₁⟩ hq₁ ⟨t₂, j₂, b₂⟩ hq₂ hω₁ hω₂
      have ht₁ := (Finset.mem_Ico.mp (Finset.mem_product.mp hq₁).1).1
      have ht₂ := (Finset.mem_Ico.mp (Finset.mem_product.mp hq₂).1).1
      have ht_eq : t₁ = t₂ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Set.mem_iInter₂.mp hω₂.1.1.2 t₁ (Finset.mem_Ico.mpr ⟨ht₁, hlt⟩)) hω₁.1.1.1
        · exact (Set.mem_iInter₂.mp hω₁.1.1.2 t₂ (Finset.mem_Ico.mpr ⟨ht₂, hgt⟩)) hω₂.1.1.1
      subst ht_eq
      have hj_eq : j₁ = j₂ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Set.mem_iInter₂.mp hω₂.1.2.2 j₁ (by simp [hlt])) hω₁.1.2.1
        · exact (Set.mem_iInter₂.mp hω₁.1.2.2 j₂ (by simp [hgt])) hω₂.1.2.1
      subst hj_eq
      cases b₁ <;> cases b₂ <;> simp only [smeCell, ite_true, Bool.false_eq_true, ite_false,
        Set.mem_inter_iff, Set.mem_ofPred_eq] at hω₁ hω₂
      · rfl
      · exact False.elim (not_lt_of_ge hω₂.2 hω₁.2)
      · exact False.elim (not_lt_of_ge hω₁.2 hω₂.2)
      · rfl
    by_cases hex : ∃ q ∈ Q, ω ∈ smeCell x D a₁ (1 + r * L) q.1 q.2.1 q.2.2
    · rcases hex with ⟨q₀, hq₀, hω₀⟩
      rw [Finset.sum_eq_single q₀
        (fun b hbs hbne ↦ Set.indicator_of_notMem (fun hωb ↦ hbne (huniq b hbs q₀ hq₀ hωb hω₀)) _)
        (fun hnot ↦ False.elim (hnot hq₀))]
      exact (Set.indicator_of_mem hω₀ _).le
    · push Not at hex
      rw [Finset.sum_eq_zero fun q hq ↦ Set.indicator_of_notMem (hex q hq) _]; norm_num
  have hint_sum : ∀ f : ℕ × Fin ny × Bool → Ω → ℝ,
      (∀ q ∈ Q, Integrable (f q) μ) → Integrable (∑ q ∈ Q, f q) μ := fun f hf ↦
    Finset.sum_induction f (fun g ↦ Integrable g μ) (fun _ _ ↦ Integrable.add)
      (integrable_zero _ _ _) hf
  have hbf_int : Integrable
      ((smeBlockFail x w D a₁ w_max ℓ₀ L r).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator
      (ℱ.le _ _ (measurableSet_smeBlockFail hx hw_meas D a₁ w_max ℓ₀ L r))
  have hmono1 := condExp_mono (m := ℱ (1 + r * L)) hbf_int
    (hint_sum _ fun q _ ↦ hprod_int q) (ae_of_all _ hpt_ind)
  have hsum_cond_le : ∀ᵐ ω ∂μ, (∑ q ∈ Q, (μ[cellFn q * survFn q | ℱ (1 + r * L)]) ω) ≤
      (1 - q_w ℓ₀) * (∑ q ∈ Q, (μ[cellFn q | ℱ (1 + r * L)]) ω) := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ q ∈ (Q : Set (ℕ × Fin ny × Bool)),
        (μ[cellFn q * survFn q | ℱ (1 + r * L)]) ω ≤
          (1 - q_w ℓ₀) * (μ[cellFn q | ℱ (1 + r * L)]) ω := by
      rw [ae_ball_iff Q.countable_toSet]; intro q hq
      filter_upwards [hq_cond q hq] with ω hω
      simpa only [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hae_all] with ω hω
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q hq ↦ hω q hq
  have hcell_cond_le_one : μ[∑ q ∈ Q, cellFn q | ℱ (1 + r * L)] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hc := condExp_mono (m := ℱ (1 + r * L))
      (hint_sum _ fun q _ ↦ hcell_int q) (integrable_const (1 : ℝ)) (ae_of_all _ hcell_sum_le_one)
    rwa [condExp_const (ℱ.le _)] at hc
  filter_upwards [hmono1, condExp_finsetSum (s := Q) (fun q _ ↦ hprod_int q) (ℱ (1 + r * L)),
    hsum_cond_le, condExp_finsetSum (s := Q) (fun q _ ↦ hcell_int q) (ℱ (1 + r * L)),
    hcell_cond_le_one] with ω h1 h2 h3 h4 h5
  rw [show ∑ q ∈ Q, (μ[cellFn q | ℱ (1 + r * L)]) ω =
    (μ[∑ q ∈ Q, cellFn q | ℱ (1 + r * L)]) ω by rw [h4, Finset.sum_apply]] at h3
  exact (h1.trans_eq (by rw [h2, Finset.sum_apply])).trans
    (h3.trans ((mul_le_mul_of_nonneg_left h5 (hbv.one_sub_nonneg hny hℓ₀)).trans_eq (mul_one _)))

private lemma measureReal_iInter_smeBlockFail_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nx ny : ℕ} (hny : 0 < ny) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin ny)}
    (hx : StronglyAdapted ℱ x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    {w_max : ℝ} {q_w : ℝ → ℝ} (hbv : HasBoundaryVisiting w μ w_max q_w)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (D : Matrix (Fin ny) (Fin nx) ℝ) (a₁ : ℝ) (L K : ℕ) :
    μ.real (⋂ r ∈ Finset.range K, smeBlockFail x w D a₁ w_max ℓ₀ L r) ≤ (1 - q_w ℓ₀) ^ K := by
  let indR : ℕ → Ω → ℝ := fun r ↦
    (smeBlockFail x w D a₁ w_max ℓ₀ L r).indicator (fun _ ↦ (1 : ℝ))
  have hindR_meas : ∀ r, StronglyMeasurable[ℱ (1 + (r + 1) * L)] (indR r) := fun r ↦
    stronglyMeasurable_const.indicator (measurableSet_smeBlockFail hx hw_meas D a₁ w_max ℓ₀ L r)
  have hindR_Icc : ∀ r ω, indR r ω ∈ Set.Icc (0 : ℝ) 1 := fun r ω ↦ by
    by_cases h : ω ∈ smeBlockFail x w D a₁ w_max ℓ₀ L r <;> simp [indR, h]
  have hprod_Icc : ∀ n ω, (∏ r ∈ Finset.range n, indR r ω) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro ω; rw [Finset.prod_range_succ]
      exact ⟨mul_nonneg (ih ω).1 (hindR_Icc m ω).1,
        (mul_le_mul (ih ω).2 (hindR_Icc m ω).2 (hindR_Icc m ω).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hind_prod : ∀ k : ℕ, ∫ ω, (∏ r ∈ Finset.range k, indR r ω) ∂μ ≤ (1 - q_w ℓ₀) ^ k := by
    intro k; induction k with
    | zero => simp [probReal_univ]
    | succ n ih =>
      let F : Ω → ℝ := fun ω ↦ ∏ r ∈ Finset.range n, indR r ω
      have hF_meas : StronglyMeasurable[ℱ (1 + n * L)] F :=
        Finset.stronglyMeasurable_fun_prod _ fun r hr ↦
          (hindR_meas r).mono (ℱ.mono (by have := Finset.mem_range.mp hr; nlinarith))
      have hF_int : Integrable F μ :=
        Integrable.of_mem_Icc 0 1 (hF_meas.mono (ℱ.le _)).aemeasurable (ae_of_all _ (hprod_Icc n))
      have hG_int : Integrable (indR n) μ :=
        Integrable.of_mem_Icc 0 1 ((hindR_meas n).mono (ℱ.le _)).aemeasurable
          (ae_of_all _ (hindR_Icc n))
      have hFG_int : Integrable (F * indR n) μ := Integrable.of_mem_Icc 0 1
        ((hF_meas.mono (ℱ.le _)).mul ((hindR_meas n).mono (ℱ.le _))).aemeasurable
        (ae_of_all _ fun ω ↦ ⟨mul_nonneg (hprod_Icc n ω).1 (hindR_Icc n ω).1,
          (mul_le_mul (hprod_Icc n ω).2 (hindR_Icc n ω).2 (hindR_Icc n ω).1
            zero_le_one).trans_eq (one_mul 1)⟩)
      rw [show (fun ω ↦ ∏ r ∈ Finset.range (n + 1), indR r ω) = F * indR n by
        ext ω; simp [F, Finset.prod_range_succ], ← integral_condExp (ℱ.le (1 + n * L))]
      have hstep : μ[F * indR n | ℱ (1 + n * L)] ≤ᵐ[μ] fun ω ↦ (1 - q_w ℓ₀) * F ω := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hF_meas hFG_int hG_int,
          condExp_smeBlockFail_le hny hx hw_meas hw_indep hbv hℓ₀ D a₁ L n] with ω h1 h2
        rw [h1, Pi.mul_apply, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (hprod_Icc n ω).1
      calc ∫ ω, (μ[F * indR n | ℱ (1 + n * L)]) ω ∂μ
          ≤ ∫ ω, (1 - q_w ℓ₀) * F ω ∂μ :=
            integral_mono_ae integrable_condExp (hF_int.const_mul _) hstep
        _ = (1 - q_w ℓ₀) * ∫ ω, F ω ∂μ := integral_const_mul _ _
        _ ≤ (1 - q_w ℓ₀) * (1 - q_w ℓ₀) ^ n :=
            mul_le_mul_of_nonneg_left ih (hbv.one_sub_nonneg hny hℓ₀)
        _ = (1 - q_w ℓ₀) ^ (n + 1) := by rw [pow_succ']
  have hE_meas : MeasurableSet[m₀] (⋂ r ∈ Finset.range K, smeBlockFail x w D a₁ w_max ℓ₀ L r) :=
    (Finset.range K).measurableSet_biInter fun r _ ↦
      ℱ.le _ _ (measurableSet_smeBlockFail hx hw_meas D a₁ w_max ℓ₀ L r)
  have hind_eq : (⋂ r ∈ Finset.range K, smeBlockFail x w D a₁ w_max ℓ₀ L r).indicator
      (1 : Ω → ℝ) = fun ω ↦ ∏ r ∈ Finset.range K, indR r ω := by
    ext ω
    by_cases hmem : ω ∈ ⋂ r ∈ Finset.range K, smeBlockFail x w D a₁ w_max ℓ₀ L r
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact (Finset.prod_eq_one fun r hr ↦
        Set.indicator_of_mem (Set.mem_iInter₂.mp hmem r hr) _).symm
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_iInter] at hmem; push Not at hmem
      rcases hmem with ⟨r₀, hr₀, hnot₀⟩
      exact (Finset.prod_eq_zero hr₀ (Set.indicator_of_notMem hnot₀ _)).symm
  rw [← integral_indicator_one hE_meas, hind_eq]; exact hind_prod K

private lemma mem_iInter_smeBlockFail_of_mem_smeUncertaintySet {Ω : Type*} {nx ny : ℕ}
    (hny : 0 < ny) {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {w y : ℕ → Ω → EuclideanSpace ℝ (Fin ny)} {Θ_star D D' : Matrix (Fin ny) (Fin nx) ℝ}
    {a₁ x_max w_max ϱ : ℝ} (ha₁ : 0 < a₁) (hxm : 0 < x_max) (hw_nn : 0 ≤ w_max) (hϱ : 0 < ϱ)
    {L K T : ℕ} {ω : Ω} (hx_ω : ∀ t < T, ‖x t ω‖ ≤ x_max)
    (hy_ω : ∀ t < T, y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hΘ_mem : Θ_star + (ϱ / 2) • D' ∈ smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)
    (hD'_dist : ‖D' - D‖ ≤ (5 / 8 : ℝ) * a₁ / (x_max * Real.sqrt (ny : ℝ)))
    (hexc : ∀ r < K, ∃ t ∈ Finset.Ico (1 + r * L) (1 + (r + 1) * L),
      (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x t ω)‖)
    (hBT : ∀ r < K, ∀ t ∈ Finset.Ico (1 + r * L) (1 + (r + 1) * L), t < T) :
    ω ∈ ⋂ r ∈ Finset.range K,
      smeBlockFail x w D a₁ w_max (a₁ * ϱ / (4 * Real.sqrt (ny : ℝ))) L r := by
  classical
  have hsqrt_pos : 0 < Real.sqrt (ny : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hny)
  set ℓ₀ := a₁ * ϱ / (4 * Real.sqrt (ny : ℝ)); set γ := a₁ / Real.sqrt (ny : ℝ)
  rw [Set.mem_iInter₂]; intro r hrK
  have hr : r < K := Finset.mem_range.mp hrK
  set B_r := Finset.Ico (1 + r * L) (1 + (r + 1) * L)
  obtain ⟨t_hit, ht_hit_B, ht_hit⟩ := hexc r hr
  let hitSet := B_r.filter (fun t ↦ (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x t ω)‖)
  have hhit_ne : hitSet.Nonempty := ⟨t_hit, Finset.mem_filter.mpr ⟨ht_hit_B, ht_hit⟩⟩
  set t₀ := hitSet.min' hhit_ne
  have ht₀_B := (Finset.mem_filter.mp (Finset.min'_mem hitSet hhit_ne)).1
  have ht₀_hit := (Finset.mem_filter.mp (Finset.min'_mem hitSet hhit_ne)).2
  have ht₀_fh : ω ∈ {ω' | (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x t₀ ω')‖} ∩
      ⋂ s ∈ Finset.Ico (1 + r * L) t₀,
        {ω' | ¬ (5 / 4 : ℝ) * a₁ ≤ ‖D.toEuclideanLin (x s ω')‖} := by
    refine ⟨ht₀_hit, Set.mem_iInter₂.mpr fun s hs hωs ↦ ?_⟩
    exact not_lt_of_ge (Finset.min'_le hitSet s (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1,
        lt_trans (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp ht₀_B).2⟩, hωs⟩))
      (Finset.mem_Ico.mp hs).2
  obtain ⟨j_hit, hj_hit⟩ :=
    exists_coord_ge_div_sqrt hny (D.toEuclideanLin (x t₀ ω)) (by positivity) ht₀_hit
  let coordSet := (Finset.univ : Finset (Fin ny)).filter
    (fun j ↦ (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) ≤ |(D.toEuclideanLin (x t₀ ω)).ofLp j|)
  have hcoord_ne : coordSet.Nonempty := ⟨j_hit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_hit⟩⟩
  set j₀ := coordSet.min' hcoord_ne
  have hj₀_hit := (Finset.mem_filter.mp (Finset.min'_mem coordSet hcoord_ne)).2
  have hj₀_fc : ω ∈ {ω' | (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) ≤
      |(D.toEuclideanLin (x t₀ ω')).ofLp j₀|} ∩ ⋂ j' ∈ Finset.univ.filter (· < j₀),
        {ω' | ¬ (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) ≤
          |(D.toEuclideanLin (x t₀ ω')).ofLp j'|} :=
    ⟨hj₀_hit, Set.mem_iInter₂.mpr fun j' hj' hωj' ↦ not_lt_of_ge
      (Finset.min'_le coordSet j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωj'⟩))
      (Finset.mem_filter.mp hj').2⟩
  have ht₀_T : t₀ < T := hBT r hr t₀ ht₀_B
  have hres : |(w t₀ ω).ofLp j₀ - (ϱ / 2) * (D'.toEuclideanLin (x t₀ ω)).ofLp j₀| ≤ w_max := by
    have h1 := (mem_smeUncertaintySet_iff_abs_le hw_nn).mp hΘ_mem t₀ ht₀_T j₀
    rwa [show (y t₀ ω - (Θ_star + (ϱ / 2) • D').toEuclideanLin (x t₀ ω)).ofLp j₀ =
      (w t₀ ω).ofLp j₀ - (ϱ / 2) * (D'.toEuclideanLin (x t₀ ω)).ofLp j₀ by
      rw [hy_ω t₀ ht₀_T]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring] at h1
  have hpert : |(D'.toEuclideanLin (x t₀ ω)).ofLp j₀ - (D.toEuclideanLin (x t₀ ω)).ofLp j₀| ≤
      (5 / 8 : ℝ) * γ := calc
    |(D'.toEuclideanLin (x t₀ ω)).ofLp j₀ - (D.toEuclideanLin (x t₀ ω)).ofLp j₀|
      ≤ ‖D' - D‖ * ‖x t₀ ω‖ := coord_toEuclideanLin_sub_le D' D (x t₀ ω) j₀
    _ ≤ ((5 / 8 : ℝ) * a₁ / (x_max * Real.sqrt (ny : ℝ))) * x_max :=
        mul_le_mul hD'_dist (hx_ω t₀ ht₀_T) (norm_nonneg _) (by positivity)
    _ = (5 / 8 : ℝ) * γ := by dsimp only [γ]; field_simp [hxm.ne', hsqrt_pos.ne']
  have hhit_γ : (5 / 4 : ℝ) * γ ≤ |(D.toEuclideanLin (x t₀ ω)).ofLp j₀| := by
    simpa only [show (5 / 4 : ℝ) * a₁ / Real.sqrt (ny : ℝ) = (5 / 4 : ℝ) * γ by
      dsimp only [γ]; ring] using hj₀_hit
  have hstrict_gap : ℓ₀ < (ϱ / 2) * ((5 / 8 : ℝ) * γ) := by
    have : 0 < ϱ * γ := mul_pos hϱ (by dsimp only [γ]; positivity)
    dsimp only [ℓ₀, γ] at *; linarith [show ℓ₀ = (1 / 4 : ℝ) * (ϱ * γ) by dsimp only [ℓ₀, γ]; ring]
  simp only [smeBlockFail, Set.mem_iUnion, exists_prop]
  by_cases hsgn : 0 ≤ (D.toEuclideanLin (x t₀ ω)).ofLp j₀
  · refine ⟨(t₀, j₀, true), Finset.mem_product.mpr ⟨ht₀_B, by simp⟩,
      ⟨⟨ht₀_fh, hj₀_fc⟩, hsgn⟩, ?_⟩
    rw [abs_of_nonneg hsgn] at hhit_γ
    have hmul := mul_le_mul_of_nonneg_left
      (show (5 / 8 : ℝ) * γ ≤ (D'.toEuclideanLin (x t₀ ω)).ofLp j₀ by
        linarith [(abs_le.mp hpert).1]) (show 0 ≤ ϱ / 2 by positivity)
    simp only [ite_true, Set.mem_ofPred_eq]; linarith [(abs_le.mp hres).1]
  · push Not at hsgn
    refine ⟨(t₀, j₀, false), Finset.mem_product.mpr ⟨ht₀_B, by simp⟩,
      ⟨⟨ht₀_fh, hj₀_fc⟩, hsgn⟩, ?_⟩
    rw [abs_of_neg hsgn] at hhit_γ
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg
      (show (D'.toEuclideanLin (x t₀ ω)).ofLp j₀ ≤ -((5 / 8 : ℝ) * γ) by
        linarith [(abs_le.mp hpert).2])) (show 0 ≤ ϱ / 2 by positivity)
    simp only [Bool.false_eq_true, ite_false, Set.mem_ofPred_eq]; linarith [(abs_le.mp hres).2]

private lemma measureReal_biUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Finset α) (E : α → Set Ω) :
    μ.real (⋃ a ∈ S, E a) ≤ ∑ a ∈ S, μ.real (E a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma exists_badExcite_event {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {s_x p_x x_max : ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) {m T : ℕ} (hm : 1 ≤ m) (hT : m < T)
    (ht3 : 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
      Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ)) *
      (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) ^ nx * Real.exp (-(p_x ^ 2 / 8) * (m : ℝ)) < 1) :
    let K := Nat.ceil ((T : ℝ) / (m : ℝ)); let L := (T - 1) / K
    ∃ BadExcite : Set Ω, μ.real BadExcite ≤ 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
        Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ)) *
        (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) ^ nx * Real.exp (-(p_x ^ 2 / 8) * (m : ℝ)) ∧
      2 ≤ K ∧ 44 ≤ L ∧
      (∀ r < K, ∀ t ∈ Finset.Ico (1 + r * L) (1 + (r + 1) * L), 1 ≤ t ∧ t < T) ∧
      ∀ ω ∉ BadExcite, (∀ t < T, ‖x t ω‖ ≤ x_max) ∧
        ∀ (D : Matrix (Fin ny) (Fin nx) ℝ), ‖D‖ = 1 →
          ∀ r < K, ∃ t ∈ Finset.Ico (1 + r * L) (1 + (r + 1) * L),
            (5 / 4 : ℝ) * (s_x * p_x / 4) ≤ ‖D.toEuclideanLin (x t ω)‖ := by
  classical
  dsimp only
  generalize ha₂_def : 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2) = a₂ at ht3 ⊢
  generalize ha₃_def : p_x ^ 2 / 8 = a₃ at ht3 ⊢
  have hp0 := hbmsb.p_pos; have hp1 := hbmsb.p_lt_one
  have hs_le := s_x_le_x_max_of_bmsb hnx hbmsb hs_x hx_bound
  have hxm_pos : 0 < x_max := lt_of_lt_of_le hs_x hs_le
  obtain ⟨hm89, ha₂_gt64⟩ := m_ge_89_of_term3_lt_one hnx hm hT hs_x hs_le hp0 hp1
    ha₂_def.symm ha₃_def.symm ht3
  set K := Nat.ceil ((T : ℝ) / (m : ℝ)); set L := (T - 1) / K
  obtain ⟨hK_ge2, hL_ge44, hL_real, hK_lt2, hBT⟩ := block_partition_bounds hm89 hT
  set ε_x := s_x * p_x / (8 * x_max)
  obtain ⟨N_x, hNx_sph, hNx_card, hNx_cov⟩ :=
    exists_sphere_net_norm_le (EuclideanSpace ℝ (Fin nx)) (show 0 < ε_x by positivity)
  rw [finrank_euclideanSpace_fin] at hNx_card
  have hNx_card_a₂ : (N_x.card : ℝ) ≤ a₂ ^ nx := by
    refine hNx_card.trans (pow_le_pow_left₀ (by positivity) ?_ nx)
    have h2ε : 2 / ε_x = 2 * Real.sqrt a₂ := by
      rw [show a₂ = (8 * x_max / (s_x * p_x)) ^ 2 by
        rw [← ha₂_def]; field_simp [hs_x.ne', hp0.ne']; ring, Real.sqrt_sq (by positivity)]
      dsimp only [ε_x]; field_simp [hs_x.ne', hp0.ne', hxm_pos.ne']
    have hsqrt_gt8 : 8 < Real.sqrt a₂ := by
      rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    rw [h2ε]; exact (show 1 + 2 * Real.sqrt a₂ ≤ 3 * Real.sqrt a₂ by linarith).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg a₂)).trans_eq
        (Real.mul_self_sqrt (by linarith)))
  set BadX : Set Ω := ⋃ t ∈ Finset.range T, {ω | ¬ ‖x t ω‖ ≤ x_max}
  have hBadX_real : μ.real BadX = 0 := measureReal_biUnion_ae_eq_zero T hx_bound
  let badDir : ℕ × EuclideanSpace ℝ (Fin nx) → Set Ω := fun p ↦ {ω |
    ∑ j ∈ Finset.range L, (1 / ((1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Icc 1 1, Set.indicator
      {ω' | Real.sqrt ⟪p.2, ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).toEuclideanLin
        p.2⟫_ℝ ≤ |⟪p.2, x (p.1 * L + j * 1 + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω) ≤
    (1 / 4 : ℝ) * (L : ℝ) * p_x}
  set BadGram : Set Ω := ⋃ p ∈ (Finset.range K) ×ˢ N_x, badDir p
  have hBadGram_le : μ.real BadGram ≤ 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
      Real.log (a₂ * (nx : ℝ)) * a₂ ^ nx * Real.exp (-a₃ * (m : ℝ)) := by
    have hrate : a₃ * (m : ℝ) ≤ ((3 - Real.log 4) / 4) * (L : ℝ) * p_x := by
      have hlog4 : Real.log 4 < 1.3863 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_two_lt_d9]
      have hcL : (1 / 8 : ℝ) * (m : ℝ) ≤ ((3 - Real.log 4) / 4) * (L : ℝ) := by
        linarith [mul_le_mul (show (1.6137 / 4 : ℝ) ≤ (3 - Real.log 4) / 4 by linarith)
          hL_real (by positivity) (by linarith), Nat.cast_nonneg (α := ℝ) m]
      have hp_sq : p_x ^ 2 ≤ p_x := by nlinarith
      have hc1 := mul_le_mul_of_nonneg_right hcL hp0.le
      have hc2 := mul_le_mul_of_nonneg_left hp_sq (show 0 ≤ (1 / 8 : ℝ) * m by positivity)
      rw [← ha₃_def]; linarith
    have hexp_le := Real.exp_le_exp.mpr
      (by linarith : -((3 - Real.log 4) / 4) * (L : ℝ) * p_x ≤ -a₃ * (m : ℝ))
    have hsum_le : μ.real BadGram ≤ ((K : ℝ) * (N_x.card : ℝ)) * Real.exp (-a₃ * (m : ℝ)) := calc
      μ.real BadGram ≤ ∑ p ∈ (Finset.range K) ×ˢ N_x, μ.real (badDir p) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.range K) ×ˢ N_x, Real.exp (-a₃ * (m : ℝ)) := Finset.sum_le_sum fun p hp ↦
          (hbmsb.measureReal_blockSum_le_quarter_le_exp (p.1 * L)
            (mem_sphere_zero_iff_norm.mp (hNx_sph (Finset.mem_product.mp hp).2)) L).trans hexp_le
      _ = ((K : ℝ) * (N_x.card : ℝ)) * Real.exp (-a₃ * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    obtain ⟨_, hlog_a₂_gt4⟩ := a2_gt_64_and_log hnx hs_x hs_le hp0 hp1
    rw [ha₂_def] at hlog_a₂_gt4
    have h2_le : (2 : ℝ) ≤ 544 * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) := by
      have hm1 : (4 : ℝ) ≤ (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) := by
        simpa using mul_le_mul
          (Real.one_le_rpow (Nat.one_le_cast.mpr hnx) (by norm_num : (0 : ℝ) ≤ 2.5))
          hlog_a₂_gt4.le (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg nx) _)
      linarith
    have hKN : (K : ℝ) * (N_x.card : ℝ) ≤ 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
        Real.log (a₂ * (nx : ℝ)) * a₂ ^ nx := by
      calc (K : ℝ) * (N_x.card : ℝ) ≤ (2 * ((T : ℝ) / (m : ℝ))) * a₂ ^ nx :=
            (mul_le_mul_of_nonneg_right hK_lt2.le (Nat.cast_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hNx_card_a₂ (by positivity))
        _ = 2 * (((T : ℝ) / (m : ℝ)) * a₂ ^ nx) := by ring
        _ ≤ (544 * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ))) *
              (((T : ℝ) / (m : ℝ)) * a₂ ^ nx) := mul_le_mul_of_nonneg_right h2_le
              (mul_nonneg (by positivity) (pow_nonneg (by linarith) nx))
        _ = _ := by ring
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hKN (Real.exp_pos _).le)
  refine ⟨BadX ∪ BadGram, ?_, hK_ge2, hL_ge44, hBT, fun ω hω ↦ ?_⟩
  · have := (measureReal_union_le BadX BadGram).trans (add_le_add hBadX_real.le hBadGram_le)
    linarith
  · have hx_ω : ∀ t < T, ‖x t ω‖ ≤ x_max := fun t ht ↦ by
      by_contra hnot; exact hω (Or.inl (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht, hnot⟩))
    refine ⟨hx_ω, fun D hD_norm r hr ↦ ?_⟩
    set B_r := Finset.Ico (1 + r * L) (1 + (r + 1) * L)
    have hBr_card : B_r.card = L := by
      rw [Nat.card_Ico, Nat.succ_mul, ← add_assoc, Nat.add_sub_cancel_left]
    refine block_excitation_transfer (hBr_card ▸ Nat.le_trans (by decide : 1 ≤ 44) hL_ge44)
      hs_x hp0 hp1 hxm_pos (fun t ht ↦ hx_ω t (hBT r hr t ht).2) hNx_cov (fun v hvN ↦ ?_) D hD_norm
    have hnot_bad : ω ∉ badDir (r, v) := fun hbad ↦ hω (Or.inr
      (Set.mem_iUnion₂.mpr ⟨(r, v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, hvN⟩, hbad⟩))
    have hquad_v := sqrt_quad_smul_one (mem_sphere_zero_iff_norm.mp (hNx_sph hvN)) hs_x.le
    simp only [badDir, Set.mem_ofPred_eq, not_le, show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl,
      Finset.sum_singleton, Nat.cast_one, div_one, one_mul, mul_one] at hnot_bad
    rw [hBr_card]; refine hnot_bad.trans_eq ?_
    rw [show Finset.Ico (1 + r * ((T - 1) / ⌈(T : ℝ) / (m : ℝ)⌉₊))
        (1 + (r + 1) * ((T - 1) / ⌈(T : ℝ) / (m : ℝ)⌉₊)) = Finset.Ico (1 + r * L) (1 + r * L + L)
      by change B_r = _; dsimp only [B_r]; rw [Nat.succ_mul, add_assoc]]
    refine Finset.sum_bij (fun j _ ↦ 1 + r * L + j)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun t ht ↦ ⟨t - (1 + r * L), Finset.mem_range.mpr
        (by rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩; omega),
        by rcases Finset.mem_Ico.mp ht with ⟨h1, _⟩; omega⟩)
      (fun j _ ↦ ?_)
    rw [show r * L + j + 1 = 1 + r * L + j by omega]
    split_ifs with hge
    · exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, hquad_v]; exact hge) _
    · exact Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hquad_v]; exact hge) _

/-- **Excitation-only SME Frobenius diameter bound**: under $(1, s_x^2 I_{n_x}, p_x)$-BMSB
excitation and $\|x_t\|_2 \le x_{\max}$ almost surely, for any $w_{\max} \ge 0$, any observation
trajectory $y$, and any $1 \le m < T$, the SME uncertainty set has Frobenius diameter at most
$2\sqrt{n_y}\, w_{\max} / a_1$ outside an excitation failure event of probability at most the
BMSB concentration term. -/
theorem measureReal_smeDiameter_gt_cap_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} (y : ℕ → Ω → EuclideanSpace ℝ (Fin ny))
    {s_x p_x x_max w_max : ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) (hw_nn : 0 ≤ w_max)
    {m T : ℕ} (hm : 1 ≤ m) (hT : m < T) :
    let a₁ := s_x * p_x / 4; let a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2); let a₃ := p_x ^ 2 / 8
    μ.real {ω | ENNReal.ofReal (2 * Real.sqrt (ny : ℝ) * w_max / a₁) <
      smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)} ≤
      544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
        a₂ ^ nx * Real.exp (-a₃ * (m : ℝ)) := by
  dsimp only; set a₁ := s_x * p_x / 4
  set term3 := 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
    Real.log ((64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) * (nx : ℝ)) *
    (64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)) ^ nx * Real.exp (-(p_x ^ 2 / 8) * (m : ℝ))
  by_cases ht3 : 1 ≤ term3
  · exact ((measureReal_mono (Set.subset_univ _)
      (measure_ne_top μ _)).trans_eq probReal_univ).trans ht3
  push Not at ht3
  obtain ⟨BadExcite, hBad_le, hK_ge2, _, hBT, hGood⟩ :=
    exists_badExcite_event (ny := ny) hnx hbmsb hs_x hx_bound hm hT ht3
  have ha₁_pos : 0 < a₁ := div_pos (mul_pos hs_x hbmsb.p_pos) (by norm_num)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans hBad_le
  by_contra hnot
  exact not_le_of_gt hω (smeDiameter_le_of_unit_excited hny hw_nn ha₁_pos fun D hD ↦ by
    obtain ⟨t, htB, hDt⟩ := (hGood ω hnot).2 D hD 0 (by omega)
    exact ⟨t, (hBT 0 (by omega) t htB).2, hDt⟩)

/-- **Non-asymptotic SME Frobenius diameter tail bound under BMSB excitation** (Li, Dasgupta,
Musavi, and Dullerud, ICML 2024): for a linear regression observation model
$y_t = \Theta_* x_t + w_t$ ($y_t \in \mathbb{R}^{n_y}$, $x_t \in \mathbb{R}^{n_x}$) where $x$
satisfies the $(1, s_x^2 I_{n_x}, p_x)$-BMSB condition and $\|x_t\|_2 \le x_{\max}$ almost surely,
and $w_t$ is $\mathcal{F}_{t + 1}$-measurable, independent of $\mathcal{F}_t$, bounded by
$\|w_t\|_\infty \le w_{\max}$ almost surely, and satisfies `HasBoundaryVisiting` with rate $q_w$,
for every $1 \le m < T$ and $\varrho > 0$,
\[
  \mu\bigl\{\mathrm{diam}_F(\mathcal{U}_\Theta^T) > \varrho\bigr\}
  \le 544\,\frac{T}{m}\,n_x^{2.5}\log(a_2 n_x)\,a_2^{n_x}\exp(-a_3 m)
    + 544\,n_x^{2.5} n_y^{2.5}\log(a_4 n_x n_y)\,a_4^{n_x n_y}
      \Bigl(1 - q_w\Bigl(\frac{a_1 \varrho}{4\sqrt{n_y}}\Bigr)\Bigr)^{\lceil T / m\rceil}.
\] -/
theorem measureReal_smeDiameter_gt_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) {ℱ : Filtration ℕ m₀}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {w y : ℕ → Ω → EuclideanSpace ℝ (Fin ny)}
    {Θ_star : Matrix (Fin ny) (Fin nx) ℝ} {s_x p_x x_max w_max : ℝ} {q_w : ℝ → ℝ}
    (hbmsb : IsBlockMartingaleSmallBall x ℱ μ 1 ((s_x ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) p_x)
    (hs_x : 0 < s_x) (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t))
    (hw_indep : ∀ t, Indep (MeasurableSpace.comap (w t) inferInstance) (ℱ t) μ)
    (hx_bound : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ x_max) (hw_bound : ∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max)
    (hbv : HasBoundaryVisiting w μ w_max q_w)
    (hy_obs : ∀ t, y t = fun ω ↦ Θ_star.toEuclideanLin (x t ω) + w t ω)
    {m T : ℕ} (hm : 1 ≤ m) (hT : m < T) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    let a₁ := s_x * p_x / 4; let a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
    let a₃ := p_x ^ 2 / 8; let a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
    μ.real {ω | ENNReal.ofReal ϱ <
      smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)} ≤
      544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) * Real.log (a₂ * (nx : ℝ)) *
          a₂ ^ nx * Real.exp (-a₃ * (m : ℝ)) +
        544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
          Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) *
          (1 - q_w (a₁ * ϱ / (4 * Real.sqrt (ny : ℝ)))) ^ Nat.ceil ((T : ℝ) / (m : ℝ)) := by
  classical
  dsimp only
  set a₁ := s_x * p_x / 4; set a₂ := 64 * x_max ^ 2 / (s_x ^ 2 * p_x ^ 2)
  set a₃ := p_x ^ 2 / 8; set a₄ := max (4 * x_max * Real.sqrt (ny : ℝ) / a₁) 1
  have hp0 := hbmsb.p_pos; have hp1 := hbmsb.p_lt_one
  have hs_le := s_x_le_x_max_of_bmsb hnx hbmsb hs_x hx_bound
  have hxm_pos : 0 < x_max := lt_of_lt_of_le hs_x hs_le
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; positivity
  have hny_pos : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  obtain ⟨ha₄_gt16, hlog_a₄_gt2, ha₄_eq⟩ := a4_gt_16_and_log hnx hny hs_x hs_le hp0 hp1
  change 16 < a₄ at ha₄_gt16; change 2 < Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) at hlog_a₄_gt2
  change a₄ = 4 * x_max * Real.sqrt (ny : ℝ) / a₁ at ha₄_eq
  set ℓ₀ := a₁ * ϱ / (4 * Real.sqrt (ny : ℝ))
  have hℓ₀_pos : 0 < ℓ₀ := by dsimp only [ℓ₀]; positivity
  set term3 := 544 * ((T : ℝ) / (m : ℝ)) * (nx : ℝ) ^ (2.5 : ℝ) *
    Real.log (a₂ * (nx : ℝ)) * a₂ ^ nx * Real.exp (-a₃ * (m : ℝ))
  set term4 := 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
    Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) *
    (1 - q_w ℓ₀) ^ Nat.ceil ((T : ℝ) / (m : ℝ))
  have hterm4_nn : 0 ≤ term4 := by
    have := hbv.one_sub_nonneg hny hℓ₀_pos
    have : 0 ≤ Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) := by linarith
    have : 0 ≤ a₄ := by linarith
    dsimp only [term4]; positivity
  set E_target : Set Ω := {ω | ENNReal.ofReal ϱ <
    smeDiameter (smeUncertaintySet (fun t ↦ x t ω) (fun t ↦ y t ω) w_max T)}
  by_cases ht3 : 1 ≤ term3
  · linarith [(measureReal_mono (Set.subset_univ E_target)
      (measure_ne_top μ _)).trans_eq probReal_univ]
  push Not at ht3
  obtain ⟨BadExcite, hBadExcite_le, _, _, hBT, hGood⟩ :=
    exists_badExcite_event (ny := ny) hnx hbmsb hs_x hx_bound hm hT ht3
  set K := Nat.ceil ((T : ℝ) / (m : ℝ)); set L := (T - 1) / K
  have hw_nn : 0 ≤ w_max := nonneg_of_ae_norm_le (hw_bound 0)
  set ε_D := (5 / 8 : ℝ) * a₁ / (x_max * Real.sqrt (ny : ℝ))
  obtain ⟨N_D, hND_sph, hND_card, hND_cov⟩ :=
    exists_sphere_net_norm_le (Matrix (Fin ny) (Fin nx) ℝ) (show 0 < ε_D by positivity)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, Fintype.card_fin,
    mul_one, mul_comm] at hND_card
  have hND_card_a₄ : (N_D.card : ℝ) ≤ a₄ ^ (nx * ny) := by
    refine hND_card.trans (pow_le_pow_left₀ (by positivity) ?_ (nx * ny))
    rw [show 2 / ε_D = (4 / 5 : ℝ) * a₄ by
      rw [ha₄_eq]; dsimp only [ε_D]
      field_simp [ha₁_pos.ne', hxm_pos.ne', (Real.sqrt_pos.mpr hny_pos).ne']; ring]
    linarith
  set BadW : Set Ω := ⋃ t ∈ Finset.range T, {ω | ¬ ‖(w t ω).ofLp‖ ≤ w_max}
  have hBadW_real : μ.real BadW = 0 := measureReal_biUnion_ae_eq_zero T hw_bound
  set BadNoise : Set Ω := ⋃ D ∈ N_D, ⋂ r ∈ Finset.range K, smeBlockFail x w D a₁ w_max ℓ₀ L r
  have hBadNoise_le : μ.real BadNoise ≤ term4 := by
    have hsum_le : μ.real BadNoise ≤ (N_D.card : ℝ) * (1 - q_w ℓ₀) ^ K := calc
      μ.real BadNoise ≤ ∑ D ∈ N_D, μ.real (⋂ r ∈ Finset.range K,
          smeBlockFail x w D a₁ w_max ℓ₀ L r) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _D ∈ N_D, (1 - q_w ℓ₀) ^ K := Finset.sum_le_sum fun D _ ↦
          measureReal_iInter_smeBlockFail_le hny hbmsb.stronglyAdapted hw_meas hw_indep
            hbv hℓ₀_pos D a₁ L K
      _ = (N_D.card : ℝ) * (1 - q_w ℓ₀) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
    have h544_ge1 : (1 : ℝ) ≤ 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
        Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) := by
      have h1 := one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (Nat.one_le_cast.mpr hnx) (by norm_num : (0 : ℝ) ≤ 2.5))
        (Real.one_le_rpow (Nat.one_le_cast.mpr hny) (by norm_num : (0 : ℝ) ≤ 2.5))
      have h2 := one_le_mul_of_one_le_of_one_le h1 (show 1 ≤ Real.log (a₄ * nx * ny) by linarith)
      rw [mul_assoc 544, mul_assoc 544]; linarith
    have hprefac : (N_D.card : ℝ) ≤ 544 * (nx : ℝ) ^ (2.5 : ℝ) * (ny : ℝ) ^ (2.5 : ℝ) *
        Real.log (a₄ * (nx : ℝ) * (ny : ℝ)) * a₄ ^ (nx * ny) :=
      (by simpa using hND_card_a₄ : (N_D.card : ℝ) ≤ 1 * a₄ ^ (nx * ny)).trans
        (mul_le_mul_of_nonneg_right h544_ge1 (pow_nonneg (by linarith) _))
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hprefac
      (pow_nonneg (hbv.one_sub_nonneg hny hℓ₀_pos) K))
  have hsub : E_target ⊆ (BadExcite ∪ BadW) ∪ BadNoise := fun ω hω ↦ by
    by_cases hbe : ω ∈ BadExcite; · exact Or.inl (Or.inl hbe)
    by_cases hbw : ω ∈ BadW; · exact Or.inl (Or.inr hbw)
    right
    have hw_ω : ∀ t < T, ‖(w t ω).ofLp‖ ≤ w_max := fun t ht ↦ by
      by_contra hnot; exact hbw (Set.mem_iUnion₂.mpr ⟨t, Finset.mem_range.mpr ht, hnot⟩)
    have hy_ω : ∀ t < T, y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω := fun t _ ↦
      congrFun (hy_obs t) ω
    obtain ⟨D', hD'_norm, hΘ_mem⟩ := exists_unit_frobenius_ray_mem_of_lt_smeDiameter
      (mem_smeUncertaintySet_of_noise_le hy_ω hw_ω) (convex_smeUncertaintySet _ _ _ _) hϱ hω
    obtain ⟨D, hD_ND, hD'_dist⟩ := hND_cov D' (mem_sphere_zero_iff_norm.mpr hD'_norm)
    exact Set.mem_iUnion₂.mpr ⟨D, hD_ND,
      mem_iInter_smeBlockFail_of_mem_smeUncertaintySet hny ha₁_pos hxm_pos hw_nn hϱ
        (hGood ω hbe).1 hy_ω hΘ_mem hD'_dist
        ((hGood ω hbe).2 D (mem_sphere_zero_iff_norm.mp (hND_sph hD_ND)))
        (fun r hr t ht ↦ (hBT r hr t ht).2)⟩
  have hbound := (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  dsimp only [term3, a₂, a₃] at *; linarith

end DiameterTailBound

end ProbabilityTheory
