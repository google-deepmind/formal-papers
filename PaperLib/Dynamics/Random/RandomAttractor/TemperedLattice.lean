module

public import PaperLib.Dynamics.Random.RandomAttractor.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Tempered Attraction Universes and Asymptotically Null Cocycles in $\ell^2(\mathbb{Z})$

Specializes the random pullback attractor theory (`PaperLib.Dynamics.Random.RandomAttractor.Basic`)
to tempered universes on normed spaces and asymptotically null cocycles on the bilateral Hilbert
sequence space $\ell^2(\mathbb{Z}, \mathbb{R})$ (`lp (fun _ : ℤ ↦ ℝ) 2`):

1. **Tempered attraction universe (`PaperLib.Dynamics.familyNorm`,
   `PaperLib.Dynamics.temperedUniverse`)**: fiber norm `sSup ((norm : X → ℝ) '' D ω₁ ω₂)` (with
   nonemptiness and `Bornology.IsBounded` guards against totalization), subexponential backward
   growth universe $\mathcal{D}(\theta_1, \theta_2; X)$, inclusion-closure, and membership criteria
   for constant balls and tempered-radius balls.
2. **Tail squared energy and asymptotic nullity (`PaperLib.Dynamics.tailSqEnergy`,
   `PaperLib.Dynamics.IsAsymptoticallyNullOn`, `PaperLib.Dynamics.IsAsymptoticallyNull`)**: tail
   squared $\ell^2$ energy $\sum_{|i| > I} |u_i|^2$, decomposition with finite boxes
   `Finset.Icc (-I) I`, antitonicity, vanishing as $I \to \infty$, and both linear
   ($\le \varepsilon$) and squared ($\le \varepsilon^2$) asymptotic nullity characterizations.
3. **Finite-box covering and Kolmogorov $\varepsilon$-entropy
   (`PaperLib.Metric.epsilonCoverNumber_le_of_tailSqEnergy_le`,
   `PaperLib.Metric.kolmogorovEpsilonEntropy_le_of_tailSqEnergy_le`,
   `PaperLib.Metric.totallyBounded_of_forall_tailSqEnergy_le`)**: explicit grid cover by
   $\bigl(\lfloor 2 r_0 \sqrt{2 I_0 + 1} / \varepsilon \rfloor + 1\bigr)^{2 I_0 + 1}$ open
   $\varepsilon$-balls on bounded uniformly tail-small subsets of $\ell^2(\mathbb{Z}, \mathbb{R})$.
4. **Tempered $\ell^2(\mathbb{Z})$ pullback attractors and entropy estimate
   (`PaperLib.Dynamics.isPullbackAsymptoticallyCompact_of_isAsymptoticallyNullOn`,
   `PaperLib.Dynamics.existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn`,
   `PaperLib.Dynamics.kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_le`,
   `PaperLib.Dynamics.existsUnique_isPullbackAttractor_nonautonomous`)**: asymptotic compactness,
   unique existence and $P$-completion measurability of the pullback attractor $\Omega_K$, explicit
   Kolmogorov $\varepsilon$-entropy upper bound, and specialization to non-autonomous shifts on
   $\Omega_1 = \mathbb{R}$.
5. **Infinite-dimensional positive and negative witnesses (`PaperLib.Dynamics.geomAffineCocycle`,
   `PaperLib.Dynamics.radialUnitBallCocycle`)**: asymptotically null affine contraction to the
   geometric sequence $((1/2)^{|i|})_{i \in \mathbb{Z}}$ vs. radial unit-ball contraction absorbing
   all tempered sets into $\overline{B}(0, 1)$ yet failing asymptotic nullity and pullback attractor
   existence.

## Main declarations

- `PaperLib.Dynamics.familyNorm`, `PaperLib.Dynamics.familyNorm_def`,
  `PaperLib.Dynamics.familyNorm_nonneg`, `PaperLib.Dynamics.norm_le_familyNorm`,
  `PaperLib.Dynamics.familyNorm_le_of_forall_norm_le`, `PaperLib.Dynamics.familyNorm_mono`,
  `PaperLib.Dynamics.familyNorm_closedBall_zero`, `PaperLib.Dynamics.familyNorm_singleton`.
- `PaperLib.Dynamics.temperedUniverse`, `PaperLib.Dynamics.mem_temperedUniverse_iff`,
  `PaperLib.Dynamics.isInclusionClosed_temperedUniverse`,
  `PaperLib.Dynamics.closedBall_mem_temperedUniverse_of_tendsto`,
  `PaperLib.Dynamics.const_mem_temperedUniverse_of_isBounded`,
  `PaperLib.Dynamics.const_closedBall_mem_temperedUniverse`.
- `PaperLib.Dynamics.tailSqEnergy`, `PaperLib.Dynamics.tailSqEnergy_def`,
  `PaperLib.Dynamics.tailSqEnergy_nonneg`, `PaperLib.Dynamics.sum_Icc_sq_add_tailSqEnergy`,
  `PaperLib.Dynamics.tailSqEnergy_le_norm_sq`, `PaperLib.Dynamics.tailSqEnergy_anti`,
  `PaperLib.Dynamics.tailSqEnergy_zero`, `PaperLib.Dynamics.tailSqEnergy_smul`,
  `PaperLib.Dynamics.tailSqEnergy_add_le`, `PaperLib.Dynamics.tailSqEnergy_single`,
  `PaperLib.Dynamics.tendsto_tailSqEnergy_atTop`.
- `PaperLib.Dynamics.IsAsymptoticallyNullOn`, `PaperLib.Dynamics.isAsymptoticallyNullOn_iff`,
  `PaperLib.Dynamics.isAsymptoticallyNullOn_iff_sq`, `PaperLib.Dynamics.IsAsymptoticallyNull`,
  `PaperLib.Dynamics.isAsymptoticallyNull_iff`.
- `PaperLib.Metric.epsilonCoverNumber_le_of_tailSqEnergy_le`,
  `PaperLib.Metric.kolmogorovEpsilonEntropy_le_of_tailSqEnergy_le`,
  `PaperLib.Metric.totallyBounded_of_forall_tailSqEnergy_le`.
- `PaperLib.Dynamics.pullbackRandomOmegaLimit_eq_iInter_ge`,
  `PaperLib.Dynamics.isPullbackAsymptoticallyCompact_of_isAsymptoticallyNullOn`,
  `PaperLib.Dynamics.isPullbackAttractor_pullbackRandomOmegaLimit_of_isAsymptoticallyNullOn`,
  `PaperLib.Dynamics.existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn`,
  `PaperLib.Dynamics.kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_le`,
  `PaperLib.Dynamics.isParametricFlow_add_right`,
  `PaperLib.Dynamics.existsUnique_isPullbackAttractor_nonautonomous`,
  `PaperLib.Dynamics.kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_nonautonomous_le`.
- `PaperLib.Dynamics.geomHalfSeq`, `PaperLib.Dynamics.geomHalfSeq_apply`,
  `PaperLib.Dynamics.geomAffineCocycle`, `PaperLib.Dynamics.geomAffineCocycle_apply`,
  `PaperLib.Dynamics.existsUnique_isPullbackAttractor_geomAffineCocycle`,
  `PaperLib.Dynamics.radialUnitBallCocycle`, `PaperLib.Dynamics.radialUnitBallCocycle_apply`,
  `PaperLib.Dynamics.isContinuousCocycle_radialUnitBallCocycle`,
  `PaperLib.Dynamics.isPullbackAbsorbing_radialUnitBallCocycle_closedBall`,
  `PaperLib.Dynamics.not_isAsymptoticallyNullOn_radialUnitBallCocycle_closedBall`,
  `PaperLib.Dynamics.not_exists_isPullbackAttractor_radialUnitBallCocycle`.

## References

* Anhui Gu, Yangrong Li, *Sufficient Criteria for Existence of Pullback Attractors for
  Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms*, arXiv:1404.0488
  (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Dynamics

/-! ### 1. Tempered Attraction Universe -/

section TemperedUniverse

section FamilyNorm

variable {Ω₁ Ω₂ X : Type*} [SeminormedAddCommGroup X]

/-- Fiber norm `‖D(ω₁, ω₂)‖ := sSup ((norm : X → ℝ) '' D ω₁ ω₂)` of a subset family `D`. When
`D ω₁ ω₂` is empty or unbounded above, `sSup` returns the totalized default `0`; guard round-trips
with `(D ω₁ ω₂).Nonempty` and `Bornology.IsBounded (D ω₁ ω₂)`. -/
@[expose] noncomputable def familyNorm (D : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) : ℝ :=
  sSup ((norm : X → ℝ) '' D ω₁ ω₂)

/-- Definitional expansion of `PaperLib.Dynamics.familyNorm`. -/
theorem familyNorm_def (D : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    familyNorm D ω₁ ω₂ = sSup ((norm : X → ℝ) '' D ω₁ ω₂) := rfl

/-- `PaperLib.Dynamics.familyNorm` is always nonnegative. -/
theorem familyNorm_nonneg (D : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    0 ≤ familyNorm D ω₁ ω₂ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨u, -, rfl⟩
  exact norm_nonneg u

/-- A bounded subset has norm image bounded above. -/
lemma bddAbove_norm_image_of_isBounded {s : Set X} (hs : Bornology.IsBounded s) :
    BddAbove ((norm : X → ℝ) '' s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simpa only [mem_closedBall_zero_iff] using hR hu

/-- Any element `u ∈ D ω₁ ω₂` has norm bounded above by `familyNorm D ω₁ ω₂` when `D ω₁ ω₂` is
bounded. -/
theorem norm_le_familyNorm {D : Ω₁ → Ω₂ → Set X} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hbdd : Bornology.IsBounded (D ω₁ ω₂)) {u : X} (hu : u ∈ D ω₁ ω₂) :
    ‖u‖ ≤ familyNorm D ω₁ ω₂ :=
  le_csSup (bddAbove_norm_image_of_isBounded hbdd) ⟨u, hu, rfl⟩

/-- Uniform pointwise norm upper bounds bound `familyNorm D ω₁ ω₂` when `D ω₁ ω₂` is nonempty. -/
theorem familyNorm_le_of_forall_norm_le {D : Ω₁ → Ω₂ → Set X} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hne : (D ω₁ ω₂).Nonempty) {C : ℝ} (hC : ∀ u ∈ D ω₁ ω₂, ‖u‖ ≤ C) :
    familyNorm D ω₁ ω₂ ≤ C := by
  refine csSup_le (hne.image norm) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hC u hu

/-- Monotonicity of `PaperLib.Dynamics.familyNorm` under fiber inclusion. -/
theorem familyNorm_mono {D₁ D₂ : Ω₁ → Ω₂ → Set X} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hne₁ : (D₁ ω₁ ω₂).Nonempty) (hbdd₂ : Bornology.IsBounded (D₂ ω₁ ω₂))
    (hsub : D₁ ω₁ ω₂ ⊆ D₂ ω₁ ω₂) : familyNorm D₁ ω₁ ω₂ ≤ familyNorm D₂ ω₁ ω₂ :=
  familyNorm_le_of_forall_norm_le hne₁ fun _ hu ↦ norm_le_familyNorm hbdd₂ (hsub hu)

/-- On closed balls `Metric.closedBall (0 : X) R` with `0 ≤ R`, `familyNorm` is at most `R`. -/
theorem familyNorm_closedBall_zero {R : ℝ} (hR : 0 ≤ R) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    familyNorm (fun _ _ ↦ Metric.closedBall (0 : X) R) ω₁ ω₂ ≤ R :=
  familyNorm_le_of_forall_norm_le ⟨0, Metric.mem_closedBall_self hR⟩
    fun _ hu ↦ mem_closedBall_zero_iff.mp hu

/-- On constant singleton families `{x}`, `familyNorm` equals `‖x‖`. -/
@[simp]
theorem familyNorm_singleton (x : X) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    familyNorm (fun _ _ ↦ ({x} : Set X)) ω₁ ω₂ = ‖x‖ := by
  simp [familyNorm_def, Set.image_singleton]

end FamilyNorm

section TemperedDef

variable {Ω₁ Ω₂ X : Type*} [SeminormedAddCommGroup X]
  {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}

/-- The tempered attraction universe `𝒟(θ₁, θ₂; X)`: nonempty fiberwise-bounded families
`D : Ω₁ → Ω₂ → Set X` satisfying `Real.exp (-γ * s) * familyNorm D (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2
→ 0` as `s → +∞` for every `γ > 0` and `(ω₁, ω₂)`. -/
@[expose] def temperedUniverse (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂) : Set (Ω₁ → Ω₂ → Set X) :=
  {D | IsNonemptyFamily D ∧ (∀ ω₁ ω₂, Bornology.IsBounded (D ω₁ ω₂)) ∧
    ∀ (γ : ℝ) (_ : 0 < γ) (ω₁ : Ω₁) (ω₂ : Ω₂),
      Tendsto (fun s : ℝ ↦ Real.exp (-γ * s) *
        familyNorm D (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2) atTop (𝓝 0)}

/-- Membership characterization for `PaperLib.Dynamics.temperedUniverse`. -/
@[grind =]
theorem mem_temperedUniverse_iff {D : Ω₁ → Ω₂ → Set X} :
    D ∈ temperedUniverse θ₁ θ₂ ↔
      IsNonemptyFamily D ∧ (∀ ω₁ ω₂, Bornology.IsBounded (D ω₁ ω₂)) ∧
        ∀ (γ : ℝ) (_ : 0 < γ) (ω₁ : Ω₁) (ω₂ : Ω₂),
          Tendsto (fun s : ℝ ↦ Real.exp (-γ * s) *
            familyNorm D (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2) atTop (𝓝 0) :=
  Iff.rfl

lemma isNonemptyFamily_of_mem_temperedUniverse {D : Ω₁ → Ω₂ → Set X}
    (hD : D ∈ temperedUniverse θ₁ θ₂) : IsNonemptyFamily D := hD.1

lemma isBounded_of_mem_temperedUniverse {D : Ω₁ → Ω₂ → Set X}
    (hD : D ∈ temperedUniverse θ₁ θ₂) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Bornology.IsBounded (D ω₁ ω₂) := hD.2.1 ω₁ ω₂

lemma tendsto_exp_neg_mul_familyNorm_sq {D : Ω₁ → Ω₂ → Set X}
    (hD : D ∈ temperedUniverse θ₁ θ₂) {γ : ℝ} (hγ : 0 < γ) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Tendsto (fun s : ℝ ↦ Real.exp (-γ * s) *
      familyNorm D (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2) atTop (𝓝 0) :=
  hD.2.2 γ hγ ω₁ ω₂

lemma tendsto_exp_neg_mul_familyNorm_sq_nnreal {D : Ω₁ → Ω₂ → Set X}
    (hD : D ∈ temperedUniverse θ₁ θ₂) {γ : ℝ} (hγ : 0 < γ) (ω₁ : Ω₁) (ω₂ : Ω₂) :
    Tendsto (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) *
      familyNorm D (θ₁ (-(s : ℝ)) ω₁) (θ₂ (-(s : ℝ)) ω₂) ^ 2) atTop (𝓝 0) :=
  (tendsto_exp_neg_mul_familyNorm_sq hD hγ ω₁ ω₂).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

/-- `PaperLib.Dynamics.temperedUniverse θ₁ θ₂` is inclusion-closed. -/
theorem isInclusionClosed_temperedUniverse :
    IsInclusionClosed (temperedUniverse (X := X) θ₁ θ₂) := by
  intro D hD D' hD'_ne hsub
  refine ⟨hD'_ne, fun ω₁ ω₂ ↦ (isBounded_of_mem_temperedUniverse hD ω₁ ω₂).subset (hsub ω₁ ω₂),
    fun γ hγ ω₁ ω₂ ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_familyNorm_sq hD hγ ω₁ ω₂) (Eventually.of_forall fun s ↦ by positivity)
    (Eventually.of_forall fun s ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (familyNorm_nonneg D' _ _)
    (familyNorm_mono (hD'_ne _ _) (isBounded_of_mem_temperedUniverse hD _ _) (hsub _ _)) 2

/-- Any closed-ball family `fun ω₁ ω₂ ↦ Metric.closedBall (0 : X) (R ω₁ ω₂)` with nonnegative
tempered radius belongs to `PaperLib.Dynamics.temperedUniverse`. -/
theorem closedBall_mem_temperedUniverse_of_tendsto {R : Ω₁ → Ω₂ → ℝ}
    (hR_nonneg : ∀ ω₁ ω₂, 0 ≤ R ω₁ ω₂)
    (hR_temp : ∀ (γ : ℝ) (_ : 0 < γ) (ω₁ : Ω₁) (ω₂ : Ω₂),
      Tendsto (fun s : ℝ ↦ Real.exp (-γ * s) * R (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2) atTop (𝓝 0)) :
    (fun ω₁ ω₂ ↦ Metric.closedBall (0 : X) (R ω₁ ω₂)) ∈ temperedUniverse θ₁ θ₂ := by
  refine ⟨fun ω₁ ω₂ ↦ ⟨0, Metric.mem_closedBall_self (hR_nonneg ω₁ ω₂)⟩,
    fun _ _ ↦ Metric.isBounded_closedBall, fun γ hγ ω₁ ω₂ ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hR_temp γ hγ ω₁ ω₂)
    (Eventually.of_forall fun s ↦ by positivity) (Eventually.of_forall fun s ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hle : familyNorm (fun ω₁ ω₂ ↦ Metric.closedBall (0 : X) (R ω₁ ω₂))
      (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ≤ R (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) :=
    familyNorm_le_of_forall_norm_le ⟨0, Metric.mem_closedBall_self (hR_nonneg _ _)⟩
      fun _ hu ↦ mem_closedBall_zero_iff.mp hu
  exact pow_le_pow_left₀ (familyNorm_nonneg _ _ _) hle 2

/-- Any constant nonempty bounded set `S ⊆ X` defines a member of
`PaperLib.Dynamics.temperedUniverse`. -/
theorem const_mem_temperedUniverse_of_isBounded {S : Set X} (hS_ne : S.Nonempty)
    (hS_bdd : Bornology.IsBounded S) :
    (fun (_ : Ω₁) (_ : Ω₂) ↦ S) ∈ temperedUniverse θ₁ θ₂ := by
  refine ⟨fun _ _ ↦ hS_ne, fun _ _ ↦ hS_bdd, fun γ hγ ω₁ ω₂ ↦ ?_⟩
  let C : ℝ := familyNorm (fun (_ : Ω₁) (_ : Ω₂) ↦ S) ω₁ ω₂ ^ 2
  have h_eq : (fun s : ℝ ↦ Real.exp (-γ * s) *
      familyNorm (fun (_ : Ω₁) (_ : Ω₂) ↦ S) (θ₁ (-s) ω₁) (θ₂ (-s) ω₂) ^ 2) =
      fun s : ℝ ↦ Real.exp (-γ * s) * C := by
    ext s; simp [C, familyNorm_def]
  rw [h_eq]
  simpa only [Function.comp_def, id_eq, zero_mul] using
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).mul_const
      C

/-- Every constant closed ball `Metric.closedBall (0 : X) R` (`0 ≤ R`) belongs to
`PaperLib.Dynamics.temperedUniverse`. -/
theorem const_closedBall_mem_temperedUniverse {R : ℝ} (hR : 0 ≤ R) :
    (fun (_ : Ω₁) (_ : Ω₂) ↦ Metric.closedBall (0 : X) R) ∈ temperedUniverse θ₁ θ₂ :=
  const_mem_temperedUniverse_of_isBounded ⟨0, Metric.mem_closedBall_self hR⟩
    Metric.isBounded_closedBall

end TemperedDef

end TemperedUniverse

/-! ### 2. Tail Squared Energy and Asymptotically Null Cocycles in $\ell^2(\mathbb{Z})$ -/

section AsymptoticallyNull

/-- Tail squared $\ell^2$ energy `∑' i : ℤ, if (I : ℤ) < |i| then (u i) ^ 2 else 0` outside the
finite box `[-I, I]`. -/
@[expose] noncomputable def tailSqEnergy (I : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : ℝ :=
  ∑' i : ℤ, if (I : ℤ) < |i| then (u i) ^ 2 else 0

/-- Definitional expansion of `PaperLib.Dynamics.tailSqEnergy`. -/
theorem tailSqEnergy_def (I : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    tailSqEnergy I u = ∑' i : ℤ, if (I : ℤ) < |i| then (u i) ^ 2 else 0 := rfl

private lemma summable_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable (fun i : ℤ ↦ (u i) ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.memℓp

private lemma norm_sq_eq_tsum_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' i : ℤ, (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u

private lemma notMem_Icc_neg_iff_abs_gt (I : ℕ) (i : ℤ) :
    i ∉ Finset.Icc (-(I : ℤ)) I ↔ (I : ℤ) < |i| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le, lt_abs, or_comm, lt_neg]

private lemma card_Icc_neg_int (I : ℕ) : (Finset.Icc (-(I : ℤ)) I).card = 2 * I + 1 := by
  rw [Int.card_Icc]
  omega

/-- Nonnegativity of `PaperLib.Dynamics.tailSqEnergy`. -/
theorem tailSqEnergy_nonneg (I : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) : 0 ≤ tailSqEnergy I u :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- Orthogonal box-plus-tail decomposition `∑ i ∈ Icc (-I) I, (u i) ^ 2 + tailSqEnergy I u =
‖u‖ ^ 2` in $\ell^2(\mathbb{Z}, \mathbb{R})$. -/
theorem sum_Icc_sq_add_tailSqEnergy (I : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (∑ i ∈ Finset.Icc (-(I : ℤ)) I, (u i) ^ 2) + tailSqEnergy I u = ‖u‖ ^ 2 := by
  have hsplit := (summable_sq_of_lp u).sum_add_tsum_compl (s := Finset.Icc (-(I : ℤ)) I)
  have hind : (∑' i : {i : ℤ | (I : ℤ) < |i|}, (u i.val) ^ 2) = tailSqEnergy I u := by
    rw [tsum_subtype {i : ℤ | (I : ℤ) < |i|} fun i ↦ (u i) ^ 2, tailSqEnergy_def]
    congr 1; ext i; simp [Set.indicator]
  let S : Set ℤ := (Finset.Icc (-(I : ℤ)) I : Finset ℤ)
  let T : Set ℤ := {i : ℤ | (I : ℤ) < |i|}
  have hST : Sᶜ = T := by
    ext i; simp only [S, T, Set.mem_compl_iff, Finset.mem_coe, notMem_Icc_neg_iff_abs_gt,
      Set.mem_ofPred_eq]
  have hcompl : (∑' i : ↥(Sᶜ), (u i.val) ^ 2) = ∑' i : ↥T, (u i.val) ^ 2 := by
    rw [hST]
  rw [norm_sq_eq_tsum_sq_of_lp, ← hsplit, hcompl, hind]

/-- `PaperLib.Dynamics.tailSqEnergy I u` is bounded above by `‖u‖ ^ 2`. -/
theorem tailSqEnergy_le_norm_sq (I : ℕ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    tailSqEnergy I u ≤ ‖u‖ ^ 2 := by
  have hsum := sum_Icc_sq_add_tailSqEnergy I u
  have hbox : 0 ≤ ∑ i ∈ Finset.Icc (-(I : ℤ)) I, (u i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- `PaperLib.Dynamics.tailSqEnergy` is antitone in the cutoff radius `I : ℕ`. -/
theorem tailSqEnergy_anti {I J : ℕ} (hIJ : I ≤ J) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    tailSqEnergy J u ≤ tailSqEnergy I u := by
  have h_sum (K : ℕ) : Summable fun i : ℤ ↦ if (K : ℤ) < |i| then (u i) ^ 2 else 0 :=
    (summable_sq_of_lp u).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  refine (h_sum J).tsum_le_tsum (fun i ↦ ?_) (h_sum I)
  have hIJ_z : (I : ℤ) ≤ (J : ℤ) := Int.ofNat_le.mpr hIJ
  split_ifs with hJ hI
  · exact le_rfl
  · exact absurd (hIJ_z.trans_lt hJ) hI
  · exact sq_nonneg _
  · exact le_rfl

/-- `tailSqEnergy I 0 = 0` for every `I : ℕ`. -/
@[simp, grind =]
theorem tailSqEnergy_zero (I : ℕ) : tailSqEnergy I 0 = 0 := by
  simp [tailSqEnergy_def]

/-- Scaling law `tailSqEnergy I (c • u) = c ^ 2 * tailSqEnergy I u`. -/
@[simp, grind =]
theorem tailSqEnergy_smul (I : ℕ) (c : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    tailSqEnergy I (c • u) = c ^ 2 * tailSqEnergy I u := by
  simp only [tailSqEnergy_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← tsum_mul_left]
  congr 1; ext i; split_ifs <;> ring

/-- Quadratic triangle bound
`tailSqEnergy I (u + v) ≤ 2 * tailSqEnergy I u + 2 * tailSqEnergy I v`. -/
theorem tailSqEnergy_add_le (I : ℕ) (u v : lp (fun _ : ℤ ↦ ℝ) 2) :
    tailSqEnergy I (u + v) ≤ 2 * tailSqEnergy I u + 2 * tailSqEnergy I v := by
  have h_sum (w : lp (fun _ : ℤ ↦ ℝ) 2) :
      Summable fun i : ℤ ↦ if (I : ℤ) < |i| then (w i) ^ 2 else 0 :=
    (summable_sq_of_lp w).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun i ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  rw [tailSqEnergy_def, tailSqEnergy_def, tailSqEnergy_def, ← tsum_mul_left, ← tsum_mul_left,
    ← ((h_sum u).mul_left 2).tsum_add ((h_sum v).mul_left 2)]
  refine (h_sum (u + v)).tsum_le_tsum (fun i ↦ ?_)
    (((h_sum u).mul_left 2).add ((h_sum v).mul_left 2))
  simp only [FunLike.coe_add, Pi.add_apply]
  split_ifs
  · nlinarith [sq_nonneg (u i - v i)]
  · norm_num

/-- Exact evaluation of `PaperLib.Dynamics.tailSqEnergy` on single-coordinate basis vectors
`lp.single 2 j c`. -/
@[simp, grind =]
theorem tailSqEnergy_single (I : ℕ) (j : ℤ) (c : ℝ) :
    tailSqEnergy I (lp.single (E := fun _ : ℤ ↦ ℝ) 2 j c) =
      if (I : ℤ) < |j| then c ^ 2 else 0 := by
  rw [tailSqEnergy_def]
  have heq : (fun i : ℤ ↦ if (I : ℤ) < |i| then (lp.single (E := fun _ : ℤ ↦ ℝ) 2 j c i) ^ 2
      else 0) = fun i : ℤ ↦ if i = j then (if (I : ℤ) < |j| then c ^ 2 else 0) else 0 := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [lp.single_apply, hij]
  rw [heq, tsum_ite_eq]

/-- Vanishing of `PaperLib.Dynamics.tailSqEnergy I u` as the cutoff radius `I → ∞`. -/
theorem tendsto_tailSqEnergy_atTop (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    Tendsto (fun I : ℕ ↦ tailSqEnergy I u) atTop (𝓝 0) := by
  have hsum : Tendsto (fun s : Finset ℤ ↦ ∑ i ∈ s, (u i) ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    rw [norm_sq_eq_tsum_sq_of_lp u]
    exact (summable_sq_of_lp u).hasSum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum ε hε)
  let I₀ : ℕ := s.sup Int.natAbs
  refine ⟨I₀, fun I hI ↦ ?_⟩
  have hs_sub : s ⊆ Finset.Icc (-(I : ℤ)) I := fun i hi ↦ by
    have hle : i.natAbs ≤ I := (Finset.le_sup hi).trans hI
    rw [Finset.mem_Icc]
    omega
  have hdist := hs (Finset.Icc (-(I : ℤ)) I) hs_sub
  rw [Real.dist_eq, abs_of_nonpos] at hdist
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSqEnergy_nonneg I u)]
    have hdec := sum_Icc_sq_add_tailSqEnergy I u
    linarith
  · rw [sub_nonpos, norm_sq_eq_tsum_sq_of_lp u]
    exact (summable_sq_of_lp u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

section NullPredicates

variable {Ω₁ Ω₂ : Type*}

/-- A map `Φ : ℝ≥0 → Ω₁ → Ω₂ → ℓ²(ℤ) → ℓ²(ℤ)` is asymptotically null on `K` over `(θ₁, θ₂)` if
for every `ω₁, ω₂` and `ε > 0` there exist `T : ℝ≥0` and `I₀ : ℕ` such that
`tailSqEnergy I₀ (Φ t (θ₁ (-t) ω₁) (θ₂ (-t) ω₂) u) ≤ ε` for all `t ≥ T` and
`u ∈ K (θ₁ (-t) ω₁) (θ₂ (-t) ω₂)`. -/
@[expose] def IsAsymptoticallyNullOn (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂)
    (Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)) : Prop :=
  ∀ (ω₁ : Ω₁) (ω₂ : Ω₂) {ε : ℝ}, 0 < ε →
    ∃ (T : ℝ≥0) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T ≤ t →
      ∀ u ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
        tailSqEnergy I₀ (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤ ε

/-- Unfolding characterization of `PaperLib.Dynamics.IsAsymptoticallyNullOn`. -/
@[grind =]
theorem isAsymptoticallyNullOn_iff {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    IsAsymptoticallyNullOn θ₁ θ₂ Φ K ↔
      ∀ (ω₁ : Ω₁) (ω₂ : Ω₂) {ε : ℝ}, 0 < ε →
        ∃ (T : ℝ≥0) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T ≤ t →
          ∀ u ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
            tailSqEnergy I₀ (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤ ε :=
  Iff.rfl

/-- Equivalence between `PaperLib.Dynamics.IsAsymptoticallyNullOn` (tolerance `ε`) and its
positive-time squared-tolerance `T > 0`, `≤ ε ^ 2` formulation. -/
theorem isAsymptoticallyNullOn_iff_sq {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    IsAsymptoticallyNullOn θ₁ θ₂ Φ K ↔
      ∀ (ω₁ : Ω₁) (ω₂ : Ω₂) {ε : ℝ}, 0 < ε →
        ∃ (T : ℝ≥0) (_ : 0 < T) (I₀ : ℕ), ∀ ⦃t : ℝ≥0⦄, T ≤ t →
          ∀ u ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
            tailSqEnergy I₀ (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤ ε ^ 2 := by
  constructor
  · intro h ω₁ ω₂ ε hε
    obtain ⟨T, I₀, hT⟩ := h ω₁ ω₂ (sq_pos_of_pos hε)
    exact ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), I₀,
      fun t ht u hu ↦ hT ((le_max_left T 1).trans ht) u hu⟩
  · intro h ω₁ ω₂ ε hε
    obtain ⟨T, _, I₀, hT⟩ := h ω₁ ω₂ (Real.sqrt_pos.mpr hε)
    refine ⟨T, I₀, fun t ht u hu ↦ ?_⟩
    simpa only [Real.sq_sqrt hε.le] using hT ht u hu

/-- A map `Φ` is `𝒟`-asymptotically null over `(θ₁, θ₂)` if it is asymptotically null on every
`B ∈ 𝒟`. -/
@[expose] def IsAsymptoticallyNull (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂)
    (Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2)
    (𝒟 : Set (Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2))) : Prop :=
  ∀ B ∈ 𝒟, IsAsymptoticallyNullOn θ₁ θ₂ Φ B

/-- Unfolding characterization of `PaperLib.Dynamics.IsAsymptoticallyNull`. -/
@[grind =]
theorem isAsymptoticallyNull_iff {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {𝒟 : Set (Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2))} :
    IsAsymptoticallyNull θ₁ θ₂ Φ 𝒟 ↔ ∀ B ∈ 𝒟, IsAsymptoticallyNullOn θ₁ θ₂ Φ B := Iff.rfl

end NullPredicates

end AsymptoticallyNull

end PaperLib.Dynamics

/-! ### 3. Finite-Box Covering and Kolmogorov $\varepsilon$-Entropy Bound -/

section CoveringEntropy

open PaperLib.Dynamics

private noncomputable def boxGridCenter (I₀ M : ℕ) (r₀ : ℝ)
    (f : Finset.Icc (-(I₀ : ℤ)) I₀ → Fin M) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ∑ i : Finset.Icc (-(I₀ : ℤ)) I₀,
    lp.single (E := fun _ : ℤ ↦ ℝ) 2 i.val (-r₀ + (2 * (f i : ℝ) + 1) * r₀ / (M : ℝ))

private lemma boxGridCenter_apply_mem (I₀ M : ℕ) (r₀ : ℝ)
    (f : Finset.Icc (-(I₀ : ℤ)) I₀ → Fin M) {i : ℤ} (hi : i ∈ Finset.Icc (-(I₀ : ℤ)) I₀) :
    boxGridCenter I₀ M r₀ f i = -r₀ + (2 * (f ⟨i, hi⟩ : ℝ) + 1) * r₀ / (M : ℝ) := by
  classical
  rw [boxGridCenter, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp [lp.single_apply]
  · have hne : i ≠ j.val := fun heq ↦ hj (Subtype.ext heq.symm)
    simp [lp.single_apply, Pi.single_eq_of_ne hne]

private lemma boxGridCenter_apply_notMem (I₀ M : ℕ) (r₀ : ℝ)
    (f : Finset.Icc (-(I₀ : ℤ)) I₀ → Fin M) {i : ℤ} (hi : i ∉ Finset.Icc (-(I₀ : ℤ)) I₀) :
    boxGridCenter I₀ M r₀ f i = 0 := by
  classical
  rw [boxGridCenter, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : i ≠ j.val := fun heq ↦ hi (heq ▸ j.property)
  simp [lp.single_apply, Pi.single_eq_of_ne hne]

private lemma exists_grid_midpoint_abs_le {M : ℕ} (hM : 1 ≤ M) {r₀ x : ℝ} (hr₀ : 0 ≤ r₀)
    (hx : |x| ≤ r₀) :
    ∃ k : Fin M, |x - (-r₀ + (2 * (k : ℝ) + 1) * r₀ / (M : ℝ))| ≤ r₀ / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rcases hr₀.eq_or_lt with rfl | hr₀_pos
  · have hx0 : x = 0 := abs_nonpos_iff.mp hx
    refine ⟨⟨0, hM⟩, ?_⟩
    simp [hx0]
  · obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
    let t : ℝ := (x + r₀) * (M : ℝ) / (2 * r₀)
    have ht_nonneg : 0 ≤ t :=
      div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg M)) (by linarith)
    have ht_le : t ≤ (M : ℝ) := by
      dsimp [t]
      rw [div_le_iff₀ (by positivity : 0 < 2 * r₀)]
      nlinarith
    let kNat : ℕ := min (M - 1) ⌊t⌋₊
    have hk_lt : kNat < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)
    have hk_bounds : (kNat : ℝ) ≤ t ∧ t ≤ (kNat : ℝ) + 1 := by
      by_cases hfl : ⌊t⌋₊ ≤ M - 1
      · rw [show kNat = ⌊t⌋₊ from min_eq_right hfl]
        exact ⟨Nat.floor_le ht_nonneg, (Nat.lt_floor_add_one t).le⟩
      · have hfl' : M ≤ ⌊t⌋₊ := by omega
        rw [show kNat = M - 1 from min_eq_left (by omega)]
        have hM1 : (M : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl'
        have ht_ge_M : (M : ℝ) ≤ t := hM1.trans (Nat.floor_le ht_nonneg)
        have h_cast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          rw [Nat.cast_sub hM, Nat.cast_one]; ring
        refine ⟨le_trans (by linarith) ht_ge_M, h_cast.symm ▸ ht_le⟩
    refine ⟨⟨kNat, hk_lt⟩, ?_⟩
    have hx_eq : x = -r₀ + 2 * t * r₀ / (M : ℝ) := by
      dsimp [t]
      field_simp [hM_pos.ne', hr₀_pos.ne']
      ring
    have hdiff : x - (-r₀ + (2 * (kNat : ℝ) + 1) * r₀ / (M : ℝ)) =
        (2 * (t - (kNat : ℝ)) - 1) * (r₀ / (M : ℝ)) := by
      nth_rw 1 [hx_eq]; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hr₀_pos hM_pos)]
    refine mul_le_of_le_one_left (div_pos hr₀_pos hM_pos).le ?_
    exact abs_le.mpr ⟨by linarith [hk_bounds.1], by linarith [hk_bounds.2]⟩

private lemma exists_finset_ball_cover_of_tailSqEnergy_aux {Y : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    {r₀ ε : ℝ} {I₀ : ℕ} (hr₀ : 0 ≤ r₀) (hε : 0 < ε) (hnorm : ∀ u ∈ Y, ‖u‖ ≤ r₀)
    (htail : ∀ u ∈ Y, tailSqEnergy I₀ u ≤ (ε / 2) ^ 2) :
    let M : ℕ := ⌊2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1
    ∃ c : Fin (M ^ (2 * I₀ + 1)) → lp (fun _ : ℤ ↦ ℝ) 2, Y ⊆ ⋃ k, Metric.ball (c k) ε := by
  classical
  let M : ℕ := ⌊2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  let sI : Finset ℤ := Finset.Icc (-(I₀ : ℤ)) I₀
  have hsI_card : Fintype.card sI = 2 * I₀ + 1 := by
    rw [Fintype.card_coe]; exact PaperLib.Dynamics.card_Icc_neg_int I₀
  have hcard_fn : Fintype.card (sI → Fin M) = M ^ (2 * I₀ + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsI_card]
  let e : Fin (M ^ (2 * I₀ + 1)) ≃ (sI → Fin M) := (Fintype.equivFinOfCardEq hcard_fn).symm
  refine ⟨fun k ↦ boxGridCenter I₀ M r₀ (e k), fun u hu ↦ ?_⟩
  have hcoord_le : ∀ i : ℤ, |u i| ≤ r₀ := fun i ↦ by
    have h1 : ‖u i‖ ≤ ‖u‖ := lp.norm_apply_le_norm (by norm_num) u i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hnorm u hu)
  choose f hf using fun i : sI ↦ exists_grid_midpoint_abs_le hM1 hr₀ (hcoord_le i.val)
  refine mem_iUnion.mpr ⟨e.symm f, Metric.mem_ball.mpr ?_⟩
  have _hsqrt_pos : 0 < Real.sqrt (2 * I₀ + 1) := Real.sqrt_pos.mpr (by positivity)
  have hM_gt : 2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε < (M : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε)
  have hstep_lt : r₀ / (M : ℝ) < ε / (2 * Real.sqrt (2 * I₀ + 1)) := by
    rcases hr₀.eq_or_lt with rfl | hr₀_pos
    · rw [zero_div]; positivity
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      rw [div_lt_div_iff₀ hM_pos (by positivity : 0 < 2 * Real.sqrt (2 * I₀ + 1))]
      rw [div_lt_iff₀ hε] at hM_gt
      linarith
  have hstep_sq : (r₀ / (M : ℝ)) ^ 2 < (ε / 2) ^ 2 / ((2 * (I₀ : ℝ) + 1)) := by
    have hsq_pos := pow_lt_pow_left₀ hstep_lt
      (div_nonneg hr₀ (Nat.cast_nonneg M)) (by norm_num : 2 ≠ 0)
    have hsq_eq : (ε / (2 * Real.sqrt (2 * I₀ + 1))) ^ 2 = (ε / 2) ^ 2 / (2 * (I₀ : ℝ) + 1) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 * (I₀ : ℝ) + 1))]
      field_simp
    exact hsq_pos.trans_eq hsq_eq
  have hbox_lt : (∑ i ∈ sI, (u i - boxGridCenter I₀ M r₀ f i) ^ 2) < (ε / 2) ^ 2 := by
    calc ∑ i ∈ sI, (u i - boxGridCenter I₀ M r₀ f i) ^ 2
      _ ≤ ∑ _i ∈ sI, (r₀ / (M : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [boxGridCenter_apply_mem I₀ M r₀ f hi]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf ⟨i, hi⟩) 2
      _ = (sI.card : ℝ) * (r₀ / (M : ℝ)) ^ 2 := by simp
      _ = (2 * (I₀ : ℝ) + 1) * (r₀ / (M : ℝ)) ^ 2 := by
        rw [PaperLib.Dynamics.card_Icc_neg_int]; push_cast; ring
      _ < (2 * (I₀ : ℝ) + 1) * ((ε / 2) ^ 2 / (2 * (I₀ : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hstep_sq (by positivity)
      _ = (ε / 2) ^ 2 := mul_div_cancel₀ _ (by positivity)
  have htail_eq : tailSqEnergy I₀ (u - boxGridCenter I₀ M r₀ f) = tailSqEnergy I₀ u := by
    rw [tailSqEnergy_def, tailSqEnergy_def]
    congr 1; ext i
    by_cases hi : (I₀ : ℤ) < |i|
    · have hi_not : i ∉ sI := (PaperLib.Dynamics.notMem_Icc_neg_iff_abs_gt I₀ i).mpr hi
      simp [hi, boxGridCenter_apply_notMem I₀ M r₀ f hi_not]
    · simp [hi]
  have hnorm_sq : dist u (boxGridCenter I₀ M r₀ (e (e.symm f))) ^ 2 < ε ^ 2 := by
    rw [e.apply_symm_apply, dist_eq_norm, ← PaperLib.Dynamics.sum_Icc_sq_add_tailSqEnergy I₀,
      htail_eq]
    have hsum_apply : ∀ i ∈ sI, ((u - boxGridCenter I₀ M r₀ f) i) ^ 2 =
        (u i - boxGridCenter I₀ M r₀ f i) ^ 2 := fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hsum_apply]
    nlinarith [htail u hu, sq_pos_of_pos hε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by simpa only [sq_abs] using hnorm_sq)

namespace PaperLib.Metric

/-- **Finite-box covering bound in $\ell^2(\mathbb{Z}, \mathbb{R})$**: if `Y` lies in the closed
ball of radius `r₀ ≥ 0` and has `tailSqEnergy I₀ u ≤ (ε / 2) ^ 2` for all `u ∈ Y`, then
`epsilonCoverNumber ε Y ≤ (⌊2 * r₀ * √(2 * I₀ + 1) / ε⌋₊ + 1) ^ (2 * I₀ + 1)`. -/
theorem epsilonCoverNumber_le_of_tailSqEnergy_le {Y : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    {r₀ ε : ℝ} {I₀ : ℕ} (hr₀ : 0 ≤ r₀) (hε : 0 < ε) (hnorm : ∀ u ∈ Y, ‖u‖ ≤ r₀)
    (htail : ∀ u ∈ Y, PaperLib.Dynamics.tailSqEnergy I₀ u ≤ (ε / 2) ^ 2) :
    epsilonCoverNumber ε Y ≤
      (((⌊2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1) ^ (2 * I₀ + 1) : ℕ) : ℕ∞) := by
  obtain ⟨c, hcov⟩ := exists_finset_ball_cover_of_tailSqEnergy_aux hr₀ hε hnorm htail
  have h1 : 1 ≤ (⌊2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1) ^ (2 * I₀ + 1) :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  exact epsilonCoverNumber_le_of_cover h1 hcov

/-- **Kolmogorov $\varepsilon$-entropy upper bound in $\ell^2(\mathbb{Z}, \mathbb{R})$**: under the
hypotheses of `PaperLib.Metric.epsilonCoverNumber_le_of_tailSqEnergy_le`,
`kolmogorovEpsilonEntropy ε Y ≤ (2 * I₀ + 1) * log (⌊2 * r₀ * √(2 * I₀ + 1) / ε⌋₊ + 1)`. -/
theorem kolmogorovEpsilonEntropy_le_of_tailSqEnergy_le {Y : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    {r₀ ε : ℝ} {I₀ : ℕ} (hr₀ : 0 ≤ r₀) (hε : 0 < ε) (hnorm : ∀ u ∈ Y, ‖u‖ ≤ r₀)
    (htail : ∀ u ∈ Y, PaperLib.Dynamics.tailSqEnergy I₀ u ≤ (ε / 2) ^ 2) :
    kolmogorovEpsilonEntropy ε Y ≤ ENNReal.ofReal ((2 * (I₀ : ℝ) + 1) *
      Real.log ((⌊2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1 : ℕ) : ℝ)) := by
  obtain ⟨c, hcov⟩ := exists_finset_ball_cover_of_tailSqEnergy_aux hr₀ hε hnorm htail
  let M : ℕ := ⌊2 * r₀ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1
  have h1 : 1 ≤ M ^ (2 * I₀ + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlog : Real.log ((M ^ (2 * I₀ + 1) : ℕ) : ℝ) =
      (2 * (I₀ : ℝ) + 1) * Real.log (M : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  exact hlog ▸ kolmogorovEpsilonEntropy_le_of_cover h1 hcov

/-- **Total boundedness criterion in $\ell^2(\mathbb{Z}, \mathbb{R})$**: a bounded subset `Y` whose
tail squared energy can be made uniformly small at every positive tolerance is totally bounded. -/
theorem totallyBounded_of_forall_tailSqEnergy_le {Y : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    {r₀ : ℝ} (hnorm : ∀ u ∈ Y, ‖u‖ ≤ r₀)
    (htail : ∀ ε > 0, ∃ I₀ : ℕ, ∀ u ∈ Y, PaperLib.Dynamics.tailSqEnergy I₀ u ≤ (ε / 2) ^ 2) :
    TotallyBounded Y := by
  classical
  rw [_root_.Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨I₀, hI₀⟩ := htail ε hε
  have hr₀ : 0 ≤ max r₀ 0 := le_max_right r₀ 0
  obtain ⟨c, hcov⟩ := exists_finset_ball_cover_of_tailSqEnergy_aux hr₀ hε
    (fun u hu ↦ (hnorm u hu).trans (le_max_left r₀ 0)) hI₀
  refine ⟨Finset.image c Finset.univ, Finset.finite_toSet _, hcov.trans ?_⟩
  exact iUnion_subset fun i y hy ↦
    mem_iUnion₂.mpr ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i), hy⟩

end PaperLib.Metric

end CoveringEntropy

/-! ### 4. Tempered $\ell^2(\mathbb{Z})$ Pullback Attractors and Entropy Estimate -/

namespace PaperLib.Dynamics

section PullbackAttractorLp

section TailInter

variable {Ω₁ Ω₂ X : Type*} [TopologicalSpace X]

/-- For any `T₀ : ℝ≥0`, `pullbackRandomOmegaLimit` equals the tail intersection over `τ ≥ T₀`. -/
theorem pullbackRandomOmegaLimit_eq_iInter_ge (θ₁ : ℝ → Ω₁ → Ω₁) (θ₂ : ℝ → Ω₂ → Ω₂)
    (Φ : ℝ≥0 → Ω₁ → Ω₂ → X → X) (K : Ω₁ → Ω₂ → Set X) (ω₁ : Ω₁) (ω₂ : Ω₂) (T₀ : ℝ≥0) :
    pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂ =
      ⋂ (τ : ℝ≥0) (_ : T₀ ≤ τ), closure (⋃ (t : ℝ≥0) (_ : τ ≤ t),
        Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) ''
          K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂)) := by
  rw [pullbackRandomOmegaLimit_def]
  refine Subset.antisymm (fun _ hy ↦ mem_iInter₂.mpr fun τ _ ↦ mem_iInter.mp hy τ)
    (fun _ hy ↦ mem_iInter.mpr fun τ ↦ ?_)
  have hmem := mem_iInter₂.mp hy (max τ T₀) (le_max_right τ T₀)
  refine closure_mono ?_ hmem
  exact iUnion₂_mono' fun t ht ↦ ⟨t, (le_max_left τ T₀).trans ht, Subset.rfl⟩

end TailInter

section TemperedExistence

variable {Ω₁ Ω₂ : Type*} {θ₁ : ℝ → Ω₁ → Ω₁} {θ₂ : ℝ → Ω₂ → Ω₂}
  {Φ : ℝ≥0 → Ω₁ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
  {K : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)}

private lemma tempered_cocycle_split {B : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsParametricFlow θ₂)
    (hΦ_add : ∀ (t τ : ℝ≥0) (ω₁ : Ω₁) (ω₂ : Ω₂) (x : lp (fun _ : ℤ ↦ ℝ) 2),
      Φ (t + τ) ω₁ ω₂ x = Φ t (θ₁ (τ : ℝ) ω₁) (θ₂ (τ : ℝ) ω₂) (Φ τ ω₁ ω₂ x))
    (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) K)
    (ω₁ : Ω₁) (ω₂ : Ω₂) (hB : B ∈ temperedUniverse θ₁ θ₂) (T_star : ℝ≥0) :
    ∃ T_tot : ℝ≥0, ∀ ⦃t : ℝ≥0⦄, T_tot ≤ t →
      ∀ x ∈ B (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
        ∃ y ∈ K (θ₁ (-(T_star : ℝ)) ω₁) (θ₂ (-(T_star : ℝ)) ω₂),
          Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) x =
            Φ T_star (θ₁ (-(T_star : ℝ)) ω₁) (θ₂ (-(T_star : ℝ)) ω₂) y := by
  obtain ⟨T_B, _, hT_B⟩ := hK_abs.absorbs (θ₁ (-(T_star : ℝ)) ω₁) (θ₂ (-(T_star : ℝ)) ω₂) hB
  refine ⟨T_star + T_B, fun t ht x hx ↦ ?_⟩
  let s : ℝ≥0 := t - T_star
  have ht_eq : T_star + s = t := add_tsub_cancel_of_le (le_trans le_self_add ht)
  have hshift₁ : θ₁ (-(s : ℝ)) (θ₁ (-(T_star : ℝ)) ω₁) = θ₁ (-(t : ℝ)) ω₁ := by
    rw [← hθ₁.map_add]; congr 2; rw [← ht_eq, NNReal.coe_add]; ring
  have hshift₂ : θ₂ (-(s : ℝ)) (θ₂ (-(T_star : ℝ)) ω₂) = θ₂ (-(t : ℝ)) ω₂ := by
    rw [← hθ₂.map_add]; congr 2; rw [← ht_eq, NNReal.coe_add]; ring
  have hc₁ : θ₁ (s : ℝ) (θ₁ (-(t : ℝ)) ω₁) = θ₁ (-(T_star : ℝ)) ω₁ := by
    rw [← hθ₁.map_add]; congr 2; rw [← ht_eq, NNReal.coe_add]; ring
  have hc₂ : θ₂ (s : ℝ) (θ₂ (-(t : ℝ)) ω₂) = θ₂ (-(T_star : ℝ)) ω₂ := by
    rw [← hθ₂.map_add]; congr 2; rw [← ht_eq, NNReal.coe_add]; ring
  refine ⟨Φ s (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) x,
    hT_B s (le_tsub_of_add_le_left ht) ⟨x, by rwa [hshift₁, hshift₂], by rw [hshift₁, hshift₂]⟩,
    ?_⟩
  rw [← ht_eq, hΦ_add, ht_eq, hc₁, hc₂]

/-- **Asymptotic compactness in $\ell^2(\mathbb{Z}, \mathbb{R})$**: if `K` is
`temperedUniverse`-pullback absorbing and `Φ` is asymptotically null on `K`, then `Φ` is
`temperedUniverse`-pullback asymptotically compact. -/
theorem isPullbackAsymptoticallyCompact_of_isAsymptoticallyNullOn
    [MeasurableSpace Ω₂]
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsParametricFlow θ₂)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousCocycle θ₁ θ₂ Φ)
    (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) K)
    (hK_null : IsAsymptoticallyNullOn θ₁ θ₂ Φ K) :
    IsPullbackAsymptoticallyCompact θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) := by
  classical
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  intro ω₁ ω₂ B hB t ht x hx
  let p : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 := fun n ↦
    Φ (t n) (θ₁ (-(t n : ℝ)) ω₁) (θ₂ (-(t n : ℝ)) ω₂) (x n)
  obtain ⟨T_abs, _, hT_abs⟩ := hK_abs.absorbs ω₁ ω₂ hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop T_abs))
  have hK_bdd : Bornology.IsBounded (K ω₁ ω₂) :=
    isBounded_of_mem_temperedUniverse hK_abs.mem ω₁ ω₂
  let r₀ : ℝ := familyNorm K ω₁ ω₂
  have hp_tb : TotallyBounded (Set.range fun n ↦ p (n + N₀)) := by
    refine Metric.totallyBounded_of_forall_tailSqEnergy_le (r₀ := r₀) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have hmem : p (n + N₀) ∈ K ω₁ ω₂ :=
        hT_abs (t (n + N₀)) (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) ⟨x (n + N₀), hx (n + N₀), rfl⟩
      exact norm_le_familyNorm hK_bdd hmem
    · intro ε hε
      obtain ⟨T₁, I₀, hT₁⟩ := hK_null ω₁ ω₂ (sq_pos_of_pos (half_pos hε))
      obtain ⟨T_tot, hT_tot⟩ :=
        tempered_cocycle_split hθ₁ hθ₂ hΦ.map_add hK_abs ω₁ ω₂ hB T₁
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop T_tot))
      have h_each : ∀ n : ℕ, ∃ I_n : ℕ, tailSqEnergy I_n (p (n + N₀)) ≤ (ε / 2) ^ 2 := fun n ↦
        ((tendsto_order.mp (tendsto_tailSqEnergy_atTop (p (n + N₀)))).2 _
          (sq_pos_of_pos (half_pos hε))).exists.imp fun _ hI ↦ hI.le
      choose I_fun hI_fun using h_each
      let I_max : ℕ := max I₀ ((Finset.range N₁).sup I_fun)
      refine ⟨I_max, ?_⟩
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n N₁ with hn | hn
      · exact (tailSqEnergy_anti (le_trans (Finset.le_sup (Finset.mem_range.mpr hn))
          (le_max_right _ _)) _).trans (hI_fun n)
      · obtain ⟨y, hy, heq⟩ := hT_tot (hN₁ (n + N₀) (hn.trans (Nat.le_add_right n N₀)))
          (x (n + N₀)) (hx (n + N₀))
        change tailSqEnergy I_max (p (n + N₀)) ≤ (ε / 2) ^ 2
        rw [show p (n + N₀) = Φ T₁ (θ₁ (-(T₁ : ℝ)) ω₁) (θ₂ (-(T₁ : ℝ)) ω₂) y from heq]
        exact (tailSqEnergy_anti (le_max_left _ _) _).trans (hT₁ le_rfl y hy)
  have hcomp : IsCompact (closure (Set.range fun n ↦ p (n + N₀))) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hp_tb.closure, isClosed_closure.isComplete⟩
  obtain ⟨a, _, φ, hφ, ha⟩ := hcomp.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨a, fun k ↦ φ k + N₀, fun _ _ hkl ↦ Nat.add_lt_add_right (hφ hkl) N₀, ha⟩

/-- **Existence of tempered $\ell^2(\mathbb{Z})$ pullback attractors**: `pullbackRandomOmegaLimit`
is a `temperedUniverse`-pullback attractor whenever `K` is a `P`-null-measurable closed nonempty
`temperedUniverse`-pullback absorbing set on which `Φ` is asymptotically null. -/
theorem isPullbackAttractor_pullbackRandomOmegaLimit_of_isAsymptoticallyNullOn
    [MeasurableSpace Ω₂] {P : Measure Ω₂}
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousCocycle θ₁ θ₂ Φ)
    (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (hK_null : IsAsymptoticallyNullOn θ₁ θ₂ Φ K) :
    IsPullbackAttractor P θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂)
      (pullbackRandomOmegaLimit θ₁ θ₂ Φ K) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact isPullbackAttractor_pullbackRandomOmegaLimit hθ₁ hθ₂ hΦ
    isInclusionClosed_temperedUniverse (fun _ hD ↦ isNonemptyFamily_of_mem_temperedUniverse hD)
    hK_abs hK_meas (isPullbackAsymptoticallyCompact_of_isAsymptoticallyNullOn
      hθ₁ hθ₂.isParametricFlow hΦ hK_abs hK_null)

/-- **Unique existence of tempered $\ell^2(\mathbb{Z})$ pullback attractors**: under the
hypotheses of `isPullbackAttractor_pullbackRandomOmegaLimit_of_isAsymptoticallyNullOn`, there
exists a unique `temperedUniverse`-pullback attractor for `Φ`. -/
theorem existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn
    [MeasurableSpace Ω₂] {P : Measure Ω₂}
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousCocycle θ₁ θ₂ Φ)
    (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (hK_null : IsAsymptoticallyNullOn θ₁ θ₂ Φ K) :
    ∃! A : Ω₁ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2),
      IsPullbackAttractor P θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) A :=
  let hA := isPullbackAttractor_pullbackRandomOmegaLimit_of_isAsymptoticallyNullOn
    hθ₁ hθ₂ hΦ hK_abs hK_meas hK_null
  ⟨pullbackRandomOmegaLimit θ₁ θ₂ Φ K, hA,
    fun _ hA' ↦ hA'.eq_of_isPullbackAttractor hθ₁ hθ₂.isParametricFlow hA⟩

/-- **Kolmogorov $\varepsilon$-entropy upper bound for tempered $\ell^2(\mathbb{Z})$ pullback
attractors**: if `tailSqEnergy I₀ (Φ t (θ₁ (-t) ω₁) (θ₂ (-t) ω₂) u) ≤ (ε / 2) ^ 2` for all
`t ≥ T₀` and `u ∈ K (θ₁ (-t) ω₁) (θ₂ (-t) ω₂)`, then the Kolmogorov $\varepsilon$-entropy of
`pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂` is at most
`(2 * I₀ + 1) * log (⌊2 * familyNorm K ω₁ ω₂ * √(2 * I₀ + 1) / ε⌋₊ + 1)`. -/
theorem kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_le
    [MeasurableSpace Ω₂] {P : Measure Ω₂}
    (hθ₁ : IsParametricFlow θ₁) (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousCocycle θ₁ θ₂ Φ)
    (hK_abs : IsPullbackAbsorbing θ₁ θ₂ Φ (temperedUniverse θ₁ θ₂) K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (hK_null : IsAsymptoticallyNullOn θ₁ θ₂ Φ K)
    (ω₁ : Ω₁) (ω₂ : Ω₂) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ≥0) (I₀ : ℕ)
    (htail : ∀ ⦃t : ℝ≥0⦄, T₀ ≤ t → ∀ u ∈ K (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂),
      tailSqEnergy I₀ (Φ t (θ₁ (-(t : ℝ)) ω₁) (θ₂ (-(t : ℝ)) ω₂) u) ≤ (ε / 2) ^ 2) :
    Metric.kolmogorovEpsilonEntropy ε (pullbackRandomOmegaLimit θ₁ θ₂ Φ K ω₁ ω₂) ≤
      ENNReal.ofReal ((2 * (I₀ : ℝ) + 1) *
        Real.log ((⌊2 * familyNorm K ω₁ ω₂ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1 : ℕ) : ℝ)) := by
  have hA := isPullbackAttractor_pullbackRandomOmegaLimit_of_isAsymptoticallyNullOn
    hθ₁ hθ₂ hΦ hK_abs hK_meas hK_null
  have hK_bdd : Bornology.IsBounded (K ω₁ ω₂) :=
    isBounded_of_mem_temperedUniverse hK_abs.mem ω₁ ω₂
  have h_sub : ∀ (τ₁ : Ω₁) (τ₂ : Ω₂),
      pullbackRandomOmegaLimit θ₁ θ₂ Φ K τ₁ τ₂ ⊆ K τ₁ τ₂ := fun τ₁ τ₂ ↦ by
    obtain ⟨T_K, _, hT_K⟩ := hK_abs.absorbs τ₁ τ₂ hK_abs.mem
    rw [pullbackRandomOmegaLimit_eq_iInter_ge (T₀ := T_K)]
    exact (iInter₂_subset T_K le_rfl).trans
      (closure_minimal (iUnion₂_subset fun t ht ↦ hT_K t ht) (hK_meas.isClosed τ₁ τ₂))
  have hinv := hA.invariant T₀ (θ₁ (-(T₀ : ℝ)) ω₁) (θ₂ (-(T₀ : ℝ)) ω₂)
  rw [hθ₁.map_neg_cancel, hθ₂.isParametricFlow.map_neg_cancel] at hinv
  refine Metric.kolmogorovEpsilonEntropy_le_of_tailSqEnergy_le
    (familyNorm_nonneg K ω₁ ω₂) hε
    (fun z hz ↦ norm_le_familyNorm hK_bdd (h_sub ω₁ ω₂ hz))
    fun z hz ↦ ?_
  rw [← hinv] at hz
  rcases hz with ⟨u, hu, rfl⟩
  exact htail le_rfl u (h_sub _ _ hu)

/-- The additive translation flow `fun (t τ : ℝ) ↦ τ + t` is a parametric flow on `ℝ`. -/
theorem isParametricFlow_add_right : IsParametricFlow (fun (t τ : ℝ) ↦ τ + t) :=
  ⟨funext fun τ ↦ add_zero τ, fun s t τ ↦ (add_assoc τ s t).symm⟩

/-- **Nonautonomous tempered $\ell^2(\mathbb{Z})$ pullback attractor existence**: specialization of
`existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn` to `Ω₁ = ℝ` with the deterministic
time-shift flow `θ₁ t τ = τ + t`. -/
theorem existsUnique_isPullbackAttractor_nonautonomous
    [MeasurableSpace Ω₂] {P : Measure Ω₂}
    {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → ℝ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : ℝ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousCocycle (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ)
    (hK_abs : IsPullbackAbsorbing (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ
      (temperedUniverse (fun (t τ : ℝ) ↦ τ + t) θ₂) K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (hK_null : IsAsymptoticallyNullOn (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ K) :
    ∃! A : ℝ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2),
      IsPullbackAttractor P (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ
        (temperedUniverse (fun (t τ : ℝ) ↦ τ + t) θ₂) A :=
  existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn
    isParametricFlow_add_right hθ₂ hΦ hK_abs hK_meas hK_null

/-- **Nonautonomous Kolmogorov $\varepsilon$-entropy upper bound**: specialization of
`kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_le` to `Ω₁ = ℝ` with `θ₁ t τ = τ + t`. -/
theorem kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_nonautonomous_le
    [MeasurableSpace Ω₂] {P : Measure Ω₂}
    {θ₂ : ℝ → Ω₂ → Ω₂}
    {Φ : ℝ≥0 → ℝ → Ω₂ → lp (fun _ : ℤ ↦ ℝ) 2 → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : ℝ → Ω₂ → Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hθ₂ : IsMeasurableParametricFlow θ₂ P)
    (hΦ : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      IsContinuousCocycle (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ)
    (hK_abs : IsPullbackAbsorbing (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ
      (temperedUniverse (fun (t τ : ℝ) ↦ τ + t) θ₂) K)
    (hK_meas : IsNullMeasurableRandomSet P K)
    (hK_null : IsAsymptoticallyNullOn (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ K)
    (τ : ℝ) (ω₂ : Ω₂) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ≥0) (I₀ : ℕ)
    (htail : ∀ ⦃t : ℝ≥0⦄, T₀ ≤ t → ∀ u ∈ K (τ + -(t : ℝ)) (θ₂ (-(t : ℝ)) ω₂),
      tailSqEnergy I₀ (Φ t (τ + -(t : ℝ)) (θ₂ (-(t : ℝ)) ω₂) u) ≤ (ε / 2) ^ 2) :
    Metric.kolmogorovEpsilonEntropy ε
        (pullbackRandomOmegaLimit (fun (t τ : ℝ) ↦ τ + t) θ₂ Φ K τ ω₂) ≤
      ENNReal.ofReal ((2 * (I₀ : ℝ) + 1) *
        Real.log ((⌊2 * familyNorm K τ ω₂ * Real.sqrt (2 * I₀ + 1) / ε⌋₊ + 1 : ℕ) : ℝ)) :=
  kolmogorovEpsilonEntropy_pullbackRandomOmegaLimit_le
    isParametricFlow_add_right hθ₂ hΦ hK_abs hK_meas hK_null τ ω₂ hε T₀ I₀ htail

end TemperedExistence

end PullbackAttractorLp

/-! ### 5. Infinite-Dimensional Positive and Negative Witnesses -/

section Witnesses

private lemma memℓp_geomHalf : Memℓp (fun i : ℤ ↦ (1 / 2 : ℝ) ^ i.natAbs) 2 := by
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [summable_int_iff_summable_nat_and_neg]
  have hsum : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) ^ 2) := by
    have h14 : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    exact h14.congr fun n ↦ by
      rw [← pow_mul, mul_comm n 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  exact ⟨hsum, by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hsum⟩

/-- Geometric bilateral sequence `((1 / 2) ^ |i|)_{i ∈ ℤ}` in `ℓ²(ℤ, ℝ)`. -/
@[expose] noncomputable def geomHalfSeq : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun i : ℤ ↦ (1 / 2 : ℝ) ^ i.natAbs, (by exact memℓp_geomHalf)⟩

/-- Coordinate evaluation of `PaperLib.Dynamics.geomHalfSeq`. -/
@[simp, grind =]
theorem geomHalfSeq_apply (i : ℤ) : geomHalfSeq i = (1 / 2 : ℝ) ^ i.natAbs := rfl

/-- Asymptotically null affine contraction cocycle `Φ t _ _ u = a + exp(-t) • (u - a)` in
`ℓ²(ℤ, ℝ)` converging to `a = geomHalfSeq`. -/
@[expose] noncomputable def geomAffineCocycle (t : ℝ≥0) (_ _ : Unit) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    lp (fun _ : ℤ ↦ ℝ) 2 :=
  geomHalfSeq + Real.exp (-(t : ℝ)) • (u - geomHalfSeq)

/-- Evaluation of `PaperLib.Dynamics.geomAffineCocycle`. -/
@[simp, grind =]
theorem geomAffineCocycle_apply (t : ℝ≥0) (ω₁ ω₂ : Unit) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    geomAffineCocycle t ω₁ ω₂ u = geomHalfSeq + Real.exp (-(t : ℝ)) • (u - geomHalfSeq) := rfl

/-- Positive infinite-dimensional witness: `geomAffineCocycle` on `ℓ²(ℤ, ℝ)` satisfies every
hypothesis of `existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn` with absorbing ball
`Metric.closedBall geomHalfSeq 1` and admits the unique tempered pullback attractor
`fun _ _ ↦ {geomHalfSeq}`. -/
theorem existsUnique_isPullbackAttractor_geomAffineCocycle :
    ∃! A : Unit → Unit → Set (lp (fun _ : ℤ ↦ ℝ) 2),
      IsPullbackAttractor (Measure.dirac ()) (fun (_ : ℝ) (ω : Unit) ↦ ω)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) geomAffineCocycle
        (temperedUniverse (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)) A ∧
        A = fun _ _ ↦ ({geomHalfSeq} : Set (lp (fun _ : ℤ ↦ ℝ) 2)) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  let θ : ℝ → Unit → Unit := fun _ ω ↦ ω
  let P : Measure Unit := Measure.dirac ()
  let K : Unit → Unit → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ Metric.closedBall geomHalfSeq 1
  have hθ : IsParametricFlow θ := isParametricFlow_id Unit
  have hθP : IsMeasurableParametricFlow θ P := ⟨hθ, measurable_snd, fun _ ↦ MeasurePreserving.id P⟩
  have hcont_unc : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦
      geomHalfSeq + Real.exp (-(p.1 : ℝ)) • (p.2 - geomHalfSeq)) :=
    continuous_const.add ((Real.continuous_exp.comp
      (NNReal.continuous_coe.comp continuous_fst).neg).smul (continuous_snd.sub continuous_const))
  have hΦ : IsContinuousCocycle θ θ geomAffineCocycle := by
    refine ⟨fun _ ↦ ?_, fun _ _ u ↦ by simp, fun t τ _ _ u ↦ ?_, fun t _ _ ↦ ?_⟩
    · have : Measurable (fun p : ℝ≥0 × Unit × lp (fun _ : ℤ ↦ ℝ) 2 ↦ (p.1, p.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      exact hcont_unc.measurable.comp this
    · simp only [geomAffineCocycle_apply, add_sub_cancel_left, smul_smul, NNReal.coe_add, neg_add,
        Real.exp_add]
    · exact hcont_unc.comp (continuous_const.prodMk continuous_id)
  have hK_mem : K ∈ temperedUniverse θ θ :=
    const_mem_temperedUniverse_of_isBounded ⟨geomHalfSeq, Metric.mem_closedBall_self zero_le_one⟩
      Metric.isBounded_closedBall
  have hK_abs : IsPullbackAbsorbing θ θ geomAffineCocycle (temperedUniverse θ θ) K := by
    refine ⟨hK_mem, fun _ _ B hB ↦ ?_⟩
    have hlim : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * (familyNorm B () () + ‖geomHalfSeq‖))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))).mul_const _
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds zero_lt_one))
    refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht _ ⟨u, hu, h_eq⟩ ↦ ?_⟩
    rw [← h_eq, Metric.mem_closedBall, dist_eq_norm, geomAffineCocycle_apply, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : ‖u - geomHalfSeq‖ ≤ familyNorm B () () + ‖geomHalfSeq‖ :=
      (norm_sub_le u geomHalfSeq).trans
        (add_le_add_left (norm_le_familyNorm (isBounded_of_mem_temperedUniverse hB () ()) hu) _)
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans
      (hT t ((le_max_left T 1).trans ht))
  have hK_meas : IsNullMeasurableRandomSet P K :=
    ⟨fun _ _ ↦ ⟨Metric.isClosed_closedBall, ⟨geomHalfSeq, Metric.mem_closedBall_self zero_le_one⟩⟩,
      fun x _ ↦ by
        let c : ℝ := Metric.infDist x (Metric.closedBall geomHalfSeq 1)
        exact (measurable_const (a := c)).nullMeasurable⟩
  have hK_null : IsAsymptoticallyNullOn θ θ geomAffineCocycle K := by
    intro _ _ ε hε
    obtain ⟨I₀, hI₀⟩ := ((tendsto_order.mp (tendsto_tailSqEnergy_atTop geomHalfSeq)).2
      (ε / 4) (by positivity)).exists
    have hlim : Tendsto (fun t : ℝ≥0 ↦ 2 * Real.exp (-2 * (t : ℝ))) atTop (𝓝 0) := by
      have h_pos : Tendsto (fun t : ℝ≥0 ↦ (2 : ℝ) * (t : ℝ)) atTop atTop :=
        (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have h_coe : Tendsto (fun t : ℝ≥0 ↦ -2 * (t : ℝ)) atTop atBot := by
        simpa only [neg_mul] using tendsto_neg_atBot_iff.mpr h_pos
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp h_coe)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds (half_pos hε)))
    refine ⟨T, I₀, fun t ht u hu ↦ ?_⟩
    rw [geomAffineCocycle_apply]
    have h1 := tailSqEnergy_add_le I₀ geomHalfSeq (Real.exp (-(t : ℝ)) • (u - geomHalfSeq))
    rw [tailSqEnergy_smul] at h1
    have h2 : tailSqEnergy I₀ (u - geomHalfSeq) ≤ 1 := by
      have hu_ball : u ∈ Metric.closedBall geomHalfSeq 1 := hu
      have hdist : ‖u - geomHalfSeq‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hu_ball
      exact (tailSqEnergy_le_norm_sq I₀ _).trans (by nlinarith [norm_nonneg (u - geomHalfSeq)])
    have hexp_sq : Real.exp (-(t : ℝ)) ^ 2 = Real.exp (-2 * (t : ℝ)) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h3 : 2 * (Real.exp (-(t : ℝ)) ^ 2 * tailSqEnergy I₀ (u - geomHalfSeq)) ≤ ε / 2 := by
      rw [hexp_sq]
      calc 2 * (Real.exp (-2 * (t : ℝ)) * tailSqEnergy I₀ (u - geomHalfSeq))
        _ ≤ 2 * (Real.exp (-2 * (t : ℝ)) * 1) := by gcongr
        _ = 2 * Real.exp (-2 * (t : ℝ)) := by ring
        _ ≤ ε / 2 := hT t ht
    linarith [hI₀]
  obtain ⟨A, _hA, hA_uniq⟩ := existsUnique_isPullbackAttractor_of_isAsymptoticallyNullOn
    hθ hθP hΦ hK_abs hK_meas hK_null
  have h_sing : IsPullbackAttractor P θ θ geomAffineCocycle (temperedUniverse θ θ)
      (fun _ _ ↦ ({geomHalfSeq} : Set (lp (fun _ : ℤ ↦ ℝ) 2))) := by
    refine ⟨const_mem_temperedUniverse_of_isBounded (singleton_nonempty _)
        Bornology.isBounded_singleton,
      ⟨fun _ _ ↦ ⟨isClosed_singleton, singleton_nonempty _⟩,
        fun x _ ↦ by
          let c : ℝ := Metric.infDist x ({geomHalfSeq} : Set (lp (fun _ : ℤ ↦ ℝ) 2))
          exact (measurable_const (a := c)).nullMeasurable⟩,
      fun _ _ ↦ isCompact_singleton, fun t _ _ ↦ by ext y; simp, fun B hB _ _ ↦ ?_⟩
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    have hlim : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * (familyNorm B () () + ‖geomHalfSeq‖))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, zero_mul] using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))).mul_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hlim)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun t ↦
        Metric.hausdorffESemidist_le_iff.mpr ?_)
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.infEDist_singleton, edist_dist, dist_eq_norm, geomAffineCocycle_apply,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((norm_sub_le u geomHalfSeq).trans
      (add_le_add_left (norm_le_familyNorm (isBounded_of_mem_temperedUniverse hB () ()) hu) _))
      (Real.exp_pos _).le)
  exact ⟨fun _ _ ↦ {geomHalfSeq}, ⟨h_sing, rfl⟩, fun A' ⟨hA', _⟩ ↦ hA_uniq A' hA' ▸
    (hA_uniq _ h_sing).symm⟩

/-- Radial unit-ball contraction cocycle on `ℓ²(ℤ, ℝ)`:
`Φ_rad t _ _ u = (max 1 (exp(-t) * ‖u‖) / max 1 ‖u‖) • u`, which preserves `Metric.closedBall 0 1`
pointwise and contracts outer vectors radially into the closed unit ball. -/
@[expose] noncomputable def radialUnitBallCocycle (t : ℝ≥0) (_ _ : Unit)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  (max 1 (Real.exp (-(t : ℝ)) * ‖u‖) / max 1 ‖u‖) • u

/-- Evaluation of `PaperLib.Dynamics.radialUnitBallCocycle`. -/
@[simp, grind =]
theorem radialUnitBallCocycle_apply (t : ℝ≥0) (ω₁ ω₂ : Unit) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    radialUnitBallCocycle t ω₁ ω₂ u = (max 1 (Real.exp (-(t : ℝ)) * ‖u‖) / max 1 ‖u‖) • u :=
  rfl

private lemma norm_radialUnitBallCocycle (t : ℝ≥0) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖radialUnitBallCocycle t () () u‖ =
      if ‖u‖ ≤ 1 then ‖u‖ else max 1 (Real.exp (-(t : ℝ)) * ‖u‖) := by
  rw [radialUnitBallCocycle_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  split_ifs with hu
  · have hexp : Real.exp (-(t : ℝ)) * ‖u‖ ≤ 1 := by
      have hexp1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
      nlinarith [norm_nonneg u]
    rw [max_eq_left hexp, max_eq_left hu, div_one, one_mul]
  · have hu1 : 1 ≤ ‖u‖ := (not_le.mp hu).le
    rw [max_eq_right hu1, div_mul_cancel₀ _ (by linarith)]

private lemma radialUnitBallCocycle_of_norm_le_one (t : ℝ≥0) {u : lp (fun _ : ℤ ↦ ℝ) 2}
    (hu : ‖u‖ ≤ 1) : radialUnitBallCocycle t () () u = u := by
  have hexp : Real.exp (-(t : ℝ)) * ‖u‖ ≤ 1 := by
    have hexp1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    nlinarith [norm_nonneg u]
  rw [radialUnitBallCocycle_apply, max_eq_left hexp, max_eq_left hu, div_one, one_smul]

/-- `PaperLib.Dynamics.radialUnitBallCocycle` is a continuous cocycle over trivial parameter
spaces. -/
theorem isContinuousCocycle_radialUnitBallCocycle :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    IsContinuousCocycle (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      radialUnitBallCocycle := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have hnum : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦
      max (1 : ℝ) (Real.exp (-(p.1 : ℝ)) * ‖p.2‖)) :=
    continuous_const.max ((Real.continuous_exp.comp
      (NNReal.continuous_coe.comp continuous_fst).neg).mul continuous_snd.norm)
  have hden : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦ max (1 : ℝ) ‖p.2‖) :=
    continuous_const.max continuous_snd.norm
  have hcont_unc : Continuous (fun p : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2 ↦
      (max 1 (Real.exp (-(p.1 : ℝ)) * ‖p.2‖) / max 1 ‖p.2‖) • p.2) :=
    (hnum.div hden fun p ↦ (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖p.2‖)).ne').smul
      continuous_snd
  refine ⟨fun _ ↦ ?_, fun _ _ u ↦ ?_, fun t τ _ _ u ↦ ?_, fun t _ _ ↦ ?_⟩
  · exact hcont_unc.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  · simp [radialUnitBallCocycle_apply,
      div_self (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖u‖)).ne']
  · by_cases hu : ‖u‖ ≤ 1
    · rw [radialUnitBallCocycle_of_norm_le_one (t + τ) hu,
        radialUnitBallCocycle_of_norm_le_one τ hu,
        radialUnitBallCocycle_of_norm_le_one t hu]
    · have hu1 : 1 ≤ ‖u‖ := (not_le.mp hu).le
      have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
      let w : lp (fun _ : ℤ ↦ ℝ) 2 := radialUnitBallCocycle τ () () u
      have hw_norm : ‖w‖ = max 1 (Real.exp (-(τ : ℝ)) * ‖u‖) := by
        change ‖radialUnitBallCocycle τ () () u‖ = _
        rw [norm_radialUnitBallCocycle, ite_eq_right_iff]
        intro h
        exact absurd h hu
      have hw1 : 1 ≤ ‖w‖ := hw_norm ▸ le_max_left _ _
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw1
      have hmax : max 1 (Real.exp (-(t : ℝ)) * max 1 (Real.exp (-(τ : ℝ)) * ‖u‖)) =
          max 1 (Real.exp (-((t + τ : ℝ≥0) : ℝ)) * ‖u‖) := by
        rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← max_assoc,
          max_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)), ← mul_assoc,
          ← Real.exp_add, NNReal.coe_add, neg_add]
      change radialUnitBallCocycle (t + τ) () () u = radialUnitBallCocycle t () () w
      rw [radialUnitBallCocycle_apply (t + τ), radialUnitBallCocycle_apply t, max_eq_right hu1,
        max_eq_right hw1, hw_norm]
      change (max 1 (Real.exp (-((t + τ : ℝ≥0) : ℝ)) * ‖u‖) / ‖u‖) • u =
        (max 1 (Real.exp (-(t : ℝ)) * max 1 (Real.exp (-(τ : ℝ)) * ‖u‖)) /
          max 1 (Real.exp (-(τ : ℝ)) * ‖u‖)) • radialUnitBallCocycle τ () () u
      rw [radialUnitBallCocycle_apply, max_eq_right hu1, smul_smul, hmax]
      congr 1
      rw [← hw_norm]
      field_simp [hu_pos.ne', hw_pos.ne']
  · exact hcont_unc.comp (continuous_const.prodMk continuous_id)

/-- The unit closed ball `fun _ _ ↦ Metric.closedBall 0 1` is `temperedUniverse`-pullback
absorbing for `radialUnitBallCocycle`. -/
theorem isPullbackAbsorbing_radialUnitBallCocycle_closedBall :
    IsPullbackAbsorbing (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      radialUnitBallCocycle
      (temperedUniverse (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω))
      (fun _ _ ↦ Metric.closedBall 0 1) := by
  refine ⟨const_closedBall_mem_temperedUniverse zero_le_one, fun _ _ B hB ↦ ?_⟩
  have hlim := tendsto_exp_neg_mul_familyNorm_sq_nnreal hB (by norm_num : (0 : ℝ) < 2) () ()
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds zero_lt_one))
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht _ ⟨u, hu, h_eq⟩ ↦ ?_⟩
  rw [← h_eq, Metric.mem_closedBall, dist_zero_right, norm_radialUnitBallCocycle]
  split_ifs with hu1
  · exact hu1
  · have hsq : (Real.exp (-(t : ℝ)) * familyNorm B () ()) ^ 2 ≤ 1 := by
      have h_eq' : (Real.exp (-(t : ℝ)) * familyNorm B () ()) ^ 2 =
          Real.exp (-2 * (t : ℝ)) * familyNorm B () () ^ 2 := by
        rw [mul_pow, ← Real.exp_natCast_mul,
          show ((2 : ℕ) : ℝ) * -(t : ℝ) = -2 * (t : ℝ) by push_cast; ring]
      exact h_eq' ▸ hT t ((le_max_left T 1).trans ht)
    have hmul1 : Real.exp (-(t : ℝ)) * familyNorm B () () ≤ 1 := by nlinarith
    have hle : Real.exp (-(t : ℝ)) * ‖u‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        (norm_le_familyNorm (isBounded_of_mem_temperedUniverse hB () ()) hu)
        (Real.exp_pos _).le).trans hmul1
    exact max_le le_rfl hle

/-- Negative witness: `radialUnitBallCocycle` fails `IsAsymptoticallyNullOn` on its absorbing
unit closed ball `fun _ _ ↦ Metric.closedBall 0 1`. -/
theorem not_isAsymptoticallyNullOn_radialUnitBallCocycle_closedBall :
    ¬ IsAsymptoticallyNullOn (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)
      radialUnitBallCocycle (fun _ _ ↦ Metric.closedBall 0 1) := by
  intro hnull
  obtain ⟨T, I₀, hT⟩ := hnull () () (by norm_num : (0 : ℝ) < 1 / 2)
  let e : lp (fun _ : ℤ ↦ ℝ) 2 := lp.single (E := fun _ : ℤ ↦ ℝ) 2 ((I₀ : ℤ) + 1) 1
  have he_mem : e ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
    norm_num
  have hle := hT (le_refl T) e he_mem
  have hfix : radialUnitBallCocycle T () () e = e :=
    radialUnitBallCocycle_of_norm_le_one T (by simpa [Metric.mem_closedBall, dist_zero_right] using
      he_mem)
  rw [hfix, tailSqEnergy_single] at hle
  have hlt : (I₀ : ℤ) < |(I₀ : ℤ) + 1| := by
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (I₀ : ℤ) + 1)]
    omega
  simp only [hlt, ↓reduceIte, one_pow] at hle
  norm_num at hle

/-- Negative witness: `radialUnitBallCocycle` admits a `temperedUniverse`-pullback absorbing
closed ball yet admits no `temperedUniverse`-pullback attractor in `ℓ²(ℤ, ℝ)`. -/
theorem not_exists_isPullbackAttractor_radialUnitBallCocycle :
    ¬ ∃ A : Unit → Unit → Set (lp (fun _ : ℤ ↦ ℝ) 2),
      IsPullbackAttractor (Measure.dirac ()) (fun (_ : ℝ) (ω : Unit) ↦ ω)
        (fun (_ : ℝ) (ω : Unit) ↦ ω) radialUnitBallCocycle
        (temperedUniverse (fun (_ : ℝ) (ω : Unit) ↦ ω) (fun (_ : ℝ) (ω : Unit) ↦ ω)) A := by
  rintro ⟨A, hA⟩
  let B : Unit → Unit → Set (lp (fun _ : ℤ ↦ ℝ) 2) := fun _ _ ↦ Metric.closedBall 0 1
  have h_const : (fun t : ℝ≥0 ↦ Metric.hausdorffESemidist
      (radialUnitBallCocycle t () () '' B () ()) (A () ())) =
      fun _ : ℝ≥0 ↦ Metric.hausdorffESemidist (B () ()) (A () ()) := by
    funext t
    congr 1
    ext y
    refine ⟨?_, fun hy ↦ ⟨y, hy, radialUnitBallCocycle_of_norm_le_one t
      (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy)⟩⟩
    rintro ⟨u, hu, rfl⟩
    rwa [radialUnitBallCocycle_of_norm_le_one t
      (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hu)]
  have h0 : Metric.hausdorffESemidist (B () ()) (A () ()) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      (h_const ▸ hA.attracts (const_closedBall_mem_temperedUniverse zero_le_one) () ())
  have hsub : B () () ⊆ A () () :=
    ((hA.isNullMeasurableRandomSet.isClosed () ()).hausdorffESemidist_eq_zero_iff).mp h0
  let u : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 := fun n ↦ lp.single (E := fun _ : ℤ ↦ ℝ) 2 (n : ℤ) 1
  have hu_mem : ∀ n : ℕ, u n ∈ A () () := fun n ↦ hsub (by
    rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]; norm_num)
  obtain ⟨a, _, φ, hφ, ha⟩ := (hA.isCompact () ()).isSeqCompact hu_mem
  have h_cauchy := ha.cauchySeq
  rw [Metric.cauchySeq_iff] at h_cauchy
  obtain ⟨N, hN⟩ := h_cauchy 1 zero_lt_one
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have hdist : dist (u (φ N)) (u (φ (N + 1))) = Real.sqrt 2 := by
    have h_eq : ‖u (φ N) - u (φ (N + 1))‖ ^ 2 = (2 : ℝ) := by
      have hdisj : (φ N : ℤ) ≠ (φ (N + 1) : ℤ) := Int.ofNat_inj.ne.mpr hne
      have h_rw : u (φ N) - u (φ (N + 1)) =
          ∑ i ∈ ({(φ N : ℤ), (φ (N + 1) : ℤ)} : Finset ℤ),
            lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (if i = (φ N : ℤ) then (1 : ℝ) else -1) := by
        rw [Finset.sum_pair hdisj, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hdisj.symm), sub_eq_add_neg]
        congr 1
        exact (lp.single_neg (E := fun _ : ℤ ↦ ℝ) 2 (φ (N + 1) : ℤ) (1 : ℝ)).symm
      rw [h_rw, lp.norm_sum_single_sq, Finset.sum_pair hdisj]
      simp only [↓reduceIte, hdisj.symm, norm_one, norm_neg]
      norm_num
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), h_eq]
  have hlt : dist (u (φ N)) (u (φ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [hdist] at hlt
  have hsq : Real.sqrt 2 ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
  norm_num at hsq

end Witnesses

end PaperLib.Dynamics
