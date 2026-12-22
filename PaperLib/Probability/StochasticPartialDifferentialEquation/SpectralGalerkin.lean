module

public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Analytic Spectral Semigroups, Galerkin Projections, and Exponential Moments

Analytic spectral heat semigroups, finite-mode spectral Galerkin projections, parabolic fractional
smoothing, temporal Hölder and integrated Parseval estimates, conditional exponential moment
telescoping, and finite-mode Gaussian exponential and polynomial moments on real Hilbert spaces.

## Main declarations

- `HilbertBasis`: `spectralSemigroupOp`, `spectralSemigroup`, `galerkinProj`, `galerkinSubspace`,
  `spectralSmoothingConst`, `spectralWeightedSemigroup`, fractional Galerkin tail bounds, parabolic
  smoothing, temporal fractional Hölder bounds, and integrated Parseval bounds.
- `ProbabilityTheory`: `integral_exp_le_of_condExp_le`, `integral_exp_le_rpow_mul_exp_geom`,
  `integral_exp_le_max_mul_exp_div`, `integrable_exp_mul_sq_of_hasLaw_gaussianReal`,
  `integral_exp_mul_sq_le_of_hasLaw_gaussianReal`, `integrable_exp_mul_norm_sq_sum_basis`,
  `integral_exp_mul_norm_sq_sum_basis_le`, `memLp_two_mul_of_integrable_exp_norm_sq`,
  `integral_norm_pow_two_mul_le_of_integrable_exp_norm_sq`.
- Witnesses: `HilbertBasis.witness_spectralGalerkin_l2`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal lp

namespace HilbertBasis

private lemma abs_exp_neg_mul_max_le_one {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) (t : ℝ) (k : ℕ) :
    |Real.exp (-ev k * max t 0)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [mul_nonneg (hev k) (le_max_right t 0)]

private lemma summable_repr_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (x : H) : Summable fun k ↦ (b.repr x k) ^ 2 := by
  have h0 := b.inSpectralSpace_zero_exp (fun _ ↦ 1) x; rw [inSpectralSpace_iff] at h0
  simpa only [Real.rpow_zero, one_mul] using h0

private lemma tsum_repr_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (x : H) : (∑' k, (b.repr x k) ^ 2) = ‖x‖ ^ 2 := by
  rw [← b.tsum_norm_inner_sq x]
  exact tsum_congr fun k ↦ by rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]

private lemma tendsto_tsum_zero_of_dominated_nat {α : Type*} {l : Filter α}
    {a : α → ℕ → ℝ} {g : ℕ → ℝ} (hg : Summable g) (hnn : ∀ᶠ t in l, ∀ k, 0 ≤ a t k)
    (hdom : ∀ᶠ t in l, ∀ k, a t k ≤ g k) (hpt : ∀ k, Tendsto (fun t ↦ a t k) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑' k, a t k) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hg.hasSum (ε / 2) (half_pos hε)
  have hrem : ∑' k : {k : ℕ // k ∉ s}, g k < ε / 2 := by
    have := hg.sum_add_tsum_subtype_compl s; have hdist := hs s le_rfl
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  have hfin : Tendsto (fun t ↦ ∑ k ∈ s, a t k) l (𝓝 0) := by
    simpa using tendsto_finsetSum s fun k _ ↦ hpt k
  filter_upwards [hnn, hdom, hfin.eventually (gt_mem_nhds (half_pos hε))] with t ht0 htdom htfin
  have hsumm := Summable.of_nonneg_of_le ht0 htdom hg
  have htail := (hsumm.subtype _).tsum_le_tsum (fun k : {k : ℕ // k ∉ s} ↦ htdom k.val)
      (hg.subtype _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg ht0),
    ← hsumm.sum_add_tsum_subtype_compl s]; linarith

/-! ### Analytic Spectral Heat Semigroup and Galerkin Projection -/

section SemigroupAndGalerkin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)

/-- Bounded spectral heat semigroup operator $e^{-t \Lambda}$ (clamped at $\max(t, 0)$). -/
noncomputable def spectralSemigroupOp (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) : H →L[ℝ] H :=
  b.spectralMultiplier (fun k ↦ Real.exp (-ev k * max t 0)) ⟨1, fun k ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [mul_nonneg (hev k) (le_max_right t 0)]⟩

theorem spectralSemigroupOp_def (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) :
    b.spectralSemigroupOp ev hev t = b.spectralMultiplier (fun k ↦ Real.exp (-ev k * max t 0))
      ⟨1, fun k ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        linarith [mul_nonneg (hev k) (le_max_right t 0)]⟩ := rfl

@[simp, grind =]
theorem repr_spectralSemigroupOp (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) (x : H) (k : ℕ) :
    b.repr (b.spectralSemigroupOp ev hev t x) k = Real.exp (-ev k * max t 0) * b.repr x k :=
  b.repr_spectralMultiplier _ _ x k

@[simp]
theorem spectralSemigroupOp_apply_basis (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) (k : ℕ) :
    b.spectralSemigroupOp ev hev t (b k) = Real.exp (-ev k * max t 0) • b k :=
  b.spectralMultiplier_apply_basis _ _ k

@[simp]
theorem spectralSemigroupOp_zero (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) :
    b.spectralSemigroupOp ev hev 0 = ContinuousLinearMap.id ℝ H := by
  ext x; apply b.repr.injective; ext k; simp

/-- Identity value of `spectralSemigroupOp` on nonpositive times $t \le 0$. -/
theorem spectralSemigroupOp_of_nonpos (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) {t : ℝ} (ht : t ≤ 0) :
    b.spectralSemigroupOp ev hev t = ContinuousLinearMap.id ℝ H := by
  ext x; apply b.repr.injective; ext k; simp [max_eq_right ht]

/-- Semigroup addition law $e^{-(s+t)\Lambda} = e^{-s\Lambda} \circ e^{-t\Lambda}$ for
$s, t \ge 0$. -/
theorem spectralSemigroupOp_add (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    b.spectralSemigroupOp ev hev (s + t) =
      (b.spectralSemigroupOp ev hev s).comp (b.spectralSemigroupOp ev hev t) := by
  ext x; apply b.repr.injective; ext k
  simp only [repr_spectralSemigroupOp, ContinuousLinearMap.comp_apply, max_eq_left hs,
    max_eq_left ht, max_eq_left (add_nonneg hs ht), ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Exponential operator-norm decay $\|e^{-t\Lambda}\| \le e^{-c t}$ ($c \le \lambda_k$,
$t \ge 0$). -/
theorem norm_spectralSemigroupOp_le_exp {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) {c : ℝ}
    (hge : ∀ k, c ≤ ev k) {t : ℝ} (ht : 0 ≤ t) :
    ‖b.spectralSemigroupOp ev hev t‖ ≤ Real.exp (-c * t) := by
  refine b.norm_spectralMultiplier_le _ _ (Real.exp_nonneg _) fun k ↦ ?_
  rw [abs_of_pos (Real.exp_pos _), max_eq_left ht, Real.exp_le_exp]; nlinarith [hge k]

/-- Contraction bound $\|e^{-t\Lambda}\| \le 1$ for all $t \in \mathbb{R}$. -/
theorem norm_spectralSemigroupOp_le_one (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) :
    ‖b.spectralSemigroupOp ev hev t‖ ≤ 1 :=
  b.norm_spectralMultiplier_le _ _ zero_le_one (abs_exp_neg_mul_max_le_one hev t)

/-- Strong continuity of `spectralSemigroupOp` on `ℝ`. -/
theorem continuous_spectralSemigroupOp_real_apply (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (x : H) :
    Continuous (fun t : ℝ ↦ b.spectralSemigroupOp ev hev t x) := by
  rw [continuous_iff_continuousAt]; intro t₀
  have hloc : ∀ t k, |Real.exp (-ev k * max t 0) - Real.exp (-ev k * max t₀ 0)| ≤ 2 := fun t k ↦
    (abs_sub _ _).trans (by linarith [abs_exp_neg_mul_max_le_one hev t k,
      abs_exp_neg_mul_max_le_one hev t₀ k])
  have hsq : Tendsto (fun t ↦ ∑' k,
      (Real.exp (-ev k * max t 0) - Real.exp (-ev k * max t₀ 0)) ^ 2 * (b.repr x k) ^ 2)
      (𝓝 t₀) (𝓝 0) :=
    tendsto_tsum_zero_of_dominated_nat ((summable_repr_sq b x).mul_left 4)
      (Eventually.of_forall fun _ _ ↦ by positivity)
      (Eventually.of_forall fun t k ↦ mul_le_mul_of_nonneg_right
        (by have h2 := pow_le_pow_left₀ (abs_nonneg _) (hloc t k) 2
            rwa [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2) (sq_nonneg _)) fun k ↦ by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        (Real.exp (-ev k * max t 0) - Real.exp (-ev k * max t₀ 0)) ^ 2 *
          (b.repr x k) ^ 2).continuousAt (x := t₀)).tendsto
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hlt⟩ :=
    Metric.eventually_nhds_iff.mp (hsq.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdiff : ‖b.spectralSemigroupOp ev hev t x - b.spectralSemigroupOp ev hev t₀ x‖ ^ 2 =
      ∑' k, (Real.exp (-ev k * max t 0) - Real.exp (-ev k * max t₀ 0)) ^ 2 * (b.repr x k) ^ 2 := by
    rw [← sub_apply, spectralSemigroupOp_def, spectralSemigroupOp_def,
      b.spectralMultiplier_sub _ _ ⟨2, hloc t⟩, b.norm_sq_spectralMultiplier]
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le (hdiff ▸ hlt ht)

/-- Strong continuity of `spectralSemigroupOp` on `ℝ≥0`. -/
theorem continuous_spectralSemigroupOp_apply (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (x : H) :
    Continuous (fun t : ℝ≥0 ↦ b.spectralSemigroupOp ev hev t x) :=
  (b.continuous_spectralSemigroupOp_real_apply ev hev x).comp NNReal.continuous_coe

/-- Canonical `StronglyContinuousSemigroup H` induced by `b.spectralSemigroupOp ev hev`. -/
noncomputable def spectralSemigroup (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) :
    TauCeti.Semigroups.StronglyContinuousSemigroup H where
  toFun t := b.spectralSemigroupOp ev hev t
  map_zero' := by simp
  map_add' s t := by
    simpa [NNReal.coe_add] using b.spectralSemigroupOp_add ev hev s.coe_nonneg t.coe_nonneg
  continuousAt_zero' x := (b.continuous_spectralSemigroupOp_apply ev hev x).continuousAt

theorem spectralSemigroup_def (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ≥0) :
    b.spectralSemigroup ev hev t = b.spectralSemigroupOp ev hev t := rfl

@[simp, grind =]
theorem spectralSemigroup_apply (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ≥0) :
    (b.spectralSemigroup ev hev : ℝ≥0 → H →L[ℝ] H) t = b.spectralSemigroupOp ev hev t := rfl

/-- Real-time operator compatibility `(b.spectralSemigroup ev hev).realOperator t =
b.spectralSemigroupOp ev hev t`. -/
@[simp]
theorem spectralSemigroup_realOperator (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) :
    (b.spectralSemigroup ev hev).realOperator t = b.spectralSemigroupOp ev hev t := by
  rcases le_total t 0 with ht | ht
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_of_nonpos _ ht,
      b.spectralSemigroupOp_of_nonpos ev hev ht]
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, spectralSemigroup_apply,
      Real.coe_toNNReal t ht]

/-- Spectral Galerkin projection $P^N$ onto the first $N$ modes $\{0, \dots, N - 1\}$. -/
noncomputable def galerkinProj (N : ℕ) : H →L[ℝ] H :=
  b.spectralMultiplier (fun k ↦ if k < N then 1 else 0) ⟨1, fun k ↦ by split_ifs <;> norm_num⟩

theorem galerkinProj_def (N : ℕ) : b.galerkinProj N =
    b.spectralMultiplier (fun k ↦ if k < N then 1 else 0)
      ⟨1, fun k ↦ by split_ifs <;> norm_num⟩ := rfl

@[simp, grind =]
theorem repr_galerkinProj (N : ℕ) (x : H) (k : ℕ) :
    b.repr (b.galerkinProj N x) k = (if k < N then 1 else 0) * b.repr x k :=
  b.repr_spectralMultiplier _ _ x k

@[simp]
theorem galerkinProj_apply_basis (N k : ℕ) :
    b.galerkinProj N (b k) = (if k < N then (1 : ℝ) else 0) • b k :=
  b.spectralMultiplier_apply_basis _ _ k

@[simp]
theorem galerkinProj_zero : b.galerkinProj 0 = 0 := by
  ext x; apply b.repr.injective; ext k; simp

@[simp]
theorem galerkinProj_idem (N : ℕ) :
    (b.galerkinProj N).comp (b.galerkinProj N) = b.galerkinProj N := by
  ext x; apply b.repr.injective; ext k
  simp only [ContinuousLinearMap.comp_apply, repr_galerkinProj]; split_ifs <;> ring

/-- Contraction bound $\|P^N\| \le 1$ for every $N \in \mathbb{N}$. -/
theorem norm_galerkinProj_le_one (N : ℕ) : ‖b.galerkinProj N‖ ≤ 1 :=
  b.norm_spectralMultiplier_le _ _ zero_le_one fun k ↦ by split_ifs <;> norm_num

/-- Commutation of `galerkinProj` with any bounded spectral multiplier relative to `b`. -/
theorem galerkinProj_commute_spectralMultiplier (N : ℕ) {f : ℕ → ℝ} (hf : ∃ C, ∀ k, |f k| ≤ C) :
    Commute (b.galerkinProj N) (b.spectralMultiplier f hf) :=
  b.spectralMultiplier_commute _ hf

/-- Composition commutation of `galerkinProj` with any bounded spectral multiplier. -/
theorem galerkinProj_comp_spectralMultiplier (N : ℕ) {f : ℕ → ℝ} (hf : ∃ C, ∀ k, |f k| ≤ C) :
    (b.galerkinProj N).comp (b.spectralMultiplier f hf) =
      (b.spectralMultiplier f hf).comp (b.galerkinProj N) :=
  b.galerkinProj_commute_spectralMultiplier N hf

/-- Explicit finite-sum representation $P^N x = \sum_{k=0}^{N-1} \langle b_k, x \rangle b_k$. -/
theorem galerkinProj_eq_sum (N : ℕ) (x : H) :
    b.galerkinProj N x = ∑ k ∈ Finset.range N, b.repr x k • b k := by
  apply b.repr.injective; ext j
  simp only [repr_galerkinProj, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hj : j < N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), one_mul, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul, Finset.sum_eq_zero]
    intro k hk; simp [show j ≠ k from fun h ↦ hj (h ▸ Finset.mem_range.mp hk)]

private lemma norm_sq_sub_galerkinProj (N : ℕ) (x : H) :
    ‖x - b.galerkinProj N x‖ ^ 2 =
      ∑' k, (1 - (if k < N then (1 : ℝ) else 0)) ^ 2 * (b.repr x k) ^ 2 := by
  have hx : x - b.galerkinProj N x = (ContinuousLinearMap.id ℝ H - b.galerkinProj N) x := by simp
  rw [hx, ← b.spectralMultiplier_one, galerkinProj_def,
    b.spectralMultiplier_sub _ _ ⟨1, fun k ↦ by split_ifs <;> norm_num⟩,
    b.norm_sq_spectralMultiplier]

/-- Strong convergence $P^N x \to x$ as $N \to \infty$ for every $x \in H$. -/
theorem tendsto_galerkinProj (x : H) : Tendsto (fun N ↦ b.galerkinProj N x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun N : ℕ ↦
      ∑' k, (1 - (if k < N then (1 : ℝ) else 0)) ^ 2 * (b.repr x k) ^ 2) atTop (𝓝 0) :=
    tendsto_tsum_zero_of_dominated_nat (summable_repr_sq b x)
      (Eventually.of_forall fun _ _ ↦ by positivity)
      (Eventually.of_forall fun N k ↦ by by_cases hk : k < N <;> simp [hk, sq_nonneg]) fun k ↦
      tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop k] with N hN; simp [hN])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩; have hdist := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hdist
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (b.norm_sq_sub_galerkinProj N x ▸ hdist)

/-- Finite-dimensional spectral Galerkin subspace $\mathrm{span}\{b_0, \dots, b_{N-1}\} \le H$. -/
noncomputable def galerkinSubspace (N : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (b '' ↑(Finset.range N))

theorem galerkinSubspace_def (N : ℕ) :
    b.galerkinSubspace N = Submodule.span ℝ (b '' ↑(Finset.range N)) := rfl

instance instFiniteDimensionalGalerkinSubspace (N : ℕ) :
    FiniteDimensional ℝ (b.galerkinSubspace N) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.range N).finite_toSet.image b)

/-- Membership of the Galerkin projection $P^N x$ in `b.galerkinSubspace N`. -/
theorem galerkinProj_mem_galerkinSubspace (N : ℕ) (x : H) :
    b.galerkinProj N x ∈ b.galerkinSubspace N := by
  rw [galerkinProj_eq_sum, galerkinSubspace_def]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)

/-- Characterization of the Galerkin subspace as the fixed-point locus (and range) of $P^N$. -/
@[simp, grind =]
theorem mem_galerkinSubspace_iff (N : ℕ) (x : H) :
    x ∈ b.galerkinSubspace N ↔ b.galerkinProj N x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ b.galerkinProj_mem_galerkinSubspace N x⟩
  rw [galerkinSubspace_def] at hx
  refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by simp [map_add, hy, hz])
    (fun c y _ hy ↦ by simp [map_smul, hy]) hx
  rintro _ ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hk; simp [hk]

/-- Fractional Galerkin tail operator-norm bound $\|(I - P^N)\Lambda^{-\alpha}\| \le \mu^{-\alpha}$
for $0 < \mu \le \lambda_k$ ($k \ge N$) and $0 \le \alpha$. -/
theorem norm_id_sub_galerkinProj_comp_spectralPow_le {ev : ℕ → ℝ} (N : ℕ) {μ α : ℝ}
    (hμ : 0 < μ) (hge : ∀ k, N ≤ k → μ ≤ ev k) (hα : 0 ≤ α)
    (hbd : ∃ C, ∀ k, |(ev k) ^ (-α)| ≤ C) :
    ‖(ContinuousLinearMap.id ℝ H - b.galerkinProj N).comp (b.spectralPow ev (-α) hbd)‖ ≤
      μ ^ (-α) := by
  have h1 : ∃ C, ∀ _ : ℕ, |(1 : ℝ)| ≤ C := ⟨1, fun _ ↦ by norm_num⟩
  have hsub : ∃ C, ∀ k, |1 - (if k < N then (1 : ℝ) else 0)| ≤ C :=
    ⟨1, fun k ↦ by split_ifs <;> norm_num⟩
  rw [← b.spectralMultiplier_one h1, galerkinProj_def, b.spectralMultiplier_sub h1 _ hsub,
    spectralPow_def, b.spectralMultiplier_comp hsub hbd]
  refine b.norm_spectralMultiplier_le _ _ (Real.rpow_nonneg hμ.le _) fun k ↦ ?_
  by_cases hk : k < N
  · simp [hk, Real.rpow_nonneg hμ.le]
  · have hk' := Nat.le_of_not_lt hk
    simp only [hk, ↓reduceIte, sub_zero, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (hμ.le.trans (hge k hk')) _)]
    exact Real.rpow_le_rpow_of_nonpos hμ (hge k hk') (neg_nonpos.mpr hα)

/-- Fractional Galerkin approximation rate $\|x - P^N x\| \le \mu^{-\alpha / 2} \|x\|_{H^\alpha}$
for $0 < \mu \le \lambda_k$ ($k \ge N$), $\lambda_k \ge 0$, $\alpha \ge 0$, and $x \in H^\alpha$. -/
theorem norm_sub_galerkinProj_le_rpow_half_mul_spectralNorm {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (N : ℕ) {μ α : ℝ} (hμ : 0 < μ) (hge : ∀ k, N ≤ k → μ ≤ ev k) (hα : 0 ≤ α) {x : H}
    (hx : b.InSpectralSpace ev α x) :
    ‖x - b.galerkinProj N x‖ ≤ μ ^ (-α / 2) * b.spectralNorm ev α x := by
  have hx_summ := (b.inSpectralSpace_iff ev α x).mp hx
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.rpow_nonneg hμ.le _) (b.spectralNorm_nonneg ev α x)) ?_
  rw [b.norm_sq_sub_galerkinProj N x, mul_pow, b.spectralNorm_sq hev, spectralNormSq_def,
    ← tsum_mul_left]
  have hterm : ∀ k, (1 - (if k < N then (1 : ℝ) else 0)) ^ 2 * (b.repr x k) ^ 2 ≤
      (μ ^ (-α / 2)) ^ 2 * ((ev k) ^ α * (b.repr x k) ^ 2) := fun k ↦ by
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte, sub_self, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (hev k) _) (sq_nonneg _))
    · have hk' := Nat.le_of_not_lt hk; have hevk := hμ.trans_le (hge k hk')
      simp only [hk, ↓reduceIte, sub_zero, one_pow, one_mul]
      have hpow : 1 ≤ (μ ^ (-α / 2)) ^ 2 * (ev k) ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le, Nat.cast_ofNat,
          show -α / 2 * 2 = -α by ring]
        have hle := Real.rpow_le_rpow_of_nonpos hμ (hge k hk') (neg_nonpos.mpr hα)
        have heq : (ev k) ^ (-α) * (ev k) ^ α = 1 := by
          rw [← Real.rpow_add hevk, neg_add_cancel, Real.rpow_zero]
        nlinarith [Real.rpow_nonneg hevk.le α]
      simpa only [← mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hx_summ.mul_left _)).tsum_le_tsum
    hterm (hx_summ.mul_left _)

/-- Fractional Galerkin approximation rate $\|x - P^N x\| \le \mu^{-\alpha} \|x\|_{H^{2\alpha}}$
for $0 < \mu \le \lambda_k$ ($k \ge N$), $\lambda_k \ge 0$, $\alpha \ge 0$, $x \in H^{2\alpha}$. -/
theorem norm_sub_galerkinProj_le_spectralNorm_two_mul {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (N : ℕ) {μ α : ℝ} (hμ : 0 < μ) (hge : ∀ k, N ≤ k → μ ≤ ev k) (hα : 0 ≤ α) {x : H}
    (hx : b.InSpectralSpace ev (2 * α) x) :
    ‖x - b.galerkinProj N x‖ ≤ μ ^ (-α) * b.spectralNorm ev (2 * α) x := by
  simpa [show -(2 * α) / 2 = -α by ring] using
    b.norm_sub_galerkinProj_le_rpow_half_mul_spectralNorm hev N hμ hge (by linarith) hx

end SemigroupAndGalerkin

section CompleteSemigroupAndGalerkin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H)

/-- Self-adjointness of `spectralSemigroupOp` on a complete real Hilbert space. -/
theorem isSelfAdjoint_spectralSemigroupOp (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (t : ℝ) :
    IsSelfAdjoint (b.spectralSemigroupOp ev hev t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (b.isSymmetric_spectralMultiplier _ _)

/-- Self-adjointness of `galerkinProj` on a complete real Hilbert space. -/
theorem isSelfAdjoint_galerkinProj (N : ℕ) : IsSelfAdjoint (b.galerkinProj N) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (b.isSymmetric_spectralMultiplier _ _)

end CompleteSemigroupAndGalerkin

/-! ### Parabolic Smoothing, Temporal Hölder, and Integrated Parseval Estimates -/

/-- Explicit parabolic smoothing constant $C_\nu = (2\nu / e)^\nu$ ($1$ for $\nu \le 0$). -/
noncomputable def spectralSmoothingConst (ν : ℝ) : ℝ :=
  if ν ≤ 0 then 1 else (2 * ν / Real.exp 1) ^ ν

theorem spectralSmoothingConst_def (ν : ℝ) :
    spectralSmoothingConst ν = if ν ≤ 0 then 1 else (2 * ν / Real.exp 1) ^ ν := rfl

@[simp] theorem spectralSmoothingConst_zero : spectralSmoothingConst 0 = 1 := by
  simp [spectralSmoothingConst_def]

/-- Strict positivity of `spectralSmoothingConst ν` for all $\nu \in \mathbb{R}$. -/
theorem spectralSmoothingConst_pos (ν : ℝ) : 0 < spectralSmoothingConst ν := by
  rw [spectralSmoothingConst_def]; split_ifs with h
  · exact zero_lt_one
  · push Not at h; exact Real.rpow_pos_of_pos (div_pos (by linarith) (Real.exp_pos 1)) ν

/-- Nonnegativity of `spectralSmoothingConst ν` for all $\nu \in \mathbb{R}$. -/
theorem spectralSmoothingConst_nonneg (ν : ℝ) : 0 ≤ spectralSmoothingConst ν :=
  (spectralSmoothingConst_pos ν).le

/-- Scalar parabolic smoothing kernel inequality $u^\nu e^{-u / 2} \le C_\nu$ ($\nu, u \ge 0$). -/
theorem rpow_mul_exp_neg_half_le_spectralSmoothingConst {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    u ^ ν * Real.exp (-u / 2) ≤ spectralSmoothingConst ν := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · simp only [Real.rpow_zero, one_mul, spectralSmoothingConst_zero, Real.exp_le_one_iff]; linarith
  · simp only [spectralSmoothingConst_def, not_le.mpr hν_pos, ↓reduceIte]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [Real.zero_rpow hν_pos.ne', zero_mul]
      exact Real.rpow_nonneg (div_nonneg (by linarith) (Real.exp_nonneg 1)) ν
    · have hexp1 : u / (2 * ν) ≤ Real.exp (u / (2 * ν) - 1) := by
        linarith [Real.add_one_le_exp (u / (2 * ν) - 1)]
      have hpow := Real.rpow_le_rpow (div_nonneg hu_pos.le (by linarith)) hexp1 hν_pos.le
      rw [Real.div_rpow hu_pos.le (by linarith), ← Real.exp_mul,
        show (u / (2 * ν) - 1) * ν = u / 2 - ν by field_simp, Real.exp_sub] at hpow
      have h2 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 2 * ν) ν)).mp hpow)
        (Real.exp_nonneg (-u / 2))
      have hcancel : Real.exp (u / 2) / Real.exp ν * Real.exp (-u / 2) = (Real.exp 1) ^ (-ν) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero,
          one_div, ← Real.exp_neg, ← Real.exp_mul, one_mul]
      calc u ^ ν * Real.exp (-u / 2)
          ≤ (2 * ν) ^ ν * (Real.exp (u / 2) / Real.exp ν * Real.exp (-u / 2)) := by linarith [h2]
        _ = (2 * ν / Real.exp 1) ^ ν := by
            rw [hcancel, Real.div_rpow (by linarith) (Real.exp_nonneg 1), div_eq_mul_inv,
              Real.rpow_neg (Real.exp_nonneg 1)]

/-- Time-scaled scalar smoothing inequality $\lambda^\nu e^{-\lambda t} \le
C_\nu t^{-\nu} e^{-\lambda t / 2}$ for $\nu \ge 0$, $\lambda \ge 0$, and $t > 0$. -/
theorem rpow_mul_exp_neg_mul_le_spectralSmoothingConst {ν lam t : ℝ}
    (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (ht : 0 < t) :
    lam ^ ν * Real.exp (-lam * t) ≤
      spectralSmoothingConst ν * t ^ (-ν) * Real.exp (-(lam / 2) * t) := by
  have h1 := rpow_mul_exp_neg_half_le_spectralSmoothingConst hν (mul_nonneg hlam ht.le)
  rw [Real.mul_rpow hlam ht.le] at h1
  have ht_cancel : t ^ ν * t ^ (-ν) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le (-ν))) (Real.exp_nonneg (-(lam * t) / 2))
  have hexp : Real.exp (-lam * t) = Real.exp (-(lam * t) / 2) * Real.exp (-(lam * t) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit : lam ^ ν * Real.exp (-lam * t) =
      lam ^ ν * t ^ ν * Real.exp (-(lam * t) / 2) * t ^ (-ν) * Real.exp (-(lam * t) / 2) := by
    calc lam ^ ν * Real.exp (-lam * t)
        = lam ^ ν * (t ^ ν * t ^ (-ν)) *
            (Real.exp (-(lam * t) / 2) * Real.exp (-(lam * t) / 2)) := by
          rw [ht_cancel, mul_one, hexp]
      _ = _ := by ring
  rw [hsplit]; simpa [show -(lam * t) / 2 = -(lam / 2) * t by ring] using h2

private lemma one_sub_exp_neg_le_rpow_unit {ρ u : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ u ^ ρ := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simp only [Real.rpow_zero]; linarith [Real.exp_pos (-u)]
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [Real.zero_rpow hρ_pos.ne']
    · by_cases hu1 : u ≤ 1
      · exact (by linarith [Real.add_one_le_exp (-u)] : 1 - Real.exp (-u) ≤ u).trans
          ((Real.rpow_one u).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hρ1))
      · push Not at hu1
        exact (by linarith [Real.exp_pos (-u)] : 1 - Real.exp (-u) ≤ 1).trans
          (Real.one_le_rpow hu1.le hρ_pos.le)

section SmoothingAndHolder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)

/-- Bounded weighted spectral heat semigroup $\Lambda^\nu e^{-t\Lambda}$ for $t > 0$ (`0` for
$\nu < 0$, with symbol $k \mapsto \lambda_k^\nu e^{-\lambda_k t}$ for $\nu \ge 0$). -/
noncomputable def spectralWeightedSemigroup (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (ν t : ℝ)
    (ht : 0 < t) : H →L[ℝ] H :=
  b.spectralMultiplier (fun k ↦ if 0 ≤ ν then (ev k) ^ ν * Real.exp (-ev k * t) else 0)
    ⟨spectralSmoothingConst ν * t ^ (-ν), fun k ↦ by
      by_cases hν : 0 ≤ ν
      · simp only [hν, ↓reduceIte,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hev k) ν) (Real.exp_nonneg _))]
        exact (rpow_mul_exp_neg_mul_le_spectralSmoothingConst hν (hev k) ht).trans
          (mul_le_of_le_one_right
            (mul_nonneg (spectralSmoothingConst_nonneg ν) (Real.rpow_nonneg ht.le _))
            (Real.exp_le_one_iff.mpr (by nlinarith [hev k, ht.le])))
      · simp only [hν, ↓reduceIte, abs_zero]
        exact mul_nonneg (spectralSmoothingConst_nonneg ν) (Real.rpow_nonneg ht.le _)⟩

theorem spectralWeightedSemigroup_def (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) (ν t : ℝ) (ht : 0 < t) :
    b.spectralWeightedSemigroup ev hev ν t ht =
      b.spectralMultiplier (fun k ↦ if 0 ≤ ν then (ev k) ^ ν * Real.exp (-ev k * t) else 0)
        ⟨spectralSmoothingConst ν * t ^ (-ν), fun k ↦ by
          by_cases hν : 0 ≤ ν
          · simp only [hν, ↓reduceIte,
              abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hev k) ν) (Real.exp_nonneg _))]
            exact (rpow_mul_exp_neg_mul_le_spectralSmoothingConst hν (hev k) ht).trans
              (mul_le_of_le_one_right
                (mul_nonneg (spectralSmoothingConst_nonneg ν) (Real.rpow_nonneg ht.le _))
                (Real.exp_le_one_iff.mpr (by nlinarith [hev k, ht.le])))
          · simp only [hν, ↓reduceIte, abs_zero]
            exact mul_nonneg (spectralSmoothingConst_nonneg ν) (Real.rpow_nonneg ht.le _)⟩ := rfl

@[simp, grind =]
theorem repr_spectralWeightedSemigroup_of_nonneg (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) {ν : ℝ}
    (hν : 0 ≤ ν) (t : ℝ) (ht : 0 < t) (x : H) (k : ℕ) :
    b.repr (b.spectralWeightedSemigroup ev hev ν t ht x) k =
      (ev k) ^ ν * Real.exp (-ev k * t) * b.repr x k := by
  simp [spectralWeightedSemigroup_def, hν]

@[simp]
theorem spectralWeightedSemigroup_apply_basis_of_nonneg (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    b.spectralWeightedSemigroup ev hev ν t ht (b k) =
      ((ev k) ^ ν * Real.exp (-ev k * t)) • b k := by
  rw [spectralWeightedSemigroup_def, b.spectralMultiplier_apply_basis]; simp [hν]

/-- Fractional parabolic smoothing bound $\|\Lambda^\nu e^{-t\Lambda}\| \le
C_\nu t^{-\nu} e^{-(c / 2) t}$ for $\lambda_k \ge c$, $\nu \ge 0$, and $t > 0$. -/
theorem norm_spectralWeightedSemigroup_le {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) {c ν t : ℝ}
    (hge : ∀ k, c ≤ ev k) (hν : 0 ≤ ν) (ht : 0 < t) :
    ‖b.spectralWeightedSemigroup ev hev ν t ht‖ ≤
      spectralSmoothingConst ν * t ^ (-ν) * Real.exp (-(c / 2) * t) := by
  refine b.norm_spectralMultiplier_le _ _
    (mul_nonneg (mul_nonneg (spectralSmoothingConst_nonneg ν) (Real.rpow_nonneg ht.le _))
      (Real.exp_nonneg _)) fun k ↦ ?_
  simp only [hν, ↓reduceIte,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hev k) ν) (Real.exp_nonneg _))]
  exact (rpow_mul_exp_neg_mul_le_spectralSmoothingConst hν (hev k) ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hge k, ht.le]))
      (mul_nonneg (spectralSmoothingConst_nonneg ν) (Real.rpow_nonneg ht.le _)))

/-- Analytic smoothing into every fractional spectral scale: $e^{-t\Lambda} x \in H^\nu$ for
$\nu \ge 0$ and $t > 0$. -/
theorem inSpectralSpace_spectralSemigroupOp (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x : H) :
    b.InSpectralSpace ev ν (b.spectralSemigroupOp ev hev t x) := by
  rw [inSpectralSpace_iff]
  refine (summable_repr_sq b (b.spectralWeightedSemigroup ev hev (ν / 2) t ht x)).congr fun k ↦ ?_
  rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev (div_nonneg hν zero_le_two) t ht x k,
    repr_spectralSemigroupOp, max_eq_left ht.le, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((ev k) ^ (ν / 2)), ← Real.rpow_mul (hev k), Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero, mul_assoc]

/-- Exact Parseval identity $\|e^{-t\Lambda} x\|_{H^{2\nu}} = \|\Lambda^\nu e^{-t\Lambda} x\|$
for $\nu \ge 0$ and $t > 0$. -/
theorem spectralNorm_two_mul_spectralSemigroupOp_eq (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x : H) :
    b.spectralNorm ev (2 * ν) (b.spectralSemigroupOp ev hev t x) =
      ‖b.spectralWeightedSemigroup ev hev ν t ht x‖ := by
  have hsq : ‖b.spectralWeightedSemigroup ev hev ν t ht x‖ ^ 2 =
      b.spectralNormSq ev (2 * ν) (b.spectralSemigroupOp ev hev t x) := by
    rw [spectralWeightedSemigroup_def, b.norm_sq_spectralMultiplier, spectralNormSq_def]
    refine tsum_congr fun k ↦ ?_
    simp only [hν, ↓reduceIte, repr_spectralSemigroupOp, max_eq_left ht.le]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((ev k) ^ ν), ← Real.rpow_mul (hev k),
      Nat.cast_ofNat, mul_comm ν 2, mul_assoc]
  rw [spectralNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact Parseval identity $\|e^{-t\Lambda} x\|_{H^\nu} = \|\Lambda^{\nu / 2} e^{-t\Lambda} x\|$
for $\nu \ge 0$ and $t > 0$. -/
theorem spectralNorm_spectralSemigroupOp_eq (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (x : H) :
    b.spectralNorm ev ν (b.spectralSemigroupOp ev hev t x) =
      ‖b.spectralWeightedSemigroup ev hev (ν / 2) t ht x‖ := by
  simpa [mul_div_cancel₀ ν two_ne_zero] using
    b.spectralNorm_two_mul_spectralSemigroupOp_eq ev hev (div_nonneg hν zero_le_two) ht x

/-- Semigroup-power compatibility $\Lambda^{-\alpha} (\Lambda^\alpha e^{-t\Lambda}) =
e^{-t\Lambda}$ for $\lambda_k > 0$, $\alpha \ge 0$, and $t > 0$. -/
theorem spectralPow_neg_comp_spectralWeightedSemigroup {ev : ℕ → ℝ} (hev_pos : ∀ k, 0 < ev k)
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (hbd : ∃ C, ∀ k, |(ev k) ^ (-α)| ≤ C) :
    (b.spectralPow ev (-α) hbd).comp
      (b.spectralWeightedSemigroup ev (fun k ↦ (hev_pos k).le) α t ht) =
      b.spectralSemigroupOp ev (fun k ↦ (hev_pos k).le) t := by
  ext x; apply b.repr.injective; ext k
  rw [ContinuousLinearMap.comp_apply, repr_spectralPow,
    b.repr_spectralWeightedSemigroup_of_nonneg ev _ hα t ht x k, repr_spectralSemigroupOp,
    max_eq_left ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (hev_pos k), neg_add_cancel,
    Real.rpow_zero, one_mul]

/-- Commuted semigroup-power compatibility
$(\Lambda^\alpha e^{-t\Lambda}) \Lambda^{-\alpha} = e^{-t\Lambda}$. -/
theorem spectralWeightedSemigroup_comp_spectralPow_neg {ev : ℕ → ℝ} (hev_pos : ∀ k, 0 < ev k)
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (hbd : ∃ C, ∀ k, |(ev k) ^ (-α)| ≤ C) :
    (b.spectralWeightedSemigroup ev (fun k ↦ (hev_pos k).le) α t ht).comp
      (b.spectralPow ev (-α) hbd) =
      b.spectralSemigroupOp ev (fun k ↦ (hev_pos k).le) t := by
  rw [← b.spectralPow_neg_comp_spectralWeightedSemigroup hev_pos hα ht hbd,
    spectralPow_def, spectralWeightedSemigroup_def]
  exact (b.spectralMultiplier_commute hbd _).symm

private lemma abs_exp_sub_le_rpow_mul {lam s t ρ : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |Real.exp (-lam * t) - Real.exp (-lam * s)| ≤
      Real.exp (-lam * s) * (lam ^ ρ * (t - s) ^ ρ) := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsplit : Real.exp (-lam * t) - Real.exp (-lam * s) =
      -(Real.exp (-lam * s) * (1 - Real.exp (-(lam * (t - s))))) := by
    have hexp : Real.exp (-lam * t) = Real.exp (-lam * s) * Real.exp (-(lam * (t - s))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hnn : 0 ≤ 1 - Real.exp (-(lam * (t - s))) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(lam * (t - s)) ≤ 0)]
  rw [hsplit, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnn)]
  have hhold := one_sub_exp_neg_le_rpow_unit hρ0 hρ1 (mul_nonneg hlam hts)
  rw [Real.mul_rpow hlam hts] at hhold
  exact mul_le_mul_of_nonneg_left hhold (Real.exp_nonneg _)

/-- Sharp temporal fractional Hölder bound $\|\Lambda^{-\rho}(e^{-t\Lambda} - e^{-s\Lambda})\| \le
(t - s)^\rho e^{-c s}$ for $\rho \in [0, 1]$, $0 \le s \le t$, and $0 < c \le \lambda_k$. -/
theorem norm_spectralPow_neg_comp_spectralSemigroupOp_sub_le {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {c ρ s t : ℝ} (hc : 0 < c) (hge : ∀ k, c ≤ ev k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (hbd : ∃ C, ∀ k, |(ev k) ^ (-ρ)| ≤ C) :
    ‖(b.spectralPow ev (-ρ) hbd).comp
      (b.spectralSemigroupOp ev hev t - b.spectralSemigroupOp ev hev s)‖ ≤
      (t - s) ^ ρ * Real.exp (-c * s) := by
  have hsub_bd : ∃ C, ∀ k, |Real.exp (-ev k * max t 0) - Real.exp (-ev k * max s 0)| ≤ C :=
    ⟨2, fun k ↦ (abs_sub _ _).trans
      (by linarith [abs_exp_neg_mul_max_le_one hev t k, abs_exp_neg_mul_max_le_one hev s k])⟩
  rw [spectralPow_def, spectralSemigroupOp_def, spectralSemigroupOp_def,
    b.spectralMultiplier_sub _ _ hsub_bd, b.spectralMultiplier_comp hbd hsub_bd]
  refine b.norm_spectralMultiplier_le _ _
    (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst) _) (Real.exp_nonneg _)) fun k ↦ ?_
  have hevk : 0 < ev k := hc.trans_le (hge k)
  rw [max_eq_left (hs.trans hst), max_eq_left hs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hevk.le _)]
  calc (ev k) ^ (-ρ) * |Real.exp (-ev k * t) - Real.exp (-ev k * s)|
      ≤ (ev k) ^ (-ρ) * (Real.exp (-c * s) * ((ev k) ^ ρ * (t - s) ^ ρ)) :=
        mul_le_mul_of_nonneg_left
          ((abs_exp_sub_le_rpow_mul hevk.le hst hρ0 hρ1).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hge k, hs]))
              (mul_nonneg (Real.rpow_nonneg hevk.le _) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))))
          (Real.rpow_nonneg hevk.le _)
    _ = ((ev k) ^ (-ρ) * (ev k) ^ ρ) * ((t - s) ^ ρ * Real.exp (-c * s)) := by ring
    _ = (t - s) ^ ρ * Real.exp (-c * s) := by
        rw [← Real.rpow_add hevk, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Commuted temporal fractional Hölder bound
$\|(e^{-t\Lambda} - e^{-s\Lambda})\Lambda^{-\rho}\| \le (t - s)^\rho e^{-c s}$. -/
theorem norm_spectralSemigroupOp_sub_comp_spectralPow_neg_le {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {c ρ s t : ℝ} (hc : 0 < c) (hge : ∀ k, c ≤ ev k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (hbd : ∃ C, ∀ k, |(ev k) ^ (-ρ)| ≤ C) :
    ‖(b.spectralSemigroupOp ev hev t - b.spectralSemigroupOp ev hev s).comp
      (b.spectralPow ev (-ρ) hbd)‖ ≤ (t - s) ^ ρ * Real.exp (-c * s) := by
  have hsub_bd : ∃ C, ∀ k, |Real.exp (-ev k * max t 0) - Real.exp (-ev k * max s 0)| ≤ C :=
    ⟨2, fun k ↦ (abs_sub _ _).trans
      (by linarith [abs_exp_neg_mul_max_le_one hev t k, abs_exp_neg_mul_max_le_one hev s k])⟩
  have hcomm : (b.spectralSemigroupOp ev hev t - b.spectralSemigroupOp ev hev s).comp
      (b.spectralPow ev (-ρ) hbd) =
      (b.spectralPow ev (-ρ) hbd).comp
        (b.spectralSemigroupOp ev hev t - b.spectralSemigroupOp ev hev s) := by
    rw [spectralSemigroupOp_def, spectralSemigroupOp_def, b.spectralMultiplier_sub _ _ hsub_bd,
      spectralPow_def]
    exact b.spectralMultiplier_commute hsub_bd hbd
  rw [hcomm]
  exact b.norm_spectralPow_neg_comp_spectralSemigroupOp_sub_le hev hc hge hρ0 hρ1 hs hst hbd

/-- Combined parabolic smoothing and temporal Hölder difference bound: for $0 < s \le t$,
$\gamma \ge 0$, $\rho \in [0, 1]$, and $0 < c \le \lambda_k$,
$\|\Lambda^\gamma e^{-t\Lambda} - \Lambda^\gamma e^{-s\Lambda}\| \le
  C_{\gamma + \rho} (t - s)^\rho s^{-(\gamma + \rho)} e^{-(c / 2) s}$. -/
theorem norm_spectralWeightedSemigroup_sub_le {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {c γ ρ s t : ℝ} (hc : 0 < c) (hge : ∀ k, c ≤ ev k) (hγ : 0 ≤ γ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : 0 < s) (hst : s ≤ t) :
    ‖b.spectralWeightedSemigroup ev hev γ t (hs.trans_le hst) -
      b.spectralWeightedSemigroup ev hev γ s hs‖ ≤
      spectralSmoothingConst (γ + ρ) * (t - s) ^ ρ * s ^ (-(γ + ρ)) *
        Real.exp (-(c / 2) * s) := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  let B := spectralSmoothingConst (γ + ρ) * (t - s) ^ ρ * s ^ (-(γ + ρ)) * Real.exp (-(c / 2) * s)
  have hsym : ∀ k, |(if 0 ≤ γ then (ev k) ^ γ * Real.exp (-ev k * t) else 0) -
      (if 0 ≤ γ then (ev k) ^ γ * Real.exp (-ev k * s) else 0)| ≤ B := fun k ↦ by
    have hevk : 0 < ev k := hc.trans_le (hge k)
    simp only [hγ, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hevk.le _)]
    have hexp_le : Real.exp (-(ev k / 2) * s) ≤ Real.exp (-(c / 2) * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hge k, hs.le])
    have hsm := (rpow_mul_exp_neg_mul_le_spectralSmoothingConst (add_nonneg hγ hρ0) hevk.le hs
      ).trans (mul_le_mul_of_nonneg_left hexp_le
        (mul_nonneg (spectralSmoothingConst_nonneg _) (Real.rpow_nonneg hs.le _)))
    calc (ev k) ^ γ * |Real.exp (-ev k * t) - Real.exp (-ev k * s)|
        ≤ (ev k) ^ γ * (Real.exp (-ev k * s) * ((ev k) ^ ρ * (t - s) ^ ρ)) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_le_rpow_mul hevk.le hst hρ0 hρ1)
            (Real.rpow_nonneg hevk.le _)
      _ = ((ev k) ^ (γ + ρ) * Real.exp (-ev k * s)) * (t - s) ^ ρ := by
          rw [Real.rpow_add hevk]; ring
      _ ≤ (spectralSmoothingConst (γ + ρ) * s ^ (-(γ + ρ)) * Real.exp (-(c / 2) * s)) *
            (t - s) ^ ρ := mul_le_mul_of_nonneg_right hsm (Real.rpow_nonneg hts ρ)
      _ = B := by dsimp [B]; ring
  rw [spectralWeightedSemigroup_def, spectralWeightedSemigroup_def,
    b.spectralMultiplier_sub _ _ ⟨B, hsym⟩]
  exact b.norm_spectralMultiplier_le _ _ (mul_nonneg (mul_nonneg (mul_nonneg
    (spectralSmoothingConst_nonneg _) (Real.rpow_nonneg hts _)) (Real.rpow_nonneg hs.le _))
    (Real.exp_nonneg _)) hsym

end SmoothingAndHolder

section IntegratedParseval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)

private lemma mode_integral_exp_two_le {lam t₁ t₂ : ℝ} (hlam : 0 < lam) (ht : t₁ ≤ t₂)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∫ r in t₁..t₂, lam ^ β * Real.exp (-2 * lam * (t₂ - r))) ≤ (t₂ - t₁) ^ (1 - β) := by
  have hΔ : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht
  have hderiv : ∀ r ∈ uIcc t₁ t₂,
      HasDerivAt (fun u ↦ lam ^ β / (2 * lam) * Real.exp (-2 * lam * (t₂ - u)))
        (lam ^ β * Real.exp (-2 * lam * (t₂ - r))) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun u ↦ -2 * lam * (t₂ - u)) (2 * lam) r := by
      simpa [show -2 * lam * -1 = 2 * lam by ring] using
        ((hasDerivAt_const r t₂).sub (hasDerivAt_id r)).const_mul (-2 * lam)
    exact ((Real.hasDerivAt_exp _).comp r h1).const_mul (lam ^ β / (2 * lam)) |>.congr_deriv
      (by field_simp [hlam.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r ↦ lam ^ β * Real.exp (-2 * lam * (t₂ - r))).intervalIntegrable
      t₁ t₂)
  rw [hftc, sub_self, mul_zero, Real.exp_zero, mul_one,
    show lam ^ β / (2 * lam) - lam ^ β / (2 * lam) * Real.exp (-2 * lam * (t₂ - t₁)) =
      lam ^ β * (1 - Real.exp (-(2 * lam * (t₂ - t₁)))) / (2 * lam) by
      rw [show -(2 * lam * (t₂ - t₁)) = -2 * lam * (t₂ - t₁) by ring]; ring]
  have hhold := one_sub_exp_neg_le_rpow_unit (sub_nonneg.mpr hβ1) (sub_le_self 1 hβ0)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam) hΔ)
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * lam) hΔ] at hhold
  have h2pow : (2 : ℝ) ^ (1 - β) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (sub_le_self 1 hβ0)
  calc lam ^ β * (1 - Real.exp (-(2 * lam * (t₂ - t₁)))) / (2 * lam)
      ≤ lam ^ β * ((2 * lam) ^ (1 - β) * (t₂ - t₁) ^ (1 - β)) / (2 * lam) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhold (Real.rpow_nonneg hlam.le β)) (by positivity)
    _ = ((2 : ℝ) ^ (1 - β) / 2) * (lam ^ β * lam ^ (1 - β) / lam) * (t₂ - t₁) ^ (1 - β) := by
        rw [Real.mul_rpow zero_le_two hlam.le]; ring
    _ = ((2 : ℝ) ^ (1 - β) / 2) * (t₂ - t₁) ^ (1 - β) := by
        rw [← Real.rpow_add hlam, add_sub_cancel, Real.rpow_one, div_self hlam.ne', mul_one]
    _ ≤ (t₂ - t₁) ^ (1 - β) := mul_le_of_le_one_left (Real.rpow_nonneg hΔ _) (by linarith)

/-- First integrated parabolic Parseval bound (sharp constant $1$): for $\beta \in [0, 1]$,
$t_1 \le t_2$, and $\lambda_k > 0$,
$\int_{t_1}^{t_2} \|e^{-(t_2 - r)\Lambda} x\|_{H^\beta}^2\,\mathrm{d}r \le
  (t_2 - t_1)^{1 - \beta} \|x\|^2$. -/
theorem integral_spectralNormSq_spectralSemigroupOp_le {ev : ℕ → ℝ} (hev_pos : ∀ k, 0 < ev k)
    {β t₁ t₂ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ht : t₁ ≤ t₂) (x : H) :
    (∫ r in t₁..t₂,
      b.spectralNormSq ev β (b.spectralSemigroupOp ev (fun k ↦ (hev_pos k).le) (t₂ - r) x)) ≤
      (t₂ - t₁) ^ (1 - β) * ‖x‖ ^ 2 := by
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ (hev_pos k).le
  rw [intervalIntegral.integral_of_le ht]
  let μI : Measure ℝ := volume.restrict (Ioc t₁ t₂)
  let F : ℕ → ℝ → ℝ := fun k r ↦ (ev k) ^ β * Real.exp (-2 * ev k * (t₂ - r)) * (b.repr x k) ^ 2
  have hcongr : EqOn (fun r ↦ b.spectralNormSq ev β (b.spectralSemigroupOp ev hev (t₂ - r) x))
      (fun r ↦ ∑' k, F k r) (Ioc t₁ t₂) := fun r hr ↦ by
    dsimp only; rw [spectralNormSq_def]; refine tsum_congr fun k ↦ ?_
    rw [repr_spectralSemigroupOp, max_eq_left (sub_nonneg.mpr hr.2), mul_pow, sq, ← Real.exp_add,
      ← mul_assoc]
    dsimp [F]; congr 2; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hF_nn : ∀ k r, 0 ≤ F k r := fun k r ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hev k) β) (Real.exp_nonneg _)) (sq_nonneg _)
  have hF_int : ∀ k, Integrable (F k) μI := fun k ↦
    ((by fun_prop : Continuous (F k)).intervalIntegrable t₁ t₂).1
  have hmode : ∀ k, ∫ r, ‖F k r‖ ∂μI ≤ (t₂ - t₁) ^ (1 - β) * (b.repr x k) ^ 2 := fun k ↦ by
    have heq : (∫ r, ‖F k r‖ ∂μI) =
        (∫ r in t₁..t₂, (ev k) ^ β * Real.exp (-2 * ev k * (t₂ - r))) * (b.repr x k) ^ 2 := by
      rw [intervalIntegral.integral_of_le ht, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ Real.norm_of_nonneg (hF_nn k r))
    rw [heq]; exact mul_le_mul_of_nonneg_right (mode_integral_exp_two_le (hev_pos k) ht hβ0 hβ1)
      (sq_nonneg _)
  have hx_summ := summable_repr_sq b x
  rw [← integral_tsum_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hmode
      (hx_summ.mul_left _))]
  have hF_le : ∀ k, ∫ r, F k r ∂μI ≤ (t₂ - t₁) ^ (1 - β) * (b.repr x k) ^ 2 := fun k ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_integral_le_integral_norm _).trans (hmode k)))
  calc ∑' k, ∫ r, F k r ∂μI
      ≤ ∑' k, (t₂ - t₁) ^ (1 - β) * (b.repr x k) ^ 2 :=
        (Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hF_nn k)) hF_le
          (hx_summ.mul_left _)).tsum_le_tsum hF_le (hx_summ.mul_left _)
    _ = (t₂ - t₁) ^ (1 - β) * ‖x‖ ^ 2 := by rw [tsum_mul_left, tsum_repr_sq b x]

/-- Scale-$2\gamma$ specialization of `integral_spectralNormSq_spectralSemigroupOp_le` for
$\gamma \in [0, 1 / 2]$. -/
theorem integral_spectralNormSq_two_mul_spectralSemigroupOp_le {ev : ℕ → ℝ}
    (hev_pos : ∀ k, 0 < ev k) {γ t₁ t₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (ht : t₁ ≤ t₂) (x : H) :
    (∫ r in t₁..t₂,
      b.spectralNormSq ev (2 * γ) (b.spectralSemigroupOp ev (fun k ↦ (hev_pos k).le) (t₂ - r) x)) ≤
      (t₂ - t₁) ^ (1 - 2 * γ) * ‖x‖ ^ 2 :=
  b.integral_spectralNormSq_spectralSemigroupOp_le hev_pos (by linarith) (by linarith) ht x

section CompleteBochnerParseval

variable [CompleteSpace H]

private lemma repr_integral_spectralSemigroupOp {ev : ℕ → ℝ} (hev_pos : ∀ k, 0 < ev k)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : H) (k : ℕ) :
    b.repr (∫ r in t₁..t₂, b.spectralSemigroupOp ev (fun j ↦ (hev_pos j).le) (t₂ - r) x) k =
      b.repr x k * (1 - Real.exp (-ev k * (t₂ - t₁))) / ev k := by
  let hev : ∀ j, 0 ≤ ev j := fun j ↦ (hev_pos j).le
  have hcont_orb : Continuous (fun r : ℝ ↦ b.spectralSemigroupOp ev hev (t₂ - r) x) :=
    (b.continuous_spectralSemigroupOp_real_apply ev hev x).comp (continuous_const.sub continuous_id)
  let L : H →L[ℝ] ℝ := innerSL ℝ (b k)
  rw [b.repr_apply_apply]; change L _ = _
  rw [← L.intervalIntegral_comp_comm (hcont_orb.intervalIntegrable (μ := volume) t₁ t₂)]
  have hcongr : ∫ r in t₁..t₂, L (b.spectralSemigroupOp ev hev (t₂ - r) x) =
      ∫ r in t₁..t₂, Real.exp (-ev k * (t₂ - r)) * b.repr x k := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le ht] at hr
    simp [L, innerSL_apply_apply, ← b.repr_apply_apply, repr_spectralSemigroupOp,
      max_eq_left (sub_nonneg.mpr hr.2)]
  rw [hcongr]
  have hderiv : ∀ r ∈ uIcc t₁ t₂,
      HasDerivAt (fun u ↦ b.repr x k / ev k * Real.exp (-ev k * (t₂ - u)))
        (Real.exp (-ev k * (t₂ - r)) * b.repr x k) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun u ↦ -ev k * (t₂ - u)) (ev k) r := by
      simpa [show -ev k * -1 = ev k by ring] using
        ((hasDerivAt_const r t₂).sub (hasDerivAt_id r)).const_mul (-ev k)
    exact ((Real.hasDerivAt_exp _).comp r h1).const_mul (b.repr x k / ev k) |>.congr_deriv
      (by field_simp [(hev_pos k).ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r ↦
      Real.exp (-ev k * (t₂ - r)) * b.repr x k).intervalIntegrable t₁ t₂)
  rw [hftc, sub_self, mul_zero, Real.exp_zero, mul_one]; ring

private lemma bochner_mode_term_le {lam Δ c : ℝ} (hlam : 0 < lam) (hΔ : 0 ≤ Δ) :
    lam ^ (1 : ℝ) * (c * (1 - Real.exp (-lam * Δ)) / lam) ^ 2 ≤ Δ * c ^ 2 := by
  rw [Real.rpow_one]
  have h1 : 0 ≤ 1 - Real.exp (-(lam * Δ)) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(lam * Δ) ≤ 0)]
  have h2 : 1 - Real.exp (-(lam * Δ)) ≤ 1 := by linarith [Real.exp_pos (-(lam * Δ))]
  have h3 : 1 - Real.exp (-(lam * Δ)) ≤ lam * Δ := by linarith [Real.add_one_le_exp (-(lam * Δ))]
  have hsq : (1 - Real.exp (-lam * Δ)) ^ 2 ≤ lam * Δ := by
    rw [show -lam * Δ = -(lam * Δ) by ring]; nlinarith
  calc lam * (c * (1 - Real.exp (-lam * Δ)) / lam) ^ 2
      = c ^ 2 * ((1 - Real.exp (-lam * Δ)) ^ 2 / lam) := by field_simp [hlam.ne']
    _ ≤ c ^ 2 * (lam * Δ / lam) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hlam.le) (sq_nonneg c)
    _ = Δ * c ^ 2 := by rw [mul_div_cancel_left₀ _ hlam.ne', mul_comm]

/-- Membership of $\int_{t_1}^{t_2} e^{-(t_2 - r)\Lambda} x\,\mathrm{d}r$ in $H^1$ for
$t_1 \le t_2$ and $\lambda_k > 0$. -/
theorem inSpectralSpace_one_integral_spectralSemigroupOp {ev : ℕ → ℝ} (hev_pos : ∀ k, 0 < ev k)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : H) :
    b.InSpectralSpace ev 1
      (∫ r in t₁..t₂, b.spectralSemigroupOp ev (fun k ↦ (hev_pos k).le) (t₂ - r) x) := by
  rw [inSpectralSpace_iff]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (hev_pos k).le _) (sq_nonneg _))
    (fun k ↦ ?_) ((summable_repr_sq b x).mul_left (t₂ - t₁))
  rw [b.repr_integral_spectralSemigroupOp hev_pos ht x k]
  exact bochner_mode_term_le (hev_pos k) (sub_nonneg.mpr ht)

/-- Second integrated parabolic Parseval bound (Bochner convolution smoothing into $H^1$ with
sharp constant $1$): $\|\int_{t_1}^{t_2} e^{-(t_2 - r)\Lambda} x\,\mathrm{d}r\|_{H^1}^2 \le
(t_2 - t_1) \|x\|^2$. -/
theorem spectralNormSq_one_integral_spectralSemigroupOp_le {ev : ℕ → ℝ} (hev_pos : ∀ k, 0 < ev k)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : H) :
    b.spectralNormSq ev 1
      (∫ r in t₁..t₂, b.spectralSemigroupOp ev (fun k ↦ (hev_pos k).le) (t₂ - r) x) ≤
      (t₂ - t₁) * ‖x‖ ^ 2 := by
  have hx_summ := summable_repr_sq b x
  have hlhs := (b.inSpectralSpace_iff ev 1 _).mp
    (b.inSpectralSpace_one_integral_spectralSemigroupOp hev_pos ht x)
  rw [spectralNormSq_def]
  calc ∑' k, (ev k) ^ (1 : ℝ) *
          (b.repr (∫ r in t₁..t₂,
            b.spectralSemigroupOp ev (fun j ↦ (hev_pos j).le) (t₂ - r) x) k) ^ 2
      ≤ ∑' k, (t₂ - t₁) * (b.repr x k) ^ 2 :=
        hlhs.tsum_le_tsum (fun k ↦ by
          rw [b.repr_integral_spectralSemigroupOp hev_pos ht x k]
          exact bochner_mode_term_le (hev_pos k) (sub_nonneg.mpr ht)) (hx_summ.mul_left _)
    _ = (t₂ - t₁) * ‖x‖ ^ 2 := by rw [tsum_mul_left, tsum_repr_sq b x]

/-- Coercive $H^{1/2}$ specialization: when $1 \le \lambda_k$ for all $k$ and $t_1 \le t_2$,
$\|\int_{t_1}^{t_2} e^{-(t_2 - r)\Lambda} x\,\mathrm{d}r\|_{H^{1/2}}^2 \le (t_2 - t_1) \|x\|^2$. -/
theorem spectralNormSq_half_integral_spectralSemigroupOp_le {ev : ℕ → ℝ} (hge : ∀ k, 1 ≤ ev k)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (x : H) :
    b.spectralNormSq ev (1 / 2)
      (∫ r in t₁..t₂,
        b.spectralSemigroupOp ev (fun k ↦ zero_le_one.trans (hge k)) (t₂ - r) x) ≤
      (t₂ - t₁) * ‖x‖ ^ 2 := by
  have hev_pos : ∀ k, 0 < ev k := fun k ↦ zero_lt_one.trans_le (hge k)
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ (hev_pos k).le
  have hy1 := b.inSpectralSpace_one_integral_spectralSemigroupOp hev_pos ht x
  have hle := b.spectralNorm_le_of_le zero_lt_one hge (by norm_num : (1 / 2 : ℝ) ≤ 1) hy1
  rw [Real.one_rpow, one_mul] at hle
  have hsq := pow_le_pow_left₀ (b.spectralNorm_nonneg _ _ _) hle 2
  rw [b.spectralNorm_sq hev, b.spectralNorm_sq hev] at hsq
  exact hsq.trans (b.spectralNormSq_one_integral_spectralSemigroupOp_le hev_pos ht x)

end CompleteBochnerParseval

end IntegratedParseval

end HilbertBasis

/-! ### Conditional Exponential Moment Telescoping and Gaussian Exponential Moments -/

namespace ProbabilityTheory

section ConditionalExpTelescoping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrable_exp_rpow_of_integrable_exp {Z : Ω → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω)
    {r : ℝ} (hr1 : r ≤ 1) (hint : Integrable (fun ω ↦ Real.exp (Z ω)) P) :
    Integrable (fun ω ↦ Real.exp (r * Z ω)) P := by
  have hmZ := (Real.measurable_log.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
    |>.aestronglyMeasurable).congr (Eventually.of_forall fun ω ↦ Real.log_exp (Z ω))
  refine Integrable.mono' hint (Real.continuous_exp.comp_aestronglyMeasurable (hmZ.const_mul r))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact mul_le_of_le_one_left (hZ_nn ω) hr1

private lemma integral_exp_mul_le_rpow_integral_exp [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_nn : ∀ ω, 0 ≤ Z ω) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hint : Integrable (fun ω ↦ Real.exp (Z ω)) P) :
    (∫ ω, Real.exp (r * Z ω) ∂P) ≤ (∫ ω, Real.exp (Z ω) ∂P) ^ r := by
  have hint_r := integrable_exp_rpow_of_integrable_exp hZ_nn hr1 hint
  have hcomp : (fun ω ↦ Real.exp (r * Z ω)) = (fun u : ℝ ↦ u ^ r) ∘ (fun ω ↦ Real.exp (Z ω)) := by
    ext ω; simp only [Function.comp_apply, ← Real.exp_mul, mul_comm]
  rw [hcomp] at hint_r ⊢
  exact (Real.concaveOn_rpow hr0 hr1).le_map_integral
    (Real.continuous_rpow_const hr0).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ Real.exp_nonneg _) hint hint_r

/-- One-step unconditional exponential moment inequality deduced from a conditional expectation
bound $\mathbb{E}[e^{X} \mid \mathcal{G}] \le e^{r Z + B}$ a.s. -/
theorem integral_exp_le_of_condExp_le [IsProbabilityMeasure P] {𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {X Z : Ω → ℝ} {r B : ℝ} (hr1 : r ≤ 1) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hX_int : Integrable (fun ω ↦ Real.exp (X ω)) P)
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) P)
    (hcond : P[fun ω ↦ Real.exp (X ω) | 𝒢] ≤ᵐ[P] fun ω ↦ Real.exp (r * Z ω + B)) :
    (∫ ω, Real.exp (X ω) ∂P) ≤ Real.exp B * ∫ ω, Real.exp (r * Z ω) ∂P := by
  have hrZ_int := integrable_exp_rpow_of_integrable_exp hZ_nn hr1 hZ_int
  have hrZB_int : Integrable (fun ω ↦ Real.exp (r * Z ω + B)) P := by
    have heq : (fun ω ↦ Real.exp (r * Z ω + B)) = fun ω ↦ Real.exp B * Real.exp (r * Z ω) := by
      ext ω; rw [Real.exp_add, mul_comm]
    rw [heq]; exact hrZ_int.const_mul (Real.exp B)
  have _ : Integrable (fun ω ↦ Real.exp (X ω)) P := hX_int
  rw [← integral_condExp h𝒢 (f := fun ω ↦ Real.exp (X ω))]
  calc ∫ ω, P[fun ω' ↦ Real.exp (X ω') | 𝒢] ω ∂P
      ≤ ∫ ω, Real.exp (r * Z ω + B) ∂P := integral_mono_ae integrable_condExp hrZB_int hcond
    _ = ∫ ω, Real.exp B * Real.exp (r * Z ω) ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.exp_add, mul_comm])
    _ = Real.exp B * ∫ ω, Real.exp (r * Z ω) ∂P := integral_const_mul _ _

/-- Iterative exponential moment step bound from unconditional step inequalities
$\mathbb{E}[e^{Y_{k+1}}] \le e^B \mathbb{E}[e^{r Y_k}]$ ($r \in [0, 1]$, $Y_k \ge 0$):
$\mathbb{E}[e^{Y_k}] \le (\mathbb{E}[e^{Y_0}])^{r^k} \exp\bigl(B \sum_{j=0}^{k-1} r^j\bigr)$. -/
theorem integral_exp_le_rpow_mul_exp_geom [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_nn : ∀ k ω, 0 ≤ Y k ω) {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hY_int : ∀ k, Integrable (fun ω ↦ Real.exp (Y k ω)) P)
    (hstep : ∀ k, (∫ ω, Real.exp (Y (k + 1) ω) ∂P) ≤
      Real.exp B * ∫ ω, Real.exp (r * Y k ω) ∂P) (k : ℕ) :
    (∫ ω, Real.exp (Y k ω) ∂P) ≤
      (∫ ω, Real.exp (Y 0 ω) ∂P) ^ (r ^ k) * Real.exp (B * ∑ j ∈ Finset.range k, r ^ j) := by
  have hM0_pos : 0 < ∫ ω, Real.exp (Y 0 ω) ∂P := by
    have hint1 : (∫ _ : Ω, (1 : ℝ) ∂P) ≤ ∫ ω, Real.exp (Y 0 ω) ∂P :=
      integral_mono (integrable_const 1) (hY_int 0) fun ω ↦ Real.one_le_exp (hY_nn 0 ω)
    simp only [integral_const, probReal_univ, one_smul] at hint1; linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have hjensen := integral_exp_mul_le_rpow_integral_exp (hY_nn k) hr0 hr1 (hY_int k)
    have hrpow_ih := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.exp_nonneg _) ih hr0
    rw [Real.mul_rpow (Real.rpow_nonneg hM0_pos.le _) (Real.exp_nonneg _),
      ← Real.rpow_mul hM0_pos.le, ← pow_succ, ← Real.exp_mul] at hrpow_ih
    calc ∫ ω, Real.exp (Y (k + 1) ω) ∂P
        ≤ Real.exp B * (∫ ω, Real.exp (Y k ω) ∂P) ^ r :=
          (hstep k).trans (mul_le_mul_of_nonneg_left hjensen (Real.exp_nonneg B))
      _ ≤ Real.exp B * ((∫ ω, Real.exp (Y 0 ω) ∂P) ^ (r ^ (k + 1)) *
            Real.exp (B * (∑ j ∈ Finset.range k, r ^ j) * r)) :=
          mul_le_mul_of_nonneg_left hrpow_ih (Real.exp_nonneg B)
      _ = (∫ ω, Real.exp (Y 0 ω) ∂P) ^ (r ^ (k + 1)) *
            Real.exp (B * ∑ j ∈ Finset.range (k + 1), r ^ j) := by
          rw [mul_comm (Real.exp B), mul_assoc, ← Real.exp_add]; congr 2
          have hsum : (∑ j ∈ Finset.range k, r ^ j) * r = ∑ j ∈ Finset.range k, r ^ (j + 1) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (pow_succ r j).symm
          rw [Finset.sum_range_succ' _ k, pow_zero, mul_assoc, hsum]; ring

/-- Conditional-expectation version of the step-by-step exponential moment bound. -/
theorem integral_exp_le_rpow_mul_exp_geom_of_condExp [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ : ∀ k, ℱ k ≤ mΩ) {Y : ℕ → Ω → ℝ} (hY_nn : ∀ k ω, 0 ≤ Y k ω)
    {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hY0_int : Integrable (fun ω ↦ Real.exp (Y 0 ω)) P)
    (hY_succ_int : ∀ k, Integrable (fun ω ↦ Real.exp (Y (k + 1) ω)) P)
    (hcond : ∀ k, P[fun ω ↦ Real.exp (Y (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ Real.exp (r * Y k ω + B)) (k : ℕ) :
    (∫ ω, Real.exp (Y k ω) ∂P) ≤
      (∫ ω, Real.exp (Y 0 ω) ∂P) ^ (r ^ k) * Real.exp (B * ∑ j ∈ Finset.range k, r ^ j) := by
  have hY_int : ∀ j, Integrable (fun ω ↦ Real.exp (Y j ω)) P | 0 => hY0_int | j + 1 => hY_succ_int j
  exact integral_exp_le_rpow_mul_exp_geom hY_nn hr0 hr1 hY_int
    (fun j ↦ integral_exp_le_of_condExp_le (hℱ j) hr1 (hY_nn j) (hY_int (j + 1)) (hY_int j)
      (hcond j)) k

/-- Uniform all-time exponential moment bound $\mathbb{E}[e^{Y_k}] \le
\max(1, \mathbb{E}[e^{Y_0}]) \exp(B / (1 - r))$ for $r \in [0, 1)$ and $B \ge 0$. -/
theorem integral_exp_le_max_mul_exp_div [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_nn : ∀ k ω, 0 ≤ Y k ω) {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B)
    (hY_int : ∀ k, Integrable (fun ω ↦ Real.exp (Y k ω)) P)
    (hstep : ∀ k, (∫ ω, Real.exp (Y (k + 1) ω) ∂P) ≤
      Real.exp B * ∫ ω, Real.exp (r * Y k ω) ∂P) (k : ℕ) :
    (∫ ω, Real.exp (Y k ω) ∂P) ≤
      max 1 (∫ ω, Real.exp (Y 0 ω) ∂P) * Real.exp (B / (1 - r)) := by
  have hgeom := integral_exp_le_rpow_mul_exp_geom hY_nn hr0 hr1.le hY_int hstep k
  have hM0_nn : 0 ≤ ∫ ω, Real.exp (Y 0 ω) ∂P := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hfactor1 : (∫ ω, Real.exp (Y 0 ω) ∂P) ^ (r ^ k) ≤ max 1 (∫ ω, Real.exp (Y 0 ω) ∂P) :=
    (Real.rpow_le_rpow hM0_nn (le_max_right _ _) (pow_nonneg hr0 k)).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (pow_le_one₀ hr0 hr1.le)).trans_eq
        (Real.rpow_one _))
  have hsum_le : ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
    have hid : (1 - r) * ∑ j ∈ Finset.range k, r ^ j = 1 - r ^ k := by
      have h := geom_sum_mul_neg r k; linarith
    exact (le_div_iff₀' (sub_pos.mpr hr1)).mpr (by linarith [pow_nonneg hr0 k])
  have hexp_le : Real.exp (B * ∑ j ∈ Finset.range k, r ^ j) ≤ Real.exp (B / (1 - r)) := by
    rw [Real.exp_le_exp, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsum_le hB
  exact hgeom.trans (mul_le_mul hfactor1 hexp_le (Real.exp_nonneg _)
    (zero_le_one.trans (le_max_left 1 _)))

/-- Conditional-expectation version of the uniform all-time exponential moment bound. -/
theorem integral_exp_le_max_mul_exp_div_of_condExp [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ : ∀ k, ℱ k ≤ mΩ) {Y : ℕ → Ω → ℝ} (hY_nn : ∀ k ω, 0 ≤ Y k ω)
    {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B)
    (hY0_int : Integrable (fun ω ↦ Real.exp (Y 0 ω)) P)
    (hY_succ_int : ∀ k, Integrable (fun ω ↦ Real.exp (Y (k + 1) ω)) P)
    (hcond : ∀ k, P[fun ω ↦ Real.exp (Y (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ Real.exp (r * Y k ω + B)) (k : ℕ) :
    (∫ ω, Real.exp (Y k ω) ∂P) ≤
      max 1 (∫ ω, Real.exp (Y 0 ω) ∂P) * Real.exp (B / (1 - r)) := by
  have hY_int : ∀ j, Integrable (fun ω ↦ Real.exp (Y j ω)) P | 0 => hY0_int | j + 1 => hY_succ_int j
  exact integral_exp_le_max_mul_exp_div hY_nn hr0 hr1 hB hY_int
    (fun j ↦ integral_exp_le_of_condExp_le (hℱ j) hr1.le (hY_nn j) (hY_int (j + 1)) (hY_int j)
      (hcond j)) k

end ConditionalExpTelescoping

section GaussianAndPolynomialMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma gaussianReal_zero_eq_map_sqrt (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal (0 : ℝ) 1).map (√(v : ℝ) * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1; exact NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg).symm

private lemma rpow_neg_half_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - u) ^ (-1 / 2 : ℝ) ≤ Real.exp u := by
  have h1u : 0 < 1 - u := by linarith
  have hquad := Real.quadratic_le_exp_of_nonneg (mul_nonneg zero_le_two hu0)
  have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) := by
    calc (1 : ℝ) ≤ 1 + u * (1 - 2 * u ^ 2) := by nlinarith
      _ = (1 - u) * (1 + 2 * u + (2 * u) ^ 2 / 2) := by ring
      _ ≤ (1 - u) * Real.exp (2 * u) := mul_le_mul_of_nonneg_left hquad h1u.le
  have hsq : ((1 - u) ^ (-1 / 2 : ℝ)) ^ 2 ≤ (Real.exp u) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1u.le, Nat.cast_ofNat,
      show (-1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one, sq (Real.exp u), ← Real.exp_add,
      ← two_mul]
    exact (inv_le_iff_one_le_mul₀' h1u).mpr hprod
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_nonneg u) hsq

/-- Centered 1D Gaussian chi-square exponential integrability: if $X \sim \mathcal{N}(0, v)$ and
$4 \mu v \le 1$, then $\exp(\mu X^2)$ is integrable. -/
theorem integrable_exp_mul_sq_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {μ : ℝ} (hμ : 4 * μ * (v : ℝ) ≤ 1) :
    Integrable (fun ω ↦ Real.exp (μ * (X ω) ^ 2)) P := by
  have hstd : (1 : ℝ) ∈ integrableExpSet (fun y : ℝ ↦ (μ * (v : ℝ)) * y ^ 2) (gaussianReal 0 1) :=
    by rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]; linarith
  have hint1 : Integrable (fun y : ℝ ↦ Real.exp ((μ * (v : ℝ)) * y ^ 2)) (gaussianReal 0 1) := by
    simpa [one_mul] using integrable_of_mem_integrableExpSet hstd
  have hint_v : Integrable (fun x : ℝ ↦ Real.exp (μ * x ^ 2)) (gaussianReal 0 v) := by
    rw [gaussianReal_zero_eq_map_sqrt v, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hint1.congr (Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply, mul_pow, Real.sq_sqrt v.coe_nonneg, mul_assoc])
  rw [← hX.map_eq, integrable_map_measure (by fun_prop) hX.aemeasurable] at hint_v; exact hint_v

/-- Centered 1D Gaussian chi-square exponential moment bound: if $X \sim \mathcal{N}(0, v)$,
$0 \le \mu$, and $4 \mu v \le 1$, then $\mathbb{E}[\exp(\mu X^2)] \le \exp(2 \mu v)$. -/
theorem integral_exp_mul_sq_le_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ * (v : ℝ) ≤ 1) :
    (∫ ω, Real.exp (μ * (X ω) ^ 2) ∂P) ≤ Real.exp (2 * μ * (v : ℝ)) := by
  have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := μ * (v : ℝ)) (t := 1) (by linarith)
  have hval : (∫ x, Real.exp (μ * x ^ 2) ∂gaussianReal 0 v) =
      (1 - 2 * μ * (v : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [gaussianReal_zero_eq_map_sqrt v, integral_map (by fun_prop) (by fun_prop)]
    have heq : (∫ y, Real.exp (μ * (√(v : ℝ) * y) ^ 2) ∂gaussianReal 0 1) =
        mgf (fun y : ℝ ↦ (μ * (v : ℝ)) * y ^ 2) (gaussianReal 0 1) 1 :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [mul_pow, Real.sq_sqrt v.coe_nonneg, one_mul, mul_assoc])
    rw [heq, hmgf]; ring_nf
  have hpush : (∫ ω, Real.exp (μ * (X ω) ^ 2) ∂P) = ∫ x, Real.exp (μ * x ^ 2) ∂gaussianReal 0 v :=
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
  rw [hpush, hval]; exact rpow_neg_half_one_sub_le_exp (by positivity) (by linarith)

private lemma norm_sq_sum_smul_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι] {e : ι → H} (he : Orthonormal ℝ e) (c : ι → ℝ) :
    ‖∑ j : ι, c j • e j‖ ^ 2 = ∑ j : ι, (c j) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]

private lemma measurable_exp_mul_sum_sq {ι : Type*} [Fintype ι] (μ : ℝ) :
    Measurable fun c : ι → ℝ ↦ Real.exp (μ * ∑ j : ι, (c j) ^ 2) :=
  Real.continuous_exp.measurable.comp <| measurable_const.mul
    (Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2)

private lemma hasLaw_pi_of_iIndepFun_gaussianReal
    {ι : Type*} [Fintype ι] {g : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 (v j)) P) :
    P.map (fun ω j ↦ g j ω) = Measure.pi (fun j ↦ gaussianReal 0 (v j)) ∧
      AEMeasurable (fun ω j ↦ g j ω) P := by
  have hm : ∀ j, AEMeasurable (g j) P := fun j ↦ (hlaw j).aemeasurable
  refine ⟨?_, AEMeasurable.of_eval hm⟩
  rw [hindep.map_fun_eq_pi_map hm]; exact congrArg Measure.pi (funext fun j ↦ (hlaw j).map_eq)

/-- Exponential integrability of $\exp(\mu \|Z\|^2)$ for $Z(\omega) = \sum_{j \in \iota} g_j e_j$
with independent $g_j \sim \mathcal{N}(0, v_j)$ and $4 \mu \sum_j v_j \le 1$. -/
theorem integrable_exp_mul_norm_sq_sum_orthonormal
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {e : ι → H} (he : Orthonormal ℝ e) {g : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 (v j)) P)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ * (∑ j : ι, (v j : ℝ)) ≤ 1) :
    Integrable (fun ω ↦ Real.exp (μ * ‖∑ j : ι, g j ω • e j‖ ^ 2)) P := by
  obtain ⟨hpi, hm_pi⟩ := hasLaw_pi_of_iIndepFun_gaussianReal hindep hlaw
  have hj_le : ∀ j : ι, 4 * μ * (v j : ℝ) ≤ 1 := fun j ↦ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ ↦ (v i).coe_nonneg) (Finset.mem_univ j)) (by positivity)).trans
    hμ
  have hmem : (1 : ℝ) ∈ integrableExpSet (fun c : ι → ℝ ↦ ∑ j : ι, μ * (c j) ^ 2)
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) := by
    rw [TauCeti.integrableExpSet_sum_pi (f := fun _ (u : ℝ) ↦ μ * u ^ 2), Set.mem_iInter]
    exact fun j ↦ by simpa [integrableExpSet, one_mul] using
      integrable_exp_mul_sq_of_hasLaw_gaussianReal (HasLaw.id (μ := gaussianReal 0 (v j))) (hj_le j)
  have hint_pi : Integrable (fun c : ι → ℝ ↦ Real.exp (μ * ∑ j : ι, (c j) ^ 2))
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) := by
    simpa [one_mul, Finset.mul_sum] using integrable_of_mem_integrableExpSet hmem
  rw [← hpi, integrable_map_measure (measurable_exp_mul_sum_sq μ).aestronglyMeasurable hm_pi]
    at hint_pi
  exact hint_pi.congr (Eventually.of_forall fun ω ↦ by
    dsimp only [Function.comp_apply]; rw [norm_sq_sum_smul_orthonormal he])

/-- Exponential moment bound $\mathbb{E}[\exp(\mu \|Z\|^2)] \le \exp(2 \mu \sum_j v_j)$ for a
finite orthonormal Gaussian expansion $Z(\omega) = \sum_{j \in \iota} g_j(\omega) e_j$. -/
theorem integral_exp_mul_norm_sq_sum_orthonormal_le
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {e : ι → H} (he : Orthonormal ℝ e) {g : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 (v j)) P)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ * (∑ j : ι, (v j : ℝ)) ≤ 1) :
    (∫ ω, Real.exp (μ * ‖∑ j : ι, g j ω • e j‖ ^ 2) ∂P) ≤
      Real.exp (2 * μ * ∑ j : ι, (v j : ℝ)) := by
  obtain ⟨hpi, hm_pi⟩ := hasLaw_pi_of_iIndepFun_gaussianReal hindep hlaw
  have hj_le : ∀ j : ι, 4 * μ * (v j : ℝ) ≤ 1 := fun j ↦ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ ↦ (v i).coe_nonneg) (Finset.mem_univ j)) (by positivity)).trans
    hμ
  have hrewrite : (∫ ω, Real.exp (μ * ‖∑ j : ι, g j ω • e j‖ ^ 2) ∂P) =
      mgf (fun c : ι → ℝ ↦ ∑ j : ι, μ * (c j) ^ 2)
        (Measure.pi fun j ↦ gaussianReal 0 (v j)) 1 := by
    rw [← hpi, mgf, integral_map hm_pi
      (by simpa [one_mul, Finset.mul_sum] using (measurable_exp_mul_sum_sq μ).aestronglyMeasurable)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [norm_sq_sum_smul_orthonormal he, one_mul, Finset.mul_sum])
  rw [hrewrite, TauCeti.mgf_sum_pi (f := fun _ (u : ℝ) ↦ μ * u ^ 2)]
  calc ∏ j : ι, mgf (fun u : ℝ ↦ μ * u ^ 2) (gaussianReal 0 (v j)) 1
      ≤ ∏ j : ι, Real.exp (2 * μ * (v j : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j _ ↦ by
          simpa [mgf, one_mul] using integral_exp_mul_sq_le_of_hasLaw_gaussianReal
            (HasLaw.id (μ := gaussianReal 0 (v j))) hμ0 (hj_le j)
    _ = Real.exp (2 * μ * ∑ j : ι, (v j : ℝ)) := by rw [← Real.exp_sum, Finset.mul_sum]

/-- Specialization of `integrable_exp_mul_norm_sq_sum_orthonormal` to `b : HilbertBasis ℕ ℝ H`. -/
theorem integrable_exp_mul_norm_sq_sum_basis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)
    {N : ℕ} {g : Fin N → Ω → ℝ} {v : Fin N → ℝ≥0}
    (hindep : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 (v j)) P)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ * (∑ j : Fin N, (v j : ℝ)) ≤ 1) :
    Integrable (fun ω ↦ Real.exp (μ * ‖∑ j : Fin N, g j ω • b j‖ ^ 2)) P :=
  integrable_exp_mul_norm_sq_sum_orthonormal (b.orthonormal.comp Fin.val Fin.val_injective)
    hindep hlaw hμ0 hμ

/-- Specialization of `integral_exp_mul_norm_sq_sum_orthonormal_le` to `b : HilbertBasis ℕ ℝ H`. -/
theorem integral_exp_mul_norm_sq_sum_basis_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)
    {N : ℕ} {g : Fin N → Ω → ℝ} {v : Fin N → ℝ≥0}
    (hindep : iIndepFun g P) (hlaw : ∀ j, HasLaw (g j) (gaussianReal 0 (v j)) P)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : 4 * μ * (∑ j : Fin N, (v j : ℝ)) ≤ 1) :
    (∫ ω, Real.exp (μ * ‖∑ j : Fin N, g j ω • b j‖ ^ 2) ∂P) ≤
      Real.exp (2 * μ * ∑ j : Fin N, (v j : ℝ)) :=
  integral_exp_mul_norm_sq_sum_orthonormal_le (b.orthonormal.comp Fin.val Fin.val_injective)
    hindep hlaw hμ0 hμ

private lemma norm_pow_two_mul_le_factorial_div_mul_exp {E : Type*} [SeminormedAddCommGroup E]
    (x : E) {μ : ℝ} (hμ : 0 < μ) (p : ℕ) :
    ‖x‖ ^ (2 * p) ≤ (p.factorial : ℝ) / μ ^ p * Real.exp (μ * ‖x‖ ^ 2) := by
  have hfac : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr p.factorial_pos
  have hpow : (0 : ℝ) < μ ^ p := pow_pos hμ p
  have hle := Real.pow_div_factorial_le_exp (x := μ * ‖x‖ ^ 2)
    (mul_nonneg hμ.le (sq_nonneg ‖x‖)) p
  rw [mul_pow, ← pow_mul, div_le_iff₀ hfac] at hle
  calc ‖x‖ ^ (2 * p)
      = μ ^ p * ‖x‖ ^ (2 * p) / μ ^ p := (mul_div_cancel_left₀ _ hpow.ne').symm
    _ ≤ Real.exp (μ * ‖x‖ ^ 2) * (p.factorial : ℝ) / μ ^ p :=
        div_le_div_of_nonneg_right hle hpow.le
    _ = (p.factorial : ℝ) / μ ^ p * Real.exp (μ * ‖x‖ ^ 2) := by ring

/-- Exponential-to-polynomial moment integrability: if $\exp(\mu \|W\|^2)$ is integrable for
$\mu > 0$, then $\|W\|^{2p}$ is integrable for every $p \in \mathbb{N}$. -/
theorem integrable_norm_pow_two_mul_of_integrable_exp_norm_sq {E : Type*}
    [NormedAddCommGroup E] {W : Ω → E} (hW : AEStronglyMeasurable W P) {μ : ℝ} (hμ : 0 < μ)
    (hint : Integrable (fun ω ↦ Real.exp (μ * ‖W ω‖ ^ 2)) P) (p : ℕ) :
    Integrable (fun ω ↦ ‖W ω‖ ^ (2 * p)) P := by
  refine Integrable.mono' (hint.const_mul ((p.factorial : ℝ) / μ ^ p)) (hW.norm.pow (2 * p))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact norm_pow_two_mul_le_factorial_div_mul_exp (W ω) hμ p

/-- Exponential-to-$L^{2p}$ membership: if $\exp(\mu \|W\|^2)$ is integrable for $\mu > 0$,
then `MemLp W (2 * p) P` holds for every $p \in \mathbb{N}$. -/
theorem memLp_two_mul_of_integrable_exp_norm_sq {E : Type*} [NormedAddCommGroup E]
    {W : Ω → E} (hW : AEStronglyMeasurable W P) {μ : ℝ} (hμ : 0 < μ)
    (hint : Integrable (fun ω ↦ Real.exp (μ * ‖W ω‖ ^ 2)) P) (p : ℕ) :
    MemLp W (2 * p : ℝ≥0∞) P := by
  rcases eq_or_ne p 0 with rfl | hp
  · have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := by
      simpa using integrable_norm_pow_two_mul_of_integrable_exp_norm_sq hW hμ hint 0
    have : IsFiniteMeasure P := (integrable_const_iff.mp h1).resolve_left one_ne_zero
    simpa using memLp_zero_iff.mpr ⟨hW, measure_lt_top P _⟩
  · have hp2 : (2 * p : ℝ≥0∞) ≠ 0 := by simp [hp]
    have hp_top : (2 * p : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top p)
    rw [← integrable_norm_rpow_iff hW hp2 hp_top, show (2 * p : ℝ≥0∞).toReal = ((2 * p : ℕ) : ℝ) by
      simp]
    simpa only [Real.rpow_natCast] using
      integrable_norm_pow_two_mul_of_integrable_exp_norm_sq hW hμ hint p

/-- Exponential-to-polynomial moment inequality: if $\exp(\mu \|W\|^2)$ is integrable for $\mu > 0$,
then $\mathbb{E}[\|W\|^{2p}] \le (p! / \mu^p) \mathbb{E}[\exp(\mu \|W\|^2)]$. -/
theorem integral_norm_pow_two_mul_le_of_integrable_exp_norm_sq {E : Type*}
    [NormedAddCommGroup E] {W : Ω → E} (hW : AEStronglyMeasurable W P) {μ : ℝ} (hμ : 0 < μ)
    (hint : Integrable (fun ω ↦ Real.exp (μ * ‖W ω‖ ^ 2)) P) (p : ℕ) :
    (∫ ω, ‖W ω‖ ^ (2 * p) ∂P) ≤
      (p.factorial : ℝ) / μ ^ p * ∫ ω, Real.exp (μ * ‖W ω‖ ^ 2) ∂P := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_norm_pow_two_mul_of_integrable_exp_norm_sq hW hμ hint p)
    (hint.const_mul _) fun ω ↦ norm_pow_two_mul_le_factorial_div_mul_exp (W ω) hμ p

end GaussianAndPolynomialMoments

end ProbabilityTheory

/-! ### Non-Vacuity Witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

namespace HilbertBasis

/-- Domain-authentic non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with standard basis and
Dirichlet eigenvalues $\lambda_k = (k + 1)^2$: instantiates `spectralSemigroup`, `galerkinSubspace`,
and the fractional Galerkin tail rate $(N + 1)^{-2\alpha}$. -/
theorem witness_spectralGalerkin_l2 {α : ℝ} (hα : 0 ≤ α) (N : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k),
      (∀ t : ℝ, (b.spectralSemigroup ev hev).realOperator t = b.spectralSemigroupOp ev hev t) ∧
      FiniteDimensional ℝ (b.galerkinSubspace N) ∧
      ∀ x : H, b.InSpectralSpace ev (2 * α) x →
        ‖x - b.galerkinProj N x‖ ≤ ((N : ℝ) + 1) ^ (-2 * α) * b.spectralNorm ev (2 * α) x := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨b 0, 0, fun h ↦ by
    have hn : ‖b 0‖ = ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ := congrArg norm h
    simp [b.orthonormal.1 0] at hn⟩
  let ev : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ sq_nonneg _
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance, hnt, b, ev, hev,
    b.spectralSemigroup_realOperator ev hev, inferInstance, fun x hx ↦ ?_⟩
  have hge : ∀ k, N ≤ k → ((N : ℝ) + 1) ^ 2 ≤ ev k := fun k hk ↦
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1) 2
  have hpow : (((N : ℝ) + 1) ^ 2) ^ (-α) = ((N : ℝ) + 1) ^ (-2 * α) := by
    rw [← Real.rpow_natCast ((N : ℝ) + 1), ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
    ring_nf
  simpa only [hpow] using
    b.norm_sub_galerkinProj_le_spectralNorm_two_mul hev N (by positivity) hge hα hx

end HilbertBasis
