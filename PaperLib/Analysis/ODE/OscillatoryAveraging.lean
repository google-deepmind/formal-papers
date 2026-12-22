module

public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Periodic Averaging of Nonautonomous Differential Equations

Finite-time periodic averaging theory for nonautonomous ordinary differential equations on real
normed and Banach spaces:

1. **Period time average (`ODE.periodTimeAverage`)**: normalized period integral
   `T⁻¹ • ∫ τ in 0..T, f t τ x`, linearity, norm bounds, joint continuity on `I ×ˢ S`, and
   uniform spatial Lipschitz inheritance.
2. **Oscillatory-antiderivative Grönwall lemma (`ODE.norm_sub_le_of_oscillatory_antideriv`)**:
   two-sided finite-time stability estimate via `x s - y s - ε • Φ s` on arbitrary real normed
   spaces, plus `ODE.norm_sub_lt_of_oscillatory_antideriv`.
3. **Canonical periodic-integral averaging (`ODE.periodicOscillationIntegral`,
   `ODE.norm_sub_le_of_periodicAveraging`)**: `T`-periodicity and sharp `(M * T) / 2` bound of the
   mean-zero periodic primitive, joint continuity, differentiation along trajectories, finite-time
   periodic averaging, `ODE.exists_pos_forall_lt_norm_sub_lt_of_periodicAveraging`, and
   `ODE.nonautFlow` specialization.
4. **Concrete witnesses**: active cosine averaging witness on `ℝ` and nonzero-mean sharpness
   counterexample.

## Main declarations

- `ODE.periodTimeAverage`, `ODE.periodTimeAverage_def`, `ODE.periodTimeAverage_apply`,
  `ODE.periodTimeAverage_zero_period`, `ODE.periodTimeAverage_zero`,
  `ODE.periodTimeAverage_const`, `ODE.periodTimeAverage_add`, `ODE.periodTimeAverage_sub`,
  `ODE.periodTimeAverage_smul`, `ODE.periodTimeAverage_neg`, `ODE.norm_periodTimeAverage_le`,
  `ODE.continuousOn_periodTimeAverage`, `ODE.norm_periodTimeAverage_sub_le`.
- `ODE.norm_sub_le_of_oscillatory_antideriv`, `ODE.norm_sub_lt_of_oscillatory_antideriv`.
- `ODE.periodicOscillationIntegral`, `ODE.periodicOscillationIntegral_def`,
  `ODE.periodicOscillationIntegral_apply`, `ODE.periodicOscillationIntegral_zero`,
  `ODE.periodicOscillationIntegral_period`, `ODE.periodic_periodicOscillationIntegral`,
  `ODE.norm_periodicOscillationIntegral_le`, `ODE.continuousOn_periodicOscillationIntegral`,
  `ODE.hasDerivAt_periodicOscillationIntegral`, `ODE.norm_sub_le_of_periodicAveraging`,
  `ODE.exists_pos_forall_lt_norm_sub_lt_of_periodicAveraging`,
  `ODE.norm_nonautFlow_sub_le_of_periodicAveraging`.
- `ODE.periodTimeAverage_neg_add_cos`, `ODE.exists_const_norm_nonautFlow_sub_le_cos`,
  `ODE.exists_pos_forall_lt_norm_nonautFlow_sub_lt_cos`, `ODE.periodTimeAverage_one_add_cos`,
  `ODE.nonautFlow_one_add_cos_eq`, `ODE.abs_nonautFlow_one_add_cos_one_ge`,
  `ODE.not_exists_pos_forall_lt_abs_one_add_cos_lt`.

## References

* Ivan Polekhin, *The Spherical Kapitza-Whitney Pendulum*, arXiv:2105.11980 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Interval Topology

namespace ODE

private lemma periodic_eval_fract {α : Type*} {g : ℝ → α} {T : ℝ}
    (hg : Function.Periodic g T) (hT : T ≠ 0) (u : ℝ) : g u = g (Int.fract (u / T) * T) := by
  have hshift := (hg.zsmul ⌊u / T⌋) (Int.fract (u / T) * T)
  rwa [Int.fract_div_mul_self_add_zsmul_eq T u hT] at hshift

private lemma intervalIntegrable_field {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ → E → E} {I J : Set ℝ} {Ω : Set E}
    (hf : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (I ×ˢ J ×ˢ Ω))
    {r a b : ℝ} (hr : r ∈ I) {z : E} (hz : z ∈ Ω) (hab : [[a, b]] ⊆ J) :
    IntervalIntegrable (fun u ↦ f r u z) volume a b :=
  (hf.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
    fun _ hu ↦ ⟨hr, hab hu, hz⟩).intervalIntegrable

private lemma norm_inv_smul_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T C : ℝ} (hT : 0 < T) {g : ℝ → E} (hg : ∀ τ ∈ Ioc 0 T, ‖g τ‖ ≤ C) :
    ‖T⁻¹ • ∫ τ in (0 : ℝ)..T, g τ‖ ≤ C := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (f := g) (C := C) fun τ hτ ↦ by rw [uIoc_of_le hT.le] at hτ; exact hg τ hτ
  rw [sub_zero, abs_of_pos hT] at hi
  calc T⁻¹ * ‖∫ τ in (0 : ℝ)..T, g τ‖ ≤ T⁻¹ * (C * T) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hT.le)
    _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hT.ne', mul_one]

private lemma exists_dist_lt_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ → E → E} {I : Set ℝ} {S : Set E} {A B t₀ η : ℝ} {x₀ : E}
    (hAB : A ≤ B) (hη : 0 < η) (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ S)
    (hf : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (I ×ˢ Icc A B ×ˢ S)) :
    ∃ δ > 0, ∀ t ∈ I, ∀ x ∈ S, dist (t, x) (t₀, x₀) < δ →
      ∀ u ∈ Icc A B, ‖f t u x - f t₀ u x₀‖ ≤ η := by
  have hsub : ∀ τ ∈ Icc A B, ∃ r > 0, ∀ q ∈ I ×ˢ Icc A B ×ˢ S,
      dist q (t₀, τ, x₀) < r → dist (f q.1 q.2.1 q.2.2) (f t₀ τ x₀) < η / 2 := fun τ hτ ↦
    Metric.continuousWithinAt_iff.mp (hf (t₀, τ, x₀) ⟨ht₀, hτ, hx₀⟩) (η / 2) (half_pos hη)
  choose! r hr_pos hr_dist using hsub
  obtain ⟨_, ht_sub, hfin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (c := fun τ ↦ ball τ (r τ / 2)) (fun _ _ ↦ isOpen_ball)
    (fun τ hτ ↦ mem_biUnion hτ (mem_ball_self (half_pos (hr_pos τ hτ))))
  obtain ⟨τ₀, hτ₀, _⟩ := mem_iUnion₂.mp (hcov ⟨le_rfl, hAB⟩)
  have hne : hfin.toFinset.Nonempty := ⟨τ₀, hfin.mem_toFinset.mpr hτ₀⟩
  refine ⟨hfin.toFinset.inf' hne (fun τ ↦ r τ / 2), (Finset.lt_inf'_iff hne).mpr
    fun τ hτ ↦ half_pos (hr_pos τ (ht_sub (hfin.mem_toFinset.mp hτ))), fun t ht x hx hpx u hu ↦ ?_⟩
  obtain ⟨τ, hτ_mem, hu_ball⟩ := mem_iUnion₂.mp (hcov hu)
  have hτ_Icc := ht_sub hτ_mem; have hr_h := half_lt_self (hr_pos τ hτ_Icc)
  have hpx' := hpx.trans_le (Finset.inf'_le _ (hfin.mem_toFinset.mpr hτ_mem))
  rw [Prod.dist_eq] at hpx'; have hlt := max_lt_iff.mp hpx'
  have hu_lt := (mem_ball.mp hu_ball).trans hr_h
  have h1 := hr_dist τ hτ_Icc (t, u, x) ⟨ht, hu, hx⟩ (by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (hlt.1.trans hr_h) (max_lt hu_lt (hlt.2.trans hr_h)))
  have h0 := hr_dist τ hτ_Icc (t₀, u, x₀) ⟨ht₀, hu, hx₀⟩ (by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    exact max_lt (hr_pos τ hτ_Icc) (max_lt hu_lt (hr_pos τ hτ_Icc)))
  rw [dist_eq_norm] at h1 h0
  calc ‖f t u x - f t₀ u x₀‖
    _ ≤ ‖f t u x - f t₀ τ x₀‖ + ‖f t₀ u x₀ - f t₀ τ x₀‖ := by
        simpa only [norm_sub_rev (f t₀ τ x₀)] using
          norm_sub_le_norm_sub_add_norm_sub _ (f t₀ τ x₀) _
    _ ≤ η / 2 + η / 2 := add_le_add h1.le h0.le
    _ = η := add_halves η

private lemma gronwallBound_nonneg {δ K ε t : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (ht : 0 ≤ t) : 0 ≤ gronwallBound δ K ε t := by
  unfold gronwallBound; split_ifs with hK0
  · positivity
  · have := lt_of_le_of_ne hK (Ne.symm hK0); have := Real.one_le_exp (mul_nonneg hK ht); positivity

private lemma gronwallBound_le_of_le {c₀ c₀' c₁ c₁' K t : ℝ} (hc₀ : c₀ ≤ c₀') (hc₁ : c₁ ≤ c₁')
    (hK : 0 ≤ K) (ht : 0 ≤ t) : gronwallBound c₀ K c₁ t ≤ gronwallBound c₀' K c₁' t := by
  have hexp : 0 ≤ Real.exp (K * t) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK ht))
  unfold gronwallBound; split_ifs <;> gcongr

/-! ### 1. Period Time Average -/

section PeriodTimeAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Period time average** `T⁻¹ • ∫ τ in 0..T, f t τ x` of `f : ℝ → ℝ → E → E` over `[0, T]`. -/
noncomputable def periodTimeAverage (T : ℝ) (f : ℝ → ℝ → E → E) (t : ℝ) (x : E) : E :=
  T⁻¹ • ∫ τ in (0 : ℝ)..T, f t τ x

/-- Defining equality for `ODE.periodTimeAverage`. -/
theorem periodTimeAverage_def (T : ℝ) (f : ℝ → ℝ → E → E) :
    periodTimeAverage T f = fun t x ↦ T⁻¹ • ∫ τ in (0 : ℝ)..T, f t τ x := rfl

/-- Pointwise evaluation of `ODE.periodTimeAverage`. -/
@[simp, grind =] theorem periodTimeAverage_apply (T : ℝ) (f : ℝ → ℝ → E → E) (t : ℝ) (x : E) :
    periodTimeAverage T f t x = T⁻¹ • ∫ τ in (0 : ℝ)..T, f t τ x := rfl

/-- Over period `0`, `ODE.periodTimeAverage` vanishes. -/
theorem periodTimeAverage_zero_period (f : ℝ → ℝ → E → E) (t : ℝ) (x : E) :
    periodTimeAverage 0 f t x = 0 := by simp

/-- The period time average of the zero vector field vanishes. -/
theorem periodTimeAverage_zero (T : ℝ) (t : ℝ) (x : E) :
    periodTimeAverage T (fun _ _ _ ↦ (0 : E)) t x = 0 := by simp

/-- For nonzero `T`, the period time average of a constant field equals that constant. -/
theorem periodTimeAverage_const [CompleteSpace E] {T : ℝ} (hT : T ≠ 0) (c : E) (t : ℝ) (x : E) :
    periodTimeAverage T (fun _ _ _ ↦ c) t x = c := by
  rw [periodTimeAverage_apply, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hT, one_smul]

/-- Additivity of `ODE.periodTimeAverage` for interval-integrable fields on `[0, T]`. -/
theorem periodTimeAverage_add {T : ℝ} {f g : ℝ → ℝ → E → E} {t : ℝ} {x : E}
    (hf : IntervalIntegrable (fun τ ↦ f t τ x) volume 0 T)
    (hg : IntervalIntegrable (fun τ ↦ g t τ x) volume 0 T) :
    periodTimeAverage T (fun s τ y ↦ f s τ y + g s τ y) t x =
      periodTimeAverage T f t x + periodTimeAverage T g t x := by
  simp only [periodTimeAverage_apply, intervalIntegral.integral_add hf hg, smul_add]

/-- Subtractivity of `ODE.periodTimeAverage` for interval-integrable fields on `[0, T]`. -/
theorem periodTimeAverage_sub {T : ℝ} {f g : ℝ → ℝ → E → E} {t : ℝ} {x : E}
    (hf : IntervalIntegrable (fun τ ↦ f t τ x) volume 0 T)
    (hg : IntervalIntegrable (fun τ ↦ g t τ x) volume 0 T) :
    periodTimeAverage T (fun s τ y ↦ f s τ y - g s τ y) t x =
      periodTimeAverage T f t x - periodTimeAverage T g t x := by
  simp only [periodTimeAverage_apply, intervalIntegral.integral_sub hf hg, smul_sub]

/-- Scalar-multiplication homogeneity of `ODE.periodTimeAverage`. -/
theorem periodTimeAverage_smul (T c : ℝ) (f : ℝ → ℝ → E → E) (t : ℝ) (x : E) :
    periodTimeAverage T (fun s τ y ↦ c • f s τ y) t x = c • periodTimeAverage T f t x := by
  simp only [periodTimeAverage_apply, intervalIntegral.integral_smul, smul_comm T⁻¹ c]

/-- Negation law for `ODE.periodTimeAverage`. -/
theorem periodTimeAverage_neg (T : ℝ) (f : ℝ → ℝ → E → E) (t : ℝ) (x : E) :
    periodTimeAverage T (fun s τ y ↦ -f s τ y) t x = -periodTimeAverage T f t x := by
  simp only [periodTimeAverage_apply, intervalIntegral.integral_neg, smul_neg]

/-- Uniform norm bound for `ODE.periodTimeAverage` when `0 < T` and `‖f t τ x‖ ≤ M` on `[0, T]`. -/
theorem norm_periodTimeAverage_le {T M : ℝ} (hT : 0 < T) {f : ℝ → ℝ → E → E} {t : ℝ} {x : E}
    (hbound : ∀ τ ∈ Icc 0 T, ‖f t τ x‖ ≤ M) : ‖periodTimeAverage T f t x‖ ≤ M :=
  norm_inv_smul_integral_le hT fun τ hτ ↦ hbound τ (Ioc_subset_Icc_self hτ)

/-- Joint continuity of `(t, x) ↦ ODE.periodTimeAverage T f t x` on `I ×ˢ S` when `0 ≤ T` and `f`
is jointly continuous on `I ×ˢ Icc 0 T ×ˢ S`. -/
theorem continuousOn_periodTimeAverage {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → E → E}
    {I : Set ℝ} {S : Set E}
    (hf : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (I ×ˢ Icc 0 T ×ˢ S)) :
    ContinuousOn (fun p : ℝ × E ↦ periodTimeAverage T f p.1 p.2) (I ×ˢ S) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simpa only [periodTimeAverage_zero_period] using continuousOn_const
  · intro p₀ ⟨ht₀, hx₀⟩; rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_of_continuousOn_Icc hT (half_pos hε) ht₀ hx₀ hf
    refine ⟨δ, hδ_pos, fun p hp hdist ↦ ?_⟩
    rw [dist_eq_norm, periodTimeAverage_apply, periodTimeAverage_apply, ← smul_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_field hf hp.1 hp.2 (uIcc_of_le hT).subset)
        (intervalIntegrable_field hf ht₀ hx₀ (uIcc_of_le hT).subset)]
    exact (norm_inv_smul_integral_le hT_pos fun τ hτ ↦
      hδ p.1 hp.1 p.2 hp.2 hdist τ (Ioc_subset_Icc_self hτ)).trans_lt (half_lt_self hε)

/-- Uniform spatial Lipschitzness of `ODE.periodTimeAverage T f t` with constant `L` when `0 < T`
and `f t τ` is `L`-Lipschitz uniformly in `τ ∈ [0, T]`. -/
theorem norm_periodTimeAverage_sub_le {T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ → E → E} {t : ℝ} {x y : E}
    (hf_int_x : IntervalIntegrable (fun τ ↦ f t τ x) volume 0 T)
    (hf_int_y : IntervalIntegrable (fun τ ↦ f t τ y) volume 0 T)
    (hf_lip : ∀ τ ∈ Icc 0 T, ‖f t τ x - f t τ y‖ ≤ L * ‖x - y‖) :
    ‖periodTimeAverage T f t x - periodTimeAverage T f t y‖ ≤ L * ‖x - y‖ := by
  rw [periodTimeAverage_apply, periodTimeAverage_apply, ← smul_sub,
    ← intervalIntegral.integral_sub hf_int_x hf_int_y]
  exact norm_inv_smul_integral_le hT fun τ hτ ↦ hf_lip τ (Ioc_subset_Icc_self hτ)

end PeriodTimeAverage

/-! ### 2. Oscillatory-Antiderivative Grönwall Averaging Lemma -/

section OscillatoryAntideriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Oscillatory-antiderivative Grönwall averaging lemma** on an arbitrary real normed space `E`:
if `x, y` solve `x' = v₁ s (x s)` and `y' = v₂ s (y s)` on `(a, b)` inside `K` (`v₁ s`
`L`-Lipschitz on `K` with `0 ≤ L`), and `Φ` is an antiderivative on `[a, b]` satisfying
`Φ'(s) = ε⁻¹ • (v₁ s (y s) - v₂ s (y s)) + Ψ s` with `‖Φ‖ ≤ M₀` and `‖Ψ‖ ≤ M₁`, then for all
`t ∈ [a, b]` (both forward and backward from `t₀ ∈ [a, b]`),
`‖x t - y t‖ ≤ gronwallBound (δ₀ + ε * M₀) L (ε * (L * M₀ + M₁)) |t - t₀| + ε * M₀`. -/
theorem norm_sub_le_of_oscillatory_antideriv
    {v₁ v₂ : ℝ → E → E} {K : Set E} {x y Φ Ψ : ℝ → E} {a b t₀ ε L M₀ M₁ δ₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hε : 0 < ε) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc a b))
    (hy_cont : ContinuousOn y (Icc a b)) (hx_mem : ∀ s ∈ Ioo a b, x s ∈ K)
    (hy_mem : ∀ s ∈ Ioo a b, y s ∈ K) (hx_sol : ∀ s ∈ Ioo a b, HasDerivAt x (v₁ s (x s)) s)
    (hy_sol : ∀ s ∈ Ioo a b, HasDerivAt y (v₂ s (y s)) s)
    (hv₁_lip : ∀ s ∈ Ioo a b, ∀ u ∈ K, ∀ v ∈ K, ‖v₁ s u - v₁ s v‖ ≤ L * ‖u - v‖)
    (hΦ_cont : ContinuousOn Φ (Icc a b))
    (hΦ_deriv : ∀ s ∈ Ioo a b, HasDerivAt Φ (ε⁻¹ • (v₁ s (y s) - v₂ s (y s)) + Ψ s) s)
    (hΦ_bound : ∀ s ∈ Icc a b, ‖Φ s‖ ≤ M₀) (hΨ_bound : ∀ s ∈ Ioo a b, ‖Ψ s‖ ≤ M₁)
    (hinit : ‖x t₀ - y t₀‖ ≤ δ₀) : ∀ t ∈ Icc a b,
      ‖x t - y t‖ ≤ gronwallBound (δ₀ + ε * M₀) L (ε * (L * M₀ + M₁)) |t - t₀| + ε * M₀ := by
  let w : ℝ → E := fun s ↦ x s - y s - ε • Φ s
  let w' : ℝ → E := fun s ↦ (v₁ s (x s) - v₁ s (y s)) - ε • Ψ s
  have hw_deriv : ∀ s ∈ Ioo a b, HasDerivAt w (w' s) s := fun s hs ↦ by
    refine (((hx_sol s hs).sub (hy_sol s hs)).sub ((hΦ_deriv s hs).const_smul ε)).congr_deriv ?_
    simp only [w', smul_add, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]; abel
  have hw_init : ‖w t₀‖ ≤ δ₀ + ε * M₀ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact add_le_add hinit (mul_le_mul_of_nonneg_left (hΦ_bound t₀ ht₀) hε.le)
  have hw_bound : ∀ s ∈ Ioo a b, ‖w' s‖ ≤ L * ‖w s‖ + ε * (L * M₀ + M₁) := fun s hs ↦ by
    have hxy : ‖x s - y s‖ ≤ ‖w s‖ + ε * M₀ := by
      rw [show x s - y s = w s + ε • Φ s by simp [w] ]
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (hΦ_bound s (Ioo_subset_Icc_self hs)) hε.le) _
    calc ‖w' s‖ ≤ ‖v₁ s (x s) - v₁ s (y s)‖ + ‖ε • Ψ s‖ := norm_sub_le _ _
      _ = ‖v₁ s (x s) - v₁ s (y s)‖ + ε * ‖Ψ s‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
      _ ≤ L * ‖x s - y s‖ + ε * M₁ := add_le_add
          (hv₁_lip s hs (x s) (hx_mem s hs) (y s) (hy_mem s hs))
          (mul_le_mul_of_nonneg_left (hΨ_bound s hs) hε.le)
      _ ≤ L * (‖w s‖ + ε * M₀) + ε * M₁ := add_le_add_left (mul_le_mul_of_nonneg_left hxy hL) _
      _ = L * ‖w s‖ + ε * (L * M₀ + M₁) := by ring
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₀
    ((hx_cont.sub hy_cont).sub (hΦ_cont.const_smul ε)) hw_deriv hw_init hw_bound
  intro t ht; rw [show x t - y t = w t + ε • Φ t by simp [w] ]
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hε.le]
  exact add_le_add (hgr t ht) (mul_le_mul_of_nonneg_left (hΦ_bound t ht) hε.le)

private lemma exists_pos_gronwall_scale_lt {a b t₀ ε₁ L M₀ M₁ η : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hε₁ : 0 < ε₁) (hL : 0 ≤ L) (hη : 0 < η) :
    ∃ ε₀ > 0, ε₀ ≤ ε₁ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, gronwallBound (0 + ε * max M₀ 0) L
      (ε * (L * max M₀ 0 + max M₁ 0)) |t - t₀| + ε * max M₀ 0 < η := by
  let M₀' := max M₀ 0; let M₁' := max M₁ 0
  have hba : 0 ≤ b - a := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  have hM₀' : 0 ≤ M₀' := le_max_right M₀ 0; have hM₁' : 0 ≤ M₁' := le_max_right M₁ 0
  let C := gronwallBound M₀' L (L * M₀' + M₁') (b - a) + M₀' + 1
  have hC : 0 < C := by
    have := gronwallBound_nonneg hM₀' hL (add_nonneg (mul_nonneg hL hM₀') hM₁') hba; linarith
  refine ⟨min ε₁ (η / C), lt_min hε₁ (div_pos hη hC), min_le_left _ _, fun ε hε t ht ↦ ?_⟩
  have habs_le : |t - t₀| ≤ b - a := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hscale : gronwallBound (0 + ε * M₀') L (ε * (L * M₀' + M₁')) |t - t₀| + ε * M₀' =
      ε * (gronwallBound M₀' L (L * M₀' + M₁') |t - t₀| + M₀') := by
    rw [zero_add]; unfold gronwallBound; split_ifs <;> ring
  have hmono := gronwallBound_mono hM₀' (add_nonneg (mul_nonneg hL hM₀') hM₁') hL habs_le
  calc gronwallBound (0 + ε * M₀') L (ε * (L * M₀' + M₁')) |t - t₀| + ε * M₀'
    _ = ε * (gronwallBound M₀' L (L * M₀' + M₁') |t - t₀| + M₀') := hscale
    _ ≤ ε * (gronwallBound M₀' L (L * M₀' + M₁') (b - a) + M₀') :=
        mul_le_mul_of_nonneg_left (add_le_add hmono le_rfl) hε.1.le
    _ < ε * C := mul_lt_mul_of_pos_left (lt_add_one _) hε.1
    _ < (η / C) * C := mul_lt_mul_of_pos_right (hε.2.trans_le (min_le_right _ _)) hC
    _ = η := div_mul_cancel₀ η hC.ne'

/-- Uniform `O(ε)` smallness corollary of `ODE.norm_sub_le_of_oscillatory_antideriv` when initial
states match (`δ₀ = 0`). -/
theorem norm_sub_lt_of_oscillatory_antideriv
    {v₁ v₂ : ℝ → ℝ → E → E} {K : Set E} {x y Φ Ψ : ℝ → ℝ → E} {a b t₀ ε₁ L M₀ M₁ η : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hε₁ : 0 < ε₁) (hL : 0 ≤ L) (hη : 0 < η)
    (hx_cont : ∀ ε ∈ Ioo 0 ε₁, ContinuousOn (x ε) (Icc a b))
    (hy_cont : ∀ ε ∈ Ioo 0 ε₁, ContinuousOn (y ε) (Icc a b))
    (hx_mem : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, x ε s ∈ K)
    (hy_mem : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, y ε s ∈ K)
    (hx_sol : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, HasDerivAt (x ε) (v₁ ε s (x ε s)) s)
    (hy_sol : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, HasDerivAt (y ε) (v₂ ε s (y ε s)) s)
    (hv₁_lip : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, ∀ u ∈ K, ∀ v ∈ K,
      ‖v₁ ε s u - v₁ ε s v‖ ≤ L * ‖u - v‖)
    (hΦ_cont : ∀ ε ∈ Ioo 0 ε₁, ContinuousOn (Φ ε) (Icc a b))
    (hΦ_deriv : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b,
      HasDerivAt (Φ ε) (ε⁻¹ • (v₁ ε s (y ε s) - v₂ ε s (y ε s)) + Ψ ε s) s)
    (hΦ_bound : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Icc a b, ‖Φ ε s‖ ≤ M₀)
    (hΨ_bound : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, ‖Ψ ε s‖ ≤ M₁)
    (hinit : ∀ ε ∈ Ioo 0 ε₁, x ε t₀ = y ε t₀) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ‖x ε t - y ε t‖ < η := by
  obtain ⟨ε₀, hε₀, hε₀_le, hlt⟩ := exists_pos_gronwall_scale_lt ht₀ hε₁ hL hη
  refine ⟨ε₀, hε₀, fun ε hε t ht ↦ ?_⟩; have hm : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le hε₀_le⟩
  exact (norm_sub_le_of_oscillatory_antideriv (δ₀ := 0) ht₀ hε.1 hL (hx_cont ε hm) (hy_cont ε hm)
    (hx_mem ε hm) (hy_mem ε hm) (hx_sol ε hm) (hy_sol ε hm) (hv₁_lip ε hm) (hΦ_cont ε hm)
    (hΦ_deriv ε hm) (fun s hs ↦ (hΦ_bound ε hm s hs).trans (le_max_left M₀ 0))
    (fun s hs ↦ (hΨ_bound ε hm s hs).trans (le_max_left M₁ 0)) (by simp [hinit ε hm]) t ht).trans_lt
    (hlt ε hε t ht)

end OscillatoryAntideriv

/-! ### 3. Canonical Periodic-Integral Averaging Theorem -/

section PeriodicOscillationIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mean-zero periodic oscillation integral**:
`∫ u in 0..τ, (f t u x - ODE.periodTimeAverage T f t x)`. -/
noncomputable def periodicOscillationIntegral (T : ℝ) (f : ℝ → ℝ → E → E) (t τ : ℝ) (x : E) : E :=
  ∫ u in (0 : ℝ)..τ, (f t u x - periodTimeAverage T f t x)

/-- Defining equality for `ODE.periodicOscillationIntegral`. -/
theorem periodicOscillationIntegral_def (T : ℝ) (f : ℝ → ℝ → E → E) :
    periodicOscillationIntegral T f =
      fun t τ x ↦ ∫ u in (0 : ℝ)..τ, (f t u x - periodTimeAverage T f t x) := rfl

/-- Pointwise evaluation of `ODE.periodicOscillationIntegral`. -/
theorem periodicOscillationIntegral_apply (T : ℝ) (f : ℝ → ℝ → E → E) (t τ : ℝ) (x : E) :
    periodicOscillationIntegral T f t τ x =
      ∫ u in (0 : ℝ)..τ, (f t u x - periodTimeAverage T f t x) := rfl

/-- At phase `τ = 0`, `ODE.periodicOscillationIntegral` vanishes. -/
@[simp, grind =] theorem periodicOscillationIntegral_zero (T : ℝ) (f : ℝ → ℝ → E → E)
    (t : ℝ) (x : E) : periodicOscillationIntegral T f t 0 x = 0 := by
  simp [periodicOscillationIntegral_apply]

/-- At phase `τ = T`, `ODE.periodicOscillationIntegral` vanishes whenever `T ≠ 0` and
`u ↦ f t u x` is interval-integrable on `[0, T]`. -/
theorem periodicOscillationIntegral_period [CompleteSpace E] {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ → E → E} {t : ℝ} {x : E} (hf : IntervalIntegrable (fun u ↦ f t u x) volume 0 T) :
    periodicOscillationIntegral T f t T x = 0 := by
  rw [periodicOscillationIntegral_apply, intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, periodTimeAverage_apply, sub_zero, smul_smul,
    mul_inv_cancel₀ hT, one_smul, sub_self]

/-- `T`-periodicity of `τ ↦ ODE.periodicOscillationIntegral T f t τ x` when `T ≠ 0` and
`u ↦ f t u x` is `T`-periodic and interval-integrable on `[0, T]`. -/
theorem periodic_periodicOscillationIntegral [CompleteSpace E] {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ → E → E} {t : ℝ} {x : E} (hf_per : Function.Periodic (fun u ↦ f t u x) T)
    (hf_int : IntervalIntegrable (fun u ↦ f t u x) volume 0 T) :
    Function.Periodic (fun τ ↦ periodicOscillationIntegral T f t τ x) T := fun τ ↦ by
  let g : ℝ → E := fun u ↦ f t u x - periodTimeAverage T f t x
  have hg_per : Function.Periodic g T := fun u ↦ by simp only [g, hf_per u]
  have hg_int : ∀ a₁ a₂, IntervalIntegrable g volume a₁ a₂ :=
    fun a₁ a₂ ↦ hg_per.intervalIntegrable₀ hT (hf_int.sub intervalIntegrable_const) a₁ a₂
  calc periodicOscillationIntegral T f t (τ + T) x
    _ = (∫ u in (0 : ℝ)..τ, g u) + ∫ u in τ..(τ + T), g u :=
        (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 τ) (hg_int τ (τ + T))).symm
    _ = periodicOscillationIntegral T f t τ x + periodicOscillationIntegral T f t T x := by
        rw [hg_per.intervalIntegral_add_eq τ 0, zero_add]; rfl
    _ = periodicOscillationIntegral T f t τ x := by
        rw [periodicOscillationIntegral_period hT hf_int, add_zero]

/-- Sharp uniform norm bound `‖ODE.periodicOscillationIntegral T f t τ x‖ ≤ M * T / 2` for all
`τ : ℝ`, proved via `[0, T]` reduction when `0 < T` and `‖f t u x‖ ≤ M` on `[0, T]`. -/
theorem norm_periodicOscillationIntegral_le [CompleteSpace E] {T M : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ → E → E} {t τ : ℝ} {x : E} (hf_per : Function.Periodic (fun u ↦ f t u x) T)
    (hf_int : IntervalIntegrable (fun u ↦ f t u x) volume 0 T)
    (hbound : ∀ u ∈ Icc 0 T, ‖f t u x‖ ≤ M) :
    ‖periodicOscillationIntegral T f t τ x‖ ≤ M * T / 2 := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hT.le⟩)
  let σ := Int.fract (τ / T) * T
  have hσ : σ ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T τ hT)
  rw [periodic_eval_fract (periodic_periodicOscillationIntegral hT.ne' hf_per hf_int) hT.ne' τ]
  have h0σ : IntervalIntegrable (fun u ↦ f t u x) volume 0 σ := hf_int.mono_set
    (by rw [uIcc_of_le hT.le, uIcc_of_le hσ.1]; exact Icc_subset_Icc_right hσ.2)
  have hσT : IntervalIntegrable (fun u ↦ f t u x) volume σ T := hf_int.mono_set
    (by rw [uIcc_of_le hT.le, uIcc_of_le hσ.2]; exact Icc_subset_Icc_left hσ.1)
  have hrew : periodicOscillationIntegral T f t σ x =
      (1 - σ * T⁻¹) • (∫ u in (0 : ℝ)..σ, f t u x) - (σ * T⁻¹) • (∫ u in σ..T, f t u x) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals h0σ hσT).symm
    rw [periodicOscillationIntegral_apply,
      intervalIntegral.integral_sub h0σ intervalIntegrable_const, intervalIntegral.integral_const,
      periodTimeAverage_apply, sub_zero, smul_smul, hsplit, smul_add, sub_smul, one_smul]; abel
  have h1_nn : 0 ≤ 1 - σ * T⁻¹ :=
    sub_nonneg.mpr (by rw [← div_eq_mul_inv, div_le_one hT]; exact hσ.2)
  have h2_nn : 0 ≤ σ * T⁻¹ := mul_nonneg hσ.1 (inv_nonneg.mpr hT.le)
  have hb1 : ‖∫ u in (0 : ℝ)..σ, f t u x‖ ≤ M * σ := by
    simpa only [sub_zero, abs_of_nonneg hσ.1] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ)
        (f := fun u ↦ f t u x) (C := M) fun u hu ↦
          hbound u (by rw [uIoc_of_le hσ.1] at hu; exact ⟨hu.1.le, hu.2.trans hσ.2⟩)
  have hb2 : ‖∫ u in σ..T, f t u x‖ ≤ M * (T - σ) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hσ.2)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := T)
        (f := fun u ↦ f t u x) (C := M) fun u hu ↦
          hbound u (by rw [uIoc_of_le hσ.2] at hu; exact ⟨hσ.1.trans hu.1.le, hu.2⟩)
  calc ‖periodicOscillationIntegral T f t σ x‖
    _ ≤ (1 - σ * T⁻¹) * (M * σ) + (σ * T⁻¹) * (M * (T - σ)) := by
        rw [hrew]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg h1_nn]; exact mul_le_mul_of_nonneg_left hb1 h1_nn
        · rw [norm_smul, Real.norm_of_nonneg h2_nn]; exact mul_le_mul_of_nonneg_left hb2 h2_nn
    _ = (2 * M * σ * (T - σ)) / T := by field_simp; ring
    _ ≤ M * T / 2 := by rw [div_le_div_iff₀ hT two_pos]; nlinarith [sq_nonneg (T - 2 * σ), hM_nn]

/-- Joint continuity of `(t, τ, x) ↦ ODE.periodicOscillationIntegral T f t τ x` on
`I ×ˢ univ ×ˢ Ω` when `0 ≤ T` and `f` is jointly continuous on `I ×ˢ univ ×ˢ Ω`. -/
theorem continuousOn_periodicOscillationIntegral {T : ℝ} {f : ℝ → ℝ → E → E}
    {I : Set ℝ} {Ω : Set E} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ ×ˢ Ω)) :
    ContinuousOn (fun q : ℝ × ℝ × E ↦ periodicOscillationIntegral T f q.1 q.2.1 q.2.2)
      (I ×ˢ univ ×ˢ Ω) := by
  rintro ⟨t₀, τ₀, x₀⟩ ⟨ht₀, _, hx₀⟩; rw [Metric.continuousWithinAt_iff]; intro η hη
  let A := min 0 τ₀ - 1; let B := max 0 τ₀ + 1; let r₀ := |τ₀| + 1
  have hAB : A ≤ B := by linarith [(min_le_left (0 : ℝ) τ₀).trans (le_max_left 0 τ₀)]
  have hr₀ : 0 < r₀ := by positivity
  have hε' : 0 < η / (4 * r₀) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_dist_lt_of_continuousOn_Icc hAB hε' ht₀ hx₀
    (hf_cont.mono (prod_mono_right (prod_mono_left (subset_univ _))))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousOn_periodTimeAverage hT (hf_cont.mono (prod_mono_right (prod_mono_left
      (subset_univ _))))) (t₀, x₀) ⟨ht₀, hx₀⟩) (η / (4 * r₀)) hε'
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    (hf_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun u _ ↦ ⟨ht₀, mem_univ u, hx₀⟩)
  let M_b := max M₀ 0 + ‖periodTimeAverage T f t₀ x₀‖ + η / (2 * r₀) + 1
  have hMb : 0 < M_b := by positivity
  refine ⟨min (min δ₁ δ₂) (min 1 (η / (2 * M_b))),
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min zero_lt_one (div_pos hη (by positivity))), ?_⟩
  rintro ⟨t, τ, x⟩ ⟨ht, _, hx⟩ hdist; rw [Prod.dist_eq, Prod.dist_eq] at hdist
  have htx : dist (t, x) (t₀, x₀) < min δ₁ δ₂ := by
    rw [Prod.dist_eq]
    exact (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (hdist.trans_le (min_le_left _ _))
  have hτ_dist : |τ - τ₀| < min 1 (η / (2 * M_b)) := by
    rw [← Real.dist_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h0_mem : (0 : ℝ) ∈ Icc A B :=
    ⟨by linarith [min_le_left (0 : ℝ) τ₀], by linarith [le_max_left (0 : ℝ) τ₀]⟩
  have hτ₀_mem : τ₀ ∈ Icc A B :=
    ⟨by linarith [min_le_right (0 : ℝ) τ₀], by linarith [le_max_right (0 : ℝ) τ₀]⟩
  have hτ_mem : τ ∈ Icc A B := by
    have := abs_lt.mp (hτ_dist.trans_le (min_le_left _ _))
    exact ⟨by linarith [min_le_right (0 : ℝ) τ₀], by linarith [le_max_right (0 : ℝ) τ₀]⟩
  let g : ℝ → E := fun u ↦ f t u x - periodTimeAverage T f t x
  let g₀ : ℝ → E := fun u ↦ f t₀ u x₀ - periodTimeAverage T f t₀ x₀
  have hint : ∀ r ∈ I, ∀ z ∈ Ω, ∀ a₁ a₂, IntervalIntegrable
      (fun u ↦ f r u z - periodTimeAverage T f r z) volume a₁ a₂ := fun r hr z hz _ _ ↦
    (intervalIntegrable_field hf_cont hr hz (subset_univ _)).sub intervalIntegrable_const
  have hg_diff : ∀ u ∈ Icc A B, ‖g u - g₀ u‖ ≤ η / (2 * r₀) := fun u hu ↦ by
    have havg : ‖periodTimeAverage T f t x - periodTimeAverage T f t₀ x₀‖ ≤ η / (4 * r₀) := by
      have := (hδ₂ (x := (t, x)) ⟨ht, hx⟩ (htx.trans_le (min_le_right _ _))).le
      rwa [dist_eq_norm] at this
    rw [show g u - g₀ u = (f t u x - f t₀ u x₀) -
        (periodTimeAverage T f t x - periodTimeAverage T f t₀ x₀) by dsimp [g, g₀]; abel]
    exact ((norm_sub_le _ _).trans (add_le_add
      (hδ₁ t ht x hx (htx.trans_le (min_le_left _ _)) u hu) havg)).trans_eq (by field_simp; ring)
  have h1 : ‖∫ u in (0 : ℝ)..τ₀, (g u - g₀ u)‖ ≤ η / 2 := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ₀)
      (f := fun u ↦ g u - g₀ u) (C := η / (2 * r₀)) fun u hu ↦
        hg_diff u (uIcc_subset_Icc h0_mem hτ₀_mem (uIoc_subset_uIcc hu))
    rw [sub_zero] at hi
    calc _ ≤ η / (2 * r₀) * |τ₀| := hi
      _ ≤ η / (2 * r₀) * r₀ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 := by field_simp
  have h2 : ‖∫ u in τ₀..τ, g u‖ < η / 2 := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ₀) (b := τ) (f := g)
      (C := M_b) fun u hu ↦ by
        have hmem := uIcc_subset_Icc hτ₀_mem hτ_mem (uIoc_subset_uIcc hu)
        have h0 : ‖g₀ u‖ ≤ max M₀ 0 + ‖periodTimeAverage T f t₀ x₀‖ :=
          (norm_sub_le _ _).trans (add_le_add ((hM₀ u hmem).trans (le_max_left _ _)) le_rfl)
        calc ‖g u‖ ≤ ‖g₀ u‖ + ‖g u - g₀ u‖ := norm_le_insert' (g u) (g₀ u)
          _ ≤ M_b := by linarith [hg_diff u hmem]
    calc _ ≤ M_b * |τ - τ₀| := hi
      _ < M_b * (η / (2 * M_b)) := mul_lt_mul_of_pos_left (hτ_dist.trans_le (min_le_right _ _)) hMb
      _ = η / 2 := by field_simp
  rw [dist_eq_norm, periodicOscillationIntegral_apply, periodicOscillationIntegral_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hint t ht x hx 0 τ₀) (hint t ht x hx τ₀ τ),
    add_sub_right_comm, ← intervalIntegral.integral_sub (hint t ht x hx 0 τ₀)
      (hint t₀ ht₀ x₀ hx₀ 0 τ₀)]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma periodic_fderiv_eval {f : ℝ → ℝ → E → E} {I : Set ℝ} {Ω : Set E} {T : ℝ}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hf_per : ∀ t ∈ I, ∀ z ∈ Ω, Function.Periodic (fun u ↦ f t u z) T)
    {s : ℝ} (hs : s ∈ I) {z : E} (hz : z ∈ Ω) (v : ℝ × E) :
    Function.Periodic (fun u ↦ fderiv ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (s, z) v) T := fun u ↦ by
  have hev : (fun p : ℝ × E ↦ f p.1 (u + T) p.2) =ᶠ[𝓝 (s, z)] (fun p : ℝ × E ↦ f p.1 u p.2) :=
    Filter.eventually_of_mem ((hI.prod hΩ).mem_nhds ⟨hs, hz⟩) fun p hp ↦ hf_per p.1 hp.1 p.2 hp.2 u
  simp only [hev.fderiv_eq]

private lemma periodic_centered_diff_le {T η : ℝ} (hT : 0 < T)
    {g₁ g₂ : ℝ → E} (hg₁_per : Function.Periodic g₁ T) (hg₂_per : Function.Periodic g₂ T)
    (hg₁_int : IntervalIntegrable g₁ volume 0 T) (hg₂_int : IntervalIntegrable g₂ volume 0 T)
    (hle : ∀ u ∈ Icc 0 T, ‖g₁ u - g₂ u‖ ≤ η) (u : ℝ) :
    ‖(g₁ u - T⁻¹ • ∫ v in (0 : ℝ)..T, g₁ v) - (g₂ u - T⁻¹ • ∫ v in (0 : ℝ)..T, g₂ v)‖ ≤ 2 * η := by
  have hunif : ∀ v : ℝ, ‖g₁ v - g₂ v‖ ≤ η := fun v ↦ by
    have hshift := periodic_eval_fract (hg₁_per.sub hg₂_per) hT.ne' v
    simp only [Pi.sub_apply] at hshift; rw [hshift]
    exact hle _ (mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T v hT))
  have havg : ‖(T⁻¹ • ∫ v in (0 : ℝ)..T, g₁ v) - (T⁻¹ • ∫ v in (0 : ℝ)..T, g₂ v)‖ ≤ η := by
    rw [← smul_sub, ← intervalIntegral.integral_sub hg₁_int hg₂_int]
    exact norm_inv_smul_integral_le hT fun v _ ↦ hunif v
  rw [show (g₁ u - T⁻¹ • ∫ v in (0 : ℝ)..T, g₁ v) - (g₂ u - T⁻¹ • ∫ v in (0 : ℝ)..T, g₂ v) =
      (g₁ u - g₂ u) - ((T⁻¹ • ∫ v in (0 : ℝ)..T, g₁ v) - (T⁻¹ • ∫ v in (0 : ℝ)..T, g₂ v)) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hunif u, havg])

/-- Differentiation of `s ↦ ODE.periodicOscillationIntegral T f s (s / ε) (y s)` at an
interior point `s₀ ∈ I` along a differentiable trajectory `y` inside an open set `Ω`. -/
theorem hasDerivAt_periodicOscillationIntegral [CompleteSpace E]
    {T ε : ℝ} {f : ℝ → ℝ → E → E} {I : Set ℝ} {Ω : Set E} {y : ℝ → E} {s₀ : ℝ} {y' : E}
    (hT : 0 < T) (hε : 0 < ε) (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hf_per : ∀ t ∈ I, ∀ x ∈ Ω, Function.Periodic (fun u ↦ f t u x) T)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (I ×ˢ univ ×ˢ Ω))
    (hf_diff : ∀ u ∈ Icc 0 T, ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (t, x))
    (hf'_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦
      fderiv ℝ (fun p : ℝ × E ↦ f p.1 q.2.1 p.2) (q.1, q.2.2)) (I ×ˢ Icc 0 T ×ˢ Ω))
    (hs₀ : s₀ ∈ I) (hy₀ : y s₀ ∈ Ω) (hy_deriv : HasDerivAt y y' s₀) :
    HasDerivAt (fun s ↦ periodicOscillationIntegral T f s (s / ε) (y s))
      (ε⁻¹ • (f s₀ (s₀ / ε) (y s₀) - periodTimeAverage T f s₀ (y s₀)) +
        periodicOscillationIntegral T (fun _ u _ ↦
          fderiv ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (s₀, y s₀) (1, y')) 0 (s₀ / ε) 0) s₀ := by
  have hmem : ∀ᶠ s in 𝓝 s₀, s ∈ I ∧ y s ∈ Ω :=
    Filter.inter_mem (hI.mem_nhds hs₀) (hy_deriv.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hy₀))
  let k : ℤ := ⌊(s₀ / ε) / T⌋; let σ₀ := Int.fract ((s₀ / ε) / T) * T
  let b : ℝ → ℝ := fun s ↦ s / ε - k • T
  have hσ₀_mem : σ₀ ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T (s₀ / ε) hT)
  have hσ₀_eq : σ₀ = s₀ / ε - ↑k * T := by
    have := (Int.fract_div_mul_self_add_zsmul_eq T (s₀ / ε) hT.ne').symm
    rw [zsmul_eq_mul] at this; linarith
  have hb_eq : b s₀ = σ₀ := by dsimp [b]; rw [zsmul_eq_mul, hσ₀_eq]
  have hb_deriv : HasDerivAt b ε⁻¹ s₀ := by
    simpa only [one_div] using ((hasDerivAt_id' s₀).div_const ε).sub_const (k • T)
  let G : ℝ → ℝ → E := fun s u ↦ f s u (y s) - periodTimeAverage T f s (y s)
  have hG_cont : ∀ s, s ∈ I ∧ y s ∈ Ω → Continuous (G s) := fun s hs ↦ continuousOn_univ.mp <|
    (hf_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun u _ ↦ ⟨hs.1, mem_univ u, hs.2⟩).sub continuousOn_const
  have hint_s : ∀ s, s ∈ I ∧ y s ∈ Ω → ∀ a₁ a₂ : ℝ, IntervalIntegrable (G s) volume a₁ a₂ :=
    fun s hs a₁ a₂ ↦ (hG_cont s hs).intervalIntegrable a₁ a₂
  let F : (ℝ × E) → ℝ → E := fun p u ↦ f p.1 u p.2
  have hF_deriv : ∀ c ∈ Icc 0 T, HasFDerivAt (fun p : ℝ × E ↦ ∫ u in (0 : ℝ)..c, F p u)
      (∫ u in (0 : ℝ)..c, fderiv ℝ (fun p : ℝ × E ↦ F p u) (s₀, y s₀)) (s₀, y s₀) := fun c hc ↦ by
    have hsub : [[(0 : ℝ), c]] ⊆ Icc 0 T := by rw [uIcc_of_le hc.1]; exact Icc_subset_Icc_right hc.2
    exact intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      ((hI.prod hΩ).mem_nhds ⟨hs₀, hy₀⟩)
      (hf_cont.comp (continuousOn_fst.fst.prodMk (continuousOn_snd.prodMk continuousOn_fst.snd))
        fun q hq ↦ ⟨hq.1.1, mem_univ _, hq.1.2⟩)
      (fun u hu p hp ↦ (hf_diff u (hsub hu) p.1 hp.1 p.2 hp.2).differentiableWithinAt)
      (hf'_cont.comp (continuousOn_fst.fst.prodMk (continuousOn_snd.prodMk continuousOn_fst.snd))
        fun q hq ↦ ⟨hq.1.1, hsub hq.2, hq.1.2⟩)
  let L : ℝ → (ℝ × E) →L[ℝ] E := fun u ↦ fderiv ℝ (fun p : ℝ × E ↦ F p u) (s₀, y s₀)
  have hL_cont : ContinuousOn L (Icc 0 T) := hf'_cont.comp
    (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)) fun u hu ↦
      ⟨hs₀, hu, hy₀⟩
  have hterm1 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..σ₀, G s u)
      (periodicOscillationIntegral T (fun _ u _ ↦ L u (1, y')) 0 (s₀ / ε) 0) s₀ := by
    have hpy : HasFDerivAt (fun r : ℝ ↦ (r, y r))
        ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ y')) s₀ :=
      (hasFDerivAt_id s₀).prodMk hy_deriv.hasFDerivAt
    have hd (c : ℝ) (hc : c ∈ Icc 0 T) : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..c, f s u (y s))
        (∫ u in (0 : ℝ)..c, L u (1, y')) s₀ := by
      rw [← ContinuousLinearMap.intervalIntegral_apply
        ((hL_cont.mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc hc.1)]
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hF_deriv c hc).comp s₀ hpy).hasDerivAt
    have heq_fn : (fun s ↦ ∫ u in (0 : ℝ)..σ₀, G s u) =ᶠ[𝓝 s₀] (fun s ↦
        (∫ u in (0 : ℝ)..σ₀, f s u (y s)) - σ₀ • (T⁻¹ • ∫ u in (0 : ℝ)..T, f s u (y s))) := by
      filter_upwards [hmem] with s hs
      rw [intervalIntegral.integral_sub (intervalIntegrable_field hf_cont hs.1 hs.2 (subset_univ _))
          intervalIntegrable_const, intervalIntegral.integral_const, periodTimeAverage_apply,
        sub_zero]
    have hL_int : IntervalIntegrable (fun u ↦ L u (1, y')) volume 0 T :=
      (hL_cont.clm_apply (continuousOn_const (c := ((1 : ℝ), y')))).intervalIntegrable_of_Icc hT.le
    have heq_deriv : ((∫ u in (0 : ℝ)..σ₀, L u (1, y')) -
        σ₀ • (T⁻¹ • ∫ u in (0 : ℝ)..T, L u (1, y'))) =
        periodicOscillationIntegral T (fun _ u _ ↦ L u (1, y')) 0 (s₀ / ε) 0 := by
      rw [periodic_eval_fract (periodic_periodicOscillationIntegral (f := fun _ u _ ↦ L u (1, y'))
        (t := 0) (x := 0) hT.ne' (periodic_fderiv_eval hI hΩ hf_per hs₀ hy₀ (1, y')) hL_int)
        hT.ne' (s₀ / ε), periodicOscillationIntegral_apply, intervalIntegral.integral_sub
        (hL_int.mono_set (by rw [uIcc_of_le hT.le, uIcc_of_le hσ₀_mem.1]
                             exact Icc_subset_Icc_right hσ₀_mem.2)) intervalIntegrable_const,
        intervalIntegral.integral_const, periodTimeAverage_apply, sub_zero]
    exact (((hd σ₀ hσ₀_mem).sub (((hd T ⟨hT.le, le_rfl⟩).const_smul T⁻¹).const_smul
      σ₀)).congr_of_eventuallyEq heq_fn).congr_deriv heq_deriv
  have hterm2 : HasDerivAt (fun s ↦ ∫ u in σ₀..b s, G s₀ u)
      (ε⁻¹ • (f s₀ (s₀ / ε) (y s₀) - periodTimeAverage T f s₀ (y s₀))) s₀ := by
    have hG₀_per : G s₀ σ₀ = f s₀ (s₀ / ε) (y s₀) - periodTimeAverage T f s₀ (y s₀) := by
      simp only [G]; rw [periodic_eval_fract (hf_per s₀ hs₀ (y s₀) hy₀) hT.ne' (s₀ / ε)]
    simpa only [Function.comp_def, hb_eq, hG₀_per] using
      ((hG_cont s₀ ⟨hs₀, hy₀⟩).integral_hasStrictDerivAt σ₀ (b s₀)).hasDerivAt.scomp s₀ hb_deriv
  have hterm3 : HasDerivAt (fun s ↦ ∫ u in σ₀..b s, (G s u - G s₀ u)) 0 s₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_dist_lt_of_continuousOn_Icc hT.le
      (div_pos (mul_pos hc hε) two_pos) hs₀ hy₀
      (hf_cont.mono (prod_mono_right (prod_mono_left (subset_univ _))))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
      hy_deriv.continuousAt.continuousWithinAt δ₁ hδ₁_pos
    filter_upwards [hmem, Metric.ball_mem_nhds s₀ (lt_min hδ₁_pos hδ₂_pos)] with s hs hball
    have hdist := mem_ball.mp hball
    have hpd : dist (s, y s) (s₀, y s₀) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt (hdist.trans_le (min_le_left _ _))
        (hδ₂ (mem_univ _) (hdist.trans_le (min_le_right _ _)))
    have hG_diff : ∀ u : ℝ, ‖G s u - G s₀ u‖ ≤ c * ε := fun u ↦
      (periodic_centered_diff_le hT (hf_per s hs.1 (y s) hs.2) (hf_per s₀ hs₀ (y s₀) hy₀)
        (intervalIntegrable_field hf_cont hs.1 hs.2 (subset_univ _))
        (intervalIntegrable_field hf_cont hs₀ hy₀ (subset_univ _))
        (fun v hv ↦ hδ₁ s hs.1 (y s) hs.2 hpd v hv) u).trans_eq (by ring)
    have hb_eq_sub : b s - σ₀ = (s - s₀) / ε := by dsimp [b]; rw [zsmul_eq_mul, hσ₀_eq]; ring
    simp only [hb_eq, sub_self, intervalIntegral.integral_same, sub_zero, smul_zero]
    calc ‖∫ u in σ₀..b s, (G s u - G s₀ u)‖
      _ ≤ c * ε * |b s - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hG_diff u
      _ = c * ‖s - s₀‖ := by rw [hb_eq_sub, abs_div, abs_of_pos hε, Real.norm_eq_abs]; field_simp
  have hev_eq : (fun s ↦ periodicOscillationIntegral T f s (s / ε) (y s)) =ᶠ[𝓝 s₀]
      (fun s ↦ ((∫ u in σ₀..b s, G s₀ u) + ∫ u in (0 : ℝ)..σ₀, G s u) +
        ∫ u in σ₀..b s, (G s u - G s₀ u)) := by
    filter_upwards [hmem] with s hs
    have hrew := ((periodic_periodicOscillationIntegral hT.ne' (hf_per s hs.1 (y s) hs.2)
      (intervalIntegrable_field hf_cont hs.1 hs.2 (subset_univ _))).sub_zsmul_eq k
        (x := s / ε)).symm
    have hadj :=
      intervalIntegral.integral_add_adjacent_intervals (hint_s s hs 0 σ₀) (hint_s s hs σ₀ (b s))
    have hadd : (∫ u in σ₀..b s, G s₀ u) + ∫ u in σ₀..b s, (G s u - G s₀ u) =
        ∫ u in σ₀..b s, G s u := by
      rw [← intervalIntegral.integral_add (hint_s s₀ ⟨hs₀, hy₀⟩ σ₀ (b s))
        ((hint_s s hs σ₀ (b s)).sub (hint_s s₀ ⟨hs₀, hy₀⟩ σ₀ (b s)))]
      exact intervalIntegral.integral_congr fun u _ ↦ by abel
    rw [hrew, periodicOscillationIntegral_apply]
    change ∫ u in (0 : ℝ)..b s, G s u = _; rw [← hadj, ← hadd]; abel
  simpa only [add_zero] using ((hterm2.add hterm1).add hterm3).congr_of_eventuallyEq hev_eq

end PeriodicOscillationIntegral

section PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Finite-time periodic averaging theorem** on `[a, b]` inside an open set `Ω ⊆ E`:
for `0 < T`, `0 < ε`, `0 ≤ L`, and a `T`-periodic `C¹` vector field `f : ℝ → ℝ → E → E` that is
`L`-Lipschitz in space on `Ω`, any solution `x` of `x'(s) = f s (s / ε) (x s)` and solution `y`
of the averaged ODE `y'(s) = ODE.periodTimeAverage T f s (y s)` satisfy
`‖x t - y t‖ ≤ gronwallBound (δ₀ + ε * M₀) L (ε * (L * M₀ + M₁)) |t - t₀| + ε * M₀`, where
`M₀ = M_f * T / 2` and `M₁ = (M_t + L * M_f) * T / 2`. -/
theorem norm_sub_le_of_periodicAveraging
    {f : ℝ → ℝ → E → E} {Ω : Set E} {x y : ℝ → E} {a b t₀ T ε L M_f M_t δ₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hT : 0 < T) (hε : 0 < ε) (hL : 0 ≤ L) (hΩ : IsOpen Ω)
    (hf_per : ∀ t ∈ Icc a b, ∀ z ∈ Ω, Function.Periodic (fun u ↦ f t u z) T)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (Icc a b ×ˢ univ ×ˢ Ω))
    (hf_diff : ∀ u ∈ Icc 0 T, ∀ t ∈ Ioo a b, ∀ z ∈ Ω,
      DifferentiableAt ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (t, z))
    (hf'_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦
      fderiv ℝ (fun p : ℝ × E ↦ f p.1 q.2.1 p.2) (q.1, q.2.2)) (Ioo a b ×ˢ Icc 0 T ×ˢ Ω))
    (hf_lip : ∀ t ∈ Ioo a b, ∀ u ∈ Icc 0 T, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖f t u z₁ - f t u z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : ∀ s ∈ Ioo a b, x s ∈ Ω)
    (hx_sol : ∀ s ∈ Ioo a b, HasDerivAt x (f s (s / ε) (x s)) s)
    (hy_cont : ContinuousOn y (Icc a b)) (hy_mem : ∀ s ∈ Icc a b, y s ∈ Ω)
    (hy_sol : ∀ s ∈ Ioo a b, HasDerivAt y (periodTimeAverage T f s (y s)) s)
    (hf_bound : ∀ s ∈ Icc a b, ∀ u ∈ Icc 0 T, ‖f s u (y s)‖ ≤ M_f)
    (hft_bound : ∀ s ∈ Ioo a b, ∀ u ∈ Icc 0 T, ‖deriv (fun r ↦ f r u (y s)) s‖ ≤ M_t)
    (hinit : ‖x t₀ - y t₀‖ ≤ δ₀) : ∀ t ∈ Icc a b, ‖x t - y t‖ ≤
      gronwallBound (δ₀ + ε * (M_f * T / 2)) L
        (ε * (L * (M_f * T / 2) + (M_t + L * M_f) * T / 2)) |t - t₀| + ε * (M_f * T / 2) := by
  refine norm_sub_le_of_oscillatory_antideriv ht₀ hε hL hx_cont hy_cont hx_mem
    (fun s hs ↦ hy_mem s (Ioo_subset_Icc_self hs)) hx_sol hy_sol (fun s hs z₁ hz₁ z₂ hz₂ ↦ ?_)
    ((continuousOn_periodicOscillationIntegral hT.le hf_cont).comp
      (continuousOn_id.prodMk ((continuousOn_id.div_const ε).prodMk hy_cont))
      fun s hs ↦ ⟨hs, mem_univ _, hy_mem s hs⟩)
    (fun s hs ↦ hasDerivAt_periodicOscillationIntegral hT hε isOpen_Ioo hΩ
      (fun t ht z hz ↦ hf_per t (Ioo_subset_Icc_self ht) z hz)
      (hf_cont.mono (prod_mono_left Ioo_subset_Icc_self)) hf_diff hf'_cont hs
      (hy_mem s (Ioo_subset_Icc_self hs)) (hy_sol s hs))
    (fun s hs ↦ norm_periodicOscillationIntegral_le hT (hf_per s hs (y s) (hy_mem s hs))
      (intervalIntegrable_field hf_cont hs (hy_mem s hs) (subset_univ _)) (hf_bound s hs))
    (fun s hs ↦ ?_) hinit
  · rw [periodic_eval_fract (hf_per s (Ioo_subset_Icc_self hs) z₁ hz₁) hT.ne',
      periodic_eval_fract (hf_per s (Ioo_subset_Icc_self hs) z₂ hz₂) hT.ne']
    exact hf_lip s hs _ (mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T (s / ε) hT)) z₁ hz₁ z₂ hz₂
  · have hs_Icc := Ioo_subset_Icc_self hs
    let L_op : ℝ → (ℝ × E) →L[ℝ] E := fun u ↦ fderiv ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (s, y s)
    let v := periodTimeAverage T f s (y s)
    have hv_norm : ‖v‖ ≤ M_f := norm_periodTimeAverage_le hT (hf_bound s hs_Icc)
    have hL_cont : ContinuousOn L_op (Icc 0 T) := hf'_cont.comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun u hu ↦ ⟨hs, hu, hy_mem s hs_Icc⟩
    refine norm_periodicOscillationIntegral_le hT (periodic_fderiv_eval isOpen_Ioo hΩ
      (fun t ht z hz ↦ hf_per t (Ioo_subset_Icc_self ht) z hz) hs (hy_mem s hs_Icc) (1, v))
      ((hL_cont.clm_apply (continuousOn_const (c := ((1 : ℝ), v)))).intervalIntegrable_of_Icc hT.le)
      fun u hu ↦ ?_
    have hdiff_p := hf_diff u hu s hs (y s) (hy_mem s hs_Icc)
    have h1_deriv : HasDerivAt (fun r ↦ f r u (y s)) (L_op u ((1 : ℝ), 0)) s := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
        (hdiff_p.hasFDerivAt.comp s
          ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (y s) s))).hasDerivAt
    have h2_norm : ‖L_op u (0, v)‖ ≤ L * M_f := by
      have hcomp : HasFDerivAt (fun z ↦ f s u z)
          ((L_op u).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E))) (y s) := by
        simpa only [Function.comp_def] using
          hdiff_p.hasFDerivAt.comp (y s) ((hasFDerivAt_const s (y s)).prodMk (hasFDerivAt_id (y s)))
      have hfx : ‖fderiv ℝ (fun z ↦ f s u z) (y s)‖ ≤ L := norm_fderiv_le_of_lip' ℝ hL
        (Filter.eventually_of_mem (hΩ.mem_nhds (hy_mem s hs_Icc))
          fun z hz ↦ hf_lip s hs u hu z hz (y s) (hy_mem s hs_Icc))
      rw [show L_op u (0, v) = fderiv ℝ (fun z ↦ f s u z) (y s) v by rw [hcomp.fderiv]; rfl]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hfx hv_norm (norm_nonneg _) hL)
    change ‖L_op u ((1 : ℝ), v)‖ ≤ M_t + L * M_f
    rw [show L_op u ((1 : ℝ), v) = L_op u ((1 : ℝ), 0) + L_op u (0, v) by rw [← map_add]; simp,
      ← h1_deriv.deriv]
    exact (norm_add_le _ _).trans (add_le_add (hft_bound s hs u hu) h2_norm)

/-- Uniform `O(ε)` convergence corollary of `ODE.norm_sub_le_of_periodicAveraging` when initial
states match (`x ε t₀ = y t₀`). -/
theorem exists_pos_forall_lt_norm_sub_lt_of_periodicAveraging
    {f : ℝ → ℝ → E → E} {Ω : Set E} {x : ℝ → ℝ → E} {y : ℝ → E} {a b t₀ T ε₁ L M_f M_t η : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hT : 0 < T) (hε₁ : 0 < ε₁) (hL : 0 ≤ L) (hη : 0 < η) (hΩ : IsOpen Ω)
    (hf_per : ∀ t ∈ Icc a b, ∀ z ∈ Ω, Function.Periodic (fun u ↦ f t u z) T)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (Icc a b ×ˢ univ ×ˢ Ω))
    (hf_diff : ∀ u ∈ Icc 0 T, ∀ t ∈ Ioo a b, ∀ z ∈ Ω,
      DifferentiableAt ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (t, z))
    (hf'_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦
      fderiv ℝ (fun p : ℝ × E ↦ f p.1 q.2.1 p.2) (q.1, q.2.2)) (Ioo a b ×ˢ Icc 0 T ×ˢ Ω))
    (hf_lip : ∀ t ∈ Ioo a b, ∀ u ∈ Icc 0 T, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω,
      ‖f t u z₁ - f t u z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hx_cont : ∀ ε ∈ Ioo 0 ε₁, ContinuousOn (x ε) (Icc a b))
    (hx_mem : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, x ε s ∈ Ω)
    (hx_sol : ∀ ε ∈ Ioo 0 ε₁, ∀ s ∈ Ioo a b, HasDerivAt (x ε) (f s (s / ε) (x ε s)) s)
    (hx_init : ∀ ε ∈ Ioo 0 ε₁, x ε t₀ = y t₀) (hy_cont : ContinuousOn y (Icc a b))
    (hy_mem : ∀ s ∈ Icc a b, y s ∈ Ω)
    (hy_sol : ∀ s ∈ Ioo a b, HasDerivAt y (periodTimeAverage T f s (y s)) s)
    (hf_bound : ∀ s ∈ Icc a b, ∀ u ∈ Icc 0 T, ‖f s u (y s)‖ ≤ M_f)
    (hft_bound : ∀ s ∈ Ioo a b, ∀ u ∈ Icc 0 T, ‖deriv (fun r ↦ f r u (y s)) s‖ ≤ M_t) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, ‖x ε t - y t‖ < η := by
  have hM₀_nn : 0 ≤ M_f * T / 2 := by
    have := (norm_nonneg _).trans (hf_bound t₀ ht₀ 0 ⟨le_rfl, hT.le⟩); positivity
  obtain ⟨ε₀, hε₀, hε₀_le, hlt⟩ := exists_pos_gronwall_scale_lt ht₀ hε₁ hL hη
    (M₀ := M_f * T / 2) (M₁ := (M_t + L * M_f) * T / 2)
  refine ⟨ε₀, hε₀, fun ε hε t ht ↦ ?_⟩; have hm : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le hε₀_le⟩
  refine (norm_sub_le_of_periodicAveraging ht₀ hT hε.1 hL hΩ hf_per hf_cont hf_diff hf'_cont
    hf_lip (hx_cont ε hm) (hx_mem ε hm) (hx_sol ε hm) hy_cont hy_mem hy_sol hf_bound hft_bound
    (δ₀ := 0) (by simp [hx_init ε hm]) t ht).trans_lt (lt_of_le_of_lt ?_ (hlt ε hε t ht))
  rw [max_eq_left hM₀_nn]
  exact add_le_add (gronwallBound_le_of_le le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_max_left _ 0)) hε.1.le) hL (abs_nonneg _)) le_rfl

/-- Finite-time periodic averaging bound for the canonical Picard flows `ODE.nonautFlow` of the
oscillatory field `(s, z) ↦ f s (s / ε) z` and the averaged field `ODE.periodTimeAverage T f`
on `[a, b]` inside `E`. -/
theorem norm_nonautFlow_sub_le_of_periodicAveraging
    {f : ℝ → ℝ → E → E} {a b t₀ T ε L M_f M_t : ℝ} {x₀ y₀ : E}
    (ht₀ : t₀ ∈ Icc a b) (hT : 0 < T) (hε : 0 < ε) (hL : 0 ≤ L)
    (hf_per : ∀ t ∈ Icc a b, ∀ z, Function.Periodic (fun u ↦ f t u z) T)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦ f q.1 q.2.1 q.2.2) (Icc a b ×ˢ univ ×ˢ univ))
    (hf_diff : ∀ u ∈ Icc 0 T, ∀ t ∈ Ioo a b, ∀ z,
      DifferentiableAt ℝ (fun p : ℝ × E ↦ f p.1 u p.2) (t, z))
    (hf'_cont : ContinuousOn (fun q : ℝ × ℝ × E ↦
      fderiv ℝ (fun p : ℝ × E ↦ f p.1 q.2.1 p.2) (q.1, q.2.2)) (Ioo a b ×ˢ Icc 0 T ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc a b, ∀ u ∈ Icc 0 T, ∀ z₁ z₂, ‖f t u z₁ - f t u z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hf_bound : ∀ s ∈ Icc a b, ∀ u ∈ Icc 0 T,
      ‖f s u (nonautFlow (periodTimeAverage T f) a b t₀ y₀ s)‖ ≤ M_f)
    (hft_bound : ∀ s ∈ Ioo a b, ∀ u ∈ Icc 0 T,
      ‖deriv (fun r ↦ f r u (nonautFlow (periodTimeAverage T f) a b t₀ y₀ s)) s‖ ≤ M_t) :
    ∀ t ∈ Icc a b, ‖nonautFlow (fun s z ↦ f s (s / ε) z) a b t₀ x₀ t -
        nonautFlow (periodTimeAverage T f) a b t₀ y₀ t‖ ≤
      gronwallBound (‖x₀ - y₀‖ + ε * (M_f * T / 2)) L
        (ε * (L * (M_f * T / 2) + (M_t + L * M_f) * T / 2)) |t - t₀| + ε * (M_f * T / 2) := by
  have havg_cont := continuousOn_periodTimeAverage hT.le
    (hf_cont.mono (prod_mono_right (prod_mono_left (subset_univ _))))
  have havg_lip : ∀ t ∈ Icc a b, ∀ z₁ z₂,
      ‖periodTimeAverage T f t z₁ - periodTimeAverage T f t z₂‖ ≤ L * ‖z₁ - z₂‖ :=
    fun t ht z₁ z₂ ↦ norm_periodTimeAverage_sub_le hT
      (intervalIntegrable_field hf_cont ht (mem_univ _) (subset_univ _))
      (intervalIntegrable_field hf_cont ht (mem_univ _) (subset_univ _))
      (fun u hu ↦ hf_lip t ht u hu z₁ z₂)
  have hfε_cont : ContinuousOn (uncurry fun s z ↦ f s (s / ε) z) (Icc a b ×ˢ univ) :=
    hf_cont.comp (continuousOn_fst.prodMk ((continuousOn_fst.div_const ε).prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _, mem_univ _⟩
  have hfε_lip : ∀ t ∈ Icc a b, ∀ z₁ z₂, ‖f t (t / ε) z₁ - f t (t / ε) z₂‖ ≤ L * ‖z₁ - z₂‖ :=
    fun t ht z₁ z₂ ↦ by
      rw [periodic_eval_fract (hf_per t ht z₁) hT.ne', periodic_eval_fract (hf_per t ht z₂) hT.ne']
      exact hf_lip t ht _ (mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T (t / ε) hT)) z₁ z₂
  exact norm_sub_le_of_periodicAveraging ht₀ hT hε hL isOpen_univ (fun t ht z _ ↦ hf_per t ht z)
    hf_cont (fun u hu t ht z _ ↦ hf_diff u hu t ht z) hf'_cont
    (fun t ht u hu z₁ _ z₂ _ ↦ hf_lip t (Ioo_subset_Icc_self ht) u hu z₁ z₂)
    (continuousOn_nonautFlow ht₀ hfε_cont hfε_lip x₀) (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ hasDerivAt_nonautFlow ht₀ hfε_cont hfε_lip x₀ hs)
    (continuousOn_nonautFlow ht₀ havg_cont havg_lip y₀) (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ hasDerivAt_nonautFlow ht₀ havg_cont havg_lip y₀ hs)
    hf_bound hft_bound (by simp [nonautFlow_init _ ht₀])

end PeriodicAveraging

/-! ### 4. Concrete Active and Sharpness Witnesses -/

section Witnesses

/-- Exact `(2 * π)`-period average of `fun _ u x ↦ -x + Real.cos u` is `-x`. -/
theorem periodTimeAverage_neg_add_cos (t z : ℝ) :
    periodTimeAverage (2 * Real.pi) (fun _ u x ↦ -x + Real.cos u) t z = -z := by
  rw [periodTimeAverage_apply, intervalIntegral.integral_add intervalIntegrable_const
    (Real.continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const, integral_cos]
  simp; field_simp

/-- **Active periodic averaging witness on `ℝ`**: the oscillatory flow of
`x'(t) = -x(t) + cos (t / ε)` with `x(0) = 1` stays within `C * ε` of the averaged solution
`y(t) = exp (-t)` uniformly on `[-1, 1]` for all `ε > 0`. -/
theorem exists_const_norm_nonautFlow_sub_le_cos : ∃ C > 0, ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (-1 : ℝ) 1,
    |nonautFlow (fun s x ↦ -x + Real.cos (s / ε)) (-1) 1 0 1 t - Real.exp (-t)| ≤ C * ε := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ u x ↦ -x + Real.cos u
  let M_f := Real.exp 1 + 1; let M₀ := M_f * (2 * Real.pi) / 2
  let C := gronwallBound M₀ 1 (M₀ + M₀) 1 + M₀ + 1
  have hM₀ : 0 ≤ M₀ := by positivity
  have hC : 0 < C := by
    have := gronwallBound_nonneg hM₀ zero_le_one (add_nonneg hM₀ hM₀) zero_le_one; linarith
  have ht₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have havg_f : ∀ t z, periodTimeAverage (2 * Real.pi) f t z = -z := periodTimeAverage_neg_add_cos
  have havg_eq : EqOn (fun t : ℝ ↦ Real.exp (-t))
      (nonautFlow (periodTimeAverage (2 * Real.pi) f) (-1) 1 0 1) (Icc (-1 : ℝ) 1) := by
    refine eq_nonautFlow_of_hasDerivAt ht₀ (K := 1)
      (continuousOn_of_forall_continuousAt fun p _ ↦ by
        change ContinuousAt (fun q : ℝ × ℝ ↦ periodTimeAverage (2 * Real.pi) f q.1 q.2) p
        simp only [havg_f]; fun_prop)
      (fun t _ x y ↦ by simp only [havg_f, neg_sub_neg, Real.norm_eq_abs, abs_sub_comm,
        one_mul, le_refl])
      (Continuous.continuousOn (by fun_prop)) (by simp) fun s _ ↦ ?_
    rw [havg_f]; simpa using (hasDerivAt_id' s).neg.exp
  refine ⟨C, hC, fun ε hε t ht ↦ ?_⟩
  have hbound := norm_nonautFlow_sub_le_of_periodicAveraging ht₀ Real.two_pi_pos hε zero_le_one
    (f := f) (x₀ := (1 : ℝ)) (y₀ := (1 : ℝ)) (M_f := M_f) (M_t := 0)
    (fun _ _ _ u ↦ by simp [f, Real.cos_periodic u]) (Continuous.continuousOn (by fun_prop))
    (fun _ _ _ _ _ ↦ by dsimp [f]; fun_prop) (ContinuousOn.congr continuousOn_const fun q _ ↦
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg.add_const (Real.cos q.2.1)).fderiv)
    (fun _ _ _ _ z₁ z₂ ↦ by simp only [f, add_sub_add_right_eq_sub, neg_sub_neg, Real.norm_eq_abs,
      abs_sub_comm, one_mul, le_refl])
    (fun s hs u _ ↦ by
      rw [← havg_eq hs, Real.norm_eq_abs]
      calc |-Real.exp (-s) + Real.cos u| ≤ |-Real.exp (-s)| + |Real.cos u| := abs_add_le _ _
        _ = Real.exp (-s) + |Real.cos u| := by rw [abs_neg, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp 1 + 1 :=
            add_le_add (Real.exp_le_exp.mpr (by linarith [hs.1])) (Real.abs_cos_le_one u))
    (fun _ _ _ _ ↦ by simp [f]) t ht
  rw [← havg_eq ht, Real.norm_eq_abs, sub_self, norm_zero, zero_add] at hbound
  have hscale : gronwallBound (ε * M₀) 1 (ε * (1 * M₀ + (0 + 1 * M_f) * (2 * Real.pi) / 2))
      |t - 0| + ε * M₀ = ε * (gronwallBound M₀ 1 (M₀ + M₀) |t - 0| + M₀) := by
    rw [show (0 + 1 * M_f) * (2 * Real.pi) / 2 = M₀ by ring, one_mul]
    unfold gronwallBound; split_ifs <;> ring
  have hmono := gronwallBound_mono hM₀ (add_nonneg hM₀ hM₀) zero_le_one
    (show |t - 0| ≤ 1 by rw [sub_zero, abs_le]; exact ⟨ht.1, ht.2⟩)
  calc |nonautFlow (fun s x ↦ -x + Real.cos (s / ε)) (-1) 1 0 1 t - Real.exp (-t)|
    _ ≤ ε * (gronwallBound M₀ 1 (M₀ + M₀) |t - 0| + M₀) := hbound.trans_eq hscale
    _ ≤ ε * (gronwallBound M₀ 1 (M₀ + M₀) 1 + M₀) :=
        mul_le_mul_of_nonneg_left (add_le_add hmono le_rfl) hε.le
    _ ≤ ε * C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
    _ = C * ε := mul_comm _ _

/-- Uniform `O(ε)` convergence witness for `x'(t) = -x(t) + cos (t / ε)` on `[-1, 1]`. -/
theorem exists_pos_forall_lt_norm_nonautFlow_sub_lt_cos {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc (-1 : ℝ) 1,
      |nonautFlow (fun s x ↦ -x + Real.cos (s / ε)) (-1) 1 0 1 t - Real.exp (-t)| < η := by
  obtain ⟨C, hC, hbound⟩ := exists_const_norm_nonautFlow_sub_le_cos
  exact ⟨η / C, div_pos hη hC, fun ε hε t ht ↦ (hbound ε hε.1 t ht).trans_lt
    ((mul_lt_mul_of_pos_left hε.2 hC).trans_eq (mul_div_cancel₀ η hC.ne'))⟩

/-- Exact `(2 * π)`-period average of `fun _ u _ ↦ (1 : ℝ) + Real.cos u` is `1 ≠ 0`. -/
theorem periodTimeAverage_one_add_cos (t z : ℝ) :
    periodTimeAverage (2 * Real.pi) (fun _ u _ ↦ (1 : ℝ) + Real.cos u) t z = 1 := by
  rw [periodTimeAverage_apply, intervalIntegral.integral_add intervalIntegrable_const
    (Real.continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const, integral_cos]
  simp; field_simp

/-- Closed-form flow of `x'(t) = 1 + cos (t / ε)` from `x(0) = 0` on `[0, 1]`. -/
theorem nonautFlow_one_add_cos_eq {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nonautFlow (fun s _ ↦ (1 : ℝ) + Real.cos (s / ε)) 0 1 0 0 t = t + ε * Real.sin (t / ε) := by
  refine (eq_nonautFlow_of_hasDerivAt (F := fun s _ ↦ (1 : ℝ) + Real.cos (s / ε))
    (γ := fun r ↦ r + ε * Real.sin (r / ε)) ⟨le_rfl, zero_le_one⟩ (K := 0)
    (Continuous.continuousOn (by fun_prop)) (fun _ _ _ _ ↦ by simp)
    (Continuous.continuousOn (by fun_prop)) (by simp) (fun s _ ↦ ?_) ht).symm
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (r / ε)) (Real.cos (s / ε) * ε⁻¹) s := by
    simpa only [one_div] using ((hasDerivAt_id' s).div_const ε).sin
  exact (hasDerivAt_id' s).add ((hsin.const_mul ε).congr_deriv (by
    rw [mul_comm ε, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]))

/-- Lower bound `1 - ε ≤ |x_ε(1) - 0|` at `t = 1` for the nonzero-mean flow
`x'(t) = 1 + cos (t / ε)`. -/
theorem abs_nonautFlow_one_add_cos_one_ge {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ |nonautFlow (fun s _ ↦ (1 : ℝ) + Real.cos (s / ε)) 0 1 0 0 1 - 0| := by
  rw [nonautFlow_one_add_cos_eq hε ⟨zero_le_one, le_rfl⟩, sub_zero]
  have hsin : |ε * Real.sin (1 / ε)| ≤ ε := (abs_mul ε _).trans_le
    (by rw [abs_of_pos hε]; exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _))
  have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (-(ε * Real.sin (1 / ε)))
  rw [abs_one, abs_neg, sub_neg_eq_add] at htri; linarith

/-- **Nonzero-mean sharpness counterexample**: when `periodTimeAverage (2 * π) g = 1 ≠ 0`,
solutions of `x'(t) = 1 + cos (t / ε)` with `x(0) = 0` fail to approach the zero-flow solution
`y(t) = 0` on `[0, 1]` as `ε → 0⁺`. -/
theorem not_exists_pos_forall_lt_abs_one_add_cos_lt :
    ¬ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc (0 : ℝ) 1,
      |nonautFlow (fun s _ ↦ (1 : ℝ) + Real.cos (s / ε)) 0 1 0 0 t - 0| < 1 / 2 := by
  rintro ⟨ε₀, hε₀, h⟩; let ε := min (ε₀ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hlt := h ε ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩ 1 ⟨zero_le_one, le_rfl⟩
  have hge := abs_nonautFlow_one_add_cos_one_ge hε_pos; have hle : ε ≤ 1 / 4 := min_le_right _ _
  linarith

end Witnesses

end ODE
