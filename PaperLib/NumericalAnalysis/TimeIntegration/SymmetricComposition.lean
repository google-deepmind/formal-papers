module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Order of One-Step Integrators and Symmetric Composition
Analytic local truncation order for smooth one-step numerical integrators on real normed spaces,
Taylor-jet vanishing equivalences, vanishing-jet Lipschitz increment bounds, the even-order boost
for time-symmetric integrators, the Yoshida–Suzuki multi-stage symmetric order-raising theorem
(including Yoshida's 3-stage jump, Suzuki's 5-stage jump, and iterated Yoshida compositions of
arbitrary even order), and spatial Fréchet derivative order preservation.

## Main declarations
- `SymmetricComposition.HasSmoothLocalOrder`, `SymmetricComposition.hasSmoothLocalOrder_def`,
  `SymmetricComposition.hasSmoothLocalOrder_iff`, `SymmetricComposition.HasSmoothLocalOrderFor`,
  `SymmetricComposition.hasSmoothLocalOrderFor_def`,
  `SymmetricComposition.hasSmoothLocalOrderFor_iff`,
  `SymmetricComposition.HasSmoothLocalOrder.of_le`,
  `SymmetricComposition.HasSmoothLocalOrderFor.isBigO_shift`: smooth local truncation order of a
  one-step integrator along local $C^\infty$ ODE trajectories.
- `SymmetricComposition.iteratedDeriv_eq_zero_of_isBigO`,
  `SymmetricComposition.isBigO_of_iteratedDeriv_eq_zero`,
  `SymmetricComposition.exists_norm_sub_increment_le`: Taylor derivative vanishing characterization
  of $\mathcal{O}(h^{m + 1})$ remainder and vanishing-jet spatial Lipschitz increment estimate for
  identity-anchored smooth step maps.
- `SymmetricComposition.HasSmoothLocalOrderFor.even_order_of_symmetric`: time-symmetric integrators
  ($\Phi_{-h} \circ \Phi_h = \mathrm{id}$) of smooth local order $2n + 1$ automatically attain
  smooth local order $2n + 2$.
- `SymmetricComposition.composeStep`, `SymmetricComposition.composeStep_def`,
  `SymmetricComposition.composeStep_nil`, `SymmetricComposition.composeStep_cons`,
  `SymmetricComposition.composeStep_zero`,
  `SymmetricComposition.composeStep_neg_self_of_reverse_eq`,
  `SymmetricComposition.IsYoshidaSuzukiWeights`, `SymmetricComposition.isYoshidaSuzukiWeights_def`,
  `SymmetricComposition.isYoshidaSuzukiWeights_iff`,
  `SymmetricComposition.HasSmoothLocalOrderFor.composeStep_of_yoshidaSuzuki`,
  `SymmetricComposition.yoshidaTripleWeights`,
  `SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights`,
  `SymmetricComposition.suzukiFiveWeights`,
  `SymmetricComposition.isYoshidaSuzukiWeights_suzukiFiveWeights`,
  `SymmetricComposition.iteratedYoshidaWeights`,
  `SymmetricComposition.HasSmoothLocalOrderFor.composeStep_iteratedYoshidaWeights`: multi-stage
  palindromic composition integrators and Yoshida–Suzuki order-raising from $2n$ to $2n + 2$.
- `SymmetricComposition.isBigO_fderiv_of_isBigO_smooth`: preservation of $\mathcal{O}(h^{p + 1})$
  order under spatial Fréchet differentiation for jointly $C^\infty$ maps.

## References

* Robert I McLachlan, *Runge--Kutta methods determined from extended phase space methods for
  Hamiltonian systems*, arXiv:2308.06516 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff Topology

namespace SymmetricComposition

/-! ### Smooth Local Order Definitions -/

section OrderDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A one-step map `Φ : ℝ → E → E` has smooth local order `p : ℕ` for the vector field `f : E → E`
at `y₀ : E` if for every curve `y : ℝ → E` that is $C^\infty$ on a neighborhood of `0`, satisfies
`y 0 = y₀`, and solves `deriv y t = f (y t)` near `0`, one has `Φ h y₀ - y h = O(h ^ (p + 1))` as
`h → 0`. -/
def HasSmoothLocalOrder (f : E → E) (p : ℕ) (Φ : ℝ → E → E) (y₀ : E) : Prop :=
  ∀ y : ℝ → E, (∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ y u) → y 0 = y₀ →
    (∀ᶠ t in 𝓝 (0 : ℝ), deriv y t = f (y t)) →
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ Φ h y₀ - y h) (fun h ↦ h ^ (p + 1))

/-- Definitional unfolding of `SymmetricComposition.HasSmoothLocalOrder`. -/
lemma hasSmoothLocalOrder_def (f : E → E) (p : ℕ) (Φ : ℝ → E → E) (y₀ : E) :
    HasSmoothLocalOrder f p Φ y₀ =
      (∀ y : ℝ → E, (∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ y u) → y 0 = y₀ →
        (∀ᶠ t in 𝓝 (0 : ℝ), deriv y t = f (y t)) →
        Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ Φ h y₀ - y h) (fun h ↦ h ^ (p + 1))) := rfl

/-- Characterization of `SymmetricComposition.HasSmoothLocalOrder`. -/
lemma hasSmoothLocalOrder_iff {f : E → E} {p : ℕ} {Φ : ℝ → E → E} {y₀ : E} :
    HasSmoothLocalOrder f p Φ y₀ ↔
      ∀ y : ℝ → E, (∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ y u) → y 0 = y₀ →
        (∀ᶠ t in 𝓝 (0 : ℝ), deriv y t = f (y t)) →
        Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ Φ h y₀ - y h) (fun h ↦ h ^ (p + 1)) := Iff.rfl

/-- A one-step map `Φ : ℝ → E → E` has global smooth local order `p : ℕ` for `f : E → E` if
`HasSmoothLocalOrder f p Φ y₀` holds at every `y₀ : E`. -/
def HasSmoothLocalOrderFor (f : E → E) (p : ℕ) (Φ : ℝ → E → E) : Prop :=
  ∀ y₀ : E, HasSmoothLocalOrder f p Φ y₀

/-- Definitional unfolding of `SymmetricComposition.HasSmoothLocalOrderFor`. -/
lemma hasSmoothLocalOrderFor_def (f : E → E) (p : ℕ) (Φ : ℝ → E → E) :
    HasSmoothLocalOrderFor f p Φ = ∀ y₀ : E, HasSmoothLocalOrder f p Φ y₀ := rfl

/-- Characterization of `SymmetricComposition.HasSmoothLocalOrderFor`. -/
lemma hasSmoothLocalOrderFor_iff {f : E → E} {p : ℕ} {Φ : ℝ → E → E} :
    HasSmoothLocalOrderFor f p Φ ↔ ∀ y₀ : E, HasSmoothLocalOrder f p Φ y₀ := Iff.rfl

/-- Smooth local order is monotone downward: order `p` implies order `q` for any `q ≤ p`. -/
theorem HasSmoothLocalOrder.of_le {f : E → E} {p q : ℕ} {Φ : ℝ → E → E} {y₀ : E}
    (hp : HasSmoothLocalOrder f p Φ y₀) (hqp : q ≤ p) :
    HasSmoothLocalOrder f q Φ y₀ := by
  intro y hy_cd hy0 hy_ode
  have hbig := hp y hy_cd hy0 hy_ode
  have hpow : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h : ℝ ↦ h ^ (p + 1))
      (fun h : ℝ ↦ h ^ (q + 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [Real.norm_eq_abs, norm_pow, one_mul]
    exact pow_le_pow_of_le_one (abs_nonneg h) hh.le (Nat.add_le_add_right hqp 1)
  exact hbig.trans hpow

/-- Applying `HasSmoothLocalOrderFor` along a time-shifted global $C^\infty$ local ODE solution
`τ ↦ y (t₀ + τ)`. -/
theorem HasSmoothLocalOrderFor.isBigO_shift {f : E → E} {p : ℕ} {Φ : ℝ → E → E}
    (hΦ : HasSmoothLocalOrderFor f p Φ) {y : ℝ → E} {t₀ : ℝ}
    (hy_cd : ContDiff ℝ ∞ y) (hy_ode : ∀ᶠ t in 𝓝 t₀, deriv y t = f (y t)) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ Φ h (y t₀) - y (t₀ + h)) (fun h ↦ h ^ (p + 1)) := by
  let yShift : ℝ → E := fun τ ↦ y (t₀ + τ)
  have hshift_cd : ContDiff ℝ ∞ yShift := hy_cd.comp (contDiff_const.add contDiff_id)
  have hshift_ode : ∀ᶠ τ in 𝓝 (0 : ℝ), deriv yShift τ = f (yShift τ) := by
    have ht : Filter.Tendsto (fun τ : ℝ ↦ t₀ + τ) (𝓝 0) (𝓝 t₀) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ t₀ + τ) 0 := continuousAt_const.add continuousAt_id
      simpa using hc.tendsto
    filter_upwards [ht.eventually hy_ode] with τ hτ
    have hderiv : deriv yShift τ = deriv y (t₀ + τ) := by
      simpa [yShift] using deriv_comp_const_add y t₀ τ
    rw [hderiv, hτ]
  exact hΦ (y t₀) yShift ⟨Set.univ, Filter.univ_mem, hshift_cd.contDiffOn⟩ (by simp [yShift])
    hshift_ode

end OrderDefs

/-! ### Taylor Jet Vanishing and Spatial Lipschitz Increment Estimate -/

section TaylorJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma taylorWithinEval_eq_monomial_of_prev_zero {g : ℝ → E} {k : ℕ}
    (hprev : ∀ i < k, iteratedDeriv i g 0 = 0) (h : ℝ) :
    taylorWithinEval g k Set.univ 0 h =
      (((k.factorial : ℝ))⁻¹ * h ^ k) • iteratedDeriv k g 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ]
  have hsum : (∑ i ∈ Finset.range k,
      (((i.factorial : ℝ))⁻¹ * (h - 0) ^ i) • iteratedDerivWithin i g Set.univ 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [iteratedDerivWithin_univ, hprev i (Finset.mem_range.mp hi), smul_zero]
  rw [hsum, zero_add, sub_zero, iteratedDerivWithin_univ]

/-- If `g : ℝ → E` is $C^\infty$ and `g h = O(h ^ (m + 1))` as `h → 0`, then all iterated
derivatives `iteratedDeriv k g 0` vanish for `k ≤ m`. -/
theorem iteratedDeriv_eq_zero_of_isBigO {g : ℝ → E} (hg : ContDiff ℝ ∞ g) {m : ℕ}
    (hbig : Asymptotics.IsBigO (𝓝 (0 : ℝ)) g (fun h ↦ h ^ (m + 1))) :
    ∀ k ≤ m, iteratedDeriv k g 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkm
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      have htend : Filter.Tendsto (fun h : ℝ ↦ h ^ (m + 1)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow (m + 1)).tendsto (0 : ℝ)
      exact tendsto_nhds_unique hg.continuous.continuousAt (hbig.trans_tendsto htend)
    | succ k =>
      have htaylor : (fun h : ℝ ↦ g h - taylorWithinEval g (k + 1) Set.univ 0 h) =o[𝓝 (0 : ℝ)]
          fun h : ℝ ↦ h ^ (k + 1) := by
        simpa using taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := k + 1) (hg.of_le (by simp))
      have hpoly : ∀ h : ℝ, taylorWithinEval g (k + 1) Set.univ 0 h =
          ((((k + 1).factorial : ℝ))⁻¹ * h ^ (k + 1)) • iteratedDeriv (k + 1) g 0 := fun h ↦
        taylorWithinEval_eq_monomial_of_prev_zero
          (fun i hi ↦ ih i hi (by omega)) h
      have hlittle_g : g =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ (k + 1) := by
        refine hbig.trans_isLittleO ?_
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hc zero_lt_one)] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        simp only [Real.norm_eq_abs, norm_pow]
        calc
          |h| ^ (m + 1) ≤ |h| ^ (k + 2) :=
            pow_le_pow_of_le_one (abs_nonneg h) (hh.trans_le (min_le_right _ _)).le (by omega)
          _ = |h| * |h| ^ (k + 1) := by rw [pow_succ']
          _ ≤ c * |h| ^ (k + 1) := by gcongr; exact (hh.trans_le (min_le_left _ _)).le
      have hterm_little :
          (fun h : ℝ ↦ ((((k + 1).factorial : ℝ))⁻¹ * h ^ (k + 1)) • iteratedDeriv (k + 1) g 0)
            =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h ^ (k + 1) := by
        have hsub : (fun h : ℝ ↦ taylorWithinEval g (k + 1) Set.univ 0 h) =
            fun h ↦ g h - (g h - taylorWithinEval g (k + 1) Set.univ 0 h) := by ext h; abel
        have hdiff_little := hlittle_g.sub htaylor
        rw [← hsub] at hdiff_little
        simpa only [hpoly] using hdiff_little
      have hnorm0 : ‖(((k + 1).factorial : ℝ))⁻¹ • iteratedDeriv (k + 1) g 0‖ = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
        rw [zero_add]
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hterm_little hε)
        have hh_ineq := hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos)
        have hp_pos : 0 < ‖(δ / 2) ^ (k + 1)‖ := by
          rw [norm_pow, Real.norm_eq_abs]
          exact pow_pos (abs_pos.mpr (half_pos hδ_pos).ne') _
        rw [mul_comm (((k + 1).factorial : ℝ)⁻¹) ((δ / 2) ^ (k + 1)), mul_smul, norm_smul,
          mul_comm ε] at hh_ineq
        exact le_of_mul_le_mul_left hh_ineq hp_pos
      have hfac_ne : (((k + 1).factorial : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact (smul_eq_zero.mp (norm_eq_zero.mp hnorm0)).resolve_left hfac_ne

/-- Conversely, if `g : ℝ → E` is $C^\infty$ and `iteratedDeriv k g 0 = 0` for all `k ≤ m`, then
`g h = O(h ^ (m + 1))` as `h → 0`. -/
theorem isBigO_of_iteratedDeriv_eq_zero {g : ℝ → E} (hg : ContDiff ℝ ∞ g) {m : ℕ}
    (hderiv : ∀ k ≤ m, iteratedDeriv k g 0 = 0) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) g (fun h ↦ h ^ (m + 1)) := by
  have htaylor : (fun h : ℝ ↦ g h - taylorWithinEval g (m + 1) Set.univ 0 h) =o[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ h ^ (m + 1) := by
    simpa using taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := m + 1) (hg.of_le (by simp))
  have hpoly : ∀ h : ℝ, taylorWithinEval g (m + 1) Set.univ 0 h =
      ((((m + 1).factorial : ℝ))⁻¹ * h ^ (m + 1)) • iteratedDeriv (m + 1) g 0 := fun h ↦
    taylorWithinEval_eq_monomial_of_prev_zero (fun i hi ↦ hderiv i (Nat.le_of_lt_succ hi)) h
  have hpoly_big : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h : ℝ ↦ taylorWithinEval g (m + 1) Set.univ 0 h) (fun h ↦ h ^ (m + 1)) := by
    simp_rw [hpoly]
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖(((m + 1).factorial : ℝ))⁻¹ • iteratedDeriv (m + 1) g 0‖,
      Filter.Eventually.of_forall fun h ↦ ?_⟩
    rw [mul_comm (((m + 1).factorial : ℝ)⁻¹) (h ^ (m + 1)), mul_smul, norm_smul, mul_comm]
  have hdecomp : g = fun h ↦
      (g h - taylorWithinEval g (m + 1) Set.univ 0 h) +
        taylorWithinEval g (m + 1) Set.univ 0 h := by ext h; abel
  rw [hdecomp]
  exact htaylor.isBigO.add hpoly_big

/-- **Vanishing-Jet Spatial Lipschitz Increment Bound**: if `Φ : ℝ → E → E` is jointly $C^\infty$ on
`ℝ × E` and satisfies `Φ 0 w = w` for all `w : E`, then near every `y₀ : E` there exist `r > 0`,
`δ > 0`, and `C ≥ 0` such that `‖(Φ h w₁ - Φ h w₂) - (w₁ - w₂)‖ ≤ C * |h| * ‖w₁ - w₂‖` whenever
`|h| < δ` and `w₁, w₂ ∈ Metric.ball y₀ r`. -/
theorem exists_norm_sub_increment_le {Φ : ℝ → E → E}
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (hΦ_zero : ∀ w : E, Φ 0 w = w) (y₀ : E) :
    ∃ (r δ C : ℝ), 0 < r ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {h : ℝ} {w₁ w₂ : E}, |h| < δ → w₁ ∈ Metric.ball y₀ r → w₂ ∈ Metric.ball y₀ r →
        ‖(Φ h w₁ - Φ h w₂) - (w₁ - w₂)‖ ≤ C * |h| * ‖w₁ - w₂‖ := by
  let H : ℝ × E → E := fun p ↦ Φ p.1 p.2 - p.2
  have hH_cd : ContDiff ℝ ∞ H := hΦ_cd.sub contDiff_snd
  let DH : ℝ × E → (E →L[ℝ] E) := fun p ↦ fderiv ℝ H p ∘L ContinuousLinearMap.inr ℝ ℝ E
  have hDH_cd : ContDiff ℝ ∞ DH :=
    (((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).contDiff).comp (hH_cd.fderiv_right (by simp))
  have hinr : ∀ (τ : ℝ) (w : E),
      HasFDerivAt (fun z : E ↦ (τ, z)) (ContinuousLinearMap.inr ℝ ℝ E) w := fun τ w ↦ by
    have hp := (hasFDerivAt_const (𝕜 := ℝ) τ w).prodMk (hasFDerivAt_id w)
    have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E) =
        ContinuousLinearMap.inr ℝ ℝ E := by ext v <;> simp
    rwa [heq] at hp
  have hDH_zero : ∀ w : E, DH (0, w) = 0 := fun w ↦ by
    have hcomp : HasFDerivAt (fun z : E ↦ H (0, z)) (DH (0, w)) w :=
      ((hH_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp w (hinr 0 w)
    have hzero : HasFDerivAt (fun z : E ↦ H (0, z)) (0 : E →L[ℝ] E) w := by
      have hs : (fun z : E ↦ H (0, z)) = fun _ ↦ (0 : E) := funext fun z ↦ by
        simp [H, hΦ_zero z]
      rw [hs]; exact hasFDerivAt_const (𝕜 := ℝ) (0 : E) w
    exact hcomp.unique hzero
  obtain ⟨K, s, hs_mem, hlip⟩ :=
    ((hDH_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      (x := (0, y₀))).exists_lipschitzOnWith
  rw [Metric.nhds_basis_ball.mem_iff] at hs_mem
  obtain ⟨ε, hε_pos, hε_sub⟩ := hs_mem
  refine ⟨ε / 2, ε / 2, (K : ℝ), half_pos hε_pos, half_pos hε_pos, K.val_nonneg, ?_⟩
  intro h w₁ w₂ hh hw₁ hw₂
  have hball_sub : ∀ {τ : ℝ} {w : E}, |τ| < ε / 2 → w ∈ Metric.ball y₀ (ε / 2) → (τ, w) ∈ s := by
    intro τ w hτ hw
    apply hε_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    rw [Metric.mem_ball] at hw
    refine ⟨?_, hw.trans (half_lt_self hε_pos)⟩
    rw [Real.dist_eq, sub_zero]
    exact hτ.trans (half_lt_self hε_pos)
  have hnorm_DH : ∀ w ∈ Metric.ball y₀ (ε / 2), ‖DH (h, w)‖ ≤ (K : ℝ) * |h| := fun w hw ↦ by
    have hd := hlip.dist_le_mul (h, w) (hball_sub hh hw) (0, w)
      (hball_sub (by simpa using half_pos hε_pos) hw)
    rw [hDH_zero w, dist_zero_right, Prod.dist_eq, Real.dist_eq, sub_zero, dist_self,
      max_eq_left (abs_nonneg h)] at hd
    exact hd
  have hmvt := (convex_ball y₀ (ε / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (((hH_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp w
      (hinr h w)).hasFDerivWithinAt) hnorm_DH hw₂ hw₁
  dsimp only [Function.comp_apply] at hmvt
  have hsub_eq : H (h, w₁) - H (h, w₂) = (Φ h w₁ - Φ h w₂) - (w₁ - w₂) := by simp only [H]; abel
  rwa [hsub_eq] at hmvt

end TaylorJets

/-! ### Multi-Stage Composition Definitions -/

section ComposeStepDefs
variable {E : Type*}

/-- Multi-stage step composition `composeStep Φ γ h w` applying `Φ (c * h)` sequentially for
`c ∈ γ`. -/
def composeStep (Φ : ℝ → E → E) (γ : List ℝ) (h : ℝ) (w : E) : E :=
  γ.foldl (fun acc c ↦ Φ (c * h) acc) w

/-- Definitional unfolding of `SymmetricComposition.composeStep`. -/
lemma composeStep_def (Φ : ℝ → E → E) (γ : List ℝ) (h : ℝ) (w : E) :
    composeStep Φ γ h w = γ.foldl (fun acc c ↦ Φ (c * h) acc) w := rfl

/-- Empty-list evaluation of `SymmetricComposition.composeStep`. -/
@[simp, grind =] lemma composeStep_nil (Φ : ℝ → E → E) (h : ℝ) (w : E) :
    composeStep Φ [] h w = w := rfl

/-- Cons evaluation of `SymmetricComposition.composeStep`. -/
@[simp, grind =] lemma composeStep_cons (Φ : ℝ → E → E) (c : ℝ) (γ : List ℝ) (h : ℝ) (w : E) :
    composeStep Φ (c :: γ) h w = composeStep Φ γ h (Φ (c * h) w) := rfl

/-- At step size `h = 0`, `composeStep Φ γ 0 w = w` whenever `Φ 0 = id`. -/
@[simp, grind =] lemma composeStep_zero {Φ : ℝ → E → E} (hΦ_zero : ∀ z : E, Φ 0 z = z)
    (γ : List ℝ) (w : E) :
    composeStep Φ γ 0 w = w := by
  induction γ generalizing w with
  | nil => rfl
  | cons c γ ih => simp [hΦ_zero, ih]

private lemma composeStep_append (Φ : ℝ → E → E) (l₁ l₂ : List ℝ) (h : ℝ) (w : E) :
    composeStep Φ (l₁ ++ l₂) h w = composeStep Φ l₂ h (composeStep Φ l₁ h w) := by
  induction l₁ generalizing w with
  | nil => rfl
  | cons a l₁ ih => simp [ih]

private lemma composeStep_reverse_neg {Φ : ℝ → E → E}
    (hΦ_symm : ∀ (τ : ℝ) (z : E), Φ (-τ) (Φ τ z) = z)
    (γ : List ℝ) (h : ℝ) (w : E) :
    composeStep Φ γ.reverse (-h) (composeStep Φ γ h w) = w := by
  induction γ generalizing w with
  | nil => rfl
  | cons c γ ih =>
    simp only [composeStep_cons, List.reverse_cons, composeStep_append, composeStep_nil]
    rw [ih (Φ (c * h) w), show c * -h = -(c * h) by ring, hΦ_symm]

/-- Any palindromic composition (`γ.reverse = γ`) of a time-symmetric integrator is time-symmetric:
`composeStep Φ γ (-h) (composeStep Φ γ h w) = w`. -/
theorem composeStep_neg_self_of_reverse_eq {Φ : ℝ → E → E}
    (hΦ_symm : ∀ (τ : ℝ) (z : E), Φ (-τ) (Φ τ z) = z)
    {γ : List ℝ} (hrev : γ.reverse = γ) (h : ℝ) (w : E) :
    composeStep Φ γ (-h) (composeStep Φ γ h w) = w := by
  have h1 := composeStep_reverse_neg hΦ_symm γ h w
  rwa [hrev] at h1

/-- Weight conditions of the Yoshida–Suzuki symmetric order-raising scheme at order `2 * n`:
palindromicity (`γ.reverse = γ`), consistency (`γ.sum = 1`), and annihilation of the leading odd
error power (`∑ c ∈ γ, c ^ (2 * n + 1) = 0`). -/
def IsYoshidaSuzukiWeights (n : ℕ) (γ : List ℝ) : Prop :=
  γ.reverse = γ ∧ γ.sum = 1 ∧ (γ.map (· ^ (2 * n + 1))).sum = 0

/-- Definitional unfolding of `SymmetricComposition.IsYoshidaSuzukiWeights`. -/
lemma isYoshidaSuzukiWeights_def (n : ℕ) (γ : List ℝ) :
    IsYoshidaSuzukiWeights n γ =
      (γ.reverse = γ ∧ γ.sum = 1 ∧ (γ.map (· ^ (2 * n + 1))).sum = 0) := rfl

/-- Characterization of `SymmetricComposition.IsYoshidaSuzukiWeights`. -/
@[simp, grind =] lemma isYoshidaSuzukiWeights_iff {n : ℕ} {γ : List ℝ} :
    IsYoshidaSuzukiWeights n γ ↔
      γ.reverse = γ ∧ γ.sum = 1 ∧ (γ.map (· ^ (2 * n + 1))).sum = 0 := Iff.rfl

end ComposeStepDefs

/-! ### Even-Order Boost and Yoshida–Suzuki Multi-Stage Order-Raising -/

section EvenOrderAndYoshida
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_smooth_global_ode_curve {f : E → E} {y : ℝ → E} {y₀ : E}
    (hy_cd : ∃ u ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ y u) (hy0 : y 0 = y₀)
    (hy_ode : ∀ᶠ t in 𝓝 (0 : ℝ), deriv y t = f (y t)) :
    ∃ (yGlob : ℝ → E) (R : ℝ),
      ContDiff ℝ ∞ yGlob ∧ 0 < R ∧ yGlob 0 = y₀ ∧
      (yGlob =ᶠ[𝓝 (0 : ℝ)] y) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) (R / 2), ∀ᶠ s in 𝓝 t, deriv yGlob s = f (yGlob s)) := by
  obtain ⟨r_ode, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hy_ode
  obtain ⟨u, hu_nhds, hu_cd⟩ := hy_cd
  obtain ⟨r_cd, hrcd_pos, hrcd_sub⟩ := Metric.eventually_nhds_iff.mp hu_nhds
  have hball_cd : ContDiffOn ℝ ∞ y (Metric.ball (0 : ℝ) r_cd) :=
    hu_cd.mono fun x hx ↦ hrcd_sub hx
  let R : ℝ := min r_ode (r_cd / 2)
  have hR_pos : 0 < R := lt_min hr_pos (half_pos hrcd_pos)
  let χ : ContDiffBump (0 : ℝ) := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let yGlob : ℝ → E := fun t ↦ χ.toFun t • y t
  have hyGlob_cd : ContDiff ℝ ∞ yGlob := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : dist t 0 ≤ R
    · have ht_cd : dist t 0 < r_cd :=
        (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hrcd_pos)
      exact (χ.contDiff.contDiffAt).smul
        (hball_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht_cd))
    · have hev0 : yGlob =ᶠ[𝓝 t] 0 := by
        have hopen : IsOpen {x : ℝ | R < dist x 0} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (not_le.mp ht)] with x hx
        simp [yGlob, χ.zero_of_le_dist hx.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hyGlob_eq : yGlob =ᶠ[𝓝 (0 : ℝ)] y := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hR_pos)] with t ht
    have h1 : χ.toFun t = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp ht).le)
    simp [yGlob, h1]
  refine ⟨yGlob, R, hyGlob_cd, hR_pos, by rw [hyGlob_eq.self_of_nhds, hy0], hyGlob_eq, ?_⟩
  intro t ht
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
  have hs_R : dist s 0 < R := (Metric.mem_ball.mp hs).trans (half_lt_self hR_pos)
  have hs_eq : ∀ᶠ u in 𝓝 s, yGlob u = y u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs] with u hu
    have h1 : χ.toFun u = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hu).le)
    simp [yGlob, h1]
  rw [Filter.EventuallyEq.deriv_eq hs_eq, hs_eq.self_of_nhds]
  exact hr_sub (hs_R.trans_le (min_le_left _ _))

private lemma contDiff_iteratedDeriv_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : ℝ → ℝ → F} (hD_cd : ContDiff ℝ ∞ (Function.uncurry D)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (D p.1) p.2) := by
  induction k generalizing D with
  | zero => exact hD_cd
  | succ k ih =>
    let D' : ℝ → ℝ → F := fun t h ↦ fderiv ℝ (Function.uncurry D) (t, h) (0, 1)
    have hD'_cd : ContDiff ℝ ∞ (Function.uncurry D') :=
      ((ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).contDiff).comp
        (hD_cd.fderiv_right (by simp))
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (D p.1) p.2) =
        fun p : ℝ × ℝ ↦ iteratedDeriv k (D' p.1) p.2 := by
      ext ⟨t, h⟩
      rw [iteratedDeriv_succ']
      congr 1; ext s
      have hline : HasFDerivAt (fun u : ℝ ↦ (t, u))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) s :=
        (hasFDerivAt_const (𝕜 := ℝ) t s).prodMk (hasFDerivAt_id s)
      have hcomp := (((hD_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp s
        hline).hasDerivAt
      change HasDerivAt (D t) (fderiv ℝ (Function.uncurry D) (t, s) (0, 1)) s at hcomp
      exact hcomp.deriv
    rw [heq]
    exact ih hD'_cd

private lemma lipschitz_on_unit_ball_of_contDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : ℝ → F} (he_cd : ContDiff ℝ ∞ e) :
    ∃ K_e : ℝ, 0 ≤ K_e ∧ ∀ {t : ℝ}, |t| ≤ 1 → ‖e t - e 0‖ ≤ K_e * |t| := by
  have hdf_cont : Continuous (fun t : ℝ ↦ ‖fderiv ℝ e t‖) :=
    ((he_cd.fderiv_right (m := 1) (by simp)).continuous).norm
  obtain ⟨M, hM⟩ :=
    isCompact_closedBall (0 : ℝ) 1 |>.exists_bound_of_continuousOn hdf_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun {t} ht ↦ ?_⟩
  have hmvt := (convex_closedBall (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := Metric.closedBall (0 : ℝ) 1) (f := e) (f' := fderiv ℝ e) (C := max M 0)
    (fun x _ ↦ ((he_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx ↦ by
      have h1 : ‖‖fderiv ℝ e x‖‖ ≤ max M 0 := (hM x hx).trans (le_max_left M 0)
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1)
    (Metric.mem_closedBall.mpr (by simp : dist (0 : ℝ) 0 ≤ 1))
    (Metric.mem_closedBall.mpr (by simpa [Real.dist_eq] using ht))
  simpa [Real.norm_eq_abs] using hmvt

private lemma uniform_taylor_jet_remainder {D : ℝ → ℝ → E}
    (hD_cd : ContDiff ℝ ∞ (Function.uncurry D)) {m : ℕ}
    (hD_big : ∀ᶠ t in 𝓝 (0 : ℝ),
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (D t) (fun h ↦ h ^ (m + 1))) :
    ∃ (e : ℝ → E) (δ C : ℝ),
      ContDiff ℝ ∞ e ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ {t h : ℝ}, |t| < δ → |h| < δ →
        ‖D t h - h ^ (m + 1) • e t‖ ≤ C * |h| ^ (m + 2) := by
  let e : ℝ → E := fun t ↦ ((((m + 1).factorial : ℝ))⁻¹) • iteratedDeriv (m + 1) (D t) 0
  have hDt_cd : ∀ t : ℝ, ContDiff ℝ ∞ (D t) := fun t ↦
    hD_cd.comp (contDiff_const.prodMk contDiff_id)
  have he_cd : ContDiff ℝ ∞ e :=
    contDiff_const.smul ((contDiff_iteratedDeriv_param hD_cd (m + 1)).comp
      (contDiff_id.prodMk contDiff_const))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hD_big
  let G : ℝ × ℝ → E := fun p ↦ iteratedDeriv (m + 2) (D p.1) p.2
  have hG_cont : Continuous G := (contDiff_iteratedDeriv_param hD_cd (m + 2)).continuous
  obtain ⟨M, hM⟩ := isCompact_closedBall ((0 : ℝ), (0 : ℝ)) 1 |>.exists_bound_of_continuousOn
    hG_cont.continuousOn
  refine ⟨e, min δ₀ 1, max M 0 / (((m + 1).factorial : ℝ)), he_cd, lt_min hδ₀_pos zero_lt_one,
    div_nonneg (le_max_right M 0) (Nat.cast_nonneg _), ?_⟩
  intro t h ht hh
  have hderiv_zero : ∀ k ≤ m, iteratedDeriv k (D t) 0 = 0 :=
    iteratedDeriv_eq_zero_of_isBigO (hDt_cd t) (hδ₀ (by
      rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_left _ _)))
  have hpoly : taylorWithinEval (D t) (m + 1) Set.univ 0 h = h ^ (m + 1) • e t := by
    rw [taylorWithinEval_eq_monomial_of_prev_zero
      (fun i hi ↦ hderiv_zero i (Nat.le_of_lt_succ hi)) h,
      mul_comm (((m + 1).factorial : ℝ)⁻¹) (h ^ (m + 1)), mul_smul]
  rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
  · let Drev : ℝ → E := fun τ ↦ D t (-τ)
    have hDrev_cd : ContDiff ℝ ∞ Drev := (hDt_cd t).comp contDiff_neg
    have hpoly_rev : taylorWithinEval Drev (m + 1) Set.univ 0 (-h) = h ^ (m + 1) • e t := by
      rw [taylorWithinEval_eq_monomial_of_prev_zero (fun i hi ↦ by
        have hk := iteratedDeriv_comp_neg i (D t) (0 : ℝ)
        simpa [Drev, hderiv_zero i (Nat.le_of_lt_succ hi)] using hk) (-h)]
      have hsucc := iteratedDeriv_comp_neg (m + 1) (D t) (0 : ℝ)
      have hpow_neg : (-h) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = h ^ (m + 1) := by
        rw [← mul_pow]; ring
      have hiter_rev : iteratedDeriv (m + 1) Drev 0 =
          (-1 : ℝ) ^ (m + 1) • iteratedDeriv (m + 1) (D t) 0 := by
        simpa [Drev] using hsucc
      rw [hiter_rev, smul_smul]
      dsimp only [e]
      rw [smul_smul]
      congr 1
      calc
        ((m + 1).factorial : ℝ)⁻¹ * (-h) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)
            = ((m + 1).factorial : ℝ)⁻¹ * ((-h) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) := by ring
        _ = h ^ (m + 1) * ((m + 1).factorial : ℝ)⁻¹ := by rw [hpow_neg]; ring
    have hnh_pos : 0 < -h := neg_pos.mpr hh_neg
    have hrem := taylor_mean_remainder_bound (f := Drev) (a := 0) (b := -h) (x := -h) (n := m + 1)
      (C := max M 0) (hDrev_cd.of_le (by simp)).contDiffOn
      (Set.right_mem_Icc.mpr hnh_pos.le) fun y hy ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hnh_pos)
          (hDrev_cd.of_le (by simp)).contDiffAt hy]
        have hiter_neg := iteratedDeriv_comp_neg (m + 2) (D t) y
        rw [show iteratedDeriv (m + 2) Drev y =
          (-1 : ℝ) ^ (m + 2) • iteratedDeriv (m + 2) (D t) (-y) by simpa [Drev] using hiter_neg,
          norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine (hM (t, -y) ?_).trans (le_max_left M 0)
        simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero,
          abs_neg, abs_of_nonneg hy.1]
        have hnh_lt : -h < min δ₀ 1 := by rw [abs_of_neg hh_neg] at hh; exact hh
        exact ⟨(ht.trans_le (min_le_right _ _)).le,
          hy.2.trans (hnh_lt.trans_le (min_le_right _ _)).le⟩
    have hIcc_eq : taylorWithinEval Drev (m + 1) (Set.Icc 0 (-h)) 0 (-h) =
        taylorWithinEval Drev (m + 1) Set.univ 0 (-h) := by
      simp_rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [iteratedDerivWithin_univ]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hnh_pos)
        (hDrev_cd.of_le (by simp)).contDiffAt (Set.left_mem_Icc.mpr hnh_pos.le)
    rw [hIcc_eq, hpoly_rev, sub_zero] at hrem
    have habs_neg : |h| = -h := abs_of_neg hh_neg
    rw [habs_neg]
    simpa [Drev, div_mul_eq_mul_div, pow_succ] using hrem
  · have hD0 : D t 0 = 0 := by
      simpa using hderiv_zero 0 (Nat.zero_le m)
    simp [hD0]
  · have hrem := taylor_mean_remainder_bound (f := D t) (a := 0) (b := h) (x := h) (n := m + 1)
      (C := max M 0) ((hDt_cd t).of_le (by simp)).contDiffOn
      (Set.right_mem_Icc.mpr hh_pos.le) fun y hy ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh_pos)
          ((hDt_cd t).of_le (by simp)).contDiffAt hy]
        refine (hM (t, y) ?_).trans (le_max_left M 0)
        simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero,
          abs_of_nonneg hy.1]
        exact ⟨(ht.trans_le (min_le_right _ _)).le,
          hy.2.trans ((le_abs_self h).trans (hh.trans_le (min_le_right _ _)).le)⟩
    have hIcc_eq : taylorWithinEval (D t) (m + 1) (Set.Icc 0 h) 0 h =
        taylorWithinEval (D t) (m + 1) Set.univ 0 h := by
      simp_rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [iteratedDerivWithin_univ]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh_pos)
        ((hDt_cd t).of_le (by simp)).contDiffAt (Set.left_mem_Icc.mpr hh_pos.le)
    rw [hIcc_eq, hpoly, sub_zero] at hrem
    have habs_pos : |h| = h := abs_of_pos hh_pos
    rw [habs_pos]
    simpa [div_mul_eq_mul_div, pow_succ] using hrem

/-- **Even-Order Boost for Time-Symmetric Integrators**: if `Φ : ℝ → E → E` is jointly $C^\infty$
on `ℝ × E`, satisfies `Φ 0 w = w` and `Φ (-h) (Φ h w) = w` for all `h : ℝ` and `w : E`, and has
global smooth local order `2 * n + 1` for `f : E → E`, then `Φ` has global smooth local order
`2 * n + 2` for `f`. -/
theorem HasSmoothLocalOrderFor.even_order_of_symmetric {f : E → E} {n : ℕ} {Φ : ℝ → E → E}
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (hΦ_zero : ∀ w : E, Φ 0 w = w)
    (hΦ_symm : ∀ (h : ℝ) (w : E), Φ (-h) (Φ h w) = w)
    (hΦ_ord : HasSmoothLocalOrderFor f (2 * n + 1) Φ) :
    HasSmoothLocalOrderFor f (2 * n + 2) Φ := by
  intro y₀ y hy_cd hy0 hy_ode
  obtain ⟨yGlob, R, hyGlob_cd, hR_pos, hyGlob0, hyGlob_eq, hyGlob_ode⟩ :=
    exists_smooth_global_ode_curve hy_cd hy0 hy_ode
  let D : ℝ → ℝ → E := fun t h ↦ Φ h (yGlob t) - yGlob (t + h)
  have hD_cd : ContDiff ℝ ∞ (Function.uncurry D) :=
    (hΦ_cd.comp (contDiff_snd.prodMk (hyGlob_cd.comp contDiff_fst))).sub
      (hyGlob_cd.comp (contDiff_fst.add contDiff_snd))
  have hD_big : ∀ᶠ t in 𝓝 (0 : ℝ),
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (D t) (fun h ↦ h ^ (2 * n + 2)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hR_pos)] with t ht
    simpa [D] using hΦ_ord.isBigO_shift hyGlob_cd (hyGlob_ode t ht)
  obtain ⟨e, δ₁, C₁, he_cd, hδ₁_pos, hC₁_nonneg, hD_est⟩ :=
    uniform_taylor_jet_remainder hD_cd (m := 2 * n + 1) hD_big
  obtain ⟨r_lip, δ_lip, C_lip, hr_lip_pos, hδ_lip_pos, hC_lip_nonneg, hlip⟩ :=
    exists_norm_sub_increment_le hΦ_cd hΦ_zero y₀
  obtain ⟨K_e, hK_e_nonneg, hK_e⟩ := lipschitz_on_unit_ball_of_contDiff he_cd
  have hcont_w : Filter.Tendsto (fun h : ℝ ↦ Φ h y₀) (𝓝 0) (𝓝 y₀) := by
    have hc : ContinuousAt (fun h : ℝ ↦ Φ h y₀) 0 :=
      (hΦ_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    simpa [hΦ_zero y₀] using hc.tendsto
  have hcont_y : Filter.Tendsto yGlob (𝓝 0) (𝓝 y₀) := by
    have hc : ContinuousAt yGlob 0 := hyGlob_cd.continuous.continuousAt
    simpa [hyGlob0] using hc.tendsto
  let M₀ : ℝ := 2 * C₁ + K_e + C_lip * (C₁ + ‖e 0‖) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have h_bound : ∀ {h : ℝ}, |h| < δ₁ → |h| < δ_lip → |h| ≤ 1 →
      Φ h y₀ ∈ Metric.ball y₀ r_lip → yGlob h ∈ Metric.ball y₀ r_lip →
      2 * (|h| ^ (2 * n + 2) * ‖e 0‖) ≤ M₀ * |h| ^ (2 * n + 3) := by
    intro h hh_δ₁ hh_δ_lip hh_one hw_ball hy_ball
    have hfwd : ‖D 0 h - h ^ (2 * n + 2) • e 0‖ ≤ C₁ * |h| ^ (2 * n + 3) := by
      simpa using hD_est (t := 0) (h := h) (by simpa using hδ₁_pos) hh_δ₁
    have hbwd_raw := hD_est (t := h) (h := -h) hh_δ₁ (by simpa using hh_δ₁)
    have heven_pow : (-h) ^ (2 * n + 2) = h ^ (2 * n + 2) :=
      Even.neg_pow ⟨n + 1, by ring⟩ h
    rw [heven_pow, abs_neg] at hbwd_raw
    have he_diff : ‖e h - e 0‖ ≤ K_e * |h| := hK_e hh_one
    have hbwd : ‖D h (-h) - h ^ (2 * n + 2) • e 0‖ ≤ (C₁ + K_e) * |h| ^ (2 * n + 3) := by
      rw [show D h (-h) - h ^ (2 * n + 2) • e 0 =
        (D h (-h) - h ^ (2 * n + 2) • e h) + h ^ (2 * n + 2) • (e h - e 0) by rw [smul_sub]; abel]
      calc
        ‖(D h (-h) - h ^ (2 * n + 2) • e h) + h ^ (2 * n + 2) • (e h - e 0)‖
            ≤ C₁ * |h| ^ (2 * n + 3) + |h| ^ (2 * n + 2) * (K_e * |h|) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_eq_abs, abs_pow]; gcongr
        _ = (C₁ + K_e) * |h| ^ (2 * n + 3) := by rw [pow_succ']; ring
    have hw_y_norm : ‖Φ h y₀ - yGlob h‖ ≤ (C₁ + ‖e 0‖) * |h| ^ (2 * n + 2) := by
      rw [show Φ h y₀ - yGlob h = (D 0 h - h ^ (2 * n + 2) • e 0) + h ^ (2 * n + 2) • e 0 by
        simp [D, hyGlob0]]
      have h1 : ‖D 0 h - h ^ (2 * n + 2) • e 0‖ ≤ C₁ * |h| ^ (2 * n + 2) := by
        refine hfwd.trans ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) (2 * n + 2)) hh_one) hC₁_nonneg
      calc
        ‖(D 0 h - h ^ (2 * n + 2) • e 0) + h ^ (2 * n + 2) • e 0‖
            ≤ ‖D 0 h - h ^ (2 * n + 2) • e 0‖ + ‖h ^ (2 * n + 2) • e 0‖ := norm_add_le _ _
        _ ≤ C₁ * |h| ^ (2 * n + 2) + |h| ^ (2 * n + 2) * ‖e 0‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
            gcongr
        _ = (C₁ + ‖e 0‖) * |h| ^ (2 * n + 2) := by ring
    have hlip_app := hlip (h := -h) (w₁ := Φ h y₀) (w₂ := yGlob h)
      (by simpa using hh_δ_lip) hw_ball hy_ball
    rw [abs_neg] at hlip_app
    have hsymm_id : (Φ (-h) (Φ h y₀) - Φ (-h) (yGlob h)) - (Φ h y₀ - yGlob h) =
        -(D h (-h) + D 0 h) := by
      rw [hΦ_symm h y₀, show Φ (-h) (yGlob h) = D h (-h) + y₀ by simp [D, add_neg_cancel, hyGlob0],
        show Φ h y₀ - yGlob h = D 0 h by simp [D, hyGlob0]]; abel
    have hsum_norm : ‖D h (-h) + D 0 h‖ ≤ C_lip * (C₁ + ‖e 0‖) * |h| ^ (2 * n + 3) := by
      rw [← norm_neg, ← hsymm_id]
      calc
        ‖(Φ (-h) (Φ h y₀) - Φ (-h) (yGlob h)) - (Φ h y₀ - yGlob h)‖
            ≤ C_lip * |h| * ((C₁ + ‖e 0‖) * |h| ^ (2 * n + 2)) :=
              hlip_app.trans (mul_le_mul_of_nonneg_left hw_y_norm (by positivity))
        _ = C_lip * (C₁ + ‖e 0‖) * |h| ^ (2 * n + 3) := by rw [pow_succ']; ring
    have h1 : ‖(2 : ℝ) • (h ^ (2 * n + 2) • e 0)‖ = 2 * (|h| ^ (2 * n + 2) * ‖e 0‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, Real.norm_eq_abs, abs_pow]
    rw [← h1, show (2 : ℝ) • (h ^ (2 * n + 2) • e 0) =
      (D h (-h) + D 0 h) - (D h (-h) - h ^ (2 * n + 2) • e 0) -
        (D 0 h - h ^ (2 * n + 2) • e 0) by rw [two_smul]; abel]
    have hfwd_2n2 : ‖D 0 h - h ^ (2 * n + 2) • e 0‖ ≤ C₁ * |h| ^ (2 * n + 3) := hfwd
    have htri3 :
        ‖(D h (-h) + D 0 h) - (D h (-h) - h ^ (2 * n + 2) • e 0) -
            (D 0 h - h ^ (2 * n + 2) • e 0)‖ ≤
          ‖D h (-h) + D 0 h‖ + ‖D h (-h) - h ^ (2 * n + 2) • e 0‖ +
            ‖D 0 h - h ^ (2 * n + 2) • e 0‖ := by
      linarith [norm_sub_le ((D h (-h) + D 0 h) - (D h (-h) - h ^ (2 * n + 2) • e 0))
        (D 0 h - h ^ (2 * n + 2) • e 0),
        norm_sub_le (D h (-h) + D 0 h) (D h (-h) - h ^ (2 * n + 2) • e 0)]
    calc
      ‖(D h (-h) + D 0 h) - (D h (-h) - h ^ (2 * n + 2) • e 0) -
          (D 0 h - h ^ (2 * n + 2) • e 0)‖
          ≤ C_lip * (C₁ + ‖e 0‖) * |h| ^ (2 * n + 3) +
              (C₁ + K_e) * |h| ^ (2 * n + 3) + C₁ * |h| ^ (2 * n + 3) := by linarith
      _ ≤ M₀ * |h| ^ (2 * n + 3) := by
            have hp0 : 0 ≤ |h| ^ (2 * n + 3) := pow_nonneg (abs_nonneg h) _
            dsimp only [M₀]; nlinarith
  have he0_zero : e 0 = 0 := by
    by_contra he0_ne
    have he0_pos : 0 < ‖e 0‖ := norm_pos_iff.mpr he0_ne
    have hev : ∀ᶠ h' in 𝓝 (0 : ℝ),
        |h'| < δ₁ ∧ |h'| < δ_lip ∧ |h'| ≤ 1 ∧ |h'| < ‖e 0‖ / M₀ ∧
          Φ h' y₀ ∈ Metric.ball y₀ r_lip ∧ yGlob h' ∈ Metric.ball y₀ r_lip := by
      refine Filter.Eventually.mono
        (Filter.inter_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min (lt_min hδ₁_pos hδ_lip_pos)
          (lt_min zero_lt_one (div_pos he0_pos hM₀_pos))))
          (Filter.inter_mem (hcont_w.eventually (Metric.ball_mem_nhds y₀ hr_lip_pos))
            (hcont_y.eventually (Metric.ball_mem_nhds y₀ hr_lip_pos)))) ?_
      rintro h' ⟨hh', hw', hy'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh'
      exact ⟨hh'.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        hh'.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        (hh'.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le,
        hh'.trans_le ((min_le_right _ _).trans (min_le_right _ _)), hw', hy'⟩
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hδ₂ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₂_pos)]; exact half_lt_self hδ₂_pos)
    have hb := h_bound h1 h2 h3 h5 h6
    have hp_pos : 0 < |δ₂ / 2| ^ (2 * n + 2) := pow_pos (abs_pos.mpr (half_pos hδ₂_pos).ne') _
    have hmul : |δ₂ / 2| ^ (2 * n + 2) * (2 * ‖e 0‖) ≤
        |δ₂ / 2| ^ (2 * n + 2) * (M₀ * |δ₂ / 2|) := by
      calc
        |δ₂ / 2| ^ (2 * n + 2) * (2 * ‖e 0‖) = 2 * (|δ₂ / 2| ^ (2 * n + 2) * ‖e 0‖) := by ring
        _ ≤ M₀ * |δ₂ / 2| ^ (2 * n + 3) := hb
        _ = |δ₂ / 2| ^ (2 * n + 2) * (M₀ * |δ₂ / 2|) := by rw [pow_succ]; ring
    have hle := le_of_mul_le_mul_left hmul hp_pos
    have hlt := (lt_div_iff₀' hM₀_pos).mp h4
    linarith
  have hD0_big : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (D 0) (fun h ↦ h ^ (2 * n + 3)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C₁, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁_pos] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hfwd := hD_est (t := 0) (h := h) (by simpa using hδ₁_pos) hh
    rw [he0_zero, smul_zero, sub_zero] at hfwd
    simpa [Real.norm_eq_abs, norm_pow] using hfwd
  exact hD0_big.congr'
    (hyGlob_eq.mono fun h hh ↦ show D 0 h = Φ h y₀ - y h by simp [D, hyGlob0, hh])
    Filter.EventuallyEq.rfl

private lemma contDiff_composeStep {Φ : ℝ → E → E}
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (γ : List ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (composeStep Φ γ)) := by
  induction γ with
  | nil => exact contDiff_snd
  | cons c γ ih =>
    have hstep : ContDiff ℝ ∞ (fun p : ℝ × E ↦ Φ (c * p.1) p.2) :=
      hΦ_cd.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
    have hcomp : ContDiff ℝ ∞ (fun p : ℝ × E ↦ composeStep Φ γ p.1 (Φ (c * p.1) p.2)) :=
      ih.comp (contDiff_fst.prodMk hstep)
    have heq : Function.uncurry (composeStep Φ (c :: γ)) =
        fun p : ℝ × E ↦ composeStep Φ γ p.1 (Φ (c * p.1) p.2) := by
      ext ⟨h, x⟩; rfl
    exact heq.symm ▸ hcomp

private lemma composeStep_single_step_error {Φ : ℝ → E → E}
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (hΦ_zero : ∀ w : E, Φ 0 w = w)
    {yGlob : ℝ → E} {e : ℝ → E} {y₀ : E} {n : ℕ} {δ₁ C₁ K_e t₀ s₀ c : ℝ}
    (hyGlob_cd : ContDiff ℝ ∞ yGlob) (hyGlob0 : yGlob 0 = y₀)
    (hδ₁_pos : 0 < δ₁) (hC₁_nonneg : 0 ≤ C₁) (hK_e_nonneg : 0 ≤ K_e)
    (hD_est : ∀ {t h : ℝ}, |t| < δ₁ → |h| < δ₁ →
      ‖(Φ h (yGlob t) - yGlob (t + h)) - h ^ (2 * n + 1) • e t‖ ≤ C₁ * |h| ^ (2 * n + 2))
    (he_lip : ∀ {t : ℝ}, |t| ≤ 1 → ‖e t - e 0‖ ≤ K_e * |t|)
    {u : ℝ → E} (hu_cd : ContDiff ℝ ∞ u) (hu0 : u 0 = y₀)
    {δu Cu : ℝ} (hδu_pos : 0 < δu) (hCu_nonneg : 0 ≤ Cu)
    (hu_est : ∀ {h : ℝ}, |h| < δu →
      ‖u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0‖ ≤ Cu * |h| ^ (2 * n + 2)) :
    ∃ δ' C' : ℝ, 0 < δ' ∧ 0 ≤ C' ∧
      ∀ {h : ℝ}, |h| < δ' →
        ‖Φ (c * h) (u h) - yGlob ((t₀ + c) * h) -
            ((s₀ + c ^ (2 * n + 1)) * h ^ (2 * n + 1)) • e 0‖ ≤
          C' * |h| ^ (2 * n + 2) := by
  obtain ⟨r_lip, δ_lip, C_lip, hr_lip_pos, hδ_lip_pos, hC_lip_nonneg, hlip⟩ :=
    exists_norm_sub_increment_le hΦ_cd hΦ_zero y₀
  have hcont_u : Filter.Tendsto u (𝓝 0) (𝓝 y₀) := by
    have hc : ContinuousAt u 0 := hu_cd.continuous.continuousAt
    simpa [hu0] using hc.tendsto
  have hcont_yt : Filter.Tendsto (fun h : ℝ ↦ yGlob (t₀ * h)) (𝓝 0) (𝓝 y₀) := by
    have hc : ContinuousAt (fun h : ℝ ↦ yGlob (t₀ * h)) 0 :=
      (hyGlob_cd.continuous.comp (continuous_const.mul continuous_id)).continuousAt
    simpa [hyGlob0] using hc.tendsto
  obtain ⟨δ_ball, hδ_ball_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_u.eventually (Metric.ball_mem_nhds y₀ hr_lip_pos)).and
      (hcont_yt.eventually (Metric.ball_mem_nhds y₀ hr_lip_pos)))
  let c_max : ℝ := max (|t₀| + 1) (|c| + 1)
  have hc_max_pos : 0 < c_max := by positivity
  let δ' : ℝ := min (min δu δ_ball) (min (δ₁ / c_max) (min (δ_lip / c_max) (1 / c_max)))
  let C' : ℝ :=
    (1 + C_lip * c_max) * (Cu + |s₀| * ‖e 0‖) +
      C₁ * |c| ^ (2 * n + 2) + |c| ^ (2 * n + 1) * (K_e * |t₀|)
  refine ⟨δ', C', lt_min (lt_min hδu_pos hδ_ball_pos)
    (lt_min (div_pos hδ₁_pos hc_max_pos) (lt_min (div_pos hδ_lip_pos hc_max_pos)
      (div_pos zero_lt_one hc_max_pos))), by positivity, ?_⟩
  intro h hh
  have hh_δu : |h| < δu := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_ball : dist h 0 < δ_ball := by
    rw [Real.dist_eq, sub_zero]; exact hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh_δ₁ : |h| < δ₁ / c_max := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_δ_lip : |h| < δ_lip / c_max :=
    hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_one_c : |h| < 1 / c_max :=
    hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht₀_le : |t₀| ≤ c_max := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hc_le : |c| ≤ c_max := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have ht₀h_δ₁ : |t₀ * h| < δ₁ := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ht₀_le (abs_nonneg h)).trans_lt
      ((lt_div_iff₀' hc_max_pos).mp hh_δ₁)
  have hch_δ₁ : |c * h| < δ₁ := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc_le (abs_nonneg h)).trans_lt
      ((lt_div_iff₀' hc_max_pos).mp hh_δ₁)
  have hch_δ_lip : |c * h| < δ_lip := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc_le (abs_nonneg h)).trans_lt
      ((lt_div_iff₀' hc_max_pos).mp hh_δ_lip)
  have ht₀h_one : |t₀ * h| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ht₀_le (abs_nonneg h)).trans
      ((lt_div_iff₀' hc_max_pos).mp hh_one_c).le
  have hh_one : |h| ≤ 1 := by
    have h1_le : (1 : ℝ) ≤ c_max :=
      (le_add_of_nonneg_left (abs_nonneg t₀)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_left (abs_nonneg h) h1_le).trans
      ((lt_div_iff₀' hc_max_pos).mp hh_one_c).le
  obtain ⟨hu_ball, hyt_ball⟩ := hδ_ball hh_ball
  have hu_diff : ‖u h - yGlob (t₀ * h)‖ ≤ (Cu + |s₀| * ‖e 0‖) * |h| ^ (2 * n + 1) := by
    rw [show u h - yGlob (t₀ * h) =
      (u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0) + (s₀ * h ^ (2 * n + 1)) • e 0 by abel]
    have h1 : ‖u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0‖ ≤
        Cu * (|h| ^ (2 * n + 1) * 1) := by
      refine (hu_est hh_δu).trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_one] using
          mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) (2 * n + 1)) hh_one) hCu_nonneg
    calc
      ‖(u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0) + (s₀ * h ^ (2 * n + 1)) • e 0‖
          ≤ Cu * (|h| ^ (2 * n + 1) * 1) + |s₀| * |h| ^ (2 * n + 1) * ‖e 0‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
            gcongr
      _ = (Cu + |s₀| * ‖e 0‖) * |h| ^ (2 * n + 1) := by ring
  have hlip_u := hlip (h := c * h) (w₁ := u h) (w₂ := yGlob (t₀ * h))
    hch_δ_lip hu_ball hyt_ball
  have hstep_y := hD_est (t := t₀ * h) (h := c * h) ht₀h_δ₁ hch_δ₁
  have hdecomp :
      Φ (c * h) (u h) - yGlob ((t₀ + c) * h) - ((s₀ + c ^ (2 * n + 1)) * h ^ (2 * n + 1)) • e 0 =
        ((Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))) +
        (u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0) +
        ((Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
          (c * h) ^ (2 * n + 1) • e (t₀ * h)) +
        (c * h) ^ (2 * n + 1) • (e (t₀ * h) - e 0) := by
    have hy_add : t₀ * h + c * h = (t₀ + c) * h := by ring
    have hpow_c : (c * h) ^ (2 * n + 1) = c ^ (2 * n + 1) * h ^ (2 * n + 1) := mul_pow c h _
    simp only [hy_add, add_smul, hpow_c, mul_smul, smul_sub]; abel
  rw [hdecomp]
  have htri :
      ‖((Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))) +
        (u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0) +
        ((Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
          (c * h) ^ (2 * n + 1) • e (t₀ * h)) +
        (c * h) ^ (2 * n + 1) • (e (t₀ * h) - e 0)‖ ≤
      ‖(Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))‖ +
        ‖u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0‖ +
        ‖(Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
          (c * h) ^ (2 * n + 1) • e (t₀ * h)‖ +
        ‖(c * h) ^ (2 * n + 1) • (e (t₀ * h) - e 0)‖ := by
    set x₁ := (Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))
    set x₂ := u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0
    set x₃ := (Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
      (c * h) ^ (2 * n + 1) • e (t₀ * h)
    set x₄ := (c * h) ^ (2 * n + 1) • (e (t₀ * h) - e 0)
    linarith [norm_add_le (x₁ + x₂ + x₃) x₄, norm_add_le (x₁ + x₂) x₃, norm_add_le x₁ x₂]
  have ht1 :
      ‖(Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))‖ ≤
        C_lip * c_max * (Cu + |s₀| * ‖e 0‖) * |h| ^ (2 * n + 2) := by
    calc
      ‖(Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))‖
          ≤ C_lip * (c_max * |h|) * ((Cu + |s₀| * ‖e 0‖) * |h| ^ (2 * n + 1)) := by
            refine hlip_u.trans ?_; rw [abs_mul]; gcongr
      _ = C_lip * c_max * (Cu + |s₀| * ‖e 0‖) * |h| ^ (2 * n + 2) := by rw [pow_succ']; ring
  have ht3 :
      ‖(Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
          (c * h) ^ (2 * n + 1) • e (t₀ * h)‖ ≤
        C₁ * |c| ^ (2 * n + 2) * |h| ^ (2 * n + 2) := by
    calc
      ‖(Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
          (c * h) ^ (2 * n + 1) • e (t₀ * h)‖
          ≤ C₁ * |c * h| ^ (2 * n + 2) := hstep_y
      _ = C₁ * |c| ^ (2 * n + 2) * |h| ^ (2 * n + 2) := by rw [abs_mul, mul_pow]; ring
  have ht4 :
      ‖(c * h) ^ (2 * n + 1) • (e (t₀ * h) - e 0)‖ ≤
        |c| ^ (2 * n + 1) * (K_e * |t₀|) * |h| ^ (2 * n + 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_mul, mul_pow]
    calc
      |c| ^ (2 * n + 1) * |h| ^ (2 * n + 1) * ‖e (t₀ * h) - e 0‖
          ≤ |c| ^ (2 * n + 1) * |h| ^ (2 * n + 1) * (K_e * (|t₀| * |h|)) := by
            gcongr; simpa [abs_mul] using he_lip ht₀h_one
      _ = |c| ^ (2 * n + 1) * (K_e * |t₀|) * |h| ^ (2 * n + 2) := by rw [pow_succ']; ring
  calc
    ‖((Φ (c * h) (u h) - Φ (c * h) (yGlob (t₀ * h))) - (u h - yGlob (t₀ * h))) +
        (u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0) +
        ((Φ (c * h) (yGlob (t₀ * h)) - yGlob (t₀ * h + c * h)) -
          (c * h) ^ (2 * n + 1) • e (t₀ * h)) +
        (c * h) ^ (2 * n + 1) • (e (t₀ * h) - e 0)‖
        ≤ C_lip * c_max * (Cu + |s₀| * ‖e 0‖) * |h| ^ (2 * n + 2) +
            Cu * |h| ^ (2 * n + 2) +
            C₁ * |c| ^ (2 * n + 2) * |h| ^ (2 * n + 2) +
            |c| ^ (2 * n + 1) * (K_e * |t₀|) * |h| ^ (2 * n + 2) :=
          htri.trans (add_le_add (add_le_add (add_le_add ht1 (hu_est hh_δu)) ht3) ht4)
    _ ≤ C' * |h| ^ (2 * n + 2) := by
          have hp0 : 0 ≤ |h| ^ (2 * n + 2) := pow_nonneg (abs_nonneg h) _
          have hs0 : 0 ≤ |s₀| * ‖e 0‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
          dsimp only [C']; nlinarith

/-- **Yoshida–Suzuki Symmetric Multi-Stage Order-Raising Theorem**: if `Φ : ℝ → E → E` is jointly
$C^\infty$, satisfies `Φ 0 w = w` and `Φ (-h) (Φ h w) = w`, and has global smooth local order
`2 * n` (`1 ≤ n`) for `f : E → E`, then for any Yoshida–Suzuki weight list `γ` at level `n`,
`composeStep Φ γ` has global smooth local order `2 * n + 2` for `f`. -/
theorem HasSmoothLocalOrderFor.composeStep_of_yoshidaSuzuki {f : E → E} {n : ℕ} (_hn : 1 ≤ n)
    {Φ : ℝ → E → E} (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (hΦ_zero : ∀ w : E, Φ 0 w = w)
    (hΦ_symm : ∀ (h : ℝ) (w : E), Φ (-h) (Φ h w) = w)
    (hΦ_ord : HasSmoothLocalOrderFor f (2 * n) Φ)
    {γ : List ℝ} (hγ : IsYoshidaSuzukiWeights n γ) :
    HasSmoothLocalOrderFor f (2 * n + 2) (composeStep Φ γ) := by
  obtain ⟨hγ_rev, hγ_sum, hγ_odd⟩ := isYoshidaSuzukiWeights_iff.mp hγ
  suffices hΨ_odd : HasSmoothLocalOrderFor f (2 * n + 1) (composeStep Φ γ) from
    hΨ_odd.even_order_of_symmetric (contDiff_composeStep hΦ_cd γ) (composeStep_zero hΦ_zero γ)
      (composeStep_neg_self_of_reverse_eq hΦ_symm hγ_rev)
  intro y₀ y hy_cd hy0 hy_ode
  obtain ⟨yGlob, R, hyGlob_cd, hR_pos, hyGlob0, hyGlob_eq, hyGlob_ode⟩ :=
    exists_smooth_global_ode_curve hy_cd hy0 hy_ode
  let D : ℝ → ℝ → E := fun t τ ↦ Φ τ (yGlob t) - yGlob (t + τ)
  have hD_cd : ContDiff ℝ ∞ (Function.uncurry D) :=
    (hΦ_cd.comp (contDiff_snd.prodMk (hyGlob_cd.comp contDiff_fst))).sub
      (hyGlob_cd.comp (contDiff_fst.add contDiff_snd))
  have hD_big : ∀ᶠ t in 𝓝 (0 : ℝ),
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (D t) (fun τ ↦ τ ^ (2 * n + 1)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hR_pos)] with t ht
    simpa [D] using hΦ_ord.isBigO_shift hyGlob_cd (hyGlob_ode t ht)
  obtain ⟨e, δ₁, C₁, he_cd, hδ₁_pos, hC₁_nonneg, hD_est⟩ :=
    uniform_taylor_jet_remainder hD_cd (m := 2 * n) hD_big
  obtain ⟨K_e, hK_e_nonneg, hK_e⟩ := lipschitz_on_unit_ball_of_contDiff he_cd
  have hind : ∀ (l : List ℝ) (t₀ s₀ : ℝ) (u : ℝ → E),
      ContDiff ℝ ∞ u → u 0 = y₀ →
      (∃ δu Cu : ℝ, 0 < δu ∧ 0 ≤ Cu ∧
        ∀ {h : ℝ}, |h| < δu →
          ‖u h - yGlob (t₀ * h) - (s₀ * h ^ (2 * n + 1)) • e 0‖ ≤ Cu * |h| ^ (2 * n + 2)) →
      ∃ δ' C' : ℝ, 0 < δ' ∧ 0 ≤ C' ∧
        ∀ {h : ℝ}, |h| < δ' →
          ‖composeStep Φ l h (u h) - yGlob ((t₀ + l.sum) * h) -
              ((s₀ + (l.map (· ^ (2 * n + 1))).sum) * h ^ (2 * n + 1)) • e 0‖ ≤
            C' * |h| ^ (2 * n + 2) := by
    intro l
    induction l with
    | nil => intro t₀ s₀ u _ _ hu_est; simpa using hu_est
    | cons c l ihl =>
      intro t₀ s₀ u hu_cd hu0 ⟨δu, Cu, hδu_pos, hCu_nonneg, hu_est⟩
      obtain ⟨δ₁', C₁', hδ₁'_pos, hC₁'_nonneg, hu₁_est⟩ :=
        composeStep_single_step_error hΦ_cd hΦ_zero hyGlob_cd hyGlob0 hδ₁_pos hC₁_nonneg hK_e_nonneg
          (fun {t} {h} ht hh ↦ hD_est ht hh)
          (fun {t} ht ↦ hK_e ht)
          hu_cd hu0 hδu_pos hCu_nonneg hu_est
      obtain ⟨δ', C', hδ'_pos, hC'_nonneg, h_rec⟩ :=
        ihl (t₀ + c) (s₀ + c ^ (2 * n + 1)) (fun h ↦ Φ (c * h) (u h))
          (hΦ_cd.comp ((contDiff_const.mul contDiff_id).prodMk hu_cd))
          (by simp [hu0, hΦ_zero]) ⟨δ₁', C₁', hδ₁'_pos, hC₁'_nonneg, hu₁_est⟩
      refine ⟨δ', C', hδ'_pos, hC'_nonneg, fun hh ↦ ?_⟩
      simpa [composeStep_cons, add_assoc] using h_rec hh
  obtain ⟨δ_tot, C_tot, hδ_tot_pos, _, h_tot⟩ :=
    hind γ 0 0 (fun _ ↦ y₀) contDiff_const rfl
      ⟨1, 0, zero_lt_one, le_rfl, fun _ ↦ by simp [hyGlob0]⟩
  simp only [zero_add, hγ_sum, one_mul, hγ_odd, zero_mul, zero_smul, sub_zero] at h_tot
  have hbig_glob : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h ↦ composeStep Φ γ h y₀ - yGlob h) (fun h ↦ h ^ (2 * n + 2)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_tot, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_tot_pos] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simpa [Real.norm_eq_abs, norm_pow] using h_tot hh
  have hcongr_lhs :
      (fun h ↦ composeStep Φ γ h y₀ - yGlob h) =ᶠ[𝓝 (0 : ℝ)]
        fun h ↦ composeStep Φ γ h y₀ - y h :=
    hyGlob_eq.mono fun h hh ↦ by dsimp only; rw [hh]
  exact hbig_glob.congr' hcongr_lhs Filter.EventuallyEq.rfl

/-- Yoshida's 3-stage symmetric order-raising weights `(α, 1 - 2α, α)` where
`α = (2 - 2 ^ (1 / (2 * n + 1)))⁻¹`. -/
noncomputable def yoshidaTripleWeights (n : ℕ) : List ℝ :=
  let α : ℝ := (2 - Real.rpow 2 ((1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))⁻¹
  [α, 1 - 2 * α, α]

/-- Yoshida's 3-stage weights satisfy `IsYoshidaSuzukiWeights n` for every `1 ≤ n`. -/
theorem isYoshidaSuzukiWeights_yoshidaTripleWeights {n : ℕ} (hn : 1 ≤ n) :
    IsYoshidaSuzukiWeights n (yoshidaTripleWeights n) := by
  rw [isYoshidaSuzukiWeights_iff]
  dsimp only [yoshidaTripleWeights]
  let p : ℕ := 2 * n + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let r : ℝ := Real.rpow 2 ((1 : ℝ) / (p : ℝ))
  have hr_lt_two : r < 2 := by
    have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt1
  let α : ℝ := (2 - r)⁻¹
  have h1m2α : 1 - 2 * α = -r * α := by
    calc
      1 - 2 * α = ((2 - r) - 2) * (2 - r)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr_lt_two.ne')]
      _ = -r * α := by ring
  have hr_pow : r ^ p = 2 := by
    calc
      r ^ p = Real.rpow (Real.rpow 2 ((1 : ℝ) / (p : ℝ))) (p : ℝ) :=
        (Real.rpow_natCast _ p).symm
      _ = Real.rpow 2 ((1 : ℝ) / (p : ℝ) * (p : ℝ)) :=
        (Real.rpow_mul zero_le_two _ _).symm
      _ = 2 := by rw [one_div_mul_cancel hp_pos.ne']; exact Real.rpow_one 2
  refine ⟨by simp, by simp; ring, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change α ^ p + ((1 - 2 * α) ^ p + α ^ p) = 0
  rw [h1m2α, mul_pow, Odd.neg_pow ⟨n, rfl⟩ r, hr_pow]
  ring

/-- Suzuki's 5-stage symmetric order-raising weights `(α, α, 1 - 4α, α, α)` where
`α = (4 - 4 ^ (1 / (2 * n + 1)))⁻¹`. -/
noncomputable def suzukiFiveWeights (n : ℕ) : List ℝ :=
  let α : ℝ := (4 - Real.rpow 4 ((1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))⁻¹
  [α, α, 1 - 4 * α, α, α]

/-- Suzuki's 5-stage weights satisfy `IsYoshidaSuzukiWeights n` for every `1 ≤ n`. -/
theorem isYoshidaSuzukiWeights_suzukiFiveWeights {n : ℕ} (hn : 1 ≤ n) :
    IsYoshidaSuzukiWeights n (suzukiFiveWeights n) := by
  rw [isYoshidaSuzukiWeights_iff]
  dsimp only [suzukiFiveWeights]
  let p : ℕ := 2 * n + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let r : ℝ := Real.rpow 4 ((1 : ℝ) / (p : ℝ))
  have hr_lt_four : r < 4 := by
    have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) hlt1
  let α : ℝ := (4 - r)⁻¹
  have h1m4α : 1 - 4 * α = -r * α := by
    calc
      1 - 4 * α = ((4 - r) - 4) * (4 - r)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hr_lt_four.ne')]
      _ = -r * α := by ring
  have hr_pow : r ^ p = 4 := by
    calc
      r ^ p = Real.rpow (Real.rpow 4 ((1 : ℝ) / (p : ℝ))) (p : ℝ) :=
        (Real.rpow_natCast _ p).symm
      _ = Real.rpow 4 ((1 : ℝ) / (p : ℝ) * (p : ℝ)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4) _ _).symm
      _ = 4 := by rw [one_div_mul_cancel hp_pos.ne']; exact Real.rpow_one 4
  refine ⟨by simp, by simp; ring, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change α ^ p + (α ^ p + ((1 - 4 * α) ^ p + (α ^ p + α ^ p))) = 0
  rw [h1m4α, mul_pow, Odd.neg_pow ⟨n, rfl⟩ r, hr_pow]
  ring

/-- `m`-fold iterated Yoshida triple-jump weight list raising order `2` to `2 * (m + 1)`:
`iteratedYoshidaWeights 0 = [1]`, and `iteratedYoshidaWeights (m + 1)` nests each weight `c` of
`yoshidaTripleWeights (m + 1)` around `iteratedYoshidaWeights m`. -/
noncomputable def iteratedYoshidaWeights : ℕ → List ℝ
  | 0 => [1]
  | m + 1 => (yoshidaTripleWeights (m + 1)).flatMap fun c ↦
      (iteratedYoshidaWeights m).map (· * c)

/-- Base case `iteratedYoshidaWeights 0 = [1]`. -/
@[simp, grind =] lemma iteratedYoshidaWeights_zero : iteratedYoshidaWeights 0 = [1] := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma composeStep_flatMap_mul (Φ : ℝ → E → E) (l γ : List ℝ) (h : ℝ) (w : E) :
    composeStep Φ (l.flatMap fun c ↦ γ.map (· * c)) h w =
      composeStep (composeStep Φ γ) l h w := by
  induction l generalizing w with
  | nil => rfl
  | cons c l ih =>
    have hγ_mul : ∀ (g : List ℝ) (z : E),
        composeStep Φ (g.map (· * c)) h z = composeStep Φ g (c * h) z := by
      intro g
      induction g with
      | nil => intro z; rfl
      | cons a g ihg => intro z; simp only [List.map_cons, composeStep_cons, ihg]; ring_nf
    simp only [List.flatMap_cons, composeStep_append, hγ_mul, composeStep_cons, ih]

/-- **Iterated Yoshida Composition of Arbitrary Even Order**: starting from any jointly $C^\infty$,
time-symmetric one-step integrator `Φ` of global smooth local order `2` for `f`, `m`-fold iterated
Yoshida triple-jump composition `composeStep Φ (iteratedYoshidaWeights m)` is jointly $C^\infty$,
fixes `h = 0`, is time-symmetric, and has global smooth local order `2 * (m + 1)` for `f`. -/
theorem HasSmoothLocalOrderFor.composeStep_iteratedYoshidaWeights {f : E → E} {Φ : ℝ → E → E}
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (hΦ_zero : ∀ w : E, Φ 0 w = w)
    (hΦ_symm : ∀ (h : ℝ) (w : E), Φ (-h) (Φ h w) = w)
    (hΦ_ord : HasSmoothLocalOrderFor f 2 Φ) (m : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (composeStep Φ (iteratedYoshidaWeights m))) ∧
      (∀ w : E, composeStep Φ (iteratedYoshidaWeights m) 0 w = w) ∧
      (∀ (h : ℝ) (w : E), composeStep Φ (iteratedYoshidaWeights m) (-h)
        (composeStep Φ (iteratedYoshidaWeights m) h w) = w) ∧
      HasSmoothLocalOrderFor f (2 * (m + 1)) (composeStep Φ (iteratedYoshidaWeights m)) := by
  induction m with
  | zero =>
    refine ⟨contDiff_composeStep hΦ_cd [1], composeStep_zero hΦ_zero [1],
      composeStep_neg_self_of_reverse_eq hΦ_symm rfl, ?_⟩
    intro y₀ y hy_cd hy0 hy_ode
    simpa using hΦ_ord y₀ y hy_cd hy0 hy_ode
  | succ m ih =>
    obtain ⟨hΨ_cd, hΨ_zero, hΨ_symm, hΨ_ord⟩ := ih
    have hstep_eq : composeStep Φ (iteratedYoshidaWeights (m + 1)) =
        composeStep (composeStep Φ (iteratedYoshidaWeights m)) (yoshidaTripleWeights (m + 1)) := by
      ext h w
      exact composeStep_flatMap_mul Φ (yoshidaTripleWeights (m + 1)) (iteratedYoshidaWeights m) h w
    have hyoshida := isYoshidaSuzukiWeights_yoshidaTripleWeights (n := m + 1) (by omega)
    rw [hstep_eq]
    refine ⟨contDiff_composeStep hΨ_cd _, composeStep_zero hΨ_zero _,
      composeStep_neg_self_of_reverse_eq hΨ_symm hyoshida.1, ?_⟩
    simpa [Nat.mul_add] using
      hΨ_ord.composeStep_of_yoshidaSuzuki (by omega) hΨ_cd hΨ_zero hΨ_symm hyoshida

end EvenOrderAndYoshida

/-! ### Spatial Fréchet Derivative Order Preservation -/

section FDerivOrder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedDeriv_clm_apply {G : ℝ → (E →L[ℝ] F)} (hG_cd : ContDiff ℝ ∞ G)
    (v : E) (k : ℕ) (h : ℝ) :
    iteratedDeriv k G h v = iteratedDeriv k (fun t : ℝ ↦ G t v) h := by
  induction k generalizing G h with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hda : ∀ t : ℝ, deriv (fun u : ℝ ↦ G u v) t =
        ContinuousLinearMap.apply ℝ F v (deriv G t) := fun t ↦
      ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t
        ((hG_cd.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
    have hG'_cd : ContDiff ℝ ∞ (deriv G) := by
      have heq : deriv G = fun t : ℝ ↦ fderiv ℝ G t 1 := by
        ext t x
        have hd : HasDerivAt G (fderiv ℝ G t 1) t :=
          ((hG_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.hasDerivAt
        exact ContinuousLinearMap.ext_iff.mp hd.deriv x
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (1 : ℝ)).contDiff).comp
        (hG_cd.fderiv_right (by simp))
    rw [ih hG'_cd h]
    congr 1; funext t; exact (hda t).symm

private lemma iteratedDeriv_comm_deriv_zero {φ : ℝ → ℝ → F}
    (hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ)) (m : ℕ) :
    iteratedDeriv m (fun h : ℝ ↦ deriv (fun s : ℝ ↦ φ s h) 0) 0 =
      deriv (fun s : ℝ ↦ iteratedDeriv m (φ s) 0) 0 := by
  have h_lhs : (fun h : ℝ ↦ deriv (fun s : ℝ ↦ φ s h) 0) =
      fun h : ℝ ↦ fderiv ℝ (Function.uncurry φ) (0, h) (1, 0) := by
    ext h
    have hline : HasFDerivAt (fun s : ℝ ↦ (s, h))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) h (0 : ℝ))
    have hcomp := (((hφ_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp (0 : ℝ)
      hline).hasDerivAt
    have hd : HasDerivAt (fun s : ℝ ↦ φ s h) (fderiv ℝ (Function.uncurry φ) (0, h) (1, 0)) 0 := by
      simpa [Function.comp_def] using hcomp
    exact hd.deriv
  rw [h_lhs]
  have h_iter : ∀ (k : ℕ) (g : ℝ → ℝ → F), ContDiff ℝ ∞ (Function.uncurry g) →
      iteratedDeriv k (fun h : ℝ ↦ fderiv ℝ (Function.uncurry g) (0, h) (1, 0)) 0 =
        deriv (fun s : ℝ ↦ iteratedDeriv k (g s) 0) 0 := by
    intro k
    induction k with
    | zero =>
      intro g hg_cd
      rw [iteratedDeriv_zero]
      have hline : HasFDerivAt (fun s : ℝ ↦ (s, (0 : ℝ)))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
        (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ))
      have hcomp := (((hg_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp (0 : ℝ)
        hline).hasDerivAt
      have hd : HasDerivAt (fun s : ℝ ↦ g s 0) (fderiv ℝ (Function.uncurry g) (0, 0) (1, 0)) 0 := by
        simpa [Function.comp_def] using hcomp
      exact hd.deriv.symm
    | succ k ihk =>
      intro g hg_cd
      let g' : ℝ → ℝ → F := fun s h ↦ fderiv ℝ (Function.uncurry g) (s, h) (0, 1)
      have hg'_cd : ContDiff ℝ ∞ (Function.uncurry g') :=
        ((ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).contDiff).comp
          (hg_cd.fderiv_right (by simp))
      have h_deriv_comm : deriv (fun h : ℝ ↦ fderiv ℝ (Function.uncurry g) (0, h) (1, 0)) =
          fun h : ℝ ↦ fderiv ℝ (Function.uncurry g') (0, h) (1, 0) := by
        ext h
        have hsymm :=
          ((hg_cd.contDiffAt (x := ((0 : ℝ), h))).isSymmSndFDerivAt
            (by simp : minSmoothness ℝ 2 ≤ ∞)).eq (0, 1) (1, 0)
        have h1 : deriv (fun t : ℝ ↦ fderiv ℝ (Function.uncurry g) (0, t) (1, 0)) h =
            fderiv ℝ (fderiv ℝ (Function.uncurry g)) (0, h) (0, 1) (1, 0) := by
          have hfd := (((hg_cd.fderiv_right (m := ∞) (by simp)).differentiable
            (by simp)).differentiableAt (x := ((0 : ℝ), h))).hasFDerivAt
          have hline : HasFDerivAt (fun t : ℝ ↦ ((0 : ℝ), t))
              ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) h :=
            (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) h).prodMk (hasFDerivAt_id h)
          have hcomp := (((ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp h
            (hfd.comp h hline)).hasDerivAt).deriv
          simpa [Function.comp_def] using hcomp
        have h2 : fderiv ℝ (Function.uncurry g') (0, h) (1, 0) =
            fderiv ℝ (fderiv ℝ (Function.uncurry g)) (0, h) (1, 0) (0, 1) := by
          have hfd := (((hg_cd.fderiv_right (m := ∞) (by simp)).differentiable
            (by simp)).differentiableAt (x := ((0 : ℝ), h))).hasFDerivAt
          have hcomp := ((ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp
            ((0 : ℝ), h) hfd)
          exact hcomp.fderiv ▸ rfl
        rw [h1, h2, hsymm]
      rw [iteratedDeriv_succ', h_deriv_comm, ihk g' hg'_cd]
      congr 1; ext s
      have heq_g' : g' s = deriv (g s) := by
        ext h
        have hline : HasFDerivAt (fun u : ℝ ↦ (s, u))
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) h :=
          (hasFDerivAt_const (𝕜 := ℝ) s h).prodMk (hasFDerivAt_id h)
        have hcomp := (((hg_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp h
          hline).hasDerivAt
        have hd : HasDerivAt (g s) (fderiv ℝ (Function.uncurry g) (s, h) (0, 1)) h := by
          simpa [Function.comp_def] using hcomp
        exact hd.deriv.symm
      rw [heq_g']
      exact congrFun (iteratedDeriv_succ' (n := k) (f := g s)).symm 0
  exact h_iter m φ hφ_cd

/-- **Spatial Fréchet Derivative Order Preservation**: if `G : ℝ → E → F` is jointly $C^\infty$ on
`ℝ × E` and `G h z = O(h ^ (p + 1))` as `h → 0` for every `z` in an open neighborhood `U` of `z₀`,
then its spatial Fréchet derivative satisfies `fderiv ℝ (G h) z₀ = O(h ^ (p + 1))` as `h → 0`. -/
theorem isBigO_fderiv_of_isBigO_smooth {G : ℝ → E → F}
    (hG_cd : ContDiff ℝ ∞ (Function.uncurry G)) {U : Set E} (hU : IsOpen U) {z₀ : E}
    (hz₀ : z₀ ∈ U) {p : ℕ}
    (hG_big : ∀ z ∈ U, Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ G h z) (fun h ↦ h ^ (p + 1))) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun h ↦ fderiv ℝ (G h) z₀) (fun h ↦ h ^ (p + 1)) := by
  let DG : ℝ → (E →L[ℝ] F) :=
    fun h ↦ fderiv ℝ (Function.uncurry G) (h, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ E
  have hDG_cd : ContDiff ℝ ∞ DG :=
    (((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)).contDiff).comp
      ((hG_cd.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const))
  have hDG_eq : ∀ h : ℝ, fderiv ℝ (G h) z₀ = DG h := fun h ↦ by
    have hinr : HasFDerivAt (fun z : E ↦ (h, z)) (ContinuousLinearMap.inr ℝ ℝ E) z₀ := by
      have hp := (hasFDerivAt_const (𝕜 := ℝ) h z₀).prodMk (hasFDerivAt_id z₀)
      have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E) =
          ContinuousLinearMap.inr ℝ ℝ E := by ext v <;> simp
      rwa [heq] at hp
    exact (((hG_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp z₀ hinr).fderiv
  simp_rw [hDG_eq]
  refine isBigO_of_iteratedDeriv_eq_zero hDG_cd fun k hk ↦ ?_
  ext v
  rw [iteratedDeriv_clm_apply hDG_cd v k 0, zero_apply]
  let ψ : ℝ → ℝ → F := fun s h ↦ G h (z₀ + s • v)
  have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    hG_cd.comp (contDiff_snd.prodMk (contDiff_const.add (contDiff_fst.smul contDiff_const)))
  have hψ_deriv_h0 : ∀ᶠ s in 𝓝 (0 : ℝ), iteratedDeriv k (ψ s) 0 = 0 := by
    have hcont_s : ContinuousAt (fun s : ℝ ↦ z₀ + s • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    filter_upwards [hcont_s.tendsto.eventually (hU.mem_nhds (by simpa using hz₀))] with s hs
    exact iteratedDeriv_eq_zero_of_isBigO (hψ_cd.comp (contDiff_const.prodMk contDiff_id))
      (hG_big (z₀ + s • v) hs) k hk
  have hexchange : (fun h : ℝ ↦ DG h v) = fun h ↦ deriv (fun s : ℝ ↦ ψ s h) 0 := by
    ext h
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ + s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const v).const_add z₀
    have hcomp := (((hG_cd.differentiable (by simp)).differentiableAt).hasFDerivAt.comp (0 : ℝ)
      ((hasFDerivAt_const (𝕜 := ℝ) h (0 : ℝ)).prodMk hline.hasFDerivAt)).hasDerivAt
    have hd : HasDerivAt (fun s : ℝ ↦ ψ s h) (DG h v) 0 := by
      simpa [ψ, DG, Function.comp_def] using hcomp
    exact hd.deriv.symm
  rw [hexchange, iteratedDeriv_comm_deriv_zero hψ_cd k, Filter.EventuallyEq.deriv_eq hψ_deriv_h0]
  simp

end FDerivOrder

end SymmetricComposition
