module

public import PaperLib.Analysis.SpecialFunctions.MultinomialMittagLeffler.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Multinomial Mittag-Leffler Resolvents, Volterra Equations, and Multi-Term Caputo Solutions

Develops the fractional calculus and resolvent theory for the multinomial Mittag-Leffler kernel
$\mathcal{F}_{(\mu_1, \dots, \mu_m), \beta}(t; c) =
t^{\beta - 1} E_{\mu, \beta}(-c_1 t^{\mu_1}, \dots, -c_m t^{\mu_m})$:

1. **Riemann–Liouville resolvent identities**: termwise fractional integration
   $(I_{0^+}^\alpha \mathcal{F}_{\mu, \beta}(\cdot; c))(t) =
   \mathcal{F}_{\mu, \beta + \alpha}(t; c)$ and the Luchko–Gorenflo resolvent equation
   $\mathcal{F}_{\mu, \beta}(t; c) + \sum_{j=1}^m c_j (I_{0^+}^{\mu_j}
   \mathcal{F}_{\mu, \beta}(\cdot; c))(t) = t^{\beta - 1} / \Gamma(\beta)$.
2. **Volterra convolution solutions**: continuity on $[0, T]$ and exact Volterra integral
   equation $w(t) + \sum_{j=1}^m c_j (I_{0^+}^{\mu_j} w)(t) = (I_{0^+}^\alpha v)(t)$ for
   $w(t) = \int_0^t \mathcal{F}_{\mu, \alpha}(t - s; c)\,v(s)\,ds$ with $v \in C[0, T]$.
3. **Multi-term homogeneous Caputo equations**: complete monotonicity of the multi-term kernel,
   positive-term shift decomposition, integral identity for $y(t) = 1 - \lambda t^{\alpha_1}
   E_{\mu, 1 + \alpha_1}(-c t^\mu)$, and exact verification of the multi-term Caputo homogeneous
   initial-value ODE for both $\alpha_1 < 1$ and $\alpha_1 = 1$.

## Main declarations

- `Real.riemannLiouvilleIntegral_multinomialMittagLefflerKernel`,
  `Real.multinomialMittagLefflerKernel_add_sum_riemannLiouvilleIntegral`.
- `Real.integral_multinomialMittagLefflerKernel_mul_sub_eq`,
  `Real.continuousOn_volterra_multinomialMittagLefflerKernel`,
  `Real.volterra_multinomialMittagLefflerKernel_identity`.
- `Real.multitermKernel_isCompletelyMonotoneOnIoi`,
  `Real.homog_eq_one_sub_mul_riemannLiouvilleIntegral`,
  `Real.homog_eq_multinomialMittagLeffler_add_sum`,
  `Real.homog_add_sum_riemannLiouvilleIntegral_sub_one`,
  `Real.homog_add_sum_riemannLiouvilleIntegral_eq_one`,
  `Real.homog_caputo_ode_of_lt_one`, `Real.homog_caputo_ode_of_eq_one`.

## References

* Natalia Kopteva, Martin Stynes, *A posteriori error analysis for variable-coefficient
  multiterm time-fractional subdiffusion equations*, arXiv:2202.13357 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Riemann–Liouville Resolvent Identities -/

private noncomputable def rlTerm {m : ℕ} (μ : Fin m → ℝ) (β : ℝ) (s : Fin m → ℝ)
    (κ : Fin m → ℕ) : ℝ :=
  ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
    Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))

private noncomputable def rlLayer {m : ℕ} (μ : Fin m → ℝ) (β : ℝ) (s : Fin m → ℝ)
    (k : ℕ) : ℝ :=
  ∑ κ ∈ Finset.Nat.antidiagonalTuple m k, rlTerm μ β s κ

private lemma rl_rpow_sum_eq_prod {m : ℕ} {t : ℝ} (ht : 0 < t) (f : Fin m → ℝ) :
    t ^ (∑ j : Fin m, f j) = ∏ j : Fin m, t ^ f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Real.rpow_add ht, ih]

private lemma rl_add_sum_mul_pos {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {β : ℝ} (hβ : 0 < β) (κ : Fin m → ℕ) :
    0 < β + ∑ j : Fin m, μ j * (κ j : ℝ) :=
  add_pos_of_pos_of_nonneg hβ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j).le (Nat.cast_nonneg _))

private lemma integrableOn_rl_rpow_sub_rpow {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (γ - 1)) (Ioo 0 t) := by
  have hI : IntervalIntegrable (fun s : ℝ ↦ |s - 0| ^ (γ - 1) * |s - t| ^ (α - 1)) volume 0 t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
  have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * s ^ (γ - 1)) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hI).congr_fun (fun s hs ↦ by
      dsimp only; rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub, mul_comm])
      measurableSet_Ioo
  exact IntegrableOn.congr_fun (h1.const_mul (Real.Gamma α)⁻¹)
    (fun _ _ ↦ by rw [div_eq_mul_inv]; ring) measurableSet_Ioo

private noncomputable def rlKernelTerm {m : ℕ} (μ : Fin m → ℝ) (α β : ℝ)
    (c : Fin m → ℝ) (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ((t - s) ^ (α - 1) / Real.Gamma α) * (s ^ (β - 1) * rlLayer μ β (fun j ↦ -c j * s ^ μ j) k)

private lemma rlKernelTerm_eq_on {m : ℕ} (μ : Fin m → ℝ) (α β : ℝ) (c : Fin m → ℝ)
    (t : ℝ) (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t) :
    rlKernelTerm μ α β c t k s =
      ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
        ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-c j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) *
          (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β + ∑ j, μ j * (κ j : ℝ) - 1)) := by
  rw [rlKernelTerm, rlLayer, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hs0 : 0 < s := hs.1
  have hprod : (∏ j : Fin m, (-c j * s ^ μ j) ^ κ j) =
      (∏ j : Fin m, (-c j) ^ κ j) * s ^ (∑ j : Fin m, μ j * (κ j : ℝ)) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
      ← rl_rpow_sum_eq_prod hs0]
  have hpow : s ^ (β - 1) * s ^ (∑ j : Fin m, μ j * (κ j : ℝ)) =
      s ^ (β + ∑ j : Fin m, μ j * (κ j : ℝ) - 1) := by rw [← Real.rpow_add hs0]; congr 1; ring
  dsimp only [rlTerm]; rw [hprod]
  calc ((t - s) ^ (α - 1) / Real.Gamma α) * (s ^ (β - 1) * ((Nat.multinomial Finset.univ κ : ℝ) *
          ((∏ j, (-c j) ^ κ j) * s ^ ∑ j, μ j * (κ j : ℝ)) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))))
      = ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-c j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) * (((t - s) ^ (α - 1) / Real.Gamma α) *
          (s ^ (β - 1) * s ^ ∑ j, μ j * (κ j : ℝ))) := by ring
    _ = _ := by rw [hpow]

private lemma integrableOn_rlKernelTerm {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Fin m → ℝ) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (rlKernelTerm μ α β c t k) (Ioo 0 t) :=
  IntegrableOn.congr_fun (integrable_finsetSum _ fun κ _ ↦ (integrableOn_rl_rpow_sub_rpow hα
    (rl_add_sum_mul_pos hμ hβ κ) ht).const_mul _)
    (fun _ hs ↦ (rlKernelTerm_eq_on μ α β c t k hs).symm) measurableSet_Ioo

private lemma integral_rlKernelTerm {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Fin m → ℝ) (ht : 0 < t) (k : ℕ) :
    (∫ s in Ioo (0 : ℝ) t, rlKernelTerm μ α β c t k s) =
      t ^ (β + α - 1) * rlLayer μ (β + α) (fun j ↦ -c j * t ^ μ j) k := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ rlKernelTerm_eq_on μ α β c t k hs,
    integral_finsetSum _ fun κ _ ↦
      (integrableOn_rl_rpow_sub_rpow hα (rl_add_sum_mul_pos hμ hβ κ) ht).const_mul _]
  have hterm : ∀ κ ∈ Finset.Nat.antidiagonalTuple m k,
      (∫ s in Ioo (0 : ℝ) t, ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-c j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) *
          (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β + ∑ j, μ j * (κ j : ℝ) - 1))) =
        t ^ (β + α - 1) * rlTerm μ (β + α) (fun j ↦ -c j * t ^ μ j) κ := by
    intro κ _; have hpos := rl_add_sum_mul_pos hμ hβ κ
    have hG_ne := (Real.Gamma_pos_of_pos hpos).ne'
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
      (α := α) (β := β + ∑ j, μ j * (κ j : ℝ) - 1) (a := 0) (x := t) hα (by linarith) ht
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    simp_rw [smul_eq_mul, sub_zero, sub_add_cancel] at hrl; rw [integral_const_mul, hrl]
    have hpow_t : t ^ (α + (β + ∑ j : Fin m, μ j * (κ j : ℝ) - 1)) =
        t ^ (β + α - 1) * ∏ j : Fin m, (t ^ μ j) ^ κ j := by
      rw [show α + (β + ∑ j : Fin m, μ j * (κ j : ℝ) - 1) =
          (β + α - 1) + ∑ j : Fin m, μ j * (κ j : ℝ) by ring, Real.rpow_add ht,
        rl_rpow_sum_eq_prod ht]
      congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    have hprod_mul : (∏ j : Fin m, (-c j) ^ κ j) * (∏ j : Fin m, (t ^ μ j) ^ κ j) =
        ∏ j : Fin m, (-c j * t ^ μ j) ^ κ j := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
    rw [hpow_t, show α + (β + ∑ j : Fin m, μ j * (κ j : ℝ) - 1) + 1 =
        β + α + ∑ j : Fin m, μ j * (κ j : ℝ) by ring, rlTerm,
      show ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-c j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) * (Real.Gamma (β + ∑ j, μ j * (κ j : ℝ)) /
          Real.Gamma (β + α + ∑ j, μ j * (κ j : ℝ)) * (t ^ (β + α - 1) * ∏ j, (t ^ μ j) ^ κ j)) =
        t ^ (β + α - 1) * ((Nat.multinomial Finset.univ κ : ℝ) * ((∏ j, (-c j) ^ κ j) *
          (∏ j, (t ^ μ j) ^ κ j)) / Real.Gamma (β + α + ∑ j, μ j * (κ j : ℝ))) by
        field_simp [hG_ne], hprod_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, rlLayer]

private lemma summable_integral_norm_rlKernelTerm {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Fin m → ℝ) (ht : 0 < t) :
    Summable fun k : ℕ ↦ ∫ s in Ioo (0 : ℝ) t, ‖rlKernelTerm μ α β c t k s‖ := by
  let cAbs : Fin m → ℝ := fun j ↦ -|c j|
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_multinomialMittagLeffler hμ (β + α) (fun j ↦ -cAbs j * t ^ μ j)).mul_left
      (t ^ (β + α - 1)))
  have hmaj := integral_rlKernelTerm hμ hα hβ cAbs ht k
  dsimp only [rlLayer, rlTerm] at hmaj; rw [← hmaj]
  refine setIntegral_mono_on (integrableOn_rlKernelTerm hμ hα hβ c ht k).norm
    (integrableOn_rlKernelTerm hμ hα hβ cAbs ht k) measurableSet_Ioo fun s hs ↦ ?_
  rw [Real.norm_eq_abs, rlKernelTerm_eq_on μ α β c t k hs,
    rlKernelTerm_eq_on μ α β cAbs t k hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ ↦ ?_)
  have habs_prod : |∏ j : Fin m, (-c j) ^ κ j| = ∏ j : Fin m, (-cAbs j) ^ κ j := by
    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [cAbs, abs_pow]
  rw [abs_mul, abs_div, abs_mul, Nat.abs_cast, habs_prod,
    abs_of_pos (Real.Gamma_pos_of_pos (rl_add_sum_mul_pos hμ hβ κ)),
    abs_of_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)
      (Real.Gamma_pos_of_pos hα)) (Real.rpow_pos_of_pos hs.1 _))]

/-- **Fractional integration of multinomial Mittag-Leffler kernels**: for $\mu_j > 0$, $\alpha > 0$,
$\beta > 0$, and $t > 0$,
$(I_{0^+}^\alpha \mathcal{F}_{\mu, \beta}(\cdot; c))(t) =
\mathcal{F}_{\mu, \beta + \alpha}(t; c)$. -/
theorem riemannLiouvilleIntegral_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Fin m → ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ multinomialMittagLefflerKernel μ β s c) t =
      multinomialMittagLefflerKernel μ (β + α) t c := by
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_rlKernelTerm hμ hα hβ c ht k)
    (summable_integral_norm_rlKernelTerm hμ hα hβ c ht)
  have hint_eq : MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ multinomialMittagLefflerKernel μ β s c) t =
      ∫ s in Ioo (0 : ℝ) t, (∑' k : ℕ, rlKernelTerm μ α β c t k s) := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, multinomialMittagLefflerKernel_def,
      ← (hasSum_multinomialMittagLeffler hμ β (fun j ↦ -c j * s ^ μ j)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]; rfl
  have hRHS := (hasSum_multinomialMittagLeffler hμ (β + α)
    (fun j ↦ -c j * t ^ μ j)).mul_left (t ^ (β + α - 1))
  rw [funext (integral_rlKernelTerm hμ hα hβ c ht)] at htsum
  rw [hint_eq, htsum.unique hRHS, multinomialMittagLefflerKernel_def]

/-- **Luchko–Gorenflo resolvent integral identity**: for $\mu_j > 0$, $\beta > 0$, and $t > 0$,
$\mathcal{F}_{\mu, \beta}(t; c) + \sum_{j=1}^m c_j (I_{0^+}^{\mu_j}
\mathcal{F}_{\mu, \beta}(\cdot; c))(t) = \frac{t^{\beta - 1}}{\Gamma(\beta)}$. -/
theorem multinomialMittagLefflerKernel_add_sum_riemannLiouvilleIntegral {m : ℕ}
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j) {β t : ℝ} (hβ : 0 < β) (c : Fin m → ℝ) (ht : 0 < t) :
    multinomialMittagLefflerKernel μ β t c +
        ∑ j : Fin m, c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0
          (fun s ↦ multinomialMittagLefflerKernel μ β s c) t =
      t ^ (β - 1) / Real.Gamma β := by
  have hshift := inv_Gamma_add_sum_mul_multinomialMittagLeffler hμ β (fun j ↦ -c j * t ^ μ j)
  have hterms : ∀ j : Fin m, c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0
        (fun s ↦ multinomialMittagLefflerKernel μ β s c) t =
      t ^ (β - 1) * (-((-c j * t ^ μ j) *
        multinomialMittagLeffler μ (β + μ j) (fun i ↦ -c i * t ^ μ i))) := fun j ↦ by
    rw [riemannLiouvilleIntegral_multinomialMittagLefflerKernel hμ (hμ j) hβ c ht,
      multinomialMittagLefflerKernel_def, show β + μ j - 1 = (β - 1) + μ j by ring,
      Real.rpow_add ht]; ring
  simp_rw [hterms, ← Finset.mul_sum, multinomialMittagLefflerKernel_def, ← mul_add,
    Finset.sum_neg_distrib]
  rw [show multinomialMittagLeffler μ β (fun j ↦ -c j * t ^ μ j) +
      -(∑ j : Fin m, (-c j * t ^ μ j) *
        multinomialMittagLeffler μ (β + μ j) (fun i ↦ -c i * t ^ μ i)) =
      (Real.Gamma β)⁻¹ by linarith, div_eq_mul_inv]

/-! ### Volterra Convolution Solutions -/

private lemma measurable_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) (β : ℝ) (c : Fin m → ℝ) :
    Measurable fun s ↦ multinomialMittagLefflerKernel μ β s c := by
  simp_rw [multinomialMittagLefflerKernel_def]
  exact (measurable_id.pow_const _).mul ((continuous_multinomialMittagLeffler hμ β).comp
    (continuous_pi fun j ↦ continuous_const.mul (Real.continuous_rpow_const (hμ j).le))).measurable

private lemma norm_multinomialMittagLefflerKernel_le {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) (β : ℝ) (c : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ s ∈ Ioo 0 T, ‖multinomialMittagLefflerKernel μ β s c‖ ≤ M * s ^ (β - 1) := by
  have hcont : ContinuousOn
      (fun s ↦ s ^ (0 : ℝ) * multinomialMittagLeffler μ β (fun j ↦ -c j * s ^ μ j)) (Icc 0 T) :=
    (continuousOn_rpow_mul_multinomialMittagLeffler hμ le_rfl β c).mono Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨M, (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩), fun s hs ↦ ?_⟩
  rw [multinomialMittagLefflerKernel_def, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using hM s (Ioo_subset_Icc_self hs))
    (Real.rpow_nonneg hs.1.le _)

private lemma integrableOn_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {β t : ℝ} (hβ : 0 < β) (c : Fin m → ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ multinomialMittagLefflerKernel μ β s c) (Ioo 0 t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · obtain ⟨M, _, hM⟩ := norm_multinomialMittagLefflerKernel_le hμ β c ht
    have hpow : IntegrableOn (fun s : ℝ ↦ M * s ^ (β - 1)) (Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul M
    have hmeas : AEStronglyMeasurable (fun s ↦ multinomialMittagLefflerKernel μ β s c)
        (volume.restrict (Ioo 0 t)) :=
      ((continuousOn_multinomialMittagLefflerKernel hμ β c).mono
        Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
    exact hpow.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hM))

private lemma exists_continuous_eqOn_Icc_norm_le {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖g t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun t ↦ f (clamp t),
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem,
    fun t ht ↦ by simp [clamp, min_eq_right ht.2, max_eq_right ht.1], M,
    (norm_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩

/-- Change of variables in the Volterra convolution:
$\int_0^t \mathcal{F}_{\mu, \alpha}(t - s; c)\,v(s)\,ds =
\int_0^t \mathcal{F}_{\mu, \alpha}(s; c)\,v(t - s)\,ds$. -/
theorem integral_multinomialMittagLefflerKernel_mul_sub_eq {m : ℕ} (μ : Fin m → ℝ)
    (α t : ℝ) (c : Fin m → ℝ) (v : ℝ → ℝ) :
    (∫ s in Ioo (0 : ℝ) t, multinomialMittagLefflerKernel μ α (t - s) c * v s) =
      ∫ s in Ioo (0 : ℝ) t, multinomialMittagLefflerKernel μ α s c * v (t - s) := by
  rcases le_or_gt t 0 with hle | ht
  · simp [Ioo_eq_empty_of_le hle]
  · rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s ↦ multinomialMittagLefflerKernel μ α s c * v (t - s)) t (a := 0) (b := t)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp; exact hcomp

/-- Continuity on $[0, T]$ of the Volterra convolution $t \mapsto \int_0^t
\mathcal{F}_{\mu, \alpha}(t - s; c)\,v(s)\,ds$ for $\mu_j > 0$, $\alpha > 0$, and
$v \in C[0, T]$. -/
theorem continuousOn_volterra_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {α T : ℝ} (hα : 0 < α) (c : Fin m → ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in Ioo (0 : ℝ) t,
      multinomialMittagLefflerKernel μ α (t - s) c * v s) (Icc 0 T) := by
  rcases le_or_gt T 0 with hle | hT
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [continuousOn_singleton]
    · rw [Icc_eq_empty (not_le.mpr hlt)]; exact continuousOn_empty _
  · obtain ⟨vext, hvext_cont, hvext_eq, Mv, hMv_nn, hvext_le⟩ :=
      exists_continuous_eqOn_Icc_norm_le hT.le hv
    obtain ⟨MK, hMK_nn, hMK⟩ := norm_multinomialMittagLefflerKernel_le hμ α c hT.le
    let K : ℝ → ℝ := fun u ↦ multinomialMittagLefflerKernel μ α u c
    let ν : Measure ℝ := volume.restrict (Ioo 0 T)
    let G : ℝ → ℝ → ℝ := fun t u ↦ (Ioo 0 t).indicator (fun u ↦ K u * vext (t - u)) u
    have hdom : Integrable (fun u : ℝ ↦ (MK * Mv) * u ^ (α - 1)) ν :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    have hcont : Continuous fun t ↦ ∫ u, G t u ∂ν := by
      rw [continuous_iff_continuousAt]; intro t₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun t ↦ AEStronglyMeasurable.indicator
          ((((continuousOn_multinomialMittagLefflerKernel hμ α c).mono
            Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo).mul
            (hvext_cont.comp (continuous_const.sub continuous_id) |>.aestronglyMeasurable))
          measurableSet_Ioo
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hut : u ∈ Ioo 0 t
        · simp only [G, indicator_of_mem hut, norm_mul]
          calc ‖K u‖ * ‖vext (t - u)‖ ≤ (MK * u ^ (α - 1)) * Mv :=
                mul_le_mul (hMK u hu) (hvext_le _) (norm_nonneg _)
                  (mul_nonneg hMK_nn (Real.rpow_nonneg hu.1.le _))
            _ = (MK * Mv) * u ^ (α - 1) := by ring
        · simp only [G, indicator_of_notMem hut, norm_zero]
          exact mul_nonneg (mul_nonneg hMK_nn hMv_nn) (Real.rpow_nonneg hu.1.le _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (show ∀ᵐ u ∂volume, u ≠ t₀ by rw [ae_iff]; simp)] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · refine (Continuous.continuousAt (by fun_prop :
              Continuous fun t : ℝ ↦ K u * vext (t - u))).congr ?_
          filter_upwards [Ioi_mem_nhds hlt_u] with t ht
          simp only [G, indicator_of_mem (s := Ioo 0 t) ⟨hu.1, mem_Ioi.mp ht⟩]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt_u] with t ht
          simp only [G, indicator_of_notMem (s := Ioo 0 t) fun h ↦ by linarith [h.2, mem_Iio.mp ht]]
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    rw [integral_multinomialMittagLefflerKernel_mul_sub_eq]; dsimp only [G]
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [hvext_eq ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩]

private lemma integrableOn_prod_rpow_triangle {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht : 0 < t) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      if p.2 < p.1 then (t - p.1) ^ (γ - 1) * (p.1 - p.2) ^ (α - 1) else 0)
      (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 t); let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let H : ℝ × ℝ → ℝ := S.indicator fun p ↦ (t - p.1) ^ (γ - 1) * (p.1 - p.2) ^ (α - 1)
  have hH_meas : AEStronglyMeasurable H (ν.prod ν) :=
    AEStronglyMeasurable.indicator (((measurable_const.sub measurable_fst).pow_const _).mul
      ((measurable_fst.sub measurable_snd).pow_const _)).aestronglyMeasurable
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h_int : IntegrableOn H (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hH_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hint : Integrable ((Ioo 0 r).indicator
          fun u ↦ (t - r) ^ (γ - 1) * (r - u) ^ (α - 1)) ν := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le)]
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 r :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 : IntervalIntegrable (fun u : ℝ ↦ (r - u) ^ (α - 1)) volume 0 r := by
          simpa [sub_self] using (h0.comp_sub_left r).symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp h1).const_mul _
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp only [H, S]; by_cases hur : u < r
      · rw [indicator_of_mem (s := Ioo 0 r) ⟨hu.1, hur⟩,
          indicator_of_mem (s := S) (show (r, u) ∈ S from hur)]
      · rw [indicator_of_notMem (s := Ioo 0 r) (fun h ↦ hur h.2),
          indicator_of_notMem (s := S) (show (r, u) ∉ S from hur)]
    · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 t :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun r : ℝ ↦ (t - r) ^ (γ - 1)) volume 0 t := by
        simpa [sub_self] using (h0.comp_sub_left t).symm
      refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h1).const_mul
        (t ^ α / α)).mono' hH_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_norm : ∫ u, ‖H (r, u)‖ ∂ν =
          ∫ u in Ioo 0 r, (t - r) ^ (γ - 1) * (r - u) ^ (α - 1) := by
        have h1 : (fun u ↦ ‖H (r, u)‖) =ᵐ[ν]
            (Ioo 0 r).indicator fun u ↦ (t - r) ^ (γ - 1) * (r - u) ^ (α - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          dsimp only [H, S]; by_cases hur : u < r
          · rw [indicator_of_mem (s := S) (show (r, u) ∈ S from hur),
              indicator_of_mem (s := Ioo 0 r) ⟨hu.1, hur⟩,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
                (Real.rpow_nonneg (sub_pos.mpr hur).le _))]
          · rw [indicator_of_notMem (s := S) (show (r, u) ∉ S from hur),
              indicator_of_notMem (s := Ioo 0 r) (fun h ↦ hur h.2), norm_zero]
        rw [integral_congr_ae h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le)]
      have hinner : ∫ u in Ioo 0 r, (r - u) ^ (α - 1) = r ^ α / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) r, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, sub_zero, Real.zero_rpow hα.ne',
          sub_zero]
      rw [heq_norm, integral_const_mul, hinner, mul_comm (t ^ α / α)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hr.1.le hr.2.le hα.le) hα.le) (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
  exact h_int.congr_fun (fun p _ ↦ by by_cases hp : p.2 < p.1 <;> simp [H, S, hp])
    (measurableSet_Ioo.prod measurableSet_Ioo)

/-- **Volterra convolution solution corollary** (`[LG99, Thm 4.1]`): for $\mu_j > 0$, $\alpha > 0$,
and $v \in C[0, T]$, the Volterra convolution $w(t) = \int_0^t \mathcal{F}_{\mu, \alpha}(t - s; c)
\,v(s)\,ds$ satisfies
$w(t) + \sum_{j=1}^m c_j (I_{0^+}^{\mu_j} w)(t) = (I_{0^+}^\alpha v)(t)$ for all $t \in [0, T]$. -/
theorem volterra_multinomialMittagLefflerKernel_identity {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {α T : ℝ} (hα : 0 < α) (c : Fin m → ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, (∫ s in Ioo (0 : ℝ) t, multinomialMittagLefflerKernel μ α (t - s) c * v s) +
        ∑ j : Fin m, c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0
          (fun r ↦ ∫ s in Ioo (0 : ℝ) r, multinomialMittagLefflerKernel μ α (r - s) c * v s) t =
      MeasureTheory.riemannLiouvilleIntegral α 0 v t := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · obtain ⟨vext, hvext_cont, hvext_eq, Mv, _, hvext_le⟩ :=
      exists_continuous_eqOn_Icc_norm_le ht_pos.le (hv.mono (Icc_subset_Icc_right ht.2))
    obtain ⟨MK, hMK_nn, hMK⟩ := norm_multinomialMittagLefflerKernel_le hμ α c ht_pos.le
    let K : ℝ → ℝ := fun s ↦ multinomialMittagLefflerKernel μ α s c
    let w : ℝ → ℝ := fun r ↦ ∫ s in Ioo (0 : ℝ) r, K (r - s) * v s
    have hK_meas := measurable_multinomialMittagLefflerKernel hμ α c
    have hswap : ∀ j : Fin m, MeasureTheory.riemannLiouvilleIntegral (μ j) 0 w t =
        ∫ u in Ioo (0 : ℝ) t, MeasureTheory.riemannLiouvilleIntegral (μ j) 0 K (t - u) * v u := by
      intro j; let γ : ℝ := μ j; have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos (hμ j)
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
      let Φ : ℝ × ℝ → ℝ := S.indicator fun p ↦
        ((t - p.1) ^ (γ - 1) / Real.Gamma γ) * (K (p.1 - p.2) * vext p.2)
      have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo 0 t ×ˢ Ioo 0 t)) :=
        AEStronglyMeasurable.indicator
          ((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
            ((hK_meas.comp (measurable_fst.sub measurable_snd)).mul
              (hvext_cont.measurable.comp measurable_snd))).aestronglyMeasurable
          (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hΦ_int : IntegrableOn Φ (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
        refine ((integrableOn_prod_rpow_triangle hα (hμ j) ht_pos).const_mul
          (MK * Mv / Real.Gamma γ)).mono' hΦ_meas ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hr, hu⟩
        by_cases hpr : p.2 < p.1
        · have hru : p.1 - p.2 ∈ Ioo 0 t := ⟨sub_pos.mpr hpr, by linarith [hr.2, hu.1]⟩
          simp only [Φ, S, hpr, indicator_of_mem, Set.mem_ofPred_eq, ite_true, norm_mul, norm_div,
            Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _), abs_of_pos hG]
          have hKV : |K (p.1 - p.2)| * |vext p.2| ≤ (MK * (p.1 - p.2) ^ (α - 1)) * Mv := by
            rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact mul_le_mul (hMK _ hru) (hvext_le _) (norm_nonneg _)
              (mul_nonneg hMK_nn (Real.rpow_nonneg hru.1.le _))
          calc (t - p.1) ^ (γ - 1) / Real.Gamma γ * (|K (p.1 - p.2)| * |vext p.2|)
              ≤ (t - p.1) ^ (γ - 1) / Real.Gamma γ * ((MK * (p.1 - p.2) ^ (α - 1)) * Mv) :=
                mul_le_mul_of_nonneg_left hKV
                  (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _) hG.le)
            _ = _ := by ring
        · simp [Φ, S, hpr]
      have hlhs : MeasureTheory.riemannLiouvilleIntegral (μ j) 0 w t =
          ∫ r in Ioo (0 : ℝ) t, ∫ u in Ioo (0 : ℝ) t, Φ (r, u) := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hslice : (fun u ↦ Φ (r, u)) =ᵐ[volume.restrict (Ioo 0 t)] (Ioo 0 r).indicator
            (fun u ↦ ((t - r) ^ (γ - 1) / Real.Gamma γ) * (K (r - u) * v u)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          dsimp only [Φ, S]; by_cases hur : u < r
          · rw [indicator_of_mem (s := S) (show (r, u) ∈ S from hur),
              indicator_of_mem (s := Ioo 0 r) ⟨hu.1, hur⟩, hvext_eq ⟨hu.1.le, (hur.trans hr.2).le⟩]
          · rw [indicator_of_notMem (s := S) (show (r, u) ∉ S from hur),
              indicator_of_notMem (s := Ioo 0 r) (fun h ↦ hur h.2)]
        rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le), smul_eq_mul]
        dsimp only [w]; rw [← integral_const_mul]
      have hrhs : ∫ u in Ioo (0 : ℝ) t, ∫ r in Ioo (0 : ℝ) t, Φ (r, u) =
          ∫ u in Ioo (0 : ℝ) t, MeasureTheory.riemannLiouvilleIntegral (μ j) 0 K (t - u) * v u := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hslice : (fun r ↦ Φ (r, u)) =ᵐ[volume.restrict (Ioo 0 t)] (Ioo u t).indicator
            (fun r ↦ (((t - r) ^ (γ - 1) / Real.Gamma γ) * K (r - u)) * v u) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          dsimp only [Φ, S]; by_cases hur : u < r
          · rw [indicator_of_mem (s := S) (show (r, u) ∈ S from hur),
              indicator_of_mem (s := Ioo u t) ⟨hur, hr.2⟩, hvext_eq (Ioo_subset_Icc_self hu),
              mul_assoc]
          · rw [indicator_of_notMem (s := S) (show (r, u) ∉ S from hur),
              indicator_of_notMem (s := Ioo u t) (fun h ↦ hur h.1)]
        rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le), integral_mul_const]
        congr 1; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le]
        have hcomp := intervalIntegral.integral_comp_sub_right
          (fun s ↦ ((t - u - s) ^ (γ - 1) / Real.Gamma γ) * K s) u (a := u) (b := t)
        simp only [sub_self] at hcomp
        have hcongr : (∫ r in u..t, ((t - r) ^ (γ - 1) / Real.Gamma γ) * K (r - u)) =
            ∫ r in u..t, ((t - u - (r - u)) ^ (γ - 1) / Real.Gamma γ) * K (r - u) :=
          intervalIntegral.integral_congr fun _ _ ↦ by
            rw [show ∀ r, t - r = t - u - (r - u) from fun r ↦ by ring]
        rw [hcongr, hcomp, intervalIntegral.integral_of_le (sub_pos.mpr hu.2).le,
          integral_Ioc_eq_integral_Ioo, MeasureTheory.riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]
      rw [hlhs, ← setIntegral_prod Φ hΦ_int, ← setIntegral_prod_swap,
        setIntegral_prod (fun p : ℝ × ℝ ↦ Φ p.swap) hΦ_int.swap]; exact hrhs
    have hint_K_mul : ∀ {β' : ℝ} (hβ' : 0 < β'),
        IntegrableOn (fun u ↦ multinomialMittagLefflerKernel μ β' (t - u) c * v u) (Ioo 0 t) := by
      intro β' hβ'
      have h1 : IntegrableOn
          (fun s ↦ multinomialMittagLefflerKernel μ β' s c * vext (t - s)) (Ioo 0 t) :=
        ((integrableOn_multinomialMittagLefflerKernel hμ hβ' c ht_pos.le).bdd_mul (c := Mv)
          (hvext_cont.comp (continuous_const.sub continuous_id) |>.aestronglyMeasurable)
          (.of_forall fun s ↦ by simpa using hvext_le (t - s))).congr
          (.of_forall fun _ ↦ mul_comm _ _)
      have h2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr h1).comp_sub_left t
      simp only [sub_self, sub_zero, sub_sub_cancel] at h2
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp h2.symm).congr_fun
        (fun u hu ↦ by dsimp only; rw [hvext_eq (Ioo_subset_Icc_self hu)]) measurableSet_Ioo
    have hint_j : ∀ j : Fin m, IntegrableOn (fun u ↦
        c j * (MeasureTheory.riemannLiouvilleIntegral (μ j) 0 K (t - u) * v u)) (Ioo 0 t) :=
      fun j ↦ IntegrableOn.congr_fun ((hint_K_mul (add_pos hα (hμ j))).const_mul (c j))
        (fun u hu ↦ by rw [riemannLiouvilleIntegral_multinomialMittagLefflerKernel hμ (hμ j) hα c
          (sub_pos.mpr hu.2)]) measurableSet_Ioo
    change w t + ∑ j : Fin m, c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0 w t = _
    simp_rw [hswap, ← integral_const_mul]; dsimp only [w]
    rw [← integral_finsetSum _ fun j _ ↦ hint_j j, ← integral_add (hint_K_mul hα)
      (integrable_finsetSum _ fun j _ ↦ hint_j j), MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsum_eq : (∑ j : Fin m, c j * (MeasureTheory.riemannLiouvilleIntegral (μ j) 0 K (t - u) *
        v u)) = (∑ j : Fin m, c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0 K (t - u)) *
        v u := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, ← add_mul, multinomialMittagLefflerKernel_add_sum_riemannLiouvilleIntegral
      hμ hα c (sub_pos.mpr hu.2), smul_eq_mul]

/-! ### Multi-Term Homogeneous Identities and Caputo ODEs -/

section MultitermHomogeneous

private lemma multiterm_exp_pos {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα_pos : ∀ i, 0 < α i) (j : Fin (n + 1)) :
    0 < Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j :=
  j.lastCases (by simpa using hα_pos 0) fun i ↦ by
    rw [Fin.snoc_castSucc]; exact sub_pos.mpr (hα_anti (Fin.succ_pos i))

private lemma multiterm_exp_le {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_pos : ∀ i, 0 < α i)
    (j : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ α 0 - α i.succ) (α 0) j ≤ α 0 :=
  j.lastCases (by simp) fun i ↦ by rw [Fin.snoc_castSucc]; linarith [hα_pos i.succ]

/-- For $0 < \alpha_\ell < \dots < \alpha_1 \le 1$ ($\ell = n + 1$), $q_2, \dots, q_\ell \ge 0$,
and $\lambda \ge 0$, the multi-term resolvent kernel $\mathcal{F}_{\mu, \alpha_1}(t; c)$ with
$\mu = (\alpha_1 - \alpha_2, \dots, \alpha_1 - \alpha_\ell, \alpha_1)$ and
$c = (q_2, \dots, q_\ell, \lambda)$ is completely monotone on $(0, \infty)$. -/
theorem multitermKernel_isCompletelyMonotoneOnIoi {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦
      multinomialMittagLefflerKernel (Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0))
        (α 0) t (Fin.snoc q lam)) :=
  isCompletelyMonotoneOnIoi_multinomialMittagLefflerKernel (Nat.succ_pos n)
    (multiterm_exp_pos hα_anti hα_pos) (multiterm_exp_le hα_pos) hα_le fun j ↦
      j.lastCases (by simpa using hlam) fun i ↦ by simpa using hq i

/-- Representation of the multi-term homogeneous solution
$y(t) = 1 - \lambda t^{\alpha_1} E_{\mu, 1 + \alpha_1}(-c_1 t^{\mu_1}, \dots,
-c_{n+1} t^{\mu_{n+1}})$ as $1 - \lambda (I_{0^+}^1 K)(t)$ for all $t \ge 0$. -/
theorem homog_eq_one_sub_mul_riemannLiouvilleIntegral {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin n → ℝ) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    1 - lam * t ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * t ^ μ j) =
      1 - lam * MeasureTheory.riemannLiouvilleIntegral 1 0
        (fun s ↦ multinomialMittagLefflerKernel μ (α 0) s c) t := by
  intro μ c; rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (hα_pos 0).ne']
  · rw [riemannLiouvilleIntegral_multinomialMittagLefflerKernel (multiterm_exp_pos hα_anti hα_pos)
      one_pos (hα_pos 0) c ht_pos, multinomialMittagLefflerKernel_def,
      show α 0 + 1 - 1 = α 0 by ring, show α 0 + 1 = 1 + α 0 by ring, mul_assoc]

/-- Positive-term decomposition of the multi-term homogeneous solution via the Li–Liu–Yamamoto
parameter-shift identity:
$y(t) = E_{\mu, 1}(-c t^\mu) + \sum_{i=2}^\ell q_i t^{\alpha_1 - \alpha_i}
E_{\mu, 1 + \alpha_1 - \alpha_i}(-c t^\mu)$. -/
theorem homog_eq_multinomialMittagLeffler_add_sum {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin n → ℝ) (lam t : ℝ) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    1 - lam * t ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * t ^ μ j) =
      multinomialMittagLeffler μ 1 (fun j ↦ -c j * t ^ μ j) +
        ∑ i : Fin n, q i * t ^ (α 0 - α i.succ) *
          multinomialMittagLeffler μ (1 + (α 0 - α i.succ)) (fun j ↦ -c j * t ^ μ j) := by
  intro μ c
  have hshift := inv_Gamma_add_sum_mul_multinomialMittagLeffler
    (multiterm_exp_pos hα_anti hα_pos) 1 (fun j ↦ -c j * t ^ μ j)
  rw [Real.Gamma_one, inv_one, Fin.sum_univ_castSucc] at hshift
  simp only [μ, c, Fin.snoc_castSucc, Fin.snoc_last, neg_mul, Finset.sum_neg_distrib] at hshift ⊢
  linarith

/-- Fractional integral identity satisfied by $y - 1$ for all $t \ge 0$:
$y(t) + \sum_{j=1}^{n+1} c_j (I_{0^+}^{\mu_j} (y - 1))(t) =
1 - \lambda t^{\alpha_1} / \Gamma(1 + \alpha_1)$. -/
theorem homog_add_sum_riemannLiouvilleIntegral_sub_one {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin n → ℝ) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    y t + ∑ j : Fin (n + 1), c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0
        (fun s ↦ y s - 1) t = 1 - lam * t ^ (α 0) / Real.Gamma (1 + α 0) := by
  intro μ c y; rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [y, Real.zero_rpow (hα_pos 0).ne']
  · have hμ := multiterm_exp_pos hα_anti hα_pos
    have hrl : ∀ j : Fin (n + 1), MeasureTheory.riemannLiouvilleIntegral (μ j) 0
        (fun s ↦ y s - 1) t = -lam * multinomialMittagLefflerKernel μ (1 + α 0 + μ j) t c :=
      fun j ↦ by
        rw [MeasureTheory.riemannLiouvilleIntegral_congr (g := (-lam) •
            fun s ↦ multinomialMittagLefflerKernel μ (1 + α 0) s c) fun s _ ↦ by
              dsimp only [y, Pi.smul_apply, smul_eq_mul]
              rw [multinomialMittagLefflerKernel_def, show 1 + α 0 - 1 = α 0 by ring]; ring,
          MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
          riemannLiouvilleIntegral_multinomialMittagLefflerKernel hμ (hμ j)
            (by linarith [hα_pos 0]) c ht_pos]
    have hshift := inv_Gamma_add_sum_mul_multinomialMittagLeffler hμ (1 + α 0)
      (fun j ↦ -c j * t ^ μ j)
    have hterms : ∀ j : Fin (n + 1), c j * MeasureTheory.riemannLiouvilleIntegral (μ j) 0
        (fun s ↦ y s - 1) t = -lam * t ^ (α 0) * (-((-c j * t ^ μ j) *
          multinomialMittagLeffler μ (1 + α 0 + μ j) (fun i ↦ -c i * t ^ μ i))) := fun j ↦ by
      rw [hrl j, multinomialMittagLefflerKernel_def, show 1 + α 0 + μ j - 1 = α 0 + μ j by ring,
        Real.rpow_add ht_pos]; ring
    simp_rw [hterms, ← Finset.mul_sum, Finset.sum_neg_distrib]; dsimp only [y]
    rw [show 1 - lam * t ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * t ^ μ j) +
        (-lam * t ^ (α 0)) * -(∑ j : Fin (n + 1), (-c j * t ^ μ j) *
          multinomialMittagLeffler μ (1 + α 0 + μ j) (fun i ↦ -c i * t ^ μ i)) =
        1 - lam * t ^ (α 0) * (multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * t ^ μ j) -
          ∑ j : Fin (n + 1), (-c j * t ^ μ j) *
            multinomialMittagLeffler μ (1 + α 0 + μ j) (fun i ↦ -c i * t ^ μ i)) by ring,
      show multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * t ^ μ j) -
        ∑ j : Fin (n + 1), (-c j * t ^ μ j) *
          multinomialMittagLeffler μ (1 + α 0 + μ j) (fun i ↦ -c i * t ^ μ i) =
        (Real.Gamma (1 + α 0))⁻¹ by linarith, div_eq_mul_inv]

/-- **Luchko–Gorenflo homogeneous integral equation**: for $0 < \alpha_\ell < \dots < \alpha_1$
and $t \ge 0$, the homogeneous solution $y(t)$ satisfies
$y(t) + \sum_{i=2}^\ell q_i (I_{0^+}^{\alpha_1 - \alpha_i}(y - 1))(t) +
\lambda (I_{0^+}^{\alpha_1} y)(t) = 1$. -/
theorem homog_add_sum_riemannLiouvilleIntegral_eq_one {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin n → ℝ) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    y t + (∑ i : Fin n, q i * MeasureTheory.riemannLiouvilleIntegral (α 0 - α i.succ) 0
          (fun s ↦ y s - 1) t) + lam * MeasureTheory.riemannLiouvilleIntegral (α 0) 0 y t = 1 := by
  intro μ c y; have hμ := multiterm_exp_pos hα_anti hα_pos
  have hid := homog_add_sum_riemannLiouvilleIntegral_sub_one hα_anti hα_pos q lam ht
  dsimp only [μ, c, y] at hid; rw [Fin.sum_univ_castSucc] at hid
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hid
  have hy_cont : ContinuousOn y (Icc 0 t) := by
    have h1 := (continuousOn_rpow_mul_multinomialMittagLeffler hμ (hα_pos 0).le (1 + α 0) c).mono
      (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
    have hy_eq : (fun s : ℝ ↦ 1 - lam * (s ^ α 0 *
        multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j))) = y := by
      ext s; dsimp only [y]; ring
    rw [← hy_eq]; exact continuousOn_const.sub (continuousOn_const.mul h1)
  have hadd := MeasureTheory.riemannLiouvilleIntegral_add (f := fun s ↦ y s - 1)
    (g := fun _ ↦ (1 : ℝ))
    (ContinuousOn.riemannLiouvilleIntegrable (hα_pos 0) (hy_cont.sub continuousOn_const))
    (ContinuousOn.riemannLiouvilleIntegrable (hα_pos 0) continuousOn_const)
  rw [MeasureTheory.riemannLiouvilleIntegral_const (hα_pos 0) ht (1 : ℝ), sub_zero, smul_eq_mul,
    mul_one, add_comm (α 0) 1] at hadd
  rw [show MeasureTheory.riemannLiouvilleIntegral (α 0) 0 y t =
      MeasureTheory.riemannLiouvilleIntegral (α 0) 0 (fun s ↦ y s - 1) t +
        t ^ (α 0) / Real.Gamma (1 + α 0) from by
    rw [← hadd]; exact MeasureTheory.riemannLiouvilleIntegral_congr fun _ _ ↦ by simp]
  linear_combination hid

private lemma hasDerivAt_homog {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin n → ℝ) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    HasDerivAt y (-lam * multinomialMittagLefflerKernel μ (α 0) t c) t := by
  intro μ c y; have hμ := multiterm_exp_pos hα_anti hα_pos
  let K : ℝ → ℝ := fun s ↦ multinomialMittagLefflerKernel μ (α 0) s c
  let a : ℝ := t / 2; have ha : 0 < a := half_pos ht; have hat : a < t := half_lt_self ht
  have hK_int :=
    integrableOn_multinomialMittagLefflerKernel hμ (hα_pos 0) c (by linarith : 0 ≤ 2 * t)
  have hK_int_0a : IntervalIntegrable K volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
      (hK_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
  have hK_cont := continuousOn_multinomialMittagLefflerKernel hμ (α 0) c
  have hK_int_at : IntervalIntegrable K volume a t :=
    (hK_cont.mono (show Icc a t ⊆ Ioi 0 from fun _ hx ↦ ha.trans_le hx.1)).intervalIntegrable_of_Icc
      hat.le
  have hd_full : HasDerivAt (fun r ↦ 1 - lam * ((∫ u in (0 : ℝ)..a, K u) +
      ∫ u in a..r, K u)) (-lam * K t) t := by
    simpa [neg_mul] using ((((intervalIntegral.integral_hasDerivAt_right hK_int_at
      (hK_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hK_cont.continuousAt (isOpen_Ioi.mem_nhds ht))).const_add
      (∫ u in (0 : ℝ)..a, K u)).const_mul lam).const_sub (1 : ℝ))
  refine hd_full.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hat (by linarith : t < 2 * t)] with r hr
  have hr_pos : 0 < r := ha.trans hr.1
  have hr_int : IntervalIntegrable K volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
      (hK_int.mono_set (Ioo_subset_Ioo ha.le hr.2.le))
  dsimp only [y]; rw [homog_eq_one_sub_mul_riemannLiouvilleIntegral hα_anti hα_pos q lam hr_pos.le,
    MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hK_int_0a hr_int]

private lemma caputoDeriv_homog {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (q : Fin n → ℝ) (lam : ℝ)
    {γ t : ℝ} (hγ1 : γ < 1) (ht : 0 < t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    MeasureTheory.caputoDeriv γ 0 y t =
      -lam * multinomialMittagLefflerKernel μ (α 0 + (1 - γ)) t c := by
  intro μ c y; rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_congr
      (g := (-lam) • fun s ↦ multinomialMittagLefflerKernel μ (α 0) s c) fun _ hs ↦
        (hasDerivAt_homog hα_anti hα_pos q lam hs.1).deriv,
    MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_multinomialMittagLefflerKernel (multiterm_exp_pos hα_anti hα_pos)
      (sub_pos.mpr hγ1) (hα_pos 0) c ht]

private lemma homog_caputo_sum {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1) (q : Fin n → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    (-lam) * multinomialMittagLefflerKernel μ 1 t c +
      (∑ i : Fin n, q i * MeasureTheory.caputoDeriv (α i.succ) 0 y t) + lam * y t = 0 := by
  intro μ c y
  have hci : ∀ i : Fin n, MeasureTheory.caputoDeriv (α i.succ) 0 y t =
      -lam * multinomialMittagLefflerKernel μ (1 + (α 0 - α i.succ)) t c := fun i ↦ by
    rw [caputoDeriv_homog hα_anti hα_pos q lam ((hα_anti (Fin.succ_pos i)).trans_le hα_le) ht,
      show α 0 + (1 - α i.succ) = 1 + (α 0 - α i.succ) by ring]
  have hshift := inv_Gamma_add_sum_mul_multinomialMittagLeffler (multiterm_exp_pos hα_anti hα_pos) 1
    (fun j ↦ -c j * t ^ μ j)
  rw [Real.Gamma_one, inv_one, Fin.sum_univ_castSucc] at hshift
  simp_rw [hci]; dsimp only [y]
  have hpull : (∑ i : Fin n, q i * (-lam * multinomialMittagLefflerKernel μ
        (1 + (α 0 - α i.succ)) t c)) =
      lam * ∑ i : Fin n, -(q i * multinomialMittagLefflerKernel μ
        (1 + (α 0 - α i.succ)) t c) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]
  simp only [multinomialMittagLefflerKernel_def, sub_self, Real.rpow_zero, one_mul,
    add_sub_cancel_left]
  simp only [μ, c, Fin.snoc_castSucc, Fin.snoc_last, neg_mul, mul_neg,
    Finset.sum_neg_distrib, mul_assoc] at hshift ⊢
  linear_combination lam * hshift

/-- **Multi-term Caputo homogeneous initial-value ODE** (`[Luch11, Thm 6]`, case $\alpha_1 < 1$):
for $0 < \alpha_\ell < \dots < \alpha_1 < 1$ and $t > 0$, the homogeneous solution $y(t)$ satisfies
$({}^C D_{0^+}^{\alpha_1} y)(t) + \sum_{i=2}^\ell q_i ({}^C D_{0^+}^{\alpha_i} y)(t) +
\lambda y(t) = 0$. -/
theorem homog_caputo_ode_of_lt_one {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_lt : α 0 < 1)
    (q : Fin n → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    MeasureTheory.caputoDeriv (α 0) 0 y t +
      (∑ i : Fin n, q i * MeasureTheory.caputoDeriv (α i.succ) 0 y t) + lam * y t = 0 := by
  intro μ c y
  rw [caputoDeriv_homog hα_anti hα_pos q lam hα_lt ht, show α 0 + (1 - α 0) = 1 by ring]
  exact homog_caputo_sum hα_anti hα_pos hα_lt.le q lam ht

/-- **Multi-term Caputo homogeneous initial-value ODE** (`[Luch11, Thm 6]`, case $\alpha_1 = 1$):
for $0 < \alpha_\ell < \dots < \alpha_1 = 1$ and $t > 0$, the homogeneous solution $y(t)$ satisfies
$y'(t) + \sum_{i=2}^\ell q_i ({}^C D_{0^+}^{\alpha_i} y)(t) + \lambda y(t) = 0$. -/
theorem homog_caputo_ode_of_eq_one {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_eq : α 0 = 1)
    (q : Fin n → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := Fin.snoc (fun i : Fin n ↦ α 0 - α i.succ) (α 0)
    let c := Fin.snoc q lam
    let y : ℝ → ℝ := fun s ↦
      1 - lam * s ^ (α 0) * multinomialMittagLeffler μ (1 + α 0) (fun j ↦ -c j * s ^ μ j)
    deriv y t + (∑ i : Fin n, q i * MeasureTheory.caputoDeriv (α i.succ) 0 y t) +
      lam * y t = 0 := by
  intro μ c y
  rw [(hasDerivAt_homog hα_anti hα_pos q lam ht).deriv,
    congrArg (fun β ↦ -lam * multinomialMittagLefflerKernel μ β t c) hα_eq]
  exact homog_caputo_sum hα_anti hα_pos hα_eq.le q lam ht

end MultitermHomogeneous

end Real
