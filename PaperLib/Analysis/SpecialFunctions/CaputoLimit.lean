module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Higher-Order Caputo Fractional Derivatives and Limiting Behavior

Develops the higher-order left-sided Caputo fractional derivative
${}^C D_{a^+}^{m, \gamma} f = I_{a^+}^{m - \gamma} f^{(m)}$ on normed spaces over $\mathbb{R}$
and establishes the fundamental limiting and sharpness theorems for left-sided Riemann–Liouville
fractional integrals and Caputo fractional derivatives:

- the identity-limit theorem $\lim_{\varepsilon \to 0^+} (I_{a^+}^\varepsilon f)(x) = f(x)$ on
  real Banach spaces for functions continuous on $[a, x]$;
- the order-limit recovery
  $\lim_{\gamma \to m^-} ({}^C D_{a^+}^{m, \gamma} f)(x) = f^{(m)}(x)$ and its order-$1$
  specialization $\lim_{\gamma \to 1^-} ({}^C D_{a^+}^\gamma f)(x) = f'(x)$;
- initial-time vanishing $\lim_{x \to a^+} (I_{a^+}^\alpha f)(x) = 0$ and
  $\lim_{x \to a^+} ({}^C D_{a^+}^{m, \gamma} f)(x) = 0$, yielding strict local non-agreement
  $({}^C D_{a^+}^\gamma f)(x) \neq f'(x)$ near $a^+$ whenever $f'(a) \neq 0$;
- non-integrability of the singular kernel $t \mapsto g(t) / (x - t)$ at the integer boundary
  $\gamma = m$ when $g(x) \neq 0$ (in particular for $f(t) = t^m$), together with the Gamma-pole
  vanishing $({}^C D_{a^+}^{m, m} f)(x) = 0$ and explicit witnesses on $f = \mathrm{id}$.

## Main declarations

- `MeasureTheory.caputoDerivOrder`, `MeasureTheory.caputoDerivOrder_def`,
  `MeasureTheory.caputoDerivOrder_one`, `MeasureTheory.caputoDerivOrder_of_le`,
  `MeasureTheory.caputoDerivOrder_same`, `MeasureTheory.caputoDerivOrder_zero`,
  `MeasureTheory.caputoDerivOrder_neg`, `MeasureTheory.caputoDerivOrder_const_smul`,
  `MeasureTheory.caputoDerivOrder_congr`, `MeasureTheory.caputoDerivOrder_const`,
  `MeasureTheory.caputoDerivOrder_self`: higher-order Caputo fractional derivative and its core
  algebraic and locality API.
- `MeasureTheory.tendsto_riemannLiouvilleIntegral_nhdsGT_zero`: identity-limit theorem
  $\lim_{\varepsilon \to 0^+} (I_{a^+}^\varepsilon f)(x) = f(x)$.
- `MeasureTheory.tendsto_caputoDerivOrder_nhdsLT`,
  `MeasureTheory.tendsto_caputoDeriv_nhdsLT_one`: Caputo order-limit recovery as $\gamma \to m^-$
  and $\gamma \to 1^-$.
- `MeasureTheory.tendsto_riemannLiouvilleIntegral_nhdsGT_left`,
  `MeasureTheory.tendsto_caputoDerivOrder_nhdsGT_left`,
  `MeasureTheory.tendsto_caputoDeriv_nhdsGT_left`,
  `MeasureTheory.eventually_caputoDeriv_ne_deriv_nhdsGT_left`,
  `MeasureTheory.exists_caputoDeriv_ne_deriv_of_deriv_ne_zero`: initial-time vanishing as
  $x \to a^+$ and non-agreement near the basepoint.
- `MeasureTheory.not_integrableOn_caputoKernel_at_eq`,
  `MeasureTheory.not_integrableOn_caputoKernel_pow_at_eq`,
  `MeasureTheory.caputoDerivOrder_one_id`,
  `MeasureTheory.caputoDerivOrder_one_self_id_ne_deriv`: boundary non-integrability, Gamma-pole
  obstruction, and explicit identity-function witnesses.

## References

* Saleh S. Redhwan, Sadikali L. Shaikh, Mohammed S. Abdo, *Some properties of Sadik transform
  and its applications of fractional-order dynamical systems in control theory*,
  arXiv:1912.11484 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Higher-Order Caputo Fractional Derivative -/

section CaputoOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Higher-order left-sided Caputo fractional derivative
$({}^C D_{a^+}^{m, \gamma} f)(x) = (I_{a^+}^{m - \gamma} f^{(m)})(x)$ of integer ceiling
$m \in \mathbb{N}$ and real order $\gamma \in \mathbb{R}$, anchored at $a \in \mathbb{R}$. -/
noncomputable def caputoDerivOrder (m : ℕ) (γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  riemannLiouvilleIntegral ((m : ℝ) - γ) a (iteratedDeriv m f) x

/-- Definitional unfolding of `MeasureTheory.caputoDerivOrder`. -/
lemma caputoDerivOrder_def (m : ℕ) (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivOrder m γ a f x =
      riemannLiouvilleIntegral ((m : ℝ) - γ) a (iteratedDeriv m f) x := by
  rw [caputoDerivOrder]

/-- At integer ceiling $m = 1$, `caputoDerivOrder` reduces to `caputoDeriv`. -/
@[simp, grind =] theorem caputoDerivOrder_one (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivOrder 1 γ a f x = caputoDeriv γ a f x := by
  rw [caputoDerivOrder_def, caputoDeriv_def, Nat.cast_one, iteratedDeriv_one]

/-- Whenever $x \le a$, `caputoDerivOrder m γ a f x = 0`. -/
@[grind =] theorem caputoDerivOrder_of_le {m : ℕ} {γ a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    caputoDerivOrder m γ a f x = 0 :=
  riemannLiouvilleIntegral_of_le h (iteratedDeriv m f)

/-- At the basepoint $x = a$, `caputoDerivOrder m γ a f a = 0`. -/
@[simp, grind =] theorem caputoDerivOrder_same (m : ℕ) (γ a : ℝ) (f : ℝ → E) :
    caputoDerivOrder m γ a f a = 0 :=
  caputoDerivOrder_of_le le_rfl f

/-- `caputoDerivOrder` maps the zero function to `0`. -/
@[simp, grind =] theorem caputoDerivOrder_zero (m : ℕ) (γ a x : ℝ) :
    caputoDerivOrder m γ a (0 : ℝ → E) x = 0 := by
  rw [caputoDerivOrder_def]
  have h0 : iteratedDeriv m (0 : ℝ → E) = 0 := by ext t; exact iteratedDeriv_const_zero
  rw [h0, riemannLiouvilleIntegral_zero]

/-- `caputoDerivOrder` commutes with negation. -/
@[simp, grind =] theorem caputoDerivOrder_neg (m : ℕ) (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivOrder m γ a (-f) x = -caputoDerivOrder m γ a f x := by
  rw [caputoDerivOrder_def, caputoDerivOrder_def]
  have hneg : iteratedDeriv m (-f) = -iteratedDeriv m f := by
    ext t; exact iteratedDeriv_neg m f t
  rw [hneg, riemannLiouvilleIntegral_neg]

/-- `caputoDerivOrder` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDerivOrder_const_smul (m : ℕ) (γ a c : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivOrder m γ a (c • f) x = c • caputoDerivOrder m γ a f x := by
  rw [caputoDerivOrder_def, caputoDerivOrder_def]
  have hsmul : iteratedDeriv m (c • f) = c • iteratedDeriv m f := by
    ext t; exact iteratedDeriv_const_smul_field c f
  rw [hsmul, riemannLiouvilleIntegral_const_smul]

/-- `caputoDerivOrder m γ a f x` depends only on the values of `f` on `Set.Ioo a x`. -/
theorem caputoDerivOrder_congr {m : ℕ} {γ a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    caputoDerivOrder m γ a f x = caputoDerivOrder m γ a g x :=
  riemannLiouvilleIntegral_congr (h.iteratedDeriv_of_isOpen isOpen_Ioo m)

/-- For $m \ge 1$, the higher-order Caputo fractional derivative of a constant function vanishes
identically. -/
theorem caputoDerivOrder_const {m : ℕ} (hm : 1 ≤ m) (γ a : ℝ) (c : E) (x : ℝ) :
    caputoDerivOrder m γ a (fun _ ↦ c) x = 0 := by
  rw [caputoDerivOrder_def]
  have hc : iteratedDeriv m (fun _ : ℝ ↦ c) = 0 := by
    ext t
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega, Pi.zero_apply]
  rw [hc, riemannLiouvilleIntegral_zero]

/-- At the integer boundary $\gamma = m$, the totalized Bochner integral formula yields
`caputoDerivOrder m m a f x = 0` because `Real.Gamma 0 = 0`. -/
@[simp, grind =] theorem caputoDerivOrder_self (m : ℕ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivOrder m (m : ℝ) a f x = 0 := by
  rw [caputoDerivOrder_def, sub_self, riemannLiouvilleIntegral_def, Real.Gamma_zero]
  simp

end CaputoOrder

/-! ### Identity Limit as $\varepsilon \to 0^+$ and Caputo Order Limits -/

section OrderLimits

private lemma tendsto_gamma_add_one_nhds_zero :
    Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hadd : Tendsto (fun ε : ℝ ↦ ε + 1) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).add (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [Real.Gamma_one, Function.comp_def] using hcont.tendsto.comp hadd

private lemma tendsto_inv_gamma_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ (Real.Gamma ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun ε : ℝ ↦ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 (0 / 1)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div
      (tendsto_gamma_add_one_nhds_zero.mono_left nhdsWithin_le_nhds) one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.Gamma_add_one hε.ne', div_mul_eq_div_div, div_self hε.ne', one_div]

private lemma tendsto_rpow_div_gamma_add_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c ^ ε / Real.Gamma (ε + 1)) (𝓝 0) (𝓝 1) := by
  have hrpow : Tendsto (fun ε : ℝ ↦ c ^ ε) (𝓝 0) (𝓝 1) := by
    simpa [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (a := c) (b := (0 : ℝ)) hc.ne').tendsto
  simpa only [Pi.div_def, div_one] using hrpow.div tendsto_gamma_add_one_nhds_zero one_ne_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Identity-limit theorem for Riemann–Liouville fractional integrals**: on a real Banach space
$E$, for $a < x$ and $f : \mathbb{R} \to E$ continuous on $[a, x]$,
$\lim_{\varepsilon \to 0^+} (I_{a^+}^\varepsilon f)(x) = f(x)$. -/
theorem tendsto_riemannLiouvilleIntegral_nhdsGT_zero {a x : ℝ} {f : ℝ → E}
    (hax : a < x) (hf : ContinuousOn f (Icc a x)) :
    Tendsto (fun ε ↦ riemannLiouvilleIntegral ε a f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  let g : ℝ → E := fun t ↦ f t - f x
  have hg_cont : ContinuousOn g (Icc a x) := hf.sub continuousOn_const
  have hconst : Tendsto (fun ε : ℝ ↦ ((x - a) ^ ε / Real.Gamma (ε + 1)) • f x)
      (𝓝[>] 0) (𝓝 (f x)) := by
    simpa using ((tendsto_rpow_div_gamma_add_one (sub_pos.mpr hax)).mono_left
      nhdsWithin_le_nhds).smul_const (f x)
  have hrem : Tendsto (fun ε ↦ riemannLiouvilleIntegral ε a g x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont x ⟨hax.le, le_rfl⟩) (η / 3) (by positivity)
    let δ : ℝ := min (δ₁ / 2) ((x - a) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hax))
    have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hδ_lt_xa : δ < x - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hax))
    have haxδ : a < x - δ := by linarith
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hM_nn : 0 ≤ M := (norm_nonneg (g x)).trans (hM x ⟨hax.le, le_rfl⟩)
    have hnear_lim : Tendsto (fun ε : ℝ ↦ (η / 3) * δ ^ ε / Real.Gamma (ε + 1))
        (𝓝[>] 0) (𝓝 (η / 3)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ (η / 3) * (δ ^ ε / Real.Gamma (ε + 1)))
          (𝓝[>] 0) (𝓝 ((η / 3) * 1)) :=
        ((tendsto_rpow_div_gamma_add_one hδ_pos).mono_left nhdsWithin_le_nhds).const_mul (η / 3)
      simpa [mul_div_assoc] using h1
    have hnear_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (η / 3) * δ ^ ε / Real.Gamma (ε + 1) < η / 2 :=
      hnear_lim.eventually (Iio_mem_nhds (by linarith))
    have hfar_lim : Tendsto
        (fun ε : ℝ ↦ (x - δ - a) * (M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹)))
        (𝓝[>] 0) (𝓝 0) := by
      have hrpow_sub : Tendsto (fun ε : ℝ ↦ δ ^ (ε - 1)) (𝓝[>] 0) (𝓝 (δ ^ (-1 : ℝ))) := by
        have hsub : Tendsto (fun ε : ℝ ↦ ε - 1) (𝓝 0) (𝓝 (-1 : ℝ)) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))
        have hcomp : Tendsto (fun ε : ℝ ↦ δ ^ (ε - 1)) (𝓝 0) (𝓝 (δ ^ (-1 : ℝ))) := by
          simpa only [Function.comp_def] using
            (Real.continuousAt_const_rpow (a := δ) (b := (-1 : ℝ)) hδ_pos.ne').tendsto.comp hsub
        exact hcomp.mono_left nhdsWithin_le_nhds
      have hprod := hrpow_sub.mul tendsto_inv_gamma_nhdsGT_zero
      simpa using (hprod.const_mul M).const_mul (x - δ - a)
    have hfar_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (x - δ - a) * (M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹)) < η / 2 :=
      hfar_lim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hnear_ev, hfar_ev] with ε hε hnear hfar
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hG : 0 < Real.Gamma ε := Real.Gamma_pos_of_pos hε0
    have hint : IntegrableOn (fun t ↦ ((x - t) ^ (ε - 1) / Real.Gamma ε) • g t) (Ioo a x) :=
      (riemannLiouvilleIntegrable_iff).mp (ContinuousOn.riemannLiouvilleIntegrable hε0 hg_cont)
    have hunion : Ioo a x = Ioo a (x - δ) ∪ Ico (x - δ) x :=
      (Ioo_union_Ico_eq_Ioo haxδ (by linarith)).symm
    have hdisj : Disjoint (Ioo a (x - δ)) (Ico (x - δ) x) :=
      disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht2.1 ht1.2
    have hsplit : riemannLiouvilleIntegral ε a g x =
        (∫ t in Ioo a (x - δ), ((x - t) ^ (ε - 1) / Real.Gamma ε) • g t) +
        riemannLiouvilleIntegral ε (x - δ) g x := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, hunion,
        setIntegral_union hdisj measurableSet_Ico
          (hint.mono_set (Ioo_subset_Ioo_right (by linarith)))
          (hint.mono_set (Ico_subset_Ioo_left haxδ)),
        integral_Ico_eq_integral_Ioo]
    have hbound_near : ‖riemannLiouvilleIntegral ε (x - δ) g x‖ ≤
        (η / 3) * δ ^ ε / Real.Gamma (ε + 1) := by
      have hle : ‖riemannLiouvilleIntegral ε (x - δ) g x‖ ≤
          (η / 3) * (x - (x - δ)) ^ ε / Real.Gamma (ε + 1) := by
        refine norm_riemannLiouvilleIntegral_le hε0 (by linarith) fun t ht ↦ ?_
        have ht_mem : t ∈ Icc a x := ⟨by linarith [ht.1], ht.2.le⟩
        have hdist : dist t x < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          linarith [ht.1]
        have hgx0 : g x = 0 := sub_self (f x)
        have hd := hδ₁_spec ht_mem hdist
        rw [dist_eq_norm, hgx0, sub_zero] at hd
        exact hd.le
      simpa [sub_sub_cancel] using hle
    have hbound_far : ‖∫ t in Ioo a (x - δ), ((x - t) ^ (ε - 1) / Real.Gamma ε) • g t‖ ≤
        (x - δ - a) * (M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹)) := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹))
          (Ioo a (x - δ)) := integrableOn_const (by simp [Real.volume_Ioo])
      calc ‖∫ t in Ioo a (x - δ), ((x - t) ^ (ε - 1) / Real.Gamma ε) • g t‖
          ≤ ∫ _ in Ioo a (x - δ), M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹) := by
            refine norm_integral_le_of_norm_le hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hxt : δ < x - t := by linarith [ht.2]
            have hrpow_le : (x - t) ^ (ε - 1) ≤ δ ^ (ε - 1) :=
              Real.rpow_le_rpow_of_nonpos hδ_pos hxt.le (by linarith)
            have hgt : ‖g t‖ ≤ M := hM t ⟨ht.1.le, by linarith [ht.2]⟩
            rw [norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (hδ_pos.trans hxt) _), abs_of_pos hG,
              div_eq_mul_inv]
            calc (x - t) ^ (ε - 1) * (Real.Gamma ε)⁻¹ * ‖g t‖
                ≤ δ ^ (ε - 1) * (Real.Gamma ε)⁻¹ * M := by
                  gcongr
              _ = M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹) := by ring
        _ = (x - δ - a) * (M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith)]
    calc ‖riemannLiouvilleIntegral ε a g x‖
        ≤ ‖∫ t in Ioo a (x - δ), ((x - t) ^ (ε - 1) / Real.Gamma ε) • g t‖ +
            ‖riemannLiouvilleIntegral ε (x - δ) g x‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (x - δ - a) * (M * (δ ^ (ε - 1) * (Real.Gamma ε)⁻¹)) +
            (η / 3) * δ ^ ε / Real.Gamma (ε + 1) := add_le_add hbound_far hbound_near
      _ < η / 2 + η / 2 := add_lt_add hfar hnear
      _ = η := add_halves η
  have hsum : Tendsto (fun ε ↦ ((x - a) ^ ε / Real.Gamma (ε + 1)) • f x +
      riemannLiouvilleIntegral ε a g x) (𝓝[>] 0) (𝓝 (f x)) := by
    simpa using hconst.add hrem
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hf_eq : f = (fun _ ↦ f x) + g := by ext t; simp [g]
  rw [← riemannLiouvilleIntegral_const hε hax.le (f x),
    ← riemannLiouvilleIntegral_add
      (ContinuousOn.riemannLiouvilleIntegrable hε continuousOn_const)
      (ContinuousOn.riemannLiouvilleIntegrable hε hg_cont), ← hf_eq]

/-- **Higher-order Caputo order-limit theorem**: on a real Banach space $E$, for $m \in \mathbb{N}$,
$a < x$, and $f^{(m)}$ continuous on $[a, x]$,
$\lim_{\gamma \to m^-} ({}^C D_{a^+}^{m, \gamma} f)(x) = f^{(m)}(x)$. -/
theorem tendsto_caputoDerivOrder_nhdsLT {m : ℕ} {a x : ℝ} {f : ℝ → E}
    (hax : a < x) (hf : ContinuousOn (iteratedDeriv m f) (Icc a x)) :
    Tendsto (fun γ ↦ caputoDerivOrder m γ a f x) (𝓝[<] (m : ℝ)) (𝓝 (iteratedDeriv m f x)) := by
  have hsub : Tendsto (fun γ : ℝ ↦ (m : ℝ) - γ) (𝓝[<] (m : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun γ : ℝ ↦ (m : ℝ) - γ) (𝓝 (m : ℝ)) (𝓝 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := (m : ℝ))).sub (tendsto_id (x := 𝓝 (m : ℝ)))
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ < (m : ℝ))
      exact sub_pos.mpr hγ
  simpa only [caputoDerivOrder_def, Function.comp_def] using
    (tendsto_riemannLiouvilleIntegral_nhdsGT_zero hax hf).comp hsub

/-- **Order-$1$ Caputo order-limit theorem**: on a real Banach space $E$, for $a < x$ and $f'$
continuous on $[a, x]$, $\lim_{\gamma \to 1^-} ({}^C D_{a^+}^\gamma f)(x) = f'(x)$. -/
theorem tendsto_caputoDeriv_nhdsLT_one {a x : ℝ} {f : ℝ → E}
    (hax : a < x) (hf : ContinuousOn (deriv f) (Icc a x)) :
    Tendsto (fun γ ↦ caputoDeriv γ a f x) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f x)) := by
  have h1 : ContinuousOn (iteratedDeriv 1 f) (Icc a x) := by rwa [iteratedDeriv_one]
  simpa only [caputoDerivOrder_one, Nat.cast_one, iteratedDeriv_one] using
    tendsto_caputoDerivOrder_nhdsLT (m := 1) hax h1

end OrderLimits

/-! ### Initial-Time Vanishing as $x \to a^+$ and Non-Agreement Near the Basepoint -/

section InitialVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\alpha > 0$, $a < b$, and $f : \mathbb{R} \to E$ continuous on $[a, b]$, the left-sided
Riemann–Liouville fractional integral vanishes as $x \to a^+$. -/
theorem tendsto_riemannLiouvilleIntegral_nhdsGT_left {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (riemannLiouvilleIntegral α a f) (𝓝[>] a) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hupper : Tendsto (fun x : ℝ ↦ M * (x - a) ^ α / Real.Gamma (α + 1)) (𝓝[>] a) (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ (x - a) ^ α) (𝓝[>] a) (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ x - a) (𝓝 a) (𝓝 0) := by
        simpa [sub_self] using (tendsto_id (x := 𝓝 a)).sub (tendsto_const_nhds (x := a))
      have hcomp := ((Real.continuous_rpow_const hα.le).tendsto 0).comp hsub
      simpa only [Real.zero_rpow hα.ne', Function.comp_def] using hcomp.mono_left nhdsWithin_le_nhds
    simpa using (hrpow.const_mul M).div_const (Real.Gamma (α + 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  exact norm_riemannLiouvilleIntegral_le hα hx.1.le fun t ht ↦
    hM t ⟨ht.1.le, ht.2.le.trans hx.2.le⟩

/-- For $\gamma < m$, $a < b$, and $f^{(m)}$ continuous on $[a, b]$, the higher-order Caputo
fractional derivative vanishes as $x \to a^+$. -/
theorem tendsto_caputoDerivOrder_nhdsGT_left {m : ℕ} {γ a b : ℝ} {f : ℝ → E}
    (hγ : γ < (m : ℝ)) (hab : a < b) (hf : ContinuousOn (iteratedDeriv m f) (Icc a b)) :
    Tendsto (caputoDerivOrder m γ a f) (𝓝[>] a) (𝓝 0) :=
  tendsto_riemannLiouvilleIntegral_nhdsGT_left (sub_pos.mpr hγ) hab hf

/-- For $\gamma < 1$, $a < b$, and $f'$ continuous on $[a, b]$, the order-$1$ Caputo fractional
derivative vanishes as $x \to a^+$. -/
theorem tendsto_caputoDeriv_nhdsGT_left {γ a b : ℝ} {f : ℝ → E}
    (hγ : γ < 1) (hab : a < b) (hf : ContinuousOn (deriv f) (Icc a b)) :
    Tendsto (caputoDeriv γ a f) (𝓝[>] a) (𝓝 0) := by
  have heq : caputoDeriv γ a f = riemannLiouvilleIntegral (1 - γ) a (deriv f) := by
    ext x; exact caputoDeriv_def γ a f x
  rw [heq]
  exact tendsto_riemannLiouvilleIntegral_nhdsGT_left (sub_pos.mpr hγ) hab hf

/-- If $\gamma < 1$, $a < b$, $f'$ is continuous on $[a, b]$, and $f'(a) \neq 0$, then
$({}^C D_{a^+}^\gamma f)(x) \neq f'(x)$ on a punctured right neighborhood of $a$. -/
theorem eventually_caputoDeriv_ne_deriv_nhdsGT_left {γ a b : ℝ} {f : ℝ → E}
    (hγ : γ < 1) (hab : a < b) (hf : ContinuousOn (deriv f) (Icc a b)) (hfa : deriv f a ≠ 0) :
    ∀ᶠ x in 𝓝[>] a, caputoDeriv γ a f x ≠ deriv f x := by
  have hcap : Tendsto (caputoDeriv γ a f) (𝓝[>] a) (𝓝 0) :=
    tendsto_caputoDeriv_nhdsGT_left hγ hab hf
  have hder : Tendsto (deriv f) (𝓝[>] a) (𝓝 (deriv f a)) := by
    have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
      exact nhdsWithin_mono a Ioo_subset_Icc_self
    exact (hf a ⟨le_rfl, hab.le⟩).tendsto.mono_left hle
  have hdiff : Tendsto (fun x ↦ caputoDeriv γ a f x - deriv f x)
      (𝓝[>] a) (𝓝 (-deriv f a)) := by
    simpa using hcap.sub hder
  filter_upwards [hdiff.eventually_ne (neg_ne_zero.mpr hfa)] with x hx
  exact sub_ne_zero.mp hx

/-- If $\gamma < 1$, $a < b$, $f'$ is continuous on $[a, b]$, and $f'(a) \neq 0$, then there exists
$x \in (a, b)$ with $({}^C D_{a^+}^\gamma f)(x) \neq f'(x)$. -/
theorem exists_caputoDeriv_ne_deriv_of_deriv_ne_zero {γ a b : ℝ} {f : ℝ → E}
    (hγ : γ < 1) (hab : a < b) (hf : ContinuousOn (deriv f) (Icc a b)) (hfa : deriv f a ≠ 0) :
    ∃ x ∈ Ioo a b, caputoDeriv γ a f x ≠ deriv f x := by
  have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b ∧ caputoDeriv γ a f x ≠ deriv f x :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hab)
      (eventually_caputoDeriv_ne_deriv_nhdsGT_left hγ hab hf hfa)
  exact hev.exists

end InitialVanishing

/-! ### Boundary Non-Integrability, Gamma-Pole Obstruction, and Explicit Witnesses -/

section BoundarySingularity

/-- For $a < x$ and $g : \mathbb{R} \to \mathbb{R}$ continuous on $[a, x]$ with $g(x) \neq 0$, the
boundary kernel $t \mapsto g(t) / (x - t)$ fails to be Lebesgue integrable on $(a, x)$. -/
theorem not_integrableOn_caputoKernel_at_eq {a x : ℝ} {g : ℝ → ℝ}
    (hax : a < x) (hg : ContinuousOn g (Icc a x)) (hgx : g x ≠ 0) :
    ¬ IntegrableOn (fun t ↦ g t / (x - t)) (Ioo a x) := by
  intro hint
  have hgx_pos : 0 < |g x| := abs_pos.mpr hgx
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.continuousWithinAt_iff.mp (hg x ⟨hax.le, le_rfl⟩) (|g x| / 2) (half_pos hgx_pos)
  let δ : ℝ := min (δ₁ / 2) ((x - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hax))
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have haxδ : a < x - δ := by
    have : δ < x - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hax))
    linarith
  have hsub_int : IntegrableOn (fun t ↦ ‖g t / (x - t)‖) (Ioo (x - δ) x) :=
    (hint.mono_set (Ioo_subset_Ioo_left haxδ.le)).norm
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (|g x| / 2) * (x - t)⁻¹)
      (volume.restrict (Ioo (x - δ) x)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact continuousOn_const.mul
      (((continuousOn_const (s := Ioo (x - δ) x)).sub continuousOn_id).inv₀
        fun t ht ↦ sub_ne_zero.mpr ht.2.ne')
  have hconst_inv : IntegrableOn (fun t : ℝ ↦ (|g x| / 2) * (x - t)⁻¹) (Ioo (x - δ) x) := by
    refine hsub_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have ht_mem : t ∈ Icc a x := ⟨by linarith [ht.1], ht.2.le⟩
    have hdist : dist t x < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [ht.1]
    have hgt : |g x| / 2 ≤ |g t| := by
      have hd : |g t - g x| < |g x| / 2 := by simpa [Real.dist_eq] using hδ₁_spec ht_mem hdist
      have htri : |g x| - |g t| ≤ |g t - g x| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (g x) (g t)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hgx_pos), abs_of_pos (inv_pos.mpr hxt),
      Real.norm_eq_abs, abs_div, abs_of_pos hxt, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hgt (inv_pos.mpr hxt).le
  have hinv_x : IntegrableOn (fun t : ℝ ↦ (x - t)⁻¹) (Ioo (x - δ) x) := by
    have hu : IsUnit (|g x| / 2) := isUnit_iff_ne_zero.mpr (half_pos hgx_pos).ne'
    exact (integrable_const_mul_iff hu _).mp hconst_inv
  have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 δ := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : x - δ ≤ x)).mpr hinv_x
    simpa [sub_self, sub_sub_cancel] using (h1.comp_sub_left x).symm
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le hδ_pos.le]; exact ⟨le_rfl, hδ_pos.le⟩)

/-- At the integer boundary $\gamma = m$, the monomial $t \mapsto t^m$ has constant nonzero
$m$-th derivative $m!$, so its boundary Caputo kernel $t \mapsto (t^m)^{(m)} / (x - t)$ fails to
be Lebesgue integrable on $(a, x)$ for every $a < x$. -/
theorem not_integrableOn_caputoKernel_pow_at_eq {m : ℕ} {a x : ℝ} (hax : a < x) :
    ¬ IntegrableOn (fun t ↦ iteratedDeriv m (fun s : ℝ ↦ s ^ m) t / (x - t)) (Ioo a x) := by
  have heq : iteratedDeriv m (fun s : ℝ ↦ s ^ m) = fun _ ↦ (m.factorial : ℝ) := by
    ext t
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  rw [heq]
  exact not_integrableOn_caputoKernel_at_eq hax continuousOn_const
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- Explicit positive evaluation on the identity function: for $\gamma < 1$ and $x \ge 0$,
$({}^C D_{0^+}^{1, \gamma} \mathrm{id})(x) = x^{1 - \gamma} / \Gamma(2 - \gamma)$. -/
theorem caputoDerivOrder_one_id {γ x : ℝ} (hγ : γ < 1) (hx : 0 ≤ x) :
    caputoDerivOrder 1 γ 0 (id : ℝ → ℝ) x = x ^ (1 - γ) / Real.Gamma (2 - γ) := by
  rw [caputoDerivOrder_one, caputoDeriv_def, deriv_id',
    riemannLiouvilleIntegral_const (sub_pos.mpr hγ) hx (1 : ℝ)]
  simp only [sub_zero, smul_eq_mul, mul_one]
  congr 2
  ring

/-- Explicit Gamma-pole mismatch witness at the boundary $\gamma = 1$: for $f = \mathrm{id}$,
$({}^C D_{0^+}^{1, 1} \mathrm{id})(1) = 0 \neq 1 = \mathrm{id}'(1)$. -/
theorem caputoDerivOrder_one_self_id_ne_deriv :
    caputoDerivOrder 1 1 0 (id : ℝ → ℝ) 1 = 0 ∧
      deriv (id : ℝ → ℝ) 1 = 1 ∧
      caputoDerivOrder 1 1 0 (id : ℝ → ℝ) 1 ≠ deriv (id : ℝ → ℝ) 1 := by
  have hcap : caputoDerivOrder 1 1 0 (id : ℝ → ℝ) 1 = 0 := by
    simpa using caputoDerivOrder_self 1 0 (id : ℝ → ℝ) 1
  have hder : deriv (id : ℝ → ℝ) 1 = 1 := congrFun deriv_id' 1
  exact ⟨hcap, hder, by rw [hcap, hder]; exact zero_ne_one⟩

end BoundarySingularity

end MeasureTheory
