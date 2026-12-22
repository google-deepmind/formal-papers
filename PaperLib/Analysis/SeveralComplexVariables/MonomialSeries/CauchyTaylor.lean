module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import Mathlib.MeasureTheory.Integral.TorusIntegral

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Complex.PowerSeries.Identification
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.TorusIntegral

/-!
# Cauchy--Taylor Coefficients and Logarithmic-Hull Extension

This module defines the radius-independent multivariate Cauchy--Taylor coefficient operator
`Complex.holomorphicTaylorCoeff` and identifies it with the Cauchy torus integral
`Complex.cauchyPowerCoeff`, proves the global unconditional monomial expansion and forced unique
holomorphic extension to `Complex.logReinhardtHull` on complete Reinhardt domains, and deduces
forced holomorphic extension across Hartogs's L-shaped Reinhardt domains in $\mathbb{C}^2$.

## Main declarations

* `Complex.cauchyPowerCoeff`, `Complex.norm_cauchyPowerCoeff_le`,
  `Complex.holomorphicTaylorCoeff`, `Complex.holomorphicTaylorCoeff_zero`,
  `Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff`, `Complex.norm_holomorphicTaylorCoeff_le`,
  `Complex.hasSum_holomorphicTaylorCoeff`, `Complex.analyticOnNhd_holomorphicTaylorCoeff`,
  `Complex.differentiableOn_holomorphicTaylorCoeff`: multivariate Cauchy--Taylor coefficients.
* `Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt`,
  `Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt`,
  `Complex.logReinhardtHull_subset_monomialConvDomain`,
  `Complex.analyticOnNhd_tsum_holomorphicTaylorCoeff_logReinhardtHull`,
  `Complex.differentiableOn_tsum_holomorphicTaylorCoeff_logReinhardtHull`,
  `Complex.eqOn_tsum_holomorphicTaylorCoeff_of_isCompleteReinhardt`,
  `Complex.eqOn_logReinhardtHull_of_differentiableOn`,
  `Complex.existsUnique_differentiableOn_logReinhardtHull`,
  `Complex.existsUnique_differentiableOn_logReinhardtHull_lShapedReinhardt`: global monomial
  expansion and unique holomorphic extension to `Complex.logReinhardtHull`.

## References

* Mario DeFranco, *On Taylor series of zeros of complex-exponent polynomials*, arXiv:2101.01833
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Cauchy--Taylor Coefficients and Monomial Extension on Complete Reinhardt Domains -/

section CauchyTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

/-- Multivariate Cauchy contour integral power-series coefficient of `f : (Fin n → ℂ) → E` at
center `c` and polyradius `R`:
`c_{α, R}(f, c) = (2πi)⁻¹ⁿ • ∯ ζ in T(c, R), (∏ j, (ζ j - c j)^(α j + 1))⁻¹ • f ζ`. -/
noncomputable def cauchyPowerCoeff (f : (Fin n → ℂ) → E) (c : Fin n → ℂ)
    (R : Fin n → ℝ) (α : Fin n → ℕ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
    ∯ ζ in T(c, R), (∏ j, (ζ j - c j) ^ (α j + 1))⁻¹ • f ζ

/-- Definitional unfolding of `Complex.cauchyPowerCoeff`. -/
theorem cauchyPowerCoeff_def (f : (Fin n → ℂ) → E) (c : Fin n → ℂ)
    (R : Fin n → ℝ) (α : Fin n → ℕ) :
    cauchyPowerCoeff f c R α =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
        ∯ ζ in T(c, R), (∏ j, (ζ j - c j) ^ (α j + 1))⁻¹ • f ζ := by
  rw [cauchyPowerCoeff]

/-- The Cauchy power-series coefficient of the zero function is `0`. -/
@[simp, grind =]
theorem cauchyPowerCoeff_zero_fun (c : Fin n → ℂ) (R : Fin n → ℝ) (α : Fin n → ℕ) :
    cauchyPowerCoeff (0 : (Fin n → ℂ) → E) c R α = 0 := by
  rw [cauchyPowerCoeff]
  dsimp only [torusIntegral]
  simp

/-- Cauchy's inequality for `cauchyPowerCoeff`: if `‖f ζ‖ ≤ M` on the distinguished boundary torus
`∏ j, sphere (c j) (R j)` with `R j > 0`, then
`‖cauchyPowerCoeff f c R α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j`. -/
theorem norm_cauchyPowerCoeff_le {f : (Fin n → ℂ) → E} {c : Fin n → ℂ} {R : Fin n → ℝ} {M : ℝ}
    (hR : ∀ j, 0 < R j) (hf : ∀ ζ ∈ univ.pi (fun j ↦ sphere (c j) (R j)), ‖f ζ‖ ≤ M)
    (α : Fin n → ℕ) :
    ‖cauchyPowerCoeff f c R α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j := by
  rw [cauchyPowerCoeff]
  exact TauCeti.norm_torusIntegral_cauchyCoeff_le hR hf α

/-- Canonical radius-independent multivariate Taylor coefficient of `f : (Fin n → ℂ) → E` at
center `c` and multi-index `α : Fin n → ℕ`, defined via `iteratedFDeriv ℂ (∑ j, α j) f c` summed
over coordinate slot assignments with multiplicities `α`. -/
noncomputable def holomorphicTaylorCoeff (f : (Fin n → ℂ) → E) (c : Fin n → ℂ)
    (α : Fin n → ℕ) : E :=
  ((∑ j, α j).factorial : ℂ)⁻¹ •
    ∑ a ∈ Finset.univ.filter (fun a : Fin (∑ j, α j) → Fin n ↦
      ∀ j, Fintype.card {k // a k = j} = α j),
      iteratedFDeriv ℂ (∑ j, α j) f c (fun k ↦ Pi.single (a k) 1)

/-- Definitional unfolding of `Complex.holomorphicTaylorCoeff`. -/
theorem holomorphicTaylorCoeff_def (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) (α : Fin n → ℕ) :
    holomorphicTaylorCoeff f c α =
      ((∑ j, α j).factorial : ℂ)⁻¹ •
        ∑ a ∈ Finset.univ.filter (fun a : Fin (∑ j, α j) → Fin n ↦
          ∀ j, Fintype.card {k // a k = j} = α j),
          iteratedFDeriv ℂ (∑ j, α j) f c (fun k ↦ Pi.single (a k) 1) := by
  rw [holomorphicTaylorCoeff]

private lemma holomorphicTaylorCoeff_aux (f : (Fin n → ℂ) → E) (c : Fin n → ℂ)
    (α : Fin n → ℕ) (m : ℕ) (hm : ∑ j, α j = m) :
    holomorphicTaylorCoeff f c α =
      (m.factorial : ℂ)⁻¹ •
        ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin n ↦
          ∀ j, Fintype.card {k // a k = j} = α j),
          iteratedFDeriv ℂ m f c (fun k ↦ Pi.single (a k) 1) := by
  subst hm; rw [holomorphicTaylorCoeff]

/-- At multi-index `0`, `holomorphicTaylorCoeff f c 0` evaluates to `f c`. -/
@[simp, grind =]
theorem holomorphicTaylorCoeff_zero (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) :
    holomorphicTaylorCoeff f c 0 = f c := by
  rw [holomorphicTaylorCoeff_aux f c 0 0 (by simp)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Pi.zero_apply]
  rw [Finset.filter_true_of_mem fun _ _ _ ↦ Fintype.card_eq_zero,
    Finset.univ_unique (α := Fin 0 → Fin n), Finset.sum_singleton]
  exact iteratedFDeriv_zero_apply _

private lemma cauchy_dominated_hasSum
    {f : (Fin n → ℂ) → E} {d : (Fin n → ℕ) → E}
    {c : Fin n → ℂ} {ρ : Fin n → ℝ} (hρ : ∀ j, 0 < ρ j)
    {u : (Fin n → ℕ) → ℝ} (hu : Summable u)
    (hd : ∀ α, (∏ j, ρ j ^ α j) * ‖d α‖ ≤ u α)
    (hsum : ∀ z ∈ univ.pi (fun j ↦ sphere (c j) (ρ j)),
      HasSum (fun α ↦ (∏ j, (z j - c j) ^ α j) • d α) (f z))
    (β : Fin n → ℕ) :
    HasSum (fun α ↦ ∯ ζ in T(c, ρ),
      (∏ j, (ζ j - c j) ^ (β j + 1))⁻¹ • ((∏ j, (ζ j - c j) ^ α j) • d α))
      (∯ ζ in T(c, ρ), (∏ j, (ζ j - c j) ^ (β j + 1))⁻¹ • f ζ) := by
  have hnorm (θ : Fin n → ℝ) (j : Fin n) : ‖torusMap c ρ θ j - c j‖ = ρ j :=
    TauCeti.norm_torusMap_apply_sub_center θ j (hρ j).le
  have hne (θ : Fin n → ℝ) (j : Fin n) : torusMap c ρ θ j - c j ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hnorm]; exact (hρ j).ne')
  let C₀ : ℝ := ∏ j, (ρ j)⁻¹ ^ β j
  have hC₀ : 0 ≤ C₀ := Finset.prod_nonneg fun j _ ↦ pow_nonneg (inv_nonneg.mpr (hρ j).le) _
  dsimp only [torusIntegral]
  refine hasSum_integral_of_dominated_convergence (fun α _ ↦ C₀ * u α) ?_ ?_ ?_ ?_ ?_
  · intro α
    refine (Continuous.aestronglyMeasurable (by fun_prop)).smul ?_
    refine (Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun θ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hne θ j))).smul ?_
    exact Continuous.aestronglyMeasurable (Continuous.smul (by fun_prop) continuous_const)
  · intro α
    refine ae_of_all _ fun θ ↦ ?_
    simp only [norm_smul, norm_prod, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos (hρ _), norm_exp_ofReal_mul_I, norm_inv, norm_pow, hnorm]
    have hrad : (∏ j, ρ j) * (∏ j, ρ j ^ (β j + 1))⁻¹ = C₀ := by
      dsimp [C₀]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_inv, ← inv_pow]; field_simp [(hρ j).ne']
    rw [← mul_assoc, hrad]
    exact mul_le_mul_of_nonneg_left (hd α) hC₀
  · exact ae_of_all _ fun _ ↦ hu.mul_left C₀
  · simpa only [tsum_mul_left] using
      (continuous_const (y := C₀ * ∑' α, u α)).integrableOn_Icc.integrable
  · exact ae_of_all _ fun θ ↦
      ((hsum (torusMap c ρ θ)
        (TauCeti.torusMap_mem_pi_sphere (fun j ↦ (hρ j).le) θ)).const_smul _).const_smul _

variable [CompleteSpace E]

private lemma torusIntegral_cauchy_monomial
    {c : Fin n → ℂ} {ρ : Fin n → ℝ} (hρ : ∀ j, 0 < ρ j)
    (α β : Fin n → ℕ) (v : E) :
    (∯ ζ in T(c, ρ), (∏ j, (ζ j - c j) ^ (β j + 1))⁻¹ • ((∏ j, (ζ j - c j) ^ α j) • v)) =
      if α = β then (2 * Real.pi * I : ℂ) ^ n • v else 0 := by
  have htr : (∯ ζ in T(c, ρ),
      (∏ j, (ζ j - c j) ^ (β j + 1))⁻¹ • ((∏ j, (ζ j - c j) ^ α j) • v)) =
      ∯ ζ in T(0, ρ), (∏ j, ζ j ^ α j / ζ j ^ (β j + 1)) • v := by
    dsimp only [torusIntegral]
    congr 1; funext θ; congr 1
    have hsub (j : Fin n) : torusMap c ρ θ j - c j = torusMap 0 ρ θ j := by simp [torusMap]
    simp_rw [hsub, smul_smul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_comm]
  rw [htr, TauCeti.torusIntegral_smul_const, TauCeti.torusIntegral_prod_pow_div_pow β α hρ]
  split_ifs <;> simp

private lemma cauchyPowerCoeff_of_hasSum_on_torus
    {f : (Fin n → ℂ) → E} {d : (Fin n → ℕ) → E}
    {c : Fin n → ℂ} {ρ : Fin n → ℝ} (hρ : ∀ j, 0 < ρ j)
    {u : (Fin n → ℕ) → ℝ} (hu : Summable u)
    (hd : ∀ α, (∏ j, ρ j ^ α j) * ‖d α‖ ≤ u α)
    (hsum : ∀ z ∈ univ.pi (fun j ↦ sphere (c j) (ρ j)),
      HasSum (fun α ↦ (∏ j, (z j - c j) ^ α j) • d α) (f z))
    (β : Fin n → ℕ) :
    cauchyPowerCoeff f c ρ β = d β := by
  classical
  have hInt : HasSum
      (fun α : Fin n → ℕ ↦ if α = β then (2 * Real.pi * I : ℂ) ^ n • d β else 0)
      (∯ ζ in T(c, ρ), (∏ j, (ζ j - c j) ^ (β j + 1))⁻¹ • f ζ) :=
    (cauchy_dominated_hasSum hρ hu hd hsum β).congr_fun fun α ↦ by
      rw [torusIntegral_cauchy_monomial hρ α β (d α)]
      split_ifs with h <;> [subst h; skip] <;> rfl
  have heq : (∯ ζ in T(c, ρ), (∏ j, (ζ j - c j) ^ (β j + 1))⁻¹ • f ζ) =
      (2 * Real.pi * I : ℂ) ^ n • d β :=
    hInt.unique (hasSum_ite_eq β ((2 * Real.pi * I : ℂ) ^ n • d β))
  rw [cauchyPowerCoeff, heq, inv_pow, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), one_smul]

private lemma sum_filter_card_eq_iteratedFDeriv
    {f : (Fin n → ℂ) → E} {p : FormalMultilinearSeries ℂ (Fin n → ℂ) E}
    {c : Fin n → ℂ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p c r)
    (α : Fin n → ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin (∑ i, α i) → Fin n ↦
        ∀ i, Fintype.card {j // a j = i} = α i),
        p (∑ i, α i) (fun j ↦ Pi.single (a j) 1)) =
      holomorphicTaylorCoeff f c α := by
  rw [holomorphicTaylorCoeff]
  set S := Finset.univ.filter (fun a : Fin (∑ i, α i) → Fin n ↦
    ∀ i, Fintype.card {j // a j = i} = α i)
  have hmem_comp (τ : Equiv.Perm (Fin (∑ i, α i))) {a : Fin (∑ i, α i) → Fin n}
      (ha : a ∈ S) : a ∘ τ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro i
    rw [← ha i]
    exact Fintype.card_congr
      { toFun := fun j ↦ ⟨τ j.val, j.property⟩
        invFun := fun j ↦ ⟨τ.symm j.val, by simp [j.property]⟩
        left_inv := fun j ↦ Subtype.ext (τ.symm_apply_apply j.val)
        right_inv := fun j ↦ Subtype.ext (τ.apply_symm_apply j.val) }
  have hsum :
      (∑ a ∈ S, iteratedFDeriv ℂ (∑ i, α i) f c (fun j ↦ Pi.single (a j) 1)) =
        ((∑ i, α i).factorial : ℂ) •
          ∑ a ∈ S, p (∑ i, α i) (fun j ↦ Pi.single (a j) 1) := by
    simp_rw [hf.iteratedFDeriv_eq_sum_of_completeSpace]
    rw [Finset.sum_comm]
    have hstep (σ : Equiv.Perm (Fin (∑ i, α i))) :
        (∑ a ∈ S, p (∑ i, α i) (fun j ↦ Pi.single (a (σ j)) 1)) =
          ∑ b ∈ S, p (∑ i, α i) (fun j ↦ Pi.single (b j) 1) :=
      Finset.sum_bij (fun a _ ↦ a ∘ σ) (fun _ ha ↦ hmem_comp σ ha)
        (fun a₁ _ a₂ _ h ↦ funext fun j ↦ by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congr_fun h (σ.symm j))
        (fun b hb ↦ ⟨b ∘ σ.symm, hmem_comp σ.symm hb, funext fun _ ↦ by simp⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

/-- **Radius-independent Cauchy--Taylor identification.** Whenever `U ⊆ Fin n → ℂ` is open,
`f` is complex differentiable on `U`, `R j > 0` for all `j`, and the closed polydisc
`∏ j, closedBall (c j) (R j)` lies in `U`, the canonical Taylor coefficient
`holomorphicTaylorCoeff f c α` equals the Cauchy torus integral `cauchyPowerCoeff f c R α`. -/
theorem holomorphicTaylorCoeff_eq_cauchyPowerCoeff {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} {R : Fin n → ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hR : ∀ j, 0 < R j) (hsub : (univ.pi fun j ↦ closedBall (c j) (R j)) ⊆ U)
    (α : Fin n → ℕ) :
    holomorphicTaylorCoeff f c α = cauchyPowerCoeff f c R α := by
  have hcU : c ∈ U := hsub fun j _ ↦ mem_closedBall_self (hR j).le
  obtain ⟨p, r, hp⟩ := hf.analyticAt_of_finiteDimensional (hU.mem_nhds hcU)
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs_pos : (0 : ℝ) < s := mod_cast hs0
  let ρ : Fin n → ℝ := fun j ↦ min ((s : ℝ) / 2) (R j / 2)
  have hρ_pos (j : Fin n) : 0 < ρ j := lt_min (half_pos hs_pos) (half_pos (hR j))
  have hρ_le_s (j : Fin n) : ρ j ≤ s := (min_le_left _ _).trans (by linarith)
  have hρ_lt_R (j : Fin n) : ρ j < R j := (min_le_right _ _).trans_lt (half_lt_self (hR j))
  have hcauchy_ρ : cauchyPowerCoeff f c ρ α = holomorphicTaylorCoeff f c α := by
    rw [cauchyPowerCoeff, inv_pow, hp.torusIntegral_cauchyCoeff hsr hρ_pos hρ_le_s α]
    exact sum_filter_card_eq_iteratedFDeriv hp α
  have hK : IsCompact (univ.pi fun j ↦ sphere (c j) (R j)) :=
    isCompact_univ_pi fun j ↦ isCompact_sphere (c j) (R j)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  have hd_bound (β : Fin n → ℕ) :
      (∏ j, ρ j ^ β j) * ‖cauchyPowerCoeff f c R β‖ ≤ M * ∏ j, (ρ j / R j) ^ β j := by
    calc
      (∏ j, ρ j ^ β j) * ‖cauchyPowerCoeff f c R β‖
          ≤ (∏ j, ρ j ^ β j) * (M * ∏ j, (R j)⁻¹ ^ β j) :=
            mul_le_mul_of_nonneg_left (norm_cauchyPowerCoeff_le hR hM β)
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hρ_pos j).le _)
      _ = M * ∏ j, (ρ j / R j) ^ β j := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [← mul_pow, div_eq_mul_inv]
  have hu_sum : Summable (fun β : Fin n → ℕ ↦ M * ∏ j, (ρ j / R j) ^ β j) := by
    refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ ?_).summable.mul_left M
    rw [Real.norm_of_nonneg (div_nonneg (hρ_pos j).le (hR j).le), div_lt_one (hR j)]
    exact hρ_lt_R j
  have hf_sep : ∀ z ∈ univ.pi (fun j ↦ closedBall (c j) (R j)), ∀ j,
      z j ∈ ball (c j) (R j) → DifferentiableAt ℂ (fun x ↦ f (Function.update z j x)) (z j) :=
    fun z hz j _ ↦ (hf.differentiableAt (hU.mem_nhds (hsub hz))).comp_update j
  have hsum_torus : ∀ z ∈ univ.pi (fun j ↦ sphere (c j) (ρ j)),
      HasSum (fun β ↦ (∏ j, (z j - c j) ^ β j) • cauchyPowerCoeff f c R β) (f z) := by
    intro z hz
    have hw (j : Fin n) : ‖(z - c) j‖ < R j := by
      simpa only [Pi.sub_apply] using
        (mem_sphere_iff_norm.mp (hz j trivial)).trans_lt (hρ_lt_R j)
    simpa only [Pi.sub_apply, add_sub_cancel, cauchyPowerCoeff] using
      (hf.mono hsub).continuousOn.hasSum_torusIntegral_cauchyCoeff (w := z - c) hf_sep hw
  rw [← hcauchy_ρ]
  exact cauchyPowerCoeff_of_hasSum_on_torus hρ_pos hu_sum hd_bound hsum_torus α

/-- **Cauchy's inequality for `holomorphicTaylorCoeff`.** If `f` is complex differentiable on an
open set `U` containing `∏ j, closedBall (c j) (R j)` (`R j > 0`) and `‖f ζ‖ ≤ M` on the
distinguished boundary torus `∏ j, sphere (c j) (R j)`, then
`‖holomorphicTaylorCoeff f c α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j`. -/
theorem norm_holomorphicTaylorCoeff_le {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} {R : Fin n → ℝ} {M : ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hR : ∀ j, 0 < R j) (hsub : (univ.pi fun j ↦ closedBall (c j) (R j)) ⊆ U)
    (hb : ∀ ζ ∈ univ.pi (fun j ↦ sphere (c j) (R j)), ‖f ζ‖ ≤ M) (α : Fin n → ℕ) :
    ‖holomorphicTaylorCoeff f c α‖ ≤ M * ∏ j, (R j)⁻¹ ^ α j := by
  rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff hU hf hR hsub α]
  exact norm_cauchyPowerCoeff_le hR hb α

/-- **Multivariate Taylor expansion on an open polydisc.** If `f` is complex differentiable on an
open set `U` containing `∏ j, closedBall (c j) (R j)` (`R j > 0`), then for every `z` in the open
polydisc `∏ j, ball (c j) (R j)` the Taylor series `∑_α (z - c)^α • holomorphicTaylorCoeff f c α`
converges unconditionally to `f z`. -/
theorem hasSum_holomorphicTaylorCoeff {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}
    {c z : Fin n → ℂ} {R : Fin n → ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hR : ∀ j, 0 < R j) (hsub : (univ.pi fun j ↦ closedBall (c j) (R j)) ⊆ U)
    (hz : z ∈ univ.pi fun j ↦ ball (c j) (R j)) :
    HasSum (fun α : Fin n → ℕ ↦ (∏ j, (z j - c j) ^ α j) • holomorphicTaylorCoeff f c α) (f z) := by
  have hf_sep : ∀ y ∈ univ.pi (fun j ↦ closedBall (c j) (R j)), ∀ j,
      y j ∈ ball (c j) (R j) → DifferentiableAt ℂ (fun x ↦ f (Function.update y j x)) (y j) :=
    fun y hy j _ ↦ (hf.differentiableAt (hU.mem_nhds (hsub hy))).comp_update j
  have hw (j : Fin n) : ‖(z - c) j‖ < R j := by
    simpa only [Pi.sub_apply, mem_ball, dist_eq_norm] using hz j trivial
  have hsum := (hf.mono hsub).continuousOn.hasSum_torusIntegral_cauchyCoeff (w := z - c) hf_sep hw
  simp only [Pi.sub_apply, add_sub_cancel] at hsum
  refine hsum.congr_fun fun α ↦ ?_
  rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff hU hf hR hsub α, cauchyPowerCoeff]

/-- Analyticity of the `α`-th Taylor coefficient `z ↦ holomorphicTaylorCoeff f z α` on `U`. -/
theorem analyticOnNhd_holomorphicTaylorCoeff {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (α : Fin n → ℕ) :
    AnalyticOnNhd ℂ (fun z ↦ holomorphicTaylorCoeff f z α) U := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have h3 : (0 : ℝ) < ε / 3 := by positivity
  let R : Fin n → ℝ := fun _ ↦ ε / 3
  have hR (j : Fin n) : 0 < R j := h3
  set V := ball z₀ (ε / 3)
  have hz₀V : z₀ ∈ V := mem_ball_self h3
  have hsub_z (z : Fin n → ℂ) (hz : z ∈ V) :
      (univ.pi fun j ↦ closedBall (z j) (R j)) ⊆ U := by
    intro ζ hζ
    refine hball ((ball_pi z₀ hε).symm ▸ fun j _ ↦ ?_)
    have hzb : z ∈ univ.pi fun i ↦ ball (z₀ i) (ε / 3) := (ball_pi z₀ h3) ▸ hz
    have h2 : dist (z j) (z₀ j) < ε / 3 := hzb j trivial
    exact (dist_triangle _ (z j) _).trans_lt ((add_lt_add_of_le_of_lt (hζ j trivial) h2).trans
      (by dsimp [R]; linarith))
  let W : Set ((Fin n → ℂ) × (Fin n → ℂ)) := (fun p ↦ p.1 + p.2) ⁻¹' U
  have hfW : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ f (p.1 + p.2)) W :=
    (hf.analyticOnNhd_of_finiteDimensional hU).comp
      (fun _ _ ↦ analyticAt_fst.fun_add analyticAt_snd) (mapsTo_preimage _ _)
  have hprod_sub : V ×ˢ (univ.pi fun j ↦ sphere (0 : ℂ) |R j|) ⊆ W := by
    rintro ⟨z, η⟩ ⟨hz, hη⟩
    change z + η ∈ U
    refine hsub_z z hz fun j _ ↦ ?_
    rw [Pi.add_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      mem_sphere_zero_iff_norm.mp (hη j trivial), abs_of_pos (hR j)]
  have han_int : AnalyticOnNhd ℂ (fun z ↦ (2 * Real.pi * I : ℂ)⁻¹ ^ n •
      ∯ η in T(0, R), (∏ j, (η j - 0) ^ (α j + 1))⁻¹ • f (z + η)) V :=
    TauCeti.analyticOnNhd_torusIntegral_cauchyCoeff (fun j ↦ (hR j).ne') (hfW.mono hprod_sub) α
  refine (han_int z₀ hz₀V).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz₀V] with z hz
  rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff hU hf hR (hsub_z z hz) α, cauchyPowerCoeff]
  congr 1; dsimp only [torusIntegral]; congr 1; funext θ; congr 1
  have hmap : torusMap z R θ = z + torusMap 0 R θ := by ext j; simp [torusMap]
  have hsub_map (j : Fin n) : torusMap z R θ j - z j = torusMap 0 R θ j - 0 := by simp [torusMap]
  simp_rw [hsub_map, hmap]

/-- Complex differentiability of `z ↦ holomorphicTaylorCoeff f z α` on `U`. -/
theorem differentiableOn_holomorphicTaylorCoeff {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (α : Fin n → ℕ) :
    DifferentiableOn ℂ (fun z ↦ holomorphicTaylorCoeff f z α) U :=
  (analyticOnNhd_holomorphicTaylorCoeff hU hf α).differentiableOn

private lemma exists_closedPolydisc_subset_of_isCompleteReinhardt {U : Set (Fin n → ℂ)}
    (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U) {z : Fin n → ℂ} (hz : z ∈ U) :
    ∃ R : Fin n → ℝ, (∀ j, 0 < R j) ∧ (∀ j, ‖z j‖ < R j) ∧
      (univ.pi fun j ↦ closedBall (0 : ℂ) (R j)) ⊆ U := by
  let z_abs : Fin n → ℂ := fun j ↦ (‖z j‖ : ℂ)
  have hz_abs : z_abs ∈ U := isReinhardt_iff.mp hU_comp.isReinhardt hz fun j ↦ by simp [z_abs]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z_abs hz_abs
  let R : Fin n → ℝ := fun j ↦ ‖z j‖ + ε / 2
  have hR_pos (j : Fin n) : 0 < R j := add_pos_of_nonneg_of_pos (norm_nonneg _) (half_pos hε)
  have hw_mem : (fun j ↦ (R j : ℂ)) ∈ U := by
    refine hball ((ball_pi z_abs hε).symm ▸ fun j _ ↦ ?_)
    rw [mem_ball, dist_eq_norm]
    have hsub : (R j : ℂ) - z_abs j = ((ε / 2 : ℝ) : ℂ) := by dsimp [R, z_abs]; push_cast; ring
    rw [hsub, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  refine ⟨R, hR_pos, fun j ↦ by dsimp [R]; linarith,
    fun w hw ↦ isCompleteReinhardt_iff.mp hU_comp hw_mem fun j ↦ ?_⟩
  rw [norm_real, Real.norm_of_nonneg (hR_pos j).le]
  simpa only [mem_closedBall, dist_zero_right] using hw j trivial

/-- **Global monomial expansion on a complete Reinhardt domain.** For a complex differentiable map
`f : (Fin n → ℂ) → E` on an open complete Reinhardt set `U`, the origin Taylor series
`∑_α z^α • holomorphicTaylorCoeff f 0 α` converges unconditionally to `f z` for every `z ∈ U`. -/
theorem hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U)
    (hf : DifferentiableOn ℂ f U) {z : Fin n → ℂ} (hz : z ∈ U) :
    HasSum (fun α : Fin n → ℕ ↦ (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α) (f z) := by
  obtain ⟨R, hR_pos, hzR, hsub⟩ :=
    exists_closedPolydisc_subset_of_isCompleteReinhardt hU_open hU_comp hz
  simpa only [Pi.zero_apply, sub_zero] using
    hasSum_holomorphicTaylorCoeff (c := 0) hU_open hf hR_pos hsub
      (fun j _ ↦ mem_ball_zero_iff.mpr (hzR j))

/-- **Existence and uniqueness of the global monomial expansion on a nonempty open complete
Reinhardt domain.** There exists a unique coefficient family `c : (Fin n → ℕ) → E` such that
`∑_α z^α • c α` converges unconditionally to `f z` for all `z ∈ U`, namely
`c = holomorphicTaylorCoeff f 0` (which equals `cauchyPowerCoeff f 0 R` on every closed polydisc
`∏ j, closedBall 0 (R j) ⊆ U` with `R j > 0`). -/
theorem existsUnique_hasSum_monomial_of_isCompleteReinhardt {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hne : U.Nonempty) (hU_open : IsOpen U)
    (hU_comp : IsCompleteReinhardt U) (hf : DifferentiableOn ℂ f U) :
    ∃! c : (Fin n → ℕ) → E,
      ∀ z ∈ U, HasSum (fun α : Fin n → ℕ ↦ (∏ j, z j ^ α j) • c α) (f z) := by
  refine ⟨holomorphicTaylorCoeff f 0,
    fun z hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt hU_open hU_comp hf hz,
    fun c' hc' ↦ ?_⟩
  obtain ⟨R, hR_pos, _, hsub⟩ :=
    exists_closedPolydisc_subset_of_isCompleteReinhardt hU_open hU_comp (hU_comp.zero_mem hne)
  let ρ : Fin n → ℝ := fun j ↦ R j / 2
  have hρ_pos (j : Fin n) : 0 < ρ j := half_pos (hR_pos j)
  have hR_mem_U : (fun j ↦ (R j : ℂ)) ∈ U := hsub fun j _ ↦ by
    rw [mem_closedBall, dist_zero_right, norm_real, Real.norm_of_nonneg (hR_pos j).le]
  obtain ⟨M, hM⟩ :=
    (tendsto_zero_iff_norm_tendsto_zero.mp
      (hc' _ hR_mem_U).summable.tendsto_cofinite_zero).bddAbove_range_of_cofinite
  have hrw (j : Fin n) : ρ j < ‖(R j : ℂ)‖ := by
    rw [norm_real, Real.norm_of_nonneg (hR_pos j).le]; exact half_lt_self (hR_pos j)
  have hu_sum : Summable (fun α : Fin n → ℕ ↦ (∏ j, ρ j ^ α j) * ‖c' α‖) :=
    summable_prod_pow_mul_norm_of_norm_smul_le (fun α ↦ hM ⟨α, rfl⟩) (fun j ↦ (hρ_pos j).le) hrw
  have hsub_ρ : (univ.pi fun j ↦ closedBall (0 : ℂ) (ρ j)) ⊆ U :=
    (pi_mono fun j _ ↦ closedBall_subset_closedBall (half_lt_self (hR_pos j)).le).trans hsub
  have hsum_torus : ∀ z ∈ univ.pi (fun j ↦ sphere (0 : ℂ) (ρ j)),
      HasSum (fun α ↦ (∏ j, (z j - 0) ^ α j) • c' α) (f z) := fun z hz ↦ by
    simpa only [sub_zero] using hc' z (hsub_ρ ((pi_mono fun _ _ ↦ sphere_subset_closedBall) hz))
  ext α
  rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff (c := 0) hU_open hf hρ_pos hsub_ρ α]
  exact (cauchyPowerCoeff_of_hasSum_on_torus (c := 0) hρ_pos hu_sum (fun _ ↦ le_rfl)
    hsum_torus α).symm

/-- For an open complete Reinhardt set `U ⊆ Fin n → ℂ` and `f` complex differentiable on `U`,
the logarithmic Reinhardt hull `logReinhardtHull U` is contained in the open domain of absolute
convergence `monomialConvDomain (holomorphicTaylorCoeff f 0)`. -/
theorem logReinhardtHull_subset_monomialConvDomain {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U)
    (hf : DifferentiableOn ℂ f U) :
    logReinhardtHull U ⊆ monomialConvDomain (holomorphicTaylorCoeff f 0) := by
  refine (subset_iff_logReinhardtHull_subset hU_open hU_comp.isReinhardt
    (isCompleteReinhardt_monomialConvDomain _) (isLogConvex_monomialConvDomain _)).mp ?_
  intro z hz
  obtain ⟨R, hR_pos, hzR, hsub⟩ :=
    exists_closedPolydisc_subset_of_isCompleteReinhardt hU_open hU_comp hz
  have hK : IsCompact (univ.pi fun j ↦ sphere (0 : ℂ) (R j)) :=
    isCompact_univ_pi fun j ↦ isCompact_sphere 0 (R j)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  have hR_bdd : (fun j ↦ (R j : ℂ)) ∈ monomialBoundedSet (holomorphicTaylorCoeff f 0) := by
    refine mem_monomialBoundedSet_iff.mpr ⟨M, fun α ↦ ?_⟩
    have hcauchy := norm_holomorphicTaylorCoeff_le (c := 0) hU_open hf hR_pos hsub hM α
    calc
      ‖(∏ j, (R j : ℂ) ^ α j) • holomorphicTaylorCoeff f 0 α‖
          = (∏ j, R j ^ α j) * ‖holomorphicTaylorCoeff f 0 α‖ := by
            simp [norm_smul, norm_prod, Real.norm_of_nonneg (hR_pos _).le]
      _ ≤ (∏ j, R j ^ α j) * (M * ∏ j, (R j)⁻¹ ^ α j) :=
            mul_le_mul_of_nonneg_left hcauchy
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hR_pos j).le _)
      _ = M * ∏ j, (R j * (R j)⁻¹) ^ α j := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [mul_pow]
      _ = M := by
            rw [Finset.prod_eq_one fun j _ ↦ by rw [mul_inv_cancel₀ (hR_pos j).ne', one_pow],
              mul_one]
  refine pi_ball_subset_monomialConvDomain_of_mem_monomialBoundedSet hR_bdd fun j _ ↦ ?_
  rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hR_pos j).le]
  exact hzR j

/-- On `logReinhardtHull U`, the monomial series `F(z) = ∑' α, z^α • holomorphicTaylorCoeff f 0 α`
is complex-analytic (and hence complex differentiable). -/
theorem analyticOnNhd_tsum_holomorphicTaylorCoeff_logReinhardtHull {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U)
    (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ
      (fun z : Fin n → ℂ ↦ ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α)
      (logReinhardtHull U) :=
  (analyticOnNhd_tsum_monomialConvDomain (holomorphicTaylorCoeff f 0)).mono
    (logReinhardtHull_subset_monomialConvDomain hU_open hU_comp hf)

/-- On `logReinhardtHull U`, the monomial series `F(z) = ∑' α, z^α • holomorphicTaylorCoeff f 0 α`
is complex differentiable. -/
theorem differentiableOn_tsum_holomorphicTaylorCoeff_logReinhardtHull {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U)
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ
      (fun z : Fin n → ℂ ↦ ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α)
      (logReinhardtHull U) :=
  (analyticOnNhd_tsum_holomorphicTaylorCoeff_logReinhardtHull hU_open hU_comp hf).differentiableOn

/-- On `U`, the monomial series `z ↦ ∑' α, z^α • holomorphicTaylorCoeff f 0 α` agrees with `f`. -/
theorem eqOn_tsum_holomorphicTaylorCoeff_of_isCompleteReinhardt {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hU_open : IsOpen U) (hU_comp : IsCompleteReinhardt U)
    (hf : DifferentiableOn ℂ f U) :
    EqOn (fun z : Fin n → ℂ ↦ ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α)
      f U := fun _ hz ↦
  (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt hU_open hU_comp hf hz).tsum_eq

/-- Identity principle on `logReinhardtHull U`: any two maps complex differentiable on
`logReinhardtHull U` that agree on the nonempty open Reinhardt set `U` agree on all of
`logReinhardtHull U`. -/
theorem eqOn_logReinhardtHull_of_differentiableOn {F₁ F₂ : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hne : U.Nonempty) (hU_open : IsOpen U) (hU_reinh : IsReinhardt U)
    (hF₁ : DifferentiableOn ℂ F₁ (logReinhardtHull U))
    (hF₂ : DifferentiableOn ℂ F₂ (logReinhardtHull U))
    (heq : EqOn F₁ F₂ U) :
    EqOn F₁ F₂ (logReinhardtHull U) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hHull_open : IsOpen (logReinhardtHull U) := isOpen_logReinhardtHull U
  exact (hF₁.analyticOnNhd_of_finiteDimensional hHull_open).eqOn_of_preconnected_of_eventuallyEq
    (hF₂.analyticOnNhd_of_finiteDimensional hHull_open)
    (isConnected_logReinhardtHull ⟨z₀, hz₀⟩ hU_open hU_reinh).isPreconnected
    (subset_logReinhardtHull hU_open hU_reinh hz₀)
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz₀, heq⟩)

/-- **Forced holomorphic extension to the logarithmic Reinhardt hull.** Every map
`f : (Fin n → ℂ) → E` complex differentiable on a nonempty open complete Reinhardt set `U` admits a
holomorphic extension to `logReinhardtHull U`, unique up to equality on `logReinhardtHull U`. -/
theorem existsUnique_differentiableOn_logReinhardtHull {f : (Fin n → ℂ) → E}
    {U : Set (Fin n → ℂ)} (hne : U.Nonempty) (hU_open : IsOpen U)
    (hU_comp : IsCompleteReinhardt U) (hf : DifferentiableOn ℂ f U) :
    ∃ F : (Fin n → ℂ) → E,
      DifferentiableOn ℂ F (logReinhardtHull U) ∧ EqOn F f U ∧
      ∀ G : (Fin n → ℂ) → E, DifferentiableOn ℂ G (logReinhardtHull U) → EqOn G f U →
        EqOn G F (logReinhardtHull U) :=
  ⟨fun z ↦ ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • holomorphicTaylorCoeff f 0 α,
    differentiableOn_tsum_holomorphicTaylorCoeff_logReinhardtHull hU_open hU_comp hf,
    eqOn_tsum_holomorphicTaylorCoeff_of_isCompleteReinhardt hU_open hU_comp hf,
    fun _ hG hGf ↦ eqOn_logReinhardtHull_of_differentiableOn hne hU_open hU_comp.isReinhardt hG
      (differentiableOn_tsum_holomorphicTaylorCoeff_logReinhardtHull hU_open hU_comp hf)
      (hGf.trans (eqOn_tsum_holomorphicTaylorCoeff_of_isCompleteReinhardt hU_open hU_comp hf).symm)⟩

/-- **Hartogs L-shaped extension corollary.** For `0 < r < R`, every map `f : (Fin 2 → ℂ) → E`
into a complex Banach space `E` that is complex differentiable on `lShapedReinhardt r R` extends
to a map complex differentiable on `logReinhardtHull (lShapedReinhardt r R)`, uniquely up to
equality on `logReinhardtHull (lShapedReinhardt r R)`. -/
theorem existsUnique_differentiableOn_logReinhardtHull_lShapedReinhardt
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : (Fin 2 → ℂ) → E}
    (hf : DifferentiableOn ℂ f (lShapedReinhardt r R)) :
    ∃ F : (Fin 2 → ℂ) → E,
      DifferentiableOn ℂ F (logReinhardtHull (lShapedReinhardt r R)) ∧
      EqOn F f (lShapedReinhardt r R) ∧
      ∀ G : (Fin 2 → ℂ) → E,
        DifferentiableOn ℂ G (logReinhardtHull (lShapedReinhardt r R)) →
        EqOn G f (lShapedReinhardt r R) →
        EqOn G F (logReinhardtHull (lShapedReinhardt r R)) :=
  existsUnique_differentiableOn_logReinhardtHull
    (nonempty_lShapedReinhardt hr (hr.trans hrR))
    (isOpen_lShapedReinhardt r R)
    (isCompleteReinhardt_lShapedReinhardt r R)
    hf

end CauchyTaylor

end Complex
