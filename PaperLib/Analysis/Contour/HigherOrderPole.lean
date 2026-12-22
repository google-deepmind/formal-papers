module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Contour.Residue.Basic

import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Order.WithBot

/-!
# Higher-Order Pole Residue Calculus, Analytic Multipliers, and Quotient Formulas

Removable cofactor extensions, direct punctured iterated-derivative limit formulas, analytic
multiplier rules at simple poles, and higher-order denominator quotient formulas for
`TauCeti.Contour.residue` on complex Banach spaces `E`, building on
`TauCeti.Analysis.Contour.Residue.Basic`, `TauCeti.Analysis.Contour.Residue.SimplePole`,
`TauCeti.Analysis.Contour.Residue.Quotient`, and `TauCeti.Analysis.Contour.Residue.LogDeriv`.

When `f : ℂ → E` is meromorphic at `z₀` with `-(m : ℤ) ≤ meromorphicOrderAt f z₀` (`1 ≤ m`),
multiplying by `(z - z₀) ^ m` produces a removable singularity at `z₀` whose unique analytic germ
`G` computes `residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • iteratedDeriv (m - 1) G z₀`. Because an
open punctured neighborhood preserves local germs, `iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m •
f z)` converges along `𝓝[≠] z₀` directly to `((m - 1).factorial : ℂ) • residue f z₀` without
redefining `f` at `z₀`, while updating the product at `z₀` by its punctured limit yields `G`
explicitly. Specializing to `m = 1` gives Banach-valued scalar and vector analytic multiplier rules
at at-most-simple poles (and logarithmic-derivative residue formulas), and factoring an `m`-fold
denominator zero `h(z) = (z - z₀) ^ m * H(z)` yields the general higher-order quotient residue
formula together with the closed-form double-zero recipe (`m = 2`) and the nontrivial separation
between `(Complex.exp z - 1 - z)⁻¹` (residue `-2 / 3`) and `(z ^ 2)⁻¹` (residue `0`) at `0`.

## Main declarations

- `ContinuousLinearMap.map_residue`, `TauCeti.Contour.residue_comp_continuousLinearMap`:
  commutation of continuous `ℂ`-linear maps between Banach spaces with `TauCeti.Contour.residue`.
- `TauCeti.Contour.exists_analyticAt_eventuallyEq_pow_sub_smul`,
  `TauCeti.Contour.eventuallyEq_of_analyticAt_pow_sub_smul`,
  `TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul`: existence, germ uniqueness,
  and residue evaluation for the analytic cofactor `G` of `(z - z₀) ^ m • f z`.
- `TauCeti.Contour.tendsto_iteratedDeriv_pow_sub_smul_nhdsNE`,
  `TauCeti.Contour.tendsto_iteratedDeriv_pow_sub_mul_nhdsNE`,
  `TauCeti.Contour.residue_eq_of_tendsto_iteratedDeriv_pow_sub_smul`,
  `TauCeti.Contour.residue_eq_of_tendsto_iteratedDeriv_pow_sub_mul`: direct punctured
  iterated-derivative limit formulas and converse evaluation rules for poles of order at most `m`.
- `TauCeti.Contour.exists_tendsto_pow_sub_smul_nhdsNE`,
  `TauCeti.Contour.analyticAt_update_pow_sub_smul`,
  `TauCeti.Contour.residue_eq_iteratedDeriv_update_pow_sub_smul`: analyticity and residue formula
  for the point-updated cofactor `Function.update (fun z ↦ (z - z₀) ^ m • f z) z₀ L₀`.
- `TauCeti.Contour.residue_analyticAt_smul_of_neg_one_le_order`,
  `TauCeti.Contour.residue_smul_analyticAt_of_neg_one_le_order`,
  `TauCeti.Contour.residue_analyticAt_mul_of_neg_one_le_order`,
  `TauCeti.Contour.residue_mul_analyticAt_of_neg_one_le_order`,
  `TauCeti.Contour.residue_logDeriv_smul_eq_meromorphicOrderAt_smul`,
  `TauCeti.Contour.residue_mul_logDeriv_eq_meromorphicOrderAt_mul`: analytic scalar/vector
  multiplier rules at an at-most-simple pole and weighted logarithmic-derivative residues.
- `TauCeti.Contour.exists_analyticAt_pow_sub_mul_of_iteratedDeriv_eq_zero`,
  `TauCeti.Contour.meromorphicOrderAt_div_of_iteratedDeriv_eq_zero`,
  `TauCeti.Contour.neg_le_meromorphicOrderAt_div_of_iteratedDeriv_eq_zero`,
  `TauCeti.Contour.meromorphicOrderAt_div_eq_neg_of_iteratedDeriv_eq_zero`,
  `TauCeti.Contour.cofactor_ne_zero_of_eventuallyEq_pow_sub_mul`,
  `TauCeti.Contour.residue_div_eq_of_eventuallyEq_pow_sub_mul`: cofactor factorization, meromorphic
  order, and residue formula for quotients `g / h` at an `m`-fold zero of `h`.
- `TauCeti.Contour.residue_div_of_double_zero`,
  `TauCeti.Contour.residue_div_of_double_zero_sub`,
  `TauCeti.Contour.residue_inv_of_double_zero`: explicit double-zero denominator formulas (`m = 2`).
- `TauCeti.Contour.residue_inv_exp_sub_one_sub_id_zero`,
  `TauCeti.Contour.residue_inv_exp_sub_one_sub_id_zero_ne_zero`,
  `TauCeti.Contour.residue_inv_sq_zero`: nontrivial double-pole residue separation witnesses.

## References

* Francisco Correa, Andreas Fring, Takanobu Taira, *Moduli spaces for PT-regularized solitons*,
  arXiv:2208.03199 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace TauCeti.Contour

/-! ### Continuous Linear Map Commutation for Residues -/

section ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Applying a continuous `ℂ`-linear map `L : E →L[ℂ] F` between complex Banach spaces commutes
with taking the residue of a function `f : ℂ → E` meromorphic at `z₀`. -/
theorem _root_.ContinuousLinearMap.map_residue [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    L (residue f z₀) = residue (L ∘ f) z₀ := by
  obtain ⟨m, hm1, hm⟩ := (meromorphicOrderAt f z₀).exists_le_and_coe_le (-1)
  obtain ⟨φ, hφ_an, hφ_eq⟩ := exists_analyticAt_eventuallyEq_zpow_smul hf hm
  have hLφ_an : AnalyticAt ℂ (L ∘ φ) z₀ := (L.analyticAt (φ z₀)).comp hφ_an
  have hLf_eq : L ∘ f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ m • (L ∘ φ) z := by
    filter_upwards [hφ_eq] with z hz
    simp [Function.comp_apply, hz]
  rw [residue_eq_of_eventuallyEq_zpow_smul hm1 hφ_an hφ_eq,
    residue_eq_of_eventuallyEq_zpow_smul hm1 hLφ_an hLf_eq,
    map_smul, L.iteratedDeriv_comp_left hφ_an.contDiffAt le_top]

/-- The residue of the post-composition `L ∘ f` of a meromorphic Banach-space-valued map `f` with
a continuous `ℂ`-linear map `L : E →L[ℂ] F` into a complex Banach space `F` equals
`L (residue f z₀)`. -/
theorem residue_comp_continuousLinearMap [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    residue (L ∘ f) z₀ = L (residue f z₀) :=
  (L.map_residue hf).symm

end ContinuousLinearMap

/-! ### Higher-Order Pole Removable Cofactor and Punctured Iterated-Derivative Limits -/

section HigherOrderPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma exists_analyticAt_eventuallyEq_pow_sub_smul_aux
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    ∃ G : ℂ → E, AnalyticAt ℂ G z₀ ∧ (fun z ↦ (z - z₀) ^ m • f z) =ᶠ[𝓝[≠] z₀] G := by
  obtain ⟨G, hG_an, hfG⟩ := exists_analyticAt_eventuallyEq_zpow_smul hf hord
  refine ⟨G, hG_an, ?_⟩
  filter_upwards [hfG, self_mem_nhdsWithin] with z hz hzne
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  rw [hz, smul_smul, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero m hsub), one_smul]

/-- **Uniqueness of the analytic cofactor germ.** Any two maps `G₁, G₂ : ℂ → E` analytic at `z₀`
that both agree with `z ↦ (z - z₀) ^ m • f z` on punctured neighborhoods of `z₀` agree on a full
neighborhood of `z₀`. -/
theorem eventuallyEq_of_analyticAt_pow_sub_smul {f G₁ G₂ : ℂ → E} {z₀ : ℂ} {m : ℕ}
    (hG₁ : AnalyticAt ℂ G₁ z₀) (hG₂ : AnalyticAt ℂ G₂ z₀)
    (h₁ : (fun z ↦ (z - z₀) ^ m • f z) =ᶠ[𝓝[≠] z₀] G₁)
    (h₂ : (fun z ↦ (z - z₀) ^ m • f z) =ᶠ[𝓝[≠] z₀] G₂) :
    G₁ =ᶠ[𝓝 z₀] G₂ :=
  (hG₁.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hG₂.continuousAt).mp
    (h₁.symm.trans h₂)

/-- **Residue from any analytic cofactor of `(z - z₀) ^ m • f z`.** If `G : ℂ → E` into a complex
Banach space `E` is analytic at `z₀`, `1 ≤ m`, and `(z - z₀) ^ m • f z = G z` eventually on
`𝓝[≠] z₀`, then `residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • iteratedDeriv (m - 1) G z₀`. -/
theorem residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul [CompleteSpace E]
    {f G : ℂ → E} {z₀ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hG : AnalyticAt ℂ G z₀)
    (hEq : (fun z ↦ (z - z₀) ^ m • f z) =ᶠ[𝓝[≠] z₀] G) :
    residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • iteratedDeriv (m - 1) G z₀ := by
  have hfg : f =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ (-(m : ℤ)) • G z := by
    filter_upwards [hEq, self_mem_nhdsWithin] with z hz hzne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [← hz, smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hsub), one_smul]
  have hidx : (-1 - -(m : ℤ)).toNat = m - 1 := by omega
  rw [residue_eq_of_eventuallyEq_zpow_smul (by omega) hG hfg, hidx]

/-- **Removable cofactor extension and residue formula at an order-`≤ m` pole.** If `f : ℂ → E`
into a complex Banach space `E` is meromorphic at `z₀` with `-(m : ℤ) ≤ meromorphicOrderAt f z₀`
and `1 ≤ m`, there exists `G : ℂ → E` analytic at `z₀` agreeing with `z ↦ (z - z₀) ^ m • f z` on
`𝓝[≠] z₀` such that `residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • iteratedDeriv (m - 1) G z₀`. -/
theorem exists_analyticAt_eventuallyEq_pow_sub_smul [CompleteSpace E]
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    ∃ G : ℂ → E, AnalyticAt ℂ G z₀ ∧ ((fun z ↦ (z - z₀) ^ m • f z) =ᶠ[𝓝[≠] z₀] G) ∧
      residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • iteratedDeriv (m - 1) G z₀ := by
  obtain ⟨G, hG_an, hEq⟩ := exists_analyticAt_eventuallyEq_pow_sub_smul_aux hf hord
  exact ⟨G, hG_an, hEq, residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul hm hG_an hEq⟩

/-- **Punctured iterated-derivative limit for higher-order poles (Banach-valued).** If `f : ℂ → E`
into a complex Banach space `E` is meromorphic at `z₀` with `-(m : ℤ) ≤ meromorphicOrderAt f z₀`
and `1 ≤ m`, then without modifying `f` at `z₀`, the `(m - 1)`-st iterated complex derivative of
`z ↦ (z - z₀) ^ m • f z` converges along `𝓝[≠] z₀` to `((m - 1).factorial : ℂ) • residue f z₀`. -/
theorem tendsto_iteratedDeriv_pow_sub_smul_nhdsNE [CompleteSpace E]
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} (hm : 1 ≤ m) (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    Tendsto (iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m • f z)) (𝓝[≠] z₀)
      (𝓝 (((m - 1).factorial : ℂ) • residue f z₀)) := by
  obtain ⟨G, hG_an, hEq, hres⟩ := exists_analyticAt_eventuallyEq_pow_sub_smul hm hf hord
  have hfact : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have htarget : ((m - 1).factorial : ℂ) • residue f z₀ = iteratedDeriv (m - 1) G z₀ := by
    rw [hres, smul_inv_smul₀ hfact]
  rw [htarget]
  have hcont : ContinuousAt (iteratedDeriv (m - 1) G) z₀ :=
    (hG_an.iterated_deriv (m - 1)).continuousAt.congr
      (Eventually.of_forall fun z ↦ (congrFun (iteratedDeriv_eq_iterate (n := m - 1)) z).symm)
  have hlim : Tendsto (iteratedDeriv (m - 1) G) (𝓝[≠] z₀) (𝓝 (iteratedDeriv (m - 1) G z₀)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  obtain ⟨U, hU_open, hz₀U, hU_eq⟩ := mem_nhdsWithin.mp hEq
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hz₀U), self_mem_nhdsWithin]
    with z hzU hzne
  have hloc : G =ᶠ[𝓝 z] fun w ↦ (w - z₀) ^ m • f w := by
    filter_upwards [(hU_open.inter isOpen_compl_singleton).mem_nhds ⟨hzU, hzne⟩] with w hw
    exact (hU_eq hw).symm
  exact hloc.iteratedDeriv_eq (m - 1)

/-- **Evaluation of the residue from a punctured iterated-derivative limit (Banach-valued).** If
`f : ℂ → E` into a complex Banach space `E` is meromorphic at `z₀` with `1 ≤ m`,
`-(m : ℤ) ≤ meromorphicOrderAt f z₀`, and `iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m • f z)`
tends to `L` along `𝓝[≠] z₀`, then `residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • L`. -/
theorem residue_eq_of_tendsto_iteratedDeriv_pow_sub_smul [CompleteSpace E]
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} {L : E} (hm : 1 ≤ m) (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hlim : Tendsto (iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m • f z)) (𝓝[≠] z₀) (𝓝 L)) :
    residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ • L := by
  have heq := tendsto_nhds_unique (tendsto_iteratedDeriv_pow_sub_smul_nhdsNE hm hf hord) hlim
  have hfact : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← heq, inv_smul_smul₀ hfact]

/-- **Existence of the punctured cofactor limit.** If `f : ℂ → E` is meromorphic at `z₀` with
`-(m : ℤ) ≤ meromorphicOrderAt f z₀`, then `z ↦ (z - z₀) ^ m • f z` converges along `𝓝[≠] z₀`. -/
theorem exists_tendsto_pow_sub_smul_nhdsNE
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    ∃ L₀ : E, Tendsto (fun z ↦ (z - z₀) ^ m • f z) (𝓝[≠] z₀) (𝓝 L₀) := by
  obtain ⟨G, hG_an, hEq⟩ := exists_analyticAt_eventuallyEq_pow_sub_smul_aux hf hord
  exact ⟨G z₀, (hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm⟩

/-- **Point-updated analytic extension of `(z - z₀) ^ m • f z`.** If `f : ℂ → E` is meromorphic at
`z₀` with `-(m : ℤ) ≤ meromorphicOrderAt f z₀` and `z ↦ (z - z₀) ^ m • f z` converges along
`𝓝[≠] z₀` to `L₀`, then updating `z ↦ (z - z₀) ^ m • f z` at `z₀` to `L₀` yields a map analytic
at `z₀`. -/
theorem analyticAt_update_pow_sub_smul
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} {L₀ : E} (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hlim : Tendsto (fun z ↦ (z - z₀) ^ m • f z) (𝓝[≠] z₀) (𝓝 L₀)) :
    AnalyticAt ℂ (Function.update (fun z ↦ (z - z₀) ^ m • f z) z₀ L₀) z₀ := by
  classical
  obtain ⟨G, hG_an, hEqNE⟩ := exists_analyticAt_eventuallyEq_pow_sub_smul_aux hf hord
  have hL₀ : G z₀ = L₀ := tendsto_nhds_unique
    ((hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEqNE.symm) hlim
  refine hG_an.congr ?_
  filter_upwards [eventually_nhdsWithin_iff.mp hEqNE] with z hz
  rcases eq_or_ne z z₀ with rfl | hzne
  · simp [hL₀]
  · rw [Function.update_of_ne hzne, hz hzne]

/-- **Residue via the point-updated analytic extension.** Under the hypotheses of
`analyticAt_update_pow_sub_smul` with `[CompleteSpace E]` and `1 ≤ m`, `residue f z₀` equals
`((m - 1).factorial : ℂ)⁻¹` times the `(m - 1)`-st iterated derivative at `z₀` of
`Function.update (fun z ↦ (z - z₀) ^ m • f z) z₀ L₀`. -/
theorem residue_eq_iteratedDeriv_update_pow_sub_smul [CompleteSpace E]
    {f : ℂ → E} {z₀ : ℂ} {m : ℕ} {L₀ : E} (hm : 1 ≤ m) (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hlim : Tendsto (fun z ↦ (z - z₀) ^ m • f z) (𝓝[≠] z₀) (𝓝 L₀)) :
    residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ •
      iteratedDeriv (m - 1) (Function.update (fun z ↦ (z - z₀) ^ m • f z) z₀ L₀) z₀ := by
  classical
  have hG := analyticAt_update_pow_sub_smul hf hord hlim
  refine residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul hm hG ?_
  filter_upwards [self_mem_nhdsWithin] with z hzne
  rw [Function.update_of_ne hzne]

end HigherOrderPole

section HigherOrderPoleScalar

variable {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}

/-- **Punctured iterated-derivative limit for scalar higher-order poles (`*` form).** If
`f : ℂ → ℂ` is meromorphic at `z₀` with `1 ≤ m` and `-(m : ℤ) ≤ meromorphicOrderAt f z₀`, then
`iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m * f z)` tends along `𝓝[≠] z₀` to
`((m - 1).factorial : ℂ) * residue f z₀`. -/
theorem tendsto_iteratedDeriv_pow_sub_mul_nhdsNE (hm : 1 ≤ m) (hf : MeromorphicAt f z₀)
    (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    Tendsto (iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m * f z)) (𝓝[≠] z₀)
      (𝓝 (((m - 1).factorial : ℂ) * residue f z₀)) :=
  tendsto_iteratedDeriv_pow_sub_smul_nhdsNE hm hf hord

/-- **Evaluation of a scalar residue from a punctured iterated-derivative limit (`*` form).** If
`f : ℂ → ℂ` is meromorphic at `z₀` with `1 ≤ m`, `-(m : ℤ) ≤ meromorphicOrderAt f z₀`, and
`iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m * f z)` converges along `𝓝[≠] z₀` to `L`, then
`residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ * L`. -/
theorem residue_eq_of_tendsto_iteratedDeriv_pow_sub_mul {L : ℂ} (hm : 1 ≤ m)
    (hf : MeromorphicAt f z₀) (hord : (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hlim : Tendsto (iteratedDeriv (m - 1) (fun z ↦ (z - z₀) ^ m * f z)) (𝓝[≠] z₀) (𝓝 L)) :
    residue f z₀ = ((m - 1).factorial : ℂ)⁻¹ * L :=
  residue_eq_of_tendsto_iteratedDeriv_pow_sub_smul hm hf hord hlim

end HigherOrderPoleScalar

/-! ### Analytic Multiplier Rules at an At-Most-Simple Pole -/

section AnalyticMultipliers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Analytic scalar multiplier rule at an at-most-simple pole.** If `φ : ℂ → ℂ` is analytic at
`z₀` and `f : ℂ → E` into a complex Banach space `E` is meromorphic at `z₀` with
`-1 ≤ meromorphicOrderAt f z₀`, then `residue (fun z ↦ φ z • f z) z₀ = φ z₀ • residue f z₀`. -/
theorem residue_analyticAt_smul_of_neg_one_le_order {φ : ℂ → ℂ} {f : ℂ → E} {z₀ : ℂ}
    (hφ : AnalyticAt ℂ φ z₀) (hf : MeromorphicAt f z₀)
    (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    residue (fun z ↦ φ z • f z) z₀ = φ z₀ • residue f z₀ := by
  obtain ⟨G, hG_an, hEq, hres⟩ :=
    exists_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl hf (by simpa using hord)
  have hEq' : (fun z ↦ (z - z₀) ^ 1 • (φ z • f z)) =ᶠ[𝓝[≠] z₀] fun z ↦ φ z • G z := by
    filter_upwards [hEq] with z hz
    rw [smul_comm ((z - z₀) ^ 1) (φ z) (f z), hz]
  have hres' := residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl
    (hφ.smul hG_an) hEq'
  simpa [hres] using hres'

/-- **Analytic vector multiplier rule at an at-most-simple pole.** If `h : ℂ → ℂ` is meromorphic
at `z₀` with `-1 ≤ meromorphicOrderAt h z₀` and `Φ : ℂ → E` into a complex Banach space `E` is
analytic at `z₀`, then `residue (fun z ↦ h z • Φ z) z₀ = residue h z₀ • Φ z₀`. -/
theorem residue_smul_analyticAt_of_neg_one_le_order {h : ℂ → ℂ} {Φ : ℂ → E} {z₀ : ℂ}
    (hh : MeromorphicAt h z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt h z₀)
    (hΦ : AnalyticAt ℂ Φ z₀) :
    residue (fun z ↦ h z • Φ z) z₀ = residue h z₀ • Φ z₀ := by
  obtain ⟨q, hq_an, hEq, hres⟩ :=
    exists_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl hh (by simpa using hord)
  have hEq' : (fun z ↦ (z - z₀) ^ 1 • (h z • Φ z)) =ᶠ[𝓝[≠] z₀] fun z ↦ q z • Φ z := by
    filter_upwards [hEq] with z hz
    rw [← smul_assoc, smul_eq_mul, ← smul_eq_mul, hz]
  have hres' := residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl
    (hq_an.smul hΦ) hEq'
  simpa [hres] using hres'

/-- **Weighted logarithmic-derivative residue (Banach-valued).** If `f : ℂ → ℂ` is meromorphic at
`z₀` of integer order `n` (`meromorphicOrderAt f z₀ = n`) and `g : ℂ → E` into a complex Banach
space `E` is analytic at `z₀`, then `residue (fun z ↦ logDeriv f z • g z) z₀ = (n : ℂ) • g z₀`. -/
theorem residue_logDeriv_smul_eq_meromorphicOrderAt_smul {f : ℂ → ℂ} {g : ℂ → E} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hg : AnalyticAt ℂ g z₀) :
    residue (fun z ↦ logDeriv f z • g z) z₀ = (n : ℂ) • g z₀ := by
  have hmero : MeromorphicAt (logDeriv f) z₀ := hf.deriv.div hf
  have hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) z₀ := by
    simpa using neg_one_le_meromorphicOrderAt_logDeriv hf
  rw [residue_smul_analyticAt_of_neg_one_le_order hmero hord hg,
    residue_logDeriv_eq_meromorphicOrderAt hf hn]

end AnalyticMultipliers

section AnalyticMultipliersScalar

/-- **Analytic left-multiplier rule at an at-most-simple scalar pole (`*` form).** If `φ : ℂ → ℂ`
is analytic at `z₀` and `f : ℂ → ℂ` is meromorphic at `z₀` with `-1 ≤ meromorphicOrderAt f z₀`,
then `residue (fun z ↦ φ z * f z) z₀ = φ z₀ * residue f z₀`. -/
theorem residue_analyticAt_mul_of_neg_one_le_order {φ f : ℂ → ℂ} {z₀ : ℂ}
    (hφ : AnalyticAt ℂ φ z₀) (hf : MeromorphicAt f z₀)
    (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    residue (fun z ↦ φ z * f z) z₀ = φ z₀ * residue f z₀ :=
  residue_analyticAt_smul_of_neg_one_le_order hφ hf hord

/-- **Analytic right-multiplier rule at an at-most-simple scalar pole (`*` form).** If `h : ℂ → ℂ`
is meromorphic at `z₀` with `-1 ≤ meromorphicOrderAt h z₀` and `Φ : ℂ → ℂ` is analytic at `z₀`,
then `residue (fun z ↦ h z * Φ z) z₀ = residue h z₀ * Φ z₀`. -/
theorem residue_mul_analyticAt_of_neg_one_le_order {h Φ : ℂ → ℂ} {z₀ : ℂ}
    (hh : MeromorphicAt h z₀) (hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt h z₀)
    (hΦ : AnalyticAt ℂ Φ z₀) :
    residue (fun z ↦ h z * Φ z) z₀ = residue h z₀ * Φ z₀ :=
  residue_smul_analyticAt_of_neg_one_le_order hh hord hΦ

/-- **Weighted logarithmic-derivative residue (scalar `*` form).** If `f : ℂ → ℂ` is meromorphic at
`z₀` with `meromorphicOrderAt f z₀ = n` (`n : ℤ`) and `g : ℂ → ℂ` is analytic at `z₀`, then
`residue (fun z ↦ g z * logDeriv f z) z₀ = (n : ℂ) * g z₀`. -/
theorem residue_mul_logDeriv_eq_meromorphicOrderAt_mul {f g : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hg : AnalyticAt ℂ g z₀) :
    residue (fun z ↦ g z * logDeriv f z) z₀ = (n : ℂ) * g z₀ := by
  have hmero : MeromorphicAt (logDeriv f) z₀ := hf.deriv.div hf
  have hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) z₀ := by
    simpa using neg_one_le_meromorphicOrderAt_logDeriv hf
  rw [residue_analyticAt_mul_of_neg_one_le_order hg hmero hord,
    residue_logDeriv_eq_meromorphicOrderAt hf hn, mul_comm]

end AnalyticMultipliersScalar

/-! ### Higher-Order Denominator Quotients and Double-Zero Formula -/

section HigherOrderQuotient

variable {g h : ℂ → ℂ} {z₀ : ℂ} {m : ℕ}

/-- **Nonvanishing analytic cofactor at an `m`-fold zero.** If `h : ℂ → ℂ` is analytic at `z₀`
with `iteratedDeriv j h z₀ = 0` for all `j < m` and `iteratedDeriv m h z₀ ≠ 0`, there exists
`H : ℂ → ℂ` analytic at `z₀` with `H z₀ = iteratedDeriv m h z₀ / (m.factorial : ℂ) ≠ 0` and
`h z = (z - z₀) ^ m * H z` on a neighborhood of `z₀`. -/
theorem exists_analyticAt_pow_sub_mul_of_iteratedDeriv_eq_zero
    (hh : AnalyticAt ℂ h z₀) (hzero : ∀ j < m, iteratedDeriv j h z₀ = 0)
    (hne : iteratedDeriv m h z₀ ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H z₀ ∧ H z₀ = iteratedDeriv m h z₀ / (m.factorial : ℂ) ∧
      H z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, h z = (z - z₀) ^ m * H z := by
  have hord : analyticOrderAt h z₀ = m :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hh).mpr ⟨hzero, hne⟩
  obtain ⟨H, hH_an, hH_ne, hH_eq⟩ := hh.analyticOrderAt_eq_natCast.mp hord
  have hderiv : iteratedDeriv m h z₀ = (m.factorial : ℂ) * H z₀ := by
    have heq : h =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ m • H z := hH_eq
    rw [heq.iteratedDeriv_eq m, TauCeti.iteratedDeriv_pow_sub_smul_self hH_an.contDiffAt,
      nsmul_eq_mul]
  have hfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hHz₀ : H z₀ = iteratedDeriv m h z₀ / (m.factorial : ℂ) := by
    rw [hderiv, mul_div_cancel_left₀ _ hfact]
  refine ⟨H, hH_an, hHz₀, hH_ne, ?_⟩
  filter_upwards [hH_eq] with z hz
  simpa [smul_eq_mul] using hz

/-- **Meromorphic order of a quotient at an `m`-fold denominator zero.** If `g : ℂ → ℂ` is
meromorphic at `z₀` and `h : ℂ → ℂ` is analytic at `z₀` with `iteratedDeriv j h z₀ = 0` for all
`j < m` and `iteratedDeriv m h z₀ ≠ 0`, then `meromorphicOrderAt (fun z ↦ g z / h z) z₀ =
meromorphicOrderAt g z₀ - (m : WithTop ℤ)`. -/
theorem meromorphicOrderAt_div_of_iteratedDeriv_eq_zero
    (hg : MeromorphicAt g z₀) (hh : AnalyticAt ℂ h z₀)
    (hzero : ∀ j < m, iteratedDeriv j h z₀ = 0) (hne : iteratedDeriv m h z₀ ≠ 0) :
    meromorphicOrderAt (fun z ↦ g z / h z) z₀ = meromorphicOrderAt g z₀ - (m : WithTop ℤ) := by
  have hord : meromorphicOrderAt h z₀ = (m : WithTop ℤ) := by
    rw [hh.meromorphicOrderAt_eq,
      (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hh).mpr ⟨hzero, hne⟩]
    simp
  rw [fun_meromorphicOrderAt_div hg hh.meromorphicAt, hord]

/-- **Lower bound `-m` on the meromorphic order of `g / h` at an `m`-fold denominator zero.** If
`g` and `h` are analytic at `z₀` and `h` has an `m`-fold zero at `z₀`, then `g / h` has pole order
at most `m` at `z₀` (`-(m : ℤ) ≤ meromorphicOrderAt (fun z ↦ g z / h z) z₀`). -/
theorem neg_le_meromorphicOrderAt_div_of_iteratedDeriv_eq_zero
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hzero : ∀ j < m, iteratedDeriv j h z₀ = 0) (hne : iteratedDeriv m h z₀ ≠ 0) :
    (-(m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ g z / h z) z₀ := by
  rw [meromorphicOrderAt_div_of_iteratedDeriv_eq_zero hg.meromorphicAt hh hzero hne]
  rcases eq_or_ne (meromorphicOrderAt g z₀) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  · have hgnn := hg.meromorphicOrderAt_nonneg
    lift meromorphicOrderAt g z₀ to ℤ using htop with k
    have hk0 : 0 ≤ k := by exact_mod_cast hgnn
    have hle : (-(m : ℤ) : ℤ) ≤ k - (m : ℤ) := by omega
    exact_mod_cast hle

/-- **Exact pole order `-m` of `g / h` when `g z₀ ≠ 0`.** If `g` and `h` are analytic at `z₀` with
`g z₀ ≠ 0` and `h` has an `m`-fold zero at `z₀`, then
`meromorphicOrderAt (fun z ↦ g z / h z) z₀ = -(m : ℤ)`. -/
theorem meromorphicOrderAt_div_eq_neg_of_iteratedDeriv_eq_zero
    (hg : AnalyticAt ℂ g z₀) (hgne : g z₀ ≠ 0) (hh : AnalyticAt ℂ h z₀)
    (hzero : ∀ j < m, iteratedDeriv j h z₀ = 0) (hne : iteratedDeriv m h z₀ ≠ 0) :
    meromorphicOrderAt (fun z ↦ g z / h z) z₀ = (-(m : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_div_of_iteratedDeriv_eq_zero hg.meromorphicAt hh hzero hne,
    hg.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hgne)]
  simp

/-- Any analytic cofactor `H` satisfying `h z = (z - z₀) ^ m * H z` near `z₀` automatically
satisfies `H z₀ ≠ 0` whenever `iteratedDeriv m h z₀ ≠ 0`. -/
theorem cofactor_ne_zero_of_eventuallyEq_pow_sub_mul
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H z₀) (hne : iteratedDeriv m h z₀ ≠ 0)
    (hEq : ∀ᶠ z in 𝓝 z₀, h z = (z - z₀) ^ m * H z) :
    H z₀ ≠ 0 := by
  have heq : h =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ m • H z := by
    filter_upwards [hEq] with z hz
    simpa [smul_eq_mul] using hz
  have hderiv : iteratedDeriv m h z₀ = (m.factorial : ℂ) * H z₀ := by
    rw [heq.iteratedDeriv_eq m, TauCeti.iteratedDeriv_pow_sub_smul_self hH.contDiffAt,
      nsmul_eq_mul]
  intro h0
  rw [h0, mul_zero] at hderiv
  exact hne hderiv

/-- **Residue of a quotient `g / h` from a denominator factorization `h z = (z - z₀) ^ m * H z`.**
If `1 ≤ m`, `g` and `H` are analytic at `z₀`, `iteratedDeriv m h z₀ ≠ 0`, and
`h z = (z - z₀) ^ m * H z` near `z₀`, then `H z₀ ≠ 0` and
`residue (fun z ↦ g z / h z) z₀ = iteratedDeriv (m - 1) (fun z ↦ g z / H z) z₀ / (m - 1)!`. -/
theorem residue_div_eq_of_eventuallyEq_pow_sub_mul
    {H : ℂ → ℂ} (hm : 1 ≤ m) (hg : AnalyticAt ℂ g z₀) (hH : AnalyticAt ℂ H z₀)
    (hne : iteratedDeriv m h z₀ ≠ 0)
    (hEq : ∀ᶠ z in 𝓝 z₀, h z = (z - z₀) ^ m * H z) :
    residue (fun z ↦ g z / h z) z₀ =
      iteratedDeriv (m - 1) (fun z ↦ g z / H z) z₀ / ((m - 1).factorial : ℂ) := by
  have hHz₀ : H z₀ ≠ 0 := cofactor_ne_zero_of_eventuallyEq_pow_sub_mul hH hne hEq
  have hgH_an : AnalyticAt ℂ (fun z ↦ g z / H z) z₀ := hg.div hH hHz₀
  have hEqNE : (fun z ↦ (z - z₀) ^ m • (g z / h z)) =ᶠ[𝓝[≠] z₀] fun z ↦ g z / H z := by
    filter_upwards [nhdsWithin_le_nhds hEq,
      (hH.continuousAt.eventually_ne hHz₀).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hhz hHz hzne
    have hpow : (z - z₀) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hzne)
    rw [smul_eq_mul, hhz]
    field_simp
  rw [residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul hm hgH_an hEqNE,
    smul_eq_mul, inv_mul_eq_div]

private lemma cofactor_jet_of_double_zero {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H z₀) (hEq : ∀ᶠ z in 𝓝 z₀, h z = (z - z₀) ^ 2 * H z) :
    H z₀ = iteratedDeriv 2 h z₀ / 2 ∧ deriv H z₀ = iteratedDeriv 3 h z₀ / 6 := by
  have heq : h =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ 2 • H z := by
    filter_upwards [hEq] with z hz
    simpa [smul_eq_mul] using hz
  have h2 : iteratedDeriv 2 h z₀ = 2 * H z₀ := by
    rw [heq.iteratedDeriv_eq 2, TauCeti.iteratedDeriv_pow_sub_smul_self hH.contDiffAt,
      nsmul_eq_mul]
    norm_num
  have h3 : ((2 + 1).factorial : ℂ)⁻¹ * iteratedDeriv 3 h z₀ = deriv H z₀ := by
    have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 2 1
      (hH.contDiffAt (n := (3 : ℕ)))
    rw [heq.iteratedDeriv_eq 3]
    simpa only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_one, smul_eq_mul, one_mul] using hshift
  have hfact3 : ((2 + 1).factorial : ℂ) = 6 := by norm_num
  rw [hfact3] at h3
  refine ⟨?_, ?_⟩
  · linear_combination (1 / 2 : ℂ) * h2.symm
  · linear_combination -h3

/-- **Explicit residue formula at a double zero of the denominator (`m = 2`).** If `g` and `h` are
analytic at `z₀` with `h z₀ = 0`, `deriv h z₀ = 0`, and `iteratedDeriv 2 h z₀ ≠ 0`, then
`residue (fun z ↦ g z / h z) z₀ =
(6 * deriv g z₀ * iteratedDeriv 2 h z₀ - 2 * g z₀ * iteratedDeriv 3 h z₀) /
(3 * iteratedDeriv 2 h z₀ ^ 2)`. -/
theorem residue_div_of_double_zero (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ = 0) (hh1 : deriv h z₀ = 0) (hh2 : iteratedDeriv 2 h z₀ ≠ 0) :
    residue (fun z ↦ g z / h z) z₀ =
      (6 * deriv g z₀ * iteratedDeriv 2 h z₀ - 2 * g z₀ * iteratedDeriv 3 h z₀) /
        (3 * iteratedDeriv 2 h z₀ ^ 2) := by
  have hzero : ∀ j < 2, iteratedDeriv j h z₀ = 0 := by
    intro j hj
    interval_cases j
    · simpa using hh0
    · simpa using hh1
  obtain ⟨H, hH_an, -, hH_ne, hEq⟩ :=
    exists_analyticAt_pow_sub_mul_of_iteratedDeriv_eq_zero hh hzero hh2
  obtain ⟨hH0, hH1⟩ := cofactor_jet_of_double_zero hH_an hEq
  rw [residue_div_eq_of_eventuallyEq_pow_sub_mul (by decide : 1 ≤ 2) hg hH_an hh2 hEq]
  rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one]
  rw [show (fun z ↦ g z / H z) = g / H from rfl,
    deriv_div hg.differentiableAt hH_an.differentiableAt hH_ne, hH0, hH1]
  field_simp [hh2]
  ring

/-- **Split difference form of the double-zero denominator residue formula.** Under the hypotheses
of `residue_div_of_double_zero`, `residue (fun z ↦ g z / h z) z₀ =
2 * deriv g z₀ / iteratedDeriv 2 h z₀ - 2 * g z₀ * iteratedDeriv 3 h z₀ /
(3 * iteratedDeriv 2 h z₀ ^ 2)`. -/
theorem residue_div_of_double_zero_sub (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ = 0) (hh1 : deriv h z₀ = 0) (hh2 : iteratedDeriv 2 h z₀ ≠ 0) :
    residue (fun z ↦ g z / h z) z₀ =
      2 * deriv g z₀ / iteratedDeriv 2 h z₀ -
        2 * g z₀ * iteratedDeriv 3 h z₀ / (3 * iteratedDeriv 2 h z₀ ^ 2) := by
  rw [residue_div_of_double_zero hg hh hh0 hh1 hh2]
  field_simp [hh2]
  ring

/-- **Reciprocal residue at a double zero of `h`.** Specializing `residue_div_of_double_zero` to
`g = 1` gives `residue (fun z ↦ (h z)⁻¹) z₀ =
-2 * iteratedDeriv 3 h z₀ / (3 * iteratedDeriv 2 h z₀ ^ 2)`. -/
theorem residue_inv_of_double_zero (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ = 0) (hh1 : deriv h z₀ = 0) (hh2 : iteratedDeriv 2 h z₀ ≠ 0) :
    residue (fun z ↦ (h z)⁻¹) z₀ =
      -2 * iteratedDeriv 3 h z₀ / (3 * iteratedDeriv 2 h z₀ ^ 2) := by
  have h := residue_div_of_double_zero (g := fun _ ↦ 1) analyticAt_const hh hh0 hh1 hh2
  simpa only [one_div, deriv_const, mul_zero, zero_mul, zero_sub, mul_one, neg_mul] using h

end HigherOrderQuotient

/-! ### Nontrivial Double-Pole Separation Witnesses -/

section SeparationWitnesses

/-- **Nontrivial nonzero residue at a double pole.** The reciprocal `(Complex.exp z - 1 - z)⁻¹` has
a double pole at `0` with nonzero residue `-(2 / 3 : ℂ)`, arising from the cubic Taylor term of
`Complex.exp z - 1 - z`. -/
@[simp]
theorem residue_inv_exp_sub_one_sub_id_zero :
    residue (fun z : ℂ ↦ (Complex.exp z - 1 - z)⁻¹) 0 = -(2 / 3 : ℂ) := by
  set h : ℂ → ℂ := fun z ↦ Complex.exp z - 1 - z
  have hh_an : AnalyticAt ℂ h 0 := (analyticAt_cexp.sub analyticAt_const).sub analyticAt_id
  have hh0 : h 0 = 0 := by simp [h]
  have hd1 : deriv h = fun z ↦ Complex.exp z - 1 := by
    ext z
    exact HasDerivAt.deriv (f := h)
      (((Complex.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z))
  have hd2 : iteratedDeriv 2 h = Complex.exp := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext z
    exact ((Complex.hasDerivAt_exp z).sub_const 1).deriv
  have hd3 : iteratedDeriv 3 h = Complex.exp := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, Complex.deriv_exp]
  have hh1 : deriv h 0 = 0 := by simp [hd1]
  have hh2 : iteratedDeriv 2 h 0 = 1 := by simp [hd2]
  have hh3 : iteratedDeriv 3 h 0 = 1 := by simp [hd3]
  have hh2_ne : iteratedDeriv 2 h 0 ≠ 0 := by rw [hh2]; exact one_ne_zero
  change residue (fun z ↦ (h z)⁻¹) 0 = -(2 / 3 : ℂ)
  rw [residue_inv_of_double_zero hh_an hh0 hh1 hh2_ne, hh2, hh3]
  norm_num

/-- Non-vanishing of `residue (fun z : ℂ ↦ (Complex.exp z - 1 - z)⁻¹) 0`, witnessing that a double
pole can carry a nonzero residue. -/
theorem residue_inv_exp_sub_one_sub_id_zero_ne_zero :
    residue (fun z : ℂ ↦ (Complex.exp z - 1 - z)⁻¹) 0 ≠ 0 := by
  rw [residue_inv_exp_sub_one_sub_id_zero]
  norm_num

/-- **Vanishing residue of the pure double pole `(z ^ 2)⁻¹` at `0`**, separating pure inverse-square
singularities from asymmetric double poles such as `(Complex.exp z - 1 - z)⁻¹`. -/
@[simp]
theorem residue_inv_sq_zero : residue (fun z : ℂ ↦ (z ^ 2)⁻¹) 0 = 0 := by
  have heq : (fun z : ℂ ↦ (z ^ 2)⁻¹) =ᶠ[𝓝[≠] 0] fun z : ℂ ↦ 1 / (z - 0) ^ (1 + 1) :=
    Eventually.of_forall fun z ↦ by simp
  rw [residue_congr_nhdsNE heq, residue_const_div_sub_pow]
  simp

end SeparationWitnesses

end TauCeti.Contour
