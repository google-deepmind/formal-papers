module

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Clunie
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.MeromorphicHadamard
public import PaperLib.Analysis.Nevanlinna.RationalFunction

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Meromorphic.CodiscreteAlgebra
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Borel's Exponential-Combination Theorem and Rational-Exponential Independence

Borel's exponential-combination theorem for meromorphic and entire coefficients of finite
Nevanlinna order, together with rational-exponential linear independence and term-by-term matching
on `ℂ`.

## Main declarations

* `ValueDistribution.poleMultiplicity_iteratedDeriv_div_le`: pole multiplicity bound for higher
  logarithmic derivatives `f^{(i)} / f` in terms of `i` and whether `meromorphicOrderAt f z = 0`.
* `ValueDistribution.borel_linear_combination_eq_zero_of_meromorphic`: Borel's linear independence
  theorem for finite sums `∑ j, a_j * exp(g_j) = a₀` with meromorphic coefficients of order
  `≤ ρ` and entire exponents `g_j` not equal to polynomials of degree `≤ ρ` (nor their pairwise
  differences).
* `Complex.borel_linear_combination_eq_zero`: entire-function specialization using
  `TauCeti.OrderLE`.
* `ValueDistribution.ratFunc_exp_poly_eq_zero_of_distinct`: vanishing of `∑ j, r_j * exp(α_j) = r₀`
  for `RatFunc ℂ` coefficients and pairwise non-constant-difference polynomials `α_j : ℂ[X]`.
* `ValueDistribution.ratFunc_exp_poly_matching`: unique term-by-term matching up to additive
  constants in `α_i - β_{f(i)}` for two-sided sums of rational-exponential terms.
* `ValueDistribution.borel_witness_exp_poly_independence`,
  `ValueDistribution.not_borel_of_constant_exponent`: concrete non-vacuity and sharpness
  witnesses.

## References

* Tania Biswas, Sayantan Maity, Abhijit Banerjee, *On transcendental meromorphic solutions of
  certain types of differential equations*, arXiv:2103.14893 (2021) (source licensed under CC BY
  4.0).
-/

public noncomputable section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open scoped ENNReal Matrix Nat

namespace ValueDistribution

/-! ### Section 1: Pole Multiplicity of Higher Logarithmic Derivatives -/

section PoleMultiplicityIteratedDeriv

private lemma analyticAt_iteratedDeriv {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (i : ℕ) :
    AnalyticAt ℂ (iteratedDeriv i g) z := by
  induction i with
  | zero => simpa using hg
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma eventuallyEq_nhdsNE_iteratedDeriv {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝[≠] z] g) (i : ℕ) : iteratedDeriv i f =ᶠ[𝓝[≠] z] iteratedDeriv i g := by
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hopen : IsOpen (ball z r \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have heq : Set.EqOn f g (ball z r \ {z}) := fun w hw ↦ hball ⟨hw.1, hw.2⟩
  have hid := heq.iteratedDeriv_of_isOpen hopen i
  exact Metric.mem_nhdsWithin_iff.mpr ⟨r, hr0, fun w hw ↦ hid ⟨hw.1, hw.2⟩⟩

private lemma exists_analyticAt_iteratedDeriv_zpow_mul (z : ℂ) (m : ℤ) (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g z) (i : ℕ) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A z ∧
      ∀ᶠ w in 𝓝[≠] z,
        iteratedDeriv i (fun v ↦ (v - z) ^ m * g v) w = (w - z) ^ (m - i) * A w := by
  induction i generalizing g with
  | zero => exact ⟨g, hg, Eventually.of_forall fun w ↦ by simp⟩
  | succ i ih =>
    obtain ⟨A, hA, hfeq⟩ := ih g hg
    let B : ℂ → ℂ := fun w ↦ ((m - i : ℤ) : ℂ) * A w + (w - z) * deriv A w
    have hB : AnalyticAt ℂ B z :=
      (analyticAt_const.mul hA).add ((analyticAt_id.sub analyticAt_const).mul hA.deriv)
    refine ⟨B, hB, ?_⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hfeq
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hA.eventually_analyticAt
    let r : ℝ := min r₁ r₂
    have hopen : IsOpen (ball z r \ {z}) := isOpen_ball.sdiff isClosed_singleton
    refine Metric.mem_nhdsWithin_iff.mpr ⟨r, lt_min hr₁ hr₂, fun w hw ↦ ?_⟩
    change iteratedDeriv (i + 1) (fun v ↦ (v - z) ^ m * g v) w =
      (w - z) ^ (m - ((i + 1 : ℕ) : ℤ)) * B w
    have hw_ne : w - z ≠ 0 := sub_ne_zero.mpr hw.2
    have hloc : iteratedDeriv i (fun v ↦ (v - z) ^ m * g v) =ᶠ[𝓝 w]
        fun v ↦ (v - z) ^ (m - i) * A v :=
      eventually_of_mem (hopen.mem_nhds hw) fun v hv ↦
        hball₁ ⟨mem_ball.mpr ((mem_ball.mp hv.1).trans_le (min_le_left _ _)), hv.2⟩
    have hAw : AnalyticAt ℂ A w :=
      hball₂ (mem_ball.mpr ((mem_ball.mp hw.1).trans_le (min_le_right _ _)))
    have hpow_deriv : HasDerivAt (fun v : ℂ ↦ (v - z) ^ (m - (i : ℤ)))
        (((m - (i : ℤ) : ℤ) : ℂ) * (w - z) ^ (m - (i : ℤ) - 1)) w := by
      simpa [Function.comp_def, mul_one] using
        (hasDerivAt_zpow (m - (i : ℤ)) (w - z) (Or.inl hw_ne)).comp w
          ((hasDerivAt_id w).sub_const z)
    have hprod_deriv := hpow_deriv.mul hAw.differentiableAt.hasDerivAt
    change HasDerivAt (fun v ↦ (v - z) ^ (m - (i : ℤ)) * A v)
      ((((m - (i : ℤ) : ℤ) : ℂ) * (w - z) ^ (m - (i : ℤ) - 1)) * A w +
        (w - z) ^ (m - (i : ℤ)) * deriv A w) w at hprod_deriv
    rw [iteratedDeriv_succ, hloc.deriv_eq, hprod_deriv.deriv]
    have hpow_split : (w - z) ^ (m - (i : ℤ)) =
        (w - z) ^ (m - ((i + 1 : ℕ) : ℤ)) * (w - z) := by
      have h1 : (m - ((i + 1 : ℕ) : ℤ)) + 1 = m - (i : ℤ) := by push_cast; ring
      rw [← h1, zpow_add_one₀ hw_ne]
    have hpow_eq : (w - z) ^ (m - (i : ℤ) - 1) = (w - z) ^ (m - ((i + 1 : ℕ) : ℤ)) := by
      congr 1; push_cast; ring
    rw [hpow_eq, hpow_split]
    dsimp only [B]; ring

/-- The pole multiplicity of the higher logarithmic derivative `iteratedDeriv i f / f` at `z` is
`0` when `meromorphicOrderAt f z = 0`, and at most `i` in general. -/
private theorem poleMultiplicity_iteratedDeriv_div_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) (i : ℕ) (z : ℂ) :
    poleMultiplicity (fun w ↦ iteratedDeriv i f w / f w) z ≤
      if meromorphicOrderAt f z = 0 then 0 else i := by
  have hne_top : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
    hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  set m : ℤ := (meromorphicOrderAt f z).untop₀
  have hm : meromorphicOrderAt f z = (m : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top hne_top).symm
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf z)).mp hm
  have hfg' : f =ᶠ[𝓝[≠] z] fun v ↦ (v - z) ^ m * g v :=
    hfg.mono fun w hw ↦ by simpa [smul_eq_mul] using hw
  have hderiv_eq := eventuallyEq_nhdsNE_iteratedDeriv hfg' i
  have hmer_quot : Meromorphic (fun w ↦ iteratedDeriv i f w / f w) :=
    (meromorphic_iteratedDeriv hf i).fun_div hf
  by_cases hm0 : meromorphicOrderAt f z = 0
  · simp only [hm0, reduceIte]
    have hm_zero : m = 0 := by exact_mod_cast (hm.symm.trans hm0)
    have hg_eq : f =ᶠ[𝓝[≠] z] g := hfg'.mono fun w hw ↦ by simp [hw, hm_zero]
    have hquot : (fun w ↦ iteratedDeriv i f w / f w) =ᶠ[𝓝[≠] z]
        fun w ↦ iteratedDeriv i g w / g w := by
      filter_upwards [eventuallyEq_nhdsNE_iteratedDeriv hg_eq i, hg_eq] with w h1 h2
      rw [h1, h2]
    have hord : 0 ≤ meromorphicOrderAt (fun w ↦ iteratedDeriv i f w / f w) z := by
      rw [meromorphicOrderAt_congr hquot]
      exact ((analyticAt_iteratedDeriv hg_an i).div hg_an hg_ne).meromorphicOrderAt_nonneg
    rw [poleMultiplicity_def, hmer_quot.meromorphicOn.divisor_apply (mem_univ z)]
    have huntop : 0 ≤ (meromorphicOrderAt (fun w ↦ iteratedDeriv i f w / f w) z).untop₀ :=
      WithTop.untop₀_nonneg.mpr hord
    omega
  · simp only [hm0, reduceIte]
    obtain ⟨A, hA_an, hA_eq⟩ := exists_analyticAt_iteratedDeriv_zpow_mul z m g hg_an i
    have hquot : (fun w ↦ iteratedDeriv i f w / f w) =ᶠ[𝓝[≠] z]
        (fun w ↦ (w - z) ^ (-(i : ℤ))) * (fun w ↦ A w / g w) := by
      filter_upwards [self_mem_nhdsWithin, hderiv_eq, hfg', hA_eq] with w hw h1 h2 h3
      have hw_ne : w - z ≠ 0 := sub_ne_zero.mpr hw
      have hpow : (w - z) ^ (m - (i : ℤ)) = (w - z) ^ (-(i : ℤ)) * (w - z) ^ m := by
        rw [← zpow_add₀ hw_ne]; congr 1; ring
      change iteratedDeriv i f w / f w = (w - z) ^ (-(i : ℤ)) * (A w / g w)
      rw [h1, h2, h3, hpow]
      field_simp [zpow_ne_zero m hw_ne]
    have hAg : AnalyticAt ℂ (fun w ↦ A w / g w) z := hA_an.div hg_an hg_ne
    have hzpow_m : MeromorphicAt (fun w ↦ (w - z) ^ (-(i : ℤ))) z :=
      ((MeromorphicAt.id z).sub (.const z z)).fun_zpow (-(i : ℤ))
    have hzpow_ord : meromorphicOrderAt (fun w ↦ (w - z) ^ (-(i : ℤ))) z =
        (-(i : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := z) (n := -(i : ℤ))
    have hord_le : (-(i : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w ↦ iteratedDeriv i f w / f w) z := by
      rw [meromorphicOrderAt_congr hquot, meromorphicOrderAt_mul hzpow_m hAg.meromorphicAt,
        hzpow_ord]
      exact le_add_of_nonneg_right hAg.meromorphicOrderAt_nonneg
    by_cases htop : meromorphicOrderAt (fun w ↦ iteratedDeriv i f w / f w) z = ⊤
    · rw [poleMultiplicity_def, hmer_quot.meromorphicOn.divisor_apply (mem_univ z), htop]
      simp
    · rw [poleMultiplicity_def, hmer_quot.meromorphicOn.divisor_apply (mem_univ z)]
      have hle_int : -(i : ℤ) ≤
          (meromorphicOrderAt (fun w ↦ iteratedDeriv i f w / f w) z).untop₀ := by
        rw [← WithTop.coe_le_coe, WithTop.coe_untop₀_of_ne_top htop]
        exact hord_le
      omega

end PoleMultiplicityIteratedDeriv

/-! ### Section 2: Borel's Linear-Combination Theorem for Meromorphic Coefficients -/

section BorelMeromorphic

private lemma meromorphic_cexp_comp {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Meromorphic (fun z ↦ Complex.exp (g z)) :=
  fun z ↦ ((Complex.differentiable_exp.comp hg).analyticAt z).meromorphicAt

private lemma meromorphicOrderAt_cexp_comp {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ Complex.exp (g w)) z = 0 := by
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp (g w)) z :=
    (Complex.differentiable_exp.comp hg).analyticAt z
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)]
  rfl

private lemma not_codiscrete_zero_of_meromorphic_ne {f : ℂ → ℂ} (hf : Meromorphic f)
    (h : ¬ f =ᶠ[codiscrete ℂ] 0) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ htop ↦
    h (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

private lemma meromorphic_det {n : ℕ} {M : Fin n → Fin n → ℂ → ℂ}
    (hM : ∀ i j, Meromorphic (M i j)) :
    Meromorphic (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z)) := by
  have heq : (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z)) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z := by
    ext z; simp [Matrix.det_apply']
  rw [heq]
  exact Meromorphic.fun_sum fun σ _ ↦
    (Meromorphic.const _).mul (Meromorphic.fun_prod fun i _ ↦ hM (σ i) i)

private lemma hasOrderLE_congr_codiscrete {f g : ℂ → ℂ} {ρ : ℝ}
    (h : f =ᶠ[codiscrete ℂ] g) (hf : HasOrderLE f ρ) : HasOrderLE g ρ := fun σ' hσ' ↦
  (hf σ' hσ').congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦
    characteristic_congr_codiscrete h hr.ne') EventuallyEq.rfl

private lemma hasOrderLE_const {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ℂ) : HasOrderLE (fun _ : ℂ ↦ c) ρ :=
  (nevanlinnaOrder_le_ofReal_iff hρ).mp <| (nevanlinnaOrder_eq_zero_of_isBigO_log <| by
    rw [characteristic_const]
    exact (isBigO_const_one (F := ℝ) (log⁺ ‖c‖) atTop).trans
      isLittleO_const_log_atTop.isBigO).le.trans (by simp)

private lemma hasOrderLE_inv {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hm : Meromorphic f)
    (hord : HasOrderLE f ρ) : HasOrderLE f⁻¹ ρ :=
  (nevanlinnaOrder_le_ofReal_iff hρ).mp <| by
    rw [nevanlinnaOrder_inv hm]; exact (nevanlinnaOrder_le_ofReal_iff hρ).mpr hord

private lemma hasOrderLE_mul {f g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : Meromorphic f) (hg : Meromorphic g) (hfo : HasOrderLE f ρ) (hgo : HasOrderLE g ρ) :
    HasOrderLE (f * g) ρ :=
  (nevanlinnaOrder_le_ofReal_iff hρ).mp <| (nevanlinnaOrder_mul_le hf hg).trans <|
    max_le ((nevanlinnaOrder_le_ofReal_iff hρ).mpr hfo) ((nevanlinnaOrder_le_ofReal_iff hρ).mpr hgo)

private lemma hasOrderLE_neg {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hord : HasOrderLE f ρ) :
    HasOrderLE (-f) ρ :=
  (nevanlinnaOrder_le_ofReal_iff hρ).mp <| by
    rw [nevanlinnaOrder_neg]; exact (nevanlinnaOrder_le_ofReal_iff hρ).mpr hord

private lemma exists_logCounting_le_rpow {f : ℂ → ℂ} {ρ τ : ℝ} (hf : HasOrderLE f ρ)
    (hτ : ρ < τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r → logCounting f ⊤ r ≤ M * r ^ τ := by
  obtain ⟨M, hM, hMO⟩ := (hf τ hτ).exists_pos
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hMO.bound
  refine ⟨M, hM.le, max 1 R₀, le_max_left _ _, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 R₀).trans hr
  have hcr := hR₀ r ((le_max_right 1 R₀).trans hr)
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hr1) τ)] at hcr
  have hprox_nn : 0 ≤ proximity f ⊤ r := proximity_nonneg r
  change logCounting f ⊤ r ≤ M * r ^ τ
  exact (show logCounting f ⊤ r ≤ characteristic f ⊤ r from by
    change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r; linarith).trans hcr

private lemma characteristic_prod_top_le {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {r : ℝ}
    (hf : ∀ i ∈ s, Meromorphic (f i)) (hr : 1 ≤ r) :
    characteristic (fun z ↦ ∏ i ∈ s, f i z) ⊤ r ≤ ∑ i ∈ s, characteristic (f i) ⊤ r := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    change characteristic (fun _ ↦ (1 : ℂ)) ⊤ r ≤ 0
    simp [characteristic_const]
  | insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, f i z) = f a * fun z ↦ ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (characteristic_mul_top_le_add (hf a (Finset.mem_insert_self a s))
      (Meromorphic.fun_prod fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hr).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma characteristic_det_top_le {n : ℕ} (M : Fin n → Fin n → ℂ → ℂ)
    (hM : ∀ i j, Meromorphic (M i j)) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z)) ⊤ r ≤
      (n ! : ℝ) * (∑ i : Fin n, ∑ j : Fin n, characteristic (M i j) ⊤ r) + Real.log (n !) := by
  have heq : (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z)) =
      ∑ σ : Equiv.Perm (Fin n), fun z ↦
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z := by
    ext z; simp [Matrix.det_apply']
  rw [heq]
  have hsum := characteristic_sum_top_le (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z)
    (fun σ _ ↦ (Meromorphic.const _).mul (Meromorphic.fun_prod fun i _ ↦ hM (σ i) i)) hr
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n ! := by
    simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard] at hsum
  simp only [Finset.sum_apply] at hsum
  refine hsum.trans (add_le_add ?_ le_rfl)
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      characteristic (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z) ⊤ r ≤
        ∑ i : Fin n, ∑ j : Fin n, characteristic (M i j) ⊤ r := fun σ ↦ by
    have hsign_norm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    have hprod : Meromorphic (fun z ↦ ∏ i : Fin n, M (σ i) i z) :=
      Meromorphic.fun_prod fun i _ ↦ hM (σ i) i
    have hmul := characteristic_mul_top_le_add
      (Meromorphic.const ((Equiv.Perm.sign σ : ℤ) : ℂ)) hprod hr
    rw [characteristic_const, hsign_norm, posLog_one, zero_add] at hmul
    refine hmul.trans ((characteristic_prod_top_le Finset.univ (fun i ↦ M (σ i) i)
      (fun i _ ↦ hM (σ i) i) hr).trans ?_)
    calc ∑ i : Fin n, characteristic (M (σ i) i) ⊤ r
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, characteristic (M j i) ⊤ r :=
          Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (f := fun j ↦ characteristic (M j i) ⊤ r)
            (fun j _ ↦ characteristic_nonneg hr) (Finset.mem_univ (σ i))
      _ = ∑ i : Fin n, ∑ j : Fin n, characteristic (M i j) ⊤ r := Finset.sum_comm
  calc ∑ σ : Equiv.Perm (Fin n),
          characteristic (fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z) ⊤ r
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n, characteristic (M i j) ⊤ r :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (n ! : ℝ) * ∑ i : Fin n, ∑ j : Fin n, characteristic (M i j) ⊤ r := by
        simp [Finset.sum_const, nsmul_eq_mul, hcard]

private lemma codiscrete_mk_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, Meromorphic (F i)) :
    (TauCeti.meromorphicCodiscrete.mk (fun z ↦ ∑ i ∈ s, F i z)
      (Meromorphic.fun_sum fun i _ ↦ hF i).meromorphicOn :
        TauCeti.meromorphicCodiscrete ℂ Set.univ) =
    ∑ i ∈ s, TauCeti.meromorphicCodiscrete.mk (F i) (hF i).meromorphicOn := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact TauCeti.meromorphicCodiscrete.mk_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [← ih, ← TauCeti.meromorphicCodiscrete.mk_add]
    exact TauCeti.meromorphicCodiscrete.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

private lemma codiscrete_mk_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, Meromorphic (F i)) :
    (TauCeti.meromorphicCodiscrete.mk (fun z ↦ ∏ i ∈ s, F i z)
      (Meromorphic.fun_prod fun i _ ↦ hF i).meromorphicOn :
        TauCeti.meromorphicCodiscrete ℂ Set.univ) =
    ∏ i ∈ s, TauCeti.meromorphicCodiscrete.mk (F i) (hF i).meromorphicOn := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact TauCeti.meromorphicCodiscrete.mk_one
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [← ih, ← TauCeti.meromorphicCodiscrete.mk_mul]
    exact TauCeti.meromorphicCodiscrete.mk_eq_mk_iff.mpr (Eventually.of_forall fun _ ↦ rfl)

private lemma iteratedDeriv_derivation_mk {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (k : ℕ) :
    (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ :
        TauCeti.meromorphicCodiscrete ℂ Set.univ →
          TauCeti.meromorphicCodiscrete ℂ Set.univ)^[k]
        (TauCeti.meromorphicCodiscrete.mk f hf) =
      TauCeti.meromorphicCodiscrete.mk (iteratedDeriv k f)
        (meromorphic_iteratedDeriv (fun z ↦ hf z (mem_univ z)) k).meromorphicOn := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, TauCeti.meromorphicCodiscrete.derivation_mk]
    simp_rw [iteratedDeriv_succ]

private lemma iteratedDeriv_derivation_one (k : ℕ) :
    (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ :
        TauCeti.meromorphicCodiscrete ℂ Set.univ →
          TauCeti.meromorphicCodiscrete ℂ Set.univ)^[k] 1 =
      if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    have hzero : ∀ m : ℕ, (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ :
        TauCeti.meromorphicCodiscrete ℂ Set.univ →
          TauCeti.meromorphicCodiscrete ℂ Set.univ)^[m] 0 = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [hzero k]

private lemma codiscrete_det_wronskian_eq {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hm : ∀ j, Meromorphic (h j)) :
    let Φ : Fin n → TauCeti.meromorphicCodiscrete ℂ Set.univ :=
      fun j ↦ TauCeti.meromorphicCodiscrete.mk (h j) (hm j).meromorphicOn
    TauCeti.meromorphicCodiscrete.mk
      (fun z ↦ Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (h j) z))
      (meromorphic_det fun i j ↦ meromorphic_iteratedDeriv (hm j) i.val).meromorphicOn =
        (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ).wronskian Φ := by
  intro Φ
  rw [Derivation.wronskian_def]
  have hdet : ∀ (M : Fin n → Fin n → ℂ → ℂ) (hM : ∀ i j, Meromorphic (M i j)),
      (TauCeti.meromorphicCodiscrete.mk (fun z ↦ Matrix.det (Matrix.of fun i j ↦ M i j z))
        (meromorphic_det hM).meromorphicOn : TauCeti.meromorphicCodiscrete ℂ Set.univ) =
      Matrix.det (Matrix.of fun i j ↦
        (TauCeti.meromorphicCodiscrete.mk (M i j) (hM i j).meromorphicOn :
          TauCeti.meromorphicCodiscrete ℂ Set.univ)) := by
    intro M hM
    simp only [Matrix.det_apply', Matrix.of_apply]
    rw [codiscrete_mk_sum Finset.univ
      (fun σ z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i z)
      (fun σ ↦ (Meromorphic.const _).mul (Meromorphic.fun_prod fun i _ ↦ hM (σ i) i))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hconst : (TauCeti.meromorphicCodiscrete.mk
        (fun _ : ℂ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ))
        (analyticOnNhd_const (s := Set.univ)).meromorphicOn :
          TauCeti.meromorphicCodiscrete ℂ Set.univ) =
        ((Equiv.Perm.sign σ : ℤ) : TauCeti.meromorphicCodiscrete ℂ Set.univ) := by
      rw [TauCeti.meromorphicCodiscrete.mk_const, map_intCast]
    rw [← codiscrete_mk_prod Finset.univ (fun i ↦ M (σ i) i) (fun i ↦ hM (σ i) i), ← hconst,
      ← TauCeti.meromorphicCodiscrete.mk_mul]
    rfl
  rw [hdet (fun i j z ↦ iteratedDeriv i.val (h j) z)
    (fun i j ↦ meromorphic_iteratedDeriv (hm j) i.val)]
  apply congr_arg Matrix.det
  apply congr_arg Matrix.of
  funext i j
  exact (iteratedDeriv_derivation_mk (hm j).meromorphicOn i.val).symm

private lemma codiscrete_sum_iteratedDeriv_eq {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hm : ∀ j, Meromorphic (h j)) (hsum : (fun z ↦ ∑ j : Fin n, h j z) =ᶠ[codiscrete ℂ] 1)
    (i : Fin n) :
    (fun z ↦ ∑ j : Fin n, iteratedDeriv i.val (h j) z) =ᶠ[codiscrete ℂ]
      fun _ ↦ if i.val = 0 then (1 : ℂ) else 0 := by
  let Φ : Fin n → TauCeti.meromorphicCodiscrete ℂ Set.univ :=
    fun j ↦ TauCeti.meromorphicCodiscrete.mk (h j) (hm j).meromorphicOn
  let D := TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ
  have hΦ_sum : ∑ j : Fin n, Φ j = 1 := by
    rw [← codiscrete_mk_sum Finset.univ h hm, ← TauCeti.meromorphicCodiscrete.mk_one,
      TauCeti.meromorphicCodiscrete.mk_eq_mk_iff]
    exact hsum
  have hDi : (D : _ → _)^[i.val] (∑ j : Fin n, Φ j) = ∑ j : Fin n, (D : _ → _)^[i.val] (Φ j) := by
    simpa using (D.iterate_sum_smul i.val Finset.univ (fun _ ↦ (1 : ℂ)) Φ)
  have hmk_sum : TauCeti.meromorphicCodiscrete.mk
      (fun z ↦ ∑ j : Fin n, iteratedDeriv i.val (h j) z)
      (Meromorphic.fun_sum fun j _ ↦ meromorphic_iteratedDeriv (hm j) i.val).meromorphicOn =
      ∑ j : Fin n, (D : _ → _)^[i.val] (Φ j) := by
    rw [codiscrete_mk_sum Finset.univ (fun j ↦ iteratedDeriv i.val (h j))
      (fun j ↦ meromorphic_iteratedDeriv (hm j) i.val)]
    exact Finset.sum_congr rfl fun j _ ↦
      (iteratedDeriv_derivation_mk (hm j).meromorphicOn i.val).symm
  have hconst_mk : (if i.val = 0 then (1 : TauCeti.meromorphicCodiscrete ℂ Set.univ) else 0) =
      TauCeti.meromorphicCodiscrete.mk (fun _ : ℂ ↦ if i.val = 0 then (1 : ℂ) else 0)
        (analyticOnNhd_const (s := Set.univ)).meromorphicOn := by
    split_ifs
    · exact TauCeti.meromorphicCodiscrete.mk_one.symm
    · exact TauCeti.meromorphicCodiscrete.mk_zero.symm
  have hmk_eq : TauCeti.meromorphicCodiscrete.mk
      (fun z ↦ ∑ j : Fin n, iteratedDeriv i.val (h j) z)
      (Meromorphic.fun_sum fun j _ ↦ meromorphic_iteratedDeriv (hm j) i.val).meromorphicOn =
      TauCeti.meromorphicCodiscrete.mk (fun _ : ℂ ↦ if i.val = 0 then (1 : ℂ) else 0)
        (analyticOnNhd_const (s := Set.univ)).meromorphicOn := by
    rw [hmk_sum, ← hDi, hΦ_sum, iteratedDeriv_derivation_one i.val, hconst_mk]
  exact TauCeti.meromorphicCodiscrete.mk_eq_mk_iff.mp hmk_eq

private lemma real_log_posLog_absorb {A T r τ : ℝ} (hA : 1 ≤ A) (hT : 0 ≤ T) (hr1 : 1 ≤ r)
    (hτ : 0 < τ) :
    A * log⁺ T + A * Real.log r ≤
      (1 / 2 : ℝ) * T + (A * Real.log (2 * A) + A / τ) * r ^ τ := by
  have hK_pos : 0 < 2 * A := by linarith
  have hlog_abs : log⁺ T ≤ Real.log (2 * A) + T / (2 * A) := by
    rcases le_or_gt T 1 with hle | hgt
    · rw [(posLog_eq_zero_iff T).mpr (by rw [abs_of_nonneg hT]; exact hle)]
      exact add_nonneg (Real.log_nonneg (by linarith)) (div_nonneg hT hK_pos.le)
    · rw [posLog_eq_log (by rw [abs_of_nonneg hT]; exact hgt.le)]
      have hdiv_pos : 0 < T / (2 * A) := div_pos (zero_lt_one.trans hgt) hK_pos
      have hlog_sub := Real.log_le_sub_one_of_pos hdiv_pos
      have hsplit : Real.log T = Real.log (2 * A) + Real.log (T / (2 * A)) := by
        rw [← Real.log_mul hK_pos.ne' hdiv_pos.ne', mul_div_cancel₀ _ hK_pos.ne']
      linarith
  have hpos_absorb : A * log⁺ T ≤ A * Real.log (2 * A) + (1 / 2 : ℝ) * T :=
    (mul_le_mul_of_nonneg_left hlog_abs (by linarith)).trans_eq (by
      field_simp [show A ≠ 0 by linarith])
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hlog_r_le : Real.log r ≤ r ^ τ / τ := by
    have h1 := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hr_pos τ)
    rw [Real.log_rpow hr_pos τ] at h1
    rw [le_div_iff₀ hτ]
    linarith
  have hrτ_ge1 : 1 ≤ r ^ τ := one_le_rpow hr1 hτ.le
  have hc1 : A * Real.log (2 * A) ≤ A * Real.log (2 * A) * r ^ τ :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hrτ_ge1
  have hlog_mul : A * Real.log r ≤ (A / τ) * r ^ τ :=
    (mul_le_mul_of_nonneg_left hlog_r_le (by linarith)).trans_eq (by ring)
  linarith

private lemma borel_order_of_wronskian_matrix {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ}
    (hn : 0 < n) {a₀ : ℂ → ℂ} {a g : Fin n → ℂ → ℂ}
    (ha₀m : Meromorphic a₀) (ha₀_ord : HasOrderLE a₀ ρ) (ha₀_ne : ¬ a₀ =ᶠ[codiscrete ℂ] 0)
    (ham : ∀ j, Meromorphic (a j)) (ha_ord : ∀ j, HasOrderLE (a j) ρ)
    (ha_ne : ∀ j, ¬ a j =ᶠ[codiscrete ℂ] 0) (hg : ∀ j, Differentiable ℂ (g j))
    (heq : (fun z ↦ ∑ j : Fin n, a j z * Complex.exp (g j z)) =ᶠ[codiscrete ℂ] a₀)
    (hlin : LinearIndependent ℂ fun j : Fin n ↦
      TauCeti.meromorphicCodiscrete.mk (U := Set.univ)
        (fun z ↦ (a j z / a₀ z) * Complex.exp (g j z))
        (((ham j).fun_div ha₀m).mul (meromorphic_cexp_comp (hg j))).meromorphicOn) :
    ∀ k : Fin n, HasOrderLE (fun z ↦ (a k z / a₀ z) * Complex.exp (g k z)) ρ := by
  let h : Fin n → ℂ → ℂ := fun j z ↦ (a j z / a₀ z) * Complex.exp (g j z)
  have hm : ∀ j, Meromorphic (h j) := fun j ↦
    ((ham j).fun_div ha₀m).mul (meromorphic_cexp_comp (hg j))
  have hne : ∀ j, ¬ h j =ᶠ[codiscrete ℂ] 0 := fun j h0 ↦ by
    refine (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (h0.and ((not_codiscrete_zero_of_meromorphic_ne ha₀m ha₀_ne).and
        (not_codiscrete_zero_of_meromorphic_ne (ham j) (ha_ne j)))) (0 : ℂ))).elim
      fun z ⟨hz, hza0, hzaj⟩ ↦
        (mul_ne_zero (div_ne_zero hzaj hza0) (Complex.exp_ne_zero _)) hz
  have hsum : (fun z ↦ ∑ j : Fin n, h j z) =ᶠ[codiscrete ℂ] 1 := by
    filter_upwards [heq, not_codiscrete_zero_of_meromorphic_ne ha₀m ha₀_ne] with z hzeq hza0
    simp only [h, Pi.one_apply, div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq hza0]
    exact hzeq
  let B : Fin n → Fin n → ℂ → ℂ := fun i j z ↦ iteratedDeriv i.val (h j) z / h j z
  have hBm : ∀ i j, Meromorphic (B i j) := fun i j ↦
    (meromorphic_iteratedDeriv (hm j) i.val).fun_div (hm j)
  let detB : ℂ → ℂ := fun z ↦ Matrix.det (Matrix.of fun i j ↦ B i j z)
  have hdetB_m : Meromorphic detB := meromorphic_det hBm
  have hall_ne : ∀ᶠ z in codiscrete ℂ, ∀ j : Fin n, h j z ≠ 0 :=
    Filter.eventually_all.mpr fun j ↦ not_codiscrete_zero_of_meromorphic_ne (hm j) (hne j)
  have hdetB_ne : ¬ detB =ᶠ[codiscrete ℂ] 0 := by
    intro h0
    let Φ : Fin n → TauCeti.meromorphicCodiscrete ℂ Set.univ :=
      fun j ↦ TauCeti.meromorphicCodiscrete.mk (h j) (hm j).meromorphicOn
    have hwr_ne : (TauCeti.meromorphicCodiscrete.derivation (𝕜 := ℂ) isOpen_univ).wronskian Φ ≠ 0 :=
      (TauCeti.meromorphicCodiscrete.wronskian_derivation_ne_zero_iff isOpen_univ
        isConnected_univ Φ).mpr hlin
    apply hwr_ne
    rw [← codiscrete_det_wronskian_eq h hm, ← TauCeti.meromorphicCodiscrete.mk_zero,
      TauCeti.meromorphicCodiscrete.mk_eq_mk_iff]
    filter_upwards [h0, hall_ne] with z hz hzne
    simp only [Pi.zero_apply] at hz ⊢
    have hmul : (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (h j) z) =
        Matrix.of fun i j ↦ h j z * (Matrix.of fun i j ↦ B i j z) i j := by
      ext i j; simp [B, mul_div_cancel₀ _ (hzne j)]
    have hdet := Matrix.det_mul_row (fun j ↦ h j z) (Matrix.of fun i j ↦ B i j z)
    rw [hmul, hdet]
    change (∏ j, h j z) * detB z = 0
    rw [hz, mul_zero]
  let i₀ : Fin n := ⟨0, hn⟩
  let Bk : Fin n → Fin n → Fin n → ℂ → ℂ := fun k i j z ↦
    if j = k then (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) i else B i j z
  have hBkm : ∀ k i j, Meromorphic (Bk k i j) := fun k i j ↦ by
    dsimp only [Bk]; split_ifs
    · exact Meromorphic.const _
    · exact hBm i j
  let detBk : Fin n → ℂ → ℂ := fun k z ↦ Matrix.det (Matrix.of fun i j ↦ Bk k i j z)
  have hdetBk_m : ∀ k, Meromorphic (detBk k) := fun k ↦ meromorphic_det (hBkm k)
  have hhk_cramer : ∀ k : Fin n, h k =ᶠ[codiscrete ℂ] fun z ↦ detBk k z / detB z := by
    intro k
    have hall_sum : ∀ᶠ z in codiscrete ℂ, ∀ i : Fin n,
        (∑ j : Fin n, iteratedDeriv i.val (h j) z) = if i.val = 0 then (1 : ℂ) else 0 :=
      Filter.eventually_all.mpr fun i ↦ codiscrete_sum_iteratedDeriv_eq h hm hsum i
    filter_upwards [hall_ne, hall_sum, not_codiscrete_zero_of_meromorphic_ne hdetB_m hdetB_ne]
      with z hzne hzsum hzdet
    have hmulvec : (Matrix.of fun i j : Fin n ↦ B i j z) *ᵥ (fun j ↦ h j z) =
        Pi.single i₀ (1 : ℂ) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B]
      rw [Finset.sum_congr rfl fun j _ ↦ div_mul_cancel₀ _ (hzne j), hzsum i]
      by_cases hi : i = i₀
      · subst hi; simp [i₀]
      · have hi0 : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        simp [hi, hi0]
    have hdet_mul := congr_arg (fun v ↦ ((Matrix.of fun i j ↦ B i j z).cramer v) k) hmulvec
    have hupd_eq : (Matrix.of fun i j : Fin n ↦ B i j z).updateCol k (Pi.single i₀ (1 : ℂ)) =
        Matrix.of fun i j ↦ Bk k i j z := by
      ext i j; simp only [Matrix.updateCol_apply, Matrix.of_apply, Bk]
    have hcr_self : ((Matrix.of fun i j ↦ B i j z).cramer
        ((Matrix.of fun i j ↦ B i j z) *ᵥ (fun j ↦ h j z))) k = detB z * h k z := by
      rw [Matrix.cramer_apply]
      have hupd : (Matrix.of fun i j ↦ B i j z).updateCol k
          ((Matrix.of fun i j ↦ B i j z) *ᵥ (fun j ↦ h j z)) =
          (Matrix.of fun i j ↦ B i j z).updateCol k
            (fun i ↦ ∑ j : Fin n, h j z • (Matrix.of fun i j ↦ B i j z) i j) := by
        ext i j; by_cases hjk : j = k
        · subst hjk
          simp only [Matrix.updateCol_self, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
        · simp [Matrix.updateCol_ne hjk]
      rw [hupd, Matrix.det_updateCol_sum]
      simp [detB, mul_comm]
    rw [hcr_self, Matrix.cramer_apply, hupd_eq] at hdet_mul
    rw [mul_comm] at hdet_mul
    exact (eq_div_iff hzdet).mpr hdet_mul
  have hB_N_bound : ∀ (i j : Fin n) {r : ℝ}, 1 ≤ r →
      logCounting (B i j) ⊤ r ≤ (i.val : ℝ) * (logCounting (a j) ⊤ r +
        logCounting (a j)⁻¹ ⊤ r + logCounting a₀ ⊤ r + logCounting a₀⁻¹ ⊤ r) := by
    intro i j r hr1
    have hdiv_le : (divisor (B i j) univ)⁻ ≤ i.val •
        ((divisor (a j) univ)⁻ + (divisor (a j) univ)⁺ +
          (divisor a₀ univ)⁻ + (divisor a₀ univ)⁺) := by
      intro z
      rw [Function.locallyFinsuppWithin.coe_nsmul, Function.locallyFinsuppWithin.coe_add,
        Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_add]
      simp only [Pi.smul_apply, Pi.add_apply]
      have hpm := poleMultiplicity_iteratedDeriv_div_le (hm j) (hne j) i.val z
      have hpm_cast : ((divisor (B i j) univ)⁻ z) = (poleMultiplicity (B i j) z : ℤ) := by
        rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]
        omega
      rw [hpm_cast]
      by_cases hord0 : meromorphicOrderAt (h j) z = 0
      · simp only [hord0, reduceIte] at hpm
        have hpm0 : (poleMultiplicity (B i j) z : ℤ) ≤ 0 := by
          change poleMultiplicity (B i j) z ≤ 0 at hpm; exact_mod_cast hpm
        have hsum_nn : 0 ≤ (divisor (a j) univ)⁻ z + (divisor (a j) univ)⁺ z +
            (divisor a₀ univ)⁻ z + (divisor a₀ univ)⁺ z := by
          rw [Function.locallyFinsuppWithin.negPart_apply,
            Function.locallyFinsuppWithin.posPart_apply,
            Function.locallyFinsuppWithin.negPart_apply,
            Function.locallyFinsuppWithin.posPart_apply]
          exact add_nonneg (add_nonneg (add_nonneg (negPart_nonneg _) (posPart_nonneg _))
            (negPart_nonneg _)) (posPart_nonneg _)
        exact hpm0.trans (smul_nonneg (Nat.zero_le _) hsum_nn)
      · simp only [hord0, reduceIte] at hpm
        have hdiv_ne0 : meromorphicOrderAt (fun w ↦ a j w / a₀ w) z ≠ 0 := by
          have hh : h j = (fun w ↦ a j w / a₀ w) * fun w ↦ Complex.exp (g j w) := rfl
          have hmul_ord : meromorphicOrderAt (h j) z =
              meromorphicOrderAt (fun w ↦ a j w / a₀ w) z := by
            rw [hh, meromorphicOrderAt_mul (((ham j).fun_div ha₀m) z)
              ((meromorphic_cexp_comp (hg j)) z), meromorphicOrderAt_cexp_comp (hg j) z, add_zero]
          rwa [← hmul_ord]
        have ha_ne_top : meromorphicOrderAt (a j) z ≠ ⊤ := fun ht ↦
          ha_ne j ((ham j).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, ht⟩)
        have ha0_ne_top : meromorphicOrderAt a₀ z ≠ ⊤ := fun ht ↦
          ha₀_ne (ha₀m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, ht⟩)
        have hsub_ord : meromorphicOrderAt (fun w ↦ a j w / a₀ w) z =
            meromorphicOrderAt (a j) z - meromorphicOrderAt a₀ z :=
          meromorphicOrderAt_div (ham j z) (ha₀m z)
        have hone_le : 1 ≤ (divisor (a j) univ)⁻ z + (divisor (a j) univ)⁺ z +
            (divisor a₀ univ)⁻ z + (divisor a₀ univ)⁺ z := by
          lift meromorphicOrderAt (a j) z to ℤ using ha_ne_top with m₁ hm₁
          lift meromorphicOrderAt a₀ z to ℤ using ha0_ne_top with m₂ hm₂
          rw [Function.locallyFinsuppWithin.negPart_apply,
            Function.locallyFinsuppWithin.posPart_apply,
            Function.locallyFinsuppWithin.negPart_apply,
            Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply (ham j).meromorphicOn (mem_univ z),
            divisor_apply ha₀m.meromorphicOn (mem_univ z), ← hm₁, ← hm₂]
          simp only [WithTop.untop₀_coe, negPart_def, posPart_def]
          have hne_m : m₁ - m₂ ≠ 0 := fun heq0 ↦ hdiv_ne0 <| by
            have hm_eq : m₁ = m₂ := sub_eq_zero.mp heq0
            rw [hsub_ord, hm_eq]
            exact LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_iff_ne_top.mpr
              (hm₂ ▸ WithTop.coe_ne_top)
          omega
        rw [nsmul_eq_mul]
        exact (Int.ofNat_le.mpr hpm).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hone_le)
    have hpos_inv : ∀ f : ℂ → ℂ, (divisor f univ)⁺ = (divisor f⁻¹ univ)⁻ := fun f ↦ by
      ext z; rw [divisor_inv, Function.locallyFinsuppWithin.posPart_apply,
        Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_neg,
        Pi.neg_apply, negPart_neg]
    have hlc_le := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    rw [map_nsmul, map_add, map_add, map_add, hpos_inv (a j), hpos_inv a₀] at hlc_le
    simpa only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, logCounting_top] using hlc_le
  have hB_prox_raw : ∀ i j : Fin n, ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ 2 ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity (B i j) ⊤ r ≤ C * (log⁺ (characteristic (h j) ⊤ r) + Real.log r + 1) := by
    intro i j
    obtain ⟨E, hEm, hE2, -, C, hC, hEC⟩ :=
      exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le (hm j) i.val
    exact ⟨E, hEm, hE2, C, hC, fun r hr1 hnE ↦ (hEC hr1 hnE).1⟩
  choose E_ij _ hE2_ij C_ij hC1_ij hprox_ij using hB_prox_raw
  let E_all : Set ℝ := ⋃ p : Fin n × Fin n, E_ij p.1 p.2
  have hE_vol : volume E_all ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
    calc volume E_all ≤ ∑' p : Fin n × Fin n, volume (E_ij p.1 p.2) :=
          measure_iUnion_le (fun p : Fin n × Fin n ↦ E_ij p.1 p.2)
      _ = ∑ p : Fin n × Fin n, volume (E_ij p.1 p.2) := tsum_fintype _
      _ ≤ ∑ _p : Fin n × Fin n, (2 : ℝ≥0∞) := Finset.sum_le_sum fun p _ ↦ hE2_ij p.1 p.2
      _ = ((n * n * 2 : ℕ) : ℝ≥0∞) := by
          simp [Finset.sum_const, mul_assoc]
      _ = ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
          rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
  let C_max : ℝ := 1 + ∑ p : Fin n × Fin n, C_ij p.1 p.2
  have hCmax_ge1 : 1 ≤ C_max := by
    have hsum_nn : 0 ≤ ∑ p : Fin n × Fin n, C_ij p.1 p.2 :=
      Finset.sum_nonneg fun p _ ↦ zero_le_one.trans (hC1_ij p.1 p.2)
    linarith
  have hCij_le : ∀ i j, C_ij i j ≤ C_max := fun i j ↦ by
    have h1 := Finset.single_le_sum
      (fun p (_ : p ∈ Finset.univ) ↦ zero_le_one.trans (hC1_ij p.1 p.2))
      (Finset.mem_univ (i, j))
    linarith
  intro k
  rw [hasOrderLE_iff]
  intro τ hτ
  have hτ_pos : 0 < τ := hρ.trans_lt hτ
  let T : ℝ → ℝ := fun r ↦ ∑ j : Fin n, characteristic (h j) ⊤ r
  have hlogC_B_rpow : ∀ i j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ r : ℝ, R₀ ≤ r → logCounting (B i j) ⊤ r ≤ M * r ^ τ := fun i j ↦ by
    obtain ⟨M₁, hM₁, R₁, hR₁, hb₁⟩ := exists_logCounting_le_rpow (ha_ord j) hτ
    obtain ⟨M₂, hM₂, R₂, hR₂, hb₂⟩ :=
      exists_logCounting_le_rpow (hasOrderLE_inv hρ (ham j) (ha_ord j)) hτ
    obtain ⟨M₃, hM₃, R₃, hR₃, hb₃⟩ := exists_logCounting_le_rpow ha₀_ord hτ
    obtain ⟨M₄, hM₄, R₄, hR₄, hb₄⟩ :=
      exists_logCounting_le_rpow (hasOrderLE_inv hρ ha₀m ha₀_ord) hτ
    refine ⟨(i.val : ℝ) * (M₁ + M₂ + M₃ + M₄), by positivity,
      max (max R₁ R₂) (max R₃ R₄), (hR₁.trans (le_max_left _ _)).trans (le_max_left _ _),
      fun r hr ↦ ?_⟩
    have hr₁ : R₁ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
    have hr₂ : R₂ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
    have hr₃ : R₃ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hr₄ : R₄ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    refine (hB_N_bound i j (hR₁.trans hr₁)).trans ?_
    calc (i.val : ℝ) * (logCounting (a j) ⊤ r + logCounting (a j)⁻¹ ⊤ r +
          logCounting a₀ ⊤ r + logCounting a₀⁻¹ ⊤ r)
      _ ≤ (i.val : ℝ) * (M₁ * r ^ τ + M₂ * r ^ τ + (M₃ * r ^ τ + M₄ * r ^ τ)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [hb₁ r hr₁, hb₂ r hr₂, hb₃ r hr₃, hb₄ r hr₄]) (Nat.cast_nonneg _)
      _ = (i.val : ℝ) * (M₁ + M₂ + M₃ + M₄) * r ^ τ := by ring
  choose M_ij hM_ij R_ij hR_ij hbN_ij using hlogC_B_rpow
  let R_N : ℝ := 1 + ∑ p : Fin n × Fin n, R_ij p.1 p.2
  have hRN_ge1 : 1 ≤ R_N := by
    have hnn : 0 ≤ ∑ p : Fin n × Fin n, R_ij p.1 p.2 :=
      Finset.sum_nonneg fun p _ ↦ zero_le_one.trans (hR_ij p.1 p.2)
    linarith
  have hRij_le : ∀ i j, R_ij i j ≤ R_N := fun i j ↦ by
    have h1 := Finset.single_le_sum
      (fun p (_ : p ∈ Finset.univ) ↦ zero_le_one.trans (hR_ij p.1 p.2))
      (Finset.mem_univ (i, j))
    linarith
  let M_N : ℝ := ∑ p : Fin n × Fin n, M_ij p.1 p.2
  have hMN_nn : 0 ≤ M_N := Finset.sum_nonneg fun p _ ↦ hM_ij p.1 p.2
  let K_B : ℝ := max |Real.log ‖detB 0‖| |Real.log ‖meromorphicTrailingCoeffAt detB 0‖|
  have hKB_nn : 0 ≤ K_B := le_max_of_le_left (abs_nonneg _)
  have hchar_hk_le : ∀ (m : Fin n) {r : ℝ}, 1 ≤ r →
      characteristic (h m) ⊤ r ≤
        2 * (n ! : ℝ) * (∑ i : Fin n, ∑ j : Fin n, characteristic (B i j) ⊤ r) +
          2 * Real.log (n !) + K_B := by
    intro m r hr1
    have hcongr := characteristic_congr_codiscrete (a := ⊤) (hhk_cramer m)
      (zero_lt_one.trans_le hr1).ne'
    have hmul := characteristic_mul_top_le_add (hdetBk_m m) hdetB_m.inv hr1
    have hinv_le : characteristic detB⁻¹ ⊤ r ≤ characteristic detB ⊤ r + K_B := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hdetB_m (R := r))).1]
    have hBk_le : characteristic (detBk m) ⊤ r ≤
        (n ! : ℝ) * (∑ i : Fin n, ∑ j : Fin n, characteristic (B i j) ⊤ r) + Real.log (n !) := by
      refine (characteristic_det_top_le (Bk m) (hBkm m) hr1).trans ?_
      refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)) le_rfl
      dsimp only [Bk]; split_ifs
      · have h01 : characteristic (fun _ : ℂ ↦ (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) i) ⊤ r = 0 := by
          rw [characteristic_const]; by_cases hi : i = i₀ <;> simp [hi]
        rw [h01]; exact characteristic_nonneg hr1
      · exact le_rfl
    have hB_le := characteristic_det_top_le B hBm hr1
    have hprod_eq : (fun z ↦ detBk m z / detB z) = detBk m * detB⁻¹ := by
      ext z; simp [div_eq_mul_inv]
    rw [hcongr, hprod_eq]; linarith
  let A₀ : ℝ := (n : ℝ) * (2 * (n ! : ℝ)) * ((n : ℝ) ^ 2 * C_max)
  let A₁ : ℝ := A₀ + 1
  have hA1_ge1 : 1 ≤ A₁ := le_add_of_nonneg_left (by
    have hCmax_nn : 0 ≤ C_max := zero_le_one.trans hCmax_ge1; positivity)
  let A₂ : ℝ := (n : ℝ) * (2 * Real.log (n !) + K_B) + A₀
  have hA2_nn : 0 ≤ A₂ := by
    have hlog_nn : 0 ≤ Real.log (n !) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    have hCmax_nn : 0 ≤ C_max := zero_le_one.trans hCmax_ge1
    positivity
  let A₃ : ℝ := (n : ℝ) * (2 * (n ! : ℝ)) * M_N
  let M_out : ℝ := 2 * (A₁ * Real.log (2 * A₁) + A₁ / τ + A₂ + A₃)
  have hMout_nn : 0 ≤ M_out := by
    have hlog2A1 : 0 ≤ Real.log (2 * A₁) := Real.log_nonneg (by linarith)
    positivity
  have hT_outside : ∀ r : ℝ, R_N ≤ r → r ∉ E_all → T r ≤ M_out * r ^ τ := by
    intro r hr hnE
    have hr1 : 1 ≤ r := hRN_ge1.trans hr
    have hT_nn : 0 ≤ T r := Finset.sum_nonneg fun j _ ↦ characteristic_nonneg hr1
    have hprox_sum : ∑ i : Fin n, ∑ j : Fin n, proximity (B i j) ⊤ r ≤
        (n : ℝ) ^ 2 * C_max * (log⁺ (T r) + Real.log r + 1) := by
      have hterm : ∀ i j : Fin n, proximity (B i j) ⊤ r ≤ C_max * (log⁺ (T r) + Real.log r + 1) :=
        fun i j ↦ by
          have hp1 := hprox_ij i j hr1 (fun hmem ↦ hnE (Set.mem_iUnion.mpr ⟨(i, j), hmem⟩))
          have hch_le : characteristic (h j) ⊤ r ≤ T r :=
            Finset.single_le_sum (fun m _ ↦ characteristic_nonneg hr1) (Finset.mem_univ j)
          have hpos_le : log⁺ (characteristic (h j) ⊤ r) ≤ log⁺ (T r) :=
            posLog_le_posLog (by linarith [characteristic_nonneg (f := h j) (a := ⊤) hr1]) hch_le
          have hlr_nn : 0 ≤ log⁺ (characteristic (h j) ⊤ r) + Real.log r + 1 := by
            linarith [posLog_nonneg (x := characteristic (h j) ⊤ r), Real.log_nonneg hr1]
          exact hp1.trans (mul_le_mul (hCij_le i j) (by linarith) hlr_nn
            (zero_le_one.trans hCmax_ge1))
      calc ∑ i : Fin n, ∑ j : Fin n, proximity (B i j) ⊤ r
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, C_max * (log⁺ (T r) + Real.log r + 1) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (n : ℝ) ^ 2 * C_max * (log⁺ (T r) + Real.log r + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_N : ∑ i : Fin n, ∑ j : Fin n, logCounting (B i j) ⊤ r ≤ M_N * r ^ τ := by
      calc ∑ i : Fin n, ∑ j : Fin n, logCounting (B i j) ⊤ r
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, M_ij i j * r ^ τ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              hbN_ij i j r ((hRij_le i j).trans hr)
        _ = M_N * r ^ τ := by
            dsimp only [M_N]; simp_rw [← Finset.sum_mul, Fintype.sum_prod_type]
    have hchar_sum : ∑ i : Fin n, ∑ j : Fin n, characteristic (B i j) ⊤ r ≤
        (n : ℝ) ^ 2 * C_max * (log⁺ (T r) + Real.log r + 1) + M_N * r ^ τ := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, characteristic (B i j) ⊤ r =
          (∑ i : Fin n, ∑ j : Fin n, proximity (B i j) ⊤ r) +
            ∑ i : Fin n, ∑ j : Fin n, logCounting (B i j) ⊤ r := by
        simp only [characteristic, Pi.add_apply, Finset.sum_add_distrib]
      rw [hsplit]; exact add_le_add hprox_sum hsum_N
    have hT_le_A : T r ≤ A₁ * log⁺ (T r) + A₁ * Real.log r + A₂ + A₃ * r ^ τ := by
      have hT_sum : T r ≤ (n : ℝ) * (2 * (n ! : ℝ) *
          (∑ i : Fin n, ∑ j : Fin n, characteristic (B i j) ⊤ r) + 2 * Real.log (n !) + K_B) :=
        (Finset.sum_le_sum fun m _ ↦ hchar_hk_le m hr1).trans_eq (by
          simp [Finset.sum_const, nsmul_eq_mul]; ring)
      have hT_1 : T r ≤ (n : ℝ) * (2 * (n ! : ℝ) *
          ((n : ℝ) ^ 2 * C_max * (log⁺ (T r) + Real.log r + 1) + M_N * r ^ τ) +
          2 * Real.log (n !) + K_B) :=
        hT_sum.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hchar_sum (by positivity)) le_rfl) le_rfl)
          (Nat.cast_nonneg n))
      have hpos_nn : 0 ≤ log⁺ (T r) := posLog_nonneg
      have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
      have h1 : (n : ℝ) * (2 * (n ! : ℝ) *
          ((n : ℝ) ^ 2 * C_max * (log⁺ (T r) + Real.log r + 1) + M_N * r ^ τ) +
          2 * Real.log (n !) + K_B) =
          A₀ * log⁺ (T r) + A₀ * Real.log r + A₂ + A₃ * r ^ τ := by
        dsimp only [A₀, A₂, A₃]; ring
      linarith [hT_1, h1, show A₀ ≤ A₁ by dsimp only [A₁]; linarith]
    have habs := real_log_posLog_absorb hA1_ge1 hT_nn hr1 hτ_pos
    have hrτ_ge1 : 1 ≤ r ^ τ := one_le_rpow hr1 hτ_pos.le
    have hA2_r : A₂ ≤ A₂ * r ^ τ := le_mul_of_one_le_right hA2_nn hrτ_ge1
    dsimp only [M_out]
    linarith
  let W : ℝ := 2 * (n : ℝ) ^ 2 + 1
  let M_fin : ℝ := M_out * (1 + W) ^ τ
  refine IsBigO.of_bound M_fin ?_
  filter_upwards [eventually_ge_atTop R_N] with r hr
  have hr1 : 1 ≤ r := hRN_ge1.trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hex_R : ∃ R ∈ Icc r (r + W), R ∉ E_all := by
    by_contra hsub
    push Not at hsub
    have hvol_Icc : volume (Icc r (r + W)) = ENNReal.ofReal W := by
      rw [Real.volume_Icc]; congr 1; ring
    have hle : ENNReal.ofReal W ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2) :=
      hvol_Icc.symm.trans_le ((measure_mono hsub).trans hE_vol)
    have hreal : W ≤ 2 * (n : ℝ) ^ 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    dsimp only [W] at hreal; linarith
  obtain ⟨R, ⟨hrR, hRW⟩, hnER⟩ := hex_R
  have hR_pos : 0 < R := hr_pos.trans_le hrR
  have hR_le : R ≤ (1 + W) * r := by nlinarith
  have hRpow_le : R ^ τ ≤ (1 + W) ^ τ * r ^ τ :=
    (rpow_le_rpow hR_pos.le hR_le hτ_pos.le).trans_eq (mul_rpow (by linarith) hr_pos.le)
  have hchar_le : characteristic (h k) ⊤ r ≤ M_fin * r ^ τ := by
    calc characteristic (h k) ⊤ r ≤ characteristic (h k) ⊤ R :=
          characteristic_monotoneOn (hm k) hr_pos hR_pos hrR
      _ ≤ T R := Finset.single_le_sum (fun m _ ↦ characteristic_nonneg (hr1.trans hrR))
          (Finset.mem_univ k)
      _ ≤ M_out * R ^ τ := hT_outside R (hr.trans hrR) hnER
      _ ≤ M_out * ((1 + W) ^ τ * r ^ τ) := mul_le_mul_of_nonneg_left hRpow_le hMout_nn
      _ = M_fin * r ^ τ := by dsimp only [M_fin]; ring
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
    Real.norm_of_nonneg (rpow_nonneg hr_pos.le τ)]
  exact hchar_le

/-- **Borel's exponential-combination theorem (meromorphic form):** if `a₀, a₁, …, aₙ` are
meromorphic on `ℂ` of Nevanlinna order at most `ρ ≥ 0`, `g₁, …, gₙ` are entire functions neither of
which (nor any difference `gⱼ - gₖ` for `j ≠ k`) is a polynomial of degree `≤ ρ`, and
`∑ j, a j z * exp (g j z) = a₀ z` codiscretely on `ℂ`, then `a₀ =ᶠ[codiscrete ℂ] 0` and
`a j =ᶠ[codiscrete ℂ] 0` for every `j`. -/
theorem borel_linear_combination_eq_zero_of_meromorphic {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ {n : ℕ} {a₀ : ℂ → ℂ} {a g : Fin n → ℂ → ℂ},
      Meromorphic a₀ → HasOrderLE a₀ ρ →
      (∀ j, Meromorphic (a j)) → (∀ j, HasOrderLE (a j) ρ) →
      (∀ j, Differentiable ℂ (g j)) →
      (∀ j, (¬ ∃ P : ℂ[X], g j = P.eval) ∨ ∃ P : ℂ[X], ρ < (P.natDegree : ℝ) ∧ g j = P.eval) →
      (∀ j k, j ≠ k → (¬ ∃ P : ℂ[X], g j - g k = P.eval) ∨
        ∃ P : ℂ[X], ρ < (P.natDegree : ℝ) ∧ g j - g k = P.eval) →
      ((fun z ↦ ∑ j : Fin n, a j z * Complex.exp (g j z)) =ᶠ[codiscrete ℂ] a₀) →
      a₀ =ᶠ[codiscrete ℂ] 0 ∧ ∀ j, a j =ᶠ[codiscrete ℂ] 0 := by
  intro n
  induction n with
  | zero =>
    intro a₀ a g _ _ _ _ _ _ _ heq
    refine ⟨?_, fun j ↦ Fin.elim0 j⟩
    filter_upwards [heq] with z hz
    simpa using hz.symm
  | succ n ih =>
    intro a₀ a g ha₀m ha₀_ord ham ha_ord hg hg_growth hg_diff heq
    by_cases ha₀_zero : a₀ =ᶠ[codiscrete ℂ] 0
    · refine ⟨ha₀_zero, ?_⟩
      cases n with
      | zero =>
        intro j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        filter_upwards [heq, ha₀_zero] with z hz h0
        rw [Fin.sum_univ_one] at hz
        exact (mul_eq_zero.mp (hz.trans h0)).resolve_right (Complex.exp_ne_zero _)
      | succ m =>
        let a'₀ : ℂ → ℂ := -a (Fin.last (m + 1))
        let a' : Fin (m + 1) → ℂ → ℂ := fun j ↦ a j.castSucc
        let g' : Fin (m + 1) → ℂ → ℂ := fun j ↦ g j.castSucc - g (Fin.last (m + 1))
        have hg'_diff : ∀ j k, j ≠ k → (¬ ∃ P : ℂ[X], g' j - g' k = P.eval) ∨
            ∃ P : ℂ[X], ρ < (P.natDegree : ℝ) ∧ g' j - g' k = P.eval := fun j k hjk ↦ by
          have hsub : g' j - g' k = g j.castSucc - g k.castSucc := by
            dsimp only [g']; ext z; simp [sub_sub_sub_cancel_right]
          rw [hsub]
          exact hg_diff j.castSucc k.castSucc (fun h ↦ hjk (Fin.castSucc_injective (m + 1) h))
        have heq' : (fun z ↦ ∑ j : Fin (m + 1), a' j z * Complex.exp (g' j z)) =ᶠ[codiscrete ℂ]
            a'₀ := by
          filter_upwards [heq, ha₀_zero] with z hz h0
          simp only [Pi.zero_apply] at h0
          rw [h0, Fin.sum_univ_castSucc] at hz
          have hmul := congr_arg (· * Complex.exp (-g (Fin.last (m + 1)) z)) hz
          have hterm : ∀ j : Fin (m + 1),
              a j.castSucc z * Complex.exp (g j.castSucc z) *
                Complex.exp (-g (Fin.last (m + 1)) z) = a' j z * Complex.exp (g' j z) :=
            fun j ↦ by
              change a j.castSucc z * Complex.exp (g j.castSucc z) *
                  Complex.exp (-g (Fin.last (m + 1)) z) =
                a j.castSucc z * Complex.exp (g j.castSucc z - g (Fin.last (m + 1)) z)
              rw [mul_assoc, ← Complex.exp_add, ← sub_eq_add_neg]
          have hlast_term : a (Fin.last (m + 1)) z * Complex.exp (g (Fin.last (m + 1)) z) *
              Complex.exp (-g (Fin.last (m + 1)) z) = a (Fin.last (m + 1)) z := by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          rw [add_mul, Finset.sum_mul, hlast_term] at hmul
          simp_rw [hterm] at hmul
          rw [zero_mul, add_eq_zero_iff_eq_neg] at hmul
          exact hmul
        obtain ⟨hlast0, hcast0⟩ := ih (ham (Fin.last (m + 1))).neg
          (hasOrderLE_neg hρ (ha_ord (Fin.last (m + 1)))) (fun j ↦ ham j.castSucc)
          (fun j ↦ ha_ord j.castSucc) (fun j ↦ (hg j.castSucc).sub (hg (Fin.last (m + 1))))
          (fun j ↦ hg_diff j.castSucc (Fin.last (m + 1)) (Fin.castSucc_ne_last j)) hg'_diff heq'
        intro j
        refine Fin.lastCases ?_ hcast0 j
        filter_upwards [hlast0] with z hz
        simpa [a'₀] using neg_eq_zero.mp hz
    · by_cases hzero_j : ∃ k : Fin (n + 1), a k =ᶠ[codiscrete ℂ] 0
      · obtain ⟨k, hk⟩ := hzero_j
        have heq' : (fun z ↦ ∑ j : Fin n, a (k.succAbove j) z * Complex.exp (g (k.succAbove j) z))
            =ᶠ[codiscrete ℂ] a₀ := by
          filter_upwards [heq, hk] with z hz hkz
          simp only [Pi.zero_apply] at hkz
          rw [Fin.sum_univ_succAbove _ k, hkz, zero_mul, zero_add] at hz
          exact hz
        obtain ⟨ha₀_res, ha'_res⟩ := ih ha₀m ha₀_ord (fun j ↦ ham _) (fun j ↦ ha_ord _)
          (fun j ↦ hg _) (fun j ↦ hg_growth _)
          (fun j m hjm ↦ hg_diff _ _ (Fin.succAbove_right_injective.ne hjm)) heq'
        refine ⟨ha₀_res, fun j ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hk
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
          exact ha'_res j'
      · push Not at hzero_j
        exfalso
        let h : Fin (n + 1) → ℂ → ℂ := fun j z ↦ (a j z / a₀ z) * Complex.exp (g j z)
        have hm : ∀ j, Meromorphic (h j) := fun j ↦
          ((ham j).fun_div ha₀m).mul (meromorphic_cexp_comp (hg j))
        let Φ : Fin (n + 1) → TauCeti.meromorphicCodiscrete ℂ Set.univ :=
          fun j ↦ TauCeti.meromorphicCodiscrete.mk (h j) (hm j).meromorphicOn
        by_cases hlin : LinearIndependent ℂ Φ
        · have hord_h := borel_order_of_wronskian_matrix hρ (Nat.succ_pos n) ha₀m ha₀_ord
            ha₀_zero ham ha_ord hzero_j hg heq hlin
          let j₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
          have hexp_eq : (fun z ↦ Complex.exp (g j₀ z)) =ᶠ[codiscrete ℂ]
              fun z ↦ (a₀ z / a j₀ z) * h j₀ z := by
            filter_upwards [not_codiscrete_zero_of_meromorphic_ne ha₀m ha₀_zero,
              not_codiscrete_zero_of_meromorphic_ne (ham j₀) (hzero_j j₀)] with z hza0 hzaj
            dsimp only [h]; field_simp [hza0, hzaj]
          have ha0_div_ord : HasOrderLE (fun z ↦ a₀ z / a j₀ z) ρ := by
            have heq_div : (fun z ↦ a₀ z / a j₀ z) = a₀ * (a j₀)⁻¹ := by
              ext z; simp [div_eq_mul_inv]
            rw [heq_div]
            exact hasOrderLE_mul hρ ha₀m (ham j₀).inv ha₀_ord
              (hasOrderLE_inv hρ (ham j₀) (ha_ord j₀))
          have hexp_ord : HasOrderLE (fun z ↦ Complex.exp (g j₀ z)) ρ :=
            hasOrderLE_congr_codiscrete hexp_eq.symm
              (hasOrderLE_mul hρ (ha₀m.fun_div (ham j₀)) (hm j₀) ha0_div_ord (hord_h j₀))
          have hord_tau : TauCeti.OrderLE (fun z ↦ Complex.exp (g j₀ z)) ρ :=
            (hasOrderLE_iff_orderLE (Complex.differentiable_exp.comp (hg j₀)) hρ).mp hexp_ord
          obtain ⟨Q, hQdeg, hQeq⟩ :=
            Complex.exists_eq_polynomial_of_cexp_orderLE (hg j₀) hρ hord_tau
          rcases hg_growth j₀ with hnot | ⟨P, hPdeg, hPeq⟩
          · exact hnot ⟨Q, funext hQeq⟩
          · have hPQ : P = Q := Polynomial.funext fun z ↦ by rw [← hQeq z, hPeq]
            rw [hPQ] at hPdeg; linarith
        · obtain ⟨c, hc_sum, ⟨k, hk⟩⟩ := Fintype.not_linearIndependent_iff.mp hlin
          cases n with
          | zero =>
            have hk0 : k = 0 := Fin.eq_zero k
            subst hk0
            have hc0 : c 0 • Φ 0 = 0 := by simpa using hc_sum
            have hΦ0 : Φ 0 = 0 := (smul_eq_zero.mp hc0).resolve_left hk
            have hk_zero : h 0 =ᶠ[codiscrete ℂ] 0 := by
              rw [← TauCeti.meromorphicCodiscrete.mk_zero,
                TauCeti.meromorphicCodiscrete.mk_eq_mk_iff] at hΦ0
              exact hΦ0
            exact (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp
              (hk_zero.and ((not_codiscrete_zero_of_meromorphic_ne ha₀m ha₀_zero).and
                (not_codiscrete_zero_of_meromorphic_ne (ham 0) (hzero_j 0)))) (0 : ℂ))).elim
              fun z ⟨hz, hza0, hzak⟩ ↦
                (mul_ne_zero (div_ne_zero hzak hza0) (Complex.exp_ne_zero _)) hz
          | succ m =>
            have hc_cod : (fun z ↦ ∑ j : Fin (m + 2), c j * h j z) =ᶠ[codiscrete ℂ] 0 := by
              have hmk_sum : TauCeti.meromorphicCodiscrete.mk
                  (fun z ↦ ∑ j : Fin (m + 2), c j * h j z)
                  (Meromorphic.fun_sum fun j _ ↦ (Meromorphic.const _).mul (hm j)).meromorphicOn =
                  ∑ j : Fin (m + 2), c j • Φ j := by
                rw [codiscrete_mk_sum Finset.univ (fun j z ↦ c j * h j z)
                  (fun j ↦ (Meromorphic.const _).mul (hm j))]
                exact Finset.sum_congr rfl fun j _ ↦
                  TauCeti.meromorphicCodiscrete.mk_smul (c j) (hm j).meromorphicOn
              rw [hc_sum, ← TauCeti.meromorphicCodiscrete.mk_zero,
                TauCeti.meromorphicCodiscrete.mk_eq_mk_iff] at hmk_sum
              exact hmk_sum
            let a'₀ : ℂ → ℂ := fun z ↦ c k * a₀ z
            let a' : Fin (m + 1) → ℂ → ℂ :=
              fun j z ↦ (c k - c (k.succAbove j)) * a (k.succAbove j) z
            let g' : Fin (m + 1) → ℂ → ℂ := fun j ↦ g (k.succAbove j)
            have heq' : (fun z ↦ ∑ j : Fin (m + 1), a' j z * Complex.exp (g' j z)) =ᶠ[codiscrete ℂ]
                a'₀ := by
              filter_upwards [heq, hc_cod, not_codiscrete_zero_of_meromorphic_ne ha₀m ha₀_zero]
                with z hzeq hzc hza0
              simp only [Pi.zero_apply] at hzc
              have hzc' : (∑ j : Fin (m + 2), c j * (a j z * Complex.exp (g j z))) = 0 := by
                have hmul : (∑ j : Fin (m + 2), c j * h j z) * a₀ z =
                    ∑ j : Fin (m + 2), c j * (a j z * Complex.exp (g j z)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  dsimp only [h]; field_simp [hza0]
                rw [← hmul, hzc, zero_mul]
              have hcomb : (∑ j : Fin (m + 2), (c k - c j) * (a j z * Complex.exp (g j z))) =
                  c k * a₀ z := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hzeq, hzc', sub_zero]
              rw [Fin.sum_univ_succAbove _ k] at hcomb
              simpa [sub_self, zero_mul, zero_add, a', g', a'₀, mul_assoc] using hcomb
            obtain ⟨ha'₀_zero, -⟩ := ih ((Meromorphic.const (c k)).mul ha₀m)
              (hasOrderLE_mul hρ (Meromorphic.const (c k)) ha₀m
                (hasOrderLE_const hρ (c k)) ha₀_ord)
              (fun j ↦ (Meromorphic.const _).mul (ham _))
              (fun j ↦ hasOrderLE_mul hρ (Meromorphic.const _) (ham _)
                (hasOrderLE_const hρ _) (ha_ord _))
              (fun j ↦ hg _) (fun j ↦ hg_growth _)
              (fun j l hjl ↦ hg_diff _ _ (Fin.succAbove_right_injective.ne hjl)) heq'
            apply ha₀_zero
            filter_upwards [ha'₀_zero] with z hz
            exact (mul_eq_zero.mp hz).resolve_left hk

end BorelMeromorphic

end ValueDistribution

/-! ### Section 3: Entire-Function Specialization -/

namespace Complex

/-- **Borel's exponential-combination theorem (entire form):** if `a₀, a₁, …, aₙ : ℂ → ℂ` are
entire functions of maximum-modulus order at most `ρ ≥ 0`, `g₁, …, gₙ` are entire functions
neither of which (nor any difference `gⱼ - gₖ` for `j ≠ k`) is a polynomial of degree `≤ ρ`, and
`∑ j, a j z * exp (g j z) = a₀ z` everywhere on `ℂ`, then `a₀ = 0` and `a j = 0` for all `j`. -/
theorem borel_linear_combination_eq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ}
    {a₀ : ℂ → ℂ} {a g : Fin n → ℂ → ℂ}
    (ha₀ : Differentiable ℂ a₀) (ha₀_ord : TauCeti.OrderLE a₀ ρ)
    (ha : ∀ j, Differentiable ℂ (a j)) (ha_ord : ∀ j, TauCeti.OrderLE (a j) ρ)
    (hg : ∀ j, Differentiable ℂ (g j))
    (hg_growth : ∀ j, (¬ ∃ P : ℂ[X], g j = P.eval) ∨
      ∃ P : ℂ[X], ρ < (P.natDegree : ℝ) ∧ g j = P.eval)
    (hg_diff : ∀ j k, j ≠ k → (¬ ∃ P : ℂ[X], g j - g k = P.eval) ∨
      ∃ P : ℂ[X], ρ < (P.natDegree : ℝ) ∧ g j - g k = P.eval)
    (heq : ∀ z : ℂ, ∑ j : Fin n, a j z * Complex.exp (g j z) = a₀ z) :
    a₀ = 0 ∧ ∀ j, a j = 0 := by
  have hmero : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → Meromorphic f :=
    fun hf z ↦ (hf.analyticAt z).meromorphicAt
  have hzero_of_cod : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f =ᶠ[codiscrete ℂ] 0 → f = 0 := by
    intro f hf hcod
    ext z
    exact ((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp (mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z)).eq_of_nhds
  obtain ⟨ha₀_cod, ha_cod⟩ := ValueDistribution.borel_linear_combination_eq_zero_of_meromorphic
    hρ (hmero ha₀) ((ValueDistribution.hasOrderLE_iff_orderLE ha₀ hρ).mpr ha₀_ord)
    (fun j ↦ hmero (ha j))
    (fun j ↦ (ValueDistribution.hasOrderLE_iff_orderLE (ha j) hρ).mpr (ha_ord j))
    hg hg_growth hg_diff (Eventually.of_forall heq)
  exact ⟨hzero_of_cod ha₀ ha₀_cod, fun j ↦ hzero_of_cod (ha j) (ha_cod j)⟩

end Complex

/-! ### Section 4: Rational-Exponential Independence and Term Matching -/

namespace ValueDistribution

private lemma hasOrderLE_evalRatFunc_zero (r : RatFunc ℂ) : HasOrderLE (evalRatFunc r) 0 :=
  (nevanlinnaOrder_le_ofReal_iff le_rfl).mp <| by
    rw [nevanlinnaOrder_eq_zero_of_isBigO_log (isBigO_characteristic_evalRatFunc_log r)]
    simp

/-- Rational-exponential linear independence: if `r₀, r₁, …, rₙ : RatFunc ℂ` and polynomials
`α₁, …, αₙ : ℂ[X]` satisfy `1 ≤ (α j).natDegree` and `1 ≤ (α j - α k).natDegree` for `j ≠ k`,
and `∑ j, evalRatFunc (r j) z * exp ((α j).eval z) = evalRatFunc r₀ z` codiscretely on `ℂ`, then
`r₀ = 0` and `r j = 0` for all `j`. -/
theorem ratFunc_exp_poly_eq_zero_of_distinct {n : ℕ} {r₀ : RatFunc ℂ} {r : Fin n → RatFunc ℂ}
    {α : Fin n → ℂ[X]} (hdeg : ∀ j, 1 ≤ (α j).natDegree)
    (hdiff : ∀ j k, j ≠ k → 1 ≤ (α j - α k).natDegree)
    (heq : (fun z ↦ ∑ j : Fin n, evalRatFunc (r j) z * Complex.exp ((α j).eval z))
      =ᶠ[codiscrete ℂ] evalRatFunc r₀) :
    r₀ = 0 ∧ ∀ j, r j = 0 := by
  have hg_growth : ∀ j, (¬ ∃ P : ℂ[X], (fun z ↦ (α j).eval z) = P.eval) ∨
      ∃ P : ℂ[X], (0 : ℝ) < (P.natDegree : ℝ) ∧ (fun z ↦ (α j).eval z) = P.eval :=
    fun j ↦ Or.inr ⟨α j, by exact_mod_cast hdeg j, rfl⟩
  have hg_diff : ∀ j k, j ≠ k →
      (¬ ∃ P : ℂ[X], (fun z ↦ (α j).eval z) - (fun z ↦ (α k).eval z) = P.eval) ∨
      ∃ P : ℂ[X], (0 : ℝ) < (P.natDegree : ℝ) ∧
        (fun z ↦ (α j).eval z) - (fun z ↦ (α k).eval z) = P.eval :=
    fun j k hjk ↦ Or.inr ⟨α j - α k, by exact_mod_cast hdiff j k hjk, funext fun z ↦ by simp⟩
  obtain ⟨hr₀_cod, hr_cod⟩ := borel_linear_combination_eq_zero_of_meromorphic le_rfl
    (meromorphic_evalRatFunc r₀) (hasOrderLE_evalRatFunc_zero r₀)
    (fun j ↦ meromorphic_evalRatFunc (r j)) (fun j ↦ hasOrderLE_evalRatFunc_zero (r j))
    (fun j ↦ Polynomial.differentiable (α j)) hg_growth hg_diff heq
  have hinj : ∀ s : RatFunc ℂ, evalRatFunc s =ᶠ[codiscrete ℂ] 0 → s = 0 := fun s hs ↦
    evalRatFunc_injective_codiscrete
      (hs.trans (Eventually.of_forall fun z ↦ (evalRatFunc_zero z).symm))
  exact ⟨hinj r₀ hr₀_cod, fun j ↦ hinj (r j) (hr_cod j)⟩

private lemma evalRatFunc_sum_eventuallyEq {ι : Type*} [Fintype ι] (f : ι → RatFunc ℂ) :
    evalRatFunc (∑ i : ι, f i) =ᶠ[codiscrete ℂ] fun z ↦ ∑ i : ι, evalRatFunc (f i) z := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => exact Eventually.of_forall fun z ↦ by simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [evalRatFunc_add_eventuallyEq (f a) (∑ i ∈ s, f i), ih] with z hadd hih
    exact hadd.trans (congrArg (evalRatFunc (f a) z + ·) hih)

/-- **Two-sided rational-exponential matching theorem:** if `p i ≠ 0`, `1 ≤ (α i).natDegree`,
`1 ≤ (α i₁ - α i₂).natDegree` (`i₁ ≠ i₂`), `1 ≤ (β j₁ - β j₂).natDegree` (`j₁ ≠ j₂`), and
`∑ i, evalRatFunc (p i) z * exp ((α i).eval z) = ∑ j, evalRatFunc (q j) z * exp ((β j).eval z)`
codiscretely on `ℂ`, then there exists an injection `f : Fin k ↪ Fin m` such that each
`q (f i) ≠ 0`, `α i = β (f i) + Polynomial.C c` with
`p i = RatFunc.C (Complex.exp (-c)) * q (f i)`, and `q j = 0` for all `j ∉ Set.range f`. -/
theorem ratFunc_exp_poly_matching {k m : ℕ} {p : Fin k → RatFunc ℂ} {α : Fin k → ℂ[X]}
    {q : Fin m → RatFunc ℂ} {β : Fin m → ℂ[X]}
    (hp : ∀ i, p i ≠ 0) (hα_deg : ∀ i, 1 ≤ (α i).natDegree)
    (hα_diff : ∀ i₁ i₂, i₁ ≠ i₂ → 1 ≤ (α i₁ - α i₂).natDegree)
    (hβ_diff : ∀ j₁ j₂, j₁ ≠ j₂ → 1 ≤ (β j₁ - β j₂).natDegree)
    (heq : (fun z ↦ ∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z))
      =ᶠ[codiscrete ℂ] fun z ↦ ∑ j : Fin m, evalRatFunc (q j) z * Complex.exp ((β j).eval z)) :
    ∃ f : Fin k ↪ Fin m,
      (∀ i, q (f i) ≠ 0 ∧ ∃ c : ℂ, α i = β (f i) + Polynomial.C c ∧
        p i = RatFunc.C (Complex.exp (-c)) * q (f i)) ∧
      (∀ j, j ∉ Set.range f → q j = 0) := by
  classical
  let ι := Fin k ⊕ {j : Fin m // 1 ≤ (β j).natDegree}
  let E : ι → ℂ[X] := Sum.elim α (fun j ↦ β j.val)
  let coeff : ι → RatFunc ℂ := Sum.elim p (fun j ↦ -q j.val)
  have hE_deg : ∀ u : ι, 1 ≤ (E u).natDegree := by
    rintro (i | j)
    · exact hα_deg i
    · exact j.property
  let S : Setoid ι :=
    { r := fun u v ↦ (E u - E v).natDegree = 0
      iseqv :=
        { refl := fun u ↦ by simp
          symm := fun {u v} huv ↦ by
            have heq_neg : E v - E u = -(E u - E v) := by ring
            rw [heq_neg, Polynomial.natDegree_neg, huv]
          trans := fun {u v w} huv hvw ↦ by
            have heq_add : E u - E w = (E u - E v) + (E v - E w) := by ring
            have hle := Polynomial.natDegree_add_le (E u - E v) (E v - E w)
            rw [← heq_add, huv, hvw] at hle
            exact Nat.eq_zero_of_le_zero hle } }
  let Q := Quotient S
  have hfin_Q : Finite Q := Finite.of_surjective Quotient.mk' Quotient.mk'_surjective
  let _ : Fintype Q := Fintype.ofFinite Q
  let N : ℕ := Fintype.card Q
  let e : Fin N ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin N → ι := fun t ↦ Quotient.out (e t)
  let γ : Fin N → ℂ[X] := fun t ↦ E (rep t)
  have hγ_deg : ∀ t : Fin N, 1 ≤ (γ t).natDegree := fun t ↦ hE_deg (rep t)
  have hγ_diff : ∀ t₁ t₂ : Fin N, t₁ ≠ t₂ → 1 ≤ (γ t₁ - γ t₂).natDegree := by
    intro t₁ t₂ ht
    by_contra! hlt
    have hdeg0 : (E (rep t₁) - E (rep t₂)).natDegree = 0 := by
      dsimp only [γ] at hlt
      exact Nat.lt_one_iff.mp hlt
    have hq_eq : (⟦rep t₁⟧ : Q) = ⟦rep t₂⟧ := Quotient.sound hdeg0
    have he_eq : e t₁ = e t₂ := by simpa only [rep, Quotient.out_eq] using hq_eq
    exact ht (e.injective he_eq)
  let cls : ι → Fin N := fun u ↦ e.symm (⟦u⟧ : Q)
  have hcls_rel : ∀ u : ι, (E u - γ (cls u)).natDegree = 0 := fun u ↦
    Quotient.exact (by
      have heq_q : (⟦u⟧ : Q) = ⟦Quotient.out (e (e.symm (⟦u⟧ : Q)))⟧ := by
        rw [Quotient.out_eq, Equiv.apply_symm_apply]
      exact heq_q)
  let c_shift : ι → ℂ := fun u ↦ (E u - γ (cls u)).coeff 0
  have hE_eq_shift : ∀ u : ι, E u = γ (cls u) + Polynomial.C (c_shift u) := fun u ↦ by
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (hcls_rel u)
    dsimp only [c_shift]; linear_combination hc
  let R : Fin N → RatFunc ℂ := fun t ↦
    ∑ u ∈ Finset.univ.filter (fun u : ι ↦ cls u = t), RatFunc.C (Complex.exp (c_shift u)) * coeff u
  let r₀ : RatFunc ℂ :=
    ∑ j : Fin m, if (β j).natDegree = 0 then RatFunc.C (Complex.exp ((β j).coeff 0)) * q j else 0
  have hcomb_eq : (fun z ↦ ∑ t : Fin N, evalRatFunc (R t) z * Complex.exp ((γ t).eval z))
      =ᶠ[codiscrete ℂ] evalRatFunc r₀ := by
    have hR_eval : ∀ t : Fin N, evalRatFunc (R t) =ᶠ[codiscrete ℂ]
        fun z ↦ ∑ u ∈ Finset.univ.filter (fun u : ι ↦ cls u = t),
          Complex.exp (c_shift u) * evalRatFunc (coeff u) z := fun t ↦ by
      have hsum_eval : evalRatFunc (R t) =ᶠ[codiscrete ℂ] fun z ↦ ∑ u : ι,
          evalRatFunc (if cls u = t then
            RatFunc.C (Complex.exp (c_shift u)) * coeff u else 0) z := by
        simpa [R, Finset.sum_filter] using evalRatFunc_sum_eventuallyEq
          (fun u : ι ↦ if cls u = t then RatFunc.C (Complex.exp (c_shift u)) * coeff u else 0)
      have hterm_eval : ∀ u : ι, evalRatFunc (if cls u = t then
            RatFunc.C (Complex.exp (c_shift u)) * coeff u else 0) =ᶠ[codiscrete ℂ]
          fun z ↦ if cls u = t then Complex.exp (c_shift u) * evalRatFunc (coeff u) z else 0 := by
        intro u; by_cases hu : cls u = t
        · simp only [hu, reduceIte]
          filter_upwards [evalRatFunc_mul_eventuallyEq
            (RatFunc.C (Complex.exp (c_shift u))) (coeff u)] with z hz
          simpa [evalRatFunc_C] using hz
        · simp only [hu, reduceIte]
          exact Eventually.of_forall evalRatFunc_zero
      filter_upwards [hsum_eval, Filter.eventually_all.mpr hterm_eval] with z hz1 hz2
      rw [hz1, Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦ hz2 u
    have hr₀_eval : evalRatFunc r₀ =ᶠ[codiscrete ℂ] fun z ↦
        ∑ j : Fin m, if (β j).natDegree = 0 then
          evalRatFunc (q j) z * Complex.exp ((β j).eval z) else 0 := by
      have hsum_r0 := evalRatFunc_sum_eventuallyEq (fun j : Fin m ↦
        if (β j).natDegree = 0 then RatFunc.C (Complex.exp ((β j).coeff 0)) * q j else 0)
      have hterm_r0 : ∀ j : Fin m, evalRatFunc (if (β j).natDegree = 0 then
            RatFunc.C (Complex.exp ((β j).coeff 0)) * q j else 0) =ᶠ[codiscrete ℂ]
          fun z ↦ if (β j).natDegree = 0 then
            evalRatFunc (q j) z * Complex.exp ((β j).eval z) else 0 := by
        intro j; by_cases hj : (β j).natDegree = 0
        · simp only [hj, reduceIte]
          have hβc : β j = Polynomial.C ((β j).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hj
          filter_upwards [evalRatFunc_mul_eventuallyEq
            (RatFunc.C (Complex.exp ((β j).coeff 0))) (q j)] with z hz
          have hevalc : (β j).eval z = (β j).coeff 0 := by conv_lhs => rw [hβc]; simp
          rw [hz, evalRatFunc_C, hevalc, mul_comm]
        · simp only [hj, reduceIte]
          exact Eventually.of_forall evalRatFunc_zero
      filter_upwards [hsum_r0, Filter.eventually_all.mpr hterm_r0] with z hz1 hz2
      exact hz1.trans (Finset.sum_congr rfl fun j _ ↦ hz2 j)
    filter_upwards [heq, Filter.eventually_all.mpr hR_eval, hr₀_eval] with z hzeq hzR hzr0
    rw [hzr0]
    have hLHS_sum : (∑ t : Fin N, evalRatFunc (R t) z * Complex.exp ((γ t).eval z)) =
        ∑ u : ι, evalRatFunc (coeff u) z * Complex.exp ((E u).eval z) := by
      have h1 : (∑ t : Fin N, evalRatFunc (R t) z * Complex.exp ((γ t).eval z)) =
          ∑ t : Fin N, ∑ u ∈ Finset.univ.filter (fun u : ι ↦ cls u = t),
            evalRatFunc (coeff u) z * Complex.exp ((E u).eval z) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hzR t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hE_eq_shift u, Polynomial.eval_add, Polynomial.eval_C, Complex.exp_add,
          (Finset.mem_filter.mp hu).2]; ring
      rw [h1]
      exact Finset.sum_fiberwise Finset.univ cls
        (fun u ↦ evalRatFunc (coeff u) z * Complex.exp ((E u).eval z))
    rw [hLHS_sum]
    have hsplit_ι : (∑ u : ι, evalRatFunc (coeff u) z * Complex.exp ((E u).eval z)) =
        (∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z)) -
          ∑ j : {j : Fin m // 1 ≤ (β j).natDegree},
            evalRatFunc (q j.val) z * Complex.exp ((β j.val).eval z) := by
      rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [coeff, E, evalRatFunc_neg]
    have hsplit_m : (∑ j : Fin m, evalRatFunc (q j) z * Complex.exp ((β j).eval z)) =
        (∑ j : Fin m, if (β j).natDegree = 0 then
          evalRatFunc (q j) z * Complex.exp ((β j).eval z) else 0) +
        ∑ j : {j : Fin m // 1 ≤ (β j).natDegree},
          evalRatFunc (q j.val) z * Complex.exp ((β j.val).eval z) := by
      have hsplit_if : (∑ j : Fin m, evalRatFunc (q j) z * Complex.exp ((β j).eval z)) =
          (∑ j : Fin m, if (β j).natDegree = 0 then
            evalRatFunc (q j) z * Complex.exp ((β j).eval z) else 0) +
          ∑ j : Fin m, if 1 ≤ (β j).natDegree then
            evalRatFunc (q j) z * Complex.exp ((β j).eval z) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (β j).natDegree = 0
        · simp [hj]
        · have hj1 : 1 ≤ (β j).natDegree := by omega
          simp [hj, hj1]
      rw [hsplit_if]; congr 1; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit_ι, hzeq, hsplit_m]; ring
  obtain ⟨hr₀_zero, hR_zero⟩ := ratFunc_exp_poly_eq_zero_of_distinct hγ_deg hγ_diff hcomb_eq
  have hC_exp_ne : ∀ c : ℂ, RatFunc.C (Complex.exp c) ≠ 0 := fun c ↦ by
    rw [← RatFunc.C.map_zero]
    exact RatFunc.C_injective.ne (Complex.exp_ne_zero c)
  have hconst_zero : ∀ j : Fin m, (β j).natDegree = 0 → q j = 0 := fun j hj ↦ by
    have hr0_single : r₀ = RatFunc.C (Complex.exp ((β j).coeff 0)) * q j := by
      dsimp only [r₀]; rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro j' _ hj'
        have hj'0 : (β j').natDegree ≠ 0 := fun hj'0 ↦ by
          have hsub0 : (β j - β j').natDegree = 0 := by
            have := Polynomial.natDegree_sub_le (β j) (β j'); rw [hj, hj'0] at this; omega
          have hge1 := hβ_diff j j' hj'.symm; omega
        simp [hj'0]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [hr₀_zero] at hr0_single
    exact (mul_eq_zero.mp hr0_single.symm).resolve_left (hC_exp_ne _)
  have hdiff0 : ∀ {u v : ι}, cls u = cls v → (E u - E v).natDegree = 0 := fun {u v} hcls ↦ by
    have h1 := hcls_rel u; have h2 := hcls_rel v; rw [hcls] at h1
    have hsub : E u - E v = (E u - γ (cls v)) - (E v - γ (cls v)) := by ring
    have hle := Polynomial.natDegree_sub_le (E u - γ (cls v)) (E v - γ (cls v))
    rw [← hsub, h1, h2] at hle; exact Nat.eq_zero_of_le_zero hle
  have h_inl_inj : ∀ {i₁ i₂ : Fin k}, cls (Sum.inl i₁) = cls (Sum.inl i₂) → i₁ = i₂ := by
    intro i₁ i₂ hcls; by_contra hne
    have hrel : (α i₁ - α i₂).natDegree = 0 := by simpa only [E, Sum.elim_inl] using hdiff0 hcls
    have hge1 := hα_diff i₁ i₂ hne; omega
  have h_inr_inj : ∀ {j₁ j₂ : {j : Fin m // 1 ≤ (β j).natDegree}},
      cls (Sum.inr j₁) = cls (Sum.inr j₂) → j₁ = j₂ := by
    intro j₁ j₂ hcls; by_contra hne
    have hrel : (β j₁.val - β j₂.val).natDegree = 0 := by
      simpa only [E, Sum.elim_inr] using hdiff0 hcls
    have hge1 := hβ_diff j₁.val j₂.val (fun h ↦ hne (Subtype.ext h)); omega
  have hmatch_ex : ∀ i : Fin k, ∃ j : {j : Fin m // 1 ≤ (β j).natDegree},
      cls (Sum.inl i) = cls (Sum.inr j) := by
    intro i; by_contra! hno
    let t : Fin N := cls (Sum.inl i)
    have hfilt : Finset.univ.filter (fun u : ι ↦ cls u = t) = {Sum.inl i} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rcases u with i' | j'
        · exact fun hu ↦ congrArg Sum.inl (h_inl_inj hu)
        · exact fun hu ↦ absurd hu.symm (hno j')
      · rintro rfl; rfl
    have hRt := hR_zero t
    simp only [R, hfilt, Finset.sum_singleton, coeff] at hRt
    exact (mul_ne_zero (hC_exp_ne _) (hp i)) hRt
  choose f_sub hf_sub using hmatch_ex
  have hf_inj : Function.Injective (fun i ↦ (f_sub i).val) := fun i₁ i₂ h ↦
    h_inl_inj (by rw [hf_sub i₁, Subtype.ext h, ← hf_sub i₂])
  refine ⟨⟨fun i ↦ (f_sub i).val, hf_inj⟩, ?_, ?_⟩
  · intro i
    let t : Fin N := cls (Sum.inl i)
    let j_sub := f_sub i
    have hfilt : Finset.univ.filter (fun u : ι ↦ cls u = t) = {Sum.inl i, Sum.inr j_sub} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rcases u with i' | j'
        · exact fun hu ↦ Or.inl (congrArg Sum.inl (h_inl_inj hu))
        · exact fun hu ↦ Or.inr (congrArg Sum.inr (h_inr_inj (hu.trans (hf_sub i))))
      · rintro (rfl | rfl)
        · rfl
        · exact (hf_sub i).symm
    have hRt := hR_zero t
    have hne_lr : (Sum.inl i : ι) ≠ Sum.inr j_sub := by simp
    dsimp only [R] at hRt
    rw [hfilt, Finset.sum_pair hne_lr] at hRt
    simp only [coeff, Sum.elim_inl, Sum.elim_inr, mul_neg] at hRt
    let c : ℂ := c_shift (Sum.inl i) - c_shift (Sum.inr j_sub)
    have hα_eq : α i = β j_sub.val + Polynomial.C c := by
      have h1 := hE_eq_shift (Sum.inl i)
      have h2 := hE_eq_shift (Sum.inr j_sub)
      change α i = γ (cls (Sum.inl i)) + Polynomial.C (c_shift (Sum.inl i)) at h1
      change β j_sub.val = γ (cls (Sum.inr j_sub)) + Polynomial.C (c_shift (Sum.inr j_sub)) at h2
      rw [← hf_sub i] at h2; rw [h1, h2]; dsimp only [c]; rw [map_sub]; ring
    have hp_eq : p i = RatFunc.C (Complex.exp (-c)) * q j_sub.val := by
      have hlin : RatFunc.C (Complex.exp (c_shift (Sum.inl i))) * p i =
          RatFunc.C (Complex.exp (c_shift (Sum.inr j_sub))) * q j_sub.val :=
        sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hRt)
      have hmul := congr_arg (RatFunc.C (Complex.exp (-c_shift (Sum.inl i))) * ·) hlin
      have hL : RatFunc.C (Complex.exp (-c_shift (Sum.inl i))) *
          (RatFunc.C (Complex.exp (c_shift (Sum.inl i))) * p i) = p i := by
        rw [← mul_assoc, ← map_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
          map_one, one_mul]
      have hR : RatFunc.C (Complex.exp (-c_shift (Sum.inl i))) *
          (RatFunc.C (Complex.exp (c_shift (Sum.inr j_sub))) * q j_sub.val) =
          RatFunc.C (Complex.exp (-c)) * q j_sub.val := by
        rw [← mul_assoc, ← map_mul, ← Complex.exp_add]
        congr 2; dsimp only [c]; rw [neg_sub, sub_eq_add_neg, add_comm]
      rwa [hL, hR] at hmul
    have hq_ne : q j_sub.val ≠ 0 := fun hq0 ↦ by
      rw [hq0, mul_zero] at hp_eq; exact hp i hp_eq
    exact ⟨hq_ne, c, hα_eq, hp_eq⟩
  · intro j hj
    by_cases hdeg0 : (β j).natDegree = 0
    · exact hconst_zero j hdeg0
    · let j_sub : {j' : Fin m // 1 ≤ (β j').natDegree} := ⟨j, by omega⟩
      let t : Fin N := cls (Sum.inr j_sub)
      have hno_inl : ∀ i : Fin k, cls (Sum.inl i) ≠ t := fun i hi ↦
        hj ⟨i, congrArg Subtype.val (h_inr_inj ((hf_sub i).symm.trans hi))⟩
      have hfilt : Finset.univ.filter (fun u : ι ↦ cls u = t) = {Sum.inr j_sub} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rcases u with i' | j'
          · exact fun hu ↦ absurd hu (hno_inl i')
          · exact fun hu ↦ congrArg Sum.inr (h_inr_inj hu)
        · rintro rfl; rfl
      have hRt := hR_zero t
      simp only [R, hfilt, Finset.sum_singleton, coeff, Sum.elim_inr] at hRt
      exact neg_eq_zero.mp ((mul_eq_zero.mp hRt).resolve_left (hC_exp_ne _))

end ValueDistribution

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

namespace ValueDistribution

/-- Non-vacuity witness for `ratFunc_exp_poly_eq_zero_of_distinct`: for
`α = ![Polynomial.X ^ 2, Polynomial.X]`, the functions `1, exp(z), exp(z^2)` are linearly
independent over `RatFunc ℂ`, and in particular `evalRatFunc (RatFunc.X) z * exp(z^2) +
evalRatFunc 1 z * exp z ≠ᶠ[codiscrete ℂ] evalRatFunc 1 z`. -/
theorem borel_witness_exp_poly_independence :
    (∀ (r₀ r₁ r₂ : RatFunc ℂ),
      (fun z : ℂ ↦ evalRatFunc r₁ z * Complex.exp ((Polynomial.X ^ 2 : ℂ[X]).eval z) +
        evalRatFunc r₂ z * Complex.exp ((Polynomial.X : ℂ[X]).eval z))
          =ᶠ[codiscrete ℂ] evalRatFunc r₀ →
      r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0) ∧
    ¬ ((fun z : ℂ ↦ evalRatFunc (RatFunc.X) z * Complex.exp (z ^ 2) +
        evalRatFunc 1 z * Complex.exp z) =ᶠ[codiscrete ℂ] evalRatFunc 1) := by
  have hdeg : ∀ j : Fin 2, 1 ≤ ((![Polynomial.X ^ 2, Polynomial.X] : Fin 2 → ℂ[X]) j).natDegree :=
    fun j ↦ by fin_cases j <;> simp
  have hdiff : ∀ j k : Fin 2, j ≠ k →
      1 ≤ ((![Polynomial.X ^ 2, Polynomial.X] : Fin 2 → ℂ[X]) j -
        (![Polynomial.X ^ 2, Polynomial.X] : Fin 2 → ℂ[X]) k).natDegree := by
    intro j k hjk; fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · have hnd : ((Polynomial.X ^ 2 - Polynomial.X : ℂ[X])).natDegree = 2 := by compute_degree!
      simp [hnd]
    · have hnd : ((Polynomial.X - Polynomial.X ^ 2 : ℂ[X])).natDegree = 2 := by compute_degree!
      simp [hnd]
    · exact absurd rfl hjk
  have hind : ∀ (r₀ r₁ r₂ : RatFunc ℂ),
      (fun z : ℂ ↦ evalRatFunc r₁ z * Complex.exp ((Polynomial.X ^ 2 : ℂ[X]).eval z) +
        evalRatFunc r₂ z * Complex.exp ((Polynomial.X : ℂ[X]).eval z))
          =ᶠ[codiscrete ℂ] evalRatFunc r₀ →
      r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 := by
    intro r₀ r₁ r₂ heq
    obtain ⟨hr₀, hr⟩ := ratFunc_exp_poly_eq_zero_of_distinct (r₀ := r₀) (r := ![r₁, r₂])
      (α := ![Polynomial.X ^ 2, Polynomial.X]) hdeg hdiff
      (by simpa [Fin.sum_univ_two] using heq)
    exact ⟨hr₀, hr 0, hr 1⟩
  refine ⟨hind, fun hbad ↦ ?_⟩
  obtain ⟨h10, -, -⟩ := hind 1 RatFunc.X 1 (by simpa using hbad)
  exact one_ne_zero h10

/-- Sharpness witness for `borel_linear_combination_eq_zero_of_meromorphic`: the requirement that
no exponent `g j` is a polynomial of degree `≤ ρ` cannot be dropped while retaining `hg_diff`, as
shown by `1 * exp 0 + 0 * exp z = 1` at `n = 2, ρ = 0`. -/
theorem not_borel_of_constant_exponent :
    let a₀ : ℂ → ℂ := fun _ ↦ 1
    let a : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 0]
    let g : Fin 2 → ℂ → ℂ := ![fun _ ↦ 0, id]
    Meromorphic a₀ ∧ HasOrderLE a₀ 0 ∧
      (∀ j, Meromorphic (a j)) ∧ (∀ j, HasOrderLE (a j) 0) ∧
      (∀ j, Differentiable ℂ (g j)) ∧
      (∀ j k, j ≠ k → (¬ ∃ P : ℂ[X], g j - g k = P.eval) ∨
        ∃ P : ℂ[X], (0 : ℝ) < (P.natDegree : ℝ) ∧ g j - g k = P.eval) ∧
      ((fun z ↦ ∑ j : Fin 2, a j z * Complex.exp (g j z)) =ᶠ[codiscrete ℂ] a₀) ∧
      ¬ (a₀ =ᶠ[codiscrete ℂ] 0 ∧ ∀ j, a j =ᶠ[codiscrete ℂ] 0) := by
  intro a₀ a g
  have hord1 : HasOrderLE (fun _ : ℂ ↦ (1 : ℂ)) 0 := hasOrderLE_const le_rfl 1
  have hord0 : HasOrderLE (fun _ : ℂ ↦ (0 : ℂ)) 0 := hasOrderLE_const le_rfl 0
  refine ⟨Meromorphic.const 1, hord1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [a, Meromorphic.const]
  · intro j; fin_cases j <;> [exact hord1; exact hord0]
  · intro j; fin_cases j <;> [exact differentiable_const 0; exact differentiable_id]
  · intro j k hjk; fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · have hdeg : (-Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
      exact Or.inr ⟨-Polynomial.X, by simp [hdeg], by ext z; simp [g]⟩
    · have hdeg : (Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
      exact Or.inr ⟨Polynomial.X, by simp [hdeg], by ext z; simp [g]⟩
    · exact absurd rfl hjk
  · exact Eventually.of_forall fun z ↦ by simp [Fin.sum_univ_two, a, g, a₀]
  · rintro ⟨ha0, -⟩
    have hfalse : ∀ᶠ _ : ℂ in codiscrete ℂ, False := ha0.mono fun z hz ↦ one_ne_zero hz
    exact (Filter.Eventually.exists
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hfalse (0 : ℂ))).elim fun _ h ↦ h

end ValueDistribution
