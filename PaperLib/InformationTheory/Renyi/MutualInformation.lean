module

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Entropy

import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Uniform-Reference Entropy Complementarity and Sibson Mutual Information

This module proves the uniform-reference complementarity identity bridging extended-order Rényi
divergence $D_\alpha(P_p \Vert U_X)$ and discrete Rényi entropy $H_\alpha(p)$ across all
$\alpha \in [0, \infty]$, defines Sibson mutual information $I_\alpha(\mu, \kappa)$ for Markov
kernels on general measurable spaces with global order monotonicity and the measure-theoretic
independence characterization for $\alpha \in (0, \infty]$, establishes the general
Kullback–Leibler Pythagorean decomposition at $\alpha = 1$ via
`TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`, and proves the exact finite-alphabet
Sibson–Pythagorean variational decomposition and unique tilted-output attainment for all
$\alpha \in (0, 1) \cup (1, \infty)$.

## Main declarations

* `InformationTheory.renyiDiv_add_pmfRenyiEntropy_eq_log_card`,
  `InformationTheory.renyiDiv_inv_card_smul_count_add_pmfRenyiEntropy`: uniform-reference
  complementarity $D_\alpha(P_p \Vert U_X) + H_\alpha(p) = \log |X|$ for all
  $\alpha \in [0, \infty]$.
* `InformationTheory.sibsonMutualInfo`, `InformationTheory.sibsonMutualInfo_mono`,
  `InformationTheory.sibsonMutualInfo_le_sibsonMutualInfo`,
  `InformationTheory.sibsonMutualInfo_le_renyiDiv_prod_comp`,
  `InformationTheory.sibsonMutualInfo_eq_zero_iff`: Sibson mutual information
  $I_\alpha(\mu, \kappa) = \inf_{Q_Y} D_\alpha(\mu \otimes \kappa \Vert \mu \times Q_Y)$, order
  monotonicity, output-marginal upper bound, and measure-theoretic independence characterization.
* `InformationTheory.klDiv_compProd_prod_eq_add`,
  `InformationTheory.sibsonMutualInfo_one_eq_klDiv`,
  `InformationTheory.klDiv_compProd_prod_eq_sibsonMutualInfo_one_iff`,
  `InformationTheory.klDiv_compProd_prod_eq_sibsonMutualInfo_one_iff_of_finite`: Kullback–Leibler
  Pythagorean decomposition and unique attainment at $Q_Y = \kappa \circ \mu$ for $\alpha = 1$.
* `InformationTheory.sibsonPartition`, `InformationTheory.sibsonTiltedMeasure`,
  `InformationTheory.renyiDiv_compProd_prod_eq_add_sibson`,
  `InformationTheory.sibsonMutualInfo_ofReal_eq`,
  `InformationTheory.renyiDiv_compProd_prod_eq_sibsonMutualInfo_iff`: Sibson partition function
  $Z_\alpha$, tilted output probability measure $Q_Y^*$, exact Sibson–Pythagorean identity,
  closed-form evaluation $I_\alpha(\mu, \kappa) = \frac{\alpha}{\alpha - 1}\log Z_\alpha$, and
  unique attainment at $Q_Y = Q_Y^*$ for $\alpha \in (0, 1) \cup (1, \infty)$.

## References

* Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel, *Monotonicity of the Rényi channel
  capacity under non-signaling assisted channel simulation*, arXiv:2609.34213 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Uniform-reference complementarity identity -/

section UniformBridge

private lemma essSup_eq_iSup_of_forall_singleton_ne_zero {X : Type*} [MeasurableSpace X]
    {U : Measure X} (hU : ∀ x : X, U {x} ≠ 0) (f : X → ℝ≥0∞) :
    essSup f U = ⨆ x, f x :=
  le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall (le_iSup f)))
    (iSup_le fun x ↦ by
      by_contra! hlt
      have h0 : U {y | ¬ f y ≤ essSup f U} = 0 := ae_iff.1 (ENNReal.ae_le_essSup f)
      exact hU x (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt)) h0))

/-- **Uniform-reference complementarity identity**: on a finite measurable singleton space $X$, if
$U$ is a probability measure assigning mass $|X|^{-1}$ to every singleton, then for every discrete
probability mass function $p$ on $X$ and every extended order $\alpha \in [0, \infty]$,
$D_\alpha(P_p \Vert U) + H_\alpha(p) = \log |X|$. -/
theorem renyiDiv_add_pmfRenyiEntropy_eq_log_card {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (α : ℝ≥0∞) (p : PMF X) {U : Measure X} [IsProbabilityMeasure U]
    (hU : ∀ x : X, U {x} = (Fintype.card X : ℝ≥0∞)⁻¹) :
    renyiDiv α p.toMeasure U + pmfRenyiEntropy α p =
      ENNReal.ofReal (Real.log (Fintype.card X)) := by
  have hne : Nonempty X := p.support_nonempty.nonempty
  set n : ℕ := Fintype.card X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hUne : ∀ x : X, U {x} ≠ 0 := fun x ↦ by
    rw [hU x]; exact ENNReal.inv_ne_zero.2 hntop
  have hac : p.toMeasure ≪ U := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hUne
  have hrn : ∀ x : X, p.toMeasure.rnDeriv U x = p x * (n : ℝ≥0∞) := fun x ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hUne x) (measure_ne_top U _),
      p.toMeasure_apply_singleton x (measurableSet_singleton x), hU x, div_eq_mul_inv, inv_inv]
  by_cases h0 : α = 0
  · subst h0; classical
    rw [renyiDiv_zero, hellingerIntegral_zero, pmfRenyiEntropy_zero, pmfHartleyEntropy_def]
    have hset : {x : X | 0 < p.toMeasure.rnDeriv U x} = p.support := by
      ext x; simp [hrn x, pos_iff_ne_zero, hn0, PMF.mem_support_iff]
    let s : Finset X := (Set.toFinite p.support).toFinset
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    have hx₀s : x₀ ∈ s := (Set.toFinite p.support).mem_toFinset.2 hx₀
    have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨x₀, hx₀s⟩)
    have hs_ge1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨x₀, hx₀s⟩)
    have hs_le_n : (s.card : ℝ) ≤ n := by exact_mod_cast s.card_le_univ
    have hUs : U p.support = ENNReal.ofReal ((s.card : ℝ) / n) := by
      have hcoe : (s : Set X) = p.support := (Set.toFinite p.support).coe_toFinset
      rw [← hcoe, ← sum_measure_singleton]
      simp_rw [hU]
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have henc : p.support.encard.toENNReal = ENNReal.ofReal (s.card : ℝ) := by
      have hcoe : p.support = (s : Set X) := (Set.toFinite p.support).coe_toFinset.symm
      rw [hcoe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    rw [hset, hUs, ENNReal.log_ofReal_of_pos (div_pos hs_pos hn_pos),
      Real.log_div hs_pos.ne' hn_pos.ne', ← EReal.coe_neg, neg_sub, EReal.real_coe_toENNReal,
      henc, ENNReal.log_ofReal_of_pos hs_pos, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_add (sub_nonneg.2 (Real.log_le_log hs_pos hs_le_n))
        (Real.log_nonneg hs_ge1), sub_add_cancel]
  by_cases h1 : α = 1
  · subst h1
    rw [renyiDiv_one, TauCeti.klDiv_eq_ofReal_sum_log_singleton hUne, pmfRenyiEntropy_one,
      pmfShannonEntropy_fintype]
    set S : ℝ := ∑ x : X, -(p x).toReal * Real.log (p x).toReal
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ by
      have hle1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
      nlinarith [ENNReal.toReal_nonneg (a := p x), Real.log_nonpos ENNReal.toReal_nonneg hle1]
    have hS_le : S ≤ Real.log n := (ENNReal.ofReal_le_ofReal_iff hlogn_nn).1 <| by
      simpa [pmfShannonEntropy_fintype, S] using pmfRenyiEntropy_le_log_card 1 p
    have hUreal : ∀ x : X, U.real {x} = (n : ℝ)⁻¹ := fun x ↦ by
      rw [Measure.real, hU x, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hpreal : ∀ x : X, p.toMeasure.real {x} = (p x).toReal := fun x ↦ by
      rw [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x)]
    have hsum : ∑ x : X, p.toMeasure.real {x} * Real.log (p.toMeasure.real {x} / U.real {x}) =
        Real.log n - S := by
      have hterm : ∀ x : X,
          p.toMeasure.real {x} * Real.log (p.toMeasure.real {x} / U.real {x}) =
            (p x).toReal * Real.log n - (-(p x).toReal * Real.log (p x).toReal) := fun x ↦ by
        rw [hpreal x, hUreal x, div_inv_eq_mul]
        rcases eq_or_ne (p x).toReal 0 with hpx | hpx
        · simp [hpx]
        · rw [Real.log_mul hpx hn_pos.ne']; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
      rfl
    have hunivU : U.real Set.univ = 1 := by simp [Measure.real]
    have hunivp : p.toMeasure.real Set.univ = 1 := by simp [Measure.real]
    rw [hsum, hunivU, hunivp, add_sub_cancel_right,
      ← ENNReal.ofReal_add (sub_nonneg.2 hS_le) hS_nn, sub_add_cancel]
  by_cases htop : α = ∞
  · subst htop
    rw [renyiDiv_top, maxDiv_of_ac hac, essSup_eq_iSup_of_forall_singleton_ne_zero hUne,
      pmfRenyiEntropy_top, pmfMinEntropy_def]
    simp_rw [hrn]
    rw [← ENNReal.iSup_mul]
    set M : ℝ≥0∞ := ⨆ x : X, p x
    have hM_pos : 0 < M := by
      obtain ⟨a, ha⟩ := p.support_nonempty
      exact ((p.apply_pos_iff a).2 ha).trans_le (le_iSup (fun x ↦ p x) a)
    have hM_le1 : M ≤ 1 := iSup_le p.coe_le_one
    have hM_top : M ≠ ∞ := (hM_le1.trans_lt ENNReal.one_lt_top).ne
    have hMn_ge1 : 1 ≤ M * (n : ℝ≥0∞) := by
      calc (1 : ℝ≥0∞) = ∑ x : X, p x := ((tsum_fintype p).symm.trans p.tsum_coe).symm
        _ ≤ ∑ _ : X, M := Finset.sum_le_sum fun x _ ↦ le_iSup (fun y ↦ p y) x
        _ = M * (n : ℝ≥0∞) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hMr_pos : 0 < M.toReal := ENNReal.toReal_pos hM_pos.ne' hM_top
    have hMr_le1 : M.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hM_le1
    have hMrn_ge1 : 1 ≤ M.toReal * n := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hM_top hntop) hMn_ge1
      simpa [ENNReal.toReal_mul] using this
    have hMn_ofReal : M * (n : ℝ≥0∞) = ENNReal.ofReal (M.toReal * n) := by
      rw [ENNReal.ofReal_mul hMr_pos.le, ENNReal.ofReal_toReal hM_top, ENNReal.ofReal_natCast]
    rw [hMn_ofReal, ENNReal.log_ofReal_of_pos (mul_pos hMr_pos hn_pos), EReal.real_coe_toENNReal,
      ENNReal.log_pos_real hM_pos.ne' hM_top, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_add (Real.log_nonneg hMrn_ge1)
        (neg_nonneg.2 (Real.log_nonpos hMr_pos.le hMr_le1)),
      Real.log_mul hMr_pos.ne' hn_pos.ne']
    ring_nf
  · set r : ℝ := α.toReal
    have hr0 : 0 < r := ENNReal.toReal_pos h0 htop
    have hr1 : r ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff α).1 h)
    set S : ℝ := ∑ x : X, (p x).toReal ^ r
    obtain ⟨a, ha⟩ := p.support_nonempty
    have hS_pos : 0 < S :=
      (Real.rpow_pos_of_pos
        (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a)) r).trans_le
        (Finset.single_le_sum
          (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg r) (Finset.mem_univ a))
    have hhell : hellingerIntegral r p.toMeasure U = ENNReal.ofReal (S * (n : ℝ) ^ (r - 1)) := by
      rw [hellingerIntegral_of_pos_of_ac hr0 hac, lintegral_fintype]
      have hterm : ∀ x : X, (p.toMeasure.rnDeriv U x) ^ r * U {x} =
          ENNReal.ofReal ((p x).toReal ^ r * (n : ℝ) ^ (r - 1)) := fun x ↦ by
        rw [hrn x, hU x]
        have hp_eq : p x * (n : ℝ≥0∞) = ENNReal.ofReal ((p x).toReal * (n : ℝ)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x),
            ENNReal.ofReal_natCast]
        have hn_inv : ((n : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
        rw [hp_eq, hn_inv,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hn_pos.le) hr0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hn_pos.le) r)]
        congr 1
        rw [Real.mul_rpow ENNReal.toReal_nonneg hn_pos.le, mul_assoc]
        congr 1
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos, sub_eq_add_neg]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg r) (Real.rpow_nonneg hn_pos.le _),
        ← Finset.sum_mul]
    set B : ℝ := (1 - r)⁻¹ * Real.log S
    have hB_nn : 0 ≤ B := by
      rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · have hS_ge1 : 1 ≤ S := by
          rw [← p.sum_toReal_eq_one]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases eq_or_ne (p x).toReal 0 with hpx | hpx
          · simp [hpx, Real.zero_rpow hr0.ne']
          · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hpx.symm
            have hpx_le1 : (p x).toReal ≤ 1 :=
              ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
            simpa using Real.rpow_le_rpow_of_exponent_ge hpx_pos hpx_le1 hlt.le
        exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hlt.le)) (Real.log_nonneg hS_ge1)
      · have hS_le1 : S ≤ 1 := by
          rw [← p.sum_toReal_eq_one]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rcases eq_or_ne (p x).toReal 0 with hpx | hpx
          · simp [hpx, Real.zero_rpow hr0.ne']
          · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hpx.symm
            have hpx_le1 : (p x).toReal ≤ 1 :=
              ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
            simpa using Real.rpow_le_rpow_of_exponent_ge hpx_pos hpx_le1 hgt.le
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hgt.le))
          (Real.log_nonpos hS_pos.le hS_le1)
    have hB_le : B ≤ Real.log n := (ENNReal.ofReal_le_ofReal_iff hlogn_nn).1 <| by
      simpa [pmfRenyiEntropy_fintype h0 h1 htop p, B, S, r] using pmfRenyiEntropy_le_log_card α p
    have hA_eq : (r - 1)⁻¹ * Real.log (S * (n : ℝ) ^ (r - 1)) = Real.log n - B := by
      have hnr_pos : 0 < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos _
      rw [Real.log_mul hS_pos.ne' hnr_pos.ne', Real.log_rpow hn_pos]
      have h1r : 1 - r = -(r - 1) := by ring
      dsimp [B]
      rw [h1r, inv_neg, neg_mul]
      field_simp [sub_ne_zero.2 hr1]
      ring
    rw [renyiDiv_of_ne h0 h1 htop, hhell,
      ENNReal.log_ofReal_of_pos (mul_pos hS_pos (Real.rpow_pos_of_pos hn_pos _)),
      ← EReal.coe_mul, EReal.real_coe_toENNReal, hA_eq,
      pmfRenyiEntropy_fintype h0 h1 htop p,
      ← ENNReal.ofReal_add (sub_nonneg.2 hB_le) hB_nn, sub_add_cancel]

/-- Concrete specialization of `renyiDiv_add_pmfRenyiEntropy_eq_log_card` to the normalized
counting measure $|X|^{-1} \cdot \mathrm{count}$ on a finite nonempty measurable singleton space. -/
theorem renyiDiv_inv_card_smul_count_add_pmfRenyiEntropy {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (α : ℝ≥0∞) (p : PMF X) :
    renyiDiv α p.toMeasure ((Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count) + pmfRenyiEntropy α p =
      ENNReal.ofReal (Real.log (Fintype.card X)) := by
  let U : Measure X := (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count
  have hU_prob : IsProbabilityMeasure U := ⟨by
    simp only [U, _root_.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩
  exact renyiDiv_add_pmfRenyiEntropy_eq_log_card α p fun x ↦ by simp [_root_.smul_apply]

end UniformBridge

/-! ### Sibson mutual information on general measurable spaces -/

section SibsonMutualInfo

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Sibson mutual information** $I_\alpha(\mu, \kappa)$ of extended order
$\alpha \in [0, \infty]$ between an input measure $\mu$ on $X$ and a kernel $\kappa$ from $X$ to
$Y$, defined as $\inf_{Q_Y} D_\alpha(\mu \otimes \kappa \Vert \mu \times Q_Y)$ over all
probability measures $Q_Y$ on $Y$. -/
noncomputable def sibsonMutualInfo (α : ℝ≥0∞) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) : ℝ≥0∞ :=
  sInf ((fun Q : Measure Y ↦ renyiDiv α (μ ⊗ₘ κ) (μ.prod Q)) ''
    {Q : Measure Y | IsProbabilityMeasure Q})

/-- Definitional unfolding of `sibsonMutualInfo` as the infimum of
$D_\alpha(\mu \otimes \kappa \Vert \mu \times Q)$ over output probability measures $Q$. -/
theorem sibsonMutualInfo_def (α : ℝ≥0∞) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) :
    sibsonMutualInfo α μ κ =
      sInf ((fun Q : Measure Y ↦ renyiDiv α (μ ⊗ₘ κ) (μ.prod Q)) ''
        {Q : Measure Y | IsProbabilityMeasure Q}) :=
  (rfl)

/-- Every candidate output probability measure $Q$ upper-bounds `sibsonMutualInfo`. -/
theorem sibsonMutualInfo_le_of_isProbabilityMeasure (α : ℝ≥0∞) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) (Q : Measure Y) [IsProbabilityMeasure Q] :
    sibsonMutualInfo α μ κ ≤ renyiDiv α (μ ⊗ₘ κ) (μ.prod Q) := by
  rw [sibsonMutualInfo_def]
  exact sInf_le ⟨Q, ‹IsProbabilityMeasure Q›, rfl⟩

/-- **Output-marginal upper bound on Sibson mutual information**: for an input probability measure
$\mu$ and Markov kernel $\kappa$,
$I_\alpha(\mu, \kappa) \le D_\alpha(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$. -/
theorem sibsonMutualInfo_le_renyiDiv_prod_comp (α : ℝ≥0∞) (μ : Measure X)
    [IsProbabilityMeasure μ] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] :
    sibsonMutualInfo α μ κ ≤ renyiDiv α (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) :=
  sibsonMutualInfo_le_of_isProbabilityMeasure α μ κ (κ ∘ₘ μ)

/-- Measure-theoretic independence $\mu \otimes \kappa = \mu \times (\kappa \circ \mu)$ implies
vanishing Sibson mutual information at every order $\alpha \in [0, \infty]$. -/
theorem sibsonMutualInfo_eq_zero_of_compProd_eq (α : ℝ≥0∞) {μ : Measure X}
    [IsProbabilityMeasure μ] {κ : ProbabilityTheory.Kernel X Y}
    [ProbabilityTheory.IsMarkovKernel κ] (h : μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ)) :
    sibsonMutualInfo α μ κ = 0 :=
  le_antisymm
    ((sibsonMutualInfo_le_renyiDiv_prod_comp α μ κ).trans_eq (by rw [← h, renyiDiv_self]))
    zero_le

/-- Sibson mutual information vanishes for any constant probability kernel `Kernel.const X ν` and
input probability measure $\mu$. -/
@[simp, grind =]
theorem sibsonMutualInfo_const (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    sibsonMutualInfo α μ (ProbabilityTheory.Kernel.const X ν) = 0 := by
  refine sibsonMutualInfo_eq_zero_of_compProd_eq α ?_
  have hcomp : ProbabilityTheory.Kernel.const X ν ∘ₘ μ = ν := by
    rw [← Measure.snd_compProd μ (ProbabilityTheory.Kernel.const X ν), Measure.compProd_const,
      Measure.snd_prod]
  rw [Measure.compProd_const, hcomp]

/-- **Order monotonicity of Sibson mutual information**: for an input probability measure $\mu$ and
Markov kernel $\kappa$, $\alpha \mapsto I_\alpha(\mu, \kappa)$ is monotone on $[0, \infty]$. -/
theorem sibsonMutualInfo_mono (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    Monotone (fun α : ℝ≥0∞ ↦ sibsonMutualInfo α μ κ) := by
  intro α β hαβ
  dsimp only
  rw [sibsonMutualInfo_def β]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  exact (sibsonMutualInfo_le_of_isProbabilityMeasure α μ κ Q).trans (renyiDiv_le_renyiDiv hαβ)

/-- Order monotonicity $I_\alpha(\mu, \kappa) \le I_\beta(\mu, \kappa)$ for $\alpha \le \beta$. -/
theorem sibsonMutualInfo_le_sibsonMutualInfo (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {α β : ℝ≥0∞} (hαβ : α ≤ β) :
    sibsonMutualInfo α μ κ ≤ sibsonMutualInfo β μ κ :=
  sibsonMutualInfo_mono μ κ hαβ

private lemma prob_le_add_symm {Ω : Type*} [MeasurableSpace Ω] {π R : Measure Ω}
    [IsProbabilityMeasure π] [IsProbabilityMeasure R] {δ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → π A ≤ R A + δ) {A : Set Ω} (hA : MeasurableSet A) :
    R A ≤ π A + δ := by
  refine (ENNReal.add_le_add_iff_right (measure_ne_top π Aᶜ)).1 ?_
  calc R A + π Aᶜ ≤ R A + (R Aᶜ + δ) := add_le_add le_rfl (h Aᶜ hA.compl)
    _ = (R A + R Aᶜ) + δ := (add_assoc _ _ _).symm
    _ = (π A + π Aᶜ) + δ := by
      rw [measure_add_measure_compl hA, measure_add_measure_compl hA, measure_univ, measure_univ]
    _ = (π A + δ) + π Aᶜ := by ac_rfl

private lemma prod_event_le_add {μ : Measure X} [IsProbabilityMeasure μ]
    {Q M : Measure Y} [SigmaFinite Q] [SigmaFinite M] {δ : ℝ≥0∞}
    (h : ∀ B, MeasurableSet B → Q B ≤ M B + δ) {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ.prod Q) E ≤ (μ.prod M) E + δ := by
  rw [Measure.prod_apply hE, Measure.prod_apply hE]
  exact (lintegral_mono fun x ↦ h _ (measurable_prodMk_left hE)).trans_eq
    (by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one])

private lemma compProd_prod_event_bounds {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel κ]
    {Q : Measure Y} [IsProbabilityMeasure Q] {δ : ℝ≥0∞}
    (htv : etvDist (μ ⊗ₘ κ) (μ.prod Q) ≤ 2 * δ) {E : Set (X × Y)} (hE : MeasurableSet E) :
    (μ ⊗ₘ κ) E ≤ (μ.prod (κ ∘ₘ μ)) E + 2 * δ ∧
      (μ.prod (κ ∘ₘ μ)) E ≤ (μ ⊗ₘ κ) E + 2 * δ := by
  have hfwd := (etvDist_le_two_mul_iff (by simp)).1 htv
  have hbwd := fun A (hA : MeasurableSet A) ↦ prob_le_add_symm hfwd hA
  have hsnd_κ : ∀ B, MeasurableSet B → (κ ∘ₘ μ) B ≤ Q B + δ := fun B hB ↦ by
    rw [← Measure.snd_compProd μ κ, Measure.snd_apply hB,
      ← Measure.snd_prod (μ := μ) (ν := Q), Measure.snd_apply hB]
    exact hfwd _ (measurable_snd hB)
  have hsnd_Q : ∀ B, MeasurableSet B → Q B ≤ (κ ∘ₘ μ) B + δ := fun B hB ↦ by
    rw [← Measure.snd_compProd μ κ, Measure.snd_apply hB,
      ← Measure.snd_prod (μ := μ) (ν := Q), Measure.snd_apply hB]
    exact hbwd _ (measurable_snd hB)
  refine ⟨(hfwd E hE).trans ((add_le_add_left (prod_event_le_add hsnd_Q hE) δ).trans_eq
      (by rw [add_assoc, ← two_mul])),
    (prod_event_le_add hsnd_κ hE).trans ((add_le_add_left (hbwd E hE) δ).trans_eq
      (by rw [add_assoc, ← two_mul]))⟩

/-- **Measure-theoretic independence characterization of Sibson mutual information**: for an input
probability measure $\mu$, Markov kernel $\kappa$, and any positive extended order
$\alpha \in (0, \infty]$, $I_\alpha(\mu, \kappa) = 0$ if and only if
$\mu \otimes \kappa = \mu \times (\kappa \circ \mu)$. -/
theorem sibsonMutualInfo_eq_zero_iff {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel κ]
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    sibsonMutualInfo α μ κ = 0 ↔ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) := by
  refine ⟨fun h0 ↦ ?_, sibsonMutualInfo_eq_zero_of_compProd_eq α⟩
  let r : ℝ := if α = ∞ then 1 / 2 else min α.toReal (1 / 2)
  have hr₀ : 0 < r := by
    dsimp [r]; split_ifs with htop
    · norm_num
    · exact lt_min (ENNReal.toReal_pos hα htop) (by norm_num)
  have hr₁ : r ≤ 1 / 2 := by dsimp [r]; split_ifs <;> [exact le_rfl; exact min_le_right _ _]
  have hr_le : ENNReal.ofReal r ≤ α := by
    dsimp [r]; split_ifs with htop
    · rw [htop]; exact le_top
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal htop)
  let c : ℝ≥0∞ := ENNReal.ofReal (r / (1 - r))
  have hc_pos : 0 < c := ENNReal.ofReal_pos.2 (div_pos hr₀ (by linarith))
  have hpair : ∀ {E : Set (X × Y)}, MeasurableSet E → ∀ ε : ℝ≥0, 0 < ε →
      (μ ⊗ₘ κ) E ≤ (μ.prod (κ ∘ₘ μ)) E + ε ∧ (μ.prod (κ ∘ₘ μ)) E ≤ (μ ⊗ₘ κ) E + ε := by
    intro E hE ε hε
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
    have hδ : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
    have hlt : sibsonMutualInfo α μ κ < c * δ ^ 2 := by
      rw [h0]; exact ENNReal.mul_pos hc_pos.ne' (ENNReal.pow_pos hδ 2).ne'
    rw [sibsonMutualInfo_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_lt⟩ := hlt
    have : IsProbabilityMeasure Q := hQ
    have htv_sq : c * (etvDist (μ ⊗ₘ κ) (μ.prod Q) / 2) ^ 2 < c * δ ^ 2 :=
      ((mul_etvDist_div_two_sq_le_renyiDiv_ofReal hr₀ hr₁).trans
        (renyiDiv_le_renyiDiv hr_le)).trans_lt hQ_lt
    have hdiv_le : etvDist (μ ⊗ₘ κ) (μ.prod Q) / 2 ≤ δ := by
      by_contra! hgt
      exact (htv_sq.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left hgt.le 2) zero_le)).false
    have htv : etvDist (μ ⊗ₘ κ) (μ.prod Q) ≤ 2 * δ := by
      calc etvDist (μ ⊗ₘ κ) (μ.prod Q)
          = 2 * (etvDist (μ ⊗ₘ κ) (μ.prod Q) / 2) :=
            (ENNReal.mul_div_cancel' (by simp) (by simp)).symm
        _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hdiv_le zero_le
    have h2δ : 2 * δ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel' (by simp) (by simp)
    simpa [h2δ] using compProd_prod_event_bounds htv hE
  ext E hE
  exact le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ (hpair hE ε hε).1)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ (hpair hE ε hε).2)

end SibsonMutualInfo

/-! ### Kullback–Leibler Pythagorean decomposition at order $\alpha = 1$ -/

section KLPythagorean

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma fitLaw_prod_snd (μ : Measure X) [IsProbabilityMeasure μ] (Q M : Measure Y)
    [IsProbabilityMeasure Q] [IsFiniteMeasure M] (hac : M ≪ Q) :
    (μ.prod Q).fitLaw Prod.snd M = μ.prod M := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hmap : (μ.prod Q).map Prod.snd = Q := Measure.snd_prod
  rw [Measure.fitLaw_def, hmap, withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
    lintegral_prod (f := fun ω : X × Y ↦ M.rnDeriv Q ω.2) (by fun_prop)]
  simp_rw [Measure.setLIntegral_rnDeriv' hac ht]
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- **Kullback–Leibler Pythagorean decomposition for Sibson mutual information at $\alpha = 1$**:
on arbitrary measurable spaces $X$ and $Y$, for any input probability measure $\mu$, Markov kernel
$\kappa$, and output probability measure $Q$,
$D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times Q) =
  D_{\mathrm{KL}}(\kappa \circ \mu \Vert Q) +
  D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$. -/
theorem klDiv_compProd_prod_eq_add (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    klDiv (μ ⊗ₘ κ) (μ.prod Q) =
      klDiv (κ ∘ₘ μ) Q + klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  have hσ : (μ ⊗ₘ κ).map Prod.snd = κ ∘ₘ μ := Measure.snd_compProd μ κ
  have hπ : (μ.prod Q).map Prod.snd = Q := Measure.snd_prod
  rw [TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw measurable_snd hσ, hπ]
  by_cases hac : (κ ∘ₘ μ) ≪ Q
  · rw [fitLaw_prod_snd μ Q (κ ∘ₘ μ) hac]
  · simp [klDiv_of_not_ac hac]

/-- **Sibson mutual information at order $\alpha = 1$ equals Shannon mutual information**: on
arbitrary measurable spaces, $I_1(\mu, \kappa) =
  D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$. -/
theorem sibsonMutualInfo_one_eq_klDiv (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    sibsonMutualInfo 1 μ κ = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  refine le_antisymm ?_ ?_
  · simpa [renyiDiv_one] using sibsonMutualInfo_le_renyiDiv_prod_comp 1 μ κ
  · rw [sibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ
    dsimp only
    rw [renyiDiv_one, klDiv_compProd_prod_eq_add μ κ Q]
    exact le_add_self

/-- **Unique attainment of $I_1(\mu, \kappa)$ under finite Shannon mutual information**: when
$D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu)) < \infty$, an output
probability measure $Q$ attains $I_1(\mu, \kappa)$ if and only if $Q = \kappa \circ \mu$. -/
theorem klDiv_compProd_prod_eq_sibsonMutualInfo_one_iff {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel κ]
    (hfin : klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) ≠ ∞) (Q : Measure Y) [IsProbabilityMeasure Q] :
    klDiv (μ ⊗ₘ κ) (μ.prod Q) = sibsonMutualInfo 1 μ κ ↔ Q = κ ∘ₘ μ := by
  rw [klDiv_compProd_prod_eq_add μ κ Q, sibsonMutualInfo_one_eq_klDiv μ κ]
  nth_rw 2 [← zero_add (klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)))]
  rw [ENNReal.add_left_inj hfin, klDiv_eq_zero_iff, eq_comm]

end KLPythagorean

/-! ### Finite-alphabet Sibson–Pythagorean identity and tilted output measure -/

section FiniteSibsonDefs

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]

/-- **Sibson partition function**
$Z_\alpha(\mu, \kappa) =
  \sum_{y \in Y} (\sum_{x \in X} \mu(\{x\}) \kappa(x, \{y\})^\alpha)^{1/\alpha}$
on finite measurable spaces. -/
noncomputable def sibsonPartition (α : ℝ) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) : ℝ :=
  ∑ y : Y, (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹

/-- Definitional unfolding of the finite-alphabet Sibson partition function `sibsonPartition`. -/
theorem sibsonPartition_def (α : ℝ) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) :
    sibsonPartition α μ κ =
      ∑ y : Y, (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹ :=
  (rfl)

/-- **Sibson tilted output measure** $Q_Y^*$ on $Y$, assigning singleton mass
$Z_\alpha^{-1} (\sum_{x \in X} \mu(\{x\}) \kappa(x, \{y\})^\alpha)^{1/\alpha}$ to each $y \in Y$. -/
noncomputable def sibsonTiltedMeasure (α : ℝ) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) : Measure Y :=
  Measure.sum fun y : Y ↦ ENNReal.ofReal
    ((sibsonPartition α μ κ)⁻¹ *
      (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹) • Measure.dirac y

/-- Definitional unfolding of the finite-alphabet Sibson tilted output measure
`sibsonTiltedMeasure`. -/
theorem sibsonTiltedMeasure_def (α : ℝ) (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) :
    sibsonTiltedMeasure α μ κ =
      Measure.sum fun y : Y ↦ ENNReal.ofReal
        ((sibsonPartition α μ κ)⁻¹ *
          (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹) • Measure.dirac y :=
  (rfl)

/-- Singleton evaluation of the Sibson tilted output measure `sibsonTiltedMeasure α μ κ {y}`. -/
@[simp, grind =]
theorem sibsonTiltedMeasure_singleton [MeasurableSingletonClass Y]
    (α : ℝ) (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) (y : Y) :
    sibsonTiltedMeasure α μ κ {y} =
      ENNReal.ofReal ((sibsonPartition α μ κ)⁻¹ *
        (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹) := by
  classical
  rw [sibsonTiltedMeasure_def, Measure.sum_apply _ (measurableSet_singleton y),
    tsum_eq_single y fun y' hy' ↦ by
      simp [_root_.smul_apply, Measure.dirac_apply' y' (measurableSet_singleton y), hy'.symm]]
  simp [_root_.smul_apply, Measure.dirac_apply' y (measurableSet_singleton y)]

end FiniteSibsonDefs

section FiniteSibsonPythagorean

private lemma exists_singleton_toReal_pos {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ ω : Ω, 0 < (μ {ω}).toReal := by
  cases nonempty_fintype Ω
  have hsum : ∑ ω : Ω, (μ {ω}).toReal = 1 := by
    have h1 : ∑ ω : Ω, μ {ω} = 1 := by rw [sum_measure_singleton]; simp
    rw [← ENNReal.toReal_sum fun ω _ ↦ measure_ne_top μ _, h1, ENNReal.toReal_one]
  by_contra! hle
  have h0 : ∑ ω : Ω, (μ {ω}).toReal = 0 :=
    Finset.sum_eq_zero fun ω _ ↦ le_antisymm (hle ω) ENNReal.toReal_nonneg
  linarith

private lemma ac_iff_forall_singleton {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (π R : Measure Ω) :
    π ≪ R ↔ ∀ ω : Ω, R {ω} = 0 → π {ω} = 0 :=
  ⟨fun h ω h0 ↦ h h0, fun h ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun ω hω ↦
      h ω (measure_mono_null
        (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hω)) hs)⟩

private lemma hellingerIntegral_eq_ofReal_sum_ite {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (π R : Measure Ω) [IsFiniteMeasure π] [IsFiniteMeasure R]
    {α : ℝ} (hα : 0 < α) (hcond : α ≤ 1 ∨ π ≪ R) :
    hellingerIntegral α π R = ENNReal.ofReal
      (∑ ω : Ω, if R {ω} = 0 then 0 else (π {ω}).toReal ^ α * (R {ω}).toReal ^ (1 - α)) := by
  have hint : hellingerIntegral α π R = ∫⁻ ω, π.rnDeriv R ω ^ α ∂R := by
    rcases le_or_gt α 1 with hle | hgt
    · exact hellingerIntegral_of_pos_of_le_one hα hle π R
    · exact hellingerIntegral_of_one_lt_of_ac hgt (hcond.resolve_left (not_le.2 hgt))
  rw [hint, lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ by
    split_ifs <;> positivity]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hR0 : R {ω} = 0
  · simp [hR0]
  · simp only [hR0, ↓reduceIte]
    have hRtop : R {ω} ≠ ∞ := measure_ne_top R _
    have hπtop : π {ω} ≠ ∞ := measure_ne_top π _
    have ha : 0 ≤ (π {ω}).toReal := ENNReal.toReal_nonneg
    have hb : 0 < (R {ω}).toReal := ENNReal.toReal_pos hR0 hRtop
    rw [Measure.rnDeriv_eq_measure_singleton_div hR0 hRtop]
    have hdiv : π {ω} / R {ω} = ENNReal.ofReal ((π {ω}).toReal / (R {ω}).toReal) := by
      rw [ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_toReal hπtop, ENNReal.ofReal_toReal hRtop]
    have hR_eq : R {ω} = ENNReal.ofReal (R {ω}).toReal := (ENNReal.ofReal_toReal hRtop).symm
    rw [hdiv, ENNReal.ofReal_rpow_of_nonneg (div_nonneg ha hb.le) hα.le]
    conv_lhs => rhs; rw [hR_eq]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ha hb.le) α)]
    congr 1
    rw [Real.div_rpow ha hb.le, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.rpow_neg hb.le]
    nth_rw 2 [← Real.rpow_one (R {ω}).toReal]
    rw [← Real.rpow_add hb, neg_add_eq_sub]

private lemma compProd_singleton {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [SFinite μ] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsSFiniteKernel κ] (p : X × Y) :
    (μ ⊗ₘ κ) {p} = μ {p.1} * κ p.1 {p.2} := by
  cases nonempty_fintype X
  rcases p with ⟨x, y⟩
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  simp [mul_comm]

/-- On finite measurable singleton spaces, Shannon mutual information
$D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$ is always finite. -/
theorem klDiv_compProd_prod_comp_ne_top {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) ≠ ∞ := by
  cases nonempty_fintype X
  refine klDiv_ne_top_iff.2 ⟨(ac_iff_forall_singleton _ _).2 fun ⟨x, y⟩ h0 ↦ ?_,
    Integrable.of_finite⟩
  rw [compProd_singleton]
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at h0
  rcases h0 with hμ0 | hcomp0
  · simp [hμ0]
  · rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton y),
      tsum_fintype, Finset.sum_eq_zero_iff] at hcomp0
    simpa [_root_.smul_apply, smul_eq_mul] using hcomp0 x (Finset.mem_univ x)

/-- **Unconditional finite-alphabet unique attainment at $\alpha = 1$**: on finite measurable
singleton spaces, $D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times Q) = I_1(\mu, \kappa)$ if
and only if $Q = \kappa \circ \mu$. -/
theorem klDiv_compProd_prod_eq_sibsonMutualInfo_one_iff_of_finite {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    klDiv (μ ⊗ₘ κ) (μ.prod Q) = sibsonMutualInfo 1 μ κ ↔ Q = κ ∘ₘ μ :=
  klDiv_compProd_prod_eq_sibsonMutualInfo_one_iff (klDiv_compProd_prod_comp_ne_top μ κ) Q

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Strict positivity $Z_\alpha(\mu, \kappa) > 0$ of the Sibson partition function on finite
measurable singleton spaces. -/
theorem sibsonPartition_pos (α : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    0 < sibsonPartition α μ κ := by
  obtain ⟨x₀, hx₀⟩ := exists_singleton_toReal_pos μ
  obtain ⟨y₀, hy₀⟩ := exists_singleton_toReal_pos (κ x₀)
  have hinner : 0 < ∑ x : X, (μ {x}).toReal * (κ x {y₀}).toReal ^ α :=
    (mul_pos hx₀ (Real.rpow_pos_of_pos hy₀ α)).trans_le
      (Finset.single_le_sum (f := fun x : X ↦ (μ {x}).toReal * (κ x {y₀}).toReal ^ α)
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg ENNReal.toReal_nonneg α)) (Finset.mem_univ x₀))
  rw [sibsonPartition_def]
  exact (Real.rpow_pos_of_pos hinner α⁻¹).trans_le
    (Finset.single_le_sum
      (f := fun y : Y ↦ (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹)
      (fun _ _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹) (Finset.mem_univ y₀))

/-- The Sibson tilted output measure $Q_Y^*$ is a probability measure on $Y$. -/
theorem isProbabilityMeasure_sibsonTiltedMeasure (α : ℝ) (μ : Measure X)
    [IsProbabilityMeasure μ] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] :
    IsProbabilityMeasure (sibsonTiltedMeasure α μ κ) := ⟨by
  have hZ : 0 < sibsonPartition α μ κ := sibsonPartition_pos α μ κ
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp_rw [sibsonTiltedMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (inv_nonneg.2 hZ.le)
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹),
    ← Finset.mul_sum, ← sibsonPartition_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]⟩

private lemma hellingerIntegral_compProd_prod_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (Q : Measure Y) [IsProbabilityMeasure Q] {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (μ ⊗ₘ κ) (μ.prod Q) =
      ENNReal.ofReal (sibsonPartition α μ κ ^ α) *
        hellingerIntegral α (sibsonTiltedMeasure α μ κ) Q := by
  let Qstar : Measure Y := sibsonTiltedMeasure α μ κ
  have hQstar_prob : IsProbabilityMeasure Qstar := isProbabilityMeasure_sibsonTiltedMeasure α μ κ
  set Z : ℝ := sibsonPartition α μ κ
  have hZ : 0 < Z := sibsonPartition_pos α μ κ
  have hZa : 0 < Z ^ α := Real.rpow_pos_of_pos hZ α
  have hQstar_zero : ∀ y : Y, Qstar {y} = 0 ↔ ∀ x : X, μ {x} * κ x {y} = 0 := fun y ↦ by
    rw [show Qstar {y} = sibsonTiltedMeasure α μ κ {y} from rfl, sibsonTiltedMeasure_singleton,
      ENNReal.ofReal_eq_zero]
    have hZinv_pos : 0 < Z⁻¹ := inv_pos.2 hZ
    have hsum_nn : 0 ≤ ∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg ENNReal.toReal_nonneg α)
    have hrpow_nn : 0 ≤ (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹ :=
      Real.rpow_nonneg hsum_nn α⁻¹
    have hlhs : Z⁻¹ * (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹ ≤ 0 ↔
        ∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α = 0 := by
      refine ⟨fun hle ↦ ?_, fun h0 ↦ by simp [h0, Real.zero_rpow (inv_ne_zero hα.ne')]⟩
      have hmul0 := le_antisymm hle (mul_nonneg hZinv_pos.le hrpow_nn)
      have hr0 := (mul_eq_zero.1 hmul0).resolve_left hZinv_pos.ne'
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hsum_nn (Ne.symm hne)) α⁻¹).ne' hr0
    rw [hlhs, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)]
    refine ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
    · rcases mul_eq_zero.1 (h x (Finset.mem_univ x)) with hμ0 | hκ0
      · have h0 : μ {x} = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hμ0).resolve_right (measure_ne_top μ _)
        simp [h0]
      · have hκr0 : (κ x {y}).toReal = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos
            (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)) α).ne' hκ0
        have h0 : κ x {y} = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hκr0).resolve_right (measure_ne_top _ _)
        simp [h0]
    · rcases mul_eq_zero.1 (h x) with hμ0 | hκ0
      · simp [hμ0]
      · simp [hκ0, Real.zero_rpow hα.ne']
  have hac_iff : (μ ⊗ₘ κ) ≪ μ.prod Q ↔ Qstar ≪ Q := by
    rw [ac_iff_forall_singleton, ac_iff_forall_singleton]
    refine ⟨fun h y hQy ↦ (hQstar_zero y).2 fun x ↦ ?_, fun h ⟨x, y⟩ hxy ↦ ?_⟩
    · simpa [compProd_singleton] using h (x, y) (by simp [← Set.singleton_prod_singleton, hQy])
    · rw [compProd_singleton]
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hxy
      rcases hxy with hμ0 | hQy
      · simp [hμ0]
      · exact (hQstar_zero y).1 (h y hQy) x
  by_cases hcond : α ≤ 1 ∨ Qstar ≪ Q
  · have hcond_prod : α ≤ 1 ∨ (μ ⊗ₘ κ) ≪ μ.prod Q := hcond.imp_right hac_iff.2
    rw [hellingerIntegral_eq_ofReal_sum_ite (μ ⊗ₘ κ) (μ.prod Q) hα hcond_prod,
      hellingerIntegral_eq_ofReal_sum_ite Qstar Q hα hcond,
      ← ENNReal.ofReal_mul hZa.le, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hQy : Q {y} = 0
    · simp [← Set.singleton_prod_singleton, hQy]
    · simp only [hQy, ↓reduceIte]
      have hQstar_pow : Z ^ α * (Qstar {y}).toReal ^ α =
          ∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α := by
        have hsy_nn : 0 ≤ ∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α :=
          Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        have htr : (Qstar {y}).toReal =
            Z⁻¹ * (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹ := by
          rw [show Qstar {y} = sibsonTiltedMeasure α μ κ {y} from rfl,
            sibsonTiltedMeasure_singleton,
            ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hZ.le) (Real.rpow_nonneg hsy_nn α⁻¹))]
        rw [htr, ← Real.mul_rpow hZ.le (mul_nonneg (inv_nonneg.2 hZ.le)
          (Real.rpow_nonneg hsy_nn α⁻¹)), ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul,
          ← Real.rpow_mul hsy_nn, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      rw [← mul_assoc, hQstar_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [compProd_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod]
      by_cases hμx : μ {x} = 0
      · simp [hμx]
      · have hprod0 : ¬ μ {x} * Q {y} = 0 := mul_ne_zero hμx hQy
        simp only [hprod0, ↓reduceIte, ENNReal.toReal_mul]
        have hμx_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hμx (measure_ne_top μ _)
        rw [Real.mul_rpow hμx_pos.le ENNReal.toReal_nonneg,
          Real.mul_rpow hμx_pos.le ENNReal.toReal_nonneg]
        calc
          ((μ {x}).toReal ^ α * (κ x {y}).toReal ^ α) *
              ((μ {x}).toReal ^ (1 - α) * (Q {y}).toReal ^ (1 - α)) =
            ((μ {x}).toReal ^ α * (μ {x}).toReal ^ (1 - α)) *
              (κ x {y}).toReal ^ α * (Q {y}).toReal ^ (1 - α) := by ring
          _ = (μ {x}).toReal * (κ x {y}).toReal ^ α * (Q {y}).toReal ^ (1 - α) := by
            rw [← Real.rpow_add hμx_pos, add_sub_cancel, Real.rpow_one]
  · push Not at hcond
    obtain ⟨hgt, hnotac⟩ := hcond
    have hnotac_prod : ¬ (μ ⊗ₘ κ) ≪ μ.prod Q := mt hac_iff.1 hnotac
    rw [hellingerIntegral_of_one_lt_of_not_ac hgt hnotac_prod,
      hellingerIntegral_of_one_lt_of_not_ac hgt hnotac,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hZa).ne']

/-- **Exact finite-alphabet Sibson–Pythagorean decomposition**: for every $\alpha > 0$ with
$\alpha \ne 1$ and every output probability measure $Q$ on $Y$,
$D_\alpha(\mu \otimes \kappa \Vert \mu \times Q) =
  D_\alpha(Q_Y^* \Vert Q) + \frac{\alpha}{\alpha - 1}\log Z_\alpha$. -/
theorem renyiDiv_compProd_prod_eq_add_sibson (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (Q : Measure Y) [IsProbabilityMeasure Q] :
    renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q) =
      renyiDiv (ENNReal.ofReal α) (sibsonTiltedMeasure α μ κ) Q +
        ENNReal.ofReal (α / (α - 1) * Real.log (sibsonPartition α μ κ)) := by
  let Qstar : Measure Y := sibsonTiltedMeasure α μ κ
  have hQstar_prob : IsProbabilityMeasure Qstar := isProbabilityMeasure_sibsonTiltedMeasure α μ κ
  set Z : ℝ := sibsonPartition α μ κ
  have hZ : 0 < Z := sibsonPartition_pos α μ κ
  have hZa : 0 < Z ^ α := Real.rpow_pos_of_pos hZ α
  have hself : ENNReal.ofReal (Z ^ α) = hellingerIntegral α (μ ⊗ₘ κ) (μ.prod Qstar) := by
    have h := hellingerIntegral_compProd_prod_eq μ κ Qstar hα₀
    simpa [Qstar, Z, hellingerIntegral_self Qstar hα₀.le] using h.symm
  have hI_nn : 0 ≤ α / (α - 1) * Real.log Z := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hZa_le1 : Z ^ α ≤ 1 := ENNReal.ofReal_le_one.1
        (hself.le.trans (hellingerIntegral_le_one hlt.le))
      have hlogZ_np : Real.log Z ≤ 0 := by
        have h := Real.log_nonpos hZa.le hZa_le1
        rw [Real.log_rpow hZ] at h
        exact nonpos_of_mul_nonpos_right h hα₀
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hlt.le)) hlogZ_np
    · have hZa_ge1 : 1 ≤ Z ^ α := ENNReal.one_le_ofReal.1
        ((one_le_hellingerIntegral hgt).trans_eq hself.symm)
      have hlogZ_nn : 0 ≤ Real.log Z := by
        have h := Real.log_nonneg hZa_ge1
        rw [Real.log_rpow hZ] at h
        exact nonneg_of_mul_nonneg_right h hα₀
      exact mul_nonneg (div_nonneg hα₀.le (sub_nonneg.2 hgt.le)) hlogZ_nn
  rw [renyiDiv_ofReal hα₀ hα₁, renyiDiv_ofReal hα₀ hα₁,
    hellingerIntegral_compProd_prod_eq μ κ Q hα₀, ENNReal.log_mul_add,
    ENNReal.log_ofReal_of_pos hZa, Real.log_rpow hZ]
  let c : ℝ := (α - 1)⁻¹
  let r : ℝ := α * Real.log Z
  have hc_distrib : ∀ L : EReal,
      (α < 1 ∧ L ≤ 0 ∨ 1 < α ∧ 0 ≤ L) →
        0 ≤ (c : EReal) * L ∧
          (c : EReal) * ((r : EReal) + L) = (c : EReal) * L + ((c * r : ℝ) : EReal) := by
    intro L
    induction L with
    | bot =>
      rintro (⟨hlt, _⟩ | ⟨_, hge⟩)
      · have hc_neg : c < 0 := inv_lt_zero.2 (sub_lt_zero.2 hlt)
        have hbot : (r : EReal) + ⊥ = ⊥ := rfl
        rw [hbot, EReal.coe_mul_bot_of_neg hc_neg]
        exact ⟨le_top, (EReal.top_add_coe (c * r)).symm⟩
      · exact absurd hge (by simp)
    | coe x =>
      intro hcase
      refine ⟨?_, ?_⟩
      · rw [← EReal.coe_mul, EReal.coe_nonneg]
        rcases hcase with ⟨hlt, hle⟩ | ⟨hgt, hge⟩
        · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hlt.le))
            (EReal.coe_nonpos.1 hle)
        · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hgt.le)) (EReal.coe_nonneg.1 hge)
      · rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
    | top =>
      rintro (⟨_, hle⟩ | ⟨hgt, _⟩)
      · exact absurd hle (by simp)
      · have hc_pos : 0 < c := inv_pos.2 (sub_pos.2 hgt)
        rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc_pos]
        exact ⟨le_top, (EReal.top_add_coe (c * r)).symm⟩
  have hL_cond : α < 1 ∧ ENNReal.log (hellingerIntegral α Qstar Q) ≤ 0 ∨
      1 < α ∧ 0 ≤ ENNReal.log (hellingerIntegral α Qstar Q) :=
    (lt_or_gt_of_ne hα₁).imp
      (fun hlt ↦ ⟨hlt, ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one hlt.le)⟩)
      (fun hgt ↦ ⟨hgt, ENNReal.zero_le_log_iff.2 (one_le_hellingerIntegral hgt)⟩)
  obtain ⟨hcL_nn, hdistrib⟩ := hc_distrib (ENNReal.log (hellingerIntegral α Qstar Q)) hL_cond
  have hcr_eq : c * r = α / (α - 1) * Real.log Z := by dsimp [c, r]; ring
  rw [hdistrib, hcr_eq, EReal.toENNReal_add hcL_nn (EReal.coe_nonneg.2 hI_nn),
    EReal.real_coe_toENNReal]

/-- **Closed-form Sibson mutual information on finite spaces**: for $\alpha > 0$ with
$\alpha \ne 1$, $I_\alpha(\mu, \kappa) = \frac{\alpha}{\alpha - 1}\log Z_\alpha(\mu, \kappa)$. -/
theorem sibsonMutualInfo_ofReal_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    sibsonMutualInfo (ENNReal.ofReal α) μ κ =
      ENNReal.ofReal (α / (α - 1) * Real.log (sibsonPartition α μ κ)) := by
  let Qstar : Measure Y := sibsonTiltedMeasure α μ κ
  have hQstar_prob : IsProbabilityMeasure Qstar := isProbabilityMeasure_sibsonTiltedMeasure α μ κ
  refine le_antisymm ?_ ?_
  · refine (sibsonMutualInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α) μ κ Qstar).trans_eq ?_
    rw [renyiDiv_compProd_prod_eq_add_sibson μ κ hα₀ hα₁ Qstar, renyiDiv_self, zero_add]
  · rw [sibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ
    dsimp only
    rw [renyiDiv_compProd_prod_eq_add_sibson μ κ hα₀ hα₁ Q]
    exact le_add_self

/-- **Unique attainment of $I_\alpha(\mu, \kappa)$ at the Sibson tilted output measure**: on finite
measurable singleton spaces, for $\alpha > 0$ with $\alpha \ne 1$, an output probability measure
$Q$ attains $I_\alpha(\mu, \kappa)$ if and only if $Q = Q_Y^*$. -/
theorem renyiDiv_compProd_prod_eq_sibsonMutualInfo_iff (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (Q : Measure Y) [IsProbabilityMeasure Q] :
    renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q) =
      sibsonMutualInfo (ENNReal.ofReal α) μ κ ↔ Q = sibsonTiltedMeasure α μ κ := by
  have hQstar_prob : IsProbabilityMeasure (sibsonTiltedMeasure α μ κ) :=
    isProbabilityMeasure_sibsonTiltedMeasure α μ κ
  rw [renyiDiv_compProd_prod_eq_add_sibson μ κ hα₀ hα₁ Q, sibsonMutualInfo_ofReal_eq μ κ hα₀ hα₁]
  nth_rw 2 [← zero_add (ENNReal.ofReal (α / (α - 1) * Real.log (sibsonPartition α μ κ)))]
  rw [ENNReal.add_left_inj ENNReal.ofReal_ne_top,
    renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 hα₀).ne', eq_comm]

end FiniteSibsonPythagorean

/-! ### Non-vacuity witnesses on `Bool` -/

section BoolWitnesses

/-- Independent constant-kernel witness on `Bool`: a probability measure $\mu$ and constant Markov
kernel $\kappa : \mathrm{Bool} \to \mathrm{Bool}$ with $I_\alpha(\mu, \kappa) = 0$ for all
$\alpha \in [0, \infty]$. -/
theorem exists_bool_sibsonMutualInfo_eq_zero :
    ∃ (μ : Measure Bool) (κ : ProbabilityTheory.Kernel Bool Bool),
      IsProbabilityMeasure μ ∧ ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ α : ℝ≥0∞, sibsonMutualInfo α μ κ = 0 := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  exact ⟨μ, ProbabilityTheory.Kernel.const Bool (Measure.dirac true), hμ, inferInstance,
    fun α ↦ sibsonMutualInfo_const α μ (Measure.dirac true)⟩

/-- Noiseless identity-kernel witness on `Bool`: under the uniform input distribution $\mu$ on
`Bool`, the identity Markov kernel `Kernel.id` satisfies
$I_2(\mu, \mathrm{id}) = \log 2 \in (0, \infty)$. -/
theorem exists_bool_sibsonMutualInfo_id_pos_lt_top :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ (∀ b : Bool, μ {b} = 2⁻¹) ∧
      sibsonMutualInfo 2 μ ProbabilityTheory.Kernel.id = ENNReal.ofReal (Real.log 2) ∧
      0 < sibsonMutualInfo 2 μ ProbabilityTheory.Kernel.id ∧
      sibsonMutualInfo 2 μ ProbabilityTheory.Kernel.id < ∞ := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμ_sing : ∀ b : Bool, μ {b} = 2⁻¹ := by
    intro b; cases b <;> simp [μ]
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hZ : sibsonPartition 2 μ ProbabilityTheory.Kernel.id = Real.sqrt 2 := by
    rw [sibsonPartition_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      hμ_sing true, hμ_sing false]
    simp only [ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton _), mem_singleton_iff,
      Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      indicator_of_mem, indicator_of_notMem, Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero,
      show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num]
    have hsq : (2 * ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ))) ^ 2 = 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hnn : 0 ≤ 2 * ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) := by positivity
    have hval : ((2⁻¹ * (1 : ℝ) ^ (2 : ℝ) + 2⁻¹ * (0 : ℝ) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)) +
        ((2⁻¹ * (0 : ℝ) ^ (2 : ℝ) + 2⁻¹ * (1 : ℝ) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)) =
        2 * ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) := by norm_num; ring
    rw [hval, ← Real.sqrt_sq hnn, hsq]
  have hI2 : sibsonMutualInfo 2 μ ProbabilityTheory.Kernel.id = ENNReal.ofReal (Real.log 2) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, sibsonMutualInfo_ofReal_eq μ ProbabilityTheory.Kernel.id zero_lt_two (by norm_num),
      hZ, Real.log_sqrt zero_le_two]
    congr 1; ring
  exact ⟨μ, hμ, hμ_sing, hI2,
    hI2 ▸ ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
    hI2 ▸ ENNReal.ofReal_lt_top⟩

end BoolWitnesses

end InformationTheory
