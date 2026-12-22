module

public import PaperLib.InformationTheory.RenyiCapacity.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Endpoint Rényi Capacities and Fractional Packing Duality

This module evaluates the channel Sibson mutual information $I_\alpha(p, W)$ and Rényi channel
capacity $R_\alpha(W)$ at the three boundary and critical orders $\alpha \in \{1, \infty, 0\}$ and
establishes Shannon–Lovász–Csiszár–Körner hypergraph linear-programming duality at order zero:

1. **Order $\alpha = 1$**: $I_1(p, W) = I_{\mathrm{nat}}(p, W) = (\log 2)\, I(p, W)$, the
   Kullback–Leibler Pythagorean decomposition
   $D_1(p \ltimes W \Vert p \times q) = D_1(p W \Vert q) + I_{\mathrm{nat}}(p, W)$ with unique
   attainment at $q = p W$, and equality $R_1(W) = C_{\mathrm{nat}}(W) = (\log 2)\, C(W)$ with
   simplex attainment.
2. **Order $\alpha = \infty$**:
   $I_\infty(p, W) = \log \sum_{y \in Y} \max_{x \in \mathrm{supp}(p)} W(y \mid x)$,
   unique attainment at the tilted output distribution `sibsonInfTiltedPMF p W`, and closed-form
   capacity $R_\infty(W) = \log \sum_{y \in Y} \max_{x \in X} W(y \mid x)$ attained by every
   strictly positive input distribution.
3. **Order $\alpha = 0$ and Fractional Packing Duality**: $I_0(p, W) = -\log \max_{y \in Y} w_p(y)$
   where $w_p(y) = \sum_{x : W(y \mid x) > 0} p(x)$, simplex continuity, the minimax formula
   $R_0(W) = -\log \min_{p \in \mathrm{PMF}(X)} \max_{y \in Y} w_p(y)$, strong LP duality
   $\alpha(W) \le \alpha^*(W) = \tau^*(W) \le \chi_{\mathrm{cov}}(W) \le |Y|$ proved via
   Hahn–Banach hyperplane separation in `EuclideanSpace ℝ Y`, the logarithmic identifications
   $R_0(W) = \log \alpha^*(W) = \log \tau^*(W)$, and positivity criteria for $R_0(W) > 0$.

## Main declarations

- `InformationTheory.channelSibsonMutualInfo_one_eq_channelMutualInfoNat`,
  `InformationTheory.channelSibsonMutualInfo_one_eq_log_two_mul`,
  `InformationTheory.renyiDiv_one_compProd_prod_eq_add`,
  `InformationTheory.renyiDiv_one_compProd_prod_eq_iff`,
  `InformationTheory.renyiCapacity_one_eq_natInfoCapacity`,
  `InformationTheory.renyiCapacity_one_eq_log_two_mul_infoCapacity`,
  `InformationTheory.exists_isMaxOn_channelSibsonMutualInfo_one`: order-$1$ identifications,
  Pythagorean decomposition, and capacity attainment.
- `InformationTheory.sibsonInfTiltedPMF`, `InformationTheory.sibsonInfTiltedPMF_def`,
  `InformationTheory.sibsonInfTiltedPMF_apply`, `InformationTheory.channelSibsonMutualInfo_top_eq`,
  `InformationTheory.renyiDiv_top_compProd_prod_eq_iff`,
  `InformationTheory.renyiCapacity_top_eq_log_sum_sup`,
  `InformationTheory.channelSibsonMutualInfo_top_eq_renyiCapacity_top_of_pos`: order-$\infty$
  evaluation, unique tilted-output attainment, and positive-support capacity attainment.
- `InformationTheory.channelZeroWeight`, `InformationTheory.channelZeroWeight_def`,
  `InformationTheory.channelSibsonMutualInfo_zero_eq`,
  `InformationTheory.continuousOn_channelSibsonMutualInfo_zero`,
  `InformationTheory.continuous_channelSibsonMutualInfo_zero`,
  `InformationTheory.renyiCapacity_zero_eq_neg_log_min_max`,
  `InformationTheory.exists_isMaxOn_channelSibsonMutualInfo_zero`: order-$0$ output-neighborhood
  weight evaluation, continuity, and minimax capacity attainment.
- `InformationTheory.fractionalPackingNumber`, `InformationTheory.fractionalPackingNumber_def`,
  `InformationTheory.fractionalTransversalNumber`,
  `InformationTheory.fractionalTransversalNumber_def`,
  `InformationTheory.zeroErrorIndependenceNumber`,
  `InformationTheory.zeroErrorIndependenceNumber_def`,
  `InformationTheory.outputCoverNumber`, `InformationTheory.outputCoverNumber_def`,
  `InformationTheory.fractionalPackingNumber_eq_fractionalTransversalNumber`,
  `InformationTheory.one_le_zeroErrorIndependenceNumber`,
  `InformationTheory.zeroErrorIndependenceNumber_le_fractionalPackingNumber`,
  `InformationTheory.fractionalTransversalNumber_le_outputCoverNumber`,
  `InformationTheory.outputCoverNumber_le_card`,
  `InformationTheory.renyiCapacity_zero_eq_log_fractionalPackingNumber`,
  `InformationTheory.renyiCapacity_zero_eq_log_fractionalTransversalNumber`,
  `InformationTheory.renyiCapacity_zero_pos_iff`: fractional packing and transversal LP duality
  and order-zero Rényi capacity characterizations.

## References

* Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel, *Monotonicity of the Rényi channel
  capacity under non-signaling assisted channel simulation*, arXiv:2609.34213 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Private measure and simplex helpers -/

section Helpers

private lemma channelJointPMF_toMeasure_singleton {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    (channelJointPMF p W).toMeasure {(x, y)} = p x * W x y := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
    channelJointPMF_apply]

private lemma prod_toMeasure_singleton {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (p : PMF X) (Q : Measure Y) [SFinite Q] (x : X) (y : Y) :
    (p.toMeasure.prod Q) {(x, y)} = p x * Q {y} := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

private lemma exists_pos_transition {X Y : Type*} (W : DiscreteChannel X Y) (x : X) :
    ∃ y : Y, 0 < W x y := by
  obtain ⟨y, hy⟩ := (W x).support_nonempty
  exact ⟨y, pos_iff_ne_zero.2 ((PMF.mem_support_iff (W x) y).1 hy)⟩

private lemma exists_isMaxOn_simplex {X : Type*} [Fintype X] [Nonempty X]
    {Φ : (X → ℝ) → ℝ}
    (hΦ : ContinuousOn Φ {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}) :
    ∃ p₀ : PMF X, IsMaxOn (fun p : PMF X ↦ Φ (fun x ↦ (p x).toReal)) Set.univ p₀ := by
  let Δ : Set (X → ℝ) := {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1}
  have hΔ_eq : Δ = (⋂ x : X, {w : X → ℝ | 0 ≤ w x}) ∩ {w : X → ℝ | ∑ x : X, w x = 1} := by
    ext w; simp [Δ]
  have hΔ_closed : IsClosed Δ := by
    rw [hΔ_eq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Set.Icc (0 : X → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x ↦ (Finset.single_le_sum (fun x' _ ↦ hw0 x') (Finset.mem_univ x)).trans_eq hw1⟩
  have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := ⟨fun x ↦ (PMF.uniformFintype X x).toReal,
    fun _ ↦ ENNReal.toReal_nonneg, (PMF.uniformFintype X).sum_toReal_eq_one⟩
  obtain ⟨w₀, ⟨hw₀_nn, hw₀_sum⟩, hw₀_max⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hΦ
  let p₀ : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w₀ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw₀_nn x, hw₀_sum, ENNReal.ofReal_one])
  have hp₀_toReal : (fun x ↦ (p₀ x).toReal) = w₀ := funext fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀_nn x)]
  refine ⟨p₀, fun p _ ↦ ?_⟩
  change Φ (fun x ↦ (p x).toReal) ≤ Φ (fun x ↦ (p₀ x).toReal)
  rw [hp₀_toReal]
  exact hw₀_max ⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩

end Helpers

/-! ### Order-1 Rényi capacity and Shannon capacity -/

section OrderOne

/-- At order $\alpha = 1$, channel Sibson mutual information coincides with natural-logarithm
Shannon mutual information: $I_1(p, W) = I_{\mathrm{nat}}(p, W)$. -/
@[simp]
theorem channelSibsonMutualInfo_one_eq_channelMutualInfoNat {X Y : Type*}
    [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo 1 p W = channelMutualInfoNat p W := by
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  have hsib : sibsonMutualInfo 1 p.toMeasure (discreteChannelToKernel W) =
      mutualInfo (channelJointPMF p W).toMeasure := by
    rw [sibsonMutualInfo_one_eq_klDiv, compProd_discreteChannelToKernel,
      comp_discreteChannelToKernel, mutualInfo_def]
    congr 2
    · rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
    · rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
  rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo, hsib,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, ← toReal_mutualInfo_channelJointPMF p W,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']

/-- At order $\alpha = 1$, channel Sibson mutual information equals $(\log 2)\, I(p, W)$. -/
theorem channelSibsonMutualInfo_one_eq_log_two_mul {X Y : Type*}
    [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo 1 p W = Real.log 2 * channelMutualInfo p W := by
  rw [channelSibsonMutualInfo_one_eq_channelMutualInfoNat,
    channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]

/-- Kullback–Leibler Pythagorean decomposition for a discrete channel:
$D_1(p \ltimes W \Vert p \times q) = D_1(p W \Vert q) + I_1(p, W)$. -/
theorem renyiDiv_one_compProd_prod_eq_add {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv 1 (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      renyiDiv 1 (channelOutputPMF p W).toMeasure q.toMeasure +
        ENNReal.ofReal (channelSibsonMutualInfo 1 p W) := by
  rw [renyiDiv_one, renyiDiv_one, ofReal_channelSibsonMutualInfo,
    sibsonMutualInfo_one_eq_klDiv, ← compProd_discreteChannelToKernel p W,
    ← comp_discreteChannelToKernel p W, klDiv_compProd_prod_eq_add]

/-- Kullback–Leibler Pythagorean decomposition for a discrete channel in terms of
`channelMutualInfoNat`:
$D_1(p \ltimes W \Vert p \times q) = D_1(p W \Vert q) + I_{\mathrm{nat}}(p, W)$. -/
theorem renyiDiv_one_compProd_prod_eq_add_channelMutualInfoNat {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv 1 (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      renyiDiv 1 (channelOutputPMF p W).toMeasure q.toMeasure +
        ENNReal.ofReal (channelMutualInfoNat p W) := by
  rw [renyiDiv_one_compProd_prod_eq_add, channelSibsonMutualInfo_one_eq_channelMutualInfoNat]

/-- Unique attainment of $I_1(p, W)$ at the channel output marginal $q = p W$:
$D_1(p \ltimes W \Vert p \times q) = I_1(p, W)$ if and only if $q = p W$. -/
theorem renyiDiv_one_compProd_prod_eq_iff {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv 1 (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      ENNReal.ofReal (channelSibsonMutualInfo 1 p W) ↔ q = channelOutputPMF p W := by
  rw [renyiDiv_one, ofReal_channelSibsonMutualInfo,
    ← compProd_discreteChannelToKernel p W,
    klDiv_compProd_prod_eq_sibsonMutualInfo_one_iff_of_finite,
    comp_discreteChannelToKernel]
  exact ⟨fun h ↦ PMF.toMeasure_injective h, fun h ↦ h ▸ rfl⟩

/-- Order-$1$ Rényi channel capacity equals natural-logarithm Shannon capacity:
$R_1(W) = C_{\mathrm{nat}}(W)$. -/
@[simp]
theorem renyiCapacity_one_eq_natInfoCapacity {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    renyiCapacity 1 W = natInfoCapacity W := by
  rw [renyiCapacity_def, natInfoCapacity_def]
  simp_rw [channelSibsonMutualInfo_one_eq_channelMutualInfoNat]

/-- Order-$1$ Rényi channel capacity equals $(\log 2)\, C(W)$. -/
theorem renyiCapacity_one_eq_log_two_mul_infoCapacity {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    renyiCapacity 1 W = Real.log 2 * infoCapacity W := by
  rw [renyiCapacity_one_eq_natInfoCapacity, natInfoCapacity_eq_log_two_mul_infoCapacity]

/-- Extreme-value attainment of order-$1$ Rényi channel capacity on `PMF X` when `Nonempty X`. -/
theorem exists_isMaxOn_channelSibsonMutualInfo_one {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    ∃ p₀ : PMF X, IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo 1 p W) Set.univ p₀ ∧
      channelSibsonMutualInfo 1 p₀ W = renyiCapacity 1 W := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  obtain ⟨p₀, hmax, heq⟩ := exists_isMaxOn_channelMutualInfoNat W
  refine ⟨p₀, fun p hp ↦ ?_, ?_⟩
  · simpa only [channelSibsonMutualInfo_one_eq_channelMutualInfoNat] using hmax hp
  · rw [channelSibsonMutualInfo_one_eq_channelMutualInfoNat, heq,
      renyiCapacity_one_eq_natInfoCapacity]

end OrderOne

/-! ### Order-∞ Rényi capacity and tilted output attainment -/

section OrderTop

private lemma bddAbove_support_toReal {X Y : Type*} (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    BddAbove (Set.range fun x : X ↦ ⨆ (_ : x ∈ p.support), (W x y).toReal) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ p.support
  · dsimp only; rw [ciSup_pos hx]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y)
  · simp [hx]

private lemma le_sup_support_toReal {X Y : Type*} (p : PMF X) (W : DiscreteChannel X Y)
    {x : X} (hx : x ∈ p.support) (y : Y) :
    (W x y).toReal ≤ ⨆ x' ∈ p.support, (W x' y).toReal := by
  have h1 : BddAbove (Set.range fun _ : x ∈ p.support ↦ (W x y).toReal) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y)⟩
  exact (le_ciSup h1 hx).trans (le_ciSup (bddAbove_support_toReal p W y) x)

private lemma sup_support_toReal_le {X Y : Type*} (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ x ∈ p.support, (W x y).toReal ≤ c) :
    (⨆ x ∈ p.support, (W x y).toReal) ≤ c := by
  rcases isEmpty_or_nonempty X with _ | _
  · obtain ⟨x₀, _⟩ := p.support_nonempty
    exact IsEmpty.elim ‹IsEmpty X› x₀
  · refine ciSup_le fun x ↦ ?_
    by_cases hx : x ∈ p.support
    · rw [ciSup_pos hx]; exact hc x hx
    · simpa [hx] using hc0

private lemma sup_support_toReal_nonneg {X Y : Type*} (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) :
    0 ≤ ⨆ x ∈ p.support, (W x y).toReal := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  exact ENNReal.toReal_nonneg.trans (le_sup_support_toReal p W hx₀ y)

private lemma one_le_sum_sup_support_toReal {X Y : Type*} [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    1 ≤ ∑ y : Y, ⨆ x ∈ p.support, (W x y).toReal := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  calc (1 : ℝ) = ∑ y : Y, (W x₀ y).toReal := (W x₀).sum_toReal_eq_one.symm
    _ ≤ ∑ y : Y, ⨆ x ∈ p.support, (W x y).toReal :=
        Finset.sum_le_sum fun y _ ↦ le_sup_support_toReal p W hx₀ y

/-- Equivalence between `⨆ x ∈ p.support, (W x y).toReal` and `Finset.sup'` over the finite
support `p.support` of `p`. -/
theorem iSup_support_toReal_eq_sup' {X Y : Type*} [Finite X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    (⨆ x ∈ p.support, (W x y).toReal) =
      (Set.toFinite p.support).toFinset.sup'
        ((Set.toFinite p.support).toFinset_nonempty.2 p.support_nonempty)
        (fun x ↦ (W x y).toReal) := by
  classical
  set S : Finset X := (Set.toFinite p.support).toFinset
  have hSne : S.Nonempty := (Set.toFinite p.support).toFinset_nonempty.2 p.support_nonempty
  refine le_antisymm ?_ ?_
  · refine sup_support_toReal_le p W y ?_ fun x hx ↦ ?_
    · obtain ⟨x₀, hx₀⟩ := hSne
      exact ENNReal.toReal_nonneg.trans (Finset.le_sup' (fun x ↦ (W x y).toReal) hx₀)
    · exact Finset.le_sup' (fun x ↦ (W x y).toReal)
        ((Set.toFinite p.support).mem_toFinset.2 hx)
  · refine Finset.sup'_le hSne _ fun x hx ↦ ?_
    exact le_sup_support_toReal p W ((Set.toFinite p.support).mem_toFinset.1 hx) y

/-- Order-$\infty$ Sibson tilted output distribution $q_{\infty, p}^* \in \mathrm{PMF}(Y)$,
$q_{\infty, p}^*(y) = (\max_{x \in \mathrm{supp}(p)} W(y \mid x)) /
  \sum_{y' \in Y} \max_{x \in \mathrm{supp}(p)} W(y' \mid x)$. -/
def sibsonInfTiltedPMF {X Y : Type*} [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    PMF Y :=
  PMF.ofFintype
    (fun y : Y ↦ ENNReal.ofReal
      ((⨆ x ∈ p.support, (W x y).toReal) / ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal))
    (by
      have hS : 0 < ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal :=
        lt_of_lt_of_le zero_lt_one (one_le_sum_sup_support_toReal p W)
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        div_nonneg (sup_support_toReal_nonneg p W y) hS.le,
        ← Finset.sum_div, div_self hS.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `sibsonInfTiltedPMF`. -/
lemma sibsonInfTiltedPMF_def {X Y : Type*} [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonInfTiltedPMF p W =
      PMF.ofFintype
        (fun y : Y ↦ ENNReal.ofReal
          ((⨆ x ∈ p.support, (W x y).toReal) /
            ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal))
        (by
          have hS : 0 < ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal :=
            lt_of_lt_of_le zero_lt_one (one_le_sum_sup_support_toReal p W)
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
            div_nonneg (sup_support_toReal_nonneg p W y) hS.le,
            ← Finset.sum_div, div_self hS.ne', ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `sibsonInfTiltedPMF p W y` in `[0, ∞]`. -/
@[simp, grind =]
theorem sibsonInfTiltedPMF_apply {X Y : Type*} [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    sibsonInfTiltedPMF p W y =
      ENNReal.ofReal
        ((⨆ x ∈ p.support, (W x y).toReal) /
          ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal) := rfl

/-- Real-valued pointwise evaluation `(sibsonInfTiltedPMF p W y).toReal`. -/
theorem toReal_sibsonInfTiltedPMF_apply {X Y : Type*} [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    (sibsonInfTiltedPMF p W y).toReal =
      (⨆ x ∈ p.support, (W x y).toReal) /
        ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal := by
  have hS : 0 < ∑ y' : Y, ⨆ x ∈ p.support, (W x y').toReal :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_sup_support_toReal p W)
  rw [sibsonInfTiltedPMF_apply,
    ENNReal.toReal_ofReal (div_nonneg (sup_support_toReal_nonneg p W y) hS.le)]

private lemma le_of_renyiDiv_top_le {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (Q : Measure Y) [IsProbabilityMeasure Q]
    {c : ℝ} (hc0 : 0 ≤ c)
    (hdiv : renyiDiv ⊤ (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod Q) ≤
      ENNReal.ofReal c) :
    ∀ y : Y, (⨆ x ∈ p.support, (W x y).toReal) ≤ Real.exp c * (Q {y}).toReal := by
  rw [renyiDiv_top, compProd_discreteChannelToKernel, maxDiv_le_ofReal_iff hc0] at hdiv
  intro y
  refine sup_support_toReal_le p W y (mul_nonneg (Real.exp_pos c).le ENNReal.toReal_nonneg)
    fun x hx ↦ ?_
  have hsing : (channelJointPMF p W).toMeasure {(x, y)} ≤
      (ENNReal.ofReal (Real.exp c) • (p.toMeasure.prod Q)) {(x, y)} :=
    hdiv {(x, y)}
  rw [channelJointPMF_toMeasure_singleton, _root_.smul_apply, smul_eq_mul,
    prod_toMeasure_singleton] at hsing
  have hreal : (p x).toReal * (W x y).toReal ≤
      Real.exp c * ((p x).toReal * (Q {y}).toReal) := by
    have htop1 : p x * W x y ≠ ∞ := ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)
    have htop2 : ENNReal.ofReal (Real.exp c) * (p x * Q {y}) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (p.apply_ne_top x) (measure_ne_top Q {y}))
    have hmono := ENNReal.toReal_mono htop2 hsing
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le] using hmono
  have hpx : 0 < (p x).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)
  nlinarith

private lemma renyiDiv_top_compProd_sibsonInfTiltedPMF_le {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    renyiDiv ⊤ (p.toMeasure ⊗ₘ discreteChannelToKernel W)
        (p.toMeasure.prod (sibsonInfTiltedPMF p W).toMeasure) ≤
      ENNReal.ofReal (Real.log (∑ y : Y, ⨆ x ∈ p.support, (W x y).toReal)) := by
  let _ := Fintype.ofFinite X
  set S : ℝ := ∑ y : Y, ⨆ x ∈ p.support, (W x y).toReal
  have hS1 : 1 ≤ S := one_le_sum_sup_support_toReal p W
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  rw [renyiDiv_top, compProd_discreteChannelToKernel, maxDiv_le_ofReal_iff (Real.log_nonneg hS1),
    Real.exp_log hSpos]
  refine Measure.le_iff.2 fun E _ ↦ ?_
  rw [← (Set.toFinite E).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
  rw [channelJointPMF_toMeasure_singleton, _root_.smul_apply, smul_eq_mul,
    prod_toMeasure_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  by_cases hx : x ∈ p.support
  · have hWle : (W x y).toReal ≤ S * (sibsonInfTiltedPMF p W y).toReal := by
      rw [toReal_sibsonInfTiltedPMF_apply, mul_div_cancel₀ _ hSpos.ne']
      exact le_sup_support_toReal p W hx y
    have hW_enn : W x y ≤ ENNReal.ofReal S * sibsonInfTiltedPMF p W y := by
      rw [← ENNReal.ofReal_toReal ((W x).apply_ne_top y),
        ← ENNReal.ofReal_toReal ((sibsonInfTiltedPMF p W).apply_ne_top y),
        ← ENNReal.ofReal_mul hSpos.le]
      exact ENNReal.ofReal_le_ofReal hWle
    calc p x * W x y ≤ p x * (ENNReal.ofReal S * sibsonInfTiltedPMF p W y) :=
          mul_le_mul_of_nonneg_left hW_enn zero_le
      _ = ENNReal.ofReal S * (p x * sibsonInfTiltedPMF p W y) := by ac_rfl
  · simp [(p.apply_eq_zero_iff x).2 hx]

private lemma sibsonMutualInfo_top_discreteChannel_eq {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonMutualInfo ⊤ p.toMeasure (discreteChannelToKernel W) =
      ENNReal.ofReal (Real.log (∑ y : Y, ⨆ x ∈ p.support, (W x y).toReal)) := by
  set M : Y → ℝ := fun y ↦ ⨆ x ∈ p.support, (W x y).toReal
  set S : ℝ := ∑ y : Y, M y
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one (one_le_sum_sup_support_toReal p W)
  refine le_antisymm ((sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ p.toMeasure
    (discreteChannelToKernel W) (sibsonInfTiltedPMF p W).toMeasure).trans
    (renyiDiv_top_compProd_sibsonInfTiltedPMF_le p W)) ?_
  rw [sibsonMutualInfo_def]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  by_contra! hlt
  set r : ℝ≥0∞ := renyiDiv ⊤ (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod Q)
  have hr_top : r ≠ ∞ := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hle_ofReal : r ≤ ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_top).ge
  have hQ_bound := le_of_renyiDiv_top_le p W Q ENNReal.toReal_nonneg hle_ofReal
  have hsumQ : ∑ y : Y, (Q {y}).toReal = 1 := by
    have h1 : ∑ y : Y, Q {y} = 1 := by rw [sum_measure_singleton]; simp
    rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top Q {y}, h1, ENNReal.toReal_one]
  have hS_le : S ≤ Real.exp r.toReal := by
    calc S = ∑ y : Y, M y := rfl
      _ ≤ ∑ y : Y, Real.exp r.toReal * (Q {y}).toReal := Finset.sum_le_sum fun y _ ↦ hQ_bound y
      _ = Real.exp r.toReal * ∑ y : Y, (Q {y}).toReal := (Finset.mul_sum _ _ _).symm
      _ = Real.exp r.toReal := by rw [hsumQ, mul_one]
  have hlog_le : Real.log S ≤ r.toReal := by
    rw [← Real.log_exp r.toReal]
    exact Real.log_le_log hSpos hS_le
  exact hlt.not_ge ((ENNReal.ofReal_le_ofReal hlog_le).trans_eq (ENNReal.ofReal_toReal hr_top))

/-- Closed-form evaluation of order-$\infty$ channel Sibson mutual information:
$I_\infty(p, W) = \log \sum_{y \in Y} \max_{x \in \mathrm{supp}(p)} W(y \mid x)$. -/
theorem channelSibsonMutualInfo_top_eq {X Y : Type*} [Finite X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo ⊤ p W =
      Real.log (∑ y : Y, ⨆ x ∈ p.support, (W x y).toReal) := by
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo,
    sibsonMutualInfo_top_discreteChannel_eq,
    ENNReal.toReal_ofReal (Real.log_nonneg (one_le_sum_sup_support_toReal p W))]

/-- Closed-form evaluation of order-$\infty$ channel Sibson mutual information using
`Finset.sup'` over the finite support of `p`. -/
theorem channelSibsonMutualInfo_top_eq_sup' {X Y : Type*} [Finite X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo ⊤ p W =
      Real.log (∑ y : Y, (Set.toFinite p.support).toFinset.sup'
        ((Set.toFinite p.support).toFinset_nonempty.2 p.support_nonempty)
        (fun x ↦ (W x y).toReal)) := by
  rw [channelSibsonMutualInfo_top_eq]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ iSup_support_toReal_eq_sup' p W y

/-- Unique attainment of $I_\infty(p, W)$ at `sibsonInfTiltedPMF p W`:
$D_\infty(p \ltimes W \Vert p \times q) = I_\infty(p, W)$ if and only if
$q = \mathrm{sibsonInfTiltedPMF}(p, W)$. -/
theorem renyiDiv_top_compProd_prod_eq_iff {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (q : PMF Y) :
    renyiDiv ⊤ (channelJointPMF p W).toMeasure (p.toMeasure.prod q.toMeasure) =
      ENNReal.ofReal (channelSibsonMutualInfo ⊤ p W) ↔ q = sibsonInfTiltedPMF p W := by
  set M : Y → ℝ := fun y ↦ ⨆ x ∈ p.support, (W x y).toReal
  set S : ℝ := ∑ y : Y, M y
  have hS1 : 1 ≤ S := one_le_sum_sup_support_toReal p W
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hInf : ENNReal.ofReal (channelSibsonMutualInfo ⊤ p W) = ENNReal.ofReal (Real.log S) := by
    rw [channelSibsonMutualInfo_top_eq]
  rw [hInf]
  refine ⟨fun hdiv ↦ ?_, fun hq ↦ ?_⟩
  · have hdiv' : renyiDiv ⊤ (p.toMeasure ⊗ₘ discreteChannelToKernel W)
        (p.toMeasure.prod q.toMeasure) ≤ ENNReal.ofReal (Real.log S) := by
      rw [compProd_discreteChannelToKernel]; exact hdiv.le
    have hQ := le_of_renyiDiv_top_le p W q.toMeasure hlogS hdiv'
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Real.exp_log hSpos] at hQ
    have hdiff_nn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ S * (q y).toReal - M y :=
      fun y _ ↦ sub_nonneg.2 (hQ y)
    have hsum_zero : ∑ y : Y, (S * (q y).toReal - M y) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, q.sum_toReal_eq_one, mul_one, sub_self]
    have hdiff_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).1 hsum_zero
    ext y
    have hy_eq : S * (q y).toReal = M y := sub_eq_zero.1 (hdiff_zero y (Finset.mem_univ y))
    have htoReal : (q y).toReal = (sibsonInfTiltedPMF p W y).toReal := by
      rw [toReal_sibsonInfTiltedPMF_apply]
      change (q y).toReal = M y / S
      rw [← hy_eq, mul_div_cancel_left₀ _ hSpos.ne']
    exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y)
      ((sibsonInfTiltedPMF p W).apply_ne_top y)).1 htoReal
  · subst hq
    rw [← compProd_discreteChannelToKernel]
    refine le_antisymm (renyiDiv_top_compProd_sibsonInfTiltedPMF_le p W) ?_
    rw [← hInf, ofReal_channelSibsonMutualInfo]
    exact sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ p.toMeasure
      (discreteChannelToKernel W) (sibsonInfTiltedPMF p W).toMeasure

private lemma bddAbove_range_toReal {X Y : Type*} (W : DiscreteChannel X Y) (y : Y) :
    BddAbove (Set.range fun x : X ↦ (W x y).toReal) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_mono ENNReal.one_ne_top ((W x).coe_le_one y)⟩

private lemma iSup_support_toReal_eq_iSup_of_forall_mem {X Y : Type*} [Nonempty X]
    (p : PMF X) (W : DiscreteChannel X Y) (hp : ∀ x : X, x ∈ p.support) (y : Y) :
    (⨆ x ∈ p.support, (W x y).toReal) = ⨆ x : X, (W x y).toReal :=
  le_antisymm
    (sup_support_toReal_le p W y
      (ENNReal.toReal_nonneg.trans (le_ciSup (bddAbove_range_toReal W y) (Classical.arbitrary X)))
      fun x _ ↦ le_ciSup (bddAbove_range_toReal W y) x)
    (ciSup_le fun x ↦ le_sup_support_toReal p W (hp x) y)

private lemma uniformFintype_pos {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    0 < PMF.uniformFintype X x := by
  rw [PMF.uniformFintype_apply]
  exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

/-- Closed-form evaluation of order-$\infty$ Rényi channel capacity:
$R_\infty(W) = \log \sum_{y \in Y} \max_{x \in X} W(y \mid x)$ when `Nonempty X`. -/
theorem renyiCapacity_top_eq_log_sum_sup {X Y : Type*} [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    renyiCapacity ⊤ W = Real.log (∑ y : Y, ⨆ x : X, (W x y).toReal) := by
  let _ := Fintype.ofFinite X
  have hunif_supp : ∀ x : X, x ∈ (PMF.uniformFintype X).support :=
    fun x ↦ (PMF.mem_support_iff _ x).2 (uniformFintype_pos x).ne'
  refine le_antisymm ?_ ?_
  · rw [renyiCapacity_def]
    refine csSup_le ⟨channelSibsonMutualInfo ⊤ (PMF.uniformFintype X) W,
      ⟨PMF.uniformFintype X, rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [channelSibsonMutualInfo_top_eq]
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_sum_sup_support_toReal p W)) ?_
    refine Finset.sum_le_sum fun y _ ↦ sup_support_toReal_le p W y
      (ENNReal.toReal_nonneg.trans (le_ciSup (bddAbove_range_toReal W y) (Classical.arbitrary X)))
      fun x _ ↦ le_ciSup (bddAbove_range_toReal W y) x
  · calc Real.log (∑ y : Y, ⨆ x : X, (W x y).toReal)
        = channelSibsonMutualInfo ⊤ (PMF.uniformFintype X) W := by
          rw [channelSibsonMutualInfo_top_eq]
          congr 1
          exact Finset.sum_congr rfl fun y _ ↦
            (iSup_support_toReal_eq_iSup_of_forall_mem _ W hunif_supp y).symm
      _ ≤ renyiCapacity ⊤ W := channelSibsonMutualInfo_le_renyiCapacity ⊤ _ W

/-- Closed-form evaluation of order-$\infty$ Rényi channel capacity using `Finset.sup'`. -/
theorem renyiCapacity_top_eq_log_sum_sup' {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    renyiCapacity ⊤ W =
      Real.log (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal)) := by
  rw [renyiCapacity_top_eq_log_sum_sup]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ Finset.le_sup' (fun x : X ↦ (W x y).toReal) (Finset.mem_univ x)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ le_ciSup (bddAbove_range_toReal W y) x

/-- Every strictly positive input distribution `p : PMF X` (`∀ x, 0 < p x`) attains the
order-$\infty$ Rényi channel capacity $I_\infty(p, W) = R_\infty(W)$. -/
theorem channelSibsonMutualInfo_top_eq_renyiCapacity_top_of_pos {X Y : Type*}
    [Finite X] [Finite Y] {p : PMF X} (hp : ∀ x : X, 0 < p x) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo ⊤ p W = renyiCapacity ⊤ W := by
  let _ := Fintype.ofFinite Y
  let _ : Nonempty X := p.support_nonempty.nonempty
  have hsupp : ∀ x : X, x ∈ p.support := fun x ↦ (p.mem_support_iff x).2 (hp x).ne'
  rw [channelSibsonMutualInfo_top_eq, renyiCapacity_top_eq_log_sum_sup]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ iSup_support_toReal_eq_iSup_of_forall_mem p W hsupp y

/-- The uniform input distribution `PMF.uniformFintype X` attains `renyiCapacity ⊤ W`. -/
theorem channelSibsonMutualInfo_top_uniformFintype {X Y : Type*}
    [Fintype X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo ⊤ (PMF.uniformFintype X) W = renyiCapacity ⊤ W :=
  channelSibsonMutualInfo_top_eq_renyiCapacity_top_of_pos uniformFintype_pos W

end OrderTop

/-! ### Order-0 Rényi capacity and output-neighborhood minimax formula -/

section OrderZero

/-- Total input probability mass assigned to inputs reaching output `y` with positive transition
probability: $w_p(y) = \sum_{x \in X : W(y \mid x) > 0} p(x)$. -/
def channelZeroWeight {X Y : Type*} [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), (p x).toReal

/-- Definitional unfolding of `channelZeroWeight`. -/
lemma channelZeroWeight_def {X Y : Type*} [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) :
    channelZeroWeight p W y =
      ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), (p x).toReal := rfl

/-- Nonnegativity of `channelZeroWeight p W y`. -/
theorem channelZeroWeight_nonneg {X Y : Type*} [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ channelZeroWeight p W y :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `channelZeroWeight p W y ≤ 1`. -/
theorem channelZeroWeight_le_one {X Y : Type*} [Fintype X] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) :
    channelZeroWeight p W y ≤ 1 := by
  rw [channelZeroWeight_def, ← p.sum_toReal_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Total output-neighborhood weight lower bound $1 \le \sum_{y \in Y} w_p(y)$. -/
theorem one_le_sum_channelZeroWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    1 ≤ ∑ y : Y, channelZeroWeight p W y := by
  have hcomm : ∑ y : Y, channelZeroWeight p W y =
      ∑ x : X, (p x).toReal * ((Finset.univ.filter (fun y : Y ↦ 0 < W x y)).card : ℝ) := by
    simp_rw [channelZeroWeight_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    simp
  rw [hcomm, ← p.sum_toReal_eq_one]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  obtain ⟨y₀, hy₀_pos⟩ := exists_pos_transition W x
  have hcard : (1 : ℝ) ≤ (Finset.univ.filter (fun y : Y ↦ 0 < W x y)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ y₀, hy₀_pos⟩⟩
  exact le_mul_of_one_le_right ENNReal.toReal_nonneg hcard

/-- Pigeonhole lower bound $|Y|^{-1} \le \max_{y \in Y} w_p(y)$ on the maximum output-neighborhood
weight. -/
theorem inv_card_le_iSup_channelZeroWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    (Fintype.card Y : ℝ)⁻¹ ≤ ⨆ y : Y, channelZeroWeight p W y := by
  let _ : Nonempty Y := (W p.support_nonempty.some).support_nonempty.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' hcard_pos]
  calc (1 : ℝ) ≤ ∑ y : Y, channelZeroWeight p W y := one_le_sum_channelZeroWeight p W
    _ ≤ ∑ _ : Y, ⨆ y' : Y, channelZeroWeight p W y' :=
        Finset.sum_le_sum fun y _ ↦ le_ciSup (Finite.bddAbove_range _) y
    _ = (Fintype.card Y : ℝ) * ⨆ y' : Y, channelZeroWeight p W y' := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma hellingerIntegral_zero_compProd_prod {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) (Q : Measure Y) [IsProbabilityMeasure Q] :
    hellingerIntegral 0 (p.toMeasure ⊗ₘ discreteChannelToKernel W) (p.toMeasure.prod Q) =
      ENNReal.ofReal (∑ y : Y, (Q {y}).toReal * channelZeroWeight p W y) := by
  rw [compProd_discreteChannelToKernel, hellingerIntegral_zero_fintype]
  have hterm : ∑ z ∈ Finset.univ.filter (fun z : X × Y ↦ 0 < (channelJointPMF p W).toMeasure {z}),
      (p.toMeasure.prod Q) {z} =
      ∑ y : Y, Q {y} * ENNReal.ofReal (channelZeroWeight p W y) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [channelJointPMF_toMeasure_singleton, prod_toMeasure_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelZeroWeight_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg,
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · by_cases hW : 0 < W x y
      · simp [hW, ENNReal.mul_pos hpx hW.ne', ENNReal.ofReal_toReal (p.apply_ne_top x), mul_comm]
      · have hW0 : W x y = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hW)
        simp [hW0]
  rw [hterm, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (channelZeroWeight_nonneg p W y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top Q {y})]

private lemma sibsonMutualInfo_zero_discreteChannel_eq {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonMutualInfo 0 p.toMeasure (discreteChannelToKernel W) =
      ENNReal.ofReal (-Real.log (⨆ y : Y, channelZeroWeight p W y)) := by
  let _ := Fintype.ofFinite Y
  let _ : Nonempty Y := (W p.support_nonempty.some).support_nonempty.nonempty
  set M₀ : ℝ := ⨆ y : Y, channelZeroWeight p W y
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (inv_card_le_iSup_channelZeroWeight p W)
  obtain ⟨y_star, _, hy_star⟩ :=
    Finset.exists_max_image Finset.univ (channelZeroWeight p W) Finset.univ_nonempty
  have hM₀_eq : channelZeroWeight p W y_star = M₀ :=
    le_antisymm (le_ciSup (Finite.bddAbove_range _) y_star)
      (ciSup_le fun y ↦ hy_star y (Finset.mem_univ y))
  have hdirac : renyiDiv 0 (p.toMeasure ⊗ₘ discreteChannelToKernel W)
      (p.toMeasure.prod (PMF.pure y_star).toMeasure) = ENNReal.ofReal (-Real.log M₀) := by
    rw [renyiDiv_zero, hellingerIntegral_zero_compProd_prod]
    have hsum : ∑ y : Y, ((PMF.pure y_star).toMeasure {y}).toReal * channelZeroWeight p W y =
        M₀ := by
      rw [Finset.sum_eq_single y_star]
      · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y_star), PMF.pure_apply_self]
        simp [hM₀_eq]
      · intro y _ hy
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.pure_apply]
        simp [hy]
      · intro hy; exact False.elim (hy (Finset.mem_univ y_star))
    rw [hsum, ENNReal.log_ofReal_of_pos hM₀_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  refine le_antisymm ((sibsonMutualInfo_le_of_isProbabilityMeasure 0 p.toMeasure
    (discreteChannelToKernel W) (PMF.pure y_star).toMeasure).trans_eq hdirac) ?_
  rw [sibsonMutualInfo_def]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  dsimp only
  rw [renyiDiv_zero, hellingerIntegral_zero_compProd_prod]
  set S_Q : ℝ := ∑ y : Y, (Q {y}).toReal * channelZeroWeight p W y
  have hSQ_nn : 0 ≤ S_Q := Finset.sum_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (channelZeroWeight_nonneg p W y)
  have hSQ_le : S_Q ≤ M₀ := by
    calc S_Q ≤ ∑ y : Y, (Q {y}).toReal * M₀ :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range _) y) ENNReal.toReal_nonneg
      _ = (∑ y : Y, (Q {y}).toReal) * M₀ := (Finset.sum_mul _ _ _).symm
      _ = 1 * M₀ := by
          have h1 : ∑ y : Y, Q {y} = 1 := by rw [sum_measure_singleton]; simp
          rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top Q {y}, h1, ENNReal.toReal_one]
      _ = M₀ := one_mul M₀
  rcases eq_or_lt_of_le hSQ_nn with hSQ0 | hSQ_pos
  · simp [← hSQ0]
  · rw [ENNReal.log_ofReal_of_pos hSQ_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hSQ_pos hSQ_le))

/-- Closed-form evaluation of order-$0$ channel Sibson mutual information:
$I_0(p, W) = -\log \max_{y \in Y} \sum_{x \in X : W(y \mid x) > 0} p(x)$. -/
theorem channelSibsonMutualInfo_zero_eq {X Y : Type*} [Fintype X] [Finite Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo 0 p W = -Real.log (⨆ y : Y, channelZeroWeight p W y) := by
  let _ := Fintype.ofFinite Y
  let mX : MeasurableSpace X := ⊤
  let mY : MeasurableSpace Y := ⊤
  have hmX : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  have hmY : @MeasurableSingletonClass Y mY := ⟨fun _ ↦ trivial⟩
  let _ : Nonempty Y := (W p.support_nonempty.some).support_nonempty.nonempty
  have hM₀_pos : 0 < ⨆ y : Y, channelZeroWeight p W y :=
    lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (inv_card_le_iSup_channelZeroWeight p W)
  have hM₀_le1 : (⨆ y : Y, channelZeroWeight p W y) ≤ 1 :=
    ciSup_le fun y ↦ channelZeroWeight_le_one p W y
  rw [channelSibsonMutualInfo_eq_toReal_sibsonMutualInfo,
    sibsonMutualInfo_zero_discreteChannel_eq,
    ENNReal.toReal_ofReal (neg_nonneg.2 (Real.log_nonpos hM₀_pos.le hM₀_le1))]

/-- Closed-form evaluation of order-$0$ channel Sibson mutual information using `Finset.sup'`. -/
theorem channelSibsonMutualInfo_zero_eq_sup' {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelSibsonMutualInfo 0 p W =
      -Real.log (Finset.univ.sup' Finset.univ_nonempty (channelZeroWeight p W)) := by
  rw [channelSibsonMutualInfo_zero_eq]
  congr 2
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun y ↦ Finset.le_sup' (channelZeroWeight p W) (Finset.mem_univ y)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ le_ciSup (Finite.bddAbove_range _) y

private lemma continuousOn_iSup_channelZeroWeight {X Y : Type*} [Fintype X] [Finite Y]
    (W : DiscreteChannel X Y) :
    ContinuousOn
      (fun w : X → ℝ ↦ ⨆ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), w x)
      {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1} := by
  let _ := Fintype.ofFinite Y
  rcases isEmpty_or_nonempty Y with _ | _
  · simp [iSup_of_empty', continuousOn_const]
  · let g : Y → (X → ℝ) → ℝ := fun y w ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), w x
    have hEq : (fun w : X → ℝ ↦ ⨆ y : Y, g y w) =
        Finset.univ.sup' Finset.univ_nonempty g := by
      ext w
      rw [Finset.sup'_apply]
      refine le_antisymm
        (ciSup_le fun y ↦ Finset.le_sup' (fun y' ↦ g y' w) (Finset.mem_univ y))
        (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦
          le_ciSup (Finite.bddAbove_range (fun y' ↦ g y' w)) y)
    rw [hEq]
    refine Continuous.continuousOn (Continuous.finset_sup' Finset.univ_nonempty fun y _ ↦ ?_)
    dsimp [g]; fun_prop

/-- Continuity of the order-$0$ Sibson mutual information objective on the probability simplex
$\{w : X \to \mathbb{R} : (\forall x,\, 0 \le w(x)) \wedge \sum_x w(x) = 1\}$. -/
theorem continuousOn_channelSibsonMutualInfo_zero {X Y : Type*} [Fintype X] [Finite Y]
    (W : DiscreteChannel X Y) :
    ContinuousOn
      (fun w : X → ℝ ↦
        -Real.log (⨆ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), w x))
      {w : X → ℝ | (∀ x, 0 ≤ w x) ∧ ∑ x : X, w x = 1} := by
  let _ := Fintype.ofFinite Y
  refine ContinuousOn.neg (ContinuousOn.log (continuousOn_iSup_channelZeroWeight W) fun w hw ↦ ?_)
  obtain ⟨hw0, hw1⟩ := hw
  let p : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw0 x, hw1, ENNReal.ofReal_one])
  have hp_toReal : ∀ x, (p x).toReal = w x := fun x ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 x)]
  let _ : Nonempty Y := (W p.support_nonempty.some).support_nonempty.nonempty
  have hpos : 0 < ⨆ y : Y, channelZeroWeight p W y :=
    lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (inv_card_le_iSup_channelZeroWeight p W)
  simpa [channelZeroWeight_def, hp_toReal] using hpos.ne'

/-- Continuity of `p ↦ channelSibsonMutualInfo 0 p W` on `PMF X` equipped with the subspace
topology induced by simplex coordinates `p ↦ fun x ↦ (p x).toReal`. -/
theorem continuous_channelSibsonMutualInfo_zero {X Y : Type*} [Finite X] [Finite Y]
    (W : DiscreteChannel X Y) :
    @Continuous (PMF X) ℝ
      (TopologicalSpace.induced (fun p : PMF X ↦ fun x ↦ (p x).toReal) inferInstance)
      inferInstance
      (fun p : PMF X ↦ channelSibsonMutualInfo 0 p W) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ : TopologicalSpace (PMF X) :=
    TopologicalSpace.induced (fun p : PMF X ↦ fun x ↦ (p x).toReal) inferInstance
  have hEq : (fun p : PMF X ↦ channelSibsonMutualInfo 0 p W) =
      (fun w : X → ℝ ↦
        -Real.log (⨆ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), w x)) ∘
        (fun p : PMF X ↦ fun x ↦ (p x).toReal) := by
    ext p
    simp [channelSibsonMutualInfo_zero_eq, channelZeroWeight_def]
  rw [hEq]
  exact (continuousOn_channelSibsonMutualInfo_zero W).comp_continuous
    continuous_induced_dom fun p ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩

/-- Continuity of `w ↦ channelSibsonMutualInfo 0 (probDistEquivPMF X ⟨w.weights, ...⟩) W` on the
standard topological simplex `Convexity.StdSimplex ℝ X`. -/
theorem continuous_stdSimplex_channelSibsonMutualInfo_zero {X Y : Type*}
    [Fintype X] [Finite Y] (W : DiscreteChannel X Y) :
    Continuous (fun w : Convexity.StdSimplex ℝ X ↦
      channelSibsonMutualInfo 0
        (ProbabilityTheory.probDistEquivPMF X
          ⟨w.weights, ProbabilityTheory.isProbDist_weights w⟩) W) := by
  let _ := Fintype.ofFinite Y
  have hEq : (fun w : Convexity.StdSimplex ℝ X ↦
      channelSibsonMutualInfo 0
        (ProbabilityTheory.probDistEquivPMF X
          ⟨w.weights, ProbabilityTheory.isProbDist_weights w⟩) W) =
      (fun w : X → ℝ ↦
        -Real.log (⨆ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), w x)) ∘
        (fun w : Convexity.StdSimplex ℝ X ↦ (w.weights : X → ℝ)) := by
    ext w
    simp [channelSibsonMutualInfo_zero_eq, channelZeroWeight_def]
  rw [hEq]
  exact (continuousOn_channelSibsonMutualInfo_zero W).comp_continuous
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous
    fun w ↦ ProbabilityTheory.isProbDist_weights w

/-- Extreme-value attainment of order-$0$ Rényi channel capacity on `PMF X` when `Nonempty X`. -/
theorem exists_isMaxOn_channelSibsonMutualInfo_zero {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    ∃ p₀ : PMF X, IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo 0 p W) Set.univ p₀ ∧
      channelSibsonMutualInfo 0 p₀ W = renyiCapacity 0 W := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  obtain ⟨p₀, hp₀⟩ := exists_isMaxOn_simplex (continuousOn_channelSibsonMutualInfo_zero W)
  have hmax : IsMaxOn (fun p : PMF X ↦ channelSibsonMutualInfo 0 p W) Set.univ p₀ := by
    intro p _
    change channelSibsonMutualInfo 0 p W ≤ channelSibsonMutualInfo 0 p₀ W
    simpa [channelSibsonMutualInfo_zero_eq, channelZeroWeight_def] using hp₀ (Set.mem_univ p)
  refine ⟨p₀, hmax, le_antisymm (channelSibsonMutualInfo_le_renyiCapacity 0 p₀ W) ?_⟩
  rw [renyiCapacity_def]
  exact csSup_le ⟨channelSibsonMutualInfo 0 p₀ W, ⟨p₀, rfl⟩⟩
    fun _ ⟨p, hp⟩ ↦ hp ▸ hmax (Set.mem_univ p)

private lemma iSup_channelZeroWeight_le_iff {X Y : Type*} [Fintype X] [Finite Y] [Nonempty Y]
    (W : DiscreteChannel X Y) (p₁ p₂ : PMF X) :
    (⨆ y : Y, channelZeroWeight p₁ W y) ≤ ⨆ y : Y, channelZeroWeight p₂ W y ↔
      channelSibsonMutualInfo 0 p₂ W ≤ channelSibsonMutualInfo 0 p₁ W := by
  let _ := Fintype.ofFinite Y
  have hpos₁ : 0 < ⨆ y : Y, channelZeroWeight p₁ W y :=
    lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (inv_card_le_iSup_channelZeroWeight p₁ W)
  have hpos₂ : 0 < ⨆ y : Y, channelZeroWeight p₂ W y :=
    lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (inv_card_le_iSup_channelZeroWeight p₂ W)
  rw [channelSibsonMutualInfo_zero_eq, channelSibsonMutualInfo_zero_eq, neg_le_neg_iff,
    Real.log_le_log_iff hpos₁ hpos₂]

/-- Attainment of the minimax output-neighborhood weight
$\min_{p \in \mathrm{PMF}(X)} \max_{y \in Y} w_p(y)$ when `Nonempty X`. -/
theorem exists_isMinOn_max_channelZeroWeight {X Y : Type*}
    [Fintype X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    ∃ p₀ : PMF X,
      IsMinOn (fun p : PMF X ↦ ⨆ y : Y, channelZeroWeight p W y) Set.univ p₀ ∧
      (⨆ y : Y, channelZeroWeight p₀ W y) = ⨅ p : PMF X, ⨆ y : Y, channelZeroWeight p W y := by
  let _ := Fintype.ofFinite Y
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  obtain ⟨p₀, hp₀_max, _⟩ := exists_isMaxOn_channelSibsonMutualInfo_zero W
  have hmin : IsMinOn (fun p : PMF X ↦ ⨆ y : Y, channelZeroWeight p W y) Set.univ p₀ :=
    fun p _ ↦ (iSup_channelZeroWeight_le_iff W p₀ p).2 (hp₀_max (Set.mem_univ p))
  have hbdd : BddBelow (Set.range fun p : PMF X ↦ ⨆ y : Y, channelZeroWeight p W y) :=
    ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ le_ciSup_of_le (Finite.bddAbove_range _)
      (Classical.arbitrary Y) (channelZeroWeight_nonneg p W _)⟩
  exact ⟨p₀, hmin, le_antisymm (le_ciInf fun p ↦ hmin (Set.mem_univ p)) (ciInf_le hbdd p₀)⟩

/-- Minimax formula for order-$0$ Rényi channel capacity:
$R_0(W) = -\log \min_{p \in \mathrm{PMF}(X)} \max_{y \in Y} w_p(y)$. -/
theorem renyiCapacity_zero_eq_neg_log_min_max {X Y : Type*}
    [Fintype X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    renyiCapacity 0 W = -Real.log (⨅ p : PMF X, ⨆ y : Y, channelZeroWeight p W y) := by
  let _ := Fintype.ofFinite Y
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  obtain ⟨p₀, hp₀_max, hp₀_cap⟩ := exists_isMaxOn_channelSibsonMutualInfo_zero W
  obtain ⟨p₁, hp₁_min, hp₁_inf⟩ := exists_isMinOn_max_channelZeroWeight W
  have heq_sup : (⨆ y : Y, channelZeroWeight p₀ W y) = ⨆ y : Y, channelZeroWeight p₁ W y :=
    le_antisymm ((iSup_channelZeroWeight_le_iff W p₀ p₁).2 (hp₀_max (Set.mem_univ p₁)))
      (hp₁_min (Set.mem_univ p₀))
  rw [← hp₀_cap, channelSibsonMutualInfo_zero_eq, heq_sup, hp₁_inf]

end OrderZero

/-! ### Fractional packing and transversal LP duality at order zero -/

section FractionalPackingDuality

/-- Fractional packing number $\alpha^*(W)$ of a discrete channel `W : DiscreteChannel X Y`:
$\sup \{ \sum_{x \in X} u(x) : u \ge 0,\; \forall y \in Y,\;
  \sum_{x : W(y \mid x) > 0} u(x) \le 1 \}$. -/
def fractionalPackingNumber {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) : ℝ :=
  sSup ((fun u : X → ℝ ↦ ∑ x : X, u x) ''
    {u : X → ℝ | (∀ x : X, 0 ≤ u x) ∧
      ∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1})

/-- Definitional unfolding of `fractionalPackingNumber`. -/
lemma fractionalPackingNumber_def {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) :
    fractionalPackingNumber W =
      sSup ((fun u : X → ℝ ↦ ∑ x : X, u x) ''
        {u : X → ℝ | (∀ x : X, 0 ≤ u x) ∧
          ∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1}) := rfl

/-- Fractional transversal number $\tau^*(W)$ of a discrete channel `W : DiscreteChannel X Y`:
$\inf \{ \sum_{y \in Y} v(y) : v \ge 0,\; \forall x \in X,\;
  \sum_{y : W(y \mid x) > 0} v(y) \ge 1 \}$. -/
def fractionalTransversalNumber {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  sInf ((fun v : Y → ℝ ↦ ∑ y : Y, v y) ''
    {v : Y → ℝ | (∀ y : Y, 0 ≤ v y) ∧
      ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y})

/-- Definitional unfolding of `fractionalTransversalNumber`. -/
lemma fractionalTransversalNumber_def {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) :
    fractionalTransversalNumber W =
      sInf ((fun v : Y → ℝ ↦ ∑ y : Y, v y) ''
        {v : Y → ℝ | (∀ y : Y, 0 ≤ v y) ∧
          ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y}) := rfl

/-- Zero-error independence number $\alpha(W)$ of a discrete channel `W : DiscreteChannel X Y`:
maximum cardinality of $S \subseteq X$ such that $\mathrm{supp}(W(\cdot \mid x))$ are pairwise
disjoint for $x \in S$. -/
def zeroErrorIndependenceNumber {X Y : Type*} (W : DiscreteChannel X Y) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset X,
    (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W x).support (W x').support) ∧ S.card = n}

/-- Definitional unfolding of `zeroErrorIndependenceNumber`. -/
lemma zeroErrorIndependenceNumber_def {X Y : Type*} (W : DiscreteChannel X Y) :
    zeroErrorIndependenceNumber W =
      sSup {n : ℕ | ∃ S : Finset X,
        (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W x).support (W x').support) ∧
          S.card = n} := rfl

/-- Output-cover number $\chi_{\mathrm{cov}}(W)$ of a discrete channel `W : DiscreteChannel X Y`:
minimum cardinality of $T \subseteq Y$ such that every $x \in X$ has some $y \in T$ with
$W(y \mid x) > 0$. -/
def outputCoverNumber {X Y : Type*} (W : DiscreteChannel X Y) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset Y, (∀ x : X, ∃ y ∈ T, 0 < W x y) ∧ T.card = n}

/-- Definitional unfolding of `outputCoverNumber`. -/
lemma outputCoverNumber_def {X Y : Type*} (W : DiscreteChannel X Y) :
    outputCoverNumber W =
      sInf {n : ℕ | ∃ T : Finset Y, (∀ x : X, ∃ y ∈ T, 0 < W x y) ∧ T.card = n} := rfl

private lemma bddAbove_fractionalPacking {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) :
    BddAbove ((fun u : X → ℝ ↦ ∑ x : X, u x) ''
      {u : X → ℝ | (∀ x : X, 0 ≤ u x) ∧
        ∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1}) := by
  refine ⟨(Fintype.card X : ℝ), ?_⟩
  rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
  calc ∑ x : X, u x
      ≤ ∑ _ : X, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
        obtain ⟨y₀, hy₀_pos⟩ := exists_pos_transition W x
        exact (Finset.single_le_sum (fun x' _ ↦ hu0 x')
          (Finset.mem_filter.2 ⟨Finset.mem_univ x, hy₀_pos⟩)).trans (hu1 y₀)
    _ = (Fintype.card X : ℝ) := by simp

private lemma bddBelow_fractionalTransversal {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) :
    BddBelow ((fun v : Y → ℝ ↦ ∑ y : Y, v y) ''
      {v : Y → ℝ | (∀ y : Y, 0 ≤ v y) ∧
        ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y}) :=
  ⟨0, by rintro _ ⟨v, ⟨hv0, _⟩, rfl⟩; exact Finset.sum_nonneg fun y _ ↦ hv0 y⟩

/-- Every feasible fractional packing vector lower-bounds `fractionalPackingNumber W`. -/
theorem le_fractionalPackingNumber {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y)
    {u : X → ℝ} (hu0 : ∀ x : X, 0 ≤ u x)
    (hu1 : ∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1) :
    ∑ x : X, u x ≤ fractionalPackingNumber W :=
  le_csSup (bddAbove_fractionalPacking W) ⟨u, ⟨hu0, hu1⟩, rfl⟩

/-- Every feasible fractional transversal vector upper-bounds `fractionalTransversalNumber W`. -/
theorem fractionalTransversalNumber_le {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y)
    {v : Y → ℝ} (hv0 : ∀ y : Y, 0 ≤ v y)
    (hv1 : ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y) :
    fractionalTransversalNumber W ≤ ∑ y : Y, v y :=
  csInf_le (bddBelow_fractionalTransversal W) ⟨v, ⟨hv0, hv1⟩, rfl⟩

/-- Weak LP duality: $\alpha^*(W) \le \tau^*(W)$ for every discrete channel `W`. -/
theorem fractionalPackingNumber_le_fractionalTransversalNumber {X Y : Type*}
    [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    fractionalPackingNumber W ≤ fractionalTransversalNumber W := by
  rw [fractionalPackingNumber_def]
  refine csSup_le ⟨0, ⟨0, ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩, by simp⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
  rw [fractionalTransversalNumber_def]
  have hfeas_v : (fun _ : Y ↦ (1 : ℝ)) ∈
      {v : Y → ℝ | (∀ y : Y, 0 ≤ v y) ∧
        ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y} := by
    refine ⟨fun _ ↦ zero_le_one, fun x ↦ ?_⟩
    obtain ⟨y₀, hy₀_pos⟩ := exists_pos_transition W x
    simpa using Finset.single_le_sum (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      (Finset.mem_filter.2 ⟨Finset.mem_univ y₀, hy₀_pos⟩)
  refine le_csInf ⟨∑ _ : Y, (1 : ℝ), ⟨fun _ ↦ 1, hfeas_v, rfl⟩⟩ ?_
  rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
  calc ∑ x : X, u x
      ≤ ∑ x : X, u x * ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y :=
        Finset.sum_le_sum fun x _ ↦ le_mul_of_one_le_right (hu0 x) (hv1 x)
    _ = ∑ x : X, ∑ y : Y, (if 0 < W x y then u x * v y else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ y : Y, ∑ x : X, (if 0 < W x y then u x * v y else 0) := Finset.sum_comm
    _ = ∑ y : Y, v y * ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    _ ≤ ∑ y : Y, v y :=
        Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hv0 y) (hu1 y)

/-- Lower bound $1 \le \alpha(W)$ on the zero-error independence number when `Nonempty X`. -/
theorem one_le_zeroErrorIndependenceNumber {X Y : Type*} [Finite X] [Nonempty X]
    (W : DiscreteChannel X Y) :
    1 ≤ zeroErrorIndependenceNumber W := by
  let _ := Fintype.ofFinite X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hbdd : BddAbove {n : ℕ | ∃ S : Finset X,
      (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W x).support (W x').support) ∧ S.card = n} :=
    ⟨Fintype.card X, by rintro n ⟨S, _, rfl⟩; exact S.card_le_univ⟩
  rw [zeroErrorIndependenceNumber_def]
  refine le_csSup hbdd ⟨{x₀}, fun x hx x' hx' hne ↦ ?_, Finset.card_singleton x₀⟩
  rw [Finset.mem_singleton] at hx hx'
  exact False.elim (hne (hx.trans hx'.symm))

/-- Upper bound $\alpha(W) \le \alpha^*(W)$ comparing the zero-error independence number and the
fractional packing number. -/
theorem zeroErrorIndependenceNumber_le_fractionalPackingNumber {X Y : Type*}
    [Fintype X] (W : DiscreteChannel X Y) :
    (zeroErrorIndependenceNumber W : ℝ) ≤ fractionalPackingNumber W := by
  classical
  set A : Set ℕ := {n : ℕ | ∃ S : Finset X,
    (∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → Disjoint (W x).support (W x').support) ∧ S.card = n}
  have hne : A.Nonempty := ⟨0, ∅, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), rfl⟩
  have hbdd : BddAbove A := ⟨Fintype.card X, by rintro n ⟨S, _, rfl⟩; exact S.card_le_univ⟩
  obtain ⟨S, hS_disj, hS_card⟩ := Nat.sSup_mem hne hbdd
  let u : X → ℝ := fun x ↦ if x ∈ S then 1 else 0
  have hu0 : ∀ x : X, 0 ≤ u x := fun x ↦ by dsimp [u]; split_ifs <;> norm_num
  have hu1 : ∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1 := by
    intro y
    have hfilt : ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x =
        ((Finset.univ.filter (fun x ↦ 0 < W x y ∧ x ∈ S)).card : ℝ) := by
      simp [u, Finset.filter_and]
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun x ↦ 0 < W x y ∧ x ∈ S)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx x' hx' ↦ ?_
      rw [Finset.mem_filter] at hx hx'
      by_contra hne_x
      exact Set.disjoint_left.1 (hS_disj x hx.2.2 x' hx'.2.2 hne_x)
        ((PMF.mem_support_iff (W x) y).2 hx.2.1.ne')
        ((PMF.mem_support_iff (W x') y).2 hx'.2.1.ne')
    exact_mod_cast hcard
  calc (zeroErrorIndependenceNumber W : ℝ)
      = (S.card : ℝ) := by rw [zeroErrorIndependenceNumber_def, hS_card]
    _ = ∑ x : X, u x := by simp [u]
    _ ≤ fractionalPackingNumber W := le_fractionalPackingNumber W hu0 hu1

/-- Upper bound $\tau^*(W) \le \chi_{\mathrm{cov}}(W)$ comparing the fractional transversal number
and the output-cover number. -/
theorem fractionalTransversalNumber_le_outputCoverNumber {X Y : Type*}
    [Fintype Y] (W : DiscreteChannel X Y) :
    fractionalTransversalNumber W ≤ outputCoverNumber W := by
  classical
  have hne : {n : ℕ | ∃ T : Finset Y, (∀ x : X, ∃ y ∈ T, 0 < W x y) ∧ T.card = n}.Nonempty :=
    ⟨Fintype.card Y, Finset.univ, fun x ↦ by
      obtain ⟨y₀, hy₀⟩ := exists_pos_transition W x; exact ⟨y₀, Finset.mem_univ y₀, hy₀⟩, rfl⟩
  obtain ⟨T, hT_cov, hT_card⟩ := Nat.sInf_mem hne
  let v : Y → ℝ := fun y ↦ if y ∈ T then 1 else 0
  have hv0 : ∀ y : Y, 0 ≤ v y := fun y ↦ by dsimp [v]; split_ifs <;> norm_num
  have hv1 : ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y := fun x ↦ by
    obtain ⟨y₀, hy₀T, hy₀W⟩ := hT_cov x
    have hvy₀ : v y₀ = 1 := ite_eq_left hy₀T
    rw [← hvy₀]
    exact Finset.single_le_sum (fun y _ ↦ hv0 y) (Finset.mem_filter.2 ⟨Finset.mem_univ y₀, hy₀W⟩)
  calc fractionalTransversalNumber W
      ≤ ∑ y : Y, v y := fractionalTransversalNumber_le W hv0 hv1
    _ = (T.card : ℝ) := by simp [v]
    _ = (outputCoverNumber W : ℝ) := by rw [outputCoverNumber_def, hT_card]

/-- Alphabet-size upper bound $\chi_{\mathrm{cov}}(W) \le |Y|$ on the output-cover number. -/
theorem outputCoverNumber_le_card {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) :
    outputCoverNumber W ≤ Fintype.card Y := by
  rw [outputCoverNumber_def]
  exact Nat.sInf_le ⟨Finset.univ, fun x ↦ by
    obtain ⟨y₀, hy₀⟩ := exists_pos_transition W x; exact ⟨y₀, Finset.mem_univ y₀, hy₀⟩, rfl⟩

private lemma fractionalPackingNumber_eq_of_isEmpty {X Y : Type*} [Fintype X] [IsEmpty X]
    (W : DiscreteChannel X Y) :
    fractionalPackingNumber W = 0 := by
  rw [fractionalPackingNumber_def]
  refine le_antisymm
    (csSup_le ⟨0, ⟨0, ⟨fun x ↦ IsEmpty.elim ‹IsEmpty X› x, fun _ ↦ by simp⟩, by simp⟩⟩
      (by rintro _ ⟨u, _, rfl⟩; simp))
    (le_csSup (bddAbove_fractionalPacking W)
      ⟨0, ⟨fun x ↦ IsEmpty.elim ‹IsEmpty X› x, fun _ ↦ by simp⟩, by simp⟩)

private lemma fractionalTransversalNumber_eq_of_isEmpty {X Y : Type*} [IsEmpty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    fractionalTransversalNumber W = 0 := by
  refine le_antisymm
    ((fractionalTransversalNumber_le W (fun _ ↦ le_rfl)
      (fun x ↦ IsEmpty.elim ‹IsEmpty X› x)).trans_eq (by simp)) ?_
  rw [fractionalTransversalNumber_def]
  exact Real.sInf_nonneg fun _ ⟨v, ⟨hv0, _⟩, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg fun y _ ↦ hv0 y

private lemma strong_lp_duality_aux {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    0 < (⨅ p : PMF X, ⨆ y : Y, channelZeroWeight p W y) ∧
      fractionalPackingNumber W = (⨅ p : PMF X, ⨆ y : Y, channelZeroWeight p W y)⁻¹ ∧
      fractionalTransversalNumber W = (⨅ p : PMF X, ⨆ y : Y, channelZeroWeight p W y)⁻¹ ∧
      (∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧
        (∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1) ∧
        ∑ x : X, u x = fractionalPackingNumber W) ∧
      (∃ v : Y → ℝ, (∀ y, 0 ≤ v y) ∧
        (∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y) ∧
        ∑ y : Y, v y = fractionalTransversalNumber W) := by
  classical
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  obtain ⟨pstar, hpstar_min, hpstar_inf⟩ := exists_isMinOn_max_channelZeroWeight W
  set μstar : ℝ := ⨅ p : PMF X, ⨆ y : Y, channelZeroWeight p W y
  have hμstar_pos : 0 < μstar := by
    rw [← hpstar_inf]
    exact lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (inv_card_le_iSup_channelZeroWeight pstar W)
  let E := EuclideanSpace ℝ Y
  let s : Set E := {w : E | ∀ y : Y, w y < μstar}
  let t : Set E := {u : E | ∃ p : PMF X, ∀ y : Y, u y = channelZeroWeight p W y}
  have hs_conv : Convex ℝ s := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab y
    change a * w₁ y + b * w₂ y < μstar
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hw₂ y
    · have h1 : a * w₁ y < a * μstar := mul_lt_mul_of_pos_left (hw₁ y) ha_pos
      have h2 : b * w₂ y ≤ b * μstar := mul_le_mul_of_nonneg_left (hw₂ y).le hb
      have h3 : a * w₁ y + b * w₂ y < (a + b) * μstar := by linarith
      rwa [hab, one_mul] at h3
  have hs_open : IsOpen s := by
    have hs_eq : s = ⋂ y : Y, {w : E | w y < μstar} := by ext w; simp [s]
    rw [hs_eq]
    exact isOpen_iInter_of_finite fun y ↦ isOpen_lt (PiLp.continuous_apply 2 _ y) continuous_const
  have ht_conv : Convex ℝ t := by
    rintro u₁ ⟨p₁, hu₁⟩ u₂ ⟨p₂, hu₂⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    refine ⟨p₁.mix hab' p₂, fun y ↦ ?_⟩
    change a * u₁ y + b * u₂ y = channelZeroWeight (p₁.mix hab' p₂) W y
    rw [hu₁ y, hu₂ y, channelZeroWeight_def, channelZeroWeight_def, channelZeroWeight_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    rfl
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro w hws ⟨p, hwt⟩
    obtain ⟨y_max, _, hy_max⟩ :=
      Finset.exists_max_image Finset.univ (channelZeroWeight p W) Finset.univ_nonempty
    have hsup_le : (⨆ y : Y, channelZeroWeight p W y) ≤ channelZeroWeight p W y_max :=
      ciSup_le fun y ↦ hy_max y (Finset.mem_univ y)
    have hinf_le : μstar ≤ ⨆ y : Y, channelZeroWeight p W y :=
      hpstar_inf ▸ hpstar_min (Set.mem_univ p)
    linarith [hws y_max, hwt y_max]
  obtain ⟨f, γ, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  let z : Y → ℝ := fun y ↦ f (EuclideanSpace.single y (1 : ℝ))
  have hf_eq : ∀ w : E, f w = ∑ y : Y, z y * w y := by
    intro w
    have hw_decomp : w = ∑ y : Y, w y • EuclideanSpace.single y (1 : ℝ) := by
      ext y'; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hw_decomp, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hz_nn : ∀ y : Y, 0 ≤ z y := by
    intro y₁
    by_contra! hneg
    set c₀ : ℝ := ∑ y : Y, z y * (μstar - 1)
    set R : ℝ := max 0 ((γ - c₀) / (-z y₁)) + 1
    let w : E := WithLp.toLp 2 (fun y : Y ↦ if y = y₁ then μstar - 1 - R else μstar - 1)
    have hws : w ∈ s := fun y ↦ by
      change (if y = y₁ then μstar - 1 - R else μstar - 1) < μstar
      have hR_pos : 0 < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      split_ifs <;> linarith
    have hfw_eq : f w = c₀ - R * z y₁ := by
      rw [hf_eq]
      have hterm : ∀ y : Y, z y * w y = z y * (μstar - 1) - if y = y₁ then R * z y₁ else 0 := by
        intro y
        change z y * (if y = y₁ then μstar - 1 - R else μstar - 1) = _
        split_ifs with hy <;> [subst hy; skip] <;> ring
      simp [hterm, Finset.sum_sub_distrib, c₀]
    have hR_gt : (γ - c₀) / (-z y₁) < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hmul_gt : γ - c₀ < R * (-z y₁) := (div_lt_iff₀ (neg_pos.2 hneg)).1 hR_gt
    exact (hfs w hws).not_gt (by rw [hfw_eq]; linarith)
  have hz_pos : 0 < ∑ y : Y, z y := by
    by_contra! hle
    have hz0 : ∀ y : Y, z y = 0 :=
      fun y ↦ (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hz_nn y').1
        (le_antisymm hle (Finset.sum_nonneg fun y' _ ↦ hz_nn y')) y (Finset.mem_univ y)
    have hf0 : ∀ w : E, f w = 0 := fun w ↦ by
      rw [hf_eq]; exact Finset.sum_eq_zero fun y _ ↦ by simp [hz0 y]
    let w₀ : E := WithLp.toLp 2 (fun _ : Y ↦ μstar - 1)
    let u₀ : E := WithLp.toLp 2 (channelZeroWeight pstar W)
    linarith [hfs w₀ (fun _ ↦ by change μstar - 1 < μstar; linarith), hf0 w₀,
      hft u₀ ⟨pstar, fun _ ↦ rfl⟩, hf0 u₀]
  set S_z : ℝ := ∑ y : Y, z y
  let qstar : Y → ℝ := fun y ↦ z y / S_z
  have hqstar_nn : ∀ y : Y, 0 ≤ qstar y := fun y ↦ div_nonneg (hz_nn y) hz_pos.le
  have hqstar_sum : ∑ y : Y, qstar y = 1 := by rw [← Finset.sum_div, div_self hz_pos.ne']
  have hqstar_ge : ∀ u ∈ t, μstar ≤ ∑ y : Y, qstar y * u y := by
    intro u hut
    by_contra! hlt
    let ε : ℝ := (μstar - ∑ y : Y, qstar y * u y) / 2
    have hε : 0 < ε := div_pos (sub_pos.2 hlt) zero_lt_two
    let wε : E := WithLp.toLp 2 (fun _ : Y ↦ μstar - ε)
    have h1 : f wε < f u :=
      (hfs wε (fun _ ↦ by change μstar - ε < μstar; linarith)).trans_le (hft u hut)
    have hfwε : f wε = S_z * (μstar - ε) := by
      rw [hf_eq, ← Finset.sum_mul]
    have hfu : f u = S_z * ∑ y : Y, qstar y * u y := by
      rw [hf_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [qstar]
      rw [← mul_assoc, mul_div_cancel₀ _ hz_pos.ne']
    rw [hfwε, hfu, mul_lt_mul_iff_right₀ hz_pos] at h1
    dsimp only [ε] at h1
    linarith
  let vstar : Y → ℝ := fun y ↦ qstar y / μstar
  have hvstar0 : ∀ y : Y, 0 ≤ vstar y := fun y ↦ div_nonneg (hqstar_nn y) hμstar_pos.le
  have hvstar1 : ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), vstar y := by
    intro x
    let u_x : E := WithLp.toLp 2 (channelZeroWeight (PMF.pure x) W)
    have hux_eval : ∀ y : Y, u_x y = if 0 < W x y then 1 else 0 := fun y ↦ by
      change channelZeroWeight (PMF.pure x) W y = _
      rw [channelZeroWeight_def, Finset.sum_filter, Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [PMF.pure_apply, hx']
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    have hsum_q : μstar ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), qstar y := by
      have hge := hqstar_ge u_x ⟨PMF.pure x, fun _ ↦ rfl⟩
      simpa [hux_eval, ← Finset.sum_filter] using hge
    rw [← Finset.sum_div, le_div_iff₀ hμstar_pos, one_mul]
    exact hsum_q
  have hvstar_sum : ∑ y : Y, vstar y = μstar⁻¹ := by rw [← Finset.sum_div, hqstar_sum, one_div]
  let ustar : X → ℝ := fun x ↦ (pstar x).toReal / μstar
  have hustar0 : ∀ x : X, 0 ≤ ustar x := fun x ↦ div_nonneg ENNReal.toReal_nonneg hμstar_pos.le
  have hustar1 : ∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), ustar x ≤ 1 := fun y ↦ by
    rw [← Finset.sum_div, div_le_one hμstar_pos, ← channelZeroWeight_def, ← hpstar_inf]
    exact le_ciSup (Finite.bddAbove_range _) y
  have hustar_sum : ∑ x : X, ustar x = μstar⁻¹ := by
    rw [← Finset.sum_div, pstar.sum_toReal_eq_one, one_div]
  have hpack_eq : fractionalPackingNumber W = μstar⁻¹ :=
    le_antisymm
      ((fractionalPackingNumber_le_fractionalTransversalNumber W).trans
        ((fractionalTransversalNumber_le W hvstar0 hvstar1).trans_eq hvstar_sum))
      (hustar_sum ▸ le_fractionalPackingNumber W hustar0 hustar1)
  have htrans_eq : fractionalTransversalNumber W = μstar⁻¹ :=
    le_antisymm ((fractionalTransversalNumber_le W hvstar0 hvstar1).trans_eq hvstar_sum)
      (hpack_eq ▸ fractionalPackingNumber_le_fractionalTransversalNumber W)
  exact ⟨hμstar_pos, hpack_eq, htrans_eq,
    ⟨ustar, hustar0, hustar1, hustar_sum.trans hpack_eq.symm⟩,
    ⟨vstar, hvstar0, hvstar1, hvstar_sum.trans htrans_eq.symm⟩⟩

/-- **Strong LP duality**: the fractional packing number and fractional transversal number of any
discrete channel coincide: $\alpha^*(W) = \tau^*(W)$. -/
theorem fractionalPackingNumber_eq_fractionalTransversalNumber {X Y : Type*}
    [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    fractionalPackingNumber W = fractionalTransversalNumber W := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [fractionalPackingNumber_eq_of_isEmpty, fractionalTransversalNumber_eq_of_isEmpty]
  · obtain ⟨_, hpack, htrans, _⟩ := strong_lp_duality_aux W
    exact hpack.trans htrans.symm

/-- Attainment of the fractional packing number $\alpha^*(W)$ on its feasible set. -/
theorem exists_isMaxOn_fractionalPacking {X Y : Type*} [Fintype X] [Finite Y]
    (W : DiscreteChannel X Y) :
    ∃ u : X → ℝ, (∀ x : X, 0 ≤ u x) ∧
      (∀ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ 0 < W x y), u x ≤ 1) ∧
      ∑ x : X, u x = fractionalPackingNumber W := by
  let _ := Fintype.ofFinite Y
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨0, fun x ↦ IsEmpty.elim ‹IsEmpty X› x, fun _ ↦ by simp,
      by simp [fractionalPackingNumber_eq_of_isEmpty]⟩
  · exact (strong_lp_duality_aux W).2.2.2.1

/-- Attainment of the fractional transversal number $\tau^*(W)$ on its feasible set. -/
theorem exists_isMinOn_fractionalTransversal {X Y : Type*} [Finite X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ∃ v : Y → ℝ, (∀ y : Y, 0 ≤ v y) ∧
      (∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y) ∧
      ∑ y : Y, v y = fractionalTransversalNumber W := by
  let _ := Fintype.ofFinite X
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨0, fun _ ↦ le_rfl, fun x ↦ IsEmpty.elim ‹IsEmpty X› x,
      by simp [fractionalTransversalNumber_eq_of_isEmpty]⟩
  · exact (strong_lp_duality_aux W).2.2.2.2

/-- Logarithmic fractional packing formula for order-$0$ Rényi channel capacity:
$R_0(W) = \log \alpha^*(W)$. -/
theorem renyiCapacity_zero_eq_log_fractionalPackingNumber {X Y : Type*}
    [Fintype X] [Finite Y] (W : DiscreteChannel X Y) :
    renyiCapacity 0 W = Real.log (fractionalPackingNumber W) := by
  let _ := Fintype.ofFinite Y
  rcases isEmpty_or_nonempty X with _ | _
  · simp [fractionalPackingNumber_eq_of_isEmpty]
  · obtain ⟨_, hpack, _⟩ := strong_lp_duality_aux W
    rw [renyiCapacity_zero_eq_neg_log_min_max, hpack, Real.log_inv]

/-- Logarithmic fractional transversal formula for order-$0$ Rényi channel capacity:
$R_0(W) = \log \tau^*(W)$. -/
theorem renyiCapacity_zero_eq_log_fractionalTransversalNumber {X Y : Type*}
    [Finite X] [Fintype Y] (W : DiscreteChannel X Y) :
    renyiCapacity 0 W = Real.log (fractionalTransversalNumber W) := by
  let _ := Fintype.ofFinite X
  rw [renyiCapacity_zero_eq_log_fractionalPackingNumber,
    fractionalPackingNumber_eq_fractionalTransversalNumber]

private lemma one_le_fractionalPackingNumber {X Y : Type*} [Fintype X] [Nonempty X]
    (W : DiscreteChannel X Y) :
    1 ≤ fractionalPackingNumber W :=
  le_trans (by exact_mod_cast one_le_zeroErrorIndependenceNumber W)
    (zeroErrorIndependenceNumber_le_fractionalPackingNumber W)

/-- Equivalence between $R_0(W) > 0$ and $\alpha^*(W) > 1$ when `Nonempty X`. -/
theorem renyiCapacity_zero_pos_iff_one_lt_fractionalPackingNumber {X Y : Type*}
    [Fintype X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    0 < renyiCapacity 0 W ↔ 1 < fractionalPackingNumber W := by
  rw [renyiCapacity_zero_eq_log_fractionalPackingNumber]
  exact Real.log_pos_iff (zero_le_one.trans (one_le_fractionalPackingNumber W))

/-- Combinatorial characterization of $\alpha^*(W) > 1$: no single output symbol `y₀ : Y` has
strictly positive transition probability `0 < W x y₀` from every input `x : X`. -/
theorem one_lt_fractionalPackingNumber_iff {X Y : Type*}
    [Fintype X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    1 < fractionalPackingNumber W ↔ ¬ ∃ y₀ : Y, ∀ x : X, 0 < W x y₀ := by
  classical
  let _ := Fintype.ofFinite Y
  have h1 : 1 ≤ fractionalTransversalNumber W :=
    (one_le_fractionalPackingNumber W).trans_eq
      (fractionalPackingNumber_eq_fractionalTransversalNumber W)
  rw [fractionalPackingNumber_eq_fractionalTransversalNumber]
  refine ⟨fun hgt ⟨y₀, hy₀⟩ ↦ ?_, fun hno ↦ lt_of_le_of_ne h1 fun heq ↦ hno ?_⟩
  · let v : Y → ℝ := fun y ↦ if y = y₀ then 1 else 0
    have hv0 : ∀ y : Y, 0 ≤ v y := fun y ↦ by dsimp [v]; split_ifs <;> norm_num
    have hv1 : ∀ x : X, 1 ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y := fun x ↦ by
      have hvy₀ : v y₀ = 1 := ite_eq_left rfl
      rw [← hvy₀]
      exact Finset.single_le_sum (fun y _ ↦ hv0 y)
        (Finset.mem_filter.2 ⟨Finset.mem_univ y₀, hy₀ x⟩)
    have hsum_v : ∑ y : Y, v y = 1 := by
      rw [Finset.sum_eq_single y₀]
      · exact ite_eq_left rfl
      · intro y _ hy; exact ite_eq_right fun h ↦ False.elim (hy h)
      · intro h; exact False.elim (h (Finset.mem_univ y₀))
    linarith [(fractionalTransversalNumber_le W hv0 hv1).trans_eq hsum_v]
  · obtain ⟨v, hv0, hv1, hv_sum⟩ := exists_isMinOn_fractionalTransversal W
    rw [← heq] at hv_sum
    have hex_pos : ∃ y₀ : Y, 0 < v y₀ := by
      by_contra! hle0
      linarith [Finset.sum_eq_zero fun y (_ : y ∈ Finset.univ) ↦ le_antisymm (hle0 y) (hv0 y)]
    obtain ⟨y₀, hy₀_pos⟩ := hex_pos
    refine ⟨y₀, fun x ↦ ?_⟩
    by_contra hnot
    have hsub : Finset.univ.filter (fun y ↦ 0 < W x y) ⊆ Finset.univ.erase y₀ := fun y hy ↦
      Finset.mem_erase.2 ⟨fun hy_eq ↦ hnot (hy_eq ▸ (Finset.mem_filter.1 hy).2), Finset.mem_univ y⟩
    have hsum_le : ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < W x y), v y ≤
        ∑ y ∈ Finset.univ.erase y₀, v y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hv0 y
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ y₀), hv_sum] at hsum_le
    linarith [hv1 x]

/-- Equivalence between `2 ≤ outputCoverNumber W` and absence of a universally reachable output
symbol when `Nonempty X`. -/
theorem two_le_outputCoverNumber_iff {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    2 ≤ outputCoverNumber W ↔ ¬ ∃ y₀ : Y, ∀ x : X, 0 < W x y₀ := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have h1 : 1 ≤ outputCoverNumber W := by
    exact_mod_cast (one_le_fractionalPackingNumber W).trans
      ((fractionalPackingNumber_eq_fractionalTransversalNumber W).symm ▸
        fractionalTransversalNumber_le_outputCoverNumber W)
  refine ⟨fun h2 ⟨y₀, hy₀⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hle1 : outputCoverNumber W ≤ 1 := by
      rw [outputCoverNumber_def]
      exact Nat.sInf_le ⟨{y₀}, fun x ↦ ⟨y₀, Finset.mem_singleton_self y₀, hy₀ x⟩, rfl⟩
    omega
  · by_contra! hlt2
    have heq1 : outputCoverNumber W = 1 := by omega
    have hne : {n : ℕ | ∃ T : Finset Y, (∀ x : X, ∃ y ∈ T, 0 < W x y) ∧ T.card = n}.Nonempty :=
      ⟨Fintype.card Y, Finset.univ, fun x ↦ by
        obtain ⟨y₀, hy₀⟩ := exists_pos_transition W x; exact ⟨y₀, Finset.mem_univ y₀, hy₀⟩, rfl⟩
    obtain ⟨T, hT_cov, hT_card⟩ := Nat.sInf_mem hne
    rw [← outputCoverNumber_def, heq1] at hT_card
    obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.1 hT_card
    subst hy₀_eq
    exact hno ⟨y₀, fun x ↦ by
      obtain ⟨y, hy, hyW⟩ := hT_cov x; rwa [Finset.mem_singleton.1 hy] at hyW⟩

/-- Positivity characterization of order-$0$ Rényi channel capacity:
$R_0(W) > 0$ if and only if no single output symbol `y₀ : Y` satisfies `0 < W x y₀` for all
`x : X`. -/
theorem renyiCapacity_zero_pos_iff {X Y : Type*}
    [Finite X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    0 < renyiCapacity 0 W ↔ ¬ ∃ y₀ : Y, ∀ x : X, 0 < W x y₀ := by
  let _ := Fintype.ofFinite X
  exact (renyiCapacity_zero_pos_iff_one_lt_fractionalPackingNumber W).trans
    (one_lt_fractionalPackingNumber_iff W)

/-- Equivalence list (`List.TFAE`) uniting $R_0(W) > 0$, $\alpha^*(W) > 1$, absence of a
universally reachable output symbol, and $\chi_{\mathrm{cov}}(W) \ge 2$. -/
theorem tfae_renyiCapacity_zero_pos {X Y : Type*}
    [Fintype X] [Nonempty X] [Finite Y] (W : DiscreteChannel X Y) :
    [0 < renyiCapacity 0 W, 1 < fractionalPackingNumber W,
      ¬ ∃ y₀ : Y, ∀ x : X, 0 < W x y₀, 2 ≤ outputCoverNumber W].TFAE := by
  tfae_have 1 ↔ 2 := renyiCapacity_zero_pos_iff_one_lt_fractionalPackingNumber W
  tfae_have 2 ↔ 3 := one_lt_fractionalPackingNumber_iff W
  tfae_have 4 ↔ 3 := two_le_outputCoverNumber_iff W
  tfae_finish

end FractionalPackingDuality
end InformationTheory
end
