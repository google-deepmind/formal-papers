module

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Coding.PolarCode.Transform

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Symmetric Channel Capacity, Channel Upgrading, and Polar Code Nesting

This module develops uniform-input (symmetric) channel capacity and dispersion, stochastic channel
upgrading (`IsChannelUpgraded`), data processing inequalities for mutual information, capacity, and
the Bhattacharyya coefficient, Arıkan's synthetic polarized subchannels over
`InformationTheory.polarTransformMatrix`, exact capacity conservation under channel polarization,
and polar code nesting with respect to both capacity and Bhattacharyya thresholds.

## Main declarations

* `InformationTheory.symOutputPMF`, `InformationTheory.symCapacity`,
  `InformationTheory.symDispersion`, `InformationTheory.symCapacity_congr`,
  `InformationTheory.channelMutualInfo_pi_dmcExtend`, `InformationTheory.symCapacity_dmcExtend`:
  uniform-input output distribution, symmetric capacity and dispersion, alphabet-equivalence
  invariance, and additivity over memoryless extensions.
* `InformationTheory.IsChannelUpgraded`, `InformationTheory.IsChannelUpgraded.refl`,
  `InformationTheory.IsChannelUpgraded.trans`, `InformationTheory.isChannelUpgraded_map`,
  `InformationTheory.isChannelUpgraded_of_output_equiv`,
  `InformationTheory.channelMutualInfo_channelJointPMF_right`,
  `InformationTheory.IsChannelUpgraded.channelMutualInfo_le`,
  `InformationTheory.IsChannelUpgraded.symCapacity_le`,
  `InformationTheory.IsChannelUpgraded.infoCapacity_le`,
  `InformationTheory.IsChannelUpgraded.bhattacharyyaCoeff_le`,
  `InformationTheory.pmf_pi_bind`, `InformationTheory.IsChannelUpgraded.dmcExtend`: stochastic
  channel upgrading preorder, data processing inequalities, and product preservation.
* `InformationTheory.polarEncodeEquiv`, `InformationTheory.assemblePolarInput`,
  `InformationTheory.assemblePolarInputEquiv`, `InformationTheory.polarizedSubchannel`,
  `InformationTheory.toReal_polarizedSubchannel_apply`,
  `InformationTheory.IsChannelUpgraded.polarizedSubchannel`,
  `InformationTheory.sum_polarizedSubchannel_symCapacity_eq`,
  `InformationTheory.mean_polarizedSubchannel_symCapacity_eq`: Arıkan's involutive polar encoding
  bijection, synthetic polarized subchannels, upgrading preservation, and capacity conservation.
* `InformationTheory.goodPolarIndices`, `InformationTheory.badPolarIndices`,
  `InformationTheory.unpolarizedIndices`, `InformationTheory.bhattacharyyaGoodIndices`,
  `InformationTheory.IsChannelUpgraded.goodPolarIndices_subset`,
  `InformationTheory.IsChannelUpgraded.bhattacharyyaGoodIndices_subset`: polarized index sets and
  polar code nesting under channel upgrading.
* `InformationTheory.isChannelUpgraded_binarySymmetricChannel`,
  `InformationTheory.bhattacharyyaCoeff_binarySymmetricChannel`,
  `InformationTheory.symCapacity_binarySymmetricChannel`,
  `InformationTheory.exists_binarySymmetricChannel_upgrading_witness`: binary symmetric channel
  upgrading and strict polar nesting witness.

## References

* Jincheng Dai, Jinnan Piao, Kai Niu, *Progressive Rate-Filling: A Framework for Agile
  Construction of Multilevel Polar-Coded Modulation*, arXiv:2011.10308 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Symmetric channel output, capacity, and dispersion -/

section SymmetricChannelQuantities

variable {X Y : Type*} [Fintype X] [Nonempty X]

/-- Uniform-input channel output distribution
`(symOutputPMF W)(y) = ∑_{x ∈ X} |X|⁻¹ W(y | x)` of a discrete memoryless channel `W`. -/
def symOutputPMF (W : DiscreteChannel X Y) : PMF Y :=
  channelOutputPMF (PMF.uniformFintype X) W

/-- Definitional unfolding of `InformationTheory.symOutputPMF`. -/
theorem symOutputPMF_def (W : DiscreteChannel X Y) :
    symOutputPMF W = channelOutputPMF (PMF.uniformFintype X) W := (rfl)

/-- Real-valued pointwise formula for `symOutputPMF W y`. -/
theorem toReal_symOutputPMF_apply (W : DiscreteChannel X Y) (y : Y) :
    (symOutputPMF W y).toReal =
      ∑ x : X, (1 / (Fintype.card X : ℝ)) * (W x y).toReal := by
  rw [symOutputPMF_def, toReal_channelOutputPMF_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

variable [Fintype Y]

/-- Symmetric (uniform-input) mutual information capacity $I(W)$ (in bits) of a discrete
memoryless channel `W : DiscreteChannel X Y` under uniform input `PMF.uniformFintype X`. -/
def symCapacity (W : DiscreteChannel X Y) : ℝ :=
  channelMutualInfo (PMF.uniformFintype X) W

/-- Definitional unfolding of `InformationTheory.symCapacity`. -/
theorem symCapacity_def (W : DiscreteChannel X Y) :
    symCapacity W = channelMutualInfo (PMF.uniformFintype X) W := (rfl)

/-- Symmetric capacity is nonnegative: `0 ≤ symCapacity W`. -/
theorem symCapacity_nonneg (W : DiscreteChannel X Y) : 0 ≤ symCapacity W :=
  channelMutualInfo_nonneg (PMF.uniformFintype X) W

/-- Symmetric capacity never exceeds the Shannon information capacity `infoCapacity W`. -/
theorem symCapacity_le_infoCapacity (W : DiscreteChannel X Y) :
    symCapacity W ≤ infoCapacity W :=
  channelMutualInfo_le_infoCapacity (PMF.uniformFintype X) W

/-- Input-alphabet cardinality upper bound `symCapacity W ≤ log₂ |X|`. -/
theorem symCapacity_le_logb_card (W : DiscreteChannel X Y) :
    symCapacity W ≤ Real.logb 2 (Fintype.card X) :=
  channelMutualInfo_le_logb_card_left (PMF.uniformFintype X) W

/-- On a binary input alphabet `ZMod 2`, symmetric capacity satisfies `symCapacity W ≤ 1`. -/
theorem symCapacity_le_one (W : DiscreteChannel (ZMod 2) Y) : symCapacity W ≤ 1 := by
  refine (symCapacity_le_logb_card W).trans_eq ?_
  rw [ZMod.card 2, Nat.cast_ofNat, Real.logb, div_self (Real.log_pos one_lt_two).ne']

/-- Explicit base-$2$ double-sum formula for `symCapacity W`. -/
theorem symCapacity_eq_sum (W : DiscreteChannel X Y) :
    symCapacity W =
      ∑ x : X, ∑ y : Y,
        (1 / (Fintype.card X : ℝ)) * (W x y).toReal *
          Real.logb 2 ((W x y).toReal /
            (∑ x' : X, (1 / (Fintype.card X : ℝ)) * (W x' y).toReal)) := by
  rw [symCapacity_def, channelMutualInfo_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
    ← symOutputPMF_def, toReal_symOutputPMF_apply]
  simp only [one_div]

/-- Invariance of `symCapacity` under input and output alphabet equivalences. -/
theorem symCapacity_congr {X' Y' : Type*} [Fintype X'] [Nonempty X'] [Fintype Y']
    (W : DiscreteChannel X Y) (eX : X' ≃ X) (eY : Y ≃ Y') :
    symCapacity (fun x' : X' ↦ (W (eX x')).map eY) = symCapacity W := by
  have hcard : Fintype.card X' = Fintype.card X := Fintype.card_congr eX
  have hmap : ∀ (p : PMF Y) (y : Y), ((p.map eY) (eY y)).toReal = (p y).toReal := fun p y ↦ by
    classical
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [eY.injective.ne hy'.symm]
  have hout : ∀ y : Y,
      (∑ x' : X', (1 / (Fintype.card X : ℝ)) * (((W (eX x')).map eY) (eY y)).toReal) =
        ∑ x : X, (1 / (Fintype.card X : ℝ)) * (W x y).toReal := fun y ↦ by
    simp_rw [hmap]
    exact eX.sum_comp fun x : X ↦ (1 / (Fintype.card X : ℝ)) * (W x y).toReal
  rw [symCapacity_eq_sum, symCapacity_eq_sum, ← eX.sum_comp]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [← eY.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hmap, hcard, hout y]

/-- Symmetric (uniform-input) channel dispersion $V(W) = \mathrm{Var}(\iota_{p_{\mathrm{unif}}, W})$
of a discrete memoryless channel `W : DiscreteChannel X Y`. -/
def symDispersion (W : DiscreteChannel X Y) : ℝ :=
  channelInfoVariance (PMF.uniformFintype X) W

/-- Definitional unfolding of `InformationTheory.symDispersion`. -/
theorem symDispersion_def (W : DiscreteChannel X Y) :
    symDispersion W = channelInfoVariance (PMF.uniformFintype X) W := (rfl)

/-- Symmetric channel dispersion is always nonnegative: `0 ≤ symDispersion W`. -/
theorem symDispersion_nonneg (W : DiscreteChannel X Y) : 0 ≤ symDispersion W :=
  channelInfoVariance_nonneg (PMF.uniformFintype X) W

/-- Second-moment decomposition of `symDispersion W`. -/
theorem symDispersion_eq_sum_sub_sq (W : DiscreteChannel X Y) :
    symDispersion W =
      (∑ x : X, ∑ y : Y,
        (1 / (Fintype.card X : ℝ)) * (W x y).toReal *
          (Real.logb 2 ((W x y).toReal / (symOutputPMF W y).toReal)) ^ 2) -
        (symCapacity W) ^ 2 := by
  let p := PMF.uniformFintype X
  have hmean := sum_channelJointPMF_mul_channelInfoDensity p W
  have hprob := (channelJointPMF p W).sum_toReal_eq_one
  have hexp :
      (∑ z : X × Y, (channelJointPMF p W z).toReal *
        (channelInfoDensity p W z - channelMutualInfo p W) ^ 2) =
      (∑ z : X × Y, (channelJointPMF p W z).toReal * (channelInfoDensity p W z) ^ 2) -
        (channelMutualInfo p W) ^ 2 := by
    have hpt : ∀ z : X × Y,
        (channelJointPMF p W z).toReal *
          (channelInfoDensity p W z - channelMutualInfo p W) ^ 2 =
        (channelJointPMF p W z).toReal * (channelInfoDensity p W z) ^ 2 -
          2 * channelMutualInfo p W *
            ((channelJointPMF p W z).toReal * channelInfoDensity p W z) +
          (channelMutualInfo p W) ^ 2 * (channelJointPMF p W z).toReal := fun z ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hprob]
    ring
  rw [symDispersion_def, channelInfoVariance_def, hexp, symCapacity_def, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, channelInfoDensity_def, symOutputPMF_def]

end SymmetricChannelQuantities

section ProductExtensionCapacity

/-- Mutual information of an `N`-fold memoryless channel extension `dmcExtend N W` under an
i.i.d. product prior `PMF.pi (fun _ : Fin N ↦ p)` equals `N * channelMutualInfo p W`. -/
theorem channelMutualInfo_pi_dmcExtend {X Y : Type*} [Fintype X] [Fintype Y]
    (N : ℕ) (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo (PMF.pi fun _ : Fin N ↦ p) (dmcExtend N W) =
      (N : ℝ) * channelMutualInfo p W := by
  have hsum := sum_channelJointPMF_pi_mul_blockInfoDensity N p W
  have hlhs :
      (∑ z : (Fin N → X) × (Fin N → Y),
        (channelJointPMF (PMF.pi fun _ : Fin N ↦ p) (dmcExtend N W) z).toReal *
          blockInfoDensity N p W z.1 z.2) =
        channelMutualInfo (PMF.pi fun _ : Fin N ↦ p) (dmcExtend N W) := by
    rw [Fintype.sum_prod_type, channelMutualInfo_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelJointPMF_apply, ENNReal.toReal_mul]
    by_cases hpx : (PMF.pi (fun _ : Fin N ↦ p) x) = 0
    · rw [hpx, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul]
    by_cases hwy : dmcExtend N W x y = 0
    · rw [hwy, ENNReal.toReal_zero, mul_zero, zero_mul, zero_mul]
    congr 1
    have hx_pos : ∀ i : Fin N, (p (x i)).toReal ≠ 0 := fun i ↦ by
      have hne : p (x i) ≠ 0 := fun hzero ↦
        hpx (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hzero)
      exact (ENNReal.toReal_pos hne (p.apply_ne_top _)).ne'
    have hy_pos : ∀ i : Fin N, (W (x i) (y i)).toReal ≠ 0 := fun i ↦ by
      have hne : W (x i) (y i) ≠ 0 := fun hzero ↦ by
        apply hwy
        rw [dmcExtend_apply, PMF.pi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
      exact (ENNReal.toReal_pos hne ((W (x i)).apply_ne_top _)).ne'
    have hq_pos : ∀ i : Fin N, (channelOutputPMF p W (y i)).toReal ≠ 0 := fun i ↦ by
      have hpos : 0 < (channelOutputPMF p W (y i)).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le
          (mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (hx_pos i).symm)
            (lt_of_le_of_ne ENNReal.toReal_nonneg (hy_pos i).symm))
          (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y i)).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ (x i)))
      exact hpos.ne'
    rw [channelOutputPMF_pi_dmcExtend, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
      Real.log_prod fun i _ ↦ div_ne_zero (hy_pos i) (hq_pos i), Finset.sum_div,
      blockInfoDensity_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [channelInfoDensity_def, Real.logb]
  linarith

/-- Symmetric capacity of an `N`-fold memoryless channel extension `dmcExtend N W` equals
`N * symCapacity W`. -/
theorem symCapacity_dmcExtend {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (N : ℕ) (W : DiscreteChannel X Y) :
    symCapacity (dmcExtend N W) = (N : ℝ) * symCapacity W := by
  have hunif :
      PMF.uniformFintype (Fin N → X) = PMF.pi (fun _ : Fin N ↦ PMF.uniformFintype X) := by
    ext x
    rw [PMF.uniformFintype_apply, PMF.pi_apply]
    simp [Fintype.card_pi, Finset.prod_const, ENNReal.inv_pow]
  rw [symCapacity_def, hunif, channelMutualInfo_pi_dmcExtend, ← symCapacity_def]

end ProductExtensionCapacity

/-! ### Channel upgrading and data processing inequalities -/

section ChannelUpgrading

/-- A discrete channel `W' : DiscreteChannel X Y'` is **upgraded** with respect to
`W'' : DiscreteChannel X Y''` ($W' \succeq W''$, equivalently $W''$ is stochastically degraded
from $W'$) if there exists a degradation channel `Q : DiscreteChannel Y' Y''` such that
`W'' x = (W' x).bind Q` for every input `x : X`. -/
def IsChannelUpgraded {X Y' Y'' : Type*}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'') : Prop :=
  ∃ Q : DiscreteChannel Y' Y'', ∀ x : X, W'' x = (W' x).bind Q

/-- Definitional unfolding of `InformationTheory.IsChannelUpgraded`. -/
theorem isChannelUpgraded_def {X Y' Y'' : Type*}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'') :
    IsChannelUpgraded W' W'' ↔
      ∃ Q : DiscreteChannel Y' Y'', ∀ x : X, W'' x = (W' x).bind Q := Iff.rfl

/-- Characterization of `InformationTheory.IsChannelUpgraded`. -/
theorem isChannelUpgraded_iff {X Y' Y'' : Type*}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'') :
    IsChannelUpgraded W' W'' ↔
      ∃ Q : DiscreteChannel Y' Y'', ∀ x : X, W'' x = (W' x).bind Q := Iff.rfl

/-- Channel upgrading is reflexive (`W ⪰ W` via `PMF.pure`). -/
@[refl]
theorem IsChannelUpgraded.refl {X Y : Type*} (W : DiscreteChannel X Y) :
    IsChannelUpgraded W W :=
  ⟨PMF.pure, fun x ↦ (PMF.bind_pure (W x)).symm⟩

/-- Channel upgrading is transitive (`W₁ ⪰ W₂ → W₂ ⪰ W₃ → W₁ ⪰ W₃`). -/
theorem IsChannelUpgraded.trans {X Y₁ Y₂ Y₃ : Type*}
    {W₁ : DiscreteChannel X Y₁} {W₂ : DiscreteChannel X Y₂} {W₃ : DiscreteChannel X Y₃}
    (h12 : IsChannelUpgraded W₁ W₂) (h23 : IsChannelUpgraded W₂ W₃) :
    IsChannelUpgraded W₁ W₃ := by
  rcases h12 with ⟨Q₁, hQ₁⟩
  rcases h23 with ⟨Q₂, hQ₂⟩
  exact ⟨fun y₁ ↦ (Q₁ y₁).bind Q₂, fun x ↦ by rw [hQ₂ x, hQ₁ x, PMF.bind_bind]⟩

/-- Any channel post-processed by a deterministic map `g : Y' → Y''` is degraded with respect to
the original channel. -/
theorem isChannelUpgraded_map {X Y' Y'' : Type*}
    (W' : DiscreteChannel X Y') (g : Y' → Y'') :
    IsChannelUpgraded W' (fun x ↦ (W' x).map g) :=
  ⟨fun y' ↦ PMF.pure (g y'), fun _ ↦ rfl⟩

/-- If `W''` is obtained from `W'` by applying an output equivalence `e : Y' ≃ Y''`, then
`W' ⪰ W''`. -/
theorem isChannelUpgraded_of_output_equiv {X Y' Y'' : Type*}
    (W' : DiscreteChannel X Y') (W'' : DiscreteChannel X Y'') (e : Y' ≃ Y'')
    (h : ∀ x : X, W'' x = (W' x).map e) :
    IsChannelUpgraded W' W'' :=
  ⟨fun y' ↦ PMF.pure (e y'), h⟩

/-- Coupling a channel `W' : DiscreteChannel X Y'` with a transition kernel
`Q : DiscreteChannel Y' Y''` to output the joint pair `(y', y'') ∈ Y' × Y''` preserves mutual
information: $I(p, x \mapsto W'(x) \ltimes Q) = I(p, W')$. -/
theorem channelMutualInfo_channelJointPMF_right {X Y' Y'' : Type*}
    [Fintype X] [Fintype Y'] [Fintype Y''] (p : PMF X)
    (W' : DiscreteChannel X Y') (Q : DiscreteChannel Y' Y'') :
    channelMutualInfo p (fun x ↦ channelJointPMF (W' x) Q) = channelMutualInfo p W' := by
  have hout_eq :
      channelOutputPMF p (fun x ↦ channelJointPMF (W' x) Q) =
        channelJointPMF (channelOutputPMF p W') Q := by
    rw [channelOutputPMF_def, channelJointPMF_def, channelOutputPMF_def, PMF.bind_bind]; rfl
  rw [channelMutualInfo_def, channelMutualInfo_def, hout_eq,
    pmfShannonEntropyReal_channelJointPMF]
  simp_rw [pmfShannonEntropyReal_channelJointPMF (W' _) Q, mul_add, Finset.sum_add_distrib]
  have hcancel :
      (∑ y' : Y', (channelOutputPMF p W' y').toReal * pmfShannonEntropyReal (Q y')) =
        ∑ x : X, (p x).toReal * ∑ y' : Y', (W' x y').toReal * pmfShannonEntropyReal (Q y') := by
    simp_rw [toReal_channelOutputPMF_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
  rw [hcancel]
  ring

/-- **Data Processing Inequality for Channel Upgrading**: if `IsChannelUpgraded W' W''`, then
`channelMutualInfo p W'' ≤ channelMutualInfo p W'` for every input distribution `p : PMF X`. -/
theorem IsChannelUpgraded.channelMutualInfo_le {X Y' Y'' : Type*}
    [Fintype X] [Fintype Y'] [Fintype Y'']
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') (p : PMF X) :
    channelMutualInfo p W'' ≤ channelMutualInfo p W' := by
  rcases h with ⟨Q, hQ⟩
  have hW'' : W'' = fun x ↦ (channelJointPMF (W' x) Q).map Prod.snd := by
    funext x; rw [hQ x, map_snd_channelJointPMF, channelOutputPMF_def]
  rw [hW'']
  exact (channelMutualInfo_map_le p (fun x ↦ channelJointPMF (W' x) Q) Prod.snd).trans_eq
    (channelMutualInfo_channelJointPMF_right p W' Q)

/-- **Symmetric Capacity Monotonicity under Channel Upgrading**: if `IsChannelUpgraded W' W''`,
then `symCapacity W'' ≤ symCapacity W'`. -/
theorem IsChannelUpgraded.symCapacity_le {X Y' Y'' : Type*}
    [Fintype X] [Nonempty X] [Fintype Y'] [Fintype Y'']
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') :
    symCapacity W'' ≤ symCapacity W' :=
  h.channelMutualInfo_le (PMF.uniformFintype X)

/-- **Information Capacity Monotonicity under Channel Upgrading**: if `IsChannelUpgraded W' W''`,
then `infoCapacity W'' ≤ infoCapacity W'`. -/
theorem IsChannelUpgraded.infoCapacity_le {X Y' Y'' : Type*}
    [Fintype X] [Nonempty X] [Fintype Y'] [Fintype Y'']
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') :
    infoCapacity W'' ≤ infoCapacity W' := by
  rcases isGreatest_range_channelMutualInfo W'' with ⟨⟨p, hp⟩, _⟩
  rw [← hp]
  exact (h.channelMutualInfo_le p).trans (channelMutualInfo_le_infoCapacity p W')

/-- **Data Processing Inequality for the Bhattacharyya Coefficient**: if
`IsChannelUpgraded W' W''`, then `bhattacharyyaCoeff W' x₀ x₁ ≤ bhattacharyyaCoeff W'' x₀ x₁`. -/
theorem IsChannelUpgraded.bhattacharyyaCoeff_le {X Y' Y'' : Type*}
    [Fintype Y'] [Fintype Y'']
    {W' : DiscreteChannel X Y'} {W'' : DiscreteChannel X Y''}
    (h : IsChannelUpgraded W' W'') (x₀ x₁ : X) :
    bhattacharyyaCoeff W' x₀ x₁ ≤ bhattacharyyaCoeff W'' x₀ x₁ := by
  rcases h with ⟨Q, hQ⟩
  have htrans : ∀ (x : X) (z : Y''),
      (W'' x z).toReal = ∑ y : Y', (W' x y).toReal * (Q y z).toReal := fun x z ↦ by
    rw [hQ x, ← channelOutputPMF_def, toReal_channelOutputPMF_apply]
  have hpoint : ∀ z : Y'',
      (∑ y : Y', Real.sqrt ((W' x₀ y).toReal * (W' x₁ y).toReal) * (Q y z).toReal) ≤
        Real.sqrt ((W'' x₀ z).toReal * (W'' x₁ z).toReal) := fun z ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y')
      (fun y ↦ Real.sqrt ((W' x₀ y).toReal * (Q y z).toReal))
      (fun y ↦ Real.sqrt ((W' x₁ y).toReal * (Q y z).toReal))
    have hprod : ∀ y : Y',
        Real.sqrt ((W' x₀ y).toReal * (Q y z).toReal) *
          Real.sqrt ((W' x₁ y).toReal * (Q y z).toReal) =
        Real.sqrt ((W' x₀ y).toReal * (W' x₁ y).toReal) * (Q y z).toReal := fun y ↦ by
      rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
        Real.sqrt_mul ENNReal.toReal_nonneg]
      have hsq : Real.sqrt (Q y z).toReal * Real.sqrt (Q y z).toReal = (Q y z).toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      calc Real.sqrt (W' x₀ y).toReal * Real.sqrt (Q y z).toReal *
            (Real.sqrt (W' x₁ y).toReal * Real.sqrt (Q y z).toReal)
          = Real.sqrt (W' x₀ y).toReal * Real.sqrt (W' x₁ y).toReal *
              (Real.sqrt (Q y z).toReal * Real.sqrt (Q y z).toReal) := by ring
        _ = Real.sqrt (W' x₀ y).toReal * Real.sqrt (W' x₁ y).toReal * (Q y z).toReal := by
              rw [hsq]
    have hsq : ∀ x : X,
        (∑ y : Y', Real.sqrt ((W' x y).toReal * (Q y z).toReal) ^ 2) = (W'' x z).toReal :=
      fun x ↦ by
        rw [htrans x z]
        exact Finset.sum_congr rfl fun y _ ↦
          Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simpa only [hprod, hsq x₀, hsq x₁] using hcs
  calc bhattacharyyaCoeff W' x₀ x₁
      = ∑ y : Y', Real.sqrt ((W' x₀ y).toReal * (W' x₁ y).toReal) *
          (∑ z : Y'', (Q y z).toReal) := by
          rw [bhattacharyyaCoeff_def]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [(Q y).sum_toReal_eq_one, mul_one]
    _ = ∑ z : Y'', ∑ y : Y',
          Real.sqrt ((W' x₀ y).toReal * (W' x₁ y).toReal) * (Q y z).toReal := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ z : Y'', Real.sqrt ((W'' x₀ z).toReal * (W'' x₁ z).toReal) :=
          Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = bhattacharyyaCoeff W'' x₀ x₁ := (bhattacharyyaCoeff_def W'' x₀ x₁).symm

private lemma prod_tsum_ennreal_fin {X : Type*} :
    ∀ (N : ℕ) (f : Fin N → X → ℝ≥0∞),
      (∏ i : Fin N, ∑' a : X, f i a) = ∑' g : Fin N → X, ∏ i : Fin N, f i (g i) := by
  intro N
  induction N with
  | zero =>
    intro f
    have _ : Unique (Fin 0 → X) := Pi.uniqueOfIsEmpty _
    rw [tsum_fintype, Fintype.sum_subsingleton _ (default : Fin 0 → X)]; simp
  | succ k ih =>
    intro f
    rw [Fin.prod_univ_succ, ih (fun i a ↦ f i.succ a)]
    let e : (X × (Fin k → X)) ≃ (Fin (k + 1) → X) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun h ↦ (h 0, Fin.tail h)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun h ↦ Fin.cons_self_tail h }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun g ↦ (Fin.prod_univ_succ fun i ↦ f i (e (a, g) i)).symm

/-- Product bind identity for finite families of probability mass functions on `Fin N`:
`PMF.pi (fun i ↦ (p i).bind Q) = (PMF.pi p).bind (fun z' ↦ PMF.pi (fun i ↦ Q (z' i)))`. -/
theorem pmf_pi_bind {X Z : Type*} (N : ℕ)
    (p : Fin N → PMF X) (Q : DiscreteChannel X Z) :
    (PMF.pi fun i ↦ (p i).bind Q) =
      (PMF.pi p).bind (fun z' ↦ PMF.pi fun i ↦ Q (z' i)) := by
  ext z''
  rw [PMF.pi_apply, PMF.bind_apply]
  simp_rw [PMF.pi_apply, PMF.bind_apply]
  rw [prod_tsum_ennreal_fin N fun i a ↦ p i a * Q a (z'' i)]
  exact tsum_congr fun g ↦ Finset.prod_mul_distrib

/-- Memoryless `N`-fold channel extension preserves channel upgrading: if
`IsChannelUpgraded V' V''`, then `IsChannelUpgraded (dmcExtend N V') (dmcExtend N V'')`. -/
theorem IsChannelUpgraded.dmcExtend {X Z' Z'' : Type*}
    {V' : DiscreteChannel X Z'} {V'' : DiscreteChannel X Z''}
    (h : IsChannelUpgraded V' V'') (N : ℕ) :
    IsChannelUpgraded (InformationTheory.dmcExtend N V') (InformationTheory.dmcExtend N V'') := by
  rcases h with ⟨Q, hQ⟩
  refine ⟨fun z' ↦ PMF.pi (fun i ↦ Q (z' i)), fun x ↦ ?_⟩
  rw [dmcExtend_apply, dmcExtend_apply]
  simp_rw [hQ]
  exact pmf_pi_bind N (fun i ↦ V' (x i)) Q

end ChannelUpgrading

/-! ### Arıkan polar encoding bijection and synthetic polarized subchannels -/

section PolarSubchannels

/-- Arıkan's involutive polar encoding bijection $u \mapsto u G_{2^n}$ on `Fin (2 ^ n) → ZMod 2`,
built on `InformationTheory.polarTransformMatrix`. -/
def polarEncodeEquiv (n : ℕ) : (Fin (2 ^ n) → ZMod 2) ≃ (Fin (2 ^ n) → ZMod 2) where
  toFun u := Matrix.vecMul u (polarTransformMatrix n)
  invFun v := Matrix.vecMul v (polarTransformMatrix n)
  left_inv u := vecMul_polarTransformMatrix_vecMul n u
  right_inv v := vecMul_polarTransformMatrix_vecMul n v

/-- Evaluation of `polarEncodeEquiv n`. -/
@[simp]
theorem polarEncodeEquiv_apply (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    polarEncodeEquiv n u = Matrix.vecMul u (polarTransformMatrix n) := (rfl)

/-- `polarEncodeEquiv n` is its own inverse. -/
@[simp]
theorem polarEncodeEquiv_symm (n : ℕ) :
    (polarEncodeEquiv n).symm = polarEncodeEquiv n := (rfl)

/-- Assemble a length-`N` binary input vector `Fin N → ZMod 2` from its prefix
`uPre : Fin i.val → ZMod 2`, its `i`-th coordinate `ui : ZMod 2`, and its suffix
`uSuf : Fin (N - (i.val + 1)) → ZMod 2`. -/
def assemblePolarInput {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2) (ui : ZMod 2)
    (uSuf : Fin (N - (i.val + 1)) → ZMod 2) : Fin N → ZMod 2 :=
  fun j ↦
    if h1 : j.val < i.val then uPre ⟨j.val, h1⟩
    else if h2 : j.val = i.val then ui
    else uSuf ⟨j.val - (i.val + 1), by omega⟩

/-- Prefix coordinate evaluation of `assemblePolarInput`. -/
theorem assemblePolarInput_apply_lt {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2) (ui : ZMod 2)
    (uSuf : Fin (N - (i.val + 1)) → ZMod 2) (j : Fin N) (hj : j.val < i.val) :
    assemblePolarInput i uPre ui uSuf j = uPre ⟨j.val, hj⟩ := by
  dsimp [assemblePolarInput]; rw [dite_eq_left hj]

/-- Active coordinate evaluation of `assemblePolarInput`. -/
theorem assemblePolarInput_apply_eq {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2) (ui : ZMod 2)
    (uSuf : Fin (N - (i.val + 1)) → ZMod 2) (j : Fin N) (hj : j.val = i.val) :
    assemblePolarInput i uPre ui uSuf j = ui := by
  dsimp [assemblePolarInput]
  rw [dite_eq_right (by omega : ¬ j.val < i.val), dite_eq_left hj]

/-- Suffix coordinate evaluation of `assemblePolarInput`. -/
theorem assemblePolarInput_apply_gt {N : ℕ} (i : Fin N) (uPre : Fin i.val → ZMod 2) (ui : ZMod 2)
    (uSuf : Fin (N - (i.val + 1)) → ZMod 2) (j : Fin N) (hj : i.val < j.val) :
    assemblePolarInput i uPre ui uSuf j = uSuf ⟨j.val - (i.val + 1), by omega⟩ := by
  dsimp [assemblePolarInput]
  rw [dite_eq_right (by omega : ¬ j.val < i.val), dite_eq_right (by omega : j.val ≠ i.val)]

/-- Equivalence splitting a length-`N` binary vector at coordinate `i : Fin N` into its prefix,
coordinate `i`, and suffix. -/
def assemblePolarInputEquiv (N : ℕ) (i : Fin N) :
    ((Fin i.val → ZMod 2) × ZMod 2 × (Fin (N - (i.val + 1)) → ZMod 2)) ≃ (Fin N → ZMod 2) where
  toFun p := assemblePolarInput i p.1 p.2.1 p.2.2
  invFun u := (fun k ↦ u ⟨k.val, by omega⟩, u i, fun k ↦ u ⟨i.val + 1 + k.val, by omega⟩)
  left_inv := fun ⟨uPre, ui, uSuf⟩ ↦ by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ (funext fun k ↦ ?_))
    · dsimp; exact assemblePolarInput_apply_lt i uPre ui uSuf ⟨k.val, by omega⟩ k.isLt
    · dsimp; exact assemblePolarInput_apply_eq i uPre ui uSuf i rfl
    · dsimp
      rw [assemblePolarInput_apply_gt i uPre ui uSuf
        ⟨i.val + 1 + k.val, by omega⟩ (by dsimp; omega)]
      congr 1; ext; dsimp; omega
  right_inv u := by
    funext j; dsimp
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · rw [assemblePolarInput_apply_lt i _ _ _ j hlt]
    · rw [assemblePolarInput_apply_eq i _ _ _ j heq]; exact congrArg u (Fin.ext heq.symm)
    · rw [assemblePolarInput_apply_gt i _ _ _ j hgt]
      exact congrArg u (Fin.ext (by dsimp; omega))

/-- Evaluation of `assemblePolarInputEquiv N i`. -/
@[simp]
theorem assemblePolarInputEquiv_apply (N : ℕ) (i : Fin N)
    (p : (Fin i.val → ZMod 2) × ZMod 2 × (Fin (N - (i.val + 1)) → ZMod 2)) :
    assemblePolarInputEquiv N i p = assemblePolarInput i p.1 p.2.1 p.2.2 := (rfl)

/-- The `i`-th synthetic polarized subchannel $V_{2^n}^{(i)}$ (`i : Fin (2 ^ n)`) of a binary-input
discrete memoryless channel `V : DiscreteChannel (ZMod 2) Z` at polarization depth `n`, with
input $u_i \in \mathrm{ZMod}\,2$ and output
$(z_1^{2^n}, u_1^{i-1}) \in (\mathrm{Fin}\,2^n \to Z) \times
(\mathrm{Fin}\,i.\mathrm{val} \to \mathrm{ZMod}\,2)$. -/
def polarizedSubchannel {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (i : Fin (2 ^ n)) :
    DiscreteChannel (ZMod 2) ((Fin (2 ^ n) → Z) × (Fin i.val → ZMod 2)) :=
  fun ui ↦ (PMF.uniformFintype (Fin i.val → ZMod 2)).bind fun uPre ↦
    ((PMF.uniformFintype (Fin (2 ^ n - (i.val + 1)) → ZMod 2)).bind fun uSuf ↦
      dmcExtend (2 ^ n) V (polarEncodeEquiv n (assemblePolarInput i uPre ui uSuf))).map
      fun z ↦ (z, uPre)

/-- Definitional unfolding of `InformationTheory.polarizedSubchannel`. -/
theorem polarizedSubchannel_def {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (i : Fin (2 ^ n)) (ui : ZMod 2) :
    polarizedSubchannel V n i ui =
      (PMF.uniformFintype (Fin i.val → ZMod 2)).bind fun uPre ↦
        ((PMF.uniformFintype (Fin (2 ^ n - (i.val + 1)) → ZMod 2)).bind fun uSuf ↦
          dmcExtend (2 ^ n) V (polarEncodeEquiv n (assemblePolarInput i uPre ui uSuf))).map
          fun z ↦ (z, uPre) := (rfl)

/-- Exact transition probability formula for the synthetic polarized subchannel $V_{2^n}^{(i)}$. -/
theorem toReal_polarizedSubchannel_apply {Z : Type*}
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (i : Fin (2 ^ n)) (ui : ZMod 2)
    (z : Fin (2 ^ n) → Z) (uPre : Fin i.val → ZMod 2) :
    (polarizedSubchannel V n i ui (z, uPre)).toReal =
      ∑ uSuf : Fin (2 ^ n - (i.val + 1)) → ZMod 2,
        (1 / (2 : ℝ) ^ (2 ^ n - 1)) *
          ∏ j : Fin (2 ^ n),
            (V (Matrix.vecMul (assemblePolarInput i uPre ui uSuf) (polarTransformMatrix n) j)
              (z j)).toReal := by
  classical
  have hpoint :
      polarizedSubchannel V n i ui (z, uPre) =
        ((2 : ℝ≥0∞) ^ i.val)⁻¹ *
          ∑ uSuf : Fin (2 ^ n - (i.val + 1)) → ZMod 2,
            ((2 : ℝ≥0∞) ^ (2 ^ n - (i.val + 1)))⁻¹ *
              dmcExtend (2 ^ n) V (polarEncodeEquiv n (assemblePolarInput i uPre ui uSuf)) z := by
    rw [polarizedSubchannel_def, PMF.bind_apply, tsum_eq_single uPre]
    · rw [PMF.uniformFintype_apply, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat, PMF.map_apply,
        tsum_eq_single z]
      · simp only [↓reduceIte, PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply,
          Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
          Nat.cast_pow, Nat.cast_ofNat]
      · intro z' hz'; simp [hz'.symm]
    · intro uPre' hu'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hu'.symm], mul_zero]
  rw [hpoint, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum fun uSuf _ ↦ ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, ← mul_assoc, polarEncodeEquiv_apply]
  congr 1
  have hpow : i.val + (2 ^ n - (i.val + 1)) = 2 ^ n - 1 := by omega
  rw [← mul_inv, ← pow_add, hpow, one_div]

/-- Binary channel polarization preserves stochastic channel upgrading: if `V' ⪰ V''`, then
`polarizedSubchannel V' n i ⪰ polarizedSubchannel V'' n i` for every depth `n` and index `i`. -/
theorem IsChannelUpgraded.polarizedSubchannel {Z' Z'' : Type*}
    {V' : DiscreteChannel (ZMod 2) Z'} {V'' : DiscreteChannel (ZMod 2) Z''}
    (h : IsChannelUpgraded V' V'') (n : ℕ) (i : Fin (2 ^ n)) :
    IsChannelUpgraded (InformationTheory.polarizedSubchannel V' n i)
      (InformationTheory.polarizedSubchannel V'' n i) := by
  rcases h.dmcExtend (2 ^ n) with ⟨Q, hQ⟩
  refine ⟨fun p ↦ (Q p.1).map fun z'' ↦ (z'', p.2), fun ui ↦ ?_⟩
  rw [polarizedSubchannel_def, polarizedSubchannel_def, PMF.bind_bind]
  congr 1
  funext uPre
  rw [PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  congr 1
  funext uSuf
  rw [hQ, PMF.map_bind]
  rfl

/-! #### Chain-rule capacity conservation for polarized subchannels -/

private def prefixSuffixEquiv {m r : ℕ} (hr : r ≤ m) :
    ((Fin r → ZMod 2) × (Fin (m - r) → ZMod 2)) ≃ (Fin m → ZMod 2) where
  toFun p i := if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
  invFun b := (fun i ↦ b ⟨i.val, by omega⟩, fun j ↦ b ⟨r + j.val, by omega⟩)
  left_inv := fun ⟨bPre, bSuf⟩ ↦ by
    refine Prod.ext (funext fun i ↦ by dsimp; exact dite_eq_left i.isLt) (funext fun j ↦ ?_)
    dsimp; rw [dite_eq_right (by omega : ¬ r + j.val < r)]; congr 1; ext; dsimp; omega
  right_inv b := by
    funext i; dsimp; split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega

private def snocBit {k : ℕ} (bPre : Fin k → ZMod 2) (bk : ZMod 2) : Fin (k + 1) → ZMod 2 :=
  fun i ↦ if h : i.val < k then bPre ⟨i.val, h⟩ else bk

private def snocBitEquiv (k : ℕ) : ((Fin k → ZMod 2) × ZMod 2) ≃ (Fin (k + 1) → ZMod 2) where
  toFun p := snocBit p.1 p.2
  invFun b := (fun i ↦ b i.castSucc, b (Fin.last k))
  left_inv := fun ⟨bPre, bk⟩ ↦
    Prod.ext (funext fun i ↦ by dsimp [snocBit]; exact dite_eq_left i.isLt)
      (by dsimp [snocBit]; exact dite_eq_right (lt_irrefl k))
  right_inv b := by
    funext i; dsimp [snocBit]; split_ifs with h
    · rfl
    · exact congrArg b (Fin.ext (by dsimp; omega))

private def consSuffixEquiv {m k : ℕ} (hk : k + 1 ≤ m) :
    (ZMod 2 × (Fin (m - (k + 1)) → ZMod 2)) ≃ (Fin (m - k) → ZMod 2) where
  toFun p j := if h : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
  invFun s := (s ⟨0, by omega⟩, fun j ↦ s ⟨j.val + 1, by omega⟩)
  left_inv := fun ⟨bk, bSuf⟩ ↦ Prod.ext (by dsimp) (funext fun j ↦ by dsimp)
  right_inv s := by
    funext j; dsimp; split_ifs with h
    · exact congrArg s (Fin.ext h.symm)
    · congr 1; ext; dsimp; omega

private lemma assemblePolarInput_eq_prefixSuffix {N : ℕ} (i : Fin N)
    (uPre : Fin i.val → ZMod 2) (ui : ZMod 2) (uSuf : Fin (N - (i.val + 1)) → ZMod 2) :
    assemblePolarInput i uPre ui uSuf =
      prefixSuffixEquiv i.is_lt (snocBit uPre ui, uSuf) := by
  funext j
  rcases lt_trichotomy j.val i.val with hlt | heq | hgt
  · rw [assemblePolarInput_apply_lt i uPre ui uSuf j hlt]
    dsimp [prefixSuffixEquiv, snocBit]
    rw [dite_eq_left (by omega : j.val < i.val + 1), dite_eq_left hlt]
  · rw [assemblePolarInput_apply_eq i uPre ui uSuf j heq]
    dsimp [prefixSuffixEquiv, snocBit]
    rw [dite_eq_left (by omega : j.val < i.val + 1), dite_eq_right (by omega : ¬ j.val < i.val)]
  · rw [assemblePolarInput_apply_gt i uPre ui uSuf j hgt]
    dsimp [prefixSuffixEquiv]
    rw [dite_eq_right (by omega : ¬ j.val < i.val + 1)]

private def polarPrefixChannel {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    {r : ℕ} (hr : r ≤ 2 ^ n) :
    DiscreteChannel (Fin r → ZMod 2) (Fin (2 ^ n) → Z) :=
  fun uPre ↦ (PMF.uniformFintype (Fin (2 ^ n - r) → ZMod 2)).bind fun uSuf ↦
    dmcExtend (2 ^ n) V (polarEncodeEquiv n (prefixSuffixEquiv hr (uPre, uSuf)))

private def polarPrefixCondEntropy {Z : Type*} [Fintype Z] (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) {r : ℕ} (hr : r ≤ 2 ^ n) : ℝ :=
  (1 / (2 : ℝ) ^ r) *
    ∑ u : Fin r → ZMod 2, pmfShannonEntropyReal (polarPrefixChannel V n hr u)

private lemma toReal_polarPrefixChannel_apply {Z : Type*} (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) {r : ℕ} (hr : r ≤ 2 ^ n) (uPre : Fin r → ZMod 2) (z : Fin (2 ^ n) → Z) :
    (polarPrefixChannel V n hr uPre z).toReal =
      (1 / (2 : ℝ) ^ (2 ^ n - r)) *
        ∑ uSuf : Fin (2 ^ n - r) → ZMod 2,
          (dmcExtend (2 ^ n) V
            (polarEncodeEquiv n (prefixSuffixEquiv hr (uPre, uSuf))) z).toReal := by
  rw [polarPrefixChannel, ← channelOutputPMF_def, toReal_channelOutputPMF_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2, Nat.cast_pow,
    Nat.cast_ofNat, one_div]

private lemma toReal_polarPrefixChannel_one_step {Z : Type*} (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) {k : ℕ} (hk : k + 1 ≤ 2 ^ n) (uPre : Fin k → ZMod 2) (z : Fin (2 ^ n) → Z) :
    (polarPrefixChannel V n (by omega : k ≤ 2 ^ n) uPre z).toReal =
      (1 / 2 : ℝ) * ∑ uk : ZMod 2, (polarPrefixChannel V n hk (snocBit uPre uk) z).toReal := by
  simp_rw [toReal_polarPrefixChannel_apply]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hpow :
      (1 / (2 : ℝ) ^ (2 ^ n - k)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (2 ^ n - (k + 1))) := by
    have hsub : 2 ^ n - k = (2 ^ n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', one_div, one_div, one_div, mul_inv]
  rw [hpow]
  congr 1
  rw [← (consSuffixEquiv hk).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uk _ ↦ Finset.sum_congr rfl fun uSuf _ ↦ ?_
  have hcomp :
      prefixSuffixEquiv (by omega : k ≤ 2 ^ n) (uPre, consSuffixEquiv hk (uk, uSuf)) =
        prefixSuffixEquiv hk (snocBit uPre uk, uSuf) := by
    funext j
    dsimp [prefixSuffixEquiv, snocBit, consSuffixEquiv]
    by_cases h1 : j.val < k
    · rw [dite_eq_left h1, dite_eq_left (by omega : j.val < k + 1), dite_eq_left h1]
    · by_cases h2 : j.val < k + 1
      · rw [dite_eq_right h1, dite_eq_left (by omega : j.val - k = 0),
          dite_eq_left h2, dite_eq_right h1]
      · rw [dite_eq_right h1, dite_eq_right (by omega : ¬ j.val - k = 0), dite_eq_right h2]
        congr 1
  rw [hcomp]

private lemma toReal_polarizedSubchannel_eq_prefix {Z : Type*} (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (i : Fin (2 ^ n)) (ui : ZMod 2) (z : Fin (2 ^ n) → Z) (uPre : Fin i.val → ZMod 2) :
    (polarizedSubchannel V n i ui (z, uPre)).toReal =
      (1 / (2 : ℝ) ^ i.val) * (polarPrefixChannel V n i.is_lt (snocBit uPre ui) z).toReal := by
  classical
  have hpt :
      polarizedSubchannel V n i ui (z, uPre) =
        ((2 : ℝ≥0∞) ^ i.val)⁻¹ * polarPrefixChannel V n i.is_lt (snocBit uPre ui) z := by
    rw [polarizedSubchannel_def, PMF.bind_apply, tsum_eq_single uPre]
    · rw [PMF.uniformFintype_apply, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat, PMF.map_apply,
        tsum_eq_single z]
      · simp only [↓reduceIte, polarPrefixChannel]
        congr 1
        refine DFunLike.congr_fun
          (congrArg (PMF.bind (PMF.uniformFintype _)) (funext fun uSuf ↦ ?_)) z
        rw [assemblePolarInput_eq_prefixSuffix]
      · intro z' hz'; simp [hz'.symm]
    · intro uPre' hu'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hu'.symm], mul_zero]
  rw [hpt, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    one_div]

private lemma sum_negMulLog_const_mul {α : Type*} [Fintype α] (q : PMF α) (c : ℝ) :
    (∑ a : α, Real.negMulLog (c * (q a).toReal)) =
      c * pmfShannonEntropyReal q + Real.negMulLog c := by
  have hpt : ∀ a : α, Real.negMulLog (c * (q a).toReal) =
      (q a).toReal * Real.negMulLog c + c * Real.negMulLog (q a).toReal :=
    fun a ↦ Real.negMulLog_mul c (q a).toReal
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum, ← pmfShannonEntropyReal_def, add_comm]

private lemma polarizedSubchannel_symCapacity_eq_sub {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (i : Fin (2 ^ n)) :
    symCapacity (polarizedSubchannel V n i) =
      (polarPrefixCondEntropy V n (by omega : i.val ≤ 2 ^ n) -
        polarPrefixCondEntropy V n i.is_lt) / Real.log 2 := by
  rw [symCapacity_def, channelMutualInfo_def]
  congr 1
  set c : ℝ := 1 / (2 : ℝ) ^ i.val with hc
  have hsym_out : ∀ (z : Fin (2 ^ n) → Z) (uPre : Fin i.val → ZMod 2),
      (symOutputPMF (polarizedSubchannel V n i) (z, uPre)).toReal =
        c * (polarPrefixChannel V n (by omega : i.val ≤ 2 ^ n) uPre z).toReal := fun z uPre ↦ by
    rw [toReal_symOutputPMF_apply, ZMod.card 2, Nat.cast_ofNat]
    simp_rw [toReal_polarizedSubchannel_eq_prefix]
    rw [← Finset.mul_sum, ← Finset.mul_sum, toReal_polarPrefixChannel_one_step V n i.is_lt uPre z,
      hc]
    ring
  have hout :
      pmfShannonEntropyReal
          (channelOutputPMF (PMF.uniformFintype (ZMod 2)) (polarizedSubchannel V n i)) =
        polarPrefixCondEntropy V n (by omega : i.val ≤ 2 ^ n) +
          (2 : ℝ) ^ i.val * Real.negMulLog c := by
    rw [← symOutputPMF_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hsym_out, sum_negMulLog_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card 2, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hcond :
      (∑ ui : ZMod 2, (PMF.uniformFintype (ZMod 2) ui).toReal *
        pmfShannonEntropyReal (polarizedSubchannel V n i ui)) =
        polarPrefixCondEntropy V n i.is_lt + (2 : ℝ) ^ i.val * Real.negMulLog c := by
    have hui : ∀ ui : ZMod 2,
        pmfShannonEntropyReal (polarizedSubchannel V n i ui) =
          (c * ∑ uPre : Fin i.val → ZMod 2,
            pmfShannonEntropyReal (polarPrefixChannel V n i.is_lt (snocBit uPre ui))) +
          (2 : ℝ) ^ i.val * Real.negMulLog c := fun ui ↦ by
      rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [toReal_polarizedSubchannel_eq_prefix, ← hc, sum_negMulLog_const_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, hui, mul_add, Finset.sum_add_distrib]
    have hconst : (∑ _ui : ZMod 2, (2 : ℝ)⁻¹ * ((2 : ℝ) ^ i.val * Real.negMulLog c)) =
        (2 : ℝ) ^ i.val * Real.negMulLog c := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card 2, nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hconst]
    congr 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
    have hsnoc :
        (∑ uPre : Fin i.val → ZMod 2, ∑ ui : ZMod 2,
          pmfShannonEntropyReal (polarPrefixChannel V n i.is_lt (snocBit uPre ui))) =
        ∑ u : Fin (i.val + 1) → ZMod 2,
          pmfShannonEntropyReal (polarPrefixChannel V n i.is_lt u) := by
      rw [← (snocBitEquiv i.val).sum_comp, Fintype.sum_prod_type]; rfl
    rw [hsnoc, polarPrefixCondEntropy]
    congr 1
    rw [hc, pow_succ', one_div, one_div, mul_inv]
  rw [hout, hcond]
  ring

/-- **Polarization Capacity Conservation**: for any binary-input discrete memoryless channel
`V : DiscreteChannel (ZMod 2) Z` and polarization depth `n`, the sum of the symmetric capacities
of the `2 ^ n` synthetic polarized subchannels equals `2 ^ n * symCapacity V`. -/
theorem sum_polarizedSubchannel_symCapacity_eq {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) :
    (∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i)) =
      (2 : ℝ) ^ n * symCapacity V := by
  simp_rw [polarizedSubchannel_symCapacity_eq_sub, ← Finset.sum_div]
  let f : ℕ → ℝ := fun r ↦ if hr : r ≤ 2 ^ n then polarPrefixCondEntropy V n hr else 0
  have hf : ∀ r (hr : r ≤ 2 ^ n), f r = polarPrefixCondEntropy V n hr := fun r hr ↦ dite_eq_left hr
  have hterm : ∀ i : Fin (2 ^ n),
      polarPrefixCondEntropy V n (by omega : i.val ≤ 2 ^ n) -
        polarPrefixCondEntropy V n i.is_lt = f i.val - f (i.val + 1) := fun i ↦ by
    rw [hf i.val (by omega), hf (i.val + 1) i.is_lt]
  simp_rw [hterm]
  have htel : (∑ i : Fin (2 ^ n), (f i.val - f (i.val + 1))) = f 0 - f (2 ^ n) :=
    (Fin.sum_univ_eq_sum_range (fun r ↦ f r - f (r + 1)) (2 ^ n)).trans
      (Finset.sum_range_sub' f (2 ^ n))
  rw [htel, hf 0 (Nat.zero_le _), hf (2 ^ n) le_rfl]
  have hcard : (Fintype.card (Fin (2 ^ n) → ZMod 2) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card 2,
      Nat.cast_pow, Nat.cast_ofNat]
  have hf0 : polarPrefixCondEntropy V n (Nat.zero_le _) =
      pmfShannonEntropyReal (symOutputPMF (dmcExtend (2 ^ n) V)) := by
    rw [polarPrefixCondEntropy, pow_zero, div_one, one_mul,
      Fintype.sum_subsingleton _ (0 : Fin 0 → ZMod 2)]
    congr 1
    ext z
    rw [← ENNReal.toReal_eq_toReal_iff'
        ((polarPrefixChannel V n (Nat.zero_le _) 0).apply_ne_top z)
        ((symOutputPMF (dmcExtend (2 ^ n) V)).apply_ne_top z),
      toReal_polarPrefixChannel_apply, toReal_symOutputPMF_apply, hcard, Finset.mul_sum]
    let e0 : (Fin (2 ^ n - 0) → ZMod 2) ≃ (Fin (2 ^ n) → ZMod 2) :=
      (Equiv.arrowCongr (finCongr (Nat.sub_zero (2 ^ n))) (Equiv.refl (ZMod 2))).trans
        (polarEncodeEquiv n)
    rw [← e0.sum_comp]
    refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
    congr 3
  have hfm : polarPrefixCondEntropy V n le_rfl =
      ∑ x : Fin (2 ^ n) → ZMod 2,
        (PMF.uniformFintype (Fin (2 ^ n) → ZMod 2) x).toReal *
          pmfShannonEntropyReal (dmcExtend (2 ^ n) V x) := by
    rw [polarPrefixCondEntropy, Finset.mul_sum, ← (polarEncodeEquiv n).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, one_div]
    congr 1
    have _ : IsEmpty (Fin (2 ^ n - 2 ^ n)) := ⟨fun j ↦ by have := j.isLt; omega⟩
    let _ : Unique (Fin (2 ^ n - 2 ^ n) → ZMod 2) := Pi.uniqueOfIsEmpty _
    have hch : ∀ w : Fin (2 ^ n) → ZMod 2,
        polarPrefixChannel V n le_rfl w = dmcExtend (2 ^ n) V (polarEncodeEquiv n w) := fun w ↦ by
      ext z
      rw [polarPrefixChannel, PMF.bind_apply, tsum_fintype,
        Fintype.sum_subsingleton _ (0 : Fin (2 ^ n - 2 ^ n) → ZMod 2),
        PMF.uniformFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
      have harg : prefixSuffixEquiv le_rfl (w, (0 : Fin (2 ^ n - 2 ^ n) → ZMod 2)) = w := by
        funext j; dsimp [prefixSuffixEquiv]; exact dite_eq_left j.isLt
      rw [harg]
    rw [hch (polarEncodeEquiv n u), polarEncodeEquiv_apply, polarEncodeEquiv_apply,
      vecMul_polarTransformMatrix_vecMul]
  rw [hf0, hfm, symOutputPMF_def, ← channelMutualInfo_def, ← symCapacity_def,
    symCapacity_dmcExtend, Nat.cast_pow, Nat.cast_ofNat]

/-- The average symmetric capacity of the `2 ^ n` synthetic polarized subchannels equals
`symCapacity V`. -/
theorem mean_polarizedSubchannel_symCapacity_eq {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) :
    (1 / (2 : ℝ) ^ n) * (∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i)) =
      symCapacity V := by
  rw [sum_polarizedSubchannel_symCapacity_eq, one_div, inv_mul_cancel_left₀ (by positivity)]

end PolarSubchannels

/-! ### Polarized index sets and polar code nesting -/

section PolarCodeNesting

variable {Z : Type*} [Fintype Z]

/-- The set of **good polarized bit indices** at depth `n` with capacity threshold `1 - δ`:
$\{i \in \mathrm{Fin}\,2^n \mid 1 - \delta < I(V_{2^n}^{(i)})\}$. -/
def goodPolarIndices (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (δ : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦ 1 - δ < symCapacity (polarizedSubchannel V n i)

/-- Membership in `InformationTheory.goodPolarIndices`. -/
@[simp]
theorem mem_goodPolarIndices_iff {V : DiscreteChannel (ZMod 2) Z} {n : ℕ} {δ : ℝ}
    {i : Fin (2 ^ n)} :
    i ∈ goodPolarIndices V n δ ↔ 1 - δ < symCapacity (polarizedSubchannel V n i) := by
  simp [goodPolarIndices]

/-- The set of **bad polarized bit indices** at depth `n` with capacity threshold `δ`:
$\{i \in \mathrm{Fin}\,2^n \mid I(V_{2^n}^{(i)}) < \delta\}$. -/
def badPolarIndices (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (δ : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦ symCapacity (polarizedSubchannel V n i) < δ

/-- Membership in `InformationTheory.badPolarIndices`. -/
@[simp]
theorem mem_badPolarIndices_iff {V : DiscreteChannel (ZMod 2) Z} {n : ℕ} {δ : ℝ}
    {i : Fin (2 ^ n)} :
    i ∈ badPolarIndices V n δ ↔ symCapacity (polarizedSubchannel V n i) < δ := by
  simp [badPolarIndices]

/-- The set of **unpolarized bit indices** at depth `n` and margin `δ`:
$\{i \in \mathrm{Fin}\,2^n \mid \delta \le I(V_{2^n}^{(i)}) \le 1 - \delta\}$. -/
def unpolarizedIndices (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (δ : ℝ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦
    δ ≤ symCapacity (polarizedSubchannel V n i) ∧
      symCapacity (polarizedSubchannel V n i) ≤ 1 - δ

/-- Membership in `InformationTheory.unpolarizedIndices`. -/
@[simp]
theorem mem_unpolarizedIndices_iff {V : DiscreteChannel (ZMod 2) Z} {n : ℕ} {δ : ℝ}
    {i : Fin (2 ^ n)} :
    i ∈ unpolarizedIndices V n δ ↔
      δ ≤ symCapacity (polarizedSubchannel V n i) ∧
        symCapacity (polarizedSubchannel V n i) ≤ 1 - δ := by
  simp [unpolarizedIndices]

/-- The set of **Bhattacharyya-good polarized bit indices** at depth `n` with threshold `τ`:
$\{i \in \mathrm{Fin}\,2^n \mid Z(V_{2^n}^{(i)}) < \tau\}$. -/
def bhattacharyyaGoodIndices (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (τ : ℝ) :
    Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦ bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 < τ

/-- Membership in `InformationTheory.bhattacharyyaGoodIndices`. -/
@[simp]
theorem mem_bhattacharyyaGoodIndices_iff {V : DiscreteChannel (ZMod 2) Z} {n : ℕ} {τ : ℝ}
    {i : Fin (2 ^ n)} :
    i ∈ bhattacharyyaGoodIndices V n τ ↔
      bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 < τ := by
  simp [bhattacharyyaGoodIndices]

/-- **Polar Code Nesting (Capacity Criterion)**: if `V' ⪰ V''`, then for every polarization depth
`n` and threshold `δ`, `goodPolarIndices V'' n δ ⊆ goodPolarIndices V' n δ`. -/
theorem IsChannelUpgraded.goodPolarIndices_subset {Z' Z'' : Type*}
    [Fintype Z'] [Fintype Z'']
    {V' : DiscreteChannel (ZMod 2) Z'} {V'' : DiscreteChannel (ZMod 2) Z''}
    (h : IsChannelUpgraded V' V'') (n : ℕ) (δ : ℝ) :
    goodPolarIndices V'' n δ ⊆ goodPolarIndices V' n δ := by
  intro i hi
  rw [mem_goodPolarIndices_iff] at hi ⊢
  exact hi.trans_le ((h.polarizedSubchannel n i).symCapacity_le)

/-- **Polar Code Nesting (Bhattacharyya Criterion)**: if `V' ⪰ V''`, then for every polarization
depth `n` and threshold `τ`,
`bhattacharyyaGoodIndices V'' n τ ⊆ bhattacharyyaGoodIndices V' n τ`. -/
theorem IsChannelUpgraded.bhattacharyyaGoodIndices_subset {Z' Z'' : Type*}
    [Fintype Z'] [Fintype Z'']
    {V' : DiscreteChannel (ZMod 2) Z'} {V'' : DiscreteChannel (ZMod 2) Z''}
    (h : IsChannelUpgraded V' V'') (n : ℕ) (τ : ℝ) :
    bhattacharyyaGoodIndices V'' n τ ⊆ bhattacharyyaGoodIndices V' n τ := by
  intro i hi
  rw [mem_bhattacharyyaGoodIndices_iff] at hi ⊢
  exact ((h.polarizedSubchannel n i).bhattacharyyaCoeff_le 0 1).trans_lt hi

end PolarCodeNesting

/-! ### Binary symmetric channel upgrading and strict nesting witness -/

section BSCUpgradingWitness

/-- Symmetric capacity of `binarySymmetricChannel ε` equals `1 - Real.qaryEntropyBase 2 ε`. -/
theorem symCapacity_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    symCapacity (binarySymmetricChannel ε hε0 hε1) = 1 - Real.qaryEntropyBase 2 ε :=
  channelMutualInfo_uniformFintype_binarySymmetricChannel ε hε0 hε1

/-- The Bhattacharyya coefficient of `binarySymmetricChannel ε` between `false` and `true` equals
`2 * Real.sqrt (ε * (1 - ε))`. -/
theorem bhattacharyyaCoeff_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bhattacharyyaCoeff (binarySymmetricChannel ε hε0 hε1) false true =
      2 * Real.sqrt (ε * (1 - ε)) := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_bool]
  simp_rw [toReal_binarySymmetricChannel_apply]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [mul_comm (1 - ε) ε]
  ring

/-- Binary symmetric channel degradation: whenever `0 ≤ ε₁ ≤ ε₂ ≤ 1 / 2`, the channel
`binarySymmetricChannel ε₁` is upgraded with respect to `binarySymmetricChannel ε₂`. -/
theorem isChannelUpgraded_binarySymmetricChannel {ε₁ ε₂ : ℝ}
    (hε₁0 : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂h : ε₂ ≤ 1 / 2) :
    IsChannelUpgraded
      (binarySymmetricChannel ε₁ hε₁0 (by linarith))
      (binarySymmetricChannel ε₂ (by linarith) (by linarith)) := by
  rcases hε₁₂.eq_or_lt with rfl | hlt
  · exact IsChannelUpgraded.refl _
  have hden : 0 < 1 - 2 * ε₁ := by linarith
  have hden' : 1 - 2 * ε₁ ≠ 0 := hden.ne'
  let q : ℝ := (ε₂ - ε₁) / (1 - 2 * ε₁)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hden.le
  have hq1 : q ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨binarySymmetricChannel q hq0 hq1, fun x ↦ ?_⟩
  ext y
  apply (ENNReal.toReal_eq_toReal_iff'
      ((binarySymmetricChannel ε₂ _ _ x).apply_ne_top y)
      (((binarySymmetricChannel ε₁ _ _ x).bind _).apply_ne_top y)).mp
  rw [← channelOutputPMF_def, toReal_channelOutputPMF_apply, Fintype.sum_bool]
  simp_rw [toReal_binarySymmetricChannel_apply]
  have hq_eq : (1 - 2 * ε₁) * q = ε₂ - ε₁ := mul_div_cancel₀ _ hden'
  cases x <;> cases y <;>
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith

/-- Concrete non-trivial witness of binary symmetric channel upgrading (`BSC(1/10) ⪰ BSC(1/4)`
transported to `ZMod 2`): witnessing channel upgrading, strict symmetric capacity separation,
strict Bhattacharyya separation, polar code nesting for every depth `n` and thresholds `δ, τ`,
and strict inclusion of Bhattacharyya-good index sets at `n = 0`, `τ = 7 / 10`. -/
theorem exists_binarySymmetricChannel_upgrading_witness :
    ∃ (V' V'' : DiscreteChannel (ZMod 2) Bool),
      IsChannelUpgraded V' V'' ∧
      symCapacity V'' < symCapacity V' ∧
      bhattacharyyaCoeff V' 0 1 < bhattacharyyaCoeff V'' 0 1 ∧
      (∀ (n : ℕ) (δ : ℝ), goodPolarIndices V'' n δ ⊆ goodPolarIndices V' n δ) ∧
      (∀ (n : ℕ) (τ : ℝ),
        bhattacharyyaGoodIndices V'' n τ ⊆ bhattacharyyaGoodIndices V' n τ) ∧
      bhattacharyyaGoodIndices V'' 0 (7 / 10) ⊂ bhattacharyyaGoodIndices V' 0 (7 / 10) := by
  let e : ZMod 2 ≃ Bool :=
    { toFun := fun b ↦ b.val == 1
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun b ↦ by fin_cases b <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  let W' := binarySymmetricChannel (1 / 10 : ℝ) (by norm_num) (by norm_num)
  let W'' := binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let V' : DiscreteChannel (ZMod 2) Bool := fun b ↦ W' (e b)
  let V'' : DiscreteChannel (ZMod 2) Bool := fun b ↦ W'' (e b)
  have hupW : IsChannelUpgraded W' W'' :=
    isChannelUpgraded_binarySymmetricChannel (by norm_num) (by norm_num) (by norm_num)
  have hup : IsChannelUpgraded V' V'' := by
    rcases hupW with ⟨Q, hQ⟩; exact ⟨Q, fun b ↦ hQ (e b)⟩
  have hcap : ∀ (W : DiscreteChannel Bool Bool),
      symCapacity (fun b : ZMod 2 ↦ W (e b)) = symCapacity W := fun W ↦ by
    have hcongr := symCapacity_congr W e (Equiv.refl Bool)
    have hfun : (fun b : ZMod 2 ↦ (W (e b)).map (Equiv.refl Bool)) = fun b ↦ W (e b) := by
      funext b; exact PMF.map_id (W (e b))
    rwa [hfun] at hcongr
  have hcap_lt : symCapacity V'' < symCapacity V' := by
    rw [hcap W', hcap W'', symCapacity_binarySymmetricChannel, symCapacity_binarySymmetricChannel]
    have hmono : Real.qaryEntropyBase 2 (1 / 10 : ℝ) < Real.qaryEntropyBase 2 (1 / 4 : ℝ) :=
      Real.qaryEntropyBase_strictMonoOn (le_refl 2)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    linarith
  have hbhat' : bhattacharyyaCoeff V' 0 1 = 3 / 5 := by
    change bhattacharyyaCoeff W' false true = 3 / 5
    rw [bhattacharyyaCoeff_binarySymmetricChannel]
    rw [show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hbhat'' : bhattacharyyaCoeff V'' 0 1 = Real.sqrt 3 / 2 := by
    change bhattacharyyaCoeff W'' false true = Real.sqrt 3 / 2
    rw [bhattacharyyaCoeff_binarySymmetricChannel]
    rw [show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 4 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hsqrt3 : (7 / 5 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbhat_lt : bhattacharyyaCoeff V' 0 1 < bhattacharyyaCoeff V'' 0 1 := by
    rw [hbhat', hbhat'']; linarith
  have hpolar0 : ∀ (V : DiscreteChannel (ZMod 2) Bool),
      bhattacharyyaCoeff (polarizedSubchannel V 0 0) 0 1 = bhattacharyyaCoeff V 0 1 := fun V ↦ by
    rw [bhattacharyyaCoeff_def, bhattacharyyaCoeff_def, Fintype.sum_prod_type]
    have _ : IsEmpty (Fin (0 : Fin (2 ^ 0)).val) := ⟨fun j ↦ by have := j.isLt; simp at this⟩
    have _ : Unique (Fin (0 : Fin (2 ^ 0)).val → ZMod 2) := Pi.uniqueOfIsEmpty _
    let eOut : (Fin (2 ^ 0) → Bool) ≃ Bool :=
      { toFun := fun f ↦ f 0
        invFun := fun b _ ↦ b
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [← eOut.symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_subsingleton _ (default : Fin (0 : Fin (2 ^ 0)).val → ZMod 2)]
    have heval : ∀ (u : ZMod 2),
        (polarizedSubchannel V 0 0 u (eOut.symm b, default)).toReal = (V u b).toReal := fun u ↦ by
      rw [toReal_polarizedSubchannel_apply]
      have _ : IsEmpty (Fin (2 ^ 0 - ((0 : Fin (2 ^ 0)).val + 1))) :=
        ⟨fun j ↦ by have := j.isLt; simp at this⟩
      have _ : Unique (Fin (2 ^ 0 - ((0 : Fin (2 ^ 0)).val + 1)) → ZMod 2) :=
        Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_subsingleton _
        (default : Fin (2 ^ 0 - ((0 : Fin (2 ^ 0)).val + 1)) → ZMod 2)]
      simp only [pow_zero, Nat.sub_self, one_div, inv_one, one_mul]
      have _ : Subsingleton (Fin (2 ^ 0)) := Fin.subsingleton_iff_le_one.mpr le_rfl
      rw [Fintype.prod_subsingleton _ (0 : Fin (2 ^ 0))]
      have hvec : Matrix.vecMul (assemblePolarInput (0 : Fin 1) default u default)
          (polarTransformMatrix 0) 0 = u := by
        rw [polarTransformMatrix_zero, Matrix.vecMul_one]
        exact assemblePolarInput_apply_eq (0 : Fin 1) default u default 0 rfl
      rw [hvec]; rfl
    rw [heval 0, heval 1]
  refine ⟨V', V'', hup, hcap_lt, hbhat_lt, fun n δ ↦ hup.goodPolarIndices_subset n δ,
    fun n τ ↦ hup.bhattacharyyaGoodIndices_subset n τ, ?_⟩
  rw [Finset.ssubset_iff_of_subset (hup.bhattacharyyaGoodIndices_subset 0 (7 / 10))]
  refine ⟨(0 : Fin (2 ^ 0)), ?_, ?_⟩
  · rw [mem_bhattacharyyaGoodIndices_iff, hpolar0 V', hbhat']; norm_num
  · rw [mem_bhattacharyyaGoodIndices_iff, hpolar0 V'', hbhat'', not_lt]; linarith

end BSCUpgradingWitness

end InformationTheory
