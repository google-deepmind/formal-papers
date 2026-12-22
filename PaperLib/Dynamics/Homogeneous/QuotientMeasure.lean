module

public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.Topology.Algebra.InfiniteSum.Automorphize

import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Invariant Quotient Measures, Unfolding Integration, and Koopman Unitary Representations

Foundations of homogeneous dynamics on left-coset spaces `G ⧸ Γ` of measurable and topological
groups modulo countable subgroups on the canonical quotient `σ`-algebra: quotient and normalized
probability measures, coset automorphization, fundamental-domain independence, left `G`-invariance,
open positivity, full support, left `G`-ergodicity, Tonelli–Siegel and Bochner unfolding
integration (with automatic `AEStronglyMeasurable` descent and a.e. coset norm summability),
unitary Koopman representations, strong continuity, `MeasureTheory.meanZeroLp`, subgroup ergodicity
criteria, and `[Nontrivial]` witnesses on `Multiplicative ℝ ⧸ intMulSubgroup`.

## Main declarations

* `QuotientGroup.quotientMeasure`, `QuotientGroup.quotientProbMeasure`,
  `QuotientGroup.automorphize_mk_eq_tsum_mul`, `QuotientGroup.quotientMeasure_eq`,
  `QuotientGroup.quotientMeasure_univ_eq_covolume`, `QuotientGroup.quotientProbMeasure_eq`,
  `QuotientGroup.smulInvariantMeasure_quotientMeasure`,
  `QuotientGroup.smulInvariantMeasure_quotientProbMeasure`,
  `QuotientGroup.isProbabilityMeasure_quotientProbMeasure`,
  `QuotientGroup.isOpenPosMeasure_quotientMeasure`, `QuotientGroup.support_quotientMeasure_eq_univ`,
  `QuotientGroup.isOpenPosMeasure_quotientProbMeasure`,
  `QuotientGroup.support_quotientProbMeasure_eq_univ`,
  `QuotientGroup.ergodicSMul_quotientMeasure`, `QuotientGroup.ergodicSMul_quotientProbMeasure`.
* `QuotientGroup.lintegral_automorphize`, `QuotientGroup.lintegral_automorphize_prob`,
  `QuotientGroup.aestronglyMeasurable_automorphize`, `QuotientGroup.ae_summable_norm_translate`,
  `QuotientGroup.ae_summable_translate`, `QuotientGroup.integrable_automorphize`,
  `QuotientGroup.norm_automorphize_le`, `QuotientGroup.integral_automorphize`,
  `QuotientGroup.integrable_automorphize_prob`, `QuotientGroup.integral_automorphize_prob`.
* `MeasureTheory.koopmanRep`, `MeasureTheory.isUnitary_koopmanRep`,
  `MeasureTheory.continuous_koopmanRep_apply`, `MeasureTheory.isJointlyContinuous_koopmanRep`,
  `MeasureTheory.meanZeroLp`, `MeasureTheory.koopmanMeanZeroRep`,
  `MeasureTheory.ae_eq_const_of_mem_invariants_koopmanRep`,
  `MeasureTheory.ergodicSMul_subgroup_tfae`,
  `MeasureTheory.ergodicSMul_subgroup_iff_forall_ae_eq_const`,
  `MeasureTheory.ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot`,
  `QuotientGroup.intMulSubgroup`, `QuotientGroup.mulRealUnitQuotientProb`,
  `QuotientGroup.ergodicSMul_top_mulRealUnitQuotientProb`,
  `QuotientGroup.not_ergodicSMul_bot_mulRealUnitQuotientProb`,
  `MeasureTheory.exists_nontrivial_mem_meanZeroLp_and_not`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Pointwise Topology

namespace QuotientGroup
section Defs
variable {G : Type*} [Group G] [MeasurableSpace G]
/-- Pushforward `(π_Γ)_*(μ|_𝓕)` of `μ.restrict 𝓕` to `G ⧸ Γ` on the quotient `σ`-algebra. -/
noncomputable def quotientMeasure (Γ : Subgroup G) (μ : Measure G) (𝓕 : Set G) : Measure (G ⧸ Γ) :=
  Measure.map (@QuotientGroup.mk G _ Γ) (μ.restrict 𝓕)

/-- Definitional unfolding of `QuotientGroup.quotientMeasure`. -/
lemma quotientMeasure_def (Γ : Subgroup G) (μ : Measure G) (𝓕 : Set G) :
    quotientMeasure Γ μ 𝓕 = Measure.map (@QuotientGroup.mk G _ Γ) (μ.restrict 𝓕) := by
  rw [quotientMeasure]

/-- Evaluation of `QuotientGroup.quotientMeasure Γ μ 𝓕` on a measurable subset of `G ⧸ Γ`. -/
@[simp, grind =] lemma quotientMeasure_apply {Γ : Subgroup G} {μ : Measure G} {𝓕 : Set G}
    {A : Set (G ⧸ Γ)} (hA : MeasurableSet A) :
    quotientMeasure Γ μ 𝓕 A = μ ((QuotientGroup.mk ⁻¹' A) ∩ 𝓕) := by
  rw [quotientMeasure_def, Measure.map_apply QuotientGroup.measurable_coe hA,
    Measure.restrict_apply (measurableSet_quotient.mp hA)]

/-- Total mass `(quotientMeasure Γ μ 𝓕) Set.univ = μ 𝓕`. -/
@[grind =] lemma quotientMeasure_univ (Γ : Subgroup G) (μ : Measure G) (𝓕 : Set G) :
    quotientMeasure Γ μ 𝓕 Set.univ = μ 𝓕 := by
  rw [quotientMeasure_apply MeasurableSet.univ, preimage_univ, univ_inter]

/-- Normalized quotient measure `(μ 𝓕)⁻¹ • quotientMeasure Γ μ 𝓕` (`0` if `μ 𝓕 ∈ {0, ∞}`). -/
noncomputable def quotientProbMeasure (Γ : Subgroup G) (μ : Measure G) (𝓕 : Set G) :
    Measure (G ⧸ Γ) := if μ 𝓕 = 0 ∨ μ 𝓕 = ∞ then 0 else (μ 𝓕)⁻¹ • quotientMeasure Γ μ 𝓕

/-- Definitional unfolding of `QuotientGroup.quotientProbMeasure`. -/
lemma quotientProbMeasure_def (Γ : Subgroup G) (μ : Measure G) (𝓕 : Set G) :
    quotientProbMeasure Γ μ 𝓕 = if μ 𝓕 = 0 ∨ μ 𝓕 = ∞ then 0 else (μ 𝓕)⁻¹ • quotientMeasure Γ μ 𝓕 :=
  by rw [quotientProbMeasure]

/-- Rescaled formula `(μ 𝓕)⁻¹ • quotientMeasure Γ μ 𝓕` when `μ 𝓕 ≠ 0` and `μ 𝓕 ≠ ∞`. -/
lemma quotientProbMeasure_of_ne_zero_ne_top {Γ : Subgroup G} {μ : Measure G} {𝓕 : Set G}
    (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) :
    quotientProbMeasure Γ μ 𝓕 = (μ 𝓕)⁻¹ • quotientMeasure Γ μ 𝓕 := by
  rw [quotientProbMeasure_def, ite_eq_right_iff.mpr fun h ↦ (h.elim hzero htop).elim]

/-- Evaluation of `QuotientGroup.quotientProbMeasure` on measurable sets when `0 < μ 𝓕 < ∞`. -/
lemma quotientProbMeasure_apply_of_ne_zero_ne_top {Γ : Subgroup G} {μ : Measure G} {𝓕 : Set G}
    (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) {A : Set (G ⧸ Γ)} (hA : MeasurableSet A) :
    quotientProbMeasure Γ μ 𝓕 A = (μ 𝓕)⁻¹ * μ ((QuotientGroup.mk ⁻¹' A) ∩ 𝓕) := by
  rw [quotientProbMeasure_of_ne_zero_ne_top hzero htop, smul_apply, quotientMeasure_apply hA,
    smul_eq_mul]

/-- Totalized vanishing of `QuotientGroup.quotientProbMeasure` when `μ 𝓕 = 0`. -/
@[simp] lemma quotientProbMeasure_of_measure_eq_zero {Γ : Subgroup G} {μ : Measure G} {𝓕 : Set G}
    (hzero : μ 𝓕 = 0) : quotientProbMeasure Γ μ 𝓕 = 0 := by simp [quotientProbMeasure_def, hzero]

/-- Totalized vanishing of `QuotientGroup.quotientProbMeasure` when `μ 𝓕 = ∞`. -/
@[simp] lemma quotientProbMeasure_of_measure_eq_top {Γ : Subgroup G} {μ : Measure G} {𝓕 : Set G}
    (htop : μ 𝓕 = ∞) : quotientProbMeasure Γ μ 𝓕 = 0 := by simp [quotientProbMeasure_def, htop]

/-- Total mass `(quotientProbMeasure Γ μ 𝓕) Set.univ = 1` when `μ 𝓕 ≠ 0` and `μ 𝓕 ≠ ∞`. -/
@[simp] lemma quotientProbMeasure_univ_of_ne_zero_ne_top {Γ : Subgroup G} {μ : Measure G}
    {𝓕 : Set G} (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) : quotientProbMeasure Γ μ 𝓕 Set.univ = 1 := by
  rw [quotientProbMeasure_of_ne_zero_ne_top hzero htop, smul_apply, quotientMeasure_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hzero htop]

/-- When `0 < μ 𝓕 < ∞`, `QuotientGroup.quotientProbMeasure Γ μ 𝓕` is a probability measure. -/
theorem isProbabilityMeasure_quotientProbMeasure {Γ : Subgroup G} {μ : Measure G} {𝓕 : Set G}
    (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) : IsProbabilityMeasure (quotientProbMeasure Γ μ 𝓕) :=
  ⟨quotientProbMeasure_univ_of_ne_zero_ne_top hzero htop⟩
end Defs
/-- Evaluating `QuotientGroup.automorphize f` at `(g : G ⧸ Γ)` sums `f (g * γ)` over `γ : Γ`. -/
@[simp, grind =] lemma automorphize_mk_eq_tsum_mul {G : Type*} [Group G] {Γ : Subgroup G}
    {M : Type*} [TopologicalSpace M] [AddCommMonoid M] (f : G → M) (g : G) :
    (QuotientGroup.automorphize f : G ⧸ Γ → M) (g : G ⧸ Γ) = ∑' γ : Γ, f (g * γ) :=
  (Subgroup.equivOp Γ).tsum_eq (fun a : Γ.op ↦ f (a • g)) ▸ QuotientGroup.automorphize_mk f g

section MeasurableLeftAction
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G}
/-- Left translation `x ↦ g • x` on `G ⧸ Γ` is measurable on the quotient `σ`-algebra. -/
@[fun_prop] theorem measurable_const_smul_quotient (g : G) : Measurable fun x : G ⧸ Γ ↦ g • x :=
  QuotientGroup.measurable_from_quotient.mpr
    (QuotientGroup.measurable_coe.comp (measurable_const_mul g))

/-- `G` acts by measurable left translations on `G ⧸ Γ` equipped with the quotient `σ`-algebra. -/
instance instMeasurableConstSMulQuotient : MeasurableConstSMul G (G ⧸ Γ) :=
  ⟨measurable_const_smul_quotient⟩
end MeasurableLeftAction

section FundamentalDomainInvariance
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulRightInvariant]
/-- Independence of `quotientMeasure Γ μ 𝓕` from the right-action fundamental domain `𝓕`. -/
theorem quotientMeasure_eq {𝓕 𝓕' : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (h𝓕' : IsFundamentalDomain Γ.op 𝓕' μ) :
    quotientMeasure Γ μ 𝓕 = quotientMeasure Γ μ 𝓕' := h𝓕.quotientMeasure_eq μ h𝓕'

/-- Total mass of `quotientMeasure Γ μ 𝓕` equals `MeasureTheory.covolume Γ.op G μ`. -/
theorem quotientMeasure_univ_eq_covolume {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    quotientMeasure Γ μ 𝓕 Set.univ = covolume Γ.op G μ := by
  rw [quotientMeasure_univ, h𝓕.covolume_eq_volume μ]

/-- Independence of `quotientProbMeasure Γ μ 𝓕` from the right-action fundamental domain `𝓕`. -/
theorem quotientProbMeasure_eq {𝓕 𝓕' : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (h𝓕' : IsFundamentalDomain Γ.op 𝓕' μ) :
    quotientProbMeasure Γ μ 𝓕 = quotientProbMeasure Γ μ 𝓕' := by
  rw [quotientProbMeasure_def, quotientProbMeasure_def, h𝓕.measure_eq h𝓕',
    quotientMeasure_eq h𝓕 h𝓕']

/-- Left `G`-invariance of `quotientMeasure Γ μ 𝓕` on the quotient `σ`-algebra of `G ⧸ Γ`. -/
theorem smulInvariantMeasure_quotientMeasure [μ.IsMulLeftInvariant] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    SMulInvariantMeasure G (G ⧸ Γ) (quotientMeasure Γ μ 𝓕) where
  measure_preimage_smul g A hA := by
    have h𝓕g : IsFundamentalDomain Γ.op ((g⁻¹ * ·) ⁻¹' 𝓕) μ :=
      h𝓕.preimage_of_equiv (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving
        Function.bijective_id fun γ x ↦ (mul_assoc g⁻¹ x (MulOpposite.unop γ.val)).symm
    rw [quotientMeasure_apply ((measurable_const_smul g) hA), quotientMeasure_eq h𝓕 h𝓕g,
      quotientMeasure_apply hA]
    have hset : (QuotientGroup.mk ⁻¹' ((g • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' A)) ∩ 𝓕 =
        (g * ·) ⁻¹' ((QuotientGroup.mk ⁻¹' A) ∩ ((g⁻¹ * ·) ⁻¹' 𝓕)) := by
      ext x; simp only [mem_inter_iff, mem_preimage]; rw [inv_mul_cancel_left]; rfl
    rw [hset, measure_preimage_mul]

/-- Preimage invariance of `quotientMeasure Γ μ 𝓕` under left translation on `G ⧸ Γ`. -/
theorem measure_preimage_smul_quotientMeasure [μ.IsMulLeftInvariant] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (g : G) {A : Set (G ⧸ Γ)} (hA : MeasurableSet A) :
    quotientMeasure Γ μ 𝓕 ((g • ·) ⁻¹' A) = quotientMeasure Γ μ 𝓕 A :=
  (smulInvariantMeasure_quotientMeasure h𝓕).measure_preimage_smul g hA

/-- Left `G`-invariance of `quotientProbMeasure Γ μ 𝓕` when `μ` is bi-invariant. -/
theorem smulInvariantMeasure_quotientProbMeasure [μ.IsMulLeftInvariant] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    SMulInvariantMeasure G (G ⧸ Γ) (quotientProbMeasure Γ μ 𝓕) := by
  have := smulInvariantMeasure_quotientMeasure h𝓕
  rw [quotientProbMeasure_def]; split_ifs <;> infer_instance

/-- Preimage invariance of `quotientProbMeasure Γ μ 𝓕` under left translation. -/
theorem measure_preimage_smul_quotientProbMeasure [μ.IsMulLeftInvariant] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (g : G) {A : Set (G ⧸ Γ)} (hA : MeasurableSet A) :
    quotientProbMeasure Γ μ 𝓕 ((g • ·) ⁻¹' A) = quotientProbMeasure Γ μ 𝓕 A :=
  (smulInvariantMeasure_quotientProbMeasure h𝓕).measure_preimage_smul g hA
end FundamentalDomainInvariance

section ErgodicLeftAction
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
omit [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant] in
private lemma preimage_sdiff_quotient_null {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {B C : Set (G ⧸ Γ)} (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hnull : quotientMeasure Γ μ 𝓕 (B \ C) = 0) :
    μ ((@QuotientGroup.mk G _ Γ) ⁻¹' B \ (@QuotientGroup.mk G _ Γ) ⁻¹' C) = 0 := by
  rw [quotientMeasure_apply (hBm.diff hCm)] at hnull
  refine h𝓕.measure_zero_of_invariant _ (fun γ ↦ ?_) hnull
  ext y; rw [mem_smul_set_iff_inv_smul_mem]; simp only [Set.mem_sdiff, mem_preimage]
  change ((y * MulOpposite.unop γ⁻¹.val : G) : G ⧸ Γ) ∈ B ∧
      ((y * MulOpposite.unop γ⁻¹.val : G) : G ⧸ Γ) ∉ C ↔ (y : G ⧸ Γ) ∈ B ∧ (y : G ⧸ Γ) ∉ C
  rw [QuotientGroup.mk_mul_of_mem y (Subgroup.mem_op.mp γ⁻¹.property)]

/-- Left `G`-ergodicity on `(G ⧸ Γ, quotientMeasure Γ μ 𝓕)` for `SFinite` bi-invariant `μ`. -/
theorem ergodicSMul_quotientMeasure {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ErgodicSMul G (G ⧸ Γ) (quotientMeasure Γ μ 𝓕) := by
  have := smulInvariantMeasure_quotientMeasure h𝓕; refine ⟨fun {A} hA hinv ↦ ?_⟩
  have hS_left : ∀ g : G, (g • ·) ⁻¹' ((@QuotientGroup.mk G _ Γ) ⁻¹' A) =ᵐ[μ]
      (@QuotientGroup.mk G _ Γ) ⁻¹' A := fun g ↦ by
    rcases ae_eq_set.mp (hinv g) with ⟨h₁, h₂⟩
    have hgA : MeasurableSet ((g • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' A) := (measurable_const_smul g) hA
    exact ae_eq_set.mpr
      ⟨preimage_sdiff_quotient_null h𝓕 hgA hA h₁, preimage_sdiff_quotient_null h𝓕 hA hgA h₂⟩
  rcases eventuallyEmptyOrUniv_iff'.mp (aeconst_of_forall_preimage_smul_ae_eq G
    (measurableSet_quotient.mp hA).nullMeasurableSet hS_left) with h0 | h1
  · refine eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr ?_))
    rw [quotientMeasure_apply hA]; exact measure_mono_null inter_subset_left (ae_eq_empty.mp h0)
  · refine eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr ?_))
    rw [quotientMeasure_apply hA.compl]
    exact measure_mono_null inter_subset_left (ae_eq_univ.mp h1)

/-- Left `G`-ergodicity on `(G ⧸ Γ, quotientProbMeasure Γ μ 𝓕)` for `SFinite` bi-invariant `μ`. -/
theorem ergodicSMul_quotientProbMeasure {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    ErgodicSMul G (G ⧸ Γ) (quotientProbMeasure Γ μ 𝓕) := by
  have := ergodicSMul_quotientMeasure h𝓕; have := smulInvariantMeasure_quotientProbMeasure h𝓕
  refine ⟨fun {A} hA hinv ↦ ?_⟩
  by_cases hbad : μ 𝓕 = 0 ∨ μ 𝓕 = ∞
  · rw [quotientProbMeasure_def, ite_eq_left_iff.mpr fun h ↦ (h hbad).elim]
    exact EventuallyEmptyOrUniv.bot.anti ae_zero.le
  · push Not at hbad; let c : ℝ≥0 := (μ 𝓕).toNNReal
    have hc : (c : ℝ≥0∞) = μ 𝓕 := ENNReal.coe_toNNReal hbad.2
    have hc0 : c ≠ 0 := fun h0 ↦ hbad.1 (by rw [← hc, h0, ENNReal.coe_zero])
    have hsmul : quotientProbMeasure Γ μ 𝓕 = c⁻¹ • quotientMeasure Γ μ 𝓕 := by
      rw [quotientProbMeasure_of_ne_zero_ne_top hbad.1 hbad.2, ← hc, ← ENNReal.coe_inv hc0]; rfl
    have hae_eq : ae (quotientProbMeasure Γ μ 𝓕) = ae (quotientMeasure Γ μ 𝓕) := by
      rw [hsmul, Measure.ae_smul_measure_eq (inv_ne_zero hc0)]
    rw [hae_eq]; exact ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ by
      simpa only [EventuallyEq, hae_eq] using hinv g
end ErgodicLeftAction

section OpenPosQuotient
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [Countable Γ]
  {μ : Measure G} [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
/-- Open-positivity of `(π_Γ)_*(μ|_𝓕)` for any opens-measurable `σ`-algebra on `G ⧸ Γ`. -/
theorem isOpenPosMeasure_map_quotientGroup_mk {m : MeasurableSpace (G ⧸ Γ)}
    [@OpensMeasurableSpace (G ⧸ Γ) _ m] {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    (hπ : @Measurable G (G ⧸ Γ) _ m (@QuotientGroup.mk G _ Γ)) :
    (@Measure.map G (G ⧸ Γ) _ m (@QuotientGroup.mk G _ Γ) (μ.restrict 𝓕)).IsOpenPosMeasure := by
  let _ : MeasurableSpace (G ⧸ Γ) := m; refine ⟨fun U hU hne ↦ ?_⟩
  rw [Measure.map_apply hπ hU.measurableSet, Measure.restrict_apply (hπ hU.measurableSet)]
  intro h0; obtain ⟨x, hx⟩ := hne; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ((hU.preimage QuotientGroup.continuous_mk).measure_ne_zero μ ⟨g, hx⟩)
    (h𝓕.measure_zero_of_invariant _ (fun γ ↦ ?_) h0)
  ext y; rw [mem_smul_set_iff_inv_smul_mem]; simp only [mem_preimage]
  change ((y * MulOpposite.unop γ⁻¹.val : G) : G ⧸ Γ) ∈ U ↔ (y : G ⧸ Γ) ∈ U
  rw [QuotientGroup.mk_mul_of_mem y (Subgroup.mem_op.mp γ⁻¹.property)]

/-- Open-positivity of `quotientMeasure Γ μ 𝓕` on a Borel topological group `(G, μ)`. -/
theorem isOpenPosMeasure_quotientMeasure {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    (quotientMeasure Γ μ 𝓕).IsOpenPosMeasure := by
  have : OpensMeasurableSpace (G ⧸ Γ) := ⟨MeasurableSpace.generateFrom_le fun U hU ↦
    measurableSet_quotient.mpr (hU.preimage QuotientGroup.continuous_mk).measurableSet⟩
  rw [quotientMeasure_def]
  exact isOpenPosMeasure_map_quotientGroup_mk h𝓕 QuotientGroup.measurable_coe

/-- Under `isOpenPosMeasure_quotientMeasure`, `quotientMeasure Γ μ 𝓕` has full support. -/
theorem support_quotientMeasure_eq_univ {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) :
    (quotientMeasure Γ μ 𝓕).support = Set.univ := by
  have := isOpenPosMeasure_quotientMeasure h𝓕; exact Measure.support_eq_univ

/-- When `0 < μ 𝓕 < ∞`, `quotientProbMeasure Γ μ 𝓕` is positive on nonempty open sets. -/
theorem isOpenPosMeasure_quotientProbMeasure {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) :
    (quotientProbMeasure Γ μ 𝓕).IsOpenPosMeasure := by
  have := isOpenPosMeasure_quotientMeasure h𝓕
  rw [quotientProbMeasure_of_ne_zero_ne_top hzero htop]
  exact Measure.isOpenPosMeasure_smul (μ := quotientMeasure Γ μ 𝓕) (ENNReal.inv_ne_zero.mpr htop)

/-- When `0 < μ 𝓕 < ∞`, `quotientProbMeasure Γ μ 𝓕` has full topological support `Set.univ`. -/
theorem support_quotientProbMeasure_eq_univ {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) :
    (quotientProbMeasure Γ μ 𝓕).support = Set.univ := by
  have := isOpenPosMeasure_quotientProbMeasure h𝓕 hzero htop; exact Measure.support_eq_univ
end OpenPosQuotient

section Unfolding
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ]
/-- Measurability of `automorphize f : G ⧸ Γ → ℝ≥0∞` on the quotient `σ`-algebra. -/
theorem measurable_automorphize_ennreal {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (QuotientGroup.automorphize (Γ := Γ) f) := by
  have hcomp : QuotientGroup.automorphize (Γ := Γ) f ∘ (@QuotientGroup.mk G _ Γ) =
      fun g : G ↦ ∑' γ : Γ, f (g * γ) := funext (automorphize_mk_eq_tsum_mul f)
  exact QuotientGroup.measurable_from_quotient.mpr
    (hcomp ▸ Measurable.tsum fun γ : Γ ↦ hf.comp (measurable_mul_const (γ : G)))

/-- Strong measurability of `automorphize f : G ⧸ Γ → E` into a Banach space `E`. -/
theorem stronglyMeasurable_automorphize {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : G → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (QuotientGroup.automorphize (Γ := Γ) f) := by
  borelize E; rw [stronglyMeasurable_iff_measurable_separable]
  have hcomp : QuotientGroup.automorphize (Γ := Γ) f ∘ (@QuotientGroup.mk G _ Γ) =
      fun g : G ↦ ∑' γ : Γ, f (g * γ) := funext (automorphize_mk_eq_tsum_mul f)
  have hsum : StronglyMeasurable fun g : G ↦ ∑' γ : Γ, f (g * γ) :=
    StronglyMeasurable.tsum fun γ : Γ ↦ hf.comp_measurable (measurable_mul_const (γ : G))
  rcases stronglyMeasurable_iff_measurable_separable.mp hsum with ⟨hmeas, hsep⟩
  refine ⟨QuotientGroup.measurable_from_quotient.mpr (hcomp ▸ hmeas), ?_⟩
  rwa [show range (QuotientGroup.automorphize (Γ := Γ) f) =
    range (fun g : G ↦ ∑' γ : Γ, f (g * γ)) by
      rw [← hcomp, range_comp, QuotientGroup.mk_surjective.range_eq, image_univ]]

section RightInvariantUnfolding
variable {μ : Measure G} [μ.IsMulRightInvariant] {𝓕 : Set G}
private lemma ae_all_coset_eq {E : Type*} {f₁ f₂ : G → E} (heq : f₁ =ᵐ[μ] f₂) :
    ∀ᵐ x : G ⧸ Γ ∂(quotientMeasure Γ μ 𝓕),
      ∀ g : G, (g : G ⧸ Γ) = x → ∀ γ : Γ, f₁ (g * γ) = f₂ (g * γ) := by
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ :=
    exists_measurable_superset_of_null (heq : μ {g₀ : G | f₁ g₀ ≠ f₂ g₀} = 0)
  let N : Set G := ⋃ γ : Γ, (· * (γ : G)) ⁻¹' N₀
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun γ : Γ ↦ hN₀_meas.preimage (measurable_mul_const (γ : G))
  have hN_null : μ N = 0 :=
    measure_iUnion_null fun γ : Γ ↦ by rw [measure_preimage_mul_right, hN₀_null]
  let B : Set (G ⧸ Γ) := (@QuotientGroup.mk G _ Γ) '' N
  have hpreB : (@QuotientGroup.mk G _ Γ) ⁻¹' B = N := by
    ext g; simp only [B, mem_preimage, mem_image]
    refine ⟨fun ⟨g', hg'N, hg'eq⟩ ↦ ?_, fun hgN ↦ ⟨g, hgN, rfl⟩⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hg'N; have hmem : g'⁻¹ * g ∈ Γ := QuotientGroup.eq.mp hg'eq
    exact mem_iUnion.mpr ⟨⟨(g'⁻¹ * g)⁻¹ * γ, Γ.mul_mem (Γ.inv_mem hmem) γ.property⟩,
      by simpa [mul_assoc] using hγ⟩
  have hB_null : quotientMeasure Γ μ 𝓕 B = 0 := by
    rw [quotientMeasure_apply (measurableSet_quotient.mpr (hpreB ▸ hN_meas)), hpreB]
    exact measure_mono_null inter_subset_left hN_null
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hB_null
  push Not at hx; rcases hx with ⟨g, rfl, γ, hne⟩; exact ⟨g, mem_iUnion.mpr ⟨γ, hN₀_sub hne⟩, rfl⟩

/-- **Tonelli–Siegel non-negative unfolding identity** on `quotientMeasure Γ μ 𝓕`. -/
theorem lintegral_automorphize (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : G ⧸ Γ, QuotientGroup.automorphize f x ∂(quotientMeasure Γ μ 𝓕) = ∫⁻ g : G, f g ∂μ := by
  rw [quotientMeasure_def,
    lintegral_map (measurable_automorphize_ennreal hf) QuotientGroup.measurable_coe]
  simp only [automorphize_mk_eq_tsum_mul]
  rw [lintegral_tsum (f := fun (γ : Γ) (a : G) ↦ f (a * γ))
      (fun γ ↦ (hf.comp (measurable_mul_const (γ : G))).aemeasurable), h𝓕.lintegral_eq_tsum'' f]
  exact (Subgroup.equivOp Γ).tsum_eq (fun g : Γ.op ↦ ∫⁻ x in 𝓕, f (g • x) ∂μ)

/-- Normalized non-negative unfolding identity on `quotientProbMeasure Γ μ 𝓕` (`0 < μ 𝓕 < ∞`). -/
theorem lintegral_automorphize_prob (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : G ⧸ Γ, QuotientGroup.automorphize f x ∂(quotientProbMeasure Γ μ 𝓕) =
      (μ 𝓕)⁻¹ * ∫⁻ g : G, f g ∂μ := by
  rw [quotientProbMeasure_of_ne_zero_ne_top hzero htop, lintegral_smul_measure,
    lintegral_automorphize h𝓕 hf, smul_eq_mul]

/-- Automatic `AEStronglyMeasurable` descent of `automorphize f` on a Banach space `E`. -/
theorem aestronglyMeasurable_automorphize {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : G → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (QuotientGroup.automorphize (Γ := Γ) f) (quotientMeasure Γ μ 𝓕) := by
  refine ⟨QuotientGroup.automorphize (Γ := Γ) (hf.mk f),
    stronglyMeasurable_automorphize hf.stronglyMeasurable_mk, ?_⟩
  filter_upwards [ae_all_coset_eq (𝓕 := 𝓕) hf.ae_eq_mk] with x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [automorphize_mk_eq_tsum_mul, automorphize_mk_eq_tsum_mul]; exact tsum_congr fun γ ↦ hx g rfl γ

/-- **Almost-everywhere norm summability** of `γ ↦ ‖f (g * γ)‖` for `f ∈ L¹(G, μ; E)`. -/
theorem ae_summable_norm_translate (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ x : G ⧸ Γ ∂(quotientMeasure Γ μ 𝓕),
      ∀ g : G, (g : G ⧸ Γ) = x → Summable fun γ : Γ ↦ ‖f (g * γ)‖ := by
  let f₀ : G → E := hf.aestronglyMeasurable.mk f
  let fn : G → ℝ≥0∞ := fun g ↦ ‖f₀ g‖ₑ
  have hfn_meas : Measurable fn := hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  have hae_mk : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hlt : ∫⁻ x : G ⧸ Γ, QuotientGroup.automorphize fn x ∂(quotientMeasure Γ μ 𝓕) < ∞ := by
    rw [lintegral_automorphize h𝓕 hfn_meas,
      lintegral_congr_ae (hae_mk.symm.mono fun g hg ↦ congrArg (‖·‖ₑ) hg)]
    exact hf.hasFiniteIntegral
  filter_upwards [ae_lt_top (measurable_automorphize_ennreal hfn_meas) hlt.ne,
    ae_all_coset_eq (𝓕 := 𝓕) hae_mk] with x hx_fin hx_eq g rfl
  rw [automorphize_mk_eq_tsum_mul] at hx_fin
  have hsum_nn : Summable fun γ : Γ ↦ ‖f₀ (g * γ)‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [fn, eNorm_eq_nnNorm] using hx_fin.ne)
  exact (NNReal.summable_coe.mpr hsum_nn).congr fun γ ↦ by
    change (‖f₀ (g * γ)‖ : ℝ) = ‖f (g * γ)‖; rw [hx_eq g rfl γ]

/-- **Almost-everywhere unconditional summability along cosets** in a Banach space `E`. -/
theorem ae_summable_translate (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ x : G ⧸ Γ ∂(quotientMeasure Γ μ 𝓕),
      ∀ g : G, (g : G ⧸ Γ) = x → Summable fun γ : Γ ↦ f (g * γ) := by
  filter_upwards [ae_summable_norm_translate h𝓕 hf] with x hx g hg using (hx g hg).of_norm

/-- Extended `L¹` norm contraction of `QuotientGroup.automorphize f` for `f ∈ L¹(G, μ; E)`. -/
theorem enorm_lintegral_automorphize_le (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Integrable f μ) :
    ∫⁻ x : G ⧸ Γ, ‖QuotientGroup.automorphize (Γ := Γ) f x‖ₑ ∂(quotientMeasure Γ μ 𝓕) ≤
      ∫⁻ g : G, ‖f g‖ₑ ∂μ := by
  let f₀ : G → E := hf.aestronglyMeasurable.mk f; let fn : G → ℝ≥0∞ := fun g ↦ ‖f₀ g‖ₑ
  have hae_mk : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hle_ae : ∀ᵐ x : G ⧸ Γ ∂(quotientMeasure Γ μ 𝓕),
      ‖QuotientGroup.automorphize (Γ := Γ) f x‖ₑ ≤ QuotientGroup.automorphize fn x := by
    filter_upwards [ae_all_coset_eq (𝓕 := 𝓕) hae_mk] with x hx_eq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [automorphize_mk_eq_tsum_mul, automorphize_mk_eq_tsum_mul]
    exact eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun γ ↦ congrArg (‖·‖ₑ) (hx_eq g rfl γ))
  exact (lintegral_mono_ae hle_ae).trans_eq
    ((lintegral_automorphize h𝓕 hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm).trans
      (lintegral_congr_ae (hae_mk.symm.mono fun g hg ↦ congrArg (‖·‖ₑ) hg)))

/-- Integrability of `automorphize f` on `quotientMeasure Γ μ 𝓕` for `f ∈ L¹(G, μ; E)`. -/
theorem integrable_automorphize (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : G → E} (hf : Integrable f μ) :
    Integrable (QuotientGroup.automorphize (Γ := Γ) f) (quotientMeasure Γ μ 𝓕) :=
  ⟨aestronglyMeasurable_automorphize hf.aestronglyMeasurable,
    (enorm_lintegral_automorphize_le h𝓕 hf).trans_lt hf.hasFiniteIntegral⟩

/-- Real-valued `L¹` norm contraction `∫ x, ‖automorphize f x‖ ∂μ_𝓕 ≤ ∫ g, ‖f g‖ ∂μ`. -/
theorem norm_automorphize_le (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : G → E} (hf : Integrable f μ) :
    ∫ x : G ⧸ Γ, ‖QuotientGroup.automorphize (Γ := Γ) f x‖ ∂(quotientMeasure Γ μ 𝓕) ≤
      ∫ g : G, ‖f g‖ ∂μ := by
  rw [integral_norm_eq_lintegral_eNorm (integrable_automorphize h𝓕 hf).aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.hasFiniteIntegral.ne (enorm_lintegral_automorphize_le h𝓕 hf)

/-- **Bochner unfolding integration formula** (without external measurability of
`automorphize f`). -/
theorem integral_automorphize (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ x : G ⧸ Γ, QuotientGroup.automorphize f x ∂(quotientMeasure Γ μ 𝓕) = ∫ g : G, f g ∂μ := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  rw [quotientMeasure_def, integral_map QuotientGroup.measurable_coe.aemeasurable
    (aestronglyMeasurable_automorphize (Γ := Γ) (𝓕 := 𝓕) hf.aestronglyMeasurable)]
  refine (integral_tsum (f := fun (i : Γ.op) (x : G) ↦ f (i • x)) (fun i ↦
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_smul i μ).quasiMeasurePreserving).restrict) ?_).trans
      (h𝓕.integral_eq_tsum'' f hf).symm
  rw [← h𝓕.lintegral_eq_tsum'' (‖f ·‖ₑ)]; exact hf.hasFiniteIntegral.ne

/-- Integrability of `automorphize f` on `quotientProbMeasure Γ μ 𝓕` when `0 < μ 𝓕 < ∞`. -/
theorem integrable_automorphize_prob (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : G → E} (hf : Integrable f μ) :
    Integrable (QuotientGroup.automorphize (Γ := Γ) f) (quotientProbMeasure Γ μ 𝓕) := by
  rw [quotientProbMeasure_of_ne_zero_ne_top hzero htop]
  exact (integrable_automorphize h𝓕 hf).smul_measure (ENNReal.inv_ne_top.mpr hzero)

/-- **Normalized Bochner unfolding formula** on `quotientProbMeasure Γ μ 𝓕` (`0 < μ 𝓕 < ∞`). -/
theorem integral_automorphize_prob (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ)
    (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ x : G ⧸ Γ, QuotientGroup.automorphize f x ∂(quotientProbMeasure Γ μ 𝓕) =
      (μ.real 𝓕)⁻¹ • ∫ g : G, f g ∂μ := by
  rw [quotientProbMeasure_of_ne_zero_ne_top hzero htop, integral_smul_measure,
    integral_automorphize h𝓕 hf, Measure.real, ENNReal.toReal_inv]
end RightInvariantUnfolding
end Unfolding
end QuotientGroup

namespace MeasureTheory
section KoopmanRep
variable (G : Type*) [Group G] {X : Type*} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (ν : Measure X)
/-- **The Koopman representation** of `G` on `Lp V 2 ν` via `(κ g φ) x =ᵐ[ν] φ (g⁻¹ • x)`. -/
noncomputable def koopmanRep [SMulInvariantMeasure G X ν] (𝕜 V : Type*)
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] :
    ContRepresentation 𝕜 G (Lp V 2 ν) :=
  .ofMonoidHom
    { toFun g := (Lp.compMeasurePreservingₗᵢ 𝕜 (g⁻¹ • · : X → X)
        (measurePreserving_smul g⁻¹ ν)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun f ↦ by
        simp only [one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply, inv_one, one_smul, ← Function.id_def]
        exact Lp.compMeasurePreserving_id_apply f
      map_mul' g₁ g₂ := ContinuousLinearMap.ext fun f ↦ by
        have hfun : (fun x : X ↦ (g₁ * g₂)⁻¹ • x) =
            (fun x : X ↦ g₂⁻¹ • x) ∘ (fun x : X ↦ g₁⁻¹ • x) := by ext x; simp [mul_smul]
        simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply, hfun]
        exact Lp.compMeasurePreserving_comp_apply f
          (measurePreserving_smul g₂⁻¹ ν) (measurePreserving_smul g₁⁻¹ ν) }

variable {G} in
/-- Operator-level unfolding of `MeasureTheory.koopmanRep`. -/
lemma koopmanRep_def [SMulInvariantMeasure G X ν] (𝕜 V : Type*)
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] (g : G) :
    koopmanRep G ν 𝕜 V g = (Lp.compMeasurePreservingₗᵢ 𝕜 (g⁻¹ • · : X → X)
      (measurePreserving_smul g⁻¹ ν)).toContinuousLinearMap := by rw [koopmanRep]; rfl

variable {G} in
/-- Evaluation of `MeasureTheory.koopmanRep` via `Lp.compMeasurePreserving`. -/
@[grind =] lemma koopmanRep_apply [SMulInvariantMeasure G X ν] {𝕜 V : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    (g : G) (φ : Lp V 2 ν) : koopmanRep G ν 𝕜 V g φ =
      Lp.compMeasurePreserving (g⁻¹ • · : X → X) (measurePreserving_smul g⁻¹ ν) φ := by
  rw [koopmanRep_def, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply]

variable {G} in
/-- Almost-everywhere pointwise formula `(koopmanRep G ν 𝕜 V g φ) x = φ (g⁻¹ • x)`. -/
theorem coeFn_koopmanRep [SMulInvariantMeasure G X ν] {𝕜 V : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    (g : G) (φ : Lp V 2 ν) : koopmanRep G ν 𝕜 V g φ =ᵐ[ν] fun x ↦ φ (g⁻¹ • x) := by
  rw [koopmanRep_apply]; exact Lp.coeFn_compMeasurePreserving φ (measurePreserving_smul g⁻¹ ν)

/-- Identity action `koopmanRep G ν 𝕜 V 1 = ContinuousLinearMap.id 𝕜 (Lp V 2 ν)`. -/
theorem koopmanRep_one [SMulInvariantMeasure G X ν] (𝕜 V : Type*)
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] :
    koopmanRep G ν 𝕜 V (1 : G) = ContinuousLinearMap.id 𝕜 (Lp V 2 ν) :=
  map_one (koopmanRep G ν 𝕜 V)

variable {G} in
/-- Composition law for `MeasureTheory.koopmanRep` on `G`. -/
theorem koopmanRep_mul [SMulInvariantMeasure G X ν] {𝕜 V : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V] (g₁ g₂ : G) :
    koopmanRep G ν 𝕜 V (g₁ * g₂) = (koopmanRep G ν 𝕜 V g₁).comp (koopmanRep G ν 𝕜 V g₂) :=
  map_mul (koopmanRep G ν 𝕜 V) g₁ g₂

variable {G} in
/-- Every Koopman operator preserves the `L²` norm. -/
@[simp] theorem norm_koopmanRep_apply [SMulInvariantMeasure G X ν] {𝕜 V : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    (g : G) (φ : Lp V 2 ν) : ‖koopmanRep G ν 𝕜 V g φ‖ = ‖φ‖ := by
  rw [koopmanRep_apply]; exact Lp.norm_compMeasurePreserving φ (measurePreserving_smul g⁻¹ ν)

/-- **Unitarity of the Koopman representation** on `Lp V 2 ν` for `[RCLike 𝕜]`. -/
theorem isUnitary_koopmanRep [SMulInvariantMeasure G X ν] (𝕜 V : Type*)
    [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    (koopmanRep G ν 𝕜 V).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g φ ↦ norm_koopmanRep_apply ν g φ

variable {G} in
/-- Inner-product preservation `⟪koopmanRep ... g φ, koopmanRep ... g ψ⟫_𝕜 = ⟪φ, ψ⟫_𝕜`. -/
@[simp] theorem inner_koopmanRep_apply [SMulInvariantMeasure G X ν] {𝕜 V : Type*}
    [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (g : G) (φ ψ : Lp V 2 ν) :
    ⟪koopmanRep G ν 𝕜 V g φ, koopmanRep G ν 𝕜 V g ψ⟫_𝕜 = ⟪φ, ψ⟫_𝕜 :=
  (isUnitary_koopmanRep G ν 𝕜 V).inner_map_map g φ ψ

variable {G} in
/-- **Orbit continuity of `koopmanRep`** for continuous Borel actions on `R1Space` carriers. -/
@[fun_prop] theorem continuous_koopmanRep_apply [SMulInvariantMeasure G X ν] {𝕜 V : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [BorelSpace X] [R1Space X] [ContinuousSMul G X]
    [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop] (φ : Lp V 2 ν) :
    Continuous fun g : G ↦ koopmanRep G ν 𝕜 V g φ := by
  let T : G → C(X, X) := fun g ↦ ⟨fun x : X ↦ g⁻¹ • x, continuous_const_smul g⁻¹⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    exact (continuous_fst.inv).smul continuous_snd
  simp only [koopmanRep_apply]
  exact continuous_const.compMeasurePreservingLp hT
    (fun g ↦ measurePreserving_smul g⁻¹ ν) (by simp)

/-- **Joint strong continuity of the Koopman representation** on `G × Lp V 2 ν`. -/
theorem isJointlyContinuous_koopmanRep [SMulInvariantMeasure G X ν] (𝕜 V : Type*)
    [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [BorelSpace X] [R1Space X] [ContinuousSMul G X]
    [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop] :
    (koopmanRep G ν 𝕜 V).IsJointlyContinuous :=
  ((isUnitary_koopmanRep G ν 𝕜 V).isJointlyContinuous_iff_forall_continuous_apply).mpr
    (continuous_koopmanRep_apply ν)

variable {G} in
/-- Every `G`-invariant vector in `Lp V 2 ν` under `ErgodicSMul G X ν` is a.e. constant. -/
theorem ae_eq_const_of_mem_invariants_koopmanRep [ErgodicSMul G X ν]
    {𝕜 V : Type*} [NormedRing 𝕜] [NormedAddCommGroup V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]
    {φ : Lp V 2 ν} (hφ : φ ∈ (koopmanRep G ν 𝕜 V).invariants) :
    ∃ c : V, (φ : X → V) =ᵐ[ν] const X c := by
  borelize V
  have hm : AEStronglyMeasurable (φ : X → V) ν := Lp.aestronglyMeasurable φ
  rcases hm.isSeparable_ae_range with ⟨t, ht, hφt⟩
  have : SecondCountableTopology t := ht.secondCountableTopology
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet hφt ?_
  intro U hU
  have hinv : ∀ g : G, (g • ·) ⁻¹' ((φ : X → V) ⁻¹' U) =ᵐ[ν] (φ : X → V) ⁻¹' U := fun g ↦ by
    have heq : koopmanRep G ν 𝕜 V g⁻¹ φ = φ := (ContRepresentation.mem_invariants φ).mp hφ g⁻¹
    have h1 := coeFn_koopmanRep (G := G) (𝕜 := 𝕜) (V := V) ν g⁻¹ φ; rw [heq] at h1
    exact ((show (fun x : X ↦ (φ : X → V) (g • x)) =ᵐ[ν] (φ : X → V) by
      simpa only [inv_inv] using h1.symm).mono fun x hx ↦ by simp [hx]).set_eq
  exact eventuallyEmptyOrUniv_iff.mp
    (aeconst_of_forall_preimage_smul_ae_eq G (hm.aemeasurable.nullMeasurable hU) hinv)
end KoopmanRep

section MeanZeroSubspace
variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
private noncomputable def integralLpCLM : Lp 𝕜 2 ν →L[𝕜] 𝕜 :=
  (InnerProductSpace.toDual 𝕜 (Lp 𝕜 2 ν))
    (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜))

/-- **The closed mean-zero subspace `L²_0(X, ν; 𝕜)`** of `Lp 𝕜 2 ν` (`[IsFiniteMeasure ν]`). -/
noncomputable def meanZeroLp : Submodule 𝕜 (Lp 𝕜 2 ν) :=
  LinearMap.ker (integralLpCLM 𝕜 ν).toLinearMap

/-- Carrier characterization of `MeasureTheory.meanZeroLp`. -/
lemma meanZeroLp_def : (meanZeroLp 𝕜 ν : Set (Lp 𝕜 2 ν)) = {φ : Lp 𝕜 2 ν | ∫ x, φ x ∂ν = 0} := by
  ext φ; change ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜), φ⟫_𝕜 =
    0 ↔ ∫ x, φ x ∂ν = 0
  rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ν Set.univ) φ,
    Measure.restrict_univ]

/-- Membership in `MeasureTheory.meanZeroLp 𝕜 ν` holds iff `∫ x, φ x ∂ν = 0`. -/
@[simp, grind =] lemma mem_meanZeroLp_iff {φ : Lp 𝕜 2 ν} :
    φ ∈ meanZeroLp 𝕜 ν ↔ ∫ x, φ x ∂ν = 0 := by
  change φ ∈ (meanZeroLp 𝕜 ν : Set (Lp 𝕜 2 ν)) ↔ _; rw [meanZeroLp_def]; rfl

/-- `MeasureTheory.meanZeroLp 𝕜 ν` is a closed subspace of `Lp 𝕜 2 ν`. -/
theorem isClosed_meanZeroLp : IsClosed (meanZeroLp 𝕜 ν : Set (Lp 𝕜 2 ν)) :=
  (integralLpCLM 𝕜 ν).isClosed_ker

/-- `MeasureTheory.meanZeroLp 𝕜 ν` equals the orthogonal complement `(𝕜 ∙ 1_X)ᗮ` of constants. -/
theorem meanZeroLp_eq_orthogonal_span_one : meanZeroLp 𝕜 ν = (Submodule.span 𝕜
    ({indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜)} :
      Set (Lp 𝕜 2 ν)))ᗮ := by
  ext φ; rw [mem_meanZeroLp_iff, Submodule.mem_orthogonal_singleton_iff_inner_left,
    ← inner_eq_zero_symm, L2.inner_indicatorConstLp_one MeasurableSet.univ
      (measure_ne_top ν Set.univ) φ, Measure.restrict_univ]

section GroupFinite
variable (G : Type*) [Group G] [MulAction G X] [MeasurableConstSMul G X]
  [SMulInvariantMeasure G X ν]
variable {G} in
/-- `MeasureTheory.meanZeroLp 𝕜 ν` is invariant under `MeasureTheory.koopmanRep`. -/
theorem koopmanRep_mem_meanZeroLp {φ : Lp 𝕜 2 ν} (hφ : φ ∈ meanZeroLp 𝕜 ν) (g : G) :
    koopmanRep G ν 𝕜 𝕜 g φ ∈ meanZeroLp 𝕜 ν := by
  rw [mem_meanZeroLp_iff] at hφ ⊢
  rw [integral_congr_ae (coeFn_koopmanRep (G := G) (𝕜 := 𝕜) (V := 𝕜) ν g φ),
    (measurePreserving_smul g⁻¹ ν).integral_comp (measurableEmbedding_const_smul g⁻¹), hφ]

/-- **The restricted Koopman representation** `κ_ν^0` of `G` on `MeasureTheory.meanZeroLp 𝕜 ν`. -/
noncomputable def koopmanMeanZeroRep : ContRepresentation 𝕜 G (meanZeroLp 𝕜 ν) :=
  (koopmanRep G ν 𝕜 𝕜).subrepresentation (meanZeroLp 𝕜 ν) fun g _ hφ ↦
    koopmanRep_mem_meanZeroLp 𝕜 ν hφ g

/-- Definitional unfolding of `MeasureTheory.koopmanMeanZeroRep` as a subrepresentation. -/
lemma koopmanMeanZeroRep_def : koopmanMeanZeroRep 𝕜 ν G =
    (koopmanRep G ν 𝕜 𝕜).subrepresentation (meanZeroLp 𝕜 ν) fun g _ hφ ↦
      koopmanRep_mem_meanZeroLp 𝕜 ν hφ g := by rw [koopmanMeanZeroRep]

variable {G} in
/-- Coercion of `MeasureTheory.koopmanMeanZeroRep` to `Lp 𝕜 2 ν` agrees with `koopmanRep`. -/
@[simp, grind =] lemma coe_koopmanMeanZeroRep_apply (g : G) (u : meanZeroLp 𝕜 ν) :
    ((koopmanMeanZeroRep 𝕜 ν G g u : meanZeroLp 𝕜 ν) : Lp 𝕜 2 ν) =
      koopmanRep G ν 𝕜 𝕜 g (u : Lp 𝕜 2 ν) := by
  rw [koopmanMeanZeroRep_def, ContRepresentation.coe_subrepresentation_apply]

/-- `MeasureTheory.koopmanMeanZeroRep 𝕜 ν G` is unitary. -/
theorem isUnitary_koopmanMeanZeroRep : (koopmanMeanZeroRep 𝕜 ν G).IsUnitary :=
  (isUnitary_koopmanRep G ν 𝕜 𝕜).subrepresentation _
end GroupFinite
end MeanZeroSubspace

section SubgroupErgodicity
variable (𝕜 : Type*) [RCLike 𝕜] {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (ν : Measure X) [SMulInvariantMeasure G X ν] [IsProbabilityMeasure ν]
  (H : Subgroup G)
private noncomputable def constOneLp : Lp 𝕜 2 ν :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜)

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X ν] in
private lemma constOneLp_ae : (constOneLp 𝕜 ν : X → 𝕜) =ᵐ[ν] const X 1 := by
  rw [constOneLp]; exact (indicatorConstLp_coeFn (p := 2) (μ := ν) (s := Set.univ)
    (hs := MeasurableSet.univ) (hμs := measure_ne_top ν Set.univ) (c := (1 : 𝕜))).mono fun _ hx ↦ by
      rw [hx, indicator_univ]; rfl

private lemma koopmanRep_constOneLp (g : G) :
    koopmanRep G ν 𝕜 𝕜 g (constOneLp 𝕜 ν) = constOneLp 𝕜 ν := by
  apply Lp.ext; filter_upwards [coeFn_koopmanRep (G := G) (𝕜 := 𝕜) (V := 𝕜) ν g (constOneLp 𝕜 ν),
    (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae_eq_comp (constOneLp_ae 𝕜 ν),
    constOneLp_ae 𝕜 ν] with _ h1 h2 h3 using h1.trans (h2.trans h3.symm)

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X ν] in
private lemma integral_smul_constOneLp (c : 𝕜) :
    ∫ x, ((c • constOneLp 𝕜 ν : Lp 𝕜 2 ν) : X → 𝕜) x ∂ν = c := by
  rw [integral_congr_ae (Lp.coeFn_smul c _)]; simp only [Pi.smul_apply, integral_smul, constOneLp]
  rw [integral_indicatorConstLp MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜),
    probReal_univ, one_smul, smul_eq_mul, mul_one]

/-- `ErgodicSMul H X ν` holds iff every `H`-invariant `Lp 𝕜 2 ν` vector is a.e. constant. -/
theorem ergodicSMul_subgroup_iff_forall_ae_eq_const :
    ErgodicSMul H X ν ↔ ∀ φ : Lp 𝕜 2 ν, (∀ h : H, koopmanRep G ν 𝕜 𝕜 (h : G) φ = φ) →
      ∃ c : 𝕜, (φ : X → 𝕜) =ᵐ[ν] const X c := by
  refine ⟨fun _ φ hφ ↦ ae_eq_const_of_mem_invariants_koopmanRep (G := H) (𝕜 := 𝕜) (V := 𝕜) ν
    ((ContRepresentation.mem_invariants φ).mpr hφ), fun hconst ↦ ⟨fun {A} hA hinv ↦ ?_⟩⟩
  let indA : Lp 𝕜 2 ν := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : 𝕜)
  have hindA_ae : (indA : X → 𝕜) =ᵐ[ν] A.indicator (fun _ ↦ (1 : 𝕜)) :=
    indicatorConstLp_coeFn (p := 2) (μ := ν) (s := A) (hs := hA)
      (hμs := measure_ne_top ν A) (c := (1 : 𝕜))
  have hind_inv : ∀ h : H, koopmanRep G ν 𝕜 𝕜 (h : G) indA = indA := fun h ↦ by
    rw [koopmanRep_apply, Lp.indicatorConstLp_compMeasurePreserving hA (measure_ne_top ν A)
      (1 : 𝕜) (measurePreserving_smul (h : G)⁻¹ ν)]; apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := ν) (s := ((h : G)⁻¹ • ·) ⁻¹' A)
        (hs := (measurable_const_smul (h : G)⁻¹) hA) (hμs := measure_ne_top ν _) (c := (1 : 𝕜)),
      hindA_ae, hinv h⁻¹] with x h1 h2 hxA
    rw [h1, h2]; by_cases hx : x ∈ A
    · have hx' : x ∈ ((h : G)⁻¹ • ·) ⁻¹' A := hxA.mpr hx; simp [hx, hx']
    · have hx' : x ∉ ((h : G)⁻¹ • ·) ⁻¹' A := fun hm ↦ hx (hxA.mp hm); simp [hx, hx']
  obtain ⟨c, hc⟩ := hconst indA hind_inv
  have hae_eq : A.indicator (fun _ : X ↦ (1 : 𝕜)) =ᵐ[ν] const X c := hindA_ae.symm.trans hc
  by_cases hA0 : ν A = 0
  · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr hA0))
  · have hc1 : c = 1 := by
      have hex : ∃ x ∈ A, A.indicator (fun _ : X ↦ (1 : 𝕜)) x = c := by
        by_contra! hno; exact hA0 (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae_eq))
      rcases hex with ⟨x, hx, heq⟩; simpa [hx] using heq.symm
    subst hc1; exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr
      (measure_mono_null (fun x (hx : x ∉ A) ↦ by simp [hx]) (ae_iff.mp hae_eq))))

private lemma forall_ae_eq_const_iff_invariants_eq_span_one :
    (∀ φ : Lp 𝕜 2 ν, (∀ h : H, koopmanRep G ν 𝕜 𝕜 (h : G) φ = φ) →
      ∃ c : 𝕜, (φ : X → 𝕜) =ᵐ[ν] const X c) ↔
      ((koopmanRep G ν 𝕜 𝕜).restrict H.subtype).invariants =
        Submodule.span 𝕜 ({constOneLp 𝕜 ν} : Set (Lp 𝕜 2 ν)) := by
  refine ⟨fun hconst ↦ ?_, fun hspan φ hφ ↦ ?_⟩
  · ext φ; rw [ContRepresentation.mem_invariants]; refine ⟨fun hφ ↦ ?_, fun hsp h ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hconst φ hφ; refine Submodule.mem_span_singleton.mpr ⟨c, Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_smul c (constOneLp 𝕜 ν), constOneLp_ae 𝕜 ν, hc] with x hs h1 hcx
      change (c • constOneLp 𝕜 ν : Lp 𝕜 2 ν) x = φ x
      rw [hs, Pi.smul_apply, h1, const_apply, smul_eq_mul, mul_one, hcx, const_apply]
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hsp
      change koopmanRep G ν 𝕜 𝕜 (h : G) (c • constOneLp 𝕜 ν) = c • constOneLp 𝕜 ν
      rw [map_smul, koopmanRep_constOneLp]
  · have hmem : φ ∈ ((koopmanRep G ν 𝕜 𝕜).restrict H.subtype).invariants :=
      (ContRepresentation.mem_invariants φ).mpr hφ
    rw [hspan, Submodule.mem_span_singleton] at hmem; obtain ⟨c, rfl⟩ := hmem; refine ⟨c, ?_⟩
    filter_upwards [Lp.coeFn_smul c (constOneLp 𝕜 ν), constOneLp_ae 𝕜 ν] with x h1 h2
    change (c • constOneLp 𝕜 ν : Lp 𝕜 2 ν) x = const X c x
    rw [h1, Pi.smul_apply, h2, const_apply, smul_eq_mul, mul_one, const_apply]

private lemma invariants_eq_span_one_iff_invariants_meanZeroLp_eq_bot :
    ((koopmanRep G ν 𝕜 𝕜).restrict H.subtype).invariants =
      Submodule.span 𝕜 ({constOneLp 𝕜 ν} : Set (Lp 𝕜 2 ν)) ↔
      ((koopmanMeanZeroRep 𝕜 ν G).restrict H.subtype).invariants = ⊥ := by
  refine ⟨fun hspan ↦ ?_, fun hbot ↦ ?_⟩
  · rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
    have hu_inv : (u : Lp 𝕜 2 ν) ∈ ((koopmanRep G ν 𝕜 𝕜).restrict H.subtype).invariants := by
      rw [ContRepresentation.mem_invariants] at hu ⊢; intro h
      simpa only [ContRepresentation.restrict_apply, Subgroup.coe_subtype,
        coe_koopmanMeanZeroRep_apply] using congrArg Subtype.val (hu h)
    rw [hspan, Submodule.mem_span_singleton] at hu_inv; obtain ⟨c, hc⟩ := hu_inv
    have hint0 : ∫ x, (u : Lp 𝕜 2 ν) x ∂ν = 0 := (mem_meanZeroLp_iff 𝕜 ν).mp u.property
    rw [← hc, integral_smul_constOneLp 𝕜 ν c] at hint0
    subst hint0; ext1; exact hc.symm.trans (zero_smul 𝕜 _)
  · ext φ; rw [ContRepresentation.mem_invariants]; refine ⟨fun hφ ↦ ?_, fun hsp h ↦ ?_⟩
    · let c : 𝕜 := ∫ x, (φ : X → 𝕜) x ∂ν; let u₀ : Lp 𝕜 2 ν := φ - c • constOneLp 𝕜 ν
      have hu₀_mem : u₀ ∈ meanZeroLp 𝕜 ν := by
        rw [mem_meanZeroLp_iff, integral_congr_ae (Lp.coeFn_sub φ (c • constOneLp 𝕜 ν))]
        simp only [Pi.sub_apply]; rw [integral_sub ((Lp.memLp φ).integrable one_le_two)
            ((Lp.memLp (c • constOneLp 𝕜 ν)).integrable one_le_two),
          integral_smul_constOneLp 𝕜 ν c, sub_self]
      have hu₀_inv : (⟨u₀, hu₀_mem⟩ : meanZeroLp 𝕜 ν) ∈
          ((koopmanMeanZeroRep 𝕜 ν G).restrict H.subtype).invariants := by
        rw [ContRepresentation.mem_invariants]; intro h; ext1
        simp only [ContRepresentation.restrict_apply, Subgroup.coe_subtype,
          coe_koopmanMeanZeroRep_apply, u₀]
        rw [map_sub, map_smul, koopmanRep_constOneLp,
          show koopmanRep G ν 𝕜 𝕜 (h : G) φ = φ from hφ h]
      rw [hbot, Submodule.mem_bot] at hu₀_inv
      exact Submodule.mem_span_singleton.mpr
        ⟨c, (sub_eq_zero.mp (congrArg Subtype.val hu₀_inv)).symm⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hsp
      change koopmanRep G ν 𝕜 𝕜 (h : G) (c • constOneLp 𝕜 ν) = c • constOneLp 𝕜 ν
      rw [map_smul, koopmanRep_constOneLp]

/-- `ErgodicSMul H X ν` holds iff `L²(X, ν)^H` equals the span of the constant function `1`. -/
theorem ergodicSMul_subgroup_iff_invariants_eq_span_one :
    ErgodicSMul H X ν ↔ ((koopmanRep G ν 𝕜 𝕜).restrict H.subtype).invariants = Submodule.span 𝕜
      ({indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜)} :
        Set (Lp 𝕜 2 ν)) := by
  simpa only [constOneLp] using (ergodicSMul_subgroup_iff_forall_ae_eq_const 𝕜 ν H).trans
    (forall_ae_eq_const_iff_invariants_eq_span_one 𝕜 ν H)

/-- `ErgodicSMul H X ν` holds iff `meanZeroLp 𝕜 ν` has trivial `H`-invariants (`⊥`). -/
theorem ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot :
    ErgodicSMul H X ν ↔ ((koopmanMeanZeroRep 𝕜 ν G).restrict H.subtype).invariants = ⊥ :=
  (ergodicSMul_subgroup_iff_forall_ae_eq_const 𝕜 ν H).trans
    ((forall_ae_eq_const_iff_invariants_eq_span_one 𝕜 ν H).trans
      (invariants_eq_span_one_iff_invariants_meanZeroLp_eq_bot 𝕜 ν H))

/-- **Four-way `L²`-invariants characterization of subgroup ergodicity** on probability spaces. -/
theorem ergodicSMul_subgroup_tfae : List.TFAE
    [ErgodicSMul H X ν,
     ∀ φ : Lp 𝕜 2 ν, (∀ h : H, koopmanRep G ν 𝕜 𝕜 (h : G) φ = φ) →
       ∃ c : 𝕜, (φ : X → 𝕜) =ᵐ[ν] const X c,
     ((koopmanRep G ν 𝕜 𝕜).restrict H.subtype).invariants = Submodule.span 𝕜
       ({indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜)} :
         Set (Lp 𝕜 2 ν)),
     ((koopmanMeanZeroRep 𝕜 ν G).restrict H.subtype).invariants = ⊥] := by
  tfae_have 1 ↔ 2 := ergodicSMul_subgroup_iff_forall_ae_eq_const 𝕜 ν H
  tfae_have 1 ↔ 3 := ergodicSMul_subgroup_iff_invariants_eq_span_one 𝕜 ν H
  tfae_have 1 ↔ 4 := ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot 𝕜 ν H
  tfae_finish
end SubgroupErgodicity
end MeasureTheory

namespace QuotientGroup
section MulRealWitness
private instance instIsMulRightInvariantMultiplicative {α : Type*} [Add α] [MeasurableSpace α]
    (μ : Measure α) [h : μ.IsAddRightInvariant] :
    Measure.IsMulRightInvariant (G := Multiplicative α) μ := ⟨h.map_add_right_eq_self⟩

private noncomputable def mulRealVolume : Measure (Multiplicative ℝ) :=
  @MeasureSpace.volume ℝ Real.measureSpace

private instance instIsHaarMeasureMulRealVolume : mulRealVolume.IsHaarMeasure := by
  rw [mulRealVolume]; exact TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)

private instance instIsMulRightInvariantMulRealVolume : mulRealVolume.IsMulRightInvariant := by
  rw [mulRealVolume]; exact instIsMulRightInvariantMultiplicative (volume : Measure ℝ)

private instance instSFiniteMulRealVolume : SFinite mulRealVolume := by
  rw [mulRealVolume]; change SFinite (volume : Measure ℝ); infer_instance

/-- The discrete integer lattice subgroup `Multiplicative ℤ` inside `Multiplicative ℝ`. -/
def intMulSubgroup : Subgroup (Multiplicative ℝ) :=
  Subgroup.closure {Multiplicative.ofAdd (1 : ℝ)}

/-- Definitional unfolding of `QuotientGroup.intMulSubgroup`. -/
lemma intMulSubgroup_def : intMulSubgroup = Subgroup.closure {Multiplicative.ofAdd (1 : ℝ)} := by
  rw [intMulSubgroup]

/-- Membership in `QuotientGroup.intMulSubgroup` holds iff `g = Multiplicative.ofAdd (n : ℝ)`. -/
@[simp, grind =] lemma mem_intMulSubgroup_iff {g : Multiplicative ℝ} :
    g ∈ intMulSubgroup ↔ ∃ n : ℤ, g = Multiplicative.ofAdd (n : ℝ) := by
  rw [intMulSubgroup_def, Subgroup.mem_closure_singleton]
  exact exists_congr fun n ↦ by rw [← ofAdd_zsmul, zsmul_one, eq_comm]

/-- `QuotientGroup.intMulSubgroup` is countable. -/
instance instCountableIntMulSubgroup : Countable intMulSubgroup :=
  Function.Surjective.countable
    (f := fun n : ℤ ↦
      (⟨Multiplicative.ofAdd (n : ℝ), mem_intMulSubgroup_iff.mpr ⟨n, rfl⟩⟩ : intMulSubgroup))
    fun ⟨_, hg⟩ ↦ let ⟨n, hn⟩ := mem_intMulSubgroup_iff.mp hg; ⟨n, Subtype.ext hn.symm⟩

/-- The quotient `Multiplicative ℝ ⧸ intMulSubgroup` is nontrivial. -/
instance instNontrivialMulRealQuotient : Nontrivial (Multiplicative ℝ ⧸ intMulSubgroup) := by
  refine ⟨⟨((Multiplicative.ofAdd 0 : Multiplicative ℝ) : Multiplicative ℝ ⧸ intMulSubgroup),
    ((Multiplicative.ofAdd (1 / 2 : ℝ) : Multiplicative ℝ) : Multiplicative ℝ ⧸ intMulSubgroup),
    fun heq ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := mem_intMulSubgroup_iff.mp (QuotientGroup.eq.mp heq)
  have hval : (1 / 2 : ℝ) = (n : ℝ) := by simpa using congrArg Multiplicative.toAdd hn
  have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have h1 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma isFundamentalDomain_intMulSubgroup_Ioc :
    IsFundamentalDomain intMulSubgroup.op
      (Multiplicative.toAdd ⁻¹' Set.Ioc (0 : ℝ) (0 + 1)) mulRealVolume := by
  have hm : Measurable (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := measurable_id
  refine IsFundamentalDomain.mk' ((measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) _)).preimage
    hm).nullMeasurableSet fun x ↦ ?_
  have hex := existsUnique_add_zsmul_mem_Ioc zero_lt_one (Multiplicative.toAdd x) 0
  let f : ℤ → intMulSubgroup.op := fun n ↦
    intMulSubgroup.equivOp ⟨Multiplicative.ofAdd (n : ℝ), mem_intMulSubgroup_iff.mpr ⟨n, rfl⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun a b hab ↦ Int.cast_injective (α := ℝ) (Multiplicative.ofAdd.injective
      (congrArg Subtype.val (intMulSubgroup.equivOp.injective hab))),
     fun y ↦ let ⟨n, hn⟩ := mem_intMulSubgroup_iff.mp (intMulSubgroup.equivOp.symm y).property
       ⟨n, intMulSubgroup.equivOp.symm.injective
         ((Equiv.symm_apply_apply _ _).trans (Subtype.ext hn.symm))⟩⟩
  refine hf_bij.existsUnique_iff.mpr ?_; convert hex using 1; ext n
  change Multiplicative.toAdd (x * Multiplicative.ofAdd (n : ℝ)) ∈ Set.Ioc 0 (0 + 1) ↔
    Multiplicative.toAdd x + n • (1 : ℝ) ∈ Set.Ioc 0 (0 + 1)
  rw [toAdd_mul, toAdd_ofAdd, zsmul_one]

private lemma mulRealVolume_Ioc_eq_one :
    mulRealVolume (Multiplicative.toAdd ⁻¹' Set.Ioc (0 : ℝ) (0 + 1)) = 1 := by
  rw [mulRealVolume]; change (volume : Measure ℝ) (Set.Ioc 0 (0 + 1)) = 1
  rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one]

/-- Canonical covolume-`1` quotient probability measure on `Multiplicative ℝ ⧸ intMulSubgroup`. -/
noncomputable def mulRealUnitQuotientProb : Measure (Multiplicative ℝ ⧸ intMulSubgroup) :=
  quotientProbMeasure intMulSubgroup mulRealVolume (Multiplicative.toAdd ⁻¹' Set.Ioc 0 (0 + 1))

/-- Evaluation of `QuotientGroup.mulRealUnitQuotientProb` on a measurable set via `Set.Ioc 0 1`. -/
@[simp, grind =] lemma mulRealUnitQuotientProb_apply
    {A : Set (Multiplicative ℝ ⧸ intMulSubgroup)} (hA : MeasurableSet A) :
    mulRealUnitQuotientProb A = (volume : Measure ℝ)
      ((Multiplicative.ofAdd ⁻¹' (QuotientGroup.mk ⁻¹' A)) ∩ Set.Ioc 0 (0 + 1)) := by
  have h1 := mulRealVolume_Ioc_eq_one
  rw [mulRealUnitQuotientProb, quotientProbMeasure_apply_of_ne_zero_ne_top
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top) hA, h1, inv_one, one_mul]
  rfl

/-- `QuotientGroup.mulRealUnitQuotientProb` is a probability measure. -/
instance instIsProbabilityMeasureMulRealUnitQuotientProb :
    IsProbabilityMeasure mulRealUnitQuotientProb := by
  have h1 := mulRealVolume_Ioc_eq_one
  exact isProbabilityMeasure_quotientProbMeasure
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top)

/-- `QuotientGroup.mulRealUnitQuotientProb` is left `Multiplicative ℝ`-invariant. -/
instance instSMulInvariantMeasureMulRealUnitQuotientProb :
    SMulInvariantMeasure (Multiplicative ℝ) (Multiplicative ℝ ⧸ intMulSubgroup)
      mulRealUnitQuotientProb :=
  smulInvariantMeasure_quotientProbMeasure isFundamentalDomain_intMulSubgroup_Ioc

/-- Positive `[Nontrivial]` witness: `⊤` acts ergodically on `mulRealUnitQuotientProb`. -/
theorem ergodicSMul_top_mulRealUnitQuotientProb :
    ErgodicSMul (⊤ : Subgroup (Multiplicative ℝ))
      (Multiplicative ℝ ⧸ intMulSubgroup) mulRealUnitQuotientProb := by
  have : MeasurableMul₂ (Multiplicative ℝ) :=
    ⟨show Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 from measurable_add⟩
  have : MeasurableInv (Multiplicative ℝ) :=
    ⟨show Measurable fun x : ℝ ↦ -x from measurable_neg⟩
  have herg : ErgodicSMul (Multiplicative ℝ)
      (Multiplicative ℝ ⧸ intMulSubgroup) mulRealUnitQuotientProb :=
    ergodicSMul_quotientProbMeasure isFundamentalDomain_intMulSubgroup_Ioc
  exact ⟨fun {A} hA hinv ↦
    herg.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ hinv ⟨g, Subgroup.mem_top g⟩⟩

/-- Negative `[Nontrivial]` witness: `⊥` is not ergodic on `mulRealUnitQuotientProb`. -/
theorem not_ergodicSMul_bot_mulRealUnitQuotientProb :
    ¬ ErgodicSMul (⊥ : Subgroup (Multiplicative ℝ))
        (Multiplicative ℝ ⧸ intMulSubgroup) mulRealUnitQuotientProb := by
  intro _
  let U : Set (Multiplicative ℝ ⧸ intMulSubgroup) :=
    (@QuotientGroup.mk (Multiplicative ℝ) _ intMulSubgroup) ''
      (Multiplicative.toAdd ⁻¹' Set.Ioo (0 : ℝ) (1 / 2))
  have hU_open : IsOpen U :=
    QuotientGroup.isOpenMap_coe _ ((isOpen_Ioo (a := (0 : ℝ)) (b := 1 / 2)).preimage
      (continuous_id : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ)))
  have hU_meas : MeasurableSet U :=
    measurableSet_quotient.mpr (hU_open.preimage QuotientGroup.continuous_mk).measurableSet
  have hinv : ∀ h : (⊥ : Subgroup (Multiplicative ℝ)),
      (h • ·) ⁻¹' U =ᵐ[mulRealUnitQuotientProb] U := fun h ↦ by
    have hpre : (h • · : Multiplicative ℝ ⧸ intMulSubgroup → _) ⁻¹' U = U := by
      ext x; change (h.val • x ∈ U) ↔ x ∈ U; rw [Subgroup.mem_bot.mp h.property, one_smul]
    exact hpre.eventuallyEqSet
  have hpos : mulRealUnitQuotientProb U ≠ 0 := by
    rw [mulRealUnitQuotientProb_apply hU_meas]
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
        (Multiplicative.ofAdd ⁻¹' (QuotientGroup.mk ⁻¹' U)) ∩ Set.Ioc 0 (0 + 1) :=
      fun t ht ↦ ⟨⟨Multiplicative.ofAdd t, ht, rfl⟩, ⟨ht.1, by linarith [ht.2]⟩⟩
    have hlt : 0 < (volume : Measure ℝ) (Set.Ioo (0 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_gt (hlt.trans_le (measure_mono hsub))
  have hUc_pos : mulRealUnitQuotientProb Uᶜ ≠ 0 := by
    rw [mulRealUnitQuotientProb_apply hU_meas.compl]
    have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆
        (Multiplicative.ofAdd ⁻¹' (QuotientGroup.mk ⁻¹' Uᶜ)) ∩ Set.Ioc 0 (0 + 1) := by
      refine fun t ht ↦ ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      obtain ⟨n, hn⟩ := mem_intMulSubgroup_iff.mp (QuotientGroup.eq.mp hxy)
      have hval : -Multiplicative.toAdd y + t = (n : ℝ) := by
        simpa using congrArg Multiplicative.toAdd hn
      simp only [mem_preimage, mem_Ioo] at hy
      have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith [ht.1, hy.2, hval] : (0 : ℝ) < n)
      have h1_lt : n < (1 : ℤ) := by exact_mod_cast (by linarith [ht.2, hy.1, hval] : (n : ℝ) < 1)
      omega
    have hlt : 0 < (volume : Measure ℝ) (Set.Ioo (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_gt (hlt.trans_le (measure_mono hsub))
  rcases eventuallyEmptyOrUniv_iff'.mp
    (ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hU_meas hinv) with h0 | h1_univ
  · exact hpos (ae_eq_empty.mp h0)
  · exact hUc_pos (ae_eq_univ.mp h1_univ)
end MulRealWitness
end QuotientGroup

namespace MeasureTheory
/-- Non-vacuity and non-tautology witness for `MeasureTheory.meanZeroLp`. -/
theorem exists_nontrivial_mem_meanZeroLp_and_not (𝕜 : Type*) [RCLike 𝕜] :
    (∃ u : Lp 𝕜 2 QuotientGroup.mulRealUnitQuotientProb,
      u ≠ 0 ∧ u ∈ meanZeroLp 𝕜 QuotientGroup.mulRealUnitQuotientProb) ∧
    (∃ v : Lp 𝕜 2 QuotientGroup.mulRealUnitQuotientProb,
      v ∉ meanZeroLp 𝕜 QuotientGroup.mulRealUnitQuotientProb) := by
  let ν := QuotientGroup.mulRealUnitQuotientProb
  have hnot_erg := QuotientGroup.not_ergodicSMul_bot_mulRealUnitQuotientProb
  rw [ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot 𝕜 ν
    (⊥ : Subgroup (Multiplicative ℝ))] at hnot_erg
  obtain ⟨w, _, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_erg
  let oneX : Lp 𝕜 2 ν := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜)
  refine ⟨⟨(w : Lp 𝕜 2 ν), fun h0 ↦ hw_ne (Subtype.ext h0), w.property⟩, ⟨oneX, ?_⟩⟩
  rw [mem_meanZeroLp_iff]
  have hint : ∫ x, (oneX : _ → 𝕜) x ∂ν = 1 := by
    dsimp [oneX]; rw [integral_indicatorConstLp MeasurableSet.univ (measure_ne_top ν Set.univ)
      (1 : 𝕜), probReal_univ, one_smul]
  rw [hint]; exact one_ne_zero
end MeasureTheory
