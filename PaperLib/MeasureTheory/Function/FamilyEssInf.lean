module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Essential Infimum of Arbitrary Families of Measurable Functions

Given a measure space $(\Omega, \mathcal{F}, \mu)$ and an arbitrary (possibly uncountable) family
$\mathcal{U}$ of measurable functions, the pointwise infimum $\inf_{U \in \mathcal{U}} U(\omega)$
need not be measurable and need not agree almost everywhere with the measure-theoretic essential
infimum. Following Neveu (Proposition VI.1.1), Föllmer–Schied (Appendix A.5), and Karatzas–Shreve
(Appendix A), this module develops the extended-real and real-valued essential infimum of
arbitrary and indexed families on $s$-finite (and $\sigma$-finite) measure spaces, together with
sub-$\sigma$-algebra restrictions via `μ.trim` and measurable lower envelopes:

1. **Strictly positive integrable weights on $\sigma$-finite spaces**
   (`MeasureTheory.exists_pos_integrable_of_sigmaFinite`): existence of an everywhere positive,
   measurable, Bochner-integrable weight $w : \Omega \to (0, \infty)$ for every `[SigmaFinite μ]`.
2. **Extended-real essential infimum** (`MeasureTheory.IsFamilyEssInfEReal`,
   `MeasureTheory.familyEssInfEReal`): canonical existence and uniqueness almost everywhere for any
   nonempty family of $\mu$-a.e. measurable functions $\Omega \to \mathrm{EReal}$ on any
   `[SFinite μ]` measure space via measurable-union exhaustion, together with countable sequence
   attainment (`MeasureTheory.exists_seq_iInf_isFamilyEssInfEReal`,
   `MeasureTheory.exists_seq_iInf_ae_eq_familyEssInfEReal`), competitor maximality without
   measurability (`MeasureTheory.ae_le_familyEssInfEReal_of_ae_le`), absolute-continuity transport,
   and indexed-family convenience wrappers for `X : ι → Ω → EReal` (`Set.range X`).
3. **Real-valued essential infimum** (`MeasureTheory.IsFamilyEssInf`,
   `MeasureTheory.familyEssInf`): defined canonically via `(familyEssInfEReal ...).toReal`, proving
   unconditional measurability, existence and universal property under an a.e. measurable lower
   bound, uniqueness a.e., singleton/monotonicity/a.e.-congruence laws, countable running-minimum
   sequence attainment (`MeasureTheory.exists_seq_runningMin_tendsto_ae_familyEssInf`), and
   downward-directed antitone sequence attainment
   (`MeasureTheory.exists_antitone_seq_tendsto_ae_familyEssInf`).
4. **Sub-$\sigma$-algebra essential infimum and measurable lower envelopes**
   (`MeasureTheory.isFamilyEssInfEReal_trim`, `MeasureTheory.familyEssInf_trim_ae_le`,
   `MeasureTheory.ae_le_familyEssInf_trim`, `MeasureTheory.isFamilyEssInf_trim`,
   `MeasureTheory.exists_antitone_seq_tendsto_ae_familyEssInf_trim`,
   `MeasureTheory.exists_measurable_family_lowerEnvelope`,
   `MeasureTheory.exists_measurable_lowerEnvelope`): restriction along `μ.trim hm` for $m \le m_0$
   with `[SFinite (μ.trim hm)]` (automatic for finite measures) and the largest
   $m$-measurable lower envelope below an arbitrary function bounded below by an $m$-measurable
   function.
5. **Separation and sharpness witnesses on Lebesgue measure**: an uncountable point-drop family on
   $([0, 1], dx)$ with essential infimum $1$ a.e. but pointwise infimum $0$ everywhere, a
   non-directed pair $\{U_1, U_2\}$ witnessing sharpness of pairwise-min closure for sequence
   attainment, and a trivial-$\sigma$-algebra lower envelope separation on $([-1, 1], dx)$.

## Main declarations

* `MeasureTheory.exists_pos_integrable_of_sigmaFinite`.
* `MeasureTheory.IsFamilyEssInfEReal`, `MeasureTheory.isFamilyEssInfEReal_iff`,
  `MeasureTheory.IsFamilyEssInfEReal.aemeasurable`, `MeasureTheory.IsFamilyEssInfEReal.ae_le`,
  `MeasureTheory.IsFamilyEssInfEReal.le_ae`, `MeasureTheory.IsFamilyEssInfEReal.ae_eq`,
  `MeasureTheory.IsFamilyEssInfEReal.congr_ae`, `MeasureTheory.isFamilyEssInfEReal_empty_iff`,
  `MeasureTheory.exists_seq_iInf_isFamilyEssInfEReal`.
* `MeasureTheory.familyEssInfEReal`, `MeasureTheory.familyEssInfEReal_empty`,
  `MeasureTheory.measurable_familyEssInfEReal`,
  `MeasureTheory.isFamilyEssInfEReal_familyEssInfEReal`, `MeasureTheory.familyEssInfEReal_ae_le`,
  `MeasureTheory.ae_le_familyEssInfEReal`, `MeasureTheory.ae_le_familyEssInfEReal_of_ae_le`,
  `MeasureTheory.familyEssInfEReal_singleton`, `MeasureTheory.familyEssInfEReal_mono`,
  `MeasureTheory.familyEssInfEReal_congr_ae`,
  `MeasureTheory.exists_seq_iInf_ae_eq_familyEssInfEReal`,
  `MeasureTheory.familyEssInfEReal_ae_le_of_ac`,
  `MeasureTheory.familyEssInfEReal_le_familyEssInfEReal_of_ac`,
  `MeasureTheory.familyEssInfEReal_ae_eq_of_ac`,
  `MeasureTheory.familyEssInfEReal_range_of_isEmpty`,
  `MeasureTheory.isFamilyEssInfEReal_range`, `MeasureTheory.familyEssInfEReal_range_ae_le`,
  `MeasureTheory.ae_le_familyEssInfEReal_range`,
  `MeasureTheory.exists_countable_eq_familyEssInfEReal_range`,
  `MeasureTheory.familyEssInfEReal_range_ae_eq_iInf`,
  `MeasureTheory.familyEssInfEReal_range_mono`,
  `MeasureTheory.familyEssInfEReal_range_congr_ae`, `MeasureTheory.familyEssInfEReal_const`.
* `MeasureTheory.IsFamilyEssInf`, `MeasureTheory.isFamilyEssInf_iff`,
  `MeasureTheory.IsFamilyEssInf.aemeasurable`, `MeasureTheory.IsFamilyEssInf.ae_le`,
  `MeasureTheory.IsFamilyEssInf.le_ae`, `MeasureTheory.IsFamilyEssInf.ae_eq`,
  `MeasureTheory.IsFamilyEssInf.congr_ae`.
* `MeasureTheory.familyEssInf`, `MeasureTheory.familyEssInf_def`,
  `MeasureTheory.familyEssInf_empty`, `MeasureTheory.measurable_familyEssInf`,
  `MeasureTheory.familyEssInf_coe_ae_eq_familyEssInfEReal`,
  `MeasureTheory.isFamilyEssInf_familyEssInf`, `MeasureTheory.familyEssInf_ae_le`,
  `MeasureTheory.ae_le_familyEssInf`, `MeasureTheory.familyEssInf_singleton`,
  `MeasureTheory.familyEssInf_mono`, `MeasureTheory.familyEssInf_congr_ae`,
  `MeasureTheory.exists_seq_runningMin_tendsto_ae_familyEssInf`,
  `MeasureTheory.exists_antitone_seq_tendsto_ae_familyEssInf`.
* `MeasureTheory.ae_le_trim_of_aemeasurable_ereal`, `MeasureTheory.familyEssInfEReal_trim_ae_le`,
  `MeasureTheory.ae_le_familyEssInfEReal_trim`, `MeasureTheory.isFamilyEssInfEReal_trim`,
  `MeasureTheory.familyEssInfEReal_trim_range_ae_eq_iInf`,
  `MeasureTheory.ae_le_trim_of_aemeasurable`, `MeasureTheory.familyEssInf_trim_ae_le`,
  `MeasureTheory.ae_le_familyEssInf_trim`, `MeasureTheory.isFamilyEssInf_trim`,
  `MeasureTheory.exists_antitone_seq_tendsto_ae_familyEssInf_trim`,
  `MeasureTheory.exists_measurable_family_lowerEnvelope`,
  `MeasureTheory.exists_measurable_lowerEnvelope`.
* `MeasureTheory.pointDropFn`, `MeasureTheory.pointDropFn_apply`,
  `MeasureTheory.pointDropFamily`, `MeasureTheory.pointDropFamily_def`,
  `MeasureTheory.familyEssInf_pointDropFamily_ae_eq_one`,
  `MeasureTheory.sInf_pointDropFamily_eq_zero`,
  `MeasureTheory.not_familyEssInf_pointDropFamily_ae_eq_zero`,
  `MeasureTheory.leftHalfStep`, `MeasureTheory.leftHalfStep_apply`,
  `MeasureTheory.rightHalfStep`, `MeasureTheory.rightHalfStep_apply`,
  `MeasureTheory.familyEssInf_pair_halfStep_ae_eq_zero`,
  `MeasureTheory.not_exists_seq_halfStep_tendsto_ae_zero`,
  `MeasureTheory.measurable_bot_lowerEnvelope_step_ae_eq_zero`.

## References

* Paul Dommel, Alois Pichler, *Foundations of Multistage Stochastic Programming*,
  arXiv:2102.07464 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PosWeight

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On any $\sigma$-finite measure space, there exists a measurable, everywhere strictly positive,
Bochner-integrable real-valued weight `w : Ω → ℝ`. -/
theorem exists_pos_integrable_of_sigmaFinite (μ : Measure Ω) [SigmaFinite μ] :
    ∃ w : Ω → ℝ, (∀ ω, 0 < w ω) ∧ Measurable w ∧ Integrable w μ := by
  obtain ⟨g, hg_pos, hg_meas, hg_int⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  refine ⟨fun ω ↦ (g ω : ℝ), fun ω ↦ NNReal.coe_pos.mpr (hg_pos ω),
    hg_meas.coe_nnreal_real, ?_⟩
  refine ⟨hg_meas.coe_nnreal_real.aestronglyMeasurable, ?_⟩
  have h_eq : (∫⁻ ω, ‖(g ω : ℝ)‖ₑ ∂μ) = ∫⁻ ω, (g ω : ℝ≥0∞) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_of_nonneg (g ω).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [HasFiniteIntegral, h_eq]
  exact hg_int.trans ENNReal.one_lt_top

end PosWeight

/-! ### 1. Extended-Real Essential Infimum of a Family -/

section FamilyEssInfEReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Predicate stating that `Y : Ω → EReal` is a `μ`-essential infimum of a family
`𝒰 : Set (Ω → EReal)`: `Y` is `μ`-a.e. measurable, `Y ≤ᵐ[μ] U` for every `U ∈ 𝒰`, and every
`μ`-a.e. measurable function `Z` satisfying `Z ≤ᵐ[μ] U` for all `U ∈ 𝒰` also satisfies
`Z ≤ᵐ[μ] Y`. -/
@[expose]
def IsFamilyEssInfEReal (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) (Y : Ω → EReal) : Prop :=
  AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, Y ≤ᵐ[μ] U) ∧
    ∀ Z : Ω → EReal, AEMeasurable Z μ → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) → Z ≤ᵐ[μ] Y

/-- Unfolding equivalence for `MeasureTheory.IsFamilyEssInfEReal`. -/
theorem isFamilyEssInfEReal_iff (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) (Y : Ω → EReal) :
    IsFamilyEssInfEReal μ 𝒰 Y ↔
      AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, Y ≤ᵐ[μ] U) ∧
        ∀ Z : Ω → EReal, AEMeasurable Z μ → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) → Z ≤ᵐ[μ] Y :=
  Iff.rfl

/-- An essential infimum `Y` of `𝒰` is `μ`-a.e. measurable. -/
theorem IsFamilyEssInfEReal.aemeasurable {𝒰 : Set (Ω → EReal)} {Y : Ω → EReal}
    (hY : IsFamilyEssInfEReal μ 𝒰 Y) : AEMeasurable Y μ :=
  hY.1

/-- An essential infimum `Y` of `𝒰` satisfies `Y ≤ᵐ[μ] U` for every `U ∈ 𝒰`. -/
theorem IsFamilyEssInfEReal.ae_le {𝒰 : Set (Ω → EReal)} {Y : Ω → EReal}
    (hY : IsFamilyEssInfEReal μ 𝒰 Y) {U : Ω → EReal} (hU : U ∈ 𝒰) : Y ≤ᵐ[μ] U :=
  hY.2.1 U hU

/-- Any `μ`-a.e. measurable function `Z` lying `μ`-a.e. below every `U ∈ 𝒰` lies `μ`-a.e.
below `Y`. -/
theorem IsFamilyEssInfEReal.le_ae {𝒰 : Set (Ω → EReal)} {Y : Ω → EReal}
    (hY : IsFamilyEssInfEReal μ 𝒰 Y) {Z : Ω → EReal} (hZ : AEMeasurable Z μ)
    (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) : Z ≤ᵐ[μ] Y :=
  hY.2.2 Z hZ hZU

/-- Any two `μ`-essential infima of the same extended-real family agree `μ`-almost everywhere. -/
theorem IsFamilyEssInfEReal.ae_eq {𝒰 : Set (Ω → EReal)} {Y₁ Y₂ : Ω → EReal}
    (h₁ : IsFamilyEssInfEReal μ 𝒰 Y₁) (h₂ : IsFamilyEssInfEReal μ 𝒰 Y₂) : Y₁ =ᵐ[μ] Y₂ :=
  (h₂.le_ae h₁.aemeasurable h₁.2.1).antisymm (h₁.le_ae h₂.aemeasurable h₂.2.1)

/-- `IsFamilyEssInfEReal` is invariant under `μ`-a.e. equality. -/
theorem IsFamilyEssInfEReal.congr_ae {𝒰 : Set (Ω → EReal)} {Y₁ Y₂ : Ω → EReal}
    (h₁ : IsFamilyEssInfEReal μ 𝒰 Y₁) (h₁₂ : Y₁ =ᵐ[μ] Y₂) :
    IsFamilyEssInfEReal μ 𝒰 Y₂ :=
  ⟨h₁.aemeasurable.congr h₁₂, fun _ hU ↦ h₁₂.symm.le.trans (h₁.ae_le hU),
    fun _ hZ hZU ↦ (h₁.le_ae hZ hZU).trans h₁₂.le⟩

/-- Characterization of `IsFamilyEssInfEReal` on the empty family: `Y` is the essential infimum of
`∅` if and only if `Y =ᵐ[μ] ⊤`. -/
@[simp]
theorem isFamilyEssInfEReal_empty_iff (μ : Measure Ω) (Y : Ω → EReal) :
    IsFamilyEssInfEReal μ ∅ Y ↔ Y =ᵐ[μ] fun _ ↦ ⊤ := by
  constructor
  · intro hY
    refine EventuallyLE.antisymm (ae_of_all _ fun _ ↦ le_top) ?_
    exact hY.le_ae aemeasurable_const fun _ h ↦ False.elim h
  · intro hY
    refine ⟨aemeasurable_const.congr hY.symm, fun _ h ↦ False.elim h,
      fun _ _ _ ↦ EventuallyLE.trans (ae_of_all _ fun _ ↦ le_top) hY.symm.le⟩

/-- **Existence and countable-infimum attainment for extended-real essential infima**
(Neveu, Proposition VI.1.1; Föllmer–Schied, Appendix A.5; Karatzas–Shreve, Appendix A): on any
$s$-finite measure space `(Ω, μ)`, every nonempty family `𝒰 : Set (Ω → EReal)` of `μ`-a.e.
measurable functions admits a sequence `u : ℕ → Ω → EReal` with `∀ n, u n ∈ 𝒰` whose measurable
countable infimum `fun ω ↦ ⨅ n, (h𝒰_meas (u n) (hu n)).mk (u n) ω` is `Measurable` and satisfies
`IsFamilyEssInfEReal μ 𝒰`. -/
theorem exists_seq_iInf_isFamilyEssInfEReal (μ : Measure Ω) [SFinite μ]
    {𝒰 : Set (Ω → EReal)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    ∃ (u : ℕ → Ω → EReal) (hu : ∀ n, u n ∈ 𝒰),
      Measurable (fun ω ↦ ⨅ n, (h𝒰_meas (u n) (hu n)).mk (u n) ω) ∧
      IsFamilyEssInfEReal μ 𝒰 (fun ω ↦ ⨅ n, (h𝒰_meas (u n) (hu n)).mk (u n) ω) := by
  classical
  have hrat (q : ℚ) : ∃ K : Set 𝒰, K.Countable ∧ ∀ U : 𝒰,
      {ω : Ω | (h𝒰_meas U.val U.property).mk U.val ω < ((q : ℝ) : EReal)} ≤ᵐ[μ]
        ⋃ V ∈ K, {ω : Ω | (h𝒰_meas V.val V.property).mk V.val ω < ((q : ℝ) : EReal)} := by
    let C : Set (Set Ω) :=
      range fun U : 𝒰 ↦ {ω : Ω | (h𝒰_meas U.val U.property).mk U.val ω < ((q : ℝ) : EReal)}
    have hC : ∀ s ∈ C, MeasurableSet s := by
      rintro _ ⟨U, rfl⟩
      exact measurableSet_lt (h𝒰_meas U.val U.property).measurable_mk measurable_const
    obtain ⟨D, hDC, hD_count, hD_ae⟩ := Measure.exists_ae_subset_biUnion_countable μ hC
    choose idx hidx using fun s : D ↦ hDC s.property
    have : Countable D := hD_count.to_subtype
    refine ⟨range idx, countable_range idx, fun U ↦ ?_⟩
    have hEq : (⋃ V ∈ range idx,
        {ω : Ω | (h𝒰_meas V.val V.property).mk V.val ω < ((q : ℝ) : EReal)}) = ⋃₀ D := by
      ext ω
      simp only [mem_iUnion, mem_range, mem_sUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨s, rfl⟩, hω⟩
        have hs_eq : {ω' : Ω | (h𝒰_meas (idx s).val (idx s).property).mk (idx s).val ω' <
            ((q : ℝ) : EReal)} = s.val := hidx s
        exact ⟨s.val, s.property, hs_eq ▸ hω⟩
      · rintro ⟨s, hs, hω⟩
        have hs_eq : {ω' : Ω | (h𝒰_meas (idx ⟨s, hs⟩).val (idx ⟨s, hs⟩).property).mk
            (idx ⟨s, hs⟩).val ω' < ((q : ℝ) : EReal)} = s := hidx ⟨s, hs⟩
        exact ⟨idx ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, hs_eq.symm ▸ hω⟩
    rw [hEq]
    exact hD_ae _ (mem_range_self U)
  choose K hK_count hK_ae using hrat
  obtain ⟨U₀, hU₀⟩ := h𝒰_ne
  let J : Set 𝒰 := insert ⟨U₀, hU₀⟩ (⋃ q : ℚ, K q)
  have hJ_count : J.Countable := (countable_iUnion hK_count).insert _
  have hJ_ne : J.Nonempty := insert_nonempty _ _
  obtain ⟨v, hv_range⟩ := hJ_count.exists_eq_range hJ_ne
  let u : ℕ → Ω → EReal := fun n ↦ (v n).val
  have hu : ∀ n, u n ∈ 𝒰 := fun n ↦ (v n).property
  let Y : Ω → EReal := fun ω ↦ ⨅ n, (h𝒰_meas (u n) (hu n)).mk (u n) ω
  have hY_meas : Measurable Y :=
    Measurable.iInf fun n ↦ (h𝒰_meas (u n) (hu n)).measurable_mk
  refine ⟨u, hu, hY_meas, hY_meas.aemeasurable, fun U hU ↦ ?_, fun Z _ hZU ↦ ?_⟩
  · have hY_mk : Y ≤ᵐ[μ] (h𝒰_meas U hU).mk U := by
      filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hK_ae q ⟨U, hU⟩] with ω hω
      by_contra! hlt
      obtain ⟨q, hq_low, hq_high⟩ := EReal.exists_rat_btwn_of_lt hlt
      obtain ⟨V, hVK, hVq⟩ := mem_iUnion₂.mp (hω q hq_low)
      have hVJ : V ∈ J := subset_insert _ _ (mem_iUnion.mpr ⟨q, hVK⟩)
      rw [hv_range] at hVJ
      obtain ⟨n, rfl⟩ := hVJ
      exact not_lt_of_ge (iInf_le (fun k ↦ (h𝒰_meas (u k) (hu k)).mk (u k) ω) n)
        (lt_trans hVq hq_high)
    exact hY_mk.trans (h𝒰_meas U hU).ae_eq_mk.symm.le
  · have hZ_mk : ∀ n, Z ≤ᵐ[μ] (h𝒰_meas (u n) (hu n)).mk (u n) := fun n ↦
      (hZU (u n) (hu n)).trans (h𝒰_meas (u n) (hu n)).ae_eq_mk.le
    filter_upwards [ae_all_iff.mpr hZ_mk] with ω hω
    exact le_iInf hω

/-- Canonical extended-real essential infimum `familyEssInfEReal μ 𝒰` of a family
`𝒰 : Set (Ω → EReal)` on `(Ω, μ)`. When `μ` is $s$-finite, `𝒰` is nonempty, and every
`U ∈ 𝒰` is `μ`-a.e. measurable, it selects the measurable countable-infimum witness from
`MeasureTheory.exists_seq_iInf_isFamilyEssInfEReal`; otherwise it defaults to `⊤`. -/
noncomputable def familyEssInfEReal (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) : Ω → EReal := by
  classical
  exact if h : SFinite μ ∧ 𝒰.Nonempty ∧ ∀ U ∈ 𝒰, AEMeasurable U μ then
    have := h.1
    let ex := exists_seq_iInf_isFamilyEssInfEReal μ h.2.1 h.2.2
    let u := ex.choose
    let hu := ex.choose_spec.choose
    fun ω ↦ ⨅ n, (h.2.2 (u n) (hu n)).mk (u n) ω
  else fun _ ↦ ⊤

/-- The canonical extended-real essential infimum of the empty family is identically `⊤`. -/
@[simp]
theorem familyEssInfEReal_empty (μ : Measure Ω) :
    familyEssInfEReal μ ∅ = fun _ ↦ ⊤ := by
  classical
  simp [familyEssInfEReal]

/-- `MeasureTheory.familyEssInfEReal μ 𝒰` is always genuinely `Measurable` (not merely a.e.
measurable). -/
@[fun_prop]
theorem measurable_familyEssInfEReal (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) :
    Measurable (familyEssInfEReal μ 𝒰) := by
  classical
  dsimp only [familyEssInfEReal]
  split_ifs with h
  · have := h.1
    exact (exists_seq_iInf_isFamilyEssInfEReal μ h.2.1 h.2.2).choose_spec.choose_spec.1
  · exact measurable_const

/-- On any $s$-finite measure space, `MeasureTheory.familyEssInfEReal μ 𝒰` satisfies
`IsFamilyEssInfEReal μ 𝒰` for every nonempty family of `μ`-a.e. measurable extended-real
functions. -/
theorem isFamilyEssInfEReal_familyEssInfEReal [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    IsFamilyEssInfEReal μ 𝒰 (familyEssInfEReal μ 𝒰) := by
  classical
  have h : SFinite μ ∧ 𝒰.Nonempty ∧ ∀ U ∈ 𝒰, AEMeasurable U μ :=
    ⟨inferInstance, h𝒰_ne, h𝒰_meas⟩
  dsimp only [familyEssInfEReal]
  rw [dite_eq_left h]
  exact (exists_seq_iInf_isFamilyEssInfEReal μ h.2.1 h.2.2).choose_spec.choose_spec.2

/-- Lower-bound property: `familyEssInfEReal μ 𝒰 ≤ᵐ[μ] U` for every `U ∈ 𝒰`. -/
theorem familyEssInfEReal_ae_le [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) {U : Ω → EReal} (hU : U ∈ 𝒰) :
    familyEssInfEReal μ 𝒰 ≤ᵐ[μ] U :=
  (isFamilyEssInfEReal_familyEssInfEReal ⟨U, hU⟩ h𝒰_meas).ae_le hU

/-- Greatest-lower-bound property: any `μ`-a.e. measurable `Z` lying `μ`-a.e. below every
`U ∈ 𝒰` satisfies `Z ≤ᵐ[μ] familyEssInfEReal μ 𝒰`. -/
theorem ae_le_familyEssInfEReal [SFinite μ] {𝒰 : Set (Ω → EReal)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) {Z : Ω → EReal} (hZ : AEMeasurable Z μ)
    (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) :
    Z ≤ᵐ[μ] familyEssInfEReal μ 𝒰 :=
  (isFamilyEssInfEReal_familyEssInfEReal h𝒰_ne h𝒰_meas).le_ae hZ hZU

/-- Singleton law for `MeasureTheory.familyEssInfEReal`: `familyEssInfEReal μ {U} =ᵐ[μ] U`. -/
theorem familyEssInfEReal_singleton [SFinite μ] {U : Ω → EReal} (hU : AEMeasurable U μ) :
    familyEssInfEReal μ {U} =ᵐ[μ] U :=
  (isFamilyEssInfEReal_familyEssInfEReal (singleton_nonempty U)
    (fun _ hV ↦ hV ▸ hU)).ae_eq ⟨hU, fun _ hV ↦ hV ▸ ae_of_all _ fun _ ↦ le_rfl,
      fun _ _ hZU ↦ hZU U (mem_singleton U)⟩

/-- Antitonicity of `MeasureTheory.familyEssInfEReal` with respect to family inclusion: if
`𝒰₁ ⊆ 𝒰₂`, then `familyEssInfEReal μ 𝒰₂ ≤ᵐ[μ] familyEssInfEReal μ 𝒰₁`. -/
theorem familyEssInfEReal_mono [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → EReal)}
    (h𝒰₁_ne : 𝒰₁.Nonempty) (h𝒰₂_meas : ∀ U ∈ 𝒰₂, AEMeasurable U μ) (hsub : 𝒰₁ ⊆ 𝒰₂) :
    familyEssInfEReal μ 𝒰₂ ≤ᵐ[μ] familyEssInfEReal μ 𝒰₁ := by
  have h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ := fun U hU ↦ h𝒰₂_meas U (hsub hU)
  exact ae_le_familyEssInfEReal h𝒰₁_ne h𝒰₁_meas
    (measurable_familyEssInfEReal μ 𝒰₂).aemeasurable
    fun U hU ↦ familyEssInfEReal_ae_le h𝒰₂_meas (hsub hU)

/-- Almost-everywhere congruence of `MeasureTheory.familyEssInfEReal` for two families whose
members match up to `μ`-a.e. equality. -/
theorem familyEssInfEReal_congr_ae [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → EReal)}
    (h𝒰₁_ne : 𝒰₁.Nonempty) (h𝒰₂_ne : 𝒰₂.Nonempty)
    (h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ) (h𝒰₂_meas : ∀ V ∈ 𝒰₂, AEMeasurable V μ)
    (h₁₂ : ∀ U ∈ 𝒰₁, ∃ V ∈ 𝒰₂, U =ᵐ[μ] V) (h₂₁ : ∀ V ∈ 𝒰₂, ∃ U ∈ 𝒰₁, V =ᵐ[μ] U) :
    familyEssInfEReal μ 𝒰₁ =ᵐ[μ] familyEssInfEReal μ 𝒰₂ := by
  refine EventuallyLE.antisymm ?_ ?_
  · refine ae_le_familyEssInfEReal h𝒰₂_ne h𝒰₂_meas
      (measurable_familyEssInfEReal μ 𝒰₁).aemeasurable fun V hV ↦ ?_
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact (familyEssInfEReal_ae_le h𝒰₁_meas hU).trans hVU.symm.le
  · refine ae_le_familyEssInfEReal h𝒰₁_ne h𝒰₁_meas
      (measurable_familyEssInfEReal μ 𝒰₂).aemeasurable fun U hU ↦ ?_
    obtain ⟨V, hV, hUV⟩ := h₁₂ U hU
    exact (familyEssInfEReal_ae_le h𝒰₂_meas hV).trans hUV.symm.le

/-- Countable-infimum and running-minimum attainment for `MeasureTheory.familyEssInfEReal`: there
exists a sequence `u : ℕ → Ω → EReal` in `𝒰` such that `familyEssInfEReal μ 𝒰 =ᵐ[μ] ⨅ n, u n`
and the pointwise running minima converge `μ`-almost everywhere to `familyEssInfEReal μ 𝒰`. -/
theorem exists_seq_iInf_ae_eq_familyEssInfEReal [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    ∃ u : ℕ → Ω → EReal, (∀ n, u n ∈ 𝒰) ∧
      (familyEssInfEReal μ 𝒰 =ᵐ[μ] fun ω ↦ ⨅ n, u n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Finset.range (n + 1)).inf'
        Finset.nonempty_range_add_one (fun j ↦ u j ω)) atTop
        (𝓝 (familyEssInfEReal μ 𝒰 ω)) := by
  obtain ⟨u, hu, _, hY_spec⟩ := exists_seq_iInf_isFamilyEssInfEReal μ h𝒰_ne h𝒰_meas
  have hY_ae_iInf : (fun ω ↦ ⨅ n, (h𝒰_meas (u n) (hu n)).mk (u n) ω) =ᵐ[μ]
      fun ω ↦ ⨅ n, u n ω := by
    filter_upwards [ae_all_iff.mpr fun n ↦ (h𝒰_meas (u n) (hu n)).ae_eq_mk] with ω hω
    exact iInf_congr fun n ↦ (hω n).symm
  have h_eq : familyEssInfEReal μ 𝒰 =ᵐ[μ] fun ω ↦ ⨅ n, u n ω :=
    ((isFamilyEssInfEReal_familyEssInfEReal h𝒰_ne h𝒰_meas).ae_eq hY_spec).trans hY_ae_iInf
  refine ⟨u, hu, h_eq, ?_⟩
  filter_upwards [h_eq] with ω hω
  rw [hω]
  let r : ℕ → EReal := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (u · ω)
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ by
    refine Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  have hr_iInf : (⨅ n, r n) = ⨅ j, u j ω := by
    refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun n ↦ ?_)
    · exact iInf_le_of_le j (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self j)))
    · exact Finset.le_inf' Finset.nonempty_range_add_one _ fun j _ ↦ iInf_le (u · ω) j
  simpa only [hr_iInf] using tendsto_atTop_iInf hr_anti

/-- Competitor maximality without assuming measurability of `Z`: any function `Z : Ω → EReal`
lying `μ`-a.e. below every `U ∈ 𝒰` satisfies `Z ≤ᵐ[μ] familyEssInfEReal μ 𝒰` (including
`𝒰 = ∅`). -/
theorem ae_le_familyEssInfEReal_of_ae_le [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) {Z : Ω → EReal} (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) :
    Z ≤ᵐ[μ] familyEssInfEReal μ 𝒰 := by
  rcases 𝒰.eq_empty_or_nonempty with rfl | h𝒰_ne
  · rw [familyEssInfEReal_empty]
    exact ae_of_all _ fun _ ↦ le_top
  · obtain ⟨u, hu, h_eq, _⟩ := exists_seq_iInf_ae_eq_familyEssInfEReal h𝒰_ne h𝒰_meas
    filter_upwards [ae_all_iff.mpr fun n ↦ hZU (u n) (hu n), h_eq] with ω hω hω_eq
    rw [hω_eq]
    exact le_iInf hω

/-- Absolute-continuity transport: if `ν ≪ μ`, then `familyEssInfEReal μ 𝒰 ≤ᵐ[ν] U` for every
`U ∈ 𝒰`. -/
theorem familyEssInfEReal_ae_le_of_ac [SFinite μ] {ν : Measure Ω} (hν : ν ≪ μ)
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    {U : Ω → EReal} (hU : U ∈ 𝒰) :
    familyEssInfEReal μ 𝒰 ≤ᵐ[ν] U :=
  hν.ae_le (familyEssInfEReal_ae_le h𝒰_meas hU)

/-- Passing to an absolutely continuous measure `ν ≪ μ` can only increase `familyEssInfEReal`
`ν`-almost everywhere. -/
theorem familyEssInfEReal_le_familyEssInfEReal_of_ac [SFinite μ] {ν : Measure Ω} [SFinite ν]
    (hν : ν ≪ μ) {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    familyEssInfEReal μ 𝒰 ≤ᵐ[ν] familyEssInfEReal ν 𝒰 :=
  ae_le_familyEssInfEReal_of_ae_le (fun U hU ↦ (h𝒰_meas U hU).mono_ac hν)
    fun _ hU ↦ familyEssInfEReal_ae_le_of_ac hν h𝒰_meas hU

/-- Mutually absolutely continuous $s$-finite measures yield `μ`-almost-everywhere equal
extended-real essential infima. -/
theorem familyEssInfEReal_ae_eq_of_ac [SFinite μ] {ν : Measure Ω} [SFinite ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    familyEssInfEReal μ 𝒰 =ᵐ[μ] familyEssInfEReal ν 𝒰 :=
  EventuallyLE.antisymm
    (hμν.ae_le (familyEssInfEReal_le_familyEssInfEReal_of_ac hνμ h𝒰_meas))
    (familyEssInfEReal_le_familyEssInfEReal_of_ac hμν
      fun U hU ↦ (h𝒰_meas U hU).mono_ac hνμ)

/-! #### Indexed-family convenience wrappers (`ι → Ω → EReal`) -/

/-- On an empty index sort, `familyEssInfEReal μ (range X)` is identically `⊤`. -/
@[simp]
theorem familyEssInfEReal_range_of_isEmpty (μ : Measure Ω) {ι : Sort*} [IsEmpty ι]
    (X : ι → Ω → EReal) :
    familyEssInfEReal μ (range X) = fun _ ↦ ⊤ := by
  rw [range_eq_empty, familyEssInfEReal_empty]

/-- On an $s$-finite measure space, `familyEssInfEReal μ (range X)` satisfies
`IsFamilyEssInfEReal μ (range X)` for any indexed family `X : ι → Ω → EReal` of `μ`-a.e.
measurable functions (including empty `ι`). -/
theorem isFamilyEssInfEReal_range [SFinite μ] {ι : Sort*} {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    IsFamilyEssInfEReal μ (range X) (familyEssInfEReal μ (range X)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [range_eq_empty, isFamilyEssInfEReal_empty_iff, familyEssInfEReal_empty]
  · refine isFamilyEssInfEReal_familyEssInfEReal (range_nonempty X) ?_
    rintro _ ⟨i, rfl⟩
    exact hX i

/-- Lower-bound property for an indexed family: `familyEssInfEReal μ (range X) ≤ᵐ[μ] X i`. -/
theorem familyEssInfEReal_range_ae_le [SFinite μ] {ι : Sort*} {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) (i : ι) :
    familyEssInfEReal μ (range X) ≤ᵐ[μ] X i :=
  familyEssInfEReal_ae_le (by rintro _ ⟨j, rfl⟩; exact hX j) (mem_range_self i)

/-- Greatest-lower-bound property for an indexed family without requiring measurability of `Z`:
if `Z ≤ᵐ[μ] X i` for all `i`, then `Z ≤ᵐ[μ] familyEssInfEReal μ (range X)`. -/
theorem ae_le_familyEssInfEReal_range [SFinite μ] {ι : Sort*} {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) {Z : Ω → EReal} (hZX : ∀ i, Z ≤ᵐ[μ] X i) :
    Z ≤ᵐ[μ] familyEssInfEReal μ (range X) :=
  ae_le_familyEssInfEReal_of_ae_le (by rintro _ ⟨j, rfl⟩; exact hX j)
    (by rintro _ ⟨i, rfl⟩; exact hZX i)

/-- Countable subfamily extraction for an indexed family `X : ι → Ω → EReal`: there exists a
countable `J : Set ι` (nonempty whenever `ι` is nonempty) with
`familyEssInfEReal μ (range X) =ᵐ[μ] fun ω ↦ ⨅ i ∈ J, X i ω`. -/
theorem exists_countable_eq_familyEssInfEReal_range [SFinite μ] {ι : Type*}
    {X : ι → Ω → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      familyEssInfEReal μ (range X) =ᵐ[μ] fun ω ↦ ⨅ i ∈ J, X i ω := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨∅, countable_empty, fun h ↦ absurd h (not_nonempty_iff.mpr hι), ?_⟩
    rw [familyEssInfEReal_range_of_isEmpty]
    exact ae_of_all _ fun ω ↦ by simp
  · obtain ⟨u, hu, h_eq, _⟩ := exists_seq_iInf_ae_eq_familyEssInfEReal (μ := μ)
      (range_nonempty X) (by rintro _ ⟨i, rfl⟩; exact hX i)
    choose idx hidx using hu
    refine ⟨range idx, countable_range idx, fun _ ↦ range_nonempty idx, ?_⟩
    filter_upwards [h_eq] with ω hω
    rw [hω]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun i hi ↦ ?_
      obtain ⟨n, rfl⟩ := hi
      exact (iInf_le (fun k ↦ u k ω) n).trans_eq (congrFun (hidx n) ω).symm
    · refine le_iInf fun n ↦ ?_
      rw [← hidx n]
      exact biInf_le (fun i ↦ X i ω) (mem_range_self n)

/-- Over a countable index sort, `familyEssInfEReal μ (range X)` agrees `μ`-almost everywhere
with the pointwise infimum `fun ω ↦ ⨅ i, X i ω`. -/
theorem familyEssInfEReal_range_ae_eq_iInf [SFinite μ] {ι : Sort*} [Countable ι]
    {X : ι → Ω → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    familyEssInfEReal μ (range X) =ᵐ[μ] fun ω ↦ ⨅ i, X i ω := by
  have hle : familyEssInfEReal μ (range X) ≤ᵐ[μ] fun ω ↦ ⨅ i, X i ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ familyEssInfEReal_range_ae_le hX i] with ω hω
    exact le_iInf hω
  exact hle.antisymm (ae_le_familyEssInfEReal_range hX fun i ↦
    ae_of_all μ fun ω ↦ iInf_le (fun j ↦ X j ω) i)

/-- Monotonicity of `familyEssInfEReal μ (range ·)` under indexwise `μ`-a.e. dominance. -/
theorem familyEssInfEReal_range_mono [SFinite μ] {ι : Sort*} {X Y : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    familyEssInfEReal μ (range X) ≤ᵐ[μ] familyEssInfEReal μ (range Y) :=
  ae_le_familyEssInfEReal_range hY fun i ↦ (familyEssInfEReal_range_ae_le hX i).trans (hXY i)

/-- Congruence of `familyEssInfEReal μ (range ·)` under indexwise `μ`-a.e. equality. -/
theorem familyEssInfEReal_range_congr_ae [SFinite μ] {ι : Sort*} {X Y : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    familyEssInfEReal μ (range X) =ᵐ[μ] familyEssInfEReal μ (range Y) :=
  (familyEssInfEReal_range_mono hX hY fun i ↦ (hXY i).le).antisymm
    (familyEssInfEReal_range_mono hY hX fun i ↦ (hXY i).symm.le)

/-- Over a nonempty index sort, `familyEssInfEReal` of a constant `μ`-a.e. measurable family `f`
agrees with `f` `μ`-almost everywhere. -/
theorem familyEssInfEReal_const [SFinite μ] {ι : Sort*} [Nonempty ι] {f : Ω → EReal}
    (hf : AEMeasurable f μ) :
    familyEssInfEReal μ (range fun _ : ι ↦ f) =ᵐ[μ] f :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  (familyEssInfEReal_range_ae_le (fun _ ↦ hf) i₀).antisymm
    (ae_le_familyEssInfEReal_range (fun _ ↦ hf) fun _ ↦ EventuallyLE.rfl)

end FamilyEssInfEReal

/-! ### 2. Real-Valued Essential Infimum of a Family -/

section FamilyEssInf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Predicate stating that `Y : Ω → ℝ` is a `μ`-essential infimum of a family `𝒰 : Set (Ω → ℝ)`:
`Y` is `μ`-a.e. measurable, `Y ≤ᵐ[μ] U` for every `U ∈ 𝒰`, and every `μ`-a.e. measurable function
`Z : Ω → ℝ` satisfying `Z ≤ᵐ[μ] U` for all `U ∈ 𝒰` also satisfies `Z ≤ᵐ[μ] Y`. -/
@[expose]
def IsFamilyEssInf (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (Y : Ω → ℝ) : Prop :=
  AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, Y ≤ᵐ[μ] U) ∧
    ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) → Z ≤ᵐ[μ] Y

/-- Unfolding equivalence for `MeasureTheory.IsFamilyEssInf`. -/
theorem isFamilyEssInf_iff (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (Y : Ω → ℝ) :
    IsFamilyEssInf μ 𝒰 Y ↔
      AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, Y ≤ᵐ[μ] U) ∧
        ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) → Z ≤ᵐ[μ] Y :=
  Iff.rfl

/-- An essential infimum `Y` of `𝒰` is `μ`-a.e. measurable. -/
theorem IsFamilyEssInf.aemeasurable {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ}
    (hY : IsFamilyEssInf μ 𝒰 Y) : AEMeasurable Y μ :=
  hY.1

/-- An essential infimum `Y` of `𝒰` satisfies `Y ≤ᵐ[μ] U` for every `U ∈ 𝒰`. -/
theorem IsFamilyEssInf.ae_le {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ}
    (hY : IsFamilyEssInf μ 𝒰 Y) {U : Ω → ℝ} (hU : U ∈ 𝒰) : Y ≤ᵐ[μ] U :=
  hY.2.1 U hU

/-- Any `μ`-a.e. measurable function `Z : Ω → ℝ` lying `μ`-a.e. below every `U ∈ 𝒰` lies `μ`-a.e.
below `Y`. -/
theorem IsFamilyEssInf.le_ae {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ}
    (hY : IsFamilyEssInf μ 𝒰 Y) {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) : Z ≤ᵐ[μ] Y :=
  hY.2.2 Z hZ hZU

/-- Any two `μ`-essential infima of the same real-valued family agree `μ`-almost everywhere. -/
theorem IsFamilyEssInf.ae_eq {𝒰 : Set (Ω → ℝ)} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsFamilyEssInf μ 𝒰 Y₁) (h₂ : IsFamilyEssInf μ 𝒰 Y₂) : Y₁ =ᵐ[μ] Y₂ :=
  (h₂.le_ae h₁.aemeasurable h₁.2.1).antisymm (h₁.le_ae h₂.aemeasurable h₂.2.1)

/-- `IsFamilyEssInf` is invariant under `μ`-a.e. equality. -/
theorem IsFamilyEssInf.congr_ae {𝒰 : Set (Ω → ℝ)} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsFamilyEssInf μ 𝒰 Y₁) (h₁₂ : Y₁ =ᵐ[μ] Y₂) :
    IsFamilyEssInf μ 𝒰 Y₂ :=
  ⟨h₁.aemeasurable.congr h₁₂, fun _ hU ↦ h₁₂.symm.le.trans (h₁.ae_le hU),
    fun _ hZ hZU ↦ (h₁.le_ae hZ hZU).trans h₁₂.le⟩

/-- Canonical real-valued essential infimum of `𝒰 : Set (Ω → ℝ)` on `(Ω, μ)`, defined as the
`EReal.toReal` projection of `MeasureTheory.familyEssInfEReal` applied to the coerced family. -/
@[expose]
noncomputable def familyEssInf (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (ω : Ω) : ℝ :=
  (familyEssInfEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) ω).toReal

/-- Definitional unfolding of `MeasureTheory.familyEssInf`. -/
theorem familyEssInf_def (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) :
    familyEssInf μ 𝒰 = fun ω ↦ (familyEssInfEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) ω).toReal :=
  rfl

/-- The canonical real-valued essential infimum of the empty family is identically `0`. -/
@[simp]
theorem familyEssInf_empty (μ : Measure Ω) : familyEssInf μ ∅ = 0 := by
  ext ω
  simp [familyEssInf]

/-- `MeasureTheory.familyEssInf μ 𝒰` is always genuinely `Measurable`. -/
@[fun_prop]
theorem measurable_familyEssInf (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) :
    Measurable (familyEssInf μ 𝒰) := by
  rw [familyEssInf_def]
  exact (measurable_familyEssInfEReal μ _).ereal_toReal

private lemma aemeasurable_coe_image {𝒰 : Set (Ω → ℝ)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    ∀ V ∈ (fun U ω ↦ (U ω : EReal)) '' 𝒰, AEMeasurable V μ := by
  rintro _ ⟨U, hU, rfl⟩
  exact (h𝒰_meas U hU).coe_real_ereal

/-- When `𝒰` is nonempty, consists of `μ`-a.e. measurable functions, and is bounded below
`μ`-almost everywhere by a `μ`-a.e. measurable function, `familyEssInf μ 𝒰` coincides `μ`-almost
everywhere (as an `EReal`-valued function) with `familyEssInfEReal`. -/
theorem familyEssInf_coe_ae_eq_familyEssInfEReal [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U) :
    (fun ω ↦ (familyEssInf μ 𝒰 ω : EReal)) =ᵐ[μ]
      familyEssInfEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) := by
  have h𝒰_E_ne : ((fun U ω ↦ (U ω : EReal)) '' 𝒰).Nonempty := Set.Nonempty.image _ h𝒰_ne
  have h𝒰_E_meas := aemeasurable_coe_image h𝒰_meas
  obtain ⟨U₀, hU₀⟩ := h𝒰_ne
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have h_le_top : familyEssInfEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) ≤ᵐ[μ]
      fun ω ↦ (U₀ ω : EReal) :=
    familyEssInfEReal_ae_le h𝒰_E_meas ⟨U₀, hU₀, rfl⟩
  have h_bot_le : (fun ω ↦ (L ω : EReal)) ≤ᵐ[μ]
      familyEssInfEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) := by
    refine ae_le_familyEssInfEReal h𝒰_E_ne h𝒰_E_meas hL_meas.coe_real_ereal ?_
    rintro _ ⟨U, hU, rfl⟩
    filter_upwards [hL_le U hU] with ω hω
    exact EReal.coe_le_coe hω
  filter_upwards [h_le_top, h_bot_le] with ω hω_top hω_bot
  exact EReal.coe_toReal (hω_top.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hω_bot).ne'

/-- On any $s$-finite measure space, `MeasureTheory.familyEssInf μ 𝒰` satisfies
`IsFamilyEssInf μ 𝒰` for every nonempty family of `μ`-a.e. measurable functions bounded below
`μ`-a.e. by a `μ`-a.e. measurable function. -/
theorem isFamilyEssInf_familyEssInf [SFinite μ] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U) :
    IsFamilyEssInf μ 𝒰 (familyEssInf μ 𝒰) := by
  have h𝒰_E_meas := aemeasurable_coe_image h𝒰_meas
  have h_coe := familyEssInf_coe_ae_eq_familyEssInfEReal h𝒰_ne h𝒰_meas hL
  refine ⟨(measurable_familyEssInf μ 𝒰).aemeasurable, fun U hU ↦ ?_, fun Z hZ hZU ↦ ?_⟩
  · filter_upwards [h_coe, familyEssInfEReal_ae_le h𝒰_E_meas ⟨U, hU, rfl⟩] with ω h1 h2
    exact EReal.coe_le_coe_iff.mp (h1 ▸ h2)
  · have hZE : (fun ω ↦ (Z ω : EReal)) ≤ᵐ[μ]
        familyEssInfEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) := by
      refine ae_le_familyEssInfEReal (Set.Nonempty.image _ h𝒰_ne) h𝒰_E_meas hZ.coe_real_ereal ?_
      rintro _ ⟨U, hU, rfl⟩
      filter_upwards [hZU U hU] with ω hω
      exact EReal.coe_le_coe hω
    filter_upwards [h_coe, hZE] with ω h1 h2
    exact EReal.coe_le_coe_iff.mp (h1 ▸ h2)

/-- Lower-bound property: `familyEssInf μ 𝒰 ≤ᵐ[μ] U` for every `U ∈ 𝒰`. -/
theorem familyEssInf_ae_le [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U)
    {U : Ω → ℝ} (hU : U ∈ 𝒰) :
    familyEssInf μ 𝒰 ≤ᵐ[μ] U :=
  (isFamilyEssInf_familyEssInf ⟨U, hU⟩ h𝒰_meas hL).ae_le hU

/-- Greatest-lower-bound property: any `μ`-a.e. measurable `Z : Ω → ℝ` lying `μ`-a.e. below every
`U ∈ 𝒰` satisfies `Z ≤ᵐ[μ] familyEssInf μ 𝒰`. -/
theorem ae_le_familyEssInf [SFinite μ] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) :
    Z ≤ᵐ[μ] familyEssInf μ 𝒰 :=
  (isFamilyEssInf_familyEssInf h𝒰_ne h𝒰_meas hL).le_ae hZ hZU

/-- Singleton law for `MeasureTheory.familyEssInf`: `familyEssInf μ {U} =ᵐ[μ] U`. -/
theorem familyEssInf_singleton [SFinite μ] {U : Ω → ℝ} (hU : AEMeasurable U μ) :
    familyEssInf μ {U} =ᵐ[μ] U := by
  have hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ V ∈ ({U} : Set (Ω → ℝ)), L ≤ᵐ[μ] V :=
    ⟨U, hU, fun _ hV ↦ hV ▸ ae_of_all _ fun _ ↦ le_rfl⟩
  have h_ess := isFamilyEssInf_familyEssInf (singleton_nonempty U) (fun _ hV ↦ hV ▸ hU) hL
  exact h_ess.ae_eq ⟨hU, fun _ hV ↦ hV ▸ ae_of_all _ fun _ ↦ le_rfl,
    fun _ _ hZU ↦ hZU U (mem_singleton U)⟩

/-- Antitonicity of `MeasureTheory.familyEssInf` with respect to family inclusion: if `𝒰₁ ⊆ 𝒰₂`,
then `familyEssInf μ 𝒰₂ ≤ᵐ[μ] familyEssInf μ 𝒰₁`. -/
theorem familyEssInf_mono [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → ℝ)} (h𝒰₁_ne : 𝒰₁.Nonempty)
    (h𝒰₂_meas : ∀ U ∈ 𝒰₂, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰₂, L ≤ᵐ[μ] U) (hsub : 𝒰₁ ⊆ 𝒰₂) :
    familyEssInf μ 𝒰₂ ≤ᵐ[μ] familyEssInf μ 𝒰₁ := by
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ := fun U hU ↦ h𝒰₂_meas U (hsub hU)
  exact ae_le_familyEssInf h𝒰₁_ne h𝒰₁_meas ⟨L, hL_meas, fun U hU ↦ hL_le U (hsub hU)⟩
    (measurable_familyEssInf μ 𝒰₂).aemeasurable
    fun U hU ↦ familyEssInf_ae_le h𝒰₂_meas ⟨L, hL_meas, hL_le⟩ (hsub hU)

/-- Almost-everywhere congruence of `MeasureTheory.familyEssInf` for two families whose members
match up to `μ`-a.e. equality. -/
theorem familyEssInf_congr_ae [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → ℝ)}
    (h𝒰₁_ne : 𝒰₁.Nonempty) (h𝒰₂_ne : 𝒰₂.Nonempty)
    (h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ) (h𝒰₂_meas : ∀ V ∈ 𝒰₂, AEMeasurable V μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰₁, L ≤ᵐ[μ] U)
    (h₁₂ : ∀ U ∈ 𝒰₁, ∃ V ∈ 𝒰₂, U =ᵐ[μ] V) (h₂₁ : ∀ V ∈ 𝒰₂, ∃ U ∈ 𝒰₁, V =ᵐ[μ] U) :
    familyEssInf μ 𝒰₁ =ᵐ[μ] familyEssInf μ 𝒰₂ := by
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have hL₂ : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ V ∈ 𝒰₂, L ≤ᵐ[μ] V := by
    refine ⟨L, hL_meas, fun V hV ↦ ?_⟩
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact (hL_le U hU).trans hVU.symm.le
  refine EventuallyLE.antisymm ?_ ?_
  · refine ae_le_familyEssInf h𝒰₂_ne h𝒰₂_meas hL₂
      (measurable_familyEssInf μ 𝒰₁).aemeasurable fun V hV ↦ ?_
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact (familyEssInf_ae_le h𝒰₁_meas ⟨L, hL_meas, hL_le⟩ hU).trans hVU.symm.le
  · refine ae_le_familyEssInf h𝒰₁_ne h𝒰₁_meas ⟨L, hL_meas, hL_le⟩
      (measurable_familyEssInf μ 𝒰₂).aemeasurable fun U hU ↦ ?_
    obtain ⟨V, hV, hUV⟩ := h₁₂ U hU
    exact (familyEssInf_ae_le h𝒰₂_meas hL₂ hV).trans hUV.symm.le

/-- **Countable running-minimum sequence attainment** (Föllmer–Schied, Appendix A.5): there exists
a sequence `u : ℕ → Ω → ℝ` in `𝒰` whose pointwise running minima
`r n ω = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ u j ω)` are
nonincreasing in `n` everywhere and converge `μ`-almost everywhere to `familyEssInf μ 𝒰`. -/
theorem exists_seq_runningMin_tendsto_ae_familyEssInf [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧
      (∀ n ω, (Finset.range (n + 2)).inf' Finset.nonempty_range_add_one (fun j ↦ u j ω) ≤
        (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ u j ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Finset.range (n + 1)).inf'
        Finset.nonempty_range_add_one (fun j ↦ u j ω)) atTop (𝓝 (familyEssInf μ 𝒰 ω)) := by
  classical
  have h𝒰_E_meas := aemeasurable_coe_image h𝒰_meas
  obtain ⟨uE, huE, _, huE_tend⟩ :=
    exists_seq_iInf_ae_eq_familyEssInfEReal (Set.Nonempty.image _ h𝒰_ne) h𝒰_E_meas
  let u : ℕ → Ω → ℝ := fun n ↦ (huE n).choose
  have hu : ∀ n, u n ∈ 𝒰 := fun n ↦ (huE n).choose_spec.1
  have hu_eq : ∀ n ω, (u n ω : EReal) = uE n ω := fun n ω ↦
    congrFun (huE n).choose_spec.2 ω
  have h_coe := familyEssInf_coe_ae_eq_familyEssInfEReal h𝒰_ne h𝒰_meas hL
  refine ⟨u, hu, fun n ω ↦ ?_, ?_⟩
  · refine Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  · filter_upwards [huE_tend, h_coe] with ω hω_tend hω_coe
    rw [← EReal.tendsto_coe]
    have h_finset : ∀ n, Real.toEReal ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun j ↦ u j ω)) =
        (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ uE j ω) := by
      intro n
      rw [Finset.apply_inf'_eq_inf'_comp Finset.nonempty_range_add_one Real.toEReal
        EReal.coe_strictMono.monotone.map_inf]
      exact Finset.inf'_congr Finset.nonempty_range_add_one rfl fun j _ ↦ hu_eq j ω
    have h_tend : Tendsto (fun n ↦ Real.toEReal ((Finset.range (n + 1)).inf'
        Finset.nonempty_range_add_one (fun j ↦ u j ω))) atTop
        (𝓝 (familyEssInf μ 𝒰 ω : EReal)) := by
      simpa only [h_finset, hω_coe] using hω_tend
    exact h_tend

/-- **Downward-directed monotone sequence attainment** (Föllmer–Schied, Appendix A.5;
Karatzas–Shreve, Appendix A): if `𝒰` is closed under pairwise pointwise minima, then there exists
an antitone sequence `u : ℕ → Ω → ℝ` in `𝒰` converging `μ`-almost everywhere to
`familyEssInf μ 𝒰`. -/
theorem exists_antitone_seq_tendsto_ae_familyEssInf [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hL : ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U)
    (hmin : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, (fun ω ↦ min (U ω) (V ω)) ∈ 𝒰) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧ (∀ n ω, u (n + 1) ω ≤ u n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 (familyEssInf μ 𝒰 ω)) := by
  obtain ⟨v, hv, _, hv_tend⟩ := exists_seq_runningMin_tendsto_ae_familyEssInf h𝒰_ne h𝒰_meas hL
  let u : ℕ → Ω → ℝ := Nat.rec (v 0) fun n prev ω ↦ min (prev ω) (v (n + 1) ω)
  have hu_mem : ∀ n, u n ∈ 𝒰 := by
    intro n
    induction n with
    | zero => exact hv 0
    | succ n ih => exact hmin _ ih _ (hv (n + 1))
  have hu_eq : ∀ n ω, u n ω =
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ v j ω) := by
    intro n ω
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show u (n + 1) ω = min (u n ω) (v (n + 1) ω) from rfl, ih]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
        · exact min_le_of_left_le (Finset.inf'_le _ (Finset.mem_range.mpr hlt))
        · exact min_le_right _ _
      · refine le_min ?_ (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))))
        refine Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj ↦ ?_
        exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  refine ⟨u, hu_mem, fun n ω ↦ min_le_left _ _, ?_⟩
  filter_upwards [hv_tend] with ω hω
  simpa only [hu_eq] using hω

end FamilyEssInf

/-! ### 3. Sub-σ-Algebra Essential Infimum and Measurable Lower Envelopes -/

section SubSigmaAlgebra

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}

/-- Transferring `μ`-almost-everywhere inequality to `μ.trim hm` for `m`-a.e. measurable
extended-real functions. -/
theorem ae_le_trim_of_aemeasurable_ereal {μ : Measure[m₀] Ω} (hm : m ≤ m₀) {f g : Ω → EReal}
    (hf : AEMeasurable[m] f (μ.trim hm)) (hg : AEMeasurable[m] g (μ.trim hm))
    (hfg : f ≤ᵐ[μ] g) : f ≤ᵐ[μ.trim hm] g := by
  have hfg_mk : hf.mk f ≤ᵐ[μ] hg.mk g :=
    (ae_eq_of_ae_eq_trim hf.ae_eq_mk).symm.le.trans
      (hfg.trans (ae_eq_of_ae_eq_trim hg.ae_eq_mk).le)
  have h_set : MeasurableSet[m] {ω | ¬ hf.mk f ω ≤ hg.mk g ω} := by
    have hlt : MeasurableSet[m] {ω | hg.mk g ω < hf.mk f ω} :=
      (hg.measurable_mk.prodMk hf.measurable_mk) measurableSet_lt'
    exact hlt.congr (by ext ω; simp [not_le])
  have h_trim_mk : hf.mk f ≤ᵐ[μ.trim hm] hg.mk g := by
    rw [EventuallyLE, ae_iff, trim_measurableSet_eq hm h_set]
    exact hfg_mk
  exact hf.ae_eq_mk.le.trans (h_trim_mk.trans hg.ae_eq_mk.symm.le)

/-- Lower-bound property for the extended-real sub-$\sigma$-algebra essential infimum
`familyEssInfEReal (μ.trim hm) 𝒰` against `μ`. -/
theorem familyEssInfEReal_trim_ae_le {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    {U : Ω → EReal} (hU : U ∈ 𝒰) :
    familyEssInfEReal (μ.trim hm) 𝒰 ≤ᵐ[μ] U :=
  ae_le_of_ae_le_trim (familyEssInfEReal_ae_le (μ := μ.trim hm) h𝒰_meas hU)

/-- Greatest-lower-bound property for the extended-real sub-$\sigma$-algebra essential infimum
`familyEssInfEReal (μ.trim hm) 𝒰` with respect to `μ`: any `m`-a.e. measurable `Z` satisfying
`Z ≤ᵐ[μ] U` for all `U ∈ 𝒰` satisfies `Z ≤ᵐ[μ] familyEssInfEReal (μ.trim hm) 𝒰`. -/
theorem ae_le_familyEssInfEReal_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    {Z : Ω → EReal} (hZ : AEMeasurable[m] Z (μ.trim hm)) (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) :
    Z ≤ᵐ[μ] familyEssInfEReal (μ.trim hm) 𝒰 := by
  have hZU_trim : ∀ U ∈ 𝒰, Z ≤ᵐ[μ.trim hm] U := fun U hU ↦
    ae_le_trim_of_aemeasurable_ereal hm hZ (h𝒰_meas U hU) (hZU U hU)
  exact ae_le_of_ae_le_trim
    (ae_le_familyEssInfEReal_of_ae_le (μ := μ.trim hm) h𝒰_meas hZU_trim)

/-- Complete conditional sub-$\sigma$-algebra characterization of
`familyEssInfEReal (μ.trim hm) 𝒰`: it is `Measurable[m]`, lies `μ`-a.e. below every `U ∈ 𝒰`, and
dominates `μ`-a.e. every `m`-a.e. measurable lower bound `Z`. -/
theorem isFamilyEssInfEReal_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm)) :
    Measurable[m] (familyEssInfEReal (μ.trim hm) 𝒰) ∧
      (∀ U ∈ 𝒰, familyEssInfEReal (μ.trim hm) 𝒰 ≤ᵐ[μ] U) ∧
      ∀ Z : Ω → EReal, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) →
        Z ≤ᵐ[μ] familyEssInfEReal (μ.trim hm) 𝒰 :=
  ⟨measurable_familyEssInfEReal (μ.trim hm) 𝒰,
    fun _ hU ↦ familyEssInfEReal_trim_ae_le hm h𝒰_meas hU,
    fun _ hZ hZU ↦ ae_le_familyEssInfEReal_trim hm h𝒰_meas hZ hZU⟩

/-- Over a countable index sort, `familyEssInfEReal (μ.trim hm) (range X)` agrees `μ`-almost
everywhere with the pointwise infimum `fun ω ↦ ⨅ i, X i ω`. -/
theorem familyEssInfEReal_trim_range_ae_eq_iInf {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {ι : Sort*} [Countable ι] {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable[m] (X i) (μ.trim hm)) :
    familyEssInfEReal (μ.trim hm) (range X) =ᵐ[μ] fun ω ↦ ⨅ i, X i ω :=
  ae_eq_of_ae_eq_trim (familyEssInfEReal_range_ae_eq_iInf (μ := μ.trim hm) hX)

/-- Transferring `μ`-almost-everywhere inequality to `μ.trim hm` for `m`-a.e. measurable
functions. -/
theorem ae_le_trim_of_aemeasurable {μ : Measure[m₀] Ω} (hm : m ≤ m₀) {f g : Ω → ℝ}
    (hf : AEMeasurable[m] f (μ.trim hm)) (hg : AEMeasurable[m] g (μ.trim hm))
    (hfg : f ≤ᵐ[μ] g) : f ≤ᵐ[μ.trim hm] g := by
  have hfg_mk : hf.mk f ≤ᵐ[μ] hg.mk g :=
    (ae_eq_of_ae_eq_trim hf.ae_eq_mk).symm.le.trans
      (hfg.trans (ae_eq_of_ae_eq_trim hg.ae_eq_mk).le)
  have h_set : MeasurableSet[m] {ω | ¬ hf.mk f ω ≤ hg.mk g ω} := by
    have hlt : MeasurableSet[m] {ω | hg.mk g ω < hf.mk f ω} :=
      (hg.measurable_mk.prodMk hf.measurable_mk) measurableSet_lt'
    exact hlt.congr (by ext ω; simp [not_le])
  have h_trim_mk : hf.mk f ≤ᵐ[μ.trim hm] hg.mk g := by
    rw [EventuallyLE, ae_iff, trim_measurableSet_eq hm h_set]
    exact hfg_mk
  exact hf.ae_eq_mk.le.trans (h_trim_mk.trans hg.ae_eq_mk.symm.le)

/-- Lower-bound property for the sub-$\sigma$-algebra essential infimum `familyEssInf (μ.trim hm) 𝒰`
against `μ`. -/
theorem familyEssInf_trim_ae_le {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hL : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U)
    {U : Ω → ℝ} (hU : U ∈ 𝒰) :
    familyEssInf (μ.trim hm) 𝒰 ≤ᵐ[μ] U := by
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have hL_trim : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[μ.trim hm] U :=
    ⟨L, hL_meas, fun V hV ↦ ae_le_trim_of_aemeasurable hm hL_meas (h𝒰_meas V hV) (hL_le V hV)⟩
  exact ae_le_of_ae_le_trim (familyEssInf_ae_le (μ := μ.trim hm) h𝒰_meas hL_trim hU)

/-- Greatest-lower-bound property for the sub-$\sigma$-algebra essential infimum
`familyEssInf (μ.trim hm) 𝒰` with respect to `μ`: any `m`-a.e. measurable `Z` satisfying
`Z ≤ᵐ[μ] U` for all `U ∈ 𝒰` satisfies `Z ≤ᵐ[μ] familyEssInf (μ.trim hm) 𝒰`. -/
theorem ae_le_familyEssInf_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hL : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U)
    {Z : Ω → ℝ} (hZ : AEMeasurable[m] Z (μ.trim hm)) (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) :
    Z ≤ᵐ[μ] familyEssInf (μ.trim hm) 𝒰 := by
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have hL_trim : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[μ.trim hm] U :=
    ⟨L, hL_meas, fun V hV ↦ ae_le_trim_of_aemeasurable hm hL_meas (h𝒰_meas V hV) (hL_le V hV)⟩
  have hZU_trim : ∀ U ∈ 𝒰, Z ≤ᵐ[μ.trim hm] U := fun U hU ↦
    ae_le_trim_of_aemeasurable hm hZ (h𝒰_meas U hU) (hZU U hU)
  exact ae_le_of_ae_le_trim (ae_le_familyEssInf (μ := μ.trim hm) h𝒰_ne h𝒰_meas hL_trim hZ hZU_trim)

/-- Complete conditional sub-$\sigma$-algebra characterization of `familyEssInf (μ.trim hm) 𝒰`:
it is `Measurable[m]`, lies `μ`-a.e. below every `U ∈ 𝒰`, and dominates `μ`-a.e. every `m`-a.e.
measurable lower bound `Z`. -/
theorem isFamilyEssInf_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hL : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U) :
    Measurable[m] (familyEssInf (μ.trim hm) 𝒰) ∧
      (∀ U ∈ 𝒰, familyEssInf (μ.trim hm) 𝒰 ≤ᵐ[μ] U) ∧
      ∀ Z : Ω → ℝ, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) →
        Z ≤ᵐ[μ] familyEssInf (μ.trim hm) 𝒰 :=
  ⟨measurable_familyEssInf (μ.trim hm) 𝒰,
    fun _ hU ↦ familyEssInf_trim_ae_le hm h𝒰_meas hL hU,
    fun _ hZ hZU ↦ ae_le_familyEssInf_trim hm h𝒰_ne h𝒰_meas hL hZ hZU⟩

/-- Downward-directed monotone sequence attainment for `familyEssInf (μ.trim hm) 𝒰` with
convergence `μ`-almost everywhere. -/
theorem exists_antitone_seq_tendsto_ae_familyEssInf_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hL : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U)
    (hmin : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, (fun ω ↦ min (U ω) (V ω)) ∈ 𝒰) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧ (∀ n ω, u (n + 1) ω ≤ u n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 (familyEssInf (μ.trim hm) 𝒰 ω)) := by
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have hL_trim : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[μ.trim hm] U :=
    ⟨L, hL_meas, fun V hV ↦ ae_le_trim_of_aemeasurable hm hL_meas (h𝒰_meas V hV) (hL_le V hV)⟩
  obtain ⟨u, hu, hanti, htend⟩ :=
    exists_antitone_seq_tendsto_ae_familyEssInf (μ := μ.trim hm) h𝒰_ne h𝒰_meas hL_trim hmin
  exact ⟨u, hu, hanti, ae_of_ae_trim hm htend⟩

/-- **`m`-measurable lower envelope of an arbitrary family**: for any sub-$\sigma$-algebra
`m ≤ m₀` with `[SFinite (μ.trim hm)]` and any nonempty family `𝒰 : Set (Ω → ℝ)` (without
requiring `𝒰` to be `m`-measurable) admitting an `m`-measurable lower bound `L ≤ᵐ[μ] U` for all
`U ∈ 𝒰`, there exists an `m`-measurable function `Y` (namely `-familyEssInf (μ.trim hm) ℱ` for
`ℱ = {f | Measurable[m] f ∧ ∀ U ∈ 𝒰, -f ≤ᵐ[μ] U}`) satisfying `Y ≤ᵐ[μ] U` for all `U ∈ 𝒰` and
`Z ≤ᵐ[μ] Y` for every `m`-a.e. measurable `Z` with `∀ U ∈ 𝒰, Z ≤ᵐ[μ] U`. -/
theorem exists_measurable_family_lowerEnvelope {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (hL : ∃ L : Ω → ℝ, Measurable[m] L ∧ ∀ U ∈ 𝒰, L ≤ᵐ[μ] U) :
    ∃ Y : Ω → ℝ, Measurable[m] Y ∧ (∀ U ∈ 𝒰, Y ≤ᵐ[μ] U) ∧
      ∀ Z : Ω → ℝ, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, Z ≤ᵐ[μ] U) → Z ≤ᵐ[μ] Y := by
  let ℱ : Set (Ω → ℝ) := {f | Measurable[m] f ∧ ∀ U ∈ 𝒰, -f ≤ᵐ[μ] U}
  let ℱ_E : Set (Ω → EReal) := (fun f ω ↦ (f ω : EReal)) '' ℱ
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  have hℱ_ne : ℱ.Nonempty := ⟨-L, measurable_neg.comp hL_meas, fun U hU ↦ by
    simpa only [Pi.neg_apply, neg_neg] using hL_le U hU⟩
  have hℱ_E_ne : ℱ_E.Nonempty := Set.Nonempty.image _ hℱ_ne
  have hℱ_E_meas : ∀ g ∈ ℱ_E, AEMeasurable[m] g (μ.trim hm) := by
    rintro _ ⟨f, hf, rfl⟩
    exact (measurable_coe_real_ereal.comp hf.1).aemeasurable
  let g_E : Ω → EReal := familyEssInfEReal (μ.trim hm) ℱ_E
  have hg_E_meas : Measurable[m] g_E := measurable_familyEssInfEReal (μ.trim hm) ℱ_E
  obtain ⟨uE, huE, hg_E_iInf, -⟩ :=
    exists_seq_iInf_ae_eq_familyEssInfEReal (μ := μ.trim hm) hℱ_E_ne hℱ_E_meas
  classical
  let f : ℕ → Ω → ℝ := fun n ↦ (huE n).choose
  have hf_mem : ∀ n, f n ∈ ℱ := fun n ↦ (huE n).choose_spec.1
  have hf_eq : ∀ n ω, (f n ω : EReal) = uE n ω := fun n ω ↦
    congrFun (huE n).choose_spec.2 ω
  have h_ae_ne_bot : ∀ U ∈ 𝒰, ∀ᵐ ω ∂μ, (-U ω : EReal) ≤ g_E ω := by
    intro U hU
    have h_all : ∀ᵐ ω ∂μ, ∀ n, (-U ω : EReal) ≤ (f n ω : EReal) := by
      refine ae_all_iff.mpr fun n ↦ ?_
      filter_upwards [(hf_mem n).2 U hU] with ω hω
      exact EReal.coe_le_coe (neg_le.mp hω)
    filter_upwards [h_all, ae_eq_of_ae_eq_trim hg_E_iInf] with ω hω_all hω_eq
    dsimp only [g_E]
    rw [hω_eq]
    refine le_iInf fun n ↦ ?_
    simpa only [← hf_eq n ω] using hω_all n
  have h_trim_ne_bot : ∀ᵐ ω ∂μ.trim hm, g_E ω ≠ ⊥ := by
    obtain ⟨U₀, hU₀⟩ := h𝒰_ne
    have h_bot_null : μ {ω | g_E ω = ⊥} = 0 := by
      simpa [ae_iff] using h_ae_ne_bot U₀ hU₀ |>.mono fun ω hω ↦
        ((EReal.bot_lt_coe _).trans_le hω).ne'
    have h_bot_meas : MeasurableSet[m] {ω | g_E ω = ⊥} :=
      hg_E_meas (measurableSet_singleton ⊥)
    have h_trim_null : (μ.trim hm) {ω | ¬ g_E ω ≠ ⊥} = 0 := by
      simpa only [not_not, trim_measurableSet_eq hm h_bot_meas] using h_bot_null
    exact ae_iff.mpr h_trim_null
  have h_trim_lt_top : ∀ᵐ ω ∂μ.trim hm, g_E ω < ⊤ := by
    filter_upwards [familyEssInfEReal_ae_le (μ := μ.trim hm) hℱ_E_meas
      ⟨-L, ⟨measurable_neg.comp hL_meas, fun U hU ↦ by
        simpa only [Pi.neg_apply, neg_neg] using hL_le U hU⟩, rfl⟩] with ω hω
    exact hω.trans_lt (EReal.coe_lt_top _)
  let g : Ω → ℝ := familyEssInf (μ.trim hm) ℱ
  have hg_coe : (fun ω ↦ (g ω : EReal)) =ᵐ[μ.trim hm] g_E := by
    filter_upwards [h_trim_ne_bot, h_trim_lt_top] with ω hbot htop
    exact EReal.coe_toReal htop.ne hbot
  let Y : Ω → ℝ := -g
  have hY_meas : Measurable[m] Y := measurable_neg.comp (measurable_familyEssInf (μ.trim hm) ℱ)
  refine ⟨Y, hY_meas, fun U hU ↦ ?_, fun Z hZ hZU ↦ ?_⟩
  · filter_upwards [h_ae_ne_bot U hU, ae_eq_of_ae_eq_trim hg_coe] with ω h1 h2
    have h_neg : -U ω ≤ g ω := EReal.coe_le_coe_iff.mp (h2 ▸ h1)
    exact neg_le.mp h_neg
  · let Z' : Ω → ℝ := hZ.mk Z
    have hZ'_mem : -Z' ∈ ℱ := by
      refine ⟨measurable_neg.comp hZ.measurable_mk, fun U hU ↦ ?_⟩
      filter_upwards [ae_eq_of_ae_eq_trim hZ.ae_eq_mk, hZU U hU] with ω h1 h2
      simpa only [Pi.neg_apply, neg_neg, h1] using h2
    have hg_E_le : g_E ≤ᵐ[μ.trim hm] fun ω ↦ (-Z' ω : EReal) :=
      familyEssInfEReal_ae_le (μ := μ.trim hm) hℱ_E_meas ⟨-Z', hZ'_mem, rfl⟩
    filter_upwards [ae_eq_of_ae_eq_trim hg_coe, ae_le_of_ae_le_trim hg_E_le,
      ae_eq_of_ae_eq_trim hZ.ae_eq_mk] with ω h1 h2 h3
    have h_g_le : g ω ≤ -Z' ω := EReal.coe_le_coe_iff.mp (h1.symm ▸ h2)
    simpa only [Y, Pi.neg_apply, h3] using le_neg.mp h_g_le

/-- **Singleton `m`-measurable lower envelope**: for any sub-$\sigma$-algebra `m ≤ m₀` with
`[SFinite (μ.trim hm)]` and any function `U : Ω → ℝ` bounded below `μ`-almost everywhere by an
`m`-measurable function `L`, there exists an `m`-measurable function `Y : Ω → ℝ` (constructed as
`-familyEssInf (μ.trim hm) {f | Measurable[m] f ∧ ∀ᵐ ω ∂μ, -f ω ≤ U ω}`) satisfying `Y ≤ᵐ[μ] U`
and `Z ≤ᵐ[μ] Y` for every `m`-measurable `Z` with `Z ≤ᵐ[μ] U`. -/
theorem exists_measurable_lowerEnvelope {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ, Measurable[m] L ∧ L ≤ᵐ[μ] U) :
    ∃ Y : Ω → ℝ, Measurable[m] Y ∧ Y ≤ᵐ[μ] U ∧
      ∀ Z : Ω → ℝ, Measurable[m] Z → Z ≤ᵐ[μ] U → Z ≤ᵐ[μ] Y := by
  obtain ⟨L, hL_meas, hL_le⟩ := hL
  obtain ⟨Y, hY_meas, hYU, h_max⟩ := exists_measurable_family_lowerEnvelope hm
    (𝒰 := {U}) (singleton_nonempty U) ⟨L, hL_meas, fun _ hV ↦ hV ▸ hL_le⟩
  exact ⟨Y, hY_meas, hYU U (mem_singleton U),
    fun Z hZ hZU ↦ h_max Z hZ.aemeasurable fun _ hV ↦ hV ▸ hZU⟩

end SubSigmaAlgebra

/-! ### 4. Separation and Sharpness Witnesses on Lebesgue Measure -/

section Witnesses

/-- Point-drop indicator modification equal to `1` away from `t` and `0` at `t`. -/
@[expose]
noncomputable def pointDropFn (t x : ℝ) : ℝ := if x = t then 0 else 1

/-- Evaluation lemma for `MeasureTheory.pointDropFn`. -/
@[simp, grind =]
theorem pointDropFn_apply (t x : ℝ) : pointDropFn t x = if x = t then 0 else 1 := rfl

/-- The uncountable family of all single-point drops `{pointDropFn t | t : ℝ}`. -/
@[expose]
noncomputable def pointDropFamily : Set (ℝ → ℝ) := range pointDropFn

/-- Definitional unfolding of `MeasureTheory.pointDropFamily`. -/
theorem pointDropFamily_def : pointDropFamily = range pointDropFn := rfl

private lemma measurable_pointDropFn (t : ℝ) : Measurable (pointDropFn t) :=
  Measurable.ite (measurableSet_singleton t) measurable_const measurable_const

private lemma pointDropFn_ae_eq_one (t : ℝ) :
    pointDropFn t =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | pointDropFn t x ≠ 1} ⊆ {t} := fun x hx ↦ by
    by_contra hxt
    exact hx (ite_eq_right hxt)
  refine measure_mono_null hsub ?_
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le

/-- **Uncountable family separation witness**: on `([0, 1], volume)`, the uncountable family
`pointDropFamily` has essential infimum `1` almost everywhere, even though every point `x` lies
in the drop locus of `pointDropFn x`. -/
theorem familyEssInf_pointDropFamily_ae_eq_one :
    familyEssInf (volume.restrict (Icc (0 : ℝ) 1)) pointDropFamily =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have h_ne : pointDropFamily.Nonempty := ⟨pointDropFn 0, 0, rfl⟩
  have h_meas : ∀ U ∈ pointDropFamily, AEMeasurable U μ := by
    rintro _ ⟨t, rfl⟩
    exact (measurable_pointDropFn t).aemeasurable
  have h_L : ∃ L : ℝ → ℝ, AEMeasurable L μ ∧ ∀ U ∈ pointDropFamily, L ≤ᵐ[μ] U := by
    refine ⟨0, aemeasurable_const, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ae_of_all _ fun x ↦ by dsimp [pointDropFn]; split_ifs <;> norm_num
  refine EventuallyLE.antisymm ?_ ?_
  · exact (familyEssInf_ae_le h_meas h_L ⟨0, rfl⟩).trans (pointDropFn_ae_eq_one 0).le
  · refine ae_le_familyEssInf h_ne h_meas h_L aemeasurable_const ?_
    rintro _ ⟨t, rfl⟩
    exact (pointDropFn_ae_eq_one t).symm.le

/-- Everywhere on `ℝ`, the naive pointwise infimum `sInf {y | ∃ U ∈ pointDropFamily, U x = y}`
equals `0` (strictly below the essential infimum `1`). -/
theorem sInf_pointDropFamily_eq_zero (x : ℝ) :
    sInf {y : ℝ | ∃ U ∈ pointDropFamily, U x = y} = 0 := by
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨pointDropFn x, ⟨x, rfl⟩, by simp⟩) (le_csInf ?_ ?_)
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    dsimp [pointDropFn]
    split_ifs <;> norm_num
  · exact ⟨0, pointDropFn x, ⟨x, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    dsimp [pointDropFn]
    split_ifs <;> norm_num

/-- On `([0, 1], volume)`, `familyEssInf` of `pointDropFamily` is not almost everywhere equal to
its pointwise infimum `0`. -/
theorem not_familyEssInf_pointDropFamily_ae_eq_zero :
    ¬ familyEssInf (volume.restrict (Icc (0 : ℝ) 1)) pointDropFamily =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  intro h0
  have h01 : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
    familyEssInf_pointDropFamily_ae_eq_one.symm.trans h0
  have hnull : volume.restrict (Icc (0 : ℝ) 1) univ = 0 := by
    rw [← measure_mono_null (fun x _ ↦ show (1 : ℝ) ≠ (0 : ℝ) from one_ne_zero)
      (ae_iff.mp h01)]
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc] at hnull
  norm_num at hnull

/-- Complementary half-interval indicator equal to `0` on `(-∞, 1 / 2)` and `1` on `[1 / 2, ∞)`.
-/
@[expose]
noncomputable def leftHalfStep (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

/-- Evaluation lemma for `MeasureTheory.leftHalfStep`. -/
@[simp, grind =]
theorem leftHalfStep_apply (x : ℝ) : leftHalfStep x = if x < 1 / 2 then 0 else 1 := rfl

/-- Complementary half-interval indicator equal to `1` on `(-∞, 1 / 2)` and `0` on `[1 / 2, ∞)`.
-/
@[expose]
noncomputable def rightHalfStep (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 0

/-- Evaluation lemma for `MeasureTheory.rightHalfStep`. -/
@[simp, grind =]
theorem rightHalfStep_apply (x : ℝ) : rightHalfStep x = if x < 1 / 2 then 1 else 0 := rfl

private lemma measurable_leftHalfStep : Measurable leftHalfStep :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma measurable_rightHalfStep : Measurable rightHalfStep :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

/-- On `([0, 1], volume)`, the two-function pair `{leftHalfStep, rightHalfStep}` has essential
infimum `0` almost everywhere. -/
theorem familyEssInf_pair_halfStep_ae_eq_zero :
    familyEssInf (volume.restrict (Icc (0 : ℝ) 1)) {leftHalfStep, rightHalfStep} =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have h_ne : ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)).Nonempty :=
    ⟨leftHalfStep, mem_insert _ _⟩
  have h_meas : ∀ U ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)), AEMeasurable U μ := by
    intro U hU
    rcases mem_insert_iff.mp hU with rfl | hU'
    · exact measurable_leftHalfStep.aemeasurable
    · rw [mem_singleton_iff.mp hU']
      exact measurable_rightHalfStep.aemeasurable
  have h_0le : ∀ U ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)), (0 : ℝ → ℝ) ≤ᵐ[μ] U := by
    intro U hU
    refine ae_of_all _ fun x ↦ ?_
    rcases mem_insert_iff.mp hU with rfl | hU'
    · dsimp [leftHalfStep]; split_ifs <;> norm_num
    · rw [mem_singleton_iff.mp hU']; dsimp [rightHalfStep]; split_ifs <;> norm_num
  have h_L : ∃ L : ℝ → ℝ, AEMeasurable L μ ∧
      ∀ U ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)), L ≤ᵐ[μ] U :=
    ⟨0, aemeasurable_const, h_0le⟩
  refine EventuallyLE.antisymm ?_ (ae_le_familyEssInf h_ne h_meas h_L aemeasurable_const h_0le)
  have h1 := familyEssInf_ae_le h_meas h_L (mem_insert leftHalfStep {rightHalfStep})
  have h2 := familyEssInf_ae_le h_meas h_L
    (mem_insert_of_mem leftHalfStep (mem_singleton rightHalfStep))
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hx : x < 1 / 2
  · rw [leftHalfStep_apply, ite_eq_left hx] at hx1
    exact hx1
  · rw [rightHalfStep_apply, ite_eq_right hx] at hx2
    exact hx2

/-- **Sharpness of downward-directedness**: although `{leftHalfStep, rightHalfStep}` has essential
infimum `0` almost everywhere on `[0, 1]`, no sequence `u : ℕ → ℝ → ℝ` with values in
`{leftHalfStep, rightHalfStep}` converges almost everywhere to `0`. -/
theorem not_exists_seq_halfStep_tendsto_ae_zero :
    ¬ ∃ u : ℕ → ℝ → ℝ, (∀ n, u n ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ))) ∧
      ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), Tendsto (fun n ↦ u n x) atTop (𝓝 0) := by
  rintro ⟨u, hu, htend⟩
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have h_exists_mem : ∀ s : Set ℝ, μ s ≠ 0 →
      ∃ x ∈ s, Tendsto (fun n ↦ u n x) atTop (𝓝 0) := by
    intro s hs
    by_contra h_none
    push Not at h_none
    have hsub : s ⊆ {x | ¬ Tendsto (fun n ↦ u n x) atTop (𝓝 0)} := fun x hx ↦ h_none x hx
    exact hs (measure_mono_null hsub (ae_iff.mp htend))
  have hA1_ne : μ (Ico (0 : ℝ) (1 / 2)) ≠ 0 := by
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
      Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hsub,
      Real.volume_Ico]
    norm_num
  have hA2_ne : μ (Icc (1 / 2 : ℝ) 1) ≠ 0 := by
    have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      Real.volume_Icc]
    norm_num
  obtain ⟨x₁, hx₁_mem, hx₁_tend⟩ := h_exists_mem (Ico (0 : ℝ) (1 / 2)) hA1_ne
  obtain ⟨x₂, hx₂_mem, hx₂_tend⟩ := h_exists_mem (Icc (1 / 2 : ℝ) 1) hA2_ne
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hx₁_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hx₂_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set N := max N₁ N₂
  have hN_left : u N = leftHalfStep := by
    rcases mem_insert_iff.mp (hu N) with h | h
    · exact h
    · exfalso
      have hlt := hN₁ N (le_max_left N₁ N₂)
      rw [mem_singleton_iff.mp h, rightHalfStep_apply, ite_eq_left hx₁_mem.2] at hlt
      norm_num at hlt
  have hN_right : u N = rightHalfStep := by
    rcases mem_insert_iff.mp (hu N) with h | h
    · exfalso
      have hlt := hN₂ N (le_max_right N₁ N₂)
      rw [h, leftHalfStep_apply, ite_eq_right (not_lt_of_ge hx₂_mem.1)] at hlt
      norm_num at hlt
    · exact mem_singleton_iff.mp h
  have h01 : leftHalfStep 0 = rightHalfStep 0 := by
    rw [← hN_left, ← hN_right]
  simp only [leftHalfStep_apply, rightHalfStep_apply, show (0 : ℝ) < 1 / 2 by norm_num,
    ↓reduceIte] at h01
  norm_num at h01

/-- **Sub-$\sigma$-algebra lower-envelope separation witness**: on `([-1, 1], volume)` with the
trivial sub-$\sigma$-algebra `⊥`, the `⊥`-measurable lower envelope `Y` of
`U x = if x < 0 then 0 else 1` exists by `exists_measurable_lowerEnvelope` and necessarily satisfies
`Y =ᵐ[μ] 0`, strictly below `U` on `[0, 1]`. -/
theorem measurable_bot_lowerEnvelope_step_ae_eq_zero :
    let μ := volume.restrict (Icc (-1 : ℝ) 1)
    let U : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    (∃ Y : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Y ∧ Y ≤ᵐ[μ] U ∧
      ∀ Z : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Z → Z ≤ᵐ[μ] U → Z ≤ᵐ[μ] Y) ∧
    ∀ Y : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Y → Y ≤ᵐ[μ] U →
      (∀ Z : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Z → Z ≤ᵐ[μ] U → Z ≤ᵐ[μ] Y) →
      Y =ᵐ[μ] 0 ∧ ¬ U ≤ᵐ[μ] Y := by
  intro μ U
  have h_exists : ∃ Y : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Y ∧ Y ≤ᵐ[μ] U ∧
      ∀ Z : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Z → Z ≤ᵐ[μ] U → Z ≤ᵐ[μ] Y := by
    refine exists_measurable_lowerEnvelope (m := ⊥) (m₀ := inferInstance) bot_le U ?_
    refine ⟨0, measurable_const, ae_of_all _ fun x ↦ ?_⟩
    dsimp [U]
    split_ifs <;> norm_num
  refine ⟨h_exists, fun Y hY_meas hYU hY_max ↦ ?_⟩
  have h_const_of_bot : ∀ f : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ f → ∀ x, f x = f 0 := by
    intro f hf x
    have hpre : @MeasurableSet ℝ ⊥ (f ⁻¹' {f 0}) := hf (measurableSet_singleton (f 0))
    rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with h_empty | h_univ
    · exfalso
      have : (0 : ℝ) ∈ (∅ : Set ℝ) := h_empty ▸ mem_singleton (f 0)
      exact this
    · have : x ∈ (univ : Set ℝ) := mem_univ x
      rw [← h_univ] at this
      exact mem_singleton_iff.mp this
  have hY_const : ∀ x, Y x = Y 0 := h_const_of_bot Y hY_meas
  have hA1_ne : μ (Ico (-1 : ℝ) 0) ≠ 0 := by
    have hsub : Ico (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 :=
      Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hsub,
      Real.volume_Ico]
    norm_num
  have hY_le_zero : Y 0 ≤ 0 := by
    by_contra h_pos
    push Not at h_pos
    have hsub : Ico (-1 : ℝ) 0 ⊆ {x | ¬ Y x ≤ U x} := by
      intro x hx hle
      rw [hY_const x] at hle
      dsimp [U] at hle
      rw [ite_eq_left hx.2] at hle
      linarith
    exact hA1_ne (measure_mono_null hsub (ae_iff.mp hYU))
  have h0_le_Y : 0 ≤ᵐ[μ] Y := by
    refine hY_max 0 measurable_const (ae_of_all _ fun x ↦ ?_)
    dsimp [U]
    split_ifs <;> norm_num
  have hμ_univ : μ univ ≠ 0 := by
    dsimp only [μ]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num
  have h_zero_le_Y : 0 ≤ Y 0 := by
    by_contra h_neg
    push Not at h_neg
    have hsub : univ ⊆ {x | ¬ (0 : ℝ) ≤ Y x} := fun x _ hle ↦ by
      rw [hY_const x] at hle
      linarith
    exact hμ_univ (measure_mono_null hsub (ae_iff.mp h0_le_Y))
  have hY_zero : Y 0 = 0 := le_antisymm hY_le_zero h_zero_le_Y
  have hY_ae : Y =ᵐ[μ] 0 := ae_of_all _ fun x ↦ by rw [hY_const x, hY_zero]; rfl
  refine ⟨hY_ae, fun hUY ↦ ?_⟩
  have hA2_ne : μ (Icc (0 : ℝ) 1) ≠ 0 := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      Real.volume_Icc]
    norm_num
  have hsub : Icc (0 : ℝ) 1 ⊆ {x | ¬ U x ≤ Y x} := by
    intro x hx hle
    rw [hY_const x, hY_zero] at hle
    dsimp [U] at hle
    rw [ite_eq_right (not_lt_of_ge hx.1)] at hle
    norm_num at hle
  exact hA2_ne (measure_mono_null hsub (ae_iff.mp hUY))

end Witnesses

end MeasureTheory
