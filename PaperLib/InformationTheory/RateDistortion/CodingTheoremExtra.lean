module

public import PaperLib.InformationTheory.RateDistortion.BasicExtra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Rate–Distortion Theory: Shannon–Berger Direct Coding Theorem

Proves Shannon–Berger's direct rate–distortion coding theorem (achievability) on arbitrary
measurable alphabets for possibly unbounded nonnegative distortion functions admitting an
integrable reference reproduction symbol, the operational rate–distortion characterization (joining
achievability with the converse from `PaperLib.InformationTheory.RateDistortion.Basic`), and a
binary-source non-vacuity witness, all under standard Lean axioms.

## Main declarations

- `InformationTheory.RateDistortion.IsAchievableRateNats`,
  `InformationTheory.RateDistortion.IsAchievableRateBits`,
  `InformationTheory.RateDistortion.isAchievableRateBits_iff_isAchievableRateNats`: operationally
  achievable rates in nats and bits per symbol.
- `InformationTheory.RateDistortion.exists_blockSourceCode_rateNats_lt_and_isAdmissible`,
  `InformationTheory.RateDistortion.exists_blockSourceCode_rateBits_lt_and_isAdmissible`:
  Shannon–Berger direct coding theorem in nats and bits.
- `InformationTheory.RateDistortion.isAchievableRateNats_of_ge`,
  `InformationTheory.RateDistortion.isAchievableRateNats_iff_rateDistortion_le`,
  `InformationTheory.RateDistortion.isGLB_isAchievableRateNats`,
  `InformationTheory.RateDistortion.sInf_isAchievableRateNats`,
  `InformationTheory.RateDistortion.isAchievableRateBits_iff_rateDistortionBits_le`,
  `InformationTheory.RateDistortion.isGLB_isAchievableRateBits`,
  `InformationTheory.RateDistortion.sInf_isAchievableRateBits`: operational characterization on the
  interior of the effective domain.
- `InformationTheory.RateDistortion.exists_blockSourceCode_uniformBoolMeasure_hamming`: binary
  Hamming witness.

## References

* Eric Wendel, John Baillieul, Joseph Hollmann, *On the complexity of linear systems: an
  approach via rate distortion theory and emulating systems*, arXiv:2306.02435 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

namespace RateDistortion

section AchievableRates

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Operational achievability of a rate `R` (in nats per symbol) at distortion threshold `D`. -/
def IsAchievableRateNats (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
    ∃ C : BlockSourceCode α β M L, C.rateNats < R + ε ∧ C.IsAdmissible μ ρ (D + ε)

/-- Definitional unfolding of `IsAchievableRateNats`. -/
theorem isAchievableRateNats_def (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) :
    IsAchievableRateNats μ ρ D R = (∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
      ∃ C : BlockSourceCode α β M L, C.rateNats < R + ε ∧ C.IsAdmissible μ ρ (D + ε)) := (rfl)

/-- Characterization of `IsAchievableRateNats`. -/
@[simp] theorem isAchievableRateNats_iff (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) :
    IsAchievableRateNats μ ρ D R ↔ ∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
      ∃ C : BlockSourceCode α β M L, C.rateNats < R + ε ∧ C.IsAdmissible μ ρ (D + ε) := Iff.rfl

/-- Operational achievability of a rate `R` (in bits per symbol) at distortion threshold `D`. -/
def IsAchievableRateBits (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
    ∃ C : BlockSourceCode α β M L, C.rateBits < R + ε ∧ C.IsAdmissible μ ρ (D + ε)

/-- Definitional unfolding of `IsAchievableRateBits`. -/
theorem isAchievableRateBits_def (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) :
    IsAchievableRateBits μ ρ D R = (∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
      ∃ C : BlockSourceCode α β M L, C.rateBits < R + ε ∧ C.IsAdmissible μ ρ (D + ε)) := (rfl)

/-- Characterization of `IsAchievableRateBits`. -/
@[simp] theorem isAchievableRateBits_iff (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) :
    IsAchievableRateBits μ ρ D R ↔ ∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
      ∃ C : BlockSourceCode α β M L, C.rateBits < R + ε ∧ C.IsAdmissible μ ρ (D + ε) := Iff.rfl

/-- Equivalence between operational achievability in bits and in nats. -/
theorem isAchievableRateBits_iff_isAchievableRateNats (μ : Measure α) (ρ : α → β → ℝ) (D R : ℝ) :
    IsAchievableRateBits μ ρ D R ↔ IsAchievableRateNats μ ρ D (R * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, L, hM, hL, C, hrate, hadm⟩ :=
      h (min ε (ε / Real.log 2)) (lt_min hε (div_pos hε hlog))
    rw [C.rateBits_eq_rateNats_div, div_lt_iff₀ hlog] at hrate
    have h2 := (mul_le_mul_of_nonneg_right (min_le_right ε (ε / Real.log 2)) hlog.le).trans_eq
      (div_mul_cancel₀ _ hlog.ne')
    exact ⟨M, L, hM, hL, C, by linarith, (BlockSourceCode.isAdmissible_iff ..).mpr
      (((BlockSourceCode.isAdmissible_iff ..).mp hadm).trans
        (ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (ε / Real.log 2)])))⟩
  · obtain ⟨M, L, hM, hL, C, hrate, hadm⟩ :=
      h (min ε (ε * Real.log 2)) (lt_min hε (mul_pos hε hlog))
    refine ⟨M, L, hM, hL, C, ?_, (BlockSourceCode.isAdmissible_iff ..).mpr
      (((BlockSourceCode.isAdmissible_iff ..).mp hadm).trans
        (ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (ε * Real.log 2)])))⟩
    rw [C.rateBits_eq_rateNats_div, div_lt_iff₀ hlog]; linarith [min_le_right ε (ε * Real.log 2)]

end AchievableRates

section DirectCodingHelpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma isProb_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_dist_pair {γ : Type*} [MeasurableSpace γ]
    {ρ : α → β → ℝ} (hρ : Measurable (Function.uncurry ρ))
    {f : γ → α} {g : γ → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z ↦ ρ (f z) (g z) :=
  hρ.comp (hf.prodMk hg)

private noncomputable def blockProd (π : Measure (α × β)) (L : ℕ) :
    Measure ((Fin L → α) × (Fin L → β)) :=
  (Measure.pi fun _ : Fin L ↦ π).map (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L))

private noncomputable def prodDensity (μ : Measure α) (π : Measure (α × β)) (L : ℕ)
    (p : (Fin L → α) × (Fin L → β)) : ℝ≥0∞ :=
  ∏ i : Fin L, π.rnDeriv (μ.prod π.snd) (p.1 i, p.2 i)

private def typicalSet (μ : Measure α) (ρ : α → β → ℝ) (π : Measure (α × β))
    (L : ℕ) (D' K : ℝ) : Set ((Fin L → α) × (Fin L → β)) :=
  {p | (L : ℝ)⁻¹ * ∑ i : Fin L, ρ (p.1 i) (p.2 i) ≤ D' ∧ prodDensity μ π L p ≤ ENNReal.ofReal K}

private noncomputable def tailCost (ρ : α → β → ℝ) (y₀ : β) (B : ℕ) (z : α) : ℝ≥0∞ :=
  {x : α | (B : ℝ) < ρ x y₀}.indicator (fun x ↦ ENNReal.ofReal (ρ x y₀)) z

private lemma measurable_prodDensity (μ : Measure α) (π : Measure (α × β)) (L : ℕ) :
    Measurable (prodDensity μ π L) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ (π.measurable_rnDeriv (μ.prod π.snd)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

private lemma measurableSet_typicalSet (μ : Measure α) {ρ : α → β → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (π : Measure (α × β)) (L : ℕ) (D' K : ℝ) :
    MeasurableSet (typicalSet μ ρ π L D' K) :=
  (measurableSet_le (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_dist_pair hρ ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd))) measurable_const).inter
    (measurableSet_le (measurable_prodDensity μ π L) measurable_const)

private lemma lintegral_avg_pi {L : ℕ} (hL : 0 < L) (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L, ∫⁻ x : Fin L → α, f (x i) ∂(Measure.pi fun _ : Fin L ↦ μ) =
      ∫⁻ z, f z ∂μ := by
  simp_rw [show ∀ i : Fin L, (∫⁻ x : Fin L → α, f (x i) ∂(Measure.pi fun _ : Fin L ↦ μ)) =
      ∫⁻ z, f z ∂μ from fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin L ↦ μ) i).lintegral_comp hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L), one_mul]

private lemma pow_one_sub_le_one_sub_add_exp {M : ℕ} {K u q : ℝ}
    (hK : 0 < K) (hu1 : u ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqu : q ≤ K * u) :
    (1 - u) ^ M ≤ (1 - q) + Real.exp (-((M : ℝ) / K)) := by
  have h2 : (1 - u) ^ M ≤ Real.exp (-(M : ℝ) * u) :=
    (pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) M).trans_eq
      (by rw [← Real.exp_natCast_mul]; ring_nf)
  have h3 : -(M : ℝ) * u ≤ -((M : ℝ) / K) * q := by
    have := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hK).mpr (by linarith) : q / K ≤ u) (Nat.cast_nonneg M)
    linarith [show (M : ℝ) * (q / K) = ((M : ℝ) / K) * q by ring]
  have h4 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-((M : ℝ) / K)))
    (sub_nonneg.mpr hq1) hq0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm q] at h4
  exact h2.trans ((Real.exp_le_exp.mpr h3).trans
    (h4.trans (by linarith [mul_le_of_le_one_left (Real.exp_nonneg (-((M : ℝ) / K))) hq1])))

private lemma map_infinitePi_projFin {γ : Type*} [MeasurableSpace γ]
    (π : Measure γ) [IsProbabilityMeasure π] (L : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ π).map (fun (ω : ℕ → γ) (i : Fin L) ↦ ω i) =
      Measure.pi fun _ : Fin L ↦ π := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let t : ℕ → Set γ := fun n ↦ if h : n < L then s ⟨n, h⟩ else Set.univ
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs),
    show (fun (ω : ℕ → γ) (i : Fin L) ↦ ω i) ⁻¹' Set.pi Set.univ s =
        Set.pi (Finset.range L : Set ℕ) t by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
      exact ⟨fun h n hn ↦ by simpa [hn] using h ⟨n, hn⟩ (Set.mem_univ _),
        fun h i _ ↦ by simpa [i.isLt] using h i.val i.isLt⟩,
    Measure.infinitePi_pi _ fun n hn ↦ by
      have hlt := Finset.mem_range.mp hn; simp [t, hlt, hs ⟨n, hlt⟩],
    ← Fin.prod_univ_eq_prod_range (fun n ↦ π (t n)) L]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt]

private lemma tendsto_avg_infinitePi_ae {γ : Type*} [MeasurableSpace γ]
    (π : Measure γ) [IsProbabilityMeasure π] {f : γ → ℝ}
    (hf : Measurable f) (hint : Integrable f π) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ π),
      Tendsto (fun L : ℕ ↦ (∑ i ∈ Finset.range L, f (ω i)) / (L : ℝ))
        atTop (𝓝 (∫ p, f p ∂π)) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ π
  have hmp (n : ℕ) : MeasurePreserving (Function.eval n) P π :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ π) n
  have hident (i : ℕ) : IdentDistrib (fun ω ↦ f (ω i)) (fun ω ↦ f (ω 0)) P P :=
    ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, (hf.comp (measurable_pi_apply 0)).aemeasurable,
      by change P.map (f ∘ Function.eval i) = P.map (f ∘ Function.eval 0)
         rw [← Measure.map_map hf (measurable_pi_apply i),
           ← Measure.map_map hf (measurable_pi_apply 0), (hmp i).map_eq, (hmp 0).map_eq]⟩
  have hint_eq : ∫ ω, f (ω 0) ∂P = ∫ p, f p ∂π := by
    rw [← (hmp 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable]
  simpa only [hint_eq] using ProbabilityTheory.strong_law_ae_real
    (fun (n : ℕ) (ω : ℕ → γ) ↦ f (ω n)) ((hmp 0).integrable_comp_of_integrable hint)
    (fun _ _ hij ↦ ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ π)).comp
      (fun _ ↦ f) (fun _ ↦ hf)).indepFun hij) hident

private lemma exists_tail_lintegral_lt (μ : Measure α)
    {ρ : α → β → ℝ} (hρ_meas : Measurable (Function.uncurry ρ))
    (hρ_nonneg : ∀ x y, 0 ≤ ρ x y) (y₀ : β) (hy₀_int : Integrable (fun x ↦ ρ x y₀) μ)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, (∫⁻ z, tailCost ρ y₀ B z ∂μ) < ENNReal.ofReal η := by
  have hg : Measurable fun x ↦ ρ x y₀ := measurable_dist_pair hρ_meas measurable_id measurable_const
  let F (n : ℕ) : α → ℝ := {z : α | (n : ℝ) < ρ z y₀}.indicator (fun x ↦ ρ x y₀)
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (hg.indicator (measurableSet_lt measurable_const hg)).aestronglyMeasurable
  have hFb (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ρ x y₀ := Filter.Eventually.of_forall fun x ↦ by
    dsimp only [F]; by_cases hx : (n : ℝ) < ρ x y₀ <;>
      simp [hx, Real.norm_of_nonneg (hρ_nonneg x y₀), hρ_nonneg x y₀]
  have htend : Tendsto (fun n : ℕ ↦ ∫ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence (fun x ↦ ρ x y₀)
      (f := fun _ ↦ (0 : ℝ)) hFm hy₀_int hFb (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge (ρ x y₀)
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
          Set.indicator_of_notMem (not_lt.mpr (hN.trans (Nat.cast_le.mpr hn))) _)
  obtain ⟨B, hB⟩ := (htend.eventually (Iio_mem_nhds hη)).exists
  refine ⟨B, ?_⟩
  rw [show tailCost ρ y₀ B = fun x ↦ ENNReal.ofReal (F B x) by
      ext x; dsimp only [tailCost, F]; by_cases hx : (B : ℝ) < ρ x y₀ <;> simp [hx],
    ← ofReal_integral_eq_lintegral_ofReal (hy₀_int.mono' (hFm B) (hFb B))
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [F]; by_cases hx : (B : ℝ) < ρ x y₀ <;> simp [hx, hρ_nonneg x y₀])]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hB

private noncomputable def firstMatchEncoder {M L : ℕ} (ρ : α → β → ℝ)
    (c : Fin M → (Fin L → β)) (D' : ℝ) (x : Fin L → α) : Fin (M + 1) := by
  classical
  exact if h : ∃ m : Fin M, (L : ℝ)⁻¹ * ∑ i : Fin L, ρ (x i) (c m i) ≤ D' then
    (Fin.find (fun m : Fin M ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, ρ (x i) (c m i) ≤ D') h).castSucc
  else Fin.last M

private lemma measurable_firstMatchEncoder {M L : ℕ} (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (c : Fin M → (Fin L → β)) (D' : ℝ) :
    Measurable (firstMatchEncoder ρ c D') := by
  classical
  let G (y : Fin L → β) : Set (Fin L → α) := {x | (L : ℝ)⁻¹ * ∑ i : Fin L, ρ (x i) (y i) ≤ D'}
  have hG (y : Fin L → β) : MeasurableSet (G y) :=
    measurableSet_le (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_dist_pair hρ_meas (measurable_pi_apply i) measurable_const)) measurable_const
  refine measurable_to_countable' fun k ↦ Fin.lastCases ?_ (fun m ↦ ?_) k
  · rw [show firstMatchEncoder ρ c D' ⁻¹' {Fin.last M} = ⋂ m : Fin M, (G (c m))ᶜ by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq, firstMatchEncoder, G]
      split_ifs with h
      · exact ⟨fun hc ↦ (Fin.castSucc_ne_last _ hc).elim,
          fun ha ↦ let ⟨m, hm⟩ := h; (ha m hm).elim⟩
      · simpa using h]
    exact MeasurableSet.iInter fun m ↦ (hG (c m)).compl
  · rw [show firstMatchEncoder ρ c D' ⁻¹' {m.castSucc} =
        G (c m) ∩ ⋂ j : {j : Fin M // j < m}, (G (c j.val))ᶜ by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall, firstMatchEncoder, G]
      split_ifs with h
      · rw [Fin.castSucc_inj, Fin.find_eq_iff]
      · exact ⟨fun hc ↦ ((Fin.castSucc_ne_last m).symm hc).elim,
          fun ⟨hg, _⟩ ↦ (h ⟨m, hg⟩).elim⟩]
    exact (hG (c m)).inter (MeasurableSet.iInter fun j ↦ (hG (c j.val)).compl)

private lemma fst_blockProd {L : ℕ} (π : Measure (α × β)) [IsProbabilityMeasure π]
    (μ : Measure α) [IsProbabilityMeasure μ] (hfst : π.fst = μ) :
    (blockProd π L).fst = Measure.pi fun _ : Fin L ↦ μ := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L)
  rw [blockProd, Measure.fst, Measure.map_map measurable_fst e.measurable]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_fst.comp e.measurable) (MeasurableSet.univ_pi hs),
    show (Prod.fst ∘ e) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i : Fin L ↦ s i ×ˢ (Set.univ : Set β) by
      ext z; simp [e, MeasurableEquiv.arrowProdEquivProdArrow], Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hfst, Measure.fst_apply (hs i), Set.prod_univ]

private lemma blockSourceCode_expectedDistortion_eq_lintegral {M L : ℕ} (hL : 0 < L)
    (C : BlockSourceCode α β M L) (μ : Measure α) (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y) :
    C.expectedDistortion μ ρ =
      ∫⁻ x, ENNReal.ofReal ((L : ℝ)⁻¹ * ∑ i : Fin L, ρ (x i) (C.reconstruct x i))
        ∂(Measure.pi fun _ : Fin L ↦ μ) := by
  let μL := Measure.pi fun _ : Fin L ↦ μ
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hm (i : Fin L) :
      Measurable fun x : Fin L → α ↦ ENNReal.ofReal (ρ (x i) (C.reconstruct x i)) :=
    ENNReal.measurable_ofReal.comp (measurable_dist_pair hρ_meas
      (measurable_pi_apply i) ((measurable_pi_apply i).comp C.measurable_reconstruct))
  rw [BlockSourceCode.expectedDistortion_def]
  change (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L,
      RateDistortion.expectedDistortion ρ (μL.map fun x ↦ (x i, C.reconstruct x i)) = _
  simp_rw [expectedDistortion_def, show ∀ i : Fin L,
      (∫⁻ p, ENNReal.ofReal (ρ p.1 p.2) ∂(μL.map fun x ↦ (x i, C.reconstruct x i))) =
        ∫⁻ x, ENNReal.ofReal (ρ (x i) (C.reconstruct x i)) ∂μL from fun i ↦
    lintegral_map (ENNReal.measurable_ofReal.comp (measurable_dist_pair hρ_meas
      measurable_fst measurable_snd))
      ((measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp C.measurable_reconstruct))]
  rw [← lintegral_finsetSum Finset.univ fun i _ ↦ hm i,
    ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hm i)]
  exact lintegral_congr fun x ↦ by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hL_pos.le), ENNReal.ofReal_inv_of_pos hL_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hρ_nonneg (x i) _]

private lemma blockProd_eq_withDensity {L : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (π : Measure (α × β)) [IsProbabilityMeasure π] (hac : π ≪ μ.prod π.snd) :
    blockProd π L =
      ((Measure.pi fun _ : Fin L ↦ μ).prod (Measure.pi fun _ : Fin L ↦ π.snd)).withDensity
        (prodDensity μ π L) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L)
  have hwd : (μ.prod π.snd).withDensity (π.rnDeriv (μ.prod π.snd)) = π :=
    Measure.withDensity_rnDeriv_eq π (μ.prod π.snd) hac
  have : ∀ _ : Fin L, SigmaFinite ((μ.prod π.snd).withDensity (π.rnDeriv (μ.prod π.snd))) :=
    fun _ ↦ by rw [hwd]; infer_instance
  have hpi_wd : Measure.pi (fun _ : Fin L ↦ π) =
      (Measure.pi fun _ : Fin L ↦ μ.prod π.snd).withDensity
        (fun z ↦ ∏ i : Fin L, π.rnDeriv (μ.prod π.snd) (z i)) := by
    simpa only [hwd] using TauCeti.pi_withDensity (fun _ : Fin L ↦ μ.prod π.snd)
      (fun _ ↦ π.measurable_rnDeriv (μ.prod π.snd))
  rw [blockProd, hpi_wd, MeasurableEquiv.map_withDensity e,
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow α β (Fin L)
      (fun _ ↦ μ) (fun _ ↦ π.snd)).map_eq]; rfl

private lemma coupling_randomCoding_step
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y) (y₀ : β)
    (π : Measure (α × β)) [IsProbabilityMeasure π] (hfst : π.fst = μ) (hac : π ≪ μ.prod π.snd)
    {D' K : ℝ} (hK : 0 < K) {L M : ℕ} (hL : 0 < L) (B : ℕ) {bound : ℝ≥0∞}
    (hbound : ENNReal.ofReal D' +
        ENNReal.ofReal (B : ℝ) * blockProd π L ((typicalSet μ ρ π L D' K)ᶜ) +
        (∫⁻ z, tailCost ρ y₀ B z ∂μ) +
        ENNReal.ofReal (Real.exp (-((M : ℝ) / K))) * (∫⁻ z, ENNReal.ofReal (ρ z y₀) ∂μ) < bound) :
    ∃ C : BlockSourceCode α β (M + 1) L, C.expectedDistortion μ ρ ≤ bound := by
  classical
  let μL := Measure.pi fun _ : Fin L ↦ μ; let νL := Measure.pi fun _ : Fin L ↦ π.snd
  let πL := blockProd π L; let RL := prodDensity μ π L; let AL := typicalSet μ ρ π L D' K
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hRL_meas : Measurable RL := measurable_prodDensity μ π L
  have hAL_meas : MeasurableSet AL := measurableSet_typicalSet μ hρ_meas π L D' K
  have hπL_density : πL = (μL.prod νL).withDensity RL := blockProd_eq_withDensity μ π hac
  have hπL_fst : πL.fst = μL := fst_blockProd π μ hfst
  have hmarg_one : ∀ᵐ x ∂μL, ∫⁻ y, RL (x, y) ∂νL = 1 :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hRL_meas.lintegral_prod_right' measurable_const
      fun s hs _ ↦ by
        rw [show ∫⁻ x in s, (∫⁻ y, RL (x, y) ∂νL) ∂μL = ∫⁻ p in s ×ˢ Set.univ, RL p ∂(μL.prod νL) by
            rw [← Measure.restrict_prod_eq_prod_univ, ← lintegral_prod RL hRL_meas.aemeasurable],
          ← withDensity_apply _ (hs.prod MeasurableSet.univ), ← hπL_density,
          Set.prod_univ, ← Measure.fst_apply hs, hπL_fst, setLIntegral_const, one_mul]
  let gL (x : Fin L → α) : ℝ≥0∞ := ENNReal.ofReal ((L : ℝ)⁻¹ * ∑ i : Fin L, ρ (x i) y₀)
  have hgL_meas : Measurable gL := ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_dist_pair hρ_meas (measurable_pi_apply i) measurable_const))
  let νLM := Measure.pi fun _ : Fin M ↦ νL
  let F (c : Fin M → (Fin L → β)) : ℝ≥0∞ := ENNReal.ofReal D' +
    ∫⁻ x, gL x * ∏ m : Fin M, (ALᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, c m) ∂μL
  have hcode_le (c : Fin M → (Fin L → β)) :
      ∃ C : BlockSourceCode α β (M + 1) L, C.expectedDistortion μ ρ ≤ F c := by
    let C : BlockSourceCode α β (M + 1) L :=
      ⟨firstMatchEncoder ρ c D', Fin.lastCases (fun _ ↦ y₀) c,
        measurable_firstMatchEncoder ρ hρ_meas c D'⟩
    refine ⟨C, ?_⟩
    rw [blockSourceCode_expectedDistortion_eq_lintegral hL C μ ρ hρ_meas hρ_nonneg]
    refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal D' +
        gL x * ∏ m : Fin M, (ALᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, c m)) fun x ↦ ?_).trans_eq
      (by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one])
    rw [C.reconstruct_apply]; dsimp only [C, firstMatchEncoder]
    split_ifs with h
    · rw [Fin.lastCases_castSucc]
      exact (ENNReal.ofReal_le_ofReal (Fin.find_spec h)).trans le_self_add
    · rw [Fin.lastCases_last, Finset.prod_eq_one fun m _ ↦ by
        simp [show (x, c m) ∈ ALᶜ from fun hmem ↦ h ⟨m, hmem.1⟩], mul_one]; exact le_add_self
  have hint_F : ∫⁻ c, F c ∂νLM =
      ENNReal.ofReal D' + ∫⁻ x, gL x * (νL {y | (x, y) ∉ AL}) ^ M ∂μL := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; congr 1
    rw [lintegral_lintegral_swap ((hgL_meas.comp measurable_snd).mul
      (Finset.measurable_prod Finset.univ fun m _ ↦ measurable_const.indicator
        (hAL_meas.compl.preimage (measurable_snd.prodMk
          ((measurable_pi_apply m).comp measurable_fst))))).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hsect : MeasurableSet {y : Fin L → β | (x, y) ∉ AL} :=
      hAL_meas.compl.preimage (measurable_const.prodMk measurable_id)
    have hfactor (m : Fin M) :
        Measurable fun y : Fin L → β ↦ (ALᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) :=
      measurable_const.indicator hsect
    have hprod_c : Measurable fun c : Fin M → (Fin L → β) ↦
        ∏ m : Fin M, (ALᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, c m) :=
      Finset.measurable_prod Finset.univ fun m _ ↦ (hfactor m).comp (measurable_pi_apply m)
    rw [lintegral_const_mul _ hprod_c,
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin M ↦ νL) hfactor,
      show (∫⁻ y, (ALᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂νL) = νL {y | (x, y) ∉ AL} by
        rw [show (fun y ↦ (ALᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            {y : Fin L → β | (x, y) ∉ AL}.indicator (1 : (Fin L → β) → ℝ≥0∞) by
            ext y; by_cases hy : (x, y) ∈ AL <;> simp [hy], lintegral_indicator_one hsect],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_ae : ∀ᵐ x ∂μL, (νL {y | (x, y) ∉ AL}) ^ M ≤
      (∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL) + ENNReal.ofReal (Real.exp (-((M : ℝ) / K))) := by
    filter_upwards [hmarg_one] with x hx1
    let S := {y : Fin L → β | (x, y) ∈ AL}; let qA := ∫⁻ y, AL.indicator RL (x, y) ∂νL
    let qAc := ∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL
    have hsect : MeasurableSet S := hAL_meas.preimage (measurable_const.prodMk measurable_id)
    have hsum_q : qA + qAc = 1 := by
      have hmA : Measurable fun y : Fin L → β ↦ AL.indicator RL (x, y) :=
        (hRL_meas.indicator hAL_meas).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_add_left hmA]
      simpa only [show ∀ y, AL.indicator RL (x, y) + (ALᶜ).indicator RL (x, y) = RL (x, y) from
        fun y ↦ by by_cases hy : (x, y) ∈ AL <;> simp [hy]] using hx1
    have hqA_le1 : qA ≤ 1 := hsum_q ▸ le_self_add
    have hqA_nt : qA ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqA_le1
    have hqAc_nt : qAc ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hsum_q ▸ le_add_self)
    have hu_nt : νL S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have hu1 : (νL S).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hq1 : qA.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hqA_le1
    have hqu : qA.toReal ≤ K * (νL S).toReal := by
      have hq_le_Ku : qA ≤ ENNReal.ofReal K * νL S := by
        refine (lintegral_mono (g := S.indicator (fun _ ↦ ENNReal.ofReal K)) fun y ↦ ?_).trans_eq
          (by rw [lintegral_indicator hsect, setLIntegral_const])
        by_cases hy : (x, y) ∈ AL
        · have hy' : y ∈ S := hy; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']; exact hy.2
        · simp [S, hy]
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_nt) hq_le_Ku
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at h
    calc (νL {y | (x, y) ∉ AL}) ^ M = ENNReal.ofReal ((1 - (νL S).toReal) ^ M) := by
          rw [show νL {y | (x, y) ∉ AL} = ENNReal.ofReal (1 - (νL S).toReal) by
              change νL Sᶜ = _; rw [prob_compl_eq_one_sub hsect,
                ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
                ENNReal.ofReal_toReal hu_nt], ENNReal.ofReal_pow (sub_nonneg.mpr hu1)]
      _ ≤ ENNReal.ofReal ((1 - qA.toReal) + Real.exp (-((M : ℝ) / K))) := ENNReal.ofReal_le_ofReal
          (pow_one_sub_le_one_sub_add_exp (M := M) hK hu1 ENNReal.toReal_nonneg hq1 hqu)
      _ = qAc + ENNReal.ofReal (Real.exp (-((M : ℝ) / K))) := by
          have h := congrArg ENNReal.toReal hsum_q
          rw [ENNReal.toReal_add hqA_nt hqAc_nt, ENNReal.toReal_one] at h
          rw [ENNReal.ofReal_add (sub_nonneg.mpr hq1) (Real.exp_nonneg _),
            show 1 - qA.toReal = qAc.toReal by linarith, ENNReal.ofReal_toReal hqAc_nt]
  have hgL_eq (x : Fin L → α) : gL x = (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L, ENNReal.ofReal (ρ (x i) y₀) := by
    dsimp only [gL]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hL_pos.le), ENNReal.ofReal_inv_of_pos hL_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hρ_nonneg (x i) y₀]
  have hgL_int : ∫⁻ x, gL x ∂μL = ∫⁻ z, ENNReal.ofReal (ρ z y₀) ∂μ := by
    have hm (i : Fin L) : Measurable fun x : Fin L → α ↦ ENNReal.ofReal (ρ (x i) y₀) :=
      ENNReal.measurable_ofReal.comp
        (measurable_dist_pair hρ_meas (measurable_pi_apply i) measurable_const)
    simp_rw [hgL_eq]
    rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hm i),
      lintegral_finsetSum Finset.univ fun i _ ↦ hm i]
    exact lintegral_avg_pi hL μ (ENNReal.measurable_ofReal.comp
      (measurable_dist_pair hρ_meas measurable_id measurable_const))
  have hfail_bound : ∫⁻ x, gL x * (∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL) ∂μL ≤
      ENNReal.ofReal (B : ℝ) * πL (ALᶜ) + ∫⁻ z, tailCost ρ y₀ B z ∂μ := by
    have htonelli : ∫⁻ x, gL x * (∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL) ∂μL =
        ∫⁻ p, (ALᶜ).indicator (fun p ↦ gL p.1) p ∂πL := by
      simp_rw [show ∀ x : Fin L → α, gL x * (∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL) =
          ∫⁻ y, (ALᶜ).indicator (fun p ↦ gL p.1) (x, y) * RL (x, y) ∂νL from fun x ↦ by
        have hmAc : Measurable fun y : Fin L → β ↦ (ALᶜ).indicator RL (x, y) :=
          (hRL_meas.indicator hAL_meas.compl).comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul _ hmAc]
        exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ ALᶜ <;> simp [hy]]
      have hm_ind : Measurable fun p : (Fin L → α) × (Fin L → β) ↦
          (ALᶜ).indicator (fun q ↦ gL q.1) p :=
        (hgL_meas.comp measurable_fst).indicator hAL_meas.compl
      rw [← lintegral_prod (fun p ↦ (ALᶜ).indicator (fun q ↦ gL q.1) p * RL p)
        (hm_ind.mul hRL_meas).aemeasurable, hπL_density,
        lintegral_withDensity_eq_lintegral_mul _ hRL_meas hm_ind]
      exact lintegral_congr fun p ↦ mul_comm _ _
    have htail_meas : Measurable (tailCost ρ y₀ B) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_dist_pair hρ_meas measurable_id measurable_const)).indicator
        (measurableSet_lt measurable_const
          (measurable_dist_pair hρ_meas measurable_id measurable_const))
    have hti (i : Fin L) : Measurable fun p : (Fin L → α) × (Fin L → β) ↦ tailCost ρ y₀ B (p.1 i) :=
      htail_meas.comp ((measurable_pi_apply i).comp measurable_fst)
    rw [htonelli]
    refine (lintegral_mono (g := fun p ↦ (ALᶜ).indicator (fun _ ↦ ENNReal.ofReal (B : ℝ)) p +
        (L : ℝ≥0∞)⁻¹ * ∑ i : Fin L, tailCost ρ y₀ B (p.1 i)) fun p ↦ ?_).trans_eq ?_
    · dsimp only; by_cases hp : p ∈ ALᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hgL_eq]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun i : Fin L ↦
          ENNReal.ofReal (B : ℝ) + tailCost ρ y₀ B (p.1 i)) fun i _ ↦ ?_) bot_le).trans_eq (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L),
            one_mul])
        dsimp only [tailCost]; by_cases hlt : (B : ℝ) < ρ (p.1 i) y₀
        · rw [Set.indicator_of_mem hlt]; exact le_add_self
        · rw [Set.indicator_of_notMem hlt, add_zero]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hlt)
      · rw [Set.indicator_of_notMem hp]; exact bot_le
    · rw [lintegral_add_left (measurable_const.indicator hAL_meas.compl),
        lintegral_indicator hAL_meas.compl, setLIntegral_const,
        lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hti i),
        lintegral_finsetSum Finset.univ fun i _ ↦ hti i]
      simp_rw [show ∀ i : Fin L, (∫⁻ p, tailCost ρ y₀ B (p.1 i) ∂πL) =
          ∫⁻ x, tailCost ρ y₀ B (x i) ∂μL from fun i ↦ by
        rw [← hπL_fst]; exact (lintegral_map (htail_meas.comp
          (measurable_pi_apply i : Measurable fun x : Fin L → α ↦ x i)) measurable_fst).symm]
      rw [lintegral_avg_pi hL μ htail_meas]
  have havg_lt : ∫⁻ c, F c ∂νLM < bound := by
    have hstep1 : ∫⁻ x, gL x * (νL {y | (x, y) ∉ AL}) ^ M ∂μL ≤
        (∫⁻ x, gL x * (∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL) ∂μL) +
          ENNReal.ofReal (Real.exp (-((M : ℝ) / K))) * (∫⁻ z, ENNReal.ofReal (ρ z y₀) ∂μ) := by
      have hm1 : Measurable fun x ↦ gL x * ∫⁻ y, (ALᶜ).indicator RL (x, y) ∂νL :=
        hgL_meas.mul ((hRL_meas.indicator hAL_meas.compl).lintegral_prod_right')
      rw [← hgL_int]
      refine (lintegral_mono_ae (hpow_ae.mono fun x hx ↦ by
        simpa [mul_add] using mul_le_mul_of_nonneg_left hx bot_le)).trans_eq ?_
      rw [lintegral_add_left hm1, lintegral_mul_const _ hgL_meas, mul_comm]
    exact ((hint_F ▸ add_le_add le_rfl (hstep1.trans (add_le_add hfail_bound le_rfl))).trans_eq
      (by ac_rfl)).trans_lt hbound
  have ⟨c, hc⟩ : ∃ c : Fin M → (Fin L → β), F c ≤ bound := by
    by_contra! hall
    exact not_lt_of_ge ((by rw [lintegral_const, measure_univ, mul_one] :
      bound = ∫⁻ _ : Fin M → (Fin L → β), bound ∂νLM).trans_le
      (lintegral_mono fun c ↦ (hall c).le)) havg_lt
  obtain ⟨C, hC⟩ := hcode_le c; exact ⟨C, hC.trans hc⟩

private lemma tendsto_typicalCompl_zero (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y)
    (π : Measure (α × β)) [IsProbabilityMeasure π] (hfst : π.fst = μ) {D : ℝ} (hD : 0 ≤ D)
    (hdist : expectedDistortion ρ π ≤ ENNReal.ofReal D)
    (hmi_ne_top : mutualInfo π ≠ ∞) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    Tendsto (fun L : ℕ ↦ (blockProd π L ((typicalSet μ ρ π L (D + δ)
      (Real.exp ((L : ℝ) * ((mutualInfo π).toReal + γ))))ᶜ)).toReal) atTop (𝓝 0) := by
  let P0 := μ.prod π.snd; let P := Measure.infinitePi fun _ : ℕ ↦ π
  have ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp
    (by simpa [mutualInfo_def, hfst, P0] using hmi_ne_top : klDiv π P0 ≠ ∞)
  have hI0_eq : ∫ p, llr π P0 p ∂π = (mutualInfo π).toReal := by
    rw [mutualInfo_def, hfst]; exact (toReal_klDiv_of_measure_eq hac (by simp)).symm
  have hρ_int : Integrable (Function.uncurry ρ) π := ⟨hρ_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (∫⁻ p, ‖Function.uncurry ρ p‖ₑ ∂π) = expectedDistortion ρ π by
      rw [expectedDistortion_def]
      exact lintegral_congr fun p ↦ Real.eNorm_eq_ofReal (hρ_nonneg p.1 p.2)]
    exact hdist.trans_lt ENNReal.ofReal_lt_top⟩
  have hρ_exp_le : ∫ p, Function.uncurry ρ p ∂π ≤ D := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
    rwa [ENNReal.toReal_ofReal hD, toReal_expectedDistortion_of_integrable hρ_nonneg hρ_int] at h2
  have hr_exp_pi : ∀ᵐ p ∂π, π.rnDeriv P0 p = ENNReal.ofReal (Real.exp (llr π P0 p)) := by
    filter_upwards [exp_llr_of_ac π P0 hac, hac (π.rnDeriv_lt_top P0)] with p hexp hlt
    rw [hexp, ENNReal.ofReal_toReal hlt.ne]
  have hr_exp_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
      π.rnDeriv P0 (ω n) = ENNReal.ofReal (Real.exp (llr π P0 (ω n))) :=
    ae_all_iff.mpr fun n ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ π) n).quasiMeasurePreserving.ae hr_exp_pi
  let E (L : ℕ) : Set (ℕ → α × β) :=
    (fun ω ↦ MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L) (fun i : Fin L ↦ ω i)) ⁻¹'
      (typicalSet μ ρ π L (D + δ) (Real.exp ((L : ℝ) * ((mutualInfo π).toReal + γ))))ᶜ
  have hE_meas (L : ℕ) : MeasurableSet (E L) :=
    (measurableSet_typicalSet μ hρ_meas π L _ _).compl.preimage
      ((MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L)).measurable.comp (by fun_prop))
  have htend_int :
      Tendsto (fun L : ℕ ↦ ∫ ω, (E L).indicator (1 : (ℕ → α × β) → ℝ) ω ∂P) atTop (𝓝 0) := by
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ : ℕ → α × β ↦ (1 : ℝ)) (f := fun _ ↦ (0 : ℝ))
      (F := fun L ↦ (E L).indicator (1 : (ℕ → α × β) → ℝ))
      (fun L ↦ (measurable_const.indicator (hE_meas L)).aestronglyMeasurable) (integrable_const 1)
      (fun L ↦ Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E L <;> simp [hω]) (by
        filter_upwards [tendsto_avg_infinitePi_ae π hρ_meas hρ_int,
          tendsto_avg_infinitePi_ae π (measurable_llr π P0) hllr_int,
          hr_exp_all] with ω hω_ρ hω_llr hω_r
        have hev1 := hω_ρ.eventually
          (Iio_mem_nhds (by linarith : ∫ p, Function.uncurry ρ p ∂π < D + δ))
        rw [hI0_eq] at hω_llr
        have hev2 := hω_llr.eventually
          (Iio_mem_nhds (by linarith : (mutualInfo π).toReal < (mutualInfo π).toReal + γ))
        refine tendsto_const_nhds.congr' ((hev1.and (hev2.and (eventually_gt_atTop 0))).mono
          fun L ⟨h1, h2, h3⟩ ↦ (Set.indicator_of_notMem (by
            simp only [E, typicalSet, prodDensity, Set.mem_preimage, Set.mem_compl_iff, not_not,
              Set.mem_ofPred_eq]
            refine ⟨by simpa [MeasurableEquiv.arrowProdEquivProdArrow, Function.uncurry,
                Fin.sum_univ_eq_sum_range (fun n ↦ ρ (ω n).1 (ω n).2) L, div_eq_inv_mul]
                using h1.le, ?_⟩
            have hsum_llr :
                ∑ i : Fin L, llr π P0 (ω i) ≤ (L : ℝ) * ((mutualInfo π).toReal + γ) := by
              rw [Fin.sum_univ_eq_sum_range (fun n ↦ llr π P0 (ω n)) L]
              exact ((div_le_iff₀ (Nat.cast_pos.mpr h3)).mp h2.le).trans_eq (mul_comm _ _)
            have hprod_eq : (∏ i : Fin L, π.rnDeriv (μ.prod π.snd) (ω i)) =
                ENNReal.ofReal (Real.exp (∑ i : Fin L, llr π P0 (ω i))) := by
              simp_rw [show ∀ i : Fin L, π.rnDeriv (μ.prod π.snd) (ω i) =
                ENNReal.ofReal (Real.exp (llr π P0 (ω i))) from fun i ↦ hω_r i.val]
              rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), Real.exp_sum]
            simpa [MeasurableEquiv.arrowProdEquivProdArrow, hprod_eq] using
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum_llr)) _).symm))
  refine htend_int.congr fun L ↦ ?_
  rw [integral_indicator_one (hE_meas L), Measure.real]; congr 1
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L)
  have hproj : Measurable (fun (ω : ℕ → α × β) (i : Fin L) ↦ ω i) := by fun_prop
  rw [show blockProd π L = P.map (e ∘ fun ω i ↦ ω i) by
      rw [blockProd, ← Measure.map_map e.measurable hproj, map_infinitePi_projFin π L],
    Measure.map_apply (e.measurable.comp hproj) (measurableSet_typicalSet μ hρ_meas π L _ _).compl]
  rfl

end DirectCodingHelpers

section DirectCodingTheorem

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Shannon–Berger Direct Rate–Distortion Coding Theorem (nats)**: for any memoryless source `μ`
with measurable nonnegative distortion `ρ` admitting an integrable reference reconstruction symbol
`y₀` and any `D ≥ 0` with `rateDistortion μ ρ D ≠ ∞`, for every `ε > 0` there exist `M, L ≥ 1` and
an `(M, L)` block source code with rate strictly below `(rateDistortion μ ρ D).toReal + ε` that is
`(D + ε)`-admissible. -/
theorem exists_blockSourceCode_rateNats_lt_and_isAdmissible
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y)
    (href : ∃ y₀ : β, Integrable (fun x ↦ ρ x y₀) μ)
    {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hfin : rateDistortion μ ρ D ≠ ∞) :
    ∃ M L : ℕ, 0 < M ∧ 0 < L ∧ ∃ C : BlockSourceCode α β M L,
      C.rateNats < (rateDistortion μ ρ D).toReal + ε ∧ C.IsAdmissible μ ρ (D + ε) := by
  obtain ⟨y₀, hy₀_int⟩ := href
  have hlt : rateDistortion μ ρ D < rateDistortion μ ρ D + ENNReal.ofReal (ε / 4) :=
    ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  conv_lhs at hlt => rw [rateDistortion_def]
  simp only [iInf_lt_iff] at hlt
  rcases hlt with ⟨π, hπ_prob, hfst, hdist, hmi_lt⟩
  have htop : rateDistortion μ ρ D + ENNReal.ofReal (ε / 4) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
  have hmi_ne_top : mutualInfo π ≠ ∞ := ne_top_of_le_ne_top htop hmi_lt.le
  have hac : π ≪ μ.prod π.snd := by
    rw [mutualInfo_def, hfst, klDiv_ne_top_iff] at hmi_ne_top; exact hmi_ne_top.1
  let I₀ := (mutualInfo π).toReal; let D₀ := ∫ z, ρ z y₀ ∂μ
  let δ := ε / 2; let γ := ε / 4; let Rtar := I₀ + 2 * γ
  have hI0_le : I₀ ≤ (rateDistortion μ ρ D).toReal + ε / 4 := by
    have h := ENNReal.toReal_mono htop hmi_lt.le
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h
  obtain ⟨B, hB⟩ := exists_tail_lintegral_lt μ hρ_meas hρ_nonneg y₀ hy₀_int
    (by linarith : (0 : ℝ) < ε / 6)
  have hD0_nonneg : 0 ≤ D₀ := integral_nonneg fun z ↦ hρ_nonneg z y₀
  have hD0_lint : (∫⁻ z, ENNReal.ofReal (ρ z y₀) ∂μ) = ENNReal.ofReal D₀ :=
    (ofReal_integral_eq_lintegral_ofReal hy₀_int
      (Filter.Eventually.of_forall fun z ↦ hρ_nonneg z y₀)).symm
  have hRtar_pos : 0 < Rtar := by
    dsimp only [Rtar, γ]; linarith [ENNReal.toReal_nonneg (a := mutualInfo π)]
  let KL (L : ℕ) := Real.exp ((L : ℝ) * (I₀ + γ))
  let ML (L : ℕ) := Nat.floor (Real.exp ((L : ℝ) * Rtar))
  let AL (L : ℕ) := typicalSet μ ρ π L (D + δ) (KL L)
  have hev_typ : ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (B : ℝ) * blockProd π L (AL L)ᶜ < ENNReal.ofReal (ε / 6) := by
    filter_upwards [(tendsto_typicalCompl_zero μ ρ hρ_meas hρ_nonneg π hfst hD hdist hmi_ne_top
      (by positivity : 0 < δ) (by positivity : 0 < γ)).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 6) / ((B : ℝ) + 1)))] with L hL
    have : IsProbabilityMeasure (blockProd π L) :=
      isProb_map (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin L)).measurable.aemeasurable
    have h2 := mul_lt_mul_of_pos_left hL (by positivity : (0 : ℝ) < (B : ℝ) + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (blockProd π L) (AL L)ᶜ),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg B)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg).trans_lt h2)
  have hev_exp : ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-((ML L : ℝ) / KL L))) * ENNReal.ofReal D₀ <
        ENNReal.ofReal (ε / 6) := by
    have htend_e : Tendsto (fun L : ℕ ↦ Real.exp (1 - Real.exp ((L : ℝ) * γ)) * D₀)
        atTop (𝓝 0) := by
      have hγ : 0 < γ := by positivity
      simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot
        (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp
          (Tendsto.atTop_mul_const hγ tendsto_natCast_atTop_atTop))))).mul_const D₀
    filter_upwards [htend_e.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with L hL_e
    have hKL_ge1 : 1 ≤ KL L := Real.one_le_exp
      (mul_nonneg (Nat.cast_nonneg L) (by linarith [ENNReal.toReal_nonneg (a := mutualInfo π)]))
    have hratio : Real.exp ((L : ℝ) * γ) - 1 ≤ (ML L : ℝ) / KL L := by
      have hdiv : Real.exp ((L : ℝ) * Rtar) / KL L = Real.exp ((L : ℝ) * γ) := by
        dsimp only [KL, Rtar]; rw [← Real.exp_sub]; congr 1; ring
      calc Real.exp ((L : ℝ) * γ) - 1 ≤ Real.exp ((L : ℝ) * γ) - 1 / KL L := by
            linarith [(div_le_one (Real.exp_pos _)).mpr hKL_ge1]
        _ = (Real.exp ((L : ℝ) * Rtar) - 1) / KL L := by rw [sub_div, hdiv]
        _ ≤ (ML L : ℝ) / KL L :=
          div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hD0_nonneg).trans_lt hL_e)
  have hev_rate : ∀ᶠ L : ℕ in atTop, Real.log 2 / (L : ℝ) < ε / 4 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (by positivity))
  obtain ⟨L, hL_pos_nat, hL_typ, hL_exp, hL_rate⟩ :=
    ((eventually_gt_atTop 0).and (hev_typ.and (hev_exp.and hev_rate))).exists
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos_nat
  obtain ⟨C, hC_dist⟩ := coupling_randomCoding_step μ ρ hρ_meas hρ_nonneg y₀ π hfst hac
    (D' := D + δ) (K := KL L) (Real.exp_pos _) hL_pos_nat B (bound := ENNReal.ofReal (D + ε)) (by
      rw [hD0_lint, show ENNReal.ofReal (D + ε) = ENNReal.ofReal (D + δ) + ENNReal.ofReal (ε / 6) +
          ENNReal.ofReal (ε / 6) + ENNReal.ofReal (ε / 6) by
        rw [← ENNReal.ofReal_add (by dsimp only [δ]; linarith) (by positivity),
          ← ENNReal.ofReal_add (by dsimp only [δ]; linarith) (by positivity),
          ← ENNReal.ofReal_add (by dsimp only [δ]; linarith) (by positivity)]
        congr 1; dsimp only [δ]; ring]
      exact ENNReal.add_lt_add
        (ENNReal.add_lt_add (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hL_typ) hB) hL_exp)
  refine ⟨ML L + 1, L, Nat.succ_pos _, hL_pos_nat, C, ?_,
    (BlockSourceCode.isAdmissible_iff C μ ρ (D + ε)).mpr hC_dist⟩
  rw [BlockSourceCode.rateNats_def]
  have hlog_le : Real.log ((ML L + 1 : ℕ) : ℝ) ≤ Real.log 2 + (L : ℝ) * Rtar :=
    (Real.log_le_log (by positivity) (by
      push_cast; linarith [Nat.floor_le (Real.exp_nonneg ((L : ℝ) * Rtar)),
        Real.one_le_exp (mul_nonneg hL_pos.le hRtar_pos.le)] :
      ((ML L + 1 : ℕ) : ℝ) ≤ 2 * Real.exp ((L : ℝ) * Rtar))).trans_eq
      (by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp])
  calc Real.log ((ML L + 1 : ℕ) : ℝ) / (L : ℝ)
      ≤ (Real.log 2 + (L : ℝ) * Rtar) / (L : ℝ) := div_le_div_of_nonneg_right hlog_le hL_pos.le
    _ = Real.log 2 / (L : ℝ) + Rtar := by rw [add_div, mul_div_cancel_left₀ Rtar hL_pos.ne']
    _ < (rateDistortion μ ρ D).toReal + ε := by dsimp only [Rtar, γ]; linarith

/-- **Shannon–Berger Direct Rate–Distortion Coding Theorem (bits)**: bit-rate counterpart of
`exists_blockSourceCode_rateNats_lt_and_isAdmissible`. -/
theorem exists_blockSourceCode_rateBits_lt_and_isAdmissible
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y)
    (href : ∃ y₀ : β, Integrable (fun x ↦ ρ x y₀) μ)
    {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hfin : rateDistortionBits μ ρ D ≠ ∞) :
    ∃ M L : ℕ, 0 < M ∧ 0 < L ∧ ∃ C : BlockSourceCode α β M L,
      C.rateBits < (rateDistortionBits μ ρ D).toReal + ε ∧ C.IsAdmissible μ ρ (D + ε) := by
  have hfin_nats : rateDistortion μ ρ D ≠ ∞ := fun htop ↦
    hfin (by rw [rateDistortionBits_def, htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top])
  exact ((isAchievableRateBits_iff_isAchievableRateNats μ ρ D _).mpr fun η hη ↦ by
    rw [toReal_rateDistortionBits, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    exact exists_blockSourceCode_rateNats_lt_and_isAdmissible
      μ ρ hρ_meas hρ_nonneg href hD hη hfin_nats) ε hε

end DirectCodingTheorem

section OperationalCharacterization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
  (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y)
  (href : ∃ y₀ : β, Integrable (fun x ↦ ρ x y₀) μ)

include hρ_meas hρ_nonneg href

/-- Every rate at least `(rateDistortion μ ρ D).toReal` is operationally achievable at `D` whenever
`rateDistortion μ ρ D ≠ ∞` and an integrable reference reproduction symbol exists. -/
theorem isAchievableRateNats_of_ge {D R : ℝ} (hD : 0 ≤ D) (hfin : rateDistortion μ ρ D ≠ ∞)
    (hR : (rateDistortion μ ρ D).toReal ≤ R) : IsAchievableRateNats μ ρ D R := fun _ hε ↦ by
  obtain ⟨M, L, hM, hL, C, hrate, hadm⟩ :=
    exists_blockSourceCode_rateNats_lt_and_isAdmissible μ ρ hρ_meas hρ_nonneg href hD hε hfin
  exact ⟨M, L, hM, hL, C, lt_of_lt_of_le hrate (by linarith), hadm⟩

/-- **Operational Rate–Distortion Coding Theorem (nats)**: on the interior of the effective domain
(`0 ≤ D₀ < D` with `rateDistortion μ ρ D₀ ≠ ∞`), a rate `R` (in nats per symbol) is achievable at
distortion `D` if and only if `(rateDistortion μ ρ D).toReal ≤ R`. -/
theorem isAchievableRateNats_iff_rateDistortion_le {D R : ℝ}
    (hint : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ < D ∧ rateDistortion μ ρ D₀ ≠ ∞) :
    IsAchievableRateNats μ ρ D R ↔ (rateDistortion μ ρ D).toReal ≤ R := by
  obtain ⟨D₀, hD0_nonneg, hD0_lt, hD0_fin⟩ := hint
  have hD_fin : rateDistortion μ ρ D ≠ ∞ :=
    ne_top_of_le_ne_top hD0_fin (rateDistortion_antitone μ ρ hD0_lt.le)
  refine ⟨fun hach ↦ le_of_forall_pos_le_add fun η hη ↦ ?_,
    isAchievableRateNats_of_ge μ ρ hρ_meas hρ_nonneg href (hD0_nonneg.trans hD0_lt.le) hD_fin⟩
  let c := 1 + (rateDistortion μ ρ D₀).toReal / (D - D₀)
  have hc_pos : 0 < c := by
    linarith [div_nonneg (ENNReal.toReal_nonneg (a := rateDistortion μ ρ D₀))
      (sub_pos.mpr hD0_lt).le]
  let ε := η / c; have hε : 0 < ε := div_pos hη hc_pos
  obtain ⟨M, L, hM, hL, C, hrate, hadm⟩ := hach ε hε
  have hDε_fin : rateDistortion μ ρ (D + ε) ≠ ∞ :=
    ne_top_of_le_ne_top hD_fin (rateDistortion_antitone μ ρ (by linarith))
  have htoReal_le : (rateDistortion μ ρ (D + ε)).toReal ≤ C.rateNats := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (C.rateDistortion_le_rateNats hM hL μ ρ (by linarith) hadm)
    have hnn : 0 ≤ C.rateNats := by
      rw [BlockSourceCode.rateNats_def]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM)) (Nat.cast_nonneg L)
    rwa [ENNReal.toReal_ofReal hnn] at h
  let t := (D - D₀) / (D + ε - D₀)
  have hden_pos : 0 < D + ε - D₀ := by linarith
  have ht_le1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have h1t : 1 - t = ε / (D + ε - D₀) := by dsimp only [t]; field_simp [hden_pos.ne']; ring
  have hsec := (rateDistortion_convexOn (μ := μ) ρ).2 ⟨hD0_nonneg, hD0_fin⟩ ⟨by linarith, hDε_fin⟩
    (sub_nonneg.mpr ht_le1) (div_pos (sub_pos.mpr hD0_lt) hden_pos).le (by ring)
  rw [show (1 - t) • D₀ + t • (D + ε) = D by
      simp only [smul_eq_mul, h1t]; dsimp only [t]; field_simp [hden_pos.ne']; ring,
    smul_eq_mul, smul_eq_mul, h1t] at hsec
  have h0_term := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hε.le (sub_pos.mpr hD0_lt) (by linarith : D - D₀ ≤ D + ε - D₀))
    (ENNReal.toReal_nonneg (a := rateDistortion μ ρ D₀))
  have ht_term := mul_le_of_le_one_left
    (ENNReal.toReal_nonneg (a := rateDistortion μ ρ (D + ε))) ht_le1
  have hfinal : ε + (ε / (D - D₀)) * (rateDistortion μ ρ D₀).toReal = η := by
    rw [show ε + (ε / (D - D₀)) * (rateDistortion μ ρ D₀).toReal = ε * c by dsimp only [c]; ring,
      div_mul_cancel₀ _ hc_pos.ne']
  linarith

/-- Greatest lower bound characterization of `(rateDistortion μ ρ D).toReal` on the interior of the
effective domain. -/
theorem isGLB_isAchievableRateNats {D : ℝ}
    (hint : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ < D ∧ rateDistortion μ ρ D₀ ≠ ∞) :
    IsGLB {R : ℝ | IsAchievableRateNats μ ρ D R} (rateDistortion μ ρ D).toReal := by
  rw [show {R : ℝ | IsAchievableRateNats μ ρ D R} = Set.Ici (rateDistortion μ ρ D).toReal from
    Set.ext fun _ ↦ isAchievableRateNats_iff_rateDistortion_le μ ρ hρ_meas hρ_nonneg href hint]
  exact isGLB_Ici

/-- Infimum characterization of `(rateDistortion μ ρ D).toReal` on the interior of the effective
domain. -/
theorem sInf_isAchievableRateNats {D : ℝ}
    (hint : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ < D ∧ rateDistortion μ ρ D₀ ≠ ∞) :
    sInf {R : ℝ | IsAchievableRateNats μ ρ D R} = (rateDistortion μ ρ D).toReal := by
  rw [show {R : ℝ | IsAchievableRateNats μ ρ D R} = Set.Ici (rateDistortion μ ρ D).toReal from
    Set.ext fun _ ↦ isAchievableRateNats_iff_rateDistortion_le μ ρ hρ_meas hρ_nonneg href hint]
  exact csInf_Ici

/-- **Operational Rate–Distortion Coding Theorem (bits)**: on the interior of the effective domain,
a bit rate `R` is achievable at `D` if and only if `(rateDistortionBits μ ρ D).toReal ≤ R`. -/
theorem isAchievableRateBits_iff_rateDistortionBits_le {D R : ℝ}
    (hint : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ < D ∧ rateDistortionBits μ ρ D₀ ≠ ∞) :
    IsAchievableRateBits μ ρ D R ↔ (rateDistortionBits μ ρ D).toReal ≤ R := by
  rcases hint with ⟨D₀, h0, hlt, hfin⟩
  rw [isAchievableRateBits_iff_isAchievableRateNats,
    isAchievableRateNats_iff_rateDistortion_le μ ρ hρ_meas hρ_nonneg href ⟨D₀, h0, hlt,
      fun htop ↦ hfin (by rw [rateDistortionBits_def, htop,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top])⟩,
    toReal_rateDistortionBits, div_le_iff₀ (Real.log_pos (by norm_num))]

/-- Greatest lower bound characterization of `(rateDistortionBits μ ρ D).toReal` on the interior of
the effective domain. -/
theorem isGLB_isAchievableRateBits {D : ℝ}
    (hint : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ < D ∧ rateDistortionBits μ ρ D₀ ≠ ∞) :
    IsGLB {R : ℝ | IsAchievableRateBits μ ρ D R} (rateDistortionBits μ ρ D).toReal := by
  rw [show {R : ℝ | IsAchievableRateBits μ ρ D R} = Set.Ici (rateDistortionBits μ ρ D).toReal from
    Set.ext fun _ ↦ isAchievableRateBits_iff_rateDistortionBits_le μ ρ hρ_meas hρ_nonneg href hint]
  exact isGLB_Ici

/-- Infimum characterization of `(rateDistortionBits μ ρ D).toReal` on the interior of the
effective domain. -/
theorem sInf_isAchievableRateBits {D : ℝ}
    (hint : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ D₀ < D ∧ rateDistortionBits μ ρ D₀ ≠ ∞) :
    sInf {R : ℝ | IsAchievableRateBits μ ρ D R} = (rateDistortionBits μ ρ D).toReal := by
  rw [show {R : ℝ | IsAchievableRateBits μ ρ D R} = Set.Ici (rateDistortionBits μ ρ D).toReal from
    Set.ext fun _ ↦ isAchievableRateBits_iff_rateDistortionBits_le μ ρ hρ_meas hρ_nonneg href hint]
  exact csInf_Ici

end OperationalCharacterization

section NonVacuityWitness

/-- Non-vacuity witness on a uniform binary source under Hamming distortion at `D = 1 / 4`: the
rate–distortion function is strictly positive and finite, equals the greatest lower bound of
achievable nat rates, admits codes arbitrarily close to `(R(1 / 4), 1 / 4)`, and forbids any block
source code of rate strictly below `R(1 / 4)` from achieving distortion at most `1 / 4`. -/
theorem exists_blockSourceCode_uniformBoolMeasure_hamming :
    let ρ : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
    0 < rateDistortion uniformBoolMeasure ρ (1 / 4) ∧
      rateDistortion uniformBoolMeasure ρ (1 / 4) ≠ ∞ ∧
      IsGLB {R : ℝ | IsAchievableRateNats uniformBoolMeasure ρ (1 / 4) R}
        (rateDistortion uniformBoolMeasure ρ (1 / 4)).toReal ∧
      (∀ ε : ℝ, 0 < ε → ∃ M L : ℕ, 0 < M ∧ 0 < L ∧ ∃ C : BlockSourceCode Bool Bool M L,
        C.rateNats < (rateDistortion uniformBoolMeasure ρ (1 / 4)).toReal + ε ∧
        C.IsAdmissible uniformBoolMeasure ρ (1 / 4 + ε)) ∧
      (∀ {M L : ℕ}, 0 < M → 0 < L → ∀ C : BlockSourceCode Bool Bool M L,
        ENNReal.ofReal C.rateNats < rateDistortion uniformBoolMeasure ρ (1 / 4) →
          ENNReal.ofReal (1 / 4) < C.expectedDistortion uniformBoolMeasure ρ) := by
  intro ρ
  have hρ_meas : Measurable (Function.uncurry ρ) := by fun_prop
  have hρ_nonneg : ∀ x y, 0 ≤ ρ x y := fun x y ↦ by dsimp only [ρ]; split_ifs <;> norm_num
  have href : ∃ y₀ : Bool, Integrable (fun x ↦ ρ x y₀) uniformBoolMeasure :=
    ⟨true, Integrable.of_finite⟩
  have hrd0_ne_top : rateDistortion uniformBoolMeasure ρ 0 ≠ ∞ := by
    have hle := rateDistortion_le_of_coupling (ρ := ρ) (D := 0) diagonalBoolMeasure
      fst_diagonalBoolMeasure (by
        rw [expectedDistortion_def, diagonalBoolMeasure_def,
          lintegral_map (by fun_prop) (by fun_prop)]; simp [ρ])
    rw [mutualInfo_diagonalBoolMeasure] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hrd_ne_top : rateDistortion uniformBoolMeasure ρ (1 / 4) ≠ ∞ :=
    ne_top_of_le_ne_top hrd0_ne_top (rateDistortion_antitone _ _ (by norm_num))
  have hrd_pos : 0 < rateDistortion uniformBoolMeasure ρ (1 / 4) := by
    refine (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 8)).trans_le
      (le_rateDistortion_iff.mpr fun π _ hfst hd ↦ ?_)
    let E : Set (Bool × Bool) := {p | p.1 ≠ p.2}
    have hπE : π.real E ≤ 1 / 4 := by
      have hEq : expectedDistortion ρ π = π E := by
        rw [expectedDistortion_def, show (fun p : Bool × Bool ↦ ENNReal.ofReal (ρ p.1 p.2)) =
            E.indicator (1 : Bool × Bool → ℝ≥0∞) by
            ext ⟨x, y⟩; by_cases h : x = y <;> simp [ρ, E, h],
          lintegral_indicator_one MeasurableSet.of_discrete]
      rw [hEq] at hd
      simpa [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
    have hrefE : (uniformBoolMeasure.prod π.snd).real E = 1 / 2 := by
      have hprod : (uniformBoolMeasure.prod π.snd) E = (2 : ℝ≥0∞)⁻¹ := by
        rw [show E = ({false} ×ˢ {true}) ∪ ({true} ×ˢ {false}) by
            ext ⟨x, y⟩; cases x <;> cases y <;> simp [E],
          measure_union (Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
            Bool.false_ne_true (h1.1.symm.trans h2.1))
            ((measurableSet_singleton _).prod (measurableSet_singleton _)),
          Measure.prod_prod, Measure.prod_prod, uniformBoolMeasure_singleton,
          uniformBoolMeasure_singleton, ← mul_add,
          show π.snd {true} + π.snd {false} = 1 by
            rw [← measure_union (Set.disjoint_singleton.mpr Bool.false_ne_true.symm)
              (measurableSet_singleton _),
              show ({true} : Set Bool) ∪ {false} = Set.univ by ext y; cases y <;> simp,
              measure_univ], mul_one]
      simp [Measure.real, hprod]
    rw [mutualInfo_def, hfst]
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := π) (ν := uniformBoolMeasure.prod π.snd)
        (s := E) MeasurableSet.of_discrete)
    rw [hrefE]; nlinarith
  exact ⟨hrd_pos, hrd_ne_top,
    isGLB_isAchievableRateNats uniformBoolMeasure ρ hρ_meas hρ_nonneg href
      ⟨0, le_rfl, by norm_num, hrd0_ne_top⟩,
    fun ε hε ↦ exists_blockSourceCode_rateNats_lt_and_isAdmissible uniformBoolMeasure ρ hρ_meas
      hρ_nonneg href (by norm_num) hε hrd_ne_top,
    fun hM hL C hlt ↦ C.lt_expectedDistortion_of_rateNats_lt hM hL uniformBoolMeasure ρ
      (by norm_num) hlt⟩

end NonVacuityWitness

end RateDistortion

end InformationTheory
