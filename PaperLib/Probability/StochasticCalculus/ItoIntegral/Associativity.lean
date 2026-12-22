module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.MultiDimensional
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Energy.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Associativity of the Continuous-Time Brownian Itô Stochastic Integral

This module establishes associativity of the continuous-time Brownian Itô stochastic integral on
raw filtrations without right-continuity or null-completion hypotheses, for both global `L²`
(`TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral`) and localized
(`TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral`,
`ProbabilityTheory.multiLocalItoIntegral`) integrals:

1. **Integrability, finite-sum additivity, and congruence**:
   closure of `TauCeti.BrownianIntegrable` under multiplication by `Ioc`-windowed
   `ℱ s₁`-measurable bounded random variables, together with finite-sum linearity and
   a.e. congruence for `itoIntegral`, `localItoIntegral`, and `multiLocalItoIntegral`.
2. **Window-multiplication associativity**:
   `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_mul_indicator_Ioc_indist` pulls an
   `ℱ s₁`-measurable bounded factor `a` out of an Itô integral over `(s₁, s₂]` via clamped-grid
   simple-holding approximation.
3. **Associativity of stochastic integration**:
   when `Wstar` is a filtered Brownian motion indistinguishable from `indepMultiIto hB M` for a
   uniformly bounded strongly predictable family `M`, integrating `H` against `Wstar` agrees up to
   indistinguishability with integrating `H * M` against `B` in the `L²`, scalar localized, and
   multidimensional localized settings.
4. **Domain-authentic `[Nontrivial]` witness**:
   `ProbabilityTheory.exists_nontrivial_itoIntegral_associativity_witness` instantiates all three
   associativity identities on `MultiWienerSpace (Fin 2)` using a `45°` orthogonal rotation matrix.

## Main declarations

* `TauCeti.BrownianIntegrable.mul_indicator_Ioc`
* `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_finsetSum_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_finsetSum_indist`,
  `ProbabilityTheory.multiLocalItoIntegral_finsetSum_indist`,
  `ProbabilityTheory.multiLocalItoIntegral_congr_indist`
* `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_mul_indicator_Ioc_indist`
* `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_sum_itoIntegral_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_sum_itoIntegral_indist`,
  `ProbabilityTheory.multiLocalItoIntegral_sum_itoIntegral_indist`
* `ProbabilityTheory.exists_nontrivial_itoIntegral_associativity_witness`

## References

* F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, *A new approach to simulating stochastic delayed
  systems*, arXiv:2305.04056 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Predictable multiplication integrability -/

namespace TauCeti.BrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {K : ℝ≥0 → Ω → ℝ}

/-- Multiplying a `BrownianIntegrable` process by a bounded `ℱ s₁`-measurable random variable
supported on `Set.Ioc s₁ s₂` preserves `BrownianIntegrable`. -/
theorem mul_indicator_Ioc (hK : BrownianIntegrable ℱ P K) (s₁ s₂ : ℝ≥0) {a : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ s₁] a) {C : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ C) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ∈ Set.Ioc s₁ s₂ then a ω * K t ω else 0) := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Set.Ioc s₁ s₂).indicator (fun _ ↦ a ω) t
  have hM_pred : IsStronglyPredictable ℱ M :=
    ℱ.stronglyMeasurable_indicator_Ioc_predictable s₁ s₂ ha
  have hMb : ∀ t ω, ‖M t ω‖ ≤ max C 0 := fun t ω ↦ by
    dsimp only [M]; rw [Set.indicator_apply, Real.norm_eq_abs]; split_ifs
    · exact (ha_bdd ω).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hKM := hK.mul_of_bound hM_pred (max C 0) hMb
  have heq : (fun t ω ↦ K t ω * M t ω) =
      fun t ω ↦ if t ∈ Set.Ioc s₁ s₂ then a ω * K t ω else 0 := by
    ext t ω; dsimp only [M]; rw [Set.indicator_apply]; split_ifs with h <;> simp [mul_comm]
  exact heq ▸ hKM

end TauCeti.BrownianIntegrable

/-! ### 2. Finite-sum additivity, window multiplication, and scalar associativity -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section FinsetSumAndWindow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma brownianIntegrable_finsetSum {ι : Type*} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma locallyBrownianIntegrable_finsetSum {ι : Type*} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := 0)).mpr
      stronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- **Finite-sum linearity of `itoIntegral`** up to `P`-indistinguishability. -/
theorem itoIntegral_finsetSum_indist {ι : Type*} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    hW.itoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 from rfl] using
      hW.itoIntegral_zero_indist hc
  | insert a s ha ih =>
    have ha_bi := hH a (Finset.mem_insert_self a s)
    have hs_bi := brownianIntegrable_finsetSum (ℱ := ℱ) (P := P) s
      fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hsum_fn : (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) =
        H a + fun t ω ↦ ∑ i ∈ s, H i t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hsum_fn]
    refine (hW.itoIntegral_add_indist hc ha_bi hs_bi).trans ?_
    filter_upwards [ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω hω t
    simp only [Pi.add_apply, Finset.sum_insert ha]
    rw [hω t]

/-- **Finite-sum linearity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_finsetSum_indist {ι : Type*} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 from rfl] using
      hW.localItoIntegral_zero_indist hc
  | insert a s ha ih =>
    have ha_lbi := hH a (Finset.mem_insert_self a s)
    have hs_lbi := locallyBrownianIntegrable_finsetSum (ℱ := ℱ) (P := P) s
      fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hsum_fn : (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) =
        H a + fun t ω ↦ ∑ i ∈ s, H i t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hsum_fn]
    refine (hW.localItoIntegral_add_indist hc ha_lbi hs_lbi).trans ?_
    filter_upwards [ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω hω t
    simp only [Pi.add_apply, Finset.sum_insert ha]
    rw [hω t]

private lemma mem_Ioc_clamp_iff (x y s₁ s₂ u : ℝ≥0) :
    u ∈ Set.Ioc (max s₁ (min x s₂)) (max s₁ (min y s₂)) ↔
      u ∈ Set.Ioc x y ∧ u ∈ Set.Ioc s₁ s₂ := by
  simp only [Set.mem_Ioc, max_lt_iff, le_max_iff, min_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hs₁, hmin⟩, hmax⟩
    have hu_le : u ≤ y ∧ u ≤ s₂ := hmax.resolve_left hs₁.not_ge
    have hx : x < u := hmin.resolve_right hu_le.2.not_gt
    exact ⟨⟨hx, hu_le.1⟩, ⟨hs₁, hu_le.2⟩⟩
  · rintro ⟨⟨hx, hy⟩, ⟨hs₁, hs₂⟩⟩
    exact ⟨⟨hs₁, Or.inl hx⟩, Or.inr ⟨hy, hs₂⟩⟩

/-- **Window-multiplication associativity for the Brownian Itô integral**: for `s₁ ≤ s₂`, a bounded
`ℱ s₁`-measurable factor `a` pulls out of the stochastic integral of `K` over `(s₁, s₂]`. -/
theorem itoIntegral_mul_indicator_Ioc_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {K : ℝ≥0 → Ω → ℝ}
    (hK : BrownianIntegrable ℱ P K) {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂) {a : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ s₁] a) {C : ℝ} (ha_bdd : ∀ ω, |a ω| ≤ C) :
    hW.itoIntegral (fun t ω ↦ if t ∈ Set.Ioc s₁ s₂ then a ω * K t ω else 0) ≡ᵐ[P]
      fun t ω ↦ a ω * (hW.itoIntegral K (min t s₂) ω - hW.itoIntegral K (min t s₁) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let K₁₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ∈ Set.Ioc s₁ s₂ then K t ω else 0
  let aK₁₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ∈ Set.Ioc s₁ s₂ then a ω * K t ω else 0
  have hK₁₂ : BrownianIntegrable ℱ P K₁₂ := by
    simpa [K₁₂] using hK.mul_indicator_Ioc s₁ s₂ (a := fun _ ↦ 1) stronglyMeasurable_const
      (C := 1) (fun _ ↦ by simp)
  have haK₁₂ : BrownianIntegrable ℱ P aK₁₂ := hK.mul_indicator_Ioc s₁ s₂ ha ha_bdd
  have hdiff_eq : K₁₂ =
      (fun t ω ↦ if t ≤ s₂ then K t ω else 0) - fun t ω ↦ if t ≤ s₁ then K t ω else 0 := by
    ext t ω; dsimp only [K₁₂, Pi.sub_apply]
    by_cases h1 : t ≤ s₁
    · have h2 : t ≤ s₂ := h1.trans hs
      have hn : t ∉ Set.Ioc s₁ s₂ := fun h ↦ h1.not_gt h.1
      rw [ite_eq_right hn, ite_eq_left h2, ite_eq_left h1, sub_self]
    · by_cases h2 : t ≤ s₂
      · have hm : t ∈ Set.Ioc s₁ s₂ := ⟨lt_of_not_ge h1, h2⟩
        rw [ite_eq_left hm, ite_eq_left h2, ite_eq_right h1, sub_zero]
      · have hn : t ∉ Set.Ioc s₁ s₂ := fun h ↦ h2 h.2
        rw [ite_eq_right hn, ite_eq_right h2, ite_eq_right h1, sub_zero]
  have hK₁₂_indist : hW.itoIntegral K₁₂ ≡ᵐ[P]
      fun t ω ↦ hW.itoIntegral K (min t s₂) ω - hW.itoIntegral K (min t s₁) ω := by
    rw [hdiff_eq]
    refine (hW.itoIntegral_sub_indist hc (hK.ite_le_const s₂) (hK.ite_le_const s₁)).trans ?_
    filter_upwards [hW.itoIntegral_indicator_Iic_indist hc hK s₂,
      hW.itoIntegral_indicator_Iic_indist hc hK s₁] with ω h2 h1 t
    simp only [Pi.sub_apply]
    rw [h2 t, h1 t]
  have ha_pull : hW.itoIntegral aK₁₂ ≡ᵐ[P] fun t ω ↦ a ω * hW.itoIntegral K₁₂ t ω := by
    have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ a ω * hW.itoIntegral K₁₂ t ω) :=
      (hW.ae_continuous_itoIntegral hc hK₁₂).mono fun _ hω ↦ continuous_const.mul hω
    rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc haK₁₂) hcr]; intro t
    obtain ⟨n, τ, b, C_m, -, hτ, hb_sm, hb_bdd, herr⟩ :=
      hK.exists_seq_simpleHolding_tendsto_eLpNorm
    let σ (m j : ℕ) : ℝ≥0 := max s₁ (min (τ m j) s₂)
    let b' (m j : ℕ) (ω : Ω) : ℝ := if τ m j < s₂ then b m j ω else 0
    let ab' (m j : ℕ) (ω : Ω) : ℝ := a ω * b' m j ω
    have hσ_mono (m : ℕ) : MonotoneOn (σ m) (Set.Iic (n m)) := fun _ hi _ hj hij ↦
      max_le_max_left s₁ (min_le_min_right s₂ ((hτ m).monotoneOn hi hj hij))
    have hb'_sm (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (σ m j)] (b' m j) := by
      dsimp only [b']; split_ifs with hlt
      · have hle : τ m j ≤ σ m j := by simp [σ, min_eq_left hlt.le]
        exact (hb_sm m j hj).mono (ℱ.mono hle)
      · exact stronglyMeasurable_zero
    have hab'_sm (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (σ m j)] (ab' m j) :=
      (ha.mono (ℱ.mono (le_max_left _ _))).mul (hb'_sm m j hj)
    have hb'_mem (m j : ℕ) (hj : j < n m) : MemLp (b' m j) 2 P :=
      MemLp.of_bound ((hb'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable (max (C_m m) 0)
        (.of_forall fun ω ↦ by
          dsimp only [b']; rw [Real.norm_eq_abs]; split_ifs
          · exact (hb_bdd m j hj ω).trans (le_max_left _ _)
          · rw [abs_zero]; exact le_max_right _ _)
    have hab'_mem (m j : ℕ) (hj : j < n m) : MemLp (ab' m j) 2 P :=
      MemLp.of_bound ((hab'_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable
        (max C 0 * max (C_m m) 0) (.of_forall fun ω ↦ by
          dsimp only [ab', b']; rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ((ha_bdd ω).trans (le_max_left _ _)) ?_ (abs_nonneg _)
            (le_max_right C 0)
          split_ifs
          · exact (hb_bdd m j hj ω).trans (le_max_left _ _)
          · rw [abs_zero]; exact le_max_right _ _)
    have hhold_b' (m : ℕ) (u : ℝ≥0) (ω : Ω) :
        simpleHolding (σ m) (n m) (b' m) u ω =
          if u ∈ Set.Ioc s₁ s₂ then simpleHolding (τ m) (n m) (b m) u ω else 0 := by
      simp only [simpleHolding_def]
      split_ifs with hu
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj_mem : u ∈ Set.Ioc (τ m j) (τ m (j + 1))
        · have hσ_mem : u ∈ Set.Ioc (σ m j) (σ m (j + 1)) :=
            (mem_Ioc_clamp_iff _ _ _ _ _).mpr ⟨hj_mem, hu⟩
          have hlt : τ m j < s₂ := hj_mem.1.trans_le hu.2
          rw [Set.indicator_of_mem hσ_mem, Set.indicator_of_mem hj_mem]
          simp [b', hlt]
        · have hσ_nmem : u ∉ Set.Ioc (σ m j) (σ m (j + 1)) :=
            fun h ↦ hj_mem ((mem_Ioc_clamp_iff _ _ _ _ _).mp h).1
          rw [Set.indicator_of_notMem hσ_nmem, Set.indicator_of_notMem hj_mem]
      · refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
        exact hu ((mem_Ioc_clamp_iff _ _ _ _ _).mp h).2
    have hhold_ab' (m : ℕ) (u : ℝ≥0) (ω : Ω) :
        simpleHolding (σ m) (n m) (ab' m) u ω = a ω * simpleHolding (σ m) (n m) (b' m) u ω := by
      simp only [simpleHolding_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : u ∈ Set.Ioc (σ m j) (σ m (j + 1)) <;> simp [ab', hj]
    have hgains_ab' (m : ℕ) (ω : Ω) :
        simpleGains (σ m) (n m) (ab' m) W t ω = a ω * simpleGains (σ m) (n m) (b' m) W t ω := by
      simp only [simpleGains_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ab', mul_assoc]
    have herr_b' : Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (σ m) (n m) (b' m) p.1 p.2 - K₁₂ p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t) (fun _ ↦ zero_le)
        fun m ↦ eLpNorm_mono_ae
          (by simpa only [Pi.sub_def, Function.uncurry_def] using
              (((BrownianIntegrable.simpleHolding (hb'_sm m) (hb'_mem m)).memLp_timeMeasure t).sub
                (hK₁₂.memLp_timeMeasure t)).aestronglyMeasurable)
          (.of_forall fun p ↦ by
            rw [hhold_b' m p.1 p.2]; dsimp only [K₁₂]
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            by_cases hp : p.1 ∈ Set.Ioc s₁ s₂
            · simp [hp]
            · simp [hp])
    have herr_ab' : Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (σ m) (n m) (ab' m) p.1 p.2 - aK₁₂ p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      have hlim_c : Tendsto (fun m ↦ ENNReal.ofReal (max C 0) * eLpNorm
          (fun p ↦ simpleHolding (σ m) (n m) (b' m) p.1 p.2 - K₁₂ p.1 p.2) 2
            ((timeMeasure t).prod P)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul herr_b' (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_c
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hsm : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ simpleHolding (σ m) (n m) (ab' m) p.1 p.2 - aK₁₂ p.1 p.2)
          ((timeMeasure t).prod P) := by
        simpa only [Pi.sub_def, Function.uncurry_def] using
          (((BrownianIntegrable.simpleHolding (hab'_sm m) (hab'_mem m)).memLp_timeMeasure t).sub
            (haK₁₂.memLp_timeMeasure t)).aestronglyMeasurable
      have hmono := eLpNorm_mono_ae (p := 2) hsm (g := (max C 0) •
          fun p : ℝ≥0 × Ω ↦ simpleHolding (σ m) (n m) (b' m) p.1 p.2 - K₁₂ p.1 p.2)
        (.of_forall fun p ↦ by
          rw [hhold_ab' m p.1 p.2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have haK : aK₁₂ p.1 p.2 = a p.2 * K₁₂ p.1 p.2 := by
            dsimp only [aK₁₂, K₁₂]; split_ifs <;> simp
          rw [haK, ← mul_sub, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((ha_bdd p.2).trans ((le_max_left C 0).trans (le_abs_self _))) (abs_nonneg _))
      refine hmono.trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (le_max_right C 0)]
    have ht1 := (hW.isBrownianItoIntegral_itoIntegral hc haK₁₂).tendsto_simpleGains t
      n σ ab' hσ_mono hab'_sm hab'_mem herr_ab'
    have ht_b' := (hW.isBrownianItoIntegral_itoIntegral hc hK₁₂).tendsto_simpleGains t
      n σ b' hσ_mono hb'_sm hb'_mem herr_b'
    have ha_rhs : MemLp (fun ω ↦ a ω * hW.itoIntegral K₁₂ t ω) 2 P :=
      ((hW.memLp_itoIntegral hc hK₁₂ t).const_mul C).mono
        (((ha.mono (ℱ.le _)).aestronglyMeasurable).mul
          (hW.memLp_itoIntegral hc hK₁₂ t).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right ((ha_bdd ω).trans (le_abs_self C)) (abs_nonneg _))
    have ht2 : Tendsto (fun m ↦ eLpNorm
        (simpleGains (σ m) (n m) (ab' m) W t - fun ω ↦ a ω * hW.itoIntegral K₁₂ t ω) 2 P)
        atTop (𝓝 0) := by
      have hlim_c : Tendsto (fun m ↦ ENNReal.ofReal (max C 0) *
          eLpNorm (simpleGains (σ m) (n m) (b' m) W t - hW.itoIntegral K₁₂ t) 2 P)
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul ht_b' (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_c
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hsm : AEStronglyMeasurable
          (simpleGains (σ m) (n m) (ab' m) W t - fun ω ↦ a ω * hW.itoIntegral K₁₂ t ω) P :=
        ((hW.memLp_simpleGains (hσ_mono m) (hab'_sm m) (hab'_mem m) t).sub
          ha_rhs).aestronglyMeasurable
      have hmono := eLpNorm_mono_ae (p := 2) hsm
        (g := (max C 0) • (simpleGains (σ m) (n m) (b' m) W t - hW.itoIntegral K₁₂ t))
        (.of_forall fun ω ↦ by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgains_ab' m ω,
            Real.norm_eq_abs, ← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((ha_bdd ω).trans ((le_max_left C 0).trans (le_abs_self _))) (abs_nonneg _))
      refine hmono.trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (le_max_right C 0)]
    exact ae_eq_of_tendsto_eLpNorm_two
      (fun m ↦ hW.memLp_simpleGains (hσ_mono m) (hab'_sm m) (hab'_mem m) t)
      (hW.memLp_itoIntegral hc haK₁₂ t) ha_rhs ht1 ht2
  refine ha_pull.trans ?_
  filter_upwards [hK₁₂_indist] with ω hω t
  rw [hω t]

end FinsetSumAndWindow

/-! ### 3. Scalar `L²` and localized Itô integral associativity -/

section ScalarAssociativity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

private lemma itoIntegral_sum_itoIntegral_simpleHolding {κ : Type*} [Fintype κ]
    {Wstar : ℝ≥0 → Ω → ℝ} (hWstar : IsFilteredPreBrownianReal ℱ Wstar P)
    (hcWstar : ∀ᵐ ω ∂P, Continuous (fun t ↦ Wstar t ω))
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {M : κ → ℝ≥0 → Ω → ℝ} (hMp : ∀ k, IsStronglyPredictable ℱ (M k))
    {C : ℝ} (hMb : ∀ k t ω, |M k t ω| ≤ C)
    (hWM : Wstar ≡ᵐ[P] indepMultiIto hB M)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    {Ca : ℝ} (ha_bdd : ∀ j < n, ∀ ω, |a j ω| ≤ Ca) :
    hWstar.itoIntegral (simpleHolding τ n a) ≡ᵐ[P]
      indepMultiIto hB (fun k t ω ↦ simpleHolding τ n a t ω * M k t ω) := by
  have := hB.isProbabilityMeasure
  have ha₂ (j : ℕ) (hj : j < n) : MemLp (a j) 2 P :=
    MemLp.of_bound ((ha j hj).mono (ℱ.le _)).aestronglyMeasurable Ca
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact ha_bdd j hj ω)
  have hMk_bi (k : κ) : BrownianIntegrable ℱ P (M k) :=
    brownianIntegrable_of_bound (hMp k) (hMb k)
  let G (k : κ) (j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    if t ∈ Set.Ioc (τ j) (τ (j + 1)) then a j ω * M k t ω else 0
  have hG_bi (k : κ) (j : ℕ) (hj : j < n) : BrownianIntegrable ℱ P (G k j) :=
    (hMk_bi k).mul_indicator_Ioc (τ j) (τ (j + 1)) (ha j hj) (ha_bdd j hj)
  have hG_sum_eq (k : κ) :
      (fun t ω ↦ ∑ j ∈ Finset.range n, G k j t ω) =
        fun t ω ↦ simpleHolding τ n a t ω * M k t ω := by
    ext t ω; simp only [simpleHolding_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [G]
    by_cases ht : t ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [ht]
  have hcoord (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun t ω ↦ simpleHolding τ n a t ω * M k t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ j ∈ Finset.range n, a j ω *
          ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (M k) (min t (τ (j + 1))) ω -
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (M k) (min t (τ j)) ω) := by
    rw [← hG_sum_eq k]
    refine ((hB.coord_isFilteredPreBrownianReal k).itoIntegral_finsetSum_indist (hcB k)
      (Finset.range n) fun j hj ↦ hG_bi k j (Finset.mem_range.mp hj)).trans ?_
    have hterm : ∀ j : Fin n,
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (G k j.val) ≡ᵐ[P]
          fun t ω ↦ a j.val ω *
            ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (M k) (min t (τ (j.val + 1))) ω -
              (hB.coord_isFilteredPreBrownianReal k).itoIntegral (M k) (min t (τ j.val)) ω) :=
      fun j ↦ (hB.coord_isFilteredPreBrownianReal k).itoIntegral_mul_indicator_Ioc_indist (hcB k)
        (hMk_bi k) (hτ (Set.mem_Iic.mpr j.isLt.le) (Set.mem_Iic.mpr j.isLt) (Nat.le_succ j.val))
        (ha j.val j.isLt) (ha_bdd j.val j.isLt)
    filter_upwards [ae_all_iff.mpr hterm] with ω hω t
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ hω j t
  have hsimple : hWstar.itoIntegral (simpleHolding τ n a) ≡ᵐ[P]
      simpleGains τ n a (indepMultiIto hB M) := by
    refine (hWstar.itoIntegral_simpleHolding_indist hcWstar hτ ha ha₂).trans ?_
    filter_upwards [hWM] with ω hω t
    simp only [simpleGains_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω (min (τ (j + 1)) t), hω (min (τ j) t)]
  refine hsimple.trans ?_
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [indepMultiIto_apply, simpleGains_def]
  simp_rw [hω]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [min_comm (τ (j + 1)) t, min_comm (τ j) t]

/-- **Associativity of the `L²` Brownian Itô integral**: if `Wstar` is a continuous filtered
Brownian motion indistinguishable from `indepMultiIto hB M` for a uniformly bounded strongly
predictable family `M`, then for every `H ∈ BrownianIntegrable ℱ P`, `hWstar.itoIntegral H` is
`P`-indistinguishable from `indepMultiIto hB (fun k t ω ↦ H t ω * M k t ω)`. -/
theorem itoIntegral_sum_itoIntegral_indist {Wstar : ℝ≥0 → Ω → ℝ}
    (hWstar : IsFilteredPreBrownianReal ℱ Wstar P)
    (hcWstar : ∀ᵐ ω ∂P, Continuous (fun t ↦ Wstar t ω))
    {κ : Type*} [Fintype κ] {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {M : κ → ℝ≥0 → Ω → ℝ} (hMp : ∀ k, IsStronglyPredictable ℱ (M k))
    {C : ℝ} (hMb : ∀ k t ω, |M k t ω| ≤ C)
    (hWM : Wstar ≡ᵐ[P] indepMultiIto hB M)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    hWstar.itoIntegral H ≡ᵐ[P] indepMultiIto hB (fun k t ω ↦ H t ω * M k t ω) := by
  classical
  have := hB.isProbabilityMeasure
  have hHM (k : κ) : BrownianIntegrable ℱ P (fun t ω ↦ H t ω * M k t ω) :=
    hH.mul_of_bound (hMp k) C (hMb k)
  rw [indist_iff_forall_ae_eq (hWstar.ae_continuous_itoIntegral hcWstar hH)
    (hB.ae_continuous_indepMultiIto hcB hHM)]
  intro t
  obtain ⟨n, τ, a, Ca, -, hτ, ha, ha_bdd, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  let hm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τ m) (n m) (a m)
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (Ca m)
      (.of_forall fun ω ↦ ha_bdd m j hj ω)
  have hm_bi (m : ℕ) : BrownianIntegrable ℱ P (hm m) :=
    BrownianIntegrable.simpleHolding (ha m) (ha₂ m)
  have hmM_bi (m : ℕ) (k : κ) : BrownianIntegrable ℱ P (fun u ω ↦ hm m u ω * M k u ω) :=
    (hm_bi m).mul_of_bound (hMp k) C (hMb k)
  have hstep (m : ℕ) : hWstar.itoIntegral (hm m) t =ᵐ[P]
      indepMultiIto hB (fun k u ω ↦ hm m u ω * M k u ω) t :=
    (itoIntegral_sum_itoIntegral_simpleHolding hWstar hcWstar hB hcB hMp hMb hWM
      (hτ m).monotoneOn (ha m) (fun j hj ω ↦ ha_bdd m j hj ω)).ae_eq_eval t
  have hlim1 : Tendsto (fun m ↦ eLpNorm (hWstar.itoIntegral (hm m) t - hWstar.itoIntegral H t) 2 P)
      atTop (𝓝 0) := by
    refine (herr t).congr fun m ↦ ?_
    change eLpNorm (Function.uncurry (hm m - H)) 2 ((timeMeasure t).prod P) = _
    rw [← hWstar.eLpNorm_itoIntegral_eq hcWstar ((hm_bi m).sub hH) t]
    exact eLpNorm_congr_ae ((hWstar.itoIntegral_sub_indist hcWstar (hm_bi m) hH).ae_eq_eval t)
  have hcoord_lim (k : κ) : Tendsto (fun m ↦ eLpNorm
      ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ hm m u ω * M k u ω) t -
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ H u ω * M k u ω) t) 2 P)
      atTop (𝓝 0) := by
    have hlim_c : Tendsto (fun m ↦ ENNReal.ofReal (max C 0) * eLpNorm
        (fun p ↦ hm m p.1 p.2 - H p.1 p.2) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (herr t) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_c (fun _ ↦ zero_le)
      fun m ↦ ?_
    have hWk := hB.coord_isFilteredPreBrownianReal k
    have heq_sub : eLpNorm (hWk.itoIntegral (fun u ω ↦ hm m u ω * M k u ω) t -
        hWk.itoIntegral (fun u ω ↦ H u ω * M k u ω) t) 2 P =
        eLpNorm (Function.uncurry (fun u ω ↦ (hm m u ω - H u ω) * M k u ω)) 2
          ((timeMeasure t).prod P) := by
      have hfn : (fun u ω ↦ hm m u ω * M k u ω) - (fun u ω ↦ H u ω * M k u ω) =
          fun u ω ↦ (hm m u ω - H u ω) * M k u ω := by ext u ω; simp [sub_mul]
      have hae : hWk.itoIntegral (fun u ω ↦ hm m u ω * M k u ω) t -
          hWk.itoIntegral (fun u ω ↦ H u ω * M k u ω) t =ᵐ[P]
          hWk.itoIntegral (fun u ω ↦ (hm m u ω - H u ω) * M k u ω) t := by
        have hsub := ((hWk.itoIntegral_sub_indist (hcB k) (hmM_bi m k) (hHM k)).ae_eq_eval t).symm
        simpa only [Pi.sub_apply, hfn] using hsub
      rw [eLpNorm_congr_ae hae]
      exact hWk.eLpNorm_itoIntegral_eq (hcB k)
        (((hm_bi m).sub hH).mul_of_bound (hMp k) C (hMb k)) t
    rw [heq_sub]
    have hsm : AEStronglyMeasurable
        (Function.uncurry (fun u ω ↦ (hm m u ω - H u ω) * M k u ω))
        ((timeMeasure t).prod P) := by
      simpa only [Pi.sub_def, Function.uncurry_def] using
        (((hm_bi m).sub hH).mul_of_bound (hMp k) C (hMb k)).memLp_timeMeasure t
          |>.aestronglyMeasurable
    have hmono := eLpNorm_mono_ae (p := 2) hsm (g := (max C 0) •
        fun p : ℝ≥0 × Ω ↦ hm m p.1 p.2 - H p.1 p.2)
      (.of_forall fun p ↦ by
        simp only [Function.uncurry, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        rw [mul_comm |max C 0|]
        exact mul_le_mul_of_nonneg_left
          ((hMb k p.1 p.2).trans ((le_max_left C 0).trans (le_abs_self _))) (abs_nonneg _))
    refine hmono.trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (le_max_right C 0)]
  have hlim2 : Tendsto (fun m ↦ eLpNorm
      (hWstar.itoIntegral (hm m) t -
        indepMultiIto hB (fun k u ω ↦ H u ω * M k u ω) t) 2 P) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun m ↦ ∑ k : κ, eLpNorm
        ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ hm m u ω * M k u ω) t -
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ H u ω * M k u ω) t) 2 P)
        atTop (𝓝 0) := by
      have hgen : ∀ s : Finset κ, Tendsto (fun m ↦ ∑ k ∈ s, eLpNorm
          ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ hm m u ω * M k u ω) t -
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ H u ω * M k u ω) t) 2 P)
          atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih =>
          simp_rw [Finset.sum_insert hk]
          simpa using (hcoord_lim k).add ih
      exact hgen Finset.univ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hae : hWstar.itoIntegral (hm m) t - indepMultiIto hB (fun k u ω ↦ H u ω * M k u ω) t
        =ᵐ[P] ∑ k : κ,
          ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ hm m u ω * M k u ω) t -
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun u ω ↦ H u ω * M k u ω) t) :=
      (hstep m).mono fun ω hω ↦ by
        simp only [Pi.sub_apply, Finset.sum_apply]
        rw [hω, indepMultiIto_apply, indepMultiIto_apply, ← Finset.sum_sub_distrib]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_sum_le one_le_two
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hWstar.memLp_itoIntegral hcWstar (hm_bi m) t)
    (hWstar.memLp_itoIntegral hcWstar hH t)
    (hB.memLp_indepMultiIto hcB hHM t) hlim1 hlim2

/-- **Associativity of the scalar localized Brownian Itô integral**: if `Wstar` is a continuous
filtered Brownian motion indistinguishable from `indepMultiIto hB M` for a uniformly bounded
strongly predictable family `M`, then for every `H ∈ LocallyBrownianIntegrable ℱ P`,
`hWstar.localItoIntegral H` is `P`-indistinguishable from
`multiLocalItoIntegral hB (fun k t ω ↦ H t ω * M k t ω)`. -/
theorem localItoIntegral_sum_itoIntegral_indist {Wstar : ℝ≥0 → Ω → ℝ}
    (hWstar : IsFilteredPreBrownianReal ℱ Wstar P)
    (hcWstar : ∀ᵐ ω ∂P, Continuous (fun t ↦ Wstar t ω))
    {κ : Type*} [Fintype κ] {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {M : κ → ℝ≥0 → Ω → ℝ} (hMp : ∀ k, IsStronglyPredictable ℱ (M k))
    {C : ℝ} (hMb : ∀ k t ω, |M k t ω| ≤ C)
    (hWM : Wstar ≡ᵐ[P] indepMultiIto hB M)
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    hWstar.localItoIntegral H ≡ᵐ[P] multiLocalItoIntegral hB (fun k t ω ↦ H t ω * M k t ω) := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  have hHM_lbi (k : κ) : LocallyBrownianIntegrable ℱ P (fun t ω ↦ H t ω * M k t ω) :=
    hH.mul_of_locally_bounded (hMp k) (.of_forall fun ω _ ↦ ⟨C, fun t _ ↦ hMb k t ω⟩)
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  let Hn : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0
  have hHnM_eq (k : κ) :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω * M k t ω else 0) =
        fun t ω ↦ Hn t ω * M k t ω := by
    ext t ω; dsimp only [Hn]; split_ifs <;> simp
  have hHnM_bi (k : κ) : BrownianIntegrable ℱ P (fun t ω ↦ Hn t ω * M k t ω) :=
    (hτ_bi n).mul_of_bound (hMp k) C (hMb k)
  have hstop_W := hWstar.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcWstar hH
    (hτ_loc.isStoppingTime n) (hτ_bi n)
  have hassoc := hWstar.itoIntegral_sum_itoIntegral_indist hcWstar hB hcB hMp hMb hWM (hτ_bi n)
  have hloc_indep := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hHnM_bi).symm
  have hstop_B := (hB.stoppedProcess_multiLocalItoIntegral_indist hcB hHM_lbi
    (hτ_loc.isStoppingTime n)).symm
  have hfun : (fun k (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω * M k t ω else 0) =
      fun k t ω ↦ Hn t ω * M k t ω := funext hHnM_eq
  have hstop_B' : multiLocalItoIntegral hB (fun k t ω ↦ Hn t ω * M k t ω) ≡ᵐ[P]
      stoppedProcess (multiLocalItoIntegral hB (fun k t ω ↦ H t ω * M k t ω)) (τ n) :=
    hfun ▸ hstop_B
  filter_upwards [hstop_W, hassoc, hloc_indep, hstop_B'] with ω h1 h2 h3 h4 t ht
  have h_eq := (h1 t).trans ((h2 t).trans ((h3 t).trans (h4 t)))
  simpa only [stoppedProcess_eq_of_le ht] using h_eq

end ScalarAssociativity

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 4. Multidimensional localized associativity and `[Nontrivial]` witness -/

namespace ProbabilityTheory

section MultiLocalAPI

variable {ι κ Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- **Finite-sum linearity of `multiLocalItoIntegral`** up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_finsetSum_indist [Fintype κ] {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (s : Finset ι) {G : ι → κ → ℝ≥0 → Ω → ℝ}
    (hG : ∀ i ∈ s, ∀ k, LocallyBrownianIntegrable ℱ P (G i k)) :
    multiLocalItoIntegral hB (fun k t ω ↦ ∑ i ∈ s, G i k t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, multiLocalItoIntegral hB (fun k ↦ G i k) t ω := by
  have hcoord (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (fun t ω ↦ ∑ i ∈ s, G i k t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ i ∈ s, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (G i k) t ω :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_finsetSum_indist (hcB k) s
      fun i hi ↦ hG i hi k
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  simp_rw [hω]
  exact Finset.sum_comm

/-- **Almost-everywhere congruence of `multiLocalItoIntegral`** up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_congr_indist [Fintype κ] {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {G H : κ → ℝ≥0 → Ω → ℝ} (hG : ∀ k, LocallyBrownianIntegrable ℱ P (G k))
    (hH_pred : ∀ k, IsStronglyPredictable ℱ (H k))
    (heq : ∀ k (T : ℝ≥0), ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), G k s ω = H k s ω) :
    multiLocalItoIntegral hB G ≡ᵐ[P] multiLocalItoIntegral hB H := by
  have hcoord (k : κ) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (G k) ≡ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H k) :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      (hG k) (hH_pred k) (heq k)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- **Associativity of the multidimensional localized Brownian Itô integral**: if each coordinate
`Wstar i` of an independent filtered Brownian motion is indistinguishable from
`indepMultiIto hB (M i)` for a uniformly bounded strongly predictable matrix `M`, then
`multiLocalItoIntegral hWstar H` is `P`-indistinguishable from
`multiLocalItoIntegral hB (fun k t ω ↦ ∑ i, H i t ω * M i k t ω)`. -/
theorem multiLocalItoIntegral_sum_itoIntegral_indist [Fintype ι] [Fintype κ]
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {M : ι → κ → ℝ≥0 → Ω → ℝ} (hMp : ∀ i k, IsStronglyPredictable ℱ (M i k))
    {C : ℝ} (hMb : ∀ i k t ω, |M i k t ω| ≤ C)
    {Wstar : ι → ℝ≥0 → Ω → ℝ} (hWstar : IsFilteredIndepPreBrownian ℱ Wstar P)
    (hcWstar : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ Wstar i t ω))
    (hWM : ∀ i, Wstar i ≡ᵐ[P] indepMultiIto hB (M i))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    multiLocalItoIntegral hWstar H ≡ᵐ[P]
      multiLocalItoIntegral hB (fun k t ω ↦ ∑ i : ι, H i t ω * M i k t ω) := by
  have hcoord (i : ι) :
      (hWstar.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) ≡ᵐ[P]
        multiLocalItoIntegral hB (fun k t ω ↦ H i t ω * M i k t ω) :=
    (hWstar.coord_isFilteredPreBrownianReal i).localItoIntegral_sum_itoIntegral_indist
      (hcWstar i) hB hcB (hMp i) (hMb i) (hWM i) (hH i)
  have hsum1 : multiLocalItoIntegral hWstar H ≡ᵐ[P]
      fun t ω ↦ ∑ i : ι, multiLocalItoIntegral hB (fun k t ω ↦ H i t ω * M i k t ω) t ω := by
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
    rw [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hω i t
  have hsum2 : (fun t ω ↦
        ∑ i : ι, multiLocalItoIntegral hB (fun k t ω ↦ H i t ω * M i k t ω) t ω) ≡ᵐ[P]
      multiLocalItoIntegral hB (fun k t ω ↦ ∑ i : ι, H i t ω * M i k t ω) :=
    (multiLocalItoIntegral_finsetSum_indist hB hcB Finset.univ
      (G := fun i k t ω ↦ H i t ω * M i k t ω)
      fun i _ k ↦ (hH i).mul_of_locally_bounded (hMp i k)
        (.of_forall fun ω _ ↦ ⟨C, fun t _ ↦ hMb i k t ω⟩)).symm
  exact hsum1.trans hsum2

end MultiLocalAPI

section Witness

private lemma isFilteredIndepPreBrownian_multiWienerCoord (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) := by
  refine ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  rintro A ⟨B, hB, rfl⟩
  have hm : @Measurable (MultiWienerSpace κ) (κ → ℝ)
      (⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance)
      inferInstance (fun ω (k : κ) ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) := by
    refine @measurable_pi_iff (MultiWienerSpace κ) _ _
      (⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance) _ |>.mpr fun k ↦ ?_
    exact (comap_measurable (multiWienerCoord k t - multiWienerCoord k s)).mono
      (le_iSup (fun j : κ ↦ MeasurableSpace.comap
        (multiWienerCoord j t - multiWienerCoord j s) inferInstance) k) le_rfl
  exact hB.preimage hm

/-- **Domain-authentic `[Nontrivial]` witness for Itô integral associativity**: on the
two-dimensional product Wiener space `MultiWienerSpace (Fin 2)` with canonical Brownian coordinates
`B`, rotating by the `45°` orthogonal matrix `M` (`cos (π / 4)`, `sin (π / 4)`) produces an
independent filtered Brownian motion `Wstar` (`Wstar i = indepMultiIto hB (M i)`), and for the
coordinate Brownian integrand `H i = B i` (each `BrownianIntegrable` with non-degenerate `N(0, 1)`
marginal at time `1`), all three associativity identities (`itoIntegral`, `localItoIntegral`, and
`multiLocalItoIntegral`) hold simultaneously. -/
theorem exists_nontrivial_itoIntegral_associativity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B Wstar : Fin 2 → ℝ≥0 → Ω → ℝ) (M : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ)
      (H : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P)
      (hWstar : IsFilteredIndepPreBrownian ℱ Wstar P),
      Nontrivial Ω ∧
      M 0 0 = (fun _ _ ↦ Real.cos (Real.pi / 4)) ∧
      M 0 1 = (fun _ _ ↦ Real.sin (Real.pi / 4)) ∧
      M 1 0 = (fun _ _ ↦ -Real.sin (Real.pi / 4)) ∧
      M 1 1 = (fun _ _ ↦ Real.cos (Real.pi / 4)) ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ Wstar i t ω)) ∧
      (∀ i, Wstar i ≡ᵐ[P] indepMultiIto hB (M i)) ∧
      (∀ i, BrownianIntegrable ℱ P (H i)) ∧
      (∀ i, LocallyBrownianIntegrable ℱ P (H i)) ∧
      (∀ i, HasLaw (H i 1) (gaussianReal 0 1) P) ∧
      (∀ i, (hWstar.coord_isFilteredPreBrownianReal i).itoIntegral (H i) ≡ᵐ[P]
        indepMultiIto hB (fun k t ω ↦ H i t ω * M i k t ω)) ∧
      (∀ i, (hWstar.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) ≡ᵐ[P]
        multiLocalItoIntegral hB (fun k t ω ↦ H i t ω * M i k t ω)) ∧
      (multiLocalItoIntegral hWstar H ≡ᵐ[P]
        multiLocalItoIntegral hB (fun k t ω ↦ ∑ i : Fin 2, H i t ω * M i k t ω)) := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let B := multiWienerCoord (κ := Fin 2)
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord (Fin 2)
  have hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let M : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ
    | 0, 0 => fun _ _ ↦ Real.cos (Real.pi / 4)
    | 0, 1 => fun _ _ ↦ Real.sin (Real.pi / 4)
    | 1, 0 => fun _ _ ↦ -Real.sin (Real.pi / 4)
    | 1, 1 => fun _ _ ↦ Real.cos (Real.pi / 4)
  have hMp (i k : Fin 2) : IsStronglyPredictable ℱ (M i k) := by
    fin_cases i <;> fin_cases k <;> exact stronglyMeasurable_const
  have hMb (i k : Fin 2) (t : ℝ≥0) (ω : Ω) : |M i k t ω| ≤ 1 := by
    fin_cases i <;> fin_cases k
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
    · rw [abs_neg]; exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  have hM_orth (i j : Fin 2) (s : ℝ≥0) (ω : Ω) :
      ∑ k : Fin 2, M i k s ω * M j k s ω = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_two, M]
    · simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp
    · simp
    · simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let Wstar : Fin 2 → ℝ≥0 → Ω → ℝ :=
    fun i t ω ↦ ∑ k : Fin 2, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (M i k) t ω
  obtain ⟨hWstar, hcWstar⟩ :=
    isFilteredIndepPreBrownian_of_rowOrthonormal_itoIntegral hB hcB M hMp hM_orth
  have hWM (i : Fin 2) : Wstar i ≡ᵐ[P] indepMultiIto hB (M i) :=
    .of_forall fun ω t ↦ (indepMultiIto_apply hB (M i) t ω).symm
  let H : Fin 2 → ℝ≥0 → Ω → ℝ := B
  have hH_pred (i : Fin 2) : IsStronglyPredictable ℱ (H i) :=
    (adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord i)
  have hH_bi (i : Fin 2) : BrownianIntegrable ℱ P (H i) :=
    (hB.coord_isFilteredPreBrownianReal i).brownianIntegrable_self (hH_pred i)
  have hH_lbi (i : Fin 2) : LocallyBrownianIntegrable ℱ P (H i) :=
    (hH_bi i).locallyBrownianIntegrable
  have hH_law (i : Fin 2) : HasLaw (H i 1) (gaussianReal 0 1) P := by
    have hlaw := hasLaw_sub_multiWienerCoord i (zero_le_one : (0 : ℝ≥0) ≤ 1)
    have h0 : multiWienerCoord i 0 = 0 := funext (multiWienerCoord_zero i)
    rw [h0, sub_zero, tsub_zero] at hlaw
    exact hlaw
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, Wstar, M, H, hB, hWstar, hnt,
    rfl, rfl, rfl, rfl, hcB, hcWstar, hWM, hH_bi, hH_lbi, hH_law,
    fun i ↦ (hWstar.coord_isFilteredPreBrownianReal i).itoIntegral_sum_itoIntegral_indist
      (hcWstar i) hB hcB (hMp i) (hMb i) (hWM i) (hH_bi i),
    fun i ↦ (hWstar.coord_isFilteredPreBrownianReal i).localItoIntegral_sum_itoIntegral_indist
      (hcWstar i) hB hcB (hMp i) (hMb i) (hWM i) (hH_lbi i),
    multiLocalItoIntegral_sum_itoIntegral_indist hB hcB hMp hMb hWstar hcWstar hWM hH_lbi⟩

end Witness

end ProbabilityTheory

end
end
