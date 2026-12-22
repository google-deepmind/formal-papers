module

public import PaperLib.Probability.StochasticCalculus.CagladVariation

import Mathlib.Analysis.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Two-Regulator Initial-Jump Characterization in Càglàd BV

Total variation under disjoint-support oscillation and exact Jordan, jump, continuous-part, and
atomless Stieltjes measure characterization for càglàd bounded-variation trajectories driven by
two continuous monotone regulators with an initial jump at $t = 0$, proved under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.eVariationOn_sub_of_disjoint_oscillation`: exact total variation of
  $\ell^+ - \ell^-$ on $[a, b]$ when $\ell^+$ and $\ell^-$ increase only on separated levels
  separated by $\alpha < \beta$.
- `ProbabilityTheory.isCagladBVZero_of_twoRegulator_initialJump`: membership in
  `ProbabilityTheory.IsCagladBVZero` for two-regulator trajectories with initial jump at $0$.
- `ProbabilityTheory.cagladJump_zero_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladJumpPos_zero_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladJumpNeg_zero_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladJump_of_pos_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladJumpPos_of_pos_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladJumpNeg_of_pos_of_twoRegulator_initialJump`: exact initial and
  positive-time jump formulas.
- `ProbabilityTheory.cagladTotalVar_of_pos_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladPosPart_of_pos_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladNegPart_of_pos_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladContPos_of_twoRegulator_initialJump`,
  `ProbabilityTheory.cagladContNeg_of_twoRegulator_initialJump`,
  `ProbabilityTheory.measure_cagladContPosStieltjes_of_twoRegulator_initialJump`,
  `ProbabilityTheory.measure_cagladContNegStieltjes_of_twoRegulator_initialJump`: exact Jordan,
  continuous-part, and Stieltjes measure identifications.
- `ProbabilityTheory.cagladStepPlusRamp`, `ProbabilityTheory.isCagladBVZero_cagladStepPlusRamp`,
  `ProbabilityTheory.cagladJumpPos_cagladStepPlusRamp_zero`,
  `ProbabilityTheory.cagladContPos_cagladStepPlusRamp`,
  `ProbabilityTheory.not_isCagladBVZero_const_one`: positive and negative witnesses.

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Two-Regulator Initial-Jump Characterization -/

section TwoRegulator

variable {f ℓPos ℓNeg Z : ℝ≥0 → ℝ} {dPos dNeg α β : ℝ}

/-- Exact total variation on $[a, b] \subseteq \mathbb{R}_{\ge 0}$ of $\ell^+ - \ell^-$ under
disjoint-support oscillation separated by $\alpha < \beta$. -/
theorem eVariationOn_sub_of_disjoint_oscillation (hαβ : α < β) (hℓPos_mono : Monotone ℓPos)
    (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    {a b : ℝ≥0} (hab : a ≤ b) :
    eVariationOn (fun t ↦ ℓPos t - ℓNeg t) (Set.Icc a b) =
      ENNReal.ofReal ((ℓPos b - ℓPos a) + (ℓNeg b - ℓNeg a)) := by
  let g : ℝ≥0 → ℝ := fun t ↦ ℓPos t - ℓNeg t
  apply le_antisymm
  · calc eVariationOn (ℓPos - ℓNeg) (Set.Icc a b)
        ≤ eVariationOn ℓPos (Set.Icc a b) + eVariationOn ℓNeg (Set.Icc a b) := eVariationOn.sub_le
      _ = ENNReal.ofReal (ℓPos b - ℓPos a) + ENNReal.ofReal (ℓNeg b - ℓNeg a) := by
          simpa using congrArg₂ (· + ·)
            (hℓPos_mono.monotoneOn Set.univ |>.eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b))
            (hℓNeg_mono.monotoneOn Set.univ |>.eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b))
      _ = ENNReal.ofReal ((ℓPos b - ℓPos a) + (ℓNeg b - ℓNeg a)) :=
          (ENNReal.ofReal_add (sub_nonneg.mpr (hℓPos_mono hab))
            (sub_nonneg.mpr (hℓNeg_mono hab))).symm
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc a b)
        hZ.continuousOn
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (β - α) (sub_pos.mpr hαβ)
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (((b - a : ℝ≥0) : ℝ) / δ)
      have hba_pos : (0 : ℝ) < ((b - a : ℝ≥0) : ℝ) := by exact_mod_cast tsub_pos_of_lt hlt
      have hN_pos : 0 < N := by
        by_contra! hN0
        linarith [div_pos hba_pos hδ_pos, (show (N : ℝ) ≤ 0 by exact_mod_cast hN0)]
      have hmesh : ((b - a : ℝ≥0) : ℝ) / (N : ℝ) < δ :=
        (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
          ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
      let step : ℝ≥0 := (b - a) / (N : ℝ≥0)
      let I : ℕ → ℝ≥0 := fun k ↦ if k < N then a + (k : ℝ≥0) * step else b
      have hI_le_b : ∀ k < N, a + (k : ℝ≥0) * step ≤ b := fun k hk ↦ by
        have hkN : (k : ℝ≥0) * step ≤ b - a :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) zero_le).trans_eq
            (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne'))
        exact (add_le_add_right hkN a).trans_eq (add_tsub_cancel_of_le hab)
      have hI_mono : Monotone I := fun i j hij ↦ by
        dsimp only [I]; split_ifs with hi hj hj
        · exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) a
        · exact hI_le_b i hi
        · omega
        · exact le_rfl
      have hI0 : I 0 = a := by simp [I, hN_pos]
      have hIN : I N = b := by simp [I]
      have hsub_var : ∀ k < N,
          ENNReal.ofReal ((ℓPos (I (k + 1)) - ℓPos (I k)) + (ℓNeg (I (k + 1)) - ℓNeg (I k))) ≤
            eVariationOn g (Set.Icc (I k) (I (k + 1))) := fun k hk ↦ by
        have hIk_le : I k ≤ I (k + 1) := hI_mono (Nat.le_succ k)
        have hIk_mem : Set.Icc (I k) (I (k + 1)) ⊆ Set.Icc a b := fun u hu ↦
          ⟨hI0 ▸ (hI_mono (Nat.zero_le k)).trans hu.1,
            hu.2.trans (hIN ▸ hI_mono (Nat.succ_le_of_lt hk))⟩
        have hdiff_Ik : ((I (k + 1) : ℝ) - (I k : ℝ)) = ((b - a : ℝ≥0) : ℝ) / (N : ℝ) := by
          dsimp only [I]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
          by_cases hk1 : k + 1 < N
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]; push_cast [step]; ring
          · have hk_eq : k + 1 = N := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
              show (b : ℝ) = (a : ℝ) + ((b - a : ℝ≥0) : ℝ) from by
                exact_mod_cast (add_tsub_cancel_of_le hab).symm]
            have hkN : (k : ℝ) = (N : ℝ) - 1 := by
              have : (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hk_eq
              linarith
            push_cast [step]; rw [hkN]
            have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            field_simp; ring
        have hosc : ∀ u ∈ Set.Icc (I k) (I (k + 1)), ∀ v ∈ Set.Icc (I k) (I (k + 1)),
            |Z u - Z v| < β - α := fun u hu v hv ↦ by
          have hu1 : (I k : ℝ) ≤ u := hu.1; have hu2 : (u : ℝ) ≤ I (k + 1) := hu.2
          have hv1 : (I k : ℝ) ≤ v := hv.1; have hv2 : (v : ℝ) ≤ I (k + 1) := hv.2
          have hdle : dist u v ≤ (I (k + 1) : ℝ) - (I k : ℝ) := by
            rw [NNReal.dist_eq, abs_le]; constructor <;> linarith
          simpa [Real.dist_eq] using hδ u (hIk_mem hu) v (hIk_mem hv)
            (hdle.trans_lt (hdiff_Ik ▸ hmesh))
        have hflat_or :
            (ℓPos (I (k + 1)) = ℓPos (I k)) ∨ (ℓNeg (I (k + 1)) = ℓNeg (I k)) := by
          by_cases hgt : ∀ u ∈ Set.Icc (I k) (I (k + 1)), α < Z u
          · exact Or.inl (hflatPos hIk_le hgt)
          · push Not at hgt; obtain ⟨u₀, hu₀, _⟩ := hgt
            exact Or.inr (hflatNeg hIk_le fun u hu ↦ by
              linarith [abs_lt.mp (hosc u hu u₀ hu₀)])
        have habs_eq : |g (I (k + 1)) - g (I k)| =
            (ℓPos (I (k + 1)) - ℓPos (I k)) + (ℓNeg (I (k + 1)) - ℓNeg (I k)) := by
          dsimp only [g]; rcases hflat_or with hp | hn
          · rw [hp, show (ℓPos (I k) - ℓNeg (I (k + 1))) - (ℓPos (I k) - ℓNeg (I k)) =
              -(ℓNeg (I (k + 1)) - ℓNeg (I k)) by ring, abs_neg,
              abs_of_nonneg (sub_nonneg.mpr (hℓNeg_mono hIk_le)), sub_self, zero_add]
          · rw [hn, show (ℓPos (I (k + 1)) - ℓNeg (I k)) - (ℓPos (I k) - ℓNeg (I k)) =
              ℓPos (I (k + 1)) - ℓPos (I k) by ring,
              abs_of_nonneg (sub_nonneg.mpr (hℓPos_mono hIk_le)), sub_self, add_zero]
        calc ENNReal.ofReal ((ℓPos (I (k + 1)) - ℓPos (I k)) + (ℓNeg (I (k + 1)) - ℓNeg (I k)))
            = edist (g (I (k + 1))) (g (I k)) := by rw [edist_dist, Real.dist_eq, habs_eq]
          _ ≤ eVariationOn g (Set.Icc (I k) (I (k + 1))) :=
              eVariationOn.edist_le g ⟨hIk_le, le_rfl⟩ ⟨le_rfl, hIk_le⟩
      have htel : ∑ k ∈ Finset.range N,
          ENNReal.ofReal ((ℓPos (I (k + 1)) - ℓPos (I k)) + (ℓNeg (I (k + 1)) - ℓNeg (I k))) =
          ENNReal.ofReal ((ℓPos b - ℓPos a) + (ℓNeg b - ℓNeg a)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ add_nonneg
          (sub_nonneg.mpr (hℓPos_mono (hI_mono (Nat.le_succ k))))
          (sub_nonneg.mpr (hℓNeg_mono (hI_mono (Nat.le_succ k))))]
        congr 1; rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k ↦ ℓPos (I k)),
          Finset.sum_range_sub (fun k ↦ ℓNeg (I k)), hI0, hIN]
      rw [← htel, ← hI0, ← hIN, ← eVariationOn.sum' g hI_mono]
      exact Finset.sum_le_sum fun k hk ↦ hsub_var k (Finset.mem_range.mp hk)

private theorem eVariationOn_twoRegulator_Icc (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) :
    eVariationOn f (Set.Icc 0 t) = ENNReal.ofReal ((dPos + dNeg) + (ℓPos t + ℓNeg t)) := by
  let g : ℝ≥0 → ℝ := fun u ↦ ℓPos u - ℓNeg u
  have hg_cont : Continuous g := hℓPos_cont.sub hℓNeg_cont
  have hne : (𝓝[Set.Iic t ∩ Set.Ioi (0 : ℝ≥0)] (0 : ℝ≥0)).NeBot := by
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))]; infer_instance
  have htend : Tendsto f (𝓝[Set.Iic t ∩ Set.Ioi 0] 0) (𝓝 (dPos - dNeg)) := by
    have hc : Tendsto (fun u ↦ (dPos - dNeg) + g u) (𝓝[Set.Iic t ∩ Set.Ioi 0] 0)
        (𝓝 ((dPos - dNeg) + g 0)) :=
      (continuous_const.add hg_cont).continuousAt.continuousWithinAt
    simp only [g, hℓPos0, hℓNeg0, sub_zero, add_zero] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hf_eq u, ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hu.2) (lt_irrefl 0)]
  have hsplit := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist hne
    (zero_le : (0 : ℝ≥0) ≤ t) htend
  rw [show Set.Iic t ∩ Set.Ici (0 : ℝ≥0) = Set.Icc 0 t by ext; simp,
    show Set.Iic t ∩ Set.Ioi (0 : ℝ≥0) = Set.Ioc 0 t by ext u; exact and_comm] at hsplit
  have hoc_eq : eVariationOn f (Set.Ioc 0 t) = eVariationOn g (Set.Ioc 0 t) := by
    rw [eVariationOn.eq_of_eqOn (f' := fun u ↦ (dPos - dNeg) + g u)
      (fun u hu ↦ by rw [hf_eq u, ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hu.1) (lt_irrefl 0)])]
    exact eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ by simp [edist_dist]
  have hcont_oc : eVariationOn g (Set.Ioc 0 t) = eVariationOn g (Set.Icc 0 t) :=
    eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt
      hg_cont.continuousAt.continuousWithinAt
  have hg_var : eVariationOn g (Set.Icc 0 t) =
      ENNReal.ofReal ((ℓPos t - ℓPos 0) + (ℓNeg t - ℓNeg 0)) :=
    eVariationOn_sub_of_disjoint_oscillation hαβ hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg zero_le
  have hed : edist (f 0) (dPos - dNeg) = ENNReal.ofReal (dPos + dNeg) := by
    simp only [hf_eq 0, ↓reduceIte, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    rcases hd_disj with rfl | rfl
    · rw [zero_sub, abs_neg, abs_of_nonneg hdNeg, zero_add]
    · rw [sub_zero, abs_of_nonneg hdPos, add_zero]
  rw [hsplit, hoc_eq, hcont_oc, hg_var, hℓPos0, hℓNeg0, sub_zero, sub_zero, hed,
    ← ENNReal.ofReal_add (add_nonneg (hℓPos0 ▸ hℓPos_mono zero_le)
      (hℓNeg0 ▸ hℓNeg_mono zero_le)) (add_nonneg hdPos hdNeg), add_comm]

/-- A trajectory $f(0) = 0$, $f(t) = (d^+ - d^-) + (\ell^+(t) - \ell^-(t))$ ($t > 0$) driven by
two continuous monotone regulators with disjoint-support oscillation satisfies
`ProbabilityTheory.IsCagladBVZero`. -/
theorem isCagladBVZero_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t)) :
    IsCagladBVZero f := by
  rw [isCagladBVZero_iff_forall_Icc]
  have hcont_rhs : Continuous (fun u ↦ (dPos - dNeg) + (ℓPos u - ℓNeg u)) :=
    continuous_const.add (hℓPos_cont.sub hℓNeg_cont)
  refine ⟨by simp [hf_eq 0], ⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun T ↦ ?_⟩
  · rcases eq_zero_or_pos t with rfl | ht
    · simp [ContinuousWithinAt]
    · rw [ContinuousWithinAt, hf_eq t, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']
      refine hcont_rhs.continuousAt.continuousWithinAt.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with u hu
      rw [hf_eq u, ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.ne']
  · refine ⟨(dPos - dNeg) + (ℓPos t - ℓNeg t),
      hcont_rhs.continuousAt.continuousWithinAt.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
    simp [hf_eq u, ((zero_le : (0 : ℝ≥0) ≤ t).trans_lt hu).ne']
  · rcases eq_zero_or_pos T with rfl | hT
    · exact BoundedVariationOn.of_subsingleton (by simp)
    · rw [BoundedVariationOn, eVariationOn_twoRegulator_Icc hdPos hdNeg hd_disj hαβ hℓPos0 hℓNeg0
        hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq hT]
      exact ENNReal.ofReal_ne_top

private theorem rightLim_of_twoRegulator_initialJump
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    (t : ℝ≥0) : Function.rightLim f t = (dPos - dNeg) + (ℓPos t - ℓNeg t) := by
  refine rightLim_eq_of_tendsto ((continuous_const.add
    (hℓPos_cont.sub hℓNeg_cont)).continuousAt.continuousWithinAt.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  simp [hf_eq u, ((zero_le : (0 : ℝ≥0) ≤ t).trans_lt hu).ne']

/-- Initial jump $\Delta^+ f(0) = d^+ - d^-$ for a two-regulator trajectory. -/
theorem cagladJump_zero_of_twoRegulator_initialJump (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t)) :
    cagladJump f 0 = dPos - dNeg := by
  rw [cagladJump_apply, rightLim_of_twoRegulator_initialJump hℓPos_cont hℓNeg_cont hf_eq 0,
    hf_eq 0]
  simp [hℓPos0, hℓNeg0]

/-- Positive initial jump $\Delta^{+, +} f(0) = d^+$ for a two-regulator trajectory. -/
theorem cagladJumpPos_zero_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t)) :
    cagladJumpPos f 0 = dPos := by
  rw [cagladJumpPos_apply, cagladJump_zero_of_twoRegulator_initialJump hℓPos0 hℓNeg0
    hℓPos_cont hℓNeg_cont hf_eq]
  rcases hd_disj with rfl | rfl
  · rw [zero_sub, max_eq_left (by linarith)]
  · rw [sub_zero, max_eq_right hdPos]

/-- Negative initial jump $\Delta^{+, -} f(0) = d^-$ for a two-regulator trajectory. -/
theorem cagladJumpNeg_zero_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t)) :
    cagladJumpNeg f 0 = dNeg := by
  rw [cagladJumpNeg_apply, cagladJump_zero_of_twoRegulator_initialJump hℓPos0 hℓNeg0
    hℓPos_cont hℓNeg_cont hf_eq]
  rcases hd_disj with rfl | rfl
  · rw [zero_sub, neg_neg, max_eq_right hdNeg]
  · rw [sub_zero, max_eq_left (by linarith)]

/-- Vanishing of jumps $\Delta^+ f(t) = 0$ at all strictly positive times $t > 0$. -/
theorem cagladJump_of_pos_of_twoRegulator_initialJump
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) : cagladJump f t = 0 := by
  rw [cagladJump_apply, rightLim_of_twoRegulator_initialJump hℓPos_cont hℓNeg_cont hf_eq t,
    hf_eq t]
  simp [ht.ne']

/-- Vanishing of positive jumps $\Delta^{+, +} f(t) = 0$ for all $t > 0$. -/
theorem cagladJumpPos_of_pos_of_twoRegulator_initialJump
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) : cagladJumpPos f t = 0 := by
  rw [cagladJumpPos_apply, cagladJump_of_pos_of_twoRegulator_initialJump hℓPos_cont hℓNeg_cont
    hf_eq ht, max_self]

/-- Vanishing of negative jumps $\Delta^{+, -} f(t) = 0$ for all $t > 0$. -/
theorem cagladJumpNeg_of_pos_of_twoRegulator_initialJump
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) : cagladJumpNeg f t = 0 := by
  rw [cagladJumpNeg_apply, cagladJump_of_pos_of_twoRegulator_initialJump hℓPos_cont hℓNeg_cont
    hf_eq ht, neg_zero, max_self]

/-- Exact total variation $V_f(t) = (d^+ + d^-) + (\ell^+(t) + \ell^-(t))$ for $t > 0$. -/
theorem cagladTotalVar_of_pos_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) : cagladTotalVar f t = (dPos + dNeg) + (ℓPos t + ℓNeg t) := by
  rw [cagladTotalVar_apply, variationOnFromTo.eq_of_le f Set.univ (zero_le : (0 : ℝ≥0) ≤ t),
    Set.univ_inter, eVariationOn_twoRegulator_Icc hdPos hdNeg hd_disj hαβ hℓPos0 hℓNeg0 hℓPos_cont
      hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq ht,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg hdPos hdNeg)
      (add_nonneg (hℓPos0 ▸ hℓPos_mono zero_le) (hℓNeg0 ▸ hℓNeg_mono zero_le)))]

/-- Exact positive Jordan part $f^+(t) = d^+ + \ell^+(t)$ for $t > 0$. -/
theorem cagladPosPart_of_pos_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) : cagladPosPart f t = dPos + ℓPos t := by
  rw [cagladPosPart_apply, cagladTotalVar_of_pos_of_twoRegulator_initialJump hdPos hdNeg hd_disj
    hαβ hℓPos0 hℓNeg0 hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq ht,
    hf_eq t, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']
  ring

/-- Exact negative Jordan part $f^-(t) = d^- + \ell^-(t)$ for $t > 0$. -/
theorem cagladNegPart_of_pos_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    {t : ℝ≥0} (ht : 0 < t) : cagladNegPart f t = dNeg + ℓNeg t := by
  rw [cagladNegPart_apply, cagladTotalVar_of_pos_of_twoRegulator_initialJump hdPos hdNeg hd_disj
    hαβ hℓPos0 hℓNeg0 hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq ht,
    hf_eq t, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']
  ring

private theorem tsum_ite_lt_eq_of_zero_of_pos {Δ : ℝ≥0 → ℝ} {d : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (h0 : Δ 0 = d) (hpos : ∀ s : ℝ≥0, 0 < s → Δ s = 0) :
    (∑' s : ℝ≥0, if s < t then Δ s else 0) = d := by
  have hpt : (fun s : ℝ≥0 ↦ if s < t then Δ s else 0) = fun s ↦ if s = 0 then d else 0 := by
    ext s; rcases eq_zero_or_pos s with rfl | hs
    · simp [ht, h0]
    · by_cases hst : s < t <;> simp [hs.ne', hst, hpos s hs]
  rw [hpt, tsum_ite_eq]

/-- Exact continuous positive variation $(f^+)^{\mathrm{c}}(t) = \ell^+(t)$ for all $t \ge 0$. -/
theorem cagladContPos_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    (t : ℝ≥0) : cagladContPos f t = ℓPos t := by
  have hf := isCagladBVZero_of_twoRegulator_initialJump hdPos hdNeg hd_disj hαβ hℓPos0 hℓNeg0
    hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq
  rcases eq_zero_or_pos t with rfl | ht
  · rw [cagladContPos_zero hf, hℓPos0]
  · rw [cagladContPos_apply, cagladPosPart_of_pos_of_twoRegulator_initialJump hdPos hdNeg hd_disj
      hαβ hℓPos0 hℓNeg0 hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq ht,
      tsum_ite_lt_eq_of_zero_of_pos ht
        (cagladJumpPos_zero_of_twoRegulator_initialJump hdPos hdNeg hd_disj hℓPos0 hℓNeg0
          hℓPos_cont hℓNeg_cont hf_eq)
        fun s hs ↦
          cagladJumpPos_of_pos_of_twoRegulator_initialJump hℓPos_cont hℓNeg_cont hf_eq hs,
      add_sub_cancel_left]

/-- Exact continuous negative variation $(f^-)^{\mathrm{c}}(t) = \ell^-(t)$ for all $t \ge 0$. -/
theorem cagladContNeg_of_twoRegulator_initialJump (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg)
    (hd_disj : dPos = 0 ∨ dNeg = 0) (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t))
    (t : ℝ≥0) : cagladContNeg f t = ℓNeg t := by
  have hf := isCagladBVZero_of_twoRegulator_initialJump hdPos hdNeg hd_disj hαβ hℓPos0 hℓNeg0
    hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq
  rcases eq_zero_or_pos t with rfl | ht
  · rw [cagladContNeg_zero hf, hℓNeg0]
  · rw [cagladContNeg_apply, cagladNegPart_of_pos_of_twoRegulator_initialJump hdPos hdNeg hd_disj
      hαβ hℓPos0 hℓNeg0 hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg hf_eq ht,
      tsum_ite_lt_eq_of_zero_of_pos ht
        (cagladJumpNeg_zero_of_twoRegulator_initialJump hdPos hdNeg hd_disj hℓPos0 hℓNeg0
          hℓPos_cont hℓNeg_cont hf_eq)
        fun s hs ↦
          cagladJumpNeg_of_pos_of_twoRegulator_initialJump hℓPos_cont hℓNeg_cont hf_eq hs,
      add_sub_cancel_left]

/-- Identification of `(cagladContPosStieltjes f hf).measure` with `L.measure`. -/
theorem measure_cagladContPosStieltjes_of_twoRegulator_initialJump (hf : IsCagladBVZero f)
    (L : StieltjesFunction ℝ≥0) (hL : ∀ t, L t = ℓPos t)
    (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg) (hd_disj : dPos = 0 ∨ dNeg = 0)
    (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t)) :
    (cagladContPosStieltjes f hf).measure = L.measure := by
  congr 1; ext t
  rw [cagladContPosStieltjes_apply, hL, cagladContPos_of_twoRegulator_initialJump hdPos hdNeg
    hd_disj hαβ hℓPos0 hℓNeg0 hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg
    hf_eq t]

/-- Identification of `(cagladContNegStieltjes f hf).measure` with `L.measure`. -/
theorem measure_cagladContNegStieltjes_of_twoRegulator_initialJump (hf : IsCagladBVZero f)
    (L : StieltjesFunction ℝ≥0) (hL : ∀ t, L t = ℓNeg t)
    (hdPos : 0 ≤ dPos) (hdNeg : 0 ≤ dNeg) (hd_disj : dPos = 0 ∨ dNeg = 0)
    (hαβ : α < β) (hℓPos0 : ℓPos 0 = 0) (hℓNeg0 : ℓNeg 0 = 0)
    (hℓPos_cont : Continuous ℓPos) (hℓNeg_cont : Continuous ℓNeg)
    (hℓPos_mono : Monotone ℓPos) (hℓNeg_mono : Monotone ℓNeg) (hZ : Continuous Z)
    (hflatPos : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, α < Z u) → ℓPos t = ℓPos s)
    (hflatNeg : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → (∀ u ∈ Set.Icc s t, Z u < β) → ℓNeg t = ℓNeg s)
    (hf_eq : ∀ t : ℝ≥0, f t = if t = 0 then 0 else (dPos - dNeg) + (ℓPos t - ℓNeg t)) :
    (cagladContNegStieltjes f hf).measure = L.measure := by
  congr 1; ext t
  rw [cagladContNegStieltjes_apply, hL, cagladContNeg_of_twoRegulator_initialJump hdPos hdNeg
    hd_disj hαβ hℓPos0 hℓNeg0 hℓPos_cont hℓNeg_cont hℓPos_mono hℓNeg_mono hZ hflatPos hflatNeg
    hf_eq t]

end TwoRegulator

/-! ### 2. Explicit Step-Plus-Ramp and Negative Witnesses -/

/-- Explicit step-plus-ramp càglàd trajectory $f(0) = 0$, $f(t) = 2 + t$ for $t > 0$. -/
noncomputable def cagladStepPlusRamp (t : ℝ≥0) : ℝ :=
  if t = 0 then 0 else 2 + (t : ℝ)

theorem cagladStepPlusRamp_def :
    cagladStepPlusRamp = fun t : ℝ≥0 ↦ if t = 0 then 0 else 2 + (t : ℝ) := by rfl

@[simp, grind =]
theorem cagladStepPlusRamp_apply (t : ℝ≥0) :
    cagladStepPlusRamp t = if t = 0 then 0 else 2 + (t : ℝ) := by rfl

/-- `cagladStepPlusRamp` belongs to `ProbabilityTheory.IsCagladBVZero`. -/
theorem isCagladBVZero_cagladStepPlusRamp : IsCagladBVZero cagladStepPlusRamp :=
  isCagladBVZero_of_twoRegulator_initialJump (dPos := 2) (dNeg := 0)
    (ℓPos := fun t : ℝ≥0 ↦ (t : ℝ)) (ℓNeg := fun _ ↦ 0) (Z := fun _ ↦ -1) (α := -1) (β := 1)
    (by norm_num) le_rfl (Or.inr rfl) (by norm_num) NNReal.coe_zero rfl
    NNReal.continuous_coe continuous_const (fun _ _ h ↦ h) monotone_const continuous_const
    (fun s t hst h ↦ False.elim ((lt_irrefl (-1 : ℝ)) (h s ⟨le_rfl, hst⟩)))
    (fun _ _ _ _ ↦ rfl) fun t ↦ by simp

/-- Initial positive jump $\Delta^{+, +} f(0) = 2$ of `cagladStepPlusRamp`. -/
theorem cagladJumpPos_cagladStepPlusRamp_zero : cagladJumpPos cagladStepPlusRamp 0 = 2 :=
  cagladJumpPos_zero_of_twoRegulator_initialJump (dPos := 2) (dNeg := 0)
    (ℓPos := fun t : ℝ≥0 ↦ (t : ℝ)) (ℓNeg := fun _ ↦ 0)
    (by norm_num) le_rfl (Or.inr rfl) NNReal.coe_zero rfl
    NNReal.continuous_coe continuous_const fun t ↦ by simp

/-- Continuous positive variation $(f^+)^{\mathrm{c}}(t) = t$ of `cagladStepPlusRamp`. -/
theorem cagladContPos_cagladStepPlusRamp (t : ℝ≥0) :
    cagladContPos cagladStepPlusRamp t = (t : ℝ) :=
  cagladContPos_of_twoRegulator_initialJump (dPos := 2) (dNeg := 0)
    (ℓPos := fun t : ℝ≥0 ↦ (t : ℝ)) (ℓNeg := fun _ ↦ 0) (Z := fun _ ↦ -1) (α := -1) (β := 1)
    (by norm_num) le_rfl (Or.inr rfl) (by norm_num) NNReal.coe_zero rfl
    NNReal.continuous_coe continuous_const (fun _ _ h ↦ h) monotone_const continuous_const
    (fun s u hsu h ↦ False.elim ((lt_irrefl (-1 : ℝ)) (h s ⟨le_rfl, hsu⟩)))
    (fun _ _ _ _ ↦ rfl) (fun u ↦ by simp) t

/-- Negative witness: $t \mapsto 1$ does not satisfy `ProbabilityTheory.IsCagladBVZero`. -/
theorem not_isCagladBVZero_const_one : ¬ IsCagladBVZero (fun _ : ℝ≥0 ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero h.apply_zero

end ProbabilityTheory
