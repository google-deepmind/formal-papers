module

public import PaperLib.Probability.BrownianMotion.StrongMarkov

/-!
# Infinitely Many Brownian Sign Changes and Zero Crossings

This module proves that real one-dimensional Brownian motion oscillates across zero infinitely
often on every right neighborhood `(0, ε]` of the origin, and — via the strong Markov property —
oscillates across its stopped level infinitely often immediately after any almost-surely finite
stopping time:

1. **Immediate positive excursions (`IsPreBrownianReal.ae_exists_Ioc_pos`)**:
   for any pre-Brownian motion `W` under `P` and any `ε > 0`, almost surely there exists
   `t ∈ (0, ε]` with `W t ω > W 0 ω`. The proof evaluates `W` along the geometric sequence
   `s_k = ε · (N² + 1)^{-(m - k)}` (`1 ≤ k ≤ m`), isolating the independent Gaussian increments
   by the union bound and passing to `N → ∞` and then `m → ∞`.
2. **Infinitely many sign changes near zero (`IsPreBrownianReal.ae_forall_infinite_pos_and_neg_Ioc`,
   `IsPreBrownianReal.ae_forall_infinite_pos_and_neg_Icc`)**:
   by Brownian sign symmetry (`IsPreBrownianReal.neg`) and countable intersection over
   `ε_n = (n + 1)⁻¹`, almost surely for every `ε > 0` both `{t ∈ (0, ε] | 0 < W t ω}` and
   `{t ∈ (0, ε] | W t ω < 0}` are infinite.
3. **Infinitely many zero crossings (`IsBrownianReal.ae_forall_infinite_zero_Ioc`)**:
   for a continuous-path Brownian motion `W`, the intermediate value theorem between alternating
   strictly positive and strictly negative visits yields almost surely that for every `ε > 0`,
   `{t ∈ (0, ε] | W t ω = 0}` is infinite.
4. **Post-stopping-time oscillations**
   (`IsFilteredPreBrownianReal.ae_forall_infinite_signChanges_after_stoppingTime`):
   combining the zero-time result with the strong Markov property
   (`isBrownianReal_shiftedBrownian`), after any almost-surely finite stopping time `τ`, a filtered
   Brownian motion almost surely exceeds, falls below, and revisits `W (τ ω) ω` infinitely often
   in every `(τ ω, τ ω + ε]`.
5. **Domain-authentic Wiener-space witness (`exists_gluedWiener_signChanges_witness`)**:
   realizes both immediate sign changes/zeros near `0` and immediate level-`1` crossings after
   `levelPassageTime gluedWienerProcess 1` on `stdWienerInfinitePi`.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.ae_exists_Ioc_pos`,
  `ProbabilityTheory.IsPreBrownianReal.ae_forall_infinite_pos_and_neg_Ioc`,
  `ProbabilityTheory.IsPreBrownianReal.ae_forall_infinite_pos_and_neg_Icc`,
  `ProbabilityTheory.IsBrownianReal.ae_forall_infinite_zero_Ioc`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.ae_forall_infinite_signChanges_after_stoppingTime`.
* `ProbabilityTheory.exists_gluedWiener_signChanges_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Gaussian scaling and tail helpers -/

section GaussianHelpers

private lemma gaussianReal_map_inv_sqrt_mul {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).map (fun x : ℝ ↦ (Real.sqrt (v : ℝ))⁻¹ * x) = gaussianReal 0 1 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.eq
    change ((Real.sqrt (v : ℝ))⁻¹) ^ 2 * (v : ℝ) = 1
    rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']

private lemma gaussianReal_Iic_sqrt {v : ℝ≥0} (hv : 0 < v) :
    gaussianReal 0 v (Iic (Real.sqrt (v : ℝ))) = gaussianReal 0 1 (Iic 1) := by
  have hsqrt : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  rw [← gaussianReal_map_inv_sqrt_mul hv,
    Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor
  · intro hx
    have h := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hsqrt).le
    rwa [inv_mul_cancel₀ hsqrt.ne'] at h
  · intro hx
    have h := mul_le_mul_of_nonneg_left hx hsqrt.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul, mul_one] at h

private lemma gaussianReal_Iio_neg_mul_sqrt {v : ℝ≥0} (R : ℝ) (hv : 0 < v) :
    gaussianReal 0 v (Iio (-R * Real.sqrt (v : ℝ))) = gaussianReal 0 1 (Iio (-R)) := by
  have hsqrt : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  rw [← gaussianReal_map_inv_sqrt_mul hv,
    Measure.map_apply (measurable_const_mul _) measurableSet_Iio]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iio]
  constructor
  · intro hx
    have h := mul_lt_mul_of_pos_left hx (inv_pos.mpr hsqrt)
    rwa [mul_comm (-R) (Real.sqrt _), ← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul] at h
  · intro hx
    have h := mul_lt_mul_of_pos_left hx hsqrt
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul, mul_comm (Real.sqrt _) (-R)] at h

private lemma gaussianReal_std_Iic_one_lt_one : gaussianReal 0 1 (Iic (1 : ℝ)) < 1 := by
  have h_add : gaussianReal 0 1 (Iic (1 : ℝ)) + gaussianReal 0 1 (Ioi (1 : ℝ)) = 1 := by
    rw [← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi, measure_univ]
  have h_Ioi_pos : gaussianReal 0 1 (Ioi (1 : ℝ)) ≠ 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioi]
    intro hzero
    rw [lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)] at hzero
    have hfalse : ∀ᵐ x ∂(volume.restrict (Ioi (1 : ℝ))), False := by
      filter_upwards [hzero] with x hx
      exact (gaussianPDF_pos 0 one_ne_zero x).ne' hx
    rw [ae_iff] at hfalse
    have hvol : volume (Ioi (1 : ℝ)) = 0 := by
      simp at hfalse
    rw [Real.volume_Ioi] at hvol
    exact ENNReal.top_ne_zero hvol
  by_contra hge
  rw [not_lt] at hge
  have heq : gaussianReal 0 1 (Iic (1 : ℝ)) = 1 :=
    le_antisymm (measure_univ (μ := gaussianReal 0 1) ▸ measure_mono (subset_univ _)) hge
  rw [heq] at h_add
  exact h_Ioi_pos ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (h_add.trans (add_zero 1).symm))

private lemma tendsto_gaussianReal_std_Iio_neg_nat :
    Tendsto (fun N : ℕ ↦ gaussianReal 0 1 (Iio (-(N : ℝ)))) atTop (𝓝 0) := by
  have hanti : Antitone (fun N : ℕ ↦ Iio (-(N : ℝ))) := fun a b hab x hx ↦ by
    simp only [mem_Iio] at hx ⊢
    linarith [Nat.cast_le (α := ℝ).mpr hab]
  have hinter : (⋂ N : ℕ, Iio (-(N : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iio, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨N, hN⟩ := exists_nat_gt (-x)
    exact ⟨N, by linarith⟩
  have ht := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun N ↦ measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at ht

private lemma infinite_Ioc_of_forall_nat_exists {f : ℝ≥0 → ℝ} {ε : ℝ≥0} (hε : 0 < ε)
    (hseq : ∀ n : ℕ, ∃ t ∈ Ioc 0 ((n : ℝ≥0) + 1)⁻¹, 0 < f t) :
    {t ∈ Ioc 0 ε | 0 < f t}.Infinite := by
  intro hfin
  set S' : Set ℝ≥0 := {t ∈ Ioc 0 ε | 0 < f t}
  have hexists : ∀ δ : ℝ≥0, 0 < δ → ∃ t ∈ S', t ≤ δ := by
    intro δ hδ
    have hmin_pos : 0 < min ε δ := lt_min hε hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (min ε δ : ℝ)⁻¹
    have hinv_le : ((n : ℝ≥0) + 1)⁻¹ ≤ min ε δ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_inv,
        inv_le_comm₀ (by positivity) (NNReal.coe_pos.mpr hmin_pos)]
      push_cast
      linarith
    obtain ⟨t, ⟨ht_pos, ht_le⟩, hft⟩ := hseq n
    have ht_min : t ≤ min ε δ := ht_le.trans hinv_le
    exact ⟨t, ⟨⟨ht_pos, ht_min.trans (min_le_left _ _)⟩, hft⟩, ht_min.trans (min_le_right _ _)⟩
  obtain ⟨t₀, ht₀, _⟩ := hexists ε hε
  have hne : hfin.toFinset.Nonempty := ⟨t₀, hfin.mem_toFinset.mpr ht₀⟩
  let m : ℝ≥0 := hfin.toFinset.min' hne
  have hm_mem : m ∈ S' := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hm_pos : 0 < m := hm_mem.1.1
  obtain ⟨t₁, ht₁_mem, ht₁_le⟩ := hexists (m / 2) (half_pos hm_pos)
  have hm_le_t₁ : m ≤ t₁ := Finset.min'_le _ t₁ (hfin.mem_toFinset.mpr ht₁_mem)
  exact not_lt_of_ge (hm_le_t₁.trans ht₁_le) (NNReal.half_lt_self hm_pos.ne')

end GaussianHelpers

/-! ### Infinitely many sign changes and zero crossings -/

section SignChanges

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Geometric-grid upper bound on the probability that `W t ω - W 0 ω ≤ 0` throughout `(0, ε]`. -/
private lemma measure_nonpos_Ioc_le (hW : IsPreBrownianReal W P) {ε : ℝ≥0} (hε : 0 < ε)
    (m N : ℕ) (hN : 1 ≤ N) :
    P {ω | ∀ t ∈ Ioc 0 ε, W t ω - W 0 ω ≤ 0} ≤
      (gaussianReal 0 1 (Iic 1)) ^ m +
        (m : ℝ≥0∞) * gaussianReal 0 1 (Iio (-(N : ℝ))) := by
  let q : ℝ≥0 := (N : ℝ≥0) ^ 2 + 1
  have hq_pos : 0 < q := by positivity
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
  have hq_inv_le_one : q⁻¹ ≤ 1 := (inv_le_one₀ hq_pos).mpr (le_add_of_nonneg_left zero_le)
  let s : Fin (m + 1) → ℝ≥0 := fun k ↦ if k.val = 0 then 0 else ε * (q⁻¹) ^ (m - k.val)
  have hs_succ_pos (k : Fin m) : 0 < s k.succ := by
    simp only [s, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    exact mul_pos hε (pow_pos hq_inv_pos _)
  have hs_succ_le (k : Fin m) : s k.succ ≤ ε := by
    simp only [s, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    exact mul_le_of_le_one_right hε.le (pow_le_one₀ hq_inv_pos.le hq_inv_le_one)
  have hs_rel (k : Fin m) (hk : k.val ≠ 0) : s k.succ = q * s k.castSucc := by
    simp only [s, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, hk, ↓reduceIte]
    have hexp : m - k.val = (m - (k.val + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    calc
      ε * q⁻¹ ^ (m - (k.val + 1)) = 1 * (ε * q⁻¹ ^ (m - (k.val + 1))) := (one_mul _).symm
      _ = (q * q⁻¹) * (ε * q⁻¹ ^ (m - (k.val + 1))) := by rw [mul_inv_cancel₀ hq_pos.ne']
      _ = q * (q⁻¹ * (ε * q⁻¹ ^ (m - (k.val + 1)))) := by rw [mul_assoc]
      _ = q * (ε * (q⁻¹ * q⁻¹ ^ (m - (k.val + 1)))) := by rw [mul_left_comm q⁻¹ ε]
  have hs_strict : StrictMono s := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    by_cases hk : k.val = 0
    · have h0 : s k.castSucc = 0 := by simp only [s, Fin.val_castSucc, hk, ↓reduceIte]
      rw [h0]
      exact hs_succ_pos k
    · have hcast_pos : 0 < s k.castSucc := by
        simp only [s, Fin.val_castSucc, hk, ↓reduceIte]
        exact mul_pos hε (pow_pos hq_inv_pos _)
      rw [hs_rel k hk, add_mul, one_mul]
      exact lt_add_of_pos_left _ (mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) 2) hcast_pos)
  have hs_mono : Monotone s := hs_strict.monotone
  let v : Fin m → ℝ≥0 := fun k ↦ s k.succ - s k.castSucc
  have hv_pos (k : Fin m) : 0 < v k := tsub_pos_of_lt (hs_strict k.castSucc_lt_succ)
  let c : Fin m → ℝ := fun k ↦ Real.sqrt (v k : ℝ)
  let Y : Fin m → Ω → ℝ := fun k ω ↦ W (s k.succ) ω - W (s k.castSucc) ω
  let A : Fin m → Set Ω := fun k ↦ {ω | Y k ω ≤ c k}
  let E : Fin m → Set Ω := fun k ↦ {ω | W (s k.castSucc) ω - W 0 ω < -c k}
  have hS_sub : {ω | ∀ t ∈ Ioc 0 ε, W t ω - W 0 ω ≤ 0} ⊆
      (⋂ k : Fin m, A k) ∪ (⋃ k : Fin m, E k) := by
    intro ω hω
    by_cases hE : ∃ k : Fin m, ω ∈ E k
    · exact mem_union_right _ (mem_iUnion.mpr hE)
    · push Not at hE
      refine mem_union_left _ (mem_iInter.mpr fun k ↦ ?_)
      have h_le : W (s k.succ) ω - W 0 ω ≤ 0 := hω (s k.succ) ⟨hs_succ_pos k, hs_succ_le k⟩
      have h_ge : -c k ≤ W (s k.castSucc) ω - W 0 ω := not_lt.mp (hE k)
      change W (s k.succ) ω - W (s k.castSucc) ω ≤ c k
      linarith
  have hA_meas (k : Fin m) : P (A k) = gaussianReal 0 1 (Iic 1) := by
    have hlaw : HasLaw (Y k) (gaussianReal 0 (v k)) P :=
      hW.hasLaw_sub_of_le (hs_mono k.castSucc_le_succ)
    change P (Y k ⁻¹' Iic (c k)) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq]
    exact gaussianReal_Iic_sqrt (hv_pos k)
  have hinter_eq : P (⋂ k : Fin m, A k) = (gaussianReal 0 1 (Iic 1)) ^ m := by
    have hind := hW.hasIndepIncrements m s hs_mono
    change P (⋂ k : Fin m, Y k ⁻¹' Iic (c k)) = _
    rw [hind.meas_iInter (fun k ↦ ⟨Iic (c k), measurableSet_Iic, rfl⟩)]
    calc
      ∏ k : Fin m, P (A k) = ∏ _k : Fin m, gaussianReal 0 1 (Iic 1) :=
        Finset.prod_congr rfl fun k _ ↦ hA_meas k
      _ = (gaussianReal 0 1 (Iic 1)) ^ m := by simp
  have hE_bound (k : Fin m) : P (E k) ≤ gaussianReal 0 1 (Iio (-(N : ℝ))) := by
    by_cases hk : k.val = 0
    · have hs0 : s k.castSucc = 0 := by simp only [s, Fin.val_castSucc, hk, ↓reduceIte]
      have hc_pos : 0 < c k := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hv_pos k))
      have hE_empty : E k = ∅ := by
        ext ω
        simp only [E, hs0, sub_self, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        linarith
      rw [hE_empty, measure_empty]
      exact zero_le
    · have hcast_pos : 0 < s k.castSucc := by
        simp only [s, Fin.val_castSucc, hk, ↓reduceIte]
        exact mul_pos hε (pow_pos hq_inv_pos _)
      have hv_eq : (v k : ℝ) = (N : ℝ) ^ 2 * (s k.castSucc : ℝ) := by
        rw [NNReal.coe_sub (hs_mono k.castSucc_le_succ)]
        have hrel := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (hs_rel k hk)
        dsimp only [q] at hrel
        push_cast at hrel
        linarith
      have hc_eq : -c k = -(N : ℝ) * Real.sqrt (s k.castSucc : ℝ) := by
        change -Real.sqrt (v k : ℝ) = _
        rw [hv_eq, Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq (Nat.cast_nonneg N)]
        ring
      have hlaw : HasLaw (W (s k.castSucc) - W 0) (gaussianReal 0 (s k.castSucc)) P := by
        simpa only [tsub_zero] using hW.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ s k.castSucc)
      change P ((W (s k.castSucc) - W 0) ⁻¹' Iio (-c k)) ≤ _
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
        hlaw.map_eq, hc_eq, gaussianReal_Iio_neg_mul_sqrt (N : ℝ) hcast_pos]
  calc
    P {ω | ∀ t ∈ Ioc 0 ε, W t ω - W 0 ω ≤ 0}
        ≤ P ((⋂ k : Fin m, A k) ∪ (⋃ k : Fin m, E k)) := measure_mono hS_sub
    _ ≤ P (⋂ k : Fin m, A k) + P (⋃ k : Fin m, E k) := measure_union_le _ _
    _ ≤ P (⋂ k : Fin m, A k) + ∑ k : Fin m, P (E k) :=
        add_le_add le_rfl (measure_iUnion_fintype_le P E)
    _ = (gaussianReal 0 1 (Iic 1)) ^ m + ∑ k : Fin m, P (E k) := by rw [hinter_eq]
    _ ≤ (gaussianReal 0 1 (Iic 1)) ^ m +
          ∑ _k : Fin m, gaussianReal 0 1 (Iio (-(N : ℝ))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hE_bound k)
    _ = (gaussianReal 0 1 (Iic 1)) ^ m +
          (m : ℝ≥0∞) * gaussianReal 0 1 (Iio (-(N : ℝ))) := by simp

/-- **Immediate positive Brownian excursions**: for any pre-Brownian motion `W` under `P` and any
`ε > 0`, almost surely there exists `t ∈ (0, ε]` with `0 < W t ω - W 0 ω`. -/
theorem IsPreBrownianReal.ae_exists_Ioc_pos (hW : IsPreBrownianReal W P) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ t ∈ Ioc 0 ε, 0 < W t ω - W 0 ω := by
  rw [ae_iff]
  push Not
  set S : Set Ω := {ω | ∀ t ∈ Ioc 0 ε, W t ω - W 0 ω ≤ 0}
  let p : ℝ≥0∞ := gaussianReal 0 1 (Iic 1)
  have hbound_m (m : ℕ) : P S ≤ p ^ m := by
    have hlim : Tendsto (fun N : ℕ ↦ p ^ m + (m : ℝ≥0∞) * gaussianReal 0 1 (Iio (-(N : ℝ))))
        atTop (𝓝 (p ^ m)) := by
      simpa [mul_zero, add_zero] using tendsto_const_nhds.add
        (ENNReal.Tendsto.const_mul tendsto_gaussianReal_std_Iio_neg_nat
          (Or.inr (ENNReal.natCast_ne_top m)))
    exact ge_of_tendsto hlim
      (eventually_atTop.mpr ⟨1, fun N hN ↦ measure_nonpos_Ioc_le hW hε m N hN⟩)
  have hpow : Tendsto (fun m : ℕ ↦ p ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one gaussianReal_std_Iic_one_lt_one
  exact le_antisymm (ge_of_tendsto hpow (Eventually.of_forall hbound_m)) zero_le

/-- **Infinitely many Brownian sign changes on `(0, ε]`**: almost surely, for every `ε > 0`, a
pre-Brownian motion `W` takes both strictly positive and strictly negative values at infinitely
many times in `(0, ε]`. -/
theorem IsPreBrownianReal.ae_forall_infinite_pos_and_neg_Ioc (hW : IsPreBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      {t ∈ Ioc 0 ε | 0 < W t ω}.Infinite ∧ {t ∈ Ioc 0 ε | W t ω < 0}.Infinite := by
  have hpos_seq : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t ∈ Ioc 0 ((n : ℝ≥0) + 1)⁻¹, 0 < W t ω - W 0 ω :=
    ae_all_iff.mpr fun n ↦ hW.ae_exists_Ioc_pos (by positivity)
  have hneg_seq : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t ∈ Ioc 0 ((n : ℝ≥0) + 1)⁻¹, W t ω - W 0 ω < 0 := by
    refine ae_all_iff.mpr fun n ↦ ?_
    filter_upwards [hW.neg.ae_exists_Ioc_pos (ε := ((n : ℝ≥0) + 1)⁻¹) (by positivity)] with ω hω
    obtain ⟨t, ht, hlt⟩ := hω
    exact ⟨t, ht, by simp only [Pi.neg_apply] at hlt; linarith⟩
  filter_upwards [hW.eval_zero_ae_eq_zero, hpos_seq, hneg_seq] with ω h0 hpos hneg
  intro ε hε
  refine ⟨infinite_Ioc_of_forall_nat_exists (f := fun t ↦ W t ω) hε fun n ↦ ?_, ?_⟩
  · obtain ⟨t, ht, hgt⟩ := hpos n
    rw [h0, sub_zero] at hgt
    exact ⟨t, ht, hgt⟩
  · have heq : {t ∈ Ioc 0 ε | W t ω < 0} = {t ∈ Ioc 0 ε | 0 < -W t ω} := by
      ext t
      simp only [mem_ofPred_eq, Left.neg_pos_iff]
    rw [heq]
    refine infinite_Ioc_of_forall_nat_exists (f := fun t ↦ -W t ω) hε fun n ↦ ?_
    obtain ⟨t, ht, hlt⟩ := hneg n
    rw [h0, sub_zero] at hlt
    exact ⟨t, ht, neg_pos.mpr hlt⟩

/-- **Infinitely many Brownian sign changes on `[0, ε]`**: almost surely, for every `ε > 0`, a
pre-Brownian motion `W` takes both strictly positive and strictly negative values at infinitely
many times in `[0, ε]`. -/
theorem IsPreBrownianReal.ae_forall_infinite_pos_and_neg_Icc (hW : IsPreBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      {t ∈ Icc 0 ε | 0 < W t ω}.Infinite ∧ {t ∈ Icc 0 ε | W t ω < 0}.Infinite := by
  filter_upwards [hW.ae_forall_infinite_pos_and_neg_Ioc] with ω hω
  intro ε hε
  obtain ⟨hpos, hneg⟩ := hω ε hε
  refine ⟨hpos.mono (show {t ∈ Ioc 0 ε | 0 < W t ω} ⊆ {t ∈ Icc 0 ε | 0 < W t ω} from
      fun _ ht ↦ ⟨Ioc_subset_Icc_self ht.1, ht.2⟩),
    hneg.mono (show {t ∈ Ioc 0 ε | W t ω < 0} ⊆ {t ∈ Icc 0 ε | W t ω < 0} from
      fun _ ht ↦ ⟨Ioc_subset_Icc_self ht.1, ht.2⟩)⟩

/-- **Infinitely many Brownian zeros near the origin**: for a continuous-path Brownian motion `W`,
almost surely for every `ε > 0`, `{t ∈ (0, ε] | W t ω = 0}` is infinite. -/
theorem IsBrownianReal.ae_forall_infinite_zero_Ioc (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → {t ∈ Ioc 0 ε | W t ω = 0}.Infinite := by
  filter_upwards [hW.cont, hW.toIsPreBrownianReal.ae_forall_infinite_pos_and_neg_Ioc] with
    ω hcont hsign
  intro ε hε hfin
  set Z : Set ℝ≥0 := {t ∈ Ioc 0 ε | W t ω = 0}
  have hexists : ∀ δ : ℝ≥0, 0 < δ → δ ≤ ε → ∃ z ∈ Z, z ≤ δ := by
    intro δ hδ hδε
    obtain ⟨t₁, ⟨⟨ht₁_pos, ht₁_le⟩, hWt₁⟩⟩ := (hsign δ hδ).1.nonempty
    obtain ⟨t₂, ⟨⟨ht₂_pos, ht₂_le⟩, hWt₂⟩⟩ := (hsign t₁ ht₁_pos).2.nonempty
    have hcont_Icc : ContinuousOn (fun r : ℝ ↦ W r.toNNReal ω) (Icc (t₂ : ℝ) (t₁ : ℝ)) :=
      (hcont.comp continuous_real_toNNReal).continuousOn
    have hmem : (0 : ℝ) ∈ Icc (W (t₂ : ℝ).toNNReal ω) (W (t₁ : ℝ).toNNReal ω) := by
      simp only [Real.toNNReal_coe]
      exact ⟨hWt₂.le, hWt₁.le⟩
    obtain ⟨z, ⟨hz_lo, hz_hi⟩, hWz⟩ := intermediate_value_Icc (NNReal.coe_le_coe.mpr ht₂_le)
      hcont_Icc hmem
    have hz_nonneg : 0 ≤ z := (NNReal.coe_nonneg t₂).trans hz_lo
    let z' : ℝ≥0 := ⟨z, hz_nonneg⟩
    have hz'_pos : 0 < z' := lt_of_lt_of_le ht₂_pos (NNReal.coe_le_coe.mp hz_lo)
    have hz'_le_δ : z' ≤ δ :=
      (NNReal.coe_le_coe.mp (show (z' : ℝ) ≤ (t₁ : ℝ) from hz_hi)).trans ht₁_le
    have hWz' : W z' ω = 0 := by
      dsimp only at hWz
      rwa [Real.toNNReal_of_nonneg hz_nonneg] at hWz
    exact ⟨z', ⟨⟨hz'_pos, hz'_le_δ.trans hδε⟩, hWz'⟩, hz'_le_δ⟩
  obtain ⟨z₀, hz₀, _⟩ := hexists ε hε le_rfl
  have hne : hfin.toFinset.Nonempty := ⟨z₀, hfin.mem_toFinset.mpr hz₀⟩
  let m : ℝ≥0 := hfin.toFinset.min' hne
  have hm_mem : m ∈ Z := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hm_pos : 0 < m := hm_mem.1.1
  have hm_half_le : m / 2 ≤ ε := (NNReal.half_lt_self hm_pos.ne').le.trans hm_mem.1.2
  obtain ⟨z₁, hz₁_mem, hz₁_le⟩ := hexists (m / 2) (half_pos hm_pos) hm_half_le
  have hm_le_z₁ : m ≤ z₁ := Finset.min'_le _ z₁ (hfin.mem_toFinset.mpr hz₁_mem)
  exact not_lt_of_ge (hm_le_z₁.trans hz₁_le) (NNReal.half_lt_self hm_pos.ne')

end SignChanges

end ProbabilityTheory

/-! ### Post-stopping-time sign changes via the strong Markov property -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section PostStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Post-stopping-time Brownian oscillations**: for a filtered pre-Brownian motion `W` with
almost-surely continuous sample paths and an almost-surely finite `ℱ`-stopping time `τ`, almost
surely for every `ε > 0` the process exceeds `W (τ ω) ω`, falls below `W (τ ω) ω`, and revisits
`W (τ ω) ω` at infinitely many offsets `t ∈ (0, ε]`. -/
theorem ae_forall_infinite_signChanges_after_stoppingTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      {t ∈ Ioc 0 ε | W ((τ ω).untopD 0) ω < W (t + (τ ω).untopD 0) ω}.Infinite ∧
      {t ∈ Ioc 0 ε | W (t + (τ ω).untopD 0) ω < W ((τ ω).untopD 0) ω}.Infinite ∧
      {t ∈ Ioc 0 ε | W (t + (τ ω).untopD 0) ω = W ((τ ω).untopD 0) ω}.Infinite := by
  have hsh : IsBrownianReal (shiftedBrownian W τ) P :=
    hW.isBrownianReal_shiftedBrownian hcont hτ hτ_fin
  filter_upwards [hsh.toIsPreBrownianReal.ae_forall_infinite_pos_and_neg_Ioc,
    hsh.ae_forall_infinite_zero_Ioc] with ω hsign hzero
  intro ε hε
  obtain ⟨hpos, hneg⟩ := hsign ε hε
  have h0 := hzero ε hε
  refine ⟨?_, ?_, ?_⟩
  · convert hpos using 1
    ext t
    simp only [mem_ofPred_eq, shiftedBrownian_apply, sub_pos]
  · convert hneg using 1
    ext t
    simp only [mem_ofPred_eq, shiftedBrownian_apply, sub_neg]
  · convert h0 using 1
    ext t
    simp only [mem_ofPred_eq, shiftedBrownian_apply, sub_eq_zero]

end PostStopping

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic Wiener-space witness -/

namespace ProbabilityTheory

/-- **Domain-authentic Wiener-space witness for Brownian sign changes and post-hitting
oscillations**: on `stdWienerInfinitePi` with `gluedWienerProcess`, almost every path changes sign
and hits zero infinitely often in every `(0, ε]`, and after the first-passage time
`τ = levelPassageTime gluedWienerProcess 1` almost every path crosses above, below, and equal to
level `1` infinitely often in every `(τ ω, τ ω + ε]`. -/
theorem exists_gluedWiener_signChanges_witness :
    let τ : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 := levelPassageTime gluedWienerProcess 1
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ∀ ε : ℝ≥0, 0 < ε →
        {t ∈ Ioc 0 ε | 0 < gluedWienerProcess t ω}.Infinite ∧
        {t ∈ Ioc 0 ε | gluedWienerProcess t ω < 0}.Infinite ∧
        {t ∈ Ioc 0 ε | gluedWienerProcess t ω = 0}.Infinite) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ∀ ε : ℝ≥0, 0 < ε →
        {t ∈ Ioc 0 ε | 1 < gluedWienerProcess (t + (τ ω).untopD 0) ω}.Infinite ∧
        {t ∈ Ioc 0 ε | gluedWienerProcess (t + (τ ω).untopD 0) ω < 1}.Infinite ∧
        {t ∈ Ioc 0 ε | gluedWienerProcess (t + (τ ω).untopD 0) ω = 1}.Infinite) := by
  intro τ
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal
      (Filtration.natural gluedWienerProcess hmeas) gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont : ∀ ω, Continuous (gluedWienerProcess · ω) := continuous_gluedWienerProcess
  have hτ : IsStoppingTime (Filtration.natural gluedWienerProcess hmeas) τ :=
    isStoppingTime_levelPassageTime hW.adapted hcont 1
  have hτ_fin : ∀ᵐ ω ∂stdWienerInfinitePi, τ ω ≠ ⊤ := by
    have hprob : stdWienerInfinitePi {ω | τ ω < ⊤} = 1 := by
      have h := hW.prob_levelPassageTime_driftedBrownian_lt_top
        hcont (fun ω ↦ gluedWienerProcess_zero ω) (μ := 0) le_rfl (a := 1) zero_lt_one
      simpa only [driftedBrownian_zero_one, τ] using h
    have hcompl : stdWienerInfinitePi {ω | ¬τ ω < ⊤} = 0 := by
      have hmeas_lt : MeasurableSet {ω | τ ω < ⊤} :=
        (measurable_levelPassageTime measurable_gluedWienerProcess hcont 1) measurableSet_Iio
      have := measure_compl hmeas_lt (measure_ne_top stdWienerInfinitePi _)
      rw [hprob, measure_univ, tsub_self] at this
      exact this
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hcompl
    simp only [mem_ofPred_eq, not_lt, top_le_iff]
    exact not_not.mp hω
  have hzero_sign : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ ε : ℝ≥0, 0 < ε →
      {t ∈ Ioc 0 ε | 0 < gluedWienerProcess t ω}.Infinite ∧
      {t ∈ Ioc 0 ε | gluedWienerProcess t ω < 0}.Infinite ∧
      {t ∈ Ioc 0 ε | gluedWienerProcess t ω = 0}.Infinite := by
    filter_upwards [isPreBrownianReal_gluedWienerProcess.ae_forall_infinite_pos_and_neg_Ioc,
      isBrownianReal_gluedWienerProcess.ae_forall_infinite_zero_Ioc] with ω hsign hzero
    intro ε hε
    exact ⟨(hsign ε hε).1, (hsign ε hε).2, hzero ε hε⟩
  have hpost : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ ε : ℝ≥0, 0 < ε →
      {t ∈ Ioc 0 ε | 1 < gluedWienerProcess (t + (τ ω).untopD 0) ω}.Infinite ∧
      {t ∈ Ioc 0 ε | gluedWienerProcess (t + (τ ω).untopD 0) ω < 1}.Infinite ∧
      {t ∈ Ioc 0 ε | gluedWienerProcess (t + (τ ω).untopD 0) ω = 1}.Infinite := by
    filter_upwards [hτ_fin, hW.ae_forall_infinite_signChanges_after_stoppingTime
      (Eventually.of_forall hcont) hτ hτ_fin] with ω hfin hosc
    have hhit : gluedWienerProcess ((τ ω).untopD 0) ω = 1 :=
      (levelPassageTime_spec_of_lt_top (hcont ω)
        (by simp [gluedWienerProcess_zero]) (lt_top_iff_ne_top.mpr hfin)).1
    intro ε hε
    simpa only [hhit] using hosc ε hε
  exact ⟨inferInstance, hzero_sign, hpost⟩

end ProbabilityTheory
