module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Bessel Synthesis Operators and Power-of-Two Finite-Sum Inequalities

Bessel family synthesis characterizations in inner product and Hilbert spaces over `𝕜`
(`[RCLike 𝕜]`), inductive power-of-two finite-sum Cauchy–Schwarz inequalities, and sharp
finite-dimensional witnesses.

## Main declarations

- Power-of-two finite-sum inequalities (`InnerProductSpace`): `norm_sum_finset_sq_le_two_pow`,
  `norm_sum_range_sq_le_two_pow`, `norm_sum_fin_sq_le_two_pow`, `norm_sum_univ_sq_le_two_pow`,
  `sq_sum_finset_le_two_pow`, `sq_sum_range_le_two_pow`, `sq_sum_fin_le_two_pow`.
- Finite-support Bessel criterion & operator-norm bounds (`InnerProductSpace`):
  `isBesselFamily_of_finset_norm_sum_sq_le`, `IsBesselFamily.norm_sum_sq_le`,
  `isBesselFamily_iff_finset_norm_sum_sq_le`, `IsBesselFamily.norm_analysisCLM_sq_le`,
  `clm_hasSum_smul_iff_single`, `isBesselFamily_of_norm_synthesisCLM_opNorm_sq_le`,
  `isBesselFamily_of_synthesisCLM_single_opNorm_sq_le`,
  `isBesselFamily_of_synthesisCLM_apply_sq_le`,
  `isBesselFamily_of_synthesisCLM_single_apply_sq_le`.
- Synthesis convergence & complete characterization (`InnerProductSpace`):
  `IsBesselFamily.summable_smul`, `IsBesselFamily.tsum_smul_eq_synthesisCLM`,
  `IsBesselFamily.summable_smul_of_summable_norm_sq`, `IsBesselFamily.norm_synthesisCLM_sq_le`,
  `IsBesselFamily.norm_synthesisCLM_apply_sq_le`, `IsBesselFamily.norm_tsum_smul_sq_le`,
  `hasSum_synthesisCLM_of_finset_norm_sum_sq_le`, `summable_smul_of_finset_norm_sum_sq_le`,
  `summable_smul_of_finset_norm_sum_sq_le_of_summable_norm_sq`,
  `hasSum_tsum_smul_of_finset_norm_sum_sq_le`,
  `norm_tsum_smul_sq_le_of_finset_norm_sum_sq_le`, `IsBesselFamily.synthesisCLM_eq_of_hasSum`,
  `IsBesselFamily.synthesisCLM_eq_of_single`, `exists_isBesselFamily_synthesisCLM_eq_of_hasSum`,
  `exists_isBesselFamily_synthesisCLM_eq_of_single`,
  `isBesselFamily_iff_exists_norm_synthesisCLM_sq_le`,
  `isBesselFamily_iff_exists_synthesisCLM_single_sq_le`,
  `isBesselFamily_iff_exists_synthesisCLM_apply_sq_le`.
- Non-vacuity and sharpness witnesses (`InnerProductSpace`):
  `exists_norm_sum_fin_sq_sharp_and_strict_two_pow`,
  `exists_bessel_synthesis_witness_and_sharpness`.

## References

* Hari Krishan Malhotra, Manisha Chhillar, Lalit Kumar Vashisht, *Discrete frames of non-uniform
  shifts in frequency domain*, arXiv:2508.00389 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Power-of-two inductive finite-sum inequalities -/

section PowerTwoCauchySchwarz

/-- Inductive power-of-two bound on the squared norm of a finite sum in any seminormed additive
group: `‖∑ i ∈ s, w i‖ ^ 2 ≤ 2 ^ (s.card - 1) * ∑ i ∈ s, ‖w i‖ ^ 2`. -/
theorem norm_sum_finset_sq_le_two_pow {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (w : ι → E) :
    ‖∑ i ∈ s, w i‖ ^ 2 ≤ 2 ^ (s.card - 1) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hcard : 1 ≤ s.card := Finset.card_pos.mpr hs
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ s.card := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ s.card := pow_le_pow_right₀ (by norm_num) hcard
      have h2 : ‖w a + ∑ i ∈ s, w i‖ ^ 2 ≤ 2 * ‖w a‖ ^ 2 + 2 * ‖∑ i ∈ s, w i‖ ^ 2 := by
        have htri : ‖w a + ∑ i ∈ s, w i‖ ≤ ‖w a‖ + ‖∑ i ∈ s, w i‖ := norm_add_le _ _
        have hsq : ‖w a + ∑ i ∈ s, w i‖ ^ 2 ≤ (‖w a‖ + ‖∑ i ∈ s, w i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [sq_nonneg (‖w a‖ - ‖∑ i ∈ s, w i‖)]
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ (s.card - 1) = (2 : ℝ) ^ s.card := by
        rw [← pow_succ', Nat.sub_add_cancel hcard]
      rw [Nat.add_sub_cancel, ← h2pow]
      calc ‖w a + ∑ i ∈ s, w i‖ ^ 2
          ≤ 2 * ‖w a‖ ^ 2 + 2 * ‖∑ i ∈ s, w i‖ ^ 2 := h2
        _ ≤ (2 : ℝ) ^ s.card * ‖w a‖ ^ 2 +
            2 * ((2 : ℝ) ^ (s.card - 1) * ∑ i ∈ s, ‖w i‖ ^ 2) := by
            gcongr
        _ = 2 * (2 : ℝ) ^ (s.card - 1) * (‖w a‖ ^ 2 + ∑ i ∈ s, ‖w i‖ ^ 2) := by
            rw [← h2pow]
            ring

/-- Inductive power-of-two bound for `Finset.range t` partial sums in any seminormed additive
group: `‖∑ k ∈ Finset.range t, w k‖ ^ 2 ≤ 2 ^ (t - 1) * ∑ k ∈ Finset.range t, ‖w k‖ ^ 2`. -/
theorem norm_sum_range_sq_le_two_pow {E : Type*} [SeminormedAddCommGroup E] (w : ℕ → E) (t : ℕ) :
    ‖∑ k ∈ Finset.range t, w k‖ ^ 2 ≤ 2 ^ (t - 1) * ∑ k ∈ Finset.range t, ‖w k‖ ^ 2 := by
  simpa [Finset.card_range] using norm_sum_finset_sq_le_two_pow (Finset.range t) w

/-- Inductive power-of-two bound for `Fin t`-indexed sums in any seminormed additive group:
`‖∑ k : Fin t, w k‖ ^ 2 ≤ 2 ^ (t - 1) * ∑ k : Fin t, ‖w k‖ ^ 2`. -/
theorem norm_sum_fin_sq_le_two_pow {E : Type*} [SeminormedAddCommGroup E] {t : ℕ}
    (w : Fin t → E) :
    ‖∑ k : Fin t, w k‖ ^ 2 ≤ 2 ^ (t - 1) * ∑ k : Fin t, ‖w k‖ ^ 2 := by
  simpa [Finset.card_univ, Fintype.card_fin] using norm_sum_finset_sq_le_two_pow Finset.univ w

/-- Inductive power-of-two bound for finite sums over `Fintype ι` in any seminormed additive
group: `‖∑ i : ι, w i‖ ^ 2 ≤ 2 ^ (Fintype.card ι - 1) * ∑ i : ι, ‖w i‖ ^ 2`. -/
theorem norm_sum_univ_sq_le_two_pow {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι]
    (w : ι → E) :
    ‖∑ i : ι, w i‖ ^ 2 ≤ 2 ^ (Fintype.card ι - 1) * ∑ i : ι, ‖w i‖ ^ 2 := by
  simpa [Finset.card_univ] using norm_sum_finset_sq_le_two_pow Finset.univ w

/-- Inductive power-of-two bound for finite sums of real numbers:
`(∑ i ∈ s, a i) ^ 2 ≤ 2 ^ (s.card - 1) * ∑ i ∈ s, a i ^ 2`. -/
theorem sq_sum_finset_le_two_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ 2 ^ (s.card - 1) * ∑ i ∈ s, a i ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_sum_finset_sq_le_two_pow s a

/-- Inductive power-of-two bound for `Finset.range t` sums of real numbers:
`(∑ k ∈ Finset.range t, a k) ^ 2 ≤ 2 ^ (t - 1) * ∑ k ∈ Finset.range t, a k ^ 2`. -/
theorem sq_sum_range_le_two_pow (a : ℕ → ℝ) (t : ℕ) :
    (∑ k ∈ Finset.range t, a k) ^ 2 ≤ 2 ^ (t - 1) * ∑ k ∈ Finset.range t, a k ^ 2 := by
  simpa [Finset.card_range] using sq_sum_finset_le_two_pow (Finset.range t) a

/-- Inductive power-of-two bound for `Fin t`-indexed sums of real numbers:
`(∑ k : Fin t, a k) ^ 2 ≤ 2 ^ (t - 1) * ∑ k : Fin t, a k ^ 2`. -/
theorem sq_sum_fin_le_two_pow {t : ℕ} (a : Fin t → ℝ) :
    (∑ k : Fin t, a k) ^ 2 ≤ 2 ^ (t - 1) * ∑ k : Fin t, a k ^ 2 := by
  simpa [Finset.card_univ, Fintype.card_fin] using sq_sum_finset_le_two_pow Finset.univ a

end PowerTwoCauchySchwarz

/-! ### Finite-support squared synthesis criterion and operator-norm bounds -/

section FiniteSumAndOperatorNorm

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma memℓp_two_of_summable_norm_sq {α E : Type*} [NormedAddCommGroup E]
    {c : α → E} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) : Memℓp c 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  exact memℓp_gen (by simpa [h2, Real.rpow_two] using hc)

private lemma lp_norm_sq_eq_tsum {α E : Type*} [NormedAddCommGroup E]
    (c : lp (fun _ : α ↦ E) 2) : ‖c‖ ^ 2 = ∑' i, ‖c i‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at h
  simpa [Real.rpow_two] using h

private lemma opNorm_sq_le_of_forall_apply_sq_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {B : ℝ} (hB : 0 ≤ B)
    {T : E →L[𝕜] F} (happly : ∀ x : E, ‖T x‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ‖T‖ ^ 2 ≤ B := by
  have hle : ‖T‖ ≤ √B := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg B) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (√B * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB]
      exact happly x
    rw [← Real.sqrt_sq (norm_nonneg (T x))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  calc ‖T‖ ^ 2 ≤ (√B) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hle 2
    _ = B := Real.sq_sqrt hB

/-- A family `w : ι → H` in an inner product space satisfying `0 ≤ B` and the squared finite-sum
synthesis bound `‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2` is a `B`-Bessel family. -/
theorem isBesselFamily_of_finset_norm_sum_sq_le {w : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2) :
    IsBesselFamily 𝕜 w B := by
  have hsqrt : IsBesselFamily 𝕜 w ((√B) ^ 2) := by
    refine isBesselFamily_of_finset_synthesis_bound fun s c ↦ ?_
    have hnn : 0 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ (√B * √(∑ i ∈ s, ‖c i‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hnn]
      exact hbound s c
    rw [← Real.sqrt_sq (norm_nonneg (∑ i ∈ s, c i • w i))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  simpa [Real.sq_sqrt hB] using hsqrt

/-- A `B`-Bessel family satisfies the squared finite-sum synthesis bound
`‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2`, without requiring completeness of `H`. -/
theorem IsBesselFamily.norm_sum_sq_le {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (s : Finset ι) (c : ι → 𝕜) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  set u : H := ∑ i ∈ s, c i • v i
  by_cases hu : ‖u‖ ^ 2 = 0
  · rw [hu]
    exact mul_nonneg hv.nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hu_pos : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu)
  have hre : ‖u‖ ^ 2 = ∑ i ∈ s, RCLike.re (conj (c i) * ⟪v i, u⟫_𝕜) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) u]
    simp only [u, sum_inner, inner_smul_left, map_sum]
  have hle1 : ‖u‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ * ‖⟪v i, u⟫_𝕜‖ := by
    rw [hre]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (RCLike.re_le_norm _).trans_eq (by simp [norm_mul])
  have hle2 : (‖u‖ ^ 2) * (‖u‖ ^ 2) ≤ (‖u‖ ^ 2) * (B * ∑ i ∈ s, ‖c i‖ ^ 2) := by
    calc (‖u‖ ^ 2) * (‖u‖ ^ 2) = (‖u‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ i ∈ s, ‖c i‖ * ‖⟪v i, u⟫_𝕜‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle1 2
      _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * (∑ i ∈ s, ‖⟪v i, u⟫_𝕜‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq s _ _
      _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * (∑' i, ‖⟪v i, u⟫_𝕜‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ((hv.summable u).sum_le_tsum s fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * (B * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hv.tsum_le u) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (‖u‖ ^ 2) * (B * ∑ i ∈ s, ‖c i‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle2 hu_pos

/-- Characterization of `B`-Bessel families in arbitrary inner product spaces via the squared
finite-support synthesis inequality. -/
theorem isBesselFamily_iff_finset_norm_sum_sq_le {v : ι → H} {B : ℝ} :
    IsBesselFamily 𝕜 v B ↔
      0 ≤ B ∧ ∀ (s : Finset ι) (c : ι → 𝕜),
        ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2 :=
  ⟨fun hv ↦ ⟨hv.nonneg, hv.norm_sum_sq_le⟩,
    fun ⟨hB, hbound⟩ ↦ isBesselFamily_of_finset_norm_sum_sq_le hB hbound⟩

/-- Squared operator norm bound `‖hv.analysisCLM‖ ^ 2 ≤ B` for a `B`-Bessel family. -/
theorem IsBesselFamily.norm_analysisCLM_sq_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) : ‖hv.analysisCLM‖ ^ 2 ≤ B := by
  calc ‖hv.analysisCLM‖ ^ 2 ≤ (√B) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv.norm_analysisCLM_le 2
    _ = B := Real.sq_sqrt hv.nonneg

/-- A continuous `𝕜`-linear operator `T : ℓ²(ι, 𝕜) →L[𝕜] H` satisfies unconditional series
synthesis `HasSum (fun i ↦ c i • v i) (T c)` for all `c : ℓ²(ι, 𝕜)` iff it maps each standard
unit vector `lp.single 2 i 1` to `v i`. -/
theorem clm_hasSum_smul_iff_single [DecidableEq ι] {v : ι → H}
    (T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H) :
    (∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c)) ↔
      ∀ i : ι, T (lp.single 2 i 1) = v i := by
  refine ⟨fun hT i ↦ ?_, fun hT c ↦ ?_⟩
  · have hi := hT (lp.single 2 i (1 : 𝕜))
    have hterm : (fun j : ι ↦ ((lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜)) j) • v j) =
        fun j : ι ↦ if j = i then v i else 0 := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [lp.single_apply]
      · simp [lp.single_apply, hji]
    rw [hterm] at hi
    exact hi.unique (hasSum_ite_eq i (v i))
  · have hc : HasSum (fun i ↦ lp.single 2 i (c i)) c :=
      lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top c
    have hmap := T.hasSum hc
    have hterm : (fun i ↦ T (lp.single 2 i (c i))) = fun i ↦ c i • v i := by
      funext i
      have hsmul : lp.single (E := fun _ : ι ↦ 𝕜) 2 i (c i) =
          (c i : 𝕜) • lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, hT i]
    rwa [hterm] at hmap

/-- If a bounded `𝕜`-linear map `T : ℓ²(ι, 𝕜) →L[𝕜] H` maps each standard unit vector
`lp.single 2 i 1` to `v i` and satisfies `‖T‖ ^ 2 ≤ B`, then `v` is a `B`-Bessel family. -/
theorem isBesselFamily_of_synthesisCLM_single_opNorm_sq_le [DecidableEq ι]
    {v : ι → H} {B : ℝ} {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ i : ι, T (lp.single 2 i 1) = v i) (hnorm : ‖T‖ ^ 2 ≤ B) :
    IsBesselFamily 𝕜 v B := by
  refine isBesselFamily_of_finset_norm_sum_sq_le ((sq_nonneg ‖T‖).trans hnorm) fun s c ↦ ?_
  let cs : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (c i)
  have hTcs : T cs = ∑ i ∈ s, c i • v i := by
    simp only [cs, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : lp.single (E := fun _ : ι ↦ 𝕜) 2 i (c i) =
        c i • lp.single (E := fun _ : ι ↦ 𝕜) 2 i (1 : 𝕜) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, hT i]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hcs_norm : ‖cs‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) c s
    rw [h2] at hn
    simpa [cs, Real.rpow_two] using hn
  calc ‖∑ i ∈ s, c i • v i‖ ^ 2 = ‖T cs‖ ^ 2 := by rw [hTcs]
    _ ≤ (‖T‖ * ‖cs‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm cs) 2
    _ = ‖T‖ ^ 2 * ‖cs‖ ^ 2 := mul_pow _ _ _
    _ ≤ B * ‖cs‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
    _ = B * ∑ i ∈ s, ‖c i‖ ^ 2 := by rw [hcs_norm]

/-- If a bounded `𝕜`-linear map `T : ℓ²(ι, 𝕜) →L[𝕜] H` synthesizes `v` unconditionally via
`HasSum (fun i ↦ c i • v i) (T c)` and satisfies `‖T‖ ^ 2 ≤ B`, then `v` is a `B`-Bessel
family. -/
theorem isBesselFamily_of_norm_synthesisCLM_opNorm_sq_le {v : ι → H} {B : ℝ}
    {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c))
    (hnorm : ‖T‖ ^ 2 ≤ B) :
    IsBesselFamily 𝕜 v B := by
  classical
  exact isBesselFamily_of_synthesisCLM_single_opNorm_sq_le
    ((clm_hasSum_smul_iff_single T).mp hT) hnorm

/-- Pointwise operator-bound variant of `isBesselFamily_of_norm_synthesisCLM_opNorm_sq_le`: if
`0 ≤ B` and `T : ℓ²(ι, 𝕜) →L[𝕜] H` synthesizes `v` with `‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2` for all `c`,
then `v` is a `B`-Bessel family. -/
theorem isBesselFamily_of_synthesisCLM_apply_sq_le {v : ι → H} {B : ℝ} (hB : 0 ≤ B)
    {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c))
    (happly : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2) :
    IsBesselFamily 𝕜 v B :=
  isBesselFamily_of_norm_synthesisCLM_opNorm_sq_le hT
    (opNorm_sq_le_of_forall_apply_sq_le hB happly)

/-- Pointwise operator-bound variant with standard unit vector action: if `0 ≤ B` and
`T : ℓ²(ι, 𝕜) →L[𝕜] H` satisfies `T (lp.single 2 i 1) = v i` and `‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2`
for all `c`, then `v` is a `B`-Bessel family. -/
theorem isBesselFamily_of_synthesisCLM_single_apply_sq_le [DecidableEq ι] {v : ι → H} {B : ℝ}
    (hB : 0 ≤ B) {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ i : ι, T (lp.single 2 i 1) = v i)
    (happly : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2) :
    IsBesselFamily 𝕜 v B :=
  isBesselFamily_of_synthesisCLM_single_opNorm_sq_le hT
    (opNorm_sq_le_of_forall_apply_sq_le hB happly)

end FiniteSumAndOperatorNorm

/-! ### Synthesis convergence and complete Bessel characterization -/

section CompleteSynthesis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Unconditional summability of `i ↦ c i • v i` for any Bessel family `v` and `c : ℓ²(ι, 𝕜)`. -/
theorem IsBesselFamily.summable_smul {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) : Summable (fun i ↦ c i • v i) :=
  (hv.hasSum_synthesisCLM c).summable

/-- Identification `(∑' i, c i • v i) = hv.synthesisCLM c` for a Bessel family `v` in a complete
Hilbert space. -/
theorem IsBesselFamily.tsum_smul_eq_synthesisCLM {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) : (∑' i, c i • v i) = hv.synthesisCLM c :=
  (hv.hasSum_synthesisCLM c).tsum_eq

/-- Unconditional summability of `i ↦ c i • v i` for any Bessel family `v` and square-summable
scalar family `c : ι → 𝕜`. -/
theorem IsBesselFamily.summable_smul_of_summable_norm_sq {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    Summable (fun i ↦ c i • v i) :=
  hv.summable_smul ⟨c, memℓp_two_of_summable_norm_sq hc⟩

/-- Squared operator norm bound `‖hv.synthesisCLM‖ ^ 2 ≤ B` for a `B`-Bessel family in a complete
Hilbert space. -/
theorem IsBesselFamily.norm_synthesisCLM_sq_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) : ‖hv.synthesisCLM‖ ^ 2 ≤ B := by
  calc ‖hv.synthesisCLM‖ ^ 2 ≤ (√B) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv.norm_synthesisCLM_le 2
    _ = B := Real.sq_sqrt hv.nonneg

/-- Pointwise squared synthesis norm bound `‖hv.synthesisCLM c‖ ^ 2 ≤ B * ‖c‖ ^ 2`. -/
theorem IsBesselFamily.norm_synthesisCLM_apply_sq_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    ‖hv.synthesisCLM c‖ ^ 2 ≤ B * ‖c‖ ^ 2 :=
  calc ‖hv.synthesisCLM c‖ ^ 2 ≤ (‖hv.synthesisCLM‖ * ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv.synthesisCLM.le_opNorm c) 2
    _ = ‖hv.synthesisCLM‖ ^ 2 * ‖c‖ ^ 2 := mul_pow _ _ _
    _ ≤ B * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_right hv.norm_synthesisCLM_sq_le (sq_nonneg _)

/-- Squared synthesis norm bound `‖∑' i, c i • v i‖ ^ 2 ≤ B * ∑' i, ‖c i‖ ^ 2` for any
square-summable sequence `c : ι → 𝕜`. -/
theorem IsBesselFamily.norm_tsum_smul_sq_le {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B)
    {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    ‖∑' i, c i • v i‖ ^ 2 ≤ B * ∑' i, ‖c i‖ ^ 2 := by
  let clp : lp (fun _ : ι ↦ 𝕜) 2 := ⟨c, memℓp_two_of_summable_norm_sq hc⟩
  have hsum : (∑' i, c i • v i) = hv.synthesisCLM clp :=
    hv.tsum_smul_eq_synthesisCLM clp
  have hnorm : ‖clp‖ ^ 2 = ∑' i, ‖c i‖ ^ 2 := lp_norm_sq_eq_tsum clp
  rw [hsum, ← hnorm]
  exact hv.norm_synthesisCLM_apply_sq_le clp

/-- Synthesis `HasSum` convergence in a complete Hilbert space directly from the finite-support
squared synthesis bound. -/
theorem hasSum_synthesisCLM_of_finset_norm_sum_sq_le {w : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    HasSum (fun i ↦ c i • w i)
      ((isBesselFamily_of_finset_norm_sum_sq_le hB hbound).synthesisCLM c) :=
  (isBesselFamily_of_finset_norm_sum_sq_le hB hbound).hasSum_synthesisCLM c

/-- Unconditional summability of `i ↦ c i • w i` for `c : ℓ²(ι, 𝕜)` directly from the
finite-support squared synthesis bound. -/
theorem summable_smul_of_finset_norm_sum_sq_le {w : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    Summable (fun i ↦ c i • w i) :=
  (isBesselFamily_of_finset_norm_sum_sq_le hB hbound).summable_smul c

/-- Unconditional summability of `i ↦ c i • w i` for `Summable (fun i ↦ ‖c i‖ ^ 2)` directly from
the finite-support squared synthesis bound. -/
theorem summable_smul_of_finset_norm_sum_sq_le_of_summable_norm_sq {w : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    Summable (fun i ↦ c i • w i) :=
  (isBesselFamily_of_finset_norm_sum_sq_le hB hbound).summable_smul_of_summable_norm_sq hc

/-- Unconditional `HasSum` expansion to `∑' i, c i • w i` for square-summable coefficients under a
finite-support squared synthesis bound. -/
theorem hasSum_tsum_smul_of_finset_norm_sum_sq_le {w : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    HasSum (fun i ↦ c i • w i) (∑' i, c i • w i) :=
  (summable_smul_of_finset_norm_sum_sq_le_of_summable_norm_sq hB hbound hc).hasSum

/-- Squared norm bound `‖∑' i, c i • w i‖ ^ 2 ≤ B * ∑' i, ‖c i‖ ^ 2` directly from a
finite-support squared synthesis bound. -/
theorem norm_tsum_smul_sq_le_of_finset_norm_sum_sq_le {w : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • w i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    {c : ι → 𝕜} (hc : Summable (fun i ↦ ‖c i‖ ^ 2)) :
    ‖∑' i, c i • w i‖ ^ 2 ≤ B * ∑' i, ‖c i‖ ^ 2 :=
  (isBesselFamily_of_finset_norm_sum_sq_le hB hbound).norm_tsum_smul_sq_le hc

/-- Uniqueness of the synthesis operator: any bounded linear operator `T : ℓ²(ι, 𝕜) →L[𝕜] H`
synthesizing `v` unconditionally coincides with `hv.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_eq_of_hasSum {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c)) :
    hv.synthesisCLM = T := by
  ext c
  exact (hv.hasSum_synthesisCLM c).unique (hT c)

/-- Uniqueness of the synthesis operator from its action on standard unit vectors
`lp.single 2 i 1`. -/
theorem IsBesselFamily.synthesisCLM_eq_of_single [DecidableEq ι] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ i : ι, T (lp.single 2 i 1) = v i) :
    hv.synthesisCLM = T :=
  hv.synthesisCLM_eq_of_hasSum ((clm_hasSum_smul_iff_single T).mpr hT)

/-- Any bounded linear operator `T : ℓ²(ι, 𝕜) →L[𝕜] H` synthesizing `v` unconditionally with
`‖T‖ ^ 2 ≤ B` witnesses that `v` is a `B`-Bessel family with `hv.synthesisCLM = T`. -/
theorem exists_isBesselFamily_synthesisCLM_eq_of_hasSum {v : ι → H} {B : ℝ}
    {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c))
    (hnorm : ‖T‖ ^ 2 ≤ B) :
    ∃ hv : IsBesselFamily 𝕜 v B, hv.synthesisCLM = T :=
  let hv := isBesselFamily_of_norm_synthesisCLM_opNorm_sq_le hT hnorm
  ⟨hv, hv.synthesisCLM_eq_of_hasSum hT⟩

/-- Any bounded linear operator `T : ℓ²(ι, 𝕜) →L[𝕜] H` sending `lp.single 2 i 1` to `v i` with
`‖T‖ ^ 2 ≤ B` witnesses that `v` is a `B`-Bessel family with `hv.synthesisCLM = T`. -/
theorem exists_isBesselFamily_synthesisCLM_eq_of_single [DecidableEq ι] {v : ι → H} {B : ℝ}
    {T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H}
    (hT : ∀ i : ι, T (lp.single 2 i 1) = v i) (hnorm : ‖T‖ ^ 2 ≤ B) :
    ∃ hv : IsBesselFamily 𝕜 v B, hv.synthesisCLM = T :=
  let hv := isBesselFamily_of_synthesisCLM_single_opNorm_sq_le hT hnorm
  ⟨hv, hv.synthesisCLM_eq_of_single hT⟩

/-- Synthesis-operator equivalence for `B`-Bessel families in a complete Hilbert space: `v` is a
`B`-Bessel family iff there exists a bounded `𝕜`-linear synthesis operator `T : ℓ²(ι, 𝕜) →L[𝕜] H`
with `HasSum (fun i ↦ c i • v i) (T c)` and `‖T‖ ^ 2 ≤ B`. -/
theorem isBesselFamily_iff_exists_norm_synthesisCLM_sq_le {v : ι → H} {B : ℝ} :
    IsBesselFamily 𝕜 v B ↔
      ∃ T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
        (∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c)) ∧ ‖T‖ ^ 2 ≤ B :=
  ⟨fun hv ↦ ⟨hv.synthesisCLM, hv.hasSum_synthesisCLM, hv.norm_synthesisCLM_sq_le⟩,
    fun ⟨_, hT, hnorm⟩ ↦ isBesselFamily_of_norm_synthesisCLM_opNorm_sq_le hT hnorm⟩

/-- Standard-basis synthesis-operator equivalence for `B`-Bessel families in a complete Hilbert
space: `v` is `B`-Bessel iff there exists `T : ℓ²(ι, 𝕜) →L[𝕜] H` mapping `lp.single 2 i 1` to
`v i` with `‖T‖ ^ 2 ≤ B`. -/
theorem isBesselFamily_iff_exists_synthesisCLM_single_sq_le [DecidableEq ι] {v : ι → H} {B : ℝ} :
    IsBesselFamily 𝕜 v B ↔
      ∃ T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
        (∀ i : ι, T (lp.single 2 i 1) = v i) ∧ ‖T‖ ^ 2 ≤ B := by
  rw [isBesselFamily_iff_exists_norm_synthesisCLM_sq_le]
  exact exists_congr fun T ↦ and_congr_left fun _ ↦ clm_hasSum_smul_iff_single T

/-- Pointwise squared-norm synthesis-operator equivalence for `B`-Bessel families (`0 ≤ B`) in a
complete Hilbert space. -/
theorem isBesselFamily_iff_exists_synthesisCLM_apply_sq_le {v : ι → H} {B : ℝ} (hB : 0 ≤ B) :
    IsBesselFamily 𝕜 v B ↔
      ∃ T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H,
        (∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ c i • v i) (T c)) ∧
          ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ‖T c‖ ^ 2 ≤ B * ‖c‖ ^ 2 :=
  ⟨fun hv ↦ ⟨hv.synthesisCLM, hv.hasSum_synthesisCLM, hv.norm_synthesisCLM_apply_sq_le⟩,
    fun ⟨_, hT, happly⟩ ↦ isBesselFamily_of_synthesisCLM_apply_sq_le hB hT happly⟩

end CompleteSynthesis

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Equality and strictness witnesses for the inductive power-of-two finite-sum inequalities:
1. Equality holds at `t = 1` (`![1]`) and `t = 2` (`![1, 1]`).
2. Strict inequality holds at `t = 2` under cancellation (`![1, -1]`).
3. At `t = 3`, `![1, 1, 1]` attains tight Cauchy–Schwarz equality (`9 = 3 * 3`) while the
   power-of-two bound is strictly larger (`9 < 2 ^ (3 - 1) * 3 = 12`). -/
theorem exists_norm_sum_fin_sq_sharp_and_strict_two_pow :
    (∃ w₁ : Fin 1 → ℂ, ‖∑ k : Fin 1, w₁ k‖ ^ 2 = 2 ^ (1 - 1) * ∑ k : Fin 1, ‖w₁ k‖ ^ 2) ∧
    (∃ w₂ : Fin 2 → ℂ, ‖∑ k : Fin 2, w₂ k‖ ^ 2 = 2 ^ (2 - 1) * ∑ k : Fin 2, ‖w₂ k‖ ^ 2) ∧
    (∃ w₂' : Fin 2 → ℂ, ‖∑ k : Fin 2, w₂' k‖ ^ 2 < 2 ^ (2 - 1) * ∑ k : Fin 2, ‖w₂' k‖ ^ 2) ∧
    (∃ a : Fin 3 → ℝ,
      (∑ k : Fin 3, a k) ^ 2 = (3 : ℝ) * ∑ k : Fin 3, a k ^ 2 ∧
      (∑ k : Fin 3, a k) ^ 2 < 2 ^ (3 - 1) * ∑ k : Fin 3, a k ^ 2) := by
  refine ⟨⟨![1], ?_⟩, ⟨![1, 1], ?_⟩, ⟨![1, -1], ?_⟩, ⟨![1, 1, 1], ?_, ?_⟩⟩
  · simp
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]

private def diagTwoFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

private lemma isBesselFamily_diagTwoFinTwo : IsBesselFamily ℂ diagTwoFinTwo 4 := by
  refine isBesselFamily_of_finset_norm_sum_sq_le (by norm_num) fun s c ↦ ?_
  let d : Fin 2 → ℂ := fun i ↦ if i ∈ s then c i else 0
  have hsum : ∑ i ∈ s, c i • diagTwoFinTwo i = ∑ i : Fin 2, d i • diagTwoFinTwo i := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [d, hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [d, hi]
  have hvec : (∑ i : Fin 2, d i • diagTwoFinTwo i) = WithLp.toLp 2 ![d 0, 2 * d 1] := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two, diagTwoFinTwo, mul_comm]
  have hnorm_sum : ‖∑ i ∈ s, c i • diagTwoFinTwo i‖ ^ 2 = ‖d 0‖ ^ 2 + 4 * ‖d 1‖ ^ 2 := by
    rw [hsum, hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    ring
  have hcoeff : ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := by
    have hsub : ∑ i : Fin 2, ‖d i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [d, hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [d, hi]
    rw [← hsub, Fin.sum_univ_two]
  have hd0 : 0 ≤ ‖d 0‖ ^ 2 := sq_nonneg _
  linarith

/-- Non-vacuity and sharpness witnesses for Bessel synthesis in `EuclideanSpace ℂ (Fin 2)`:
1. The redundant Mercedes-Benz `(3 / 2)`-tight frame satisfies `‖hv.synthesisCLM‖ ^ 2 = 3 / 2`
   and has a nontrivial synthesis kernel.
2. An anisotropic orthogonal pair `(e₀, 2 e₁)` is `4`-Bessel by the finite-sum criterion, attains
   sharp synthesis operator norm squared `‖hw.synthesisCLM‖ ^ 2 = 4`, and fails to be `B`-Bessel
   for any `B < 4`.
3. The constant nonzero sequence `ℕ → EuclideanSpace ℂ (Fin 2)` fails to be `B`-Bessel for every
   `B : ℝ` and admits a `c ∈ ℓ²(ℕ, ℂ)` whose synthesis series is not summable. -/
theorem exists_bessel_synthesis_witness_and_sharpness :
    (∃ hv : IsBesselFamily ℂ mercedesBenzFrame (3 / 2),
      ‖hv.synthesisCLM‖ ^ 2 = 3 / 2 ∧
      ∃ c : lp (fun _ : Fin 3 ↦ ℂ) 2, c ≠ 0 ∧ hv.synthesisCLM c = 0) ∧
    (∃ w : Fin 2 → EuclideanSpace ℂ (Fin 2), ∃ hw : IsBesselFamily ℂ w 4,
      ‖hw.synthesisCLM‖ ^ 2 = 4 ∧
      ∀ B : ℝ, B < 4 → ¬ IsBesselFamily ℂ w B) ∧
    (∃ w : ℕ → EuclideanSpace ℂ (Fin 2),
      (∀ B : ℝ, ¬ IsBesselFamily ℂ w B) ∧
      ∃ c : lp (fun _ : ℕ ↦ ℂ) 2, ¬ Summable (fun n ↦ c n • w n)) := by
  have hmb : IsBesselFamily ℂ mercedesBenzFrame (3 / 2) :=
    (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).isBesselFamily
  refine ⟨⟨hmb, ?_, ?_⟩, ⟨diagTwoFinTwo, isBesselFamily_diagTwoFinTwo, ?_, ?_⟩, ?_⟩
  · have hle := hmb.norm_synthesisCLM_sq_le
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hnorm_an : ‖hmb.analysisCLM e₀‖ ^ 2 = 3 / 2 := by
      rw [hmb.norm_analysisCLM_apply_sq]
      have htf :=
        (isHilbertFrame_iff.mp (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame)).2.2 e₀
      simpa [he₀] using htf.2.2.antisymm htf.2.1
    have hge : 3 / 2 ≤ ‖hmb.synthesisCLM‖ ^ 2 := by
      have h1 : 3 / 2 ≤ ‖hmb.analysisCLM‖ ^ 2 := by
        have hop := hmb.analysisCLM.le_opNorm e₀
        rw [he₀, mul_one] at hop
        calc 3 / 2 = ‖hmb.analysisCLM e₀‖ ^ 2 := hnorm_an.symm
          _ ≤ ‖hmb.analysisCLM‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      rwa [IsBesselFamily.synthesisCLM_def, LinearIsometryEquiv.norm_map]
    exact hle.antisymm hge
  · by_contra hker
    push Not at hker
    have hinj : Function.Injective hmb.synthesisCLM :=
      (injective_iff_map_eq_zero _).mpr fun c hc ↦ by_contra fun hne ↦ hker c hne hc
    exact not_isRieszBasis_mercedesBenzFrame (3 / 2) (3 / 2)
      ((isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).isRieszBasis_of_injective_synthesisCLM
        hinj)
  · have hle := isBesselFamily_diagTwoFinTwo.norm_synthesisCLM_sq_le
    let e₁ : lp (fun _ : Fin 2 ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
    have hTe₁ : isBesselFamily_diagTwoFinTwo.synthesisCLM e₁ = diagTwoFinTwo 1 := by
      simp [e₁]
    have hnorm_Te₁ : ‖isBesselFamily_diagTwoFinTwo.synthesisCLM e₁‖ ^ 2 = 4 := by
      rw [hTe₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [diagTwoFinTwo]
      norm_num
    have hge : 4 ≤ ‖isBesselFamily_diagTwoFinTwo.synthesisCLM‖ ^ 2 := by
      have hop := isBesselFamily_diagTwoFinTwo.synthesisCLM.le_opNorm e₁
      rw [he₁, mul_one] at hop
      calc (4 : ℝ) = ‖isBesselFamily_diagTwoFinTwo.synthesisCLM e₁‖ ^ 2 := hnorm_Te₁.symm
        _ ≤ ‖isBesselFamily_diagTwoFinTwo.synthesisCLM‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hop 2
    exact hle.antisymm hge
  · intro B hB4 hvB
    let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hy : ‖y‖ = 1 := by simp [y, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have htsum := hvB.tsum_le y
    have hval : (∑' i : Fin 2, ‖⟪diagTwoFinTwo i, y⟫_ℂ‖ ^ 2) = 4 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp [diagTwoFinTwo, y, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num
    rw [hval, hy, one_pow, mul_one] at htsum
    linarith
  · let w : ℕ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)
    refine ⟨w, not_isBesselFamily_const_nat, ?_⟩
    by_contra hall
    push Not at hall
    obtain ⟨B, hB⟩ := isBesselFamily_iff_summable_lp_smul.mpr hall
    exact not_isBesselFamily_const_nat B hB

end Witnesses

end InnerProductSpace
