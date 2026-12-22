module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Topology.Sequences

/-!
# Periodic Sobolev Spaces on Scaled Tori: Rellich--Kondrachov Compactness

This module establishes the Rellich--Kondrachov compactness theorem, weak--strong sequential
extraction, and zero-mean preservation under weak convergence on
`UnitAddTorus.PeriodicSobolev d L m` ($H^m_{\mathrm{per}}([0, L]^d)$).

## Main declarations

* `UnitAddTorus.PeriodicSobolev.freqTruncCLM`: finite-frequency symmetric truncation as a bounded
  linear map `PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁` ($m_1 \le m_2$).
* `UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower`: Rellich--Kondrachov compactness of the
  canonical inclusion `PeriodicSobolev.toLower hlt.le : H^{m₂}_per →L[ℝ] H^{m₁}_per` for
  $m_1 < m_2$.
* `UnitAddTorus.PeriodicSobolev.exists_subseq_weak_and_strong_toLower`: bounded sequences in
  $H^{m_2}_{\mathrm{per}}([0, L]^d)$ admit a subsequence converging weakly in $H^{m_2}$ and
  strongly in $H^{m_1}$ ($m_1 < m_2$).
* `UnitAddTorus.PeriodicSobolev.isPeriodicZeroMean_of_weak_tendsto`: preservation of
  `IsPeriodicZeroMean` under weak convergence in $H^m_{\mathrm{per}}([0, L]^d)$.

## References

* Luciano Lopez, Sabrina Francesca Pellegrino, *A space-time discretization of a nonlinear
  peridynamic model on a 2D lamina*, arXiv:2102.06485 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Topology
open scoped InnerProductSpace

namespace UnitAddTorus

namespace PeriodicSobolev

section RellichKondrachov

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem mem_symmClosure_iff_cpt (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private theorem tendsto_finset_sum_real {ι : Type*} {l : Filter ℕ} (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite-frequency symmetric truncation as a continuous linear operator
`PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁` for `m₁ ≤ m₂`. -/
def freqTruncCLM {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (S : Finset (Fin d → ℤ)) :
    PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ toLower h (freqTrunc S u)
      map_add' := fun u v ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          simp only [val_toLower, val_add, torusCosCoeff_freqTrunc,
            torusCosCoeff_add_periodic hL.out]; split_ifs <;> ring)
        (fun k ↦ by
          simp only [val_toLower, val_add, torusSinCoeff_freqTrunc,
            torusSinCoeff_add_periodic hL.out]; split_ifs <;> ring)
      map_smul' := fun c u ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          simp only [val_toLower, val_smul, RingHom.id_apply, torusCosCoeff_freqTrunc,
            torusCosCoeff_smul_periodic hL.out]; split_ifs <;> ring)
        (fun k ↦ by
          simp only [val_toLower, val_smul, RingHom.id_apply, torusSinCoeff_freqTrunc,
            torusSinCoeff_smul_periodic hL.out]; split_ifs <;> ring) }
    1 fun u ↦ by
      rw [one_mul]; change ‖toLower h (freqTrunc S u)‖ ≤ ‖u‖
      have hsq : ‖toLower h (freqTrunc S u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (toLower h (freqTrunc S u)))
          (hasSum_norm_sq u)
        rw [val_toLower, torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc]
        by_cases hk : k ∈ S ∪ S.image Neg.neg
        · simp only [hk, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (one_le_one_add_periodicFreqSq L k) h) (pow_nonneg hL.out.le d))
            (by positivity)
        · simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
            (one_add_periodicFreqSq_pow_pos L m₂ k).le) (by positivity)
      nlinarith [norm_nonneg (toLower h (freqTrunc S u)), norm_nonneg u]

/-- Evaluation formula for `freqTruncCLM`. -/
@[simp]
theorem freqTruncCLM_apply {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L m₂) :
    freqTruncCLM h S u = toLower h (freqTrunc S u) := by rfl

private theorem isCompactOperator_freqTruncCLM {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (S : Finset (Fin d → ℤ)) :
    IsCompactOperator (freqTruncCLM (d := d) (L := L) h S) := by
  let T : Finset (Fin d → ℤ) := S ∪ S.image Neg.neg
  have hT := mem_symmClosure_iff_cpt S
  let eval : PeriodicSobolev d L m₂ →L[ℝ] (T → ℝ × ℝ) :=
    ContinuousLinearMap.pi fun k : T ↦ (cosCoeffCLM k.val).prod (sinCoeffCLM k.val)
  let synthLin : (T → ℝ × ℝ) →ₗ[ℝ] PeriodicSobolev d L m₁ :=
    { toFun := fun v ↦ ofRealFourierCoeffs
        (fun k ↦ if hk : k ∈ T then ((v ⟨k, hk⟩).1 + (v ⟨-k, (hT k).2 hk⟩).1) / 2 else 0)
        (fun k ↦ if hk : k ∈ T then ((v ⟨k, hk⟩).2 - (v ⟨-k, (hT k).2 hk⟩).2) / 2 else 0)
        (fun k ↦ by
          by_cases hk : k ∈ T
          · have hnk : -k ∈ T := (hT k).2 hk
            rw [dite_eq_left hnk, dite_eq_left hk,
              show (⟨-(-k), (hT (-k)).2 hnk⟩ : T) = ⟨k, hk⟩ from Subtype.ext (neg_neg k)]; ring
          · rw [dite_eq_right (mt (hT k).1 hk), dite_eq_right hk])
        (fun k ↦ by
          by_cases hk : k ∈ T
          · have hnk : -k ∈ T := (hT k).2 hk
            rw [dite_eq_left hnk, dite_eq_left hk,
              show (⟨-(-k), (hT (-k)).2 hnk⟩ : T) = ⟨k, hk⟩ from Subtype.ext (neg_neg k)]; ring
          · rw [dite_eq_right (mt (hT k).1 hk), dite_eq_right hk, neg_zero])
        (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [hk])
      map_add' := fun v w ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          simp only [val_add, torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, Pi.add_apply, Prod.fst_add]; split_ifs <;> ring)
        (fun k ↦ by
          simp only [val_add, torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_add_periodic hL.out, Pi.add_apply, Prod.snd_add]; split_ifs <;> ring)
      map_smul' := fun c v ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          simp only [val_smul, RingHom.id_apply, torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_smul_periodic hL.out, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
          split_ifs <;> ring)
        (fun k ↦ by
          simp only [val_smul, RingHom.id_apply, torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_smul_periodic hL.out, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
          split_ifs <;> ring) }
  let synth : (T → ℝ × ℝ) →L[ℝ] PeriodicSobolev d L m₁ := synthLin.toContinuousLinearMap
  have hcomp : (freqTruncCLM (d := d) (L := L) h S :
      PeriodicSobolev d L m₂ → PeriodicSobolev d L m₁) = synth ∘ eval := by
    funext u; apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [Function.comp_apply, freqTruncCLM_apply, val_toLower, torusCosCoeff_freqTrunc,
        synth, LinearMap.coe_toContinuousLinearMap', synthLin, LinearMap.coe_mk, AddHom.coe_mk,
        torusCosCoeff_ofRealFourierCoeffs, eval, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.prod_apply, cosCoeffCLM_apply]
      by_cases hk : k ∈ T
      · simp only [T, hk, ↓reduceDIte, ↓reduceIte, torusCosCoeff_neg]; ring
      · simp only [T, hk, ↓reduceDIte, ↓reduceIte]
    · simp only [Function.comp_apply, freqTruncCLM_apply, val_toLower, torusSinCoeff_freqTrunc,
        synth, LinearMap.coe_toContinuousLinearMap', synthLin, LinearMap.coe_mk, AddHom.coe_mk,
        torusSinCoeff_ofRealFourierCoeffs, eval, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.prod_apply, sinCoeffCLM_apply]
      by_cases hk : k ∈ T
      · simp only [T, hk, ↓reduceDIte, ↓reduceIte, torusSinCoeff_neg]; ring
      · simp only [T, hk, ↓reduceDIte, ↓reduceIte]
  rw [hcomp]
  exact (isCompactOperator_id (E := T → ℝ × ℝ).clm_comp synth).comp_clm eval

private def freqBox (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private theorem mem_freqBox_iff {R : ℕ} {k : Fin d → ℤ} :
    k ∈ freqBox d R ↔ ∀ i : Fin d, -(R : ℤ) ≤ k i ∧ k i ≤ (R : ℤ) := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem freqBox_symmClosure (R : ℕ) :
    freqBox d R ∪ (freqBox d R).image Neg.neg = freqBox d R := by
  ext k; simp only [Finset.mem_union, Finset.mem_image, mem_freqBox_iff]
  constructor
  · rintro (hk | ⟨j, hj, rfl⟩)
    · exact hk
    · intro i; have := hj i; simp only [Pi.neg_apply]; omega
  · exact Or.inl

private theorem norm_toLower_sub_freqTruncCLM_le {m₁ m₂ : ℕ} (hlt : m₁ < m₂) (R : ℕ) :
    ‖toLower (d := d) (L := L) hlt.le - freqTruncCLM hlt.le (freqBox d R)‖ ≤
      ((1 + (2 * Real.pi * (R : ℝ) / L) ^ 2) ^ (m₂ - m₁) : ℝ)⁻¹.sqrt := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  let α : ℝ := ((1 + (2 * Real.pi * (R : ℝ) / L) ^ 2) ^ (m₂ - m₁))⁻¹
  have hbase_pos : 0 < 1 + (2 * Real.pi * (R : ℝ) / L) ^ 2 := by positivity
  have hα_nonneg : 0 ≤ α := inv_nonneg.2 (pow_nonneg hbase_pos.le _)
  let D : PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁ :=
    toLower (d := d) (L := L) hlt.le - freqTruncCLM hlt.le (freqBox d R)
  have hsq : ‖D u‖ ^ 2 ≤ α * ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (D u)) ((hasSum_norm_sq u).mul_left α)
    rw [FunLike.coe_sub, Pi.sub_apply, val_sub, val_toLower, freqTruncCLM_apply, val_toLower,
      torusCosCoeff_sub_periodic hL.out, torusSinCoeff_sub_periodic hL.out,
      torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, freqBox_symmClosure]
    by_cases hk : k ∈ freqBox d R
    · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero]
      exact mul_nonneg hα_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
        (one_add_periodicFreqSq_pow_pos L m₂ k).le) (by positivity))
    · simp only [hk, ↓reduceIte, sub_zero]
      obtain ⟨i, hi⟩ : ∃ i : Fin d, (R : ℝ) ≤ |(k i : ℝ)| := by
        by_contra hall; push Not at hall; apply hk; rw [mem_freqBox_iff]
        intro i; have := abs_le.1 (hall i).le
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hfreq : (2 * Real.pi * (R : ℝ) / L) ^ 2 ≤ periodicFreqSq L k := by
        have hstep : (2 * Real.pi * (R : ℝ) / L) ^ 2 ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
          rw [show (2 * Real.pi * (R : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (R : ℝ) ^ 2 by ring,
            show (2 * Real.pi * (k i : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * |(k i : ℝ)| ^ 2 by
              rw [sq_abs]; ring]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg R) hi 2) (sq_nonneg _)
        rw [periodicFreqSq_def]
        exact hstep.trans (Finset.single_le_sum (f := fun j : Fin d ↦
          (2 * Real.pi * (k j : ℝ) / L) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have hwt : (1 + periodicFreqSq L k) ^ m₁ ≤ α * (1 + periodicFreqSq L k) ^ m₂ := by
        rw [show (1 + periodicFreqSq L k) ^ m₂ =
            (1 + periodicFreqSq L k) ^ m₁ * (1 + periodicFreqSq L k) ^ (m₂ - m₁) by
              rw [← pow_add, Nat.add_sub_of_le hlt.le]]
        dsimp only [α]; rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hbase_pos _)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hbase_pos.le (by linarith) (m₂ - m₁))
          (one_add_periodicFreqSq_pow_pos L m₁ k).le
      calc L ^ d * (1 + periodicFreqSq L k) ^ m₁ *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
          ≤ L ^ d * (α * (1 + periodicFreqSq L k) ^ m₂) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwt (pow_nonneg hL.out.le d)) (by positivity)
        _ = α * (L ^ d * (1 + periodicFreqSq L k) ^ m₂ *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
  have hsq' : ‖D u‖ ^ 2 ≤ (Real.sqrt α * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα_nonneg]; exact hsq
  change ‖D u‖ ≤ Real.sqrt α * ‖u‖
  nlinarith [norm_nonneg (D u), mul_nonneg (Real.sqrt_nonneg α) (norm_nonneg u)]

/-- **Rellich--Kondrachov compactness theorem on scaled periodic tori**:
for every dimension `d`, period `L > 0`, and regularity orders `m₁ < m₂`, the inclusion
`toLower hlt.le : PeriodicSobolev d L m₂ →L[ℝ] PeriodicSobolev d L m₁` is compact. -/
theorem isCompactOperator_toLower {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    IsCompactOperator (toLower (d := d) (L := L) hlt.le) := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun R : ℕ ↦ freqTruncCLM (d := d) (L := L) hlt.le (freqBox d R)) ?_
    (Eventually.of_forall fun R ↦ isCompactOperator_freqTruncCLM hlt.le (freqBox d R))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (L / (2 * Real.pi * ε))
  refine ⟨N, fun R hR ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
  have hbd := norm_toLower_sub_freqTruncCLM_le (d := d) (L := L) hlt R
  have hR_gt : L / (2 * Real.pi * ε) < (R : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hR)
  have h1 : 1 / ε < 2 * Real.pi * (R : ℝ) / L := by
    have hmul : L < (R : ℝ) * (2 * Real.pi * ε) := (div_lt_iff₀ (by positivity)).1 hR_gt
    rw [div_lt_div_iff₀ hε hL.out]; linarith
  have hbase : 1 / ε ^ 2 < 1 + (2 * Real.pi * (R : ℝ) / L) ^ 2 := by
    have hsq1 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 2 ≠ 0)
    rw [div_pow, one_pow] at hsq1; linarith
  have hpow : 1 + (2 * Real.pi * (R : ℝ) / L) ^ 2 ≤
      (1 + (2 * Real.pi * (R : ℝ) / L) ^ 2) ^ (m₂ - m₁) :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ (by nlinarith) (Nat.sub_pos_of_lt hlt))
  have hinv_lt : ((1 + (2 * Real.pi * (R : ℝ) / L) ^ 2) ^ (m₂ - m₁) : ℝ)⁻¹ < ε ^ 2 := by
    simpa [one_div] using inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 / ε ^ 2)
      (lt_of_lt_of_le hbase hpow)
  exact lt_of_le_of_lt hbd (by
    rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt (by positivity) hinv_lt)

/-- **Weak--strong sequential extraction on `PeriodicSobolev`**:
every bounded sequence `u : ℕ → PeriodicSobolev d L m₂` (`‖u n‖ ≤ M`) admits a strictly increasing
subsequence `φ` and a limit `uStar` (`‖uStar‖ ≤ M`) such that `u (φ j)` converges weakly to `uStar`
in $H^{m_2}$ and `toLower hlt.le (u (φ j))` converges strongly in $H^{m_1}$ for $m_1 < m_2$. -/
theorem exists_subseq_weak_and_strong_toLower {m₁ m₂ : ℕ} (hlt : m₁ < m₂)
    {u : ℕ → PeriodicSobolev d L m₂} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (uStar : PeriodicSobolev d L m₂) (φ : ℕ → ℕ),
      StrictMono φ ∧ ‖uStar‖ ≤ M ∧
        (∀ w : PeriodicSobolev d L m₂,
          Tendsto (fun j ↦ ⟪u (φ j), w⟫_ℝ) atTop (𝓝 ⟪uStar, w⟫_ℝ)) ∧
        Tendsto (fun j ↦ toLower hlt.le (u (φ j))) atTop (𝓝 (toLower hlt.le uStar)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  have hcomp : IsCompact (closure (toLower (d := d) (L := L) hlt.le '' closedBall 0 M)) :=
    (isCompactOperator_toLower hlt).isCompact_closure_image_closedBall M
  obtain ⟨v, -, φ, hφ, hv⟩ := hcomp.tendsto_subseq fun n ↦
    subset_closure ⟨u n, mem_closedBall_zero_iff.2 (hM n), rfl⟩
  have hcos_lim (k : Fin d → ℤ) :
      Tendsto (fun j ↦ torusCosCoeff (u (φ j)).val k) atTop (𝓝 (torusCosCoeff v.val k)) := by
    simpa only [Function.comp_def, cosCoeffCLM_apply, val_toLower] using
      ((cosCoeffCLM (d := d) (L := L) (m := m₁) k).continuous.tendsto v).comp hv
  have hsin_lim (k : Fin d → ℤ) :
      Tendsto (fun j ↦ torusSinCoeff (u (φ j)).val k) atTop (𝓝 (torusSinCoeff v.val k)) := by
    simpa only [Function.comp_def, sinCoeffCLM_apply, val_toLower] using
      ((sinCoeffCLM (d := d) (L := L) (m := m₁) k).continuous.tendsto v).comp hv
  have hfin_bound (S : Finset (Fin d → ℤ)) :
      ∑ k ∈ S, L ^ d * (1 + periodicFreqSq L k) ^ m₂ *
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2) ≤ M ^ 2 := by
    have htend := tendsto_finset_sum_real S
      (f := fun k j ↦ L ^ d * (1 + periodicFreqSq L k) ^ m₂ *
        (torusCosCoeff (u (φ j)).val k ^ 2 + torusSinCoeff (u (φ j)).val k ^ 2)) fun k _ ↦
      (((hcos_lim k).pow 2).add ((hsin_lim k).pow 2)).const_mul _
    refine le_of_tendsto htend (Eventually.of_forall fun j ↦ ?_)
    have hts := hasSum_norm_sq (u (φ j))
    exact ((hts.summable.sum_le_tsum S fun k _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
          (one_add_periodicFreqSq_pow_pos L m₂ k).le) (by positivity)).trans_eq hts.tsum_eq).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hM (φ j)) 2)
  have hv_mem : MemPeriodicSobolev L m₂ v.val := by
    rw [memPeriodicSobolev_iff]
    refine summable_of_sum_le (c := M ^ 2 / L ^ d) (fun k ↦
      mul_nonneg (one_add_periodicFreqSq_pow_pos L m₂ k).le (by positivity)) fun S ↦ ?_
    rw [le_div_iff₀ (pow_pos hL.out d), mul_comm, Finset.mul_sum]
    simpa only [mul_assoc] using hfin_bound S
  let uStar : PeriodicSobolev d L m₂ := ⟨v.val, hv_mem⟩
  have huStar_low : toLower hlt.le uStar = v := PeriodicSobolev.ext (val_toLower hlt.le uStar)
  have huStar_norm : ‖uStar‖ ≤ M := by
    have hsq : ‖uStar‖ ^ 2 ≤ M ^ 2 := by
      rw [← (hasSum_norm_sq uStar).tsum_eq]
      exact (hasSum_norm_sq uStar).summable.tsum_le_of_sum_le hfin_bound
    nlinarith [norm_nonneg uStar]
  refine ⟨uStar, φ, hφ, huStar_norm, ?_, by rwa [huStar_low]⟩
  intro w; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 (tendsto_freqTrunc w)
    (ε / (4 * (M + 1))) (by positivity)
  let wS := freqTrunc S w
  have hwS_dist : ‖w - wS‖ < ε / (4 * (M + 1)) := by
    have h1 := hS S le_rfl; rwa [dist_eq_norm, norm_sub_rev] at h1
  let T : Finset (Fin d → ℤ) := S ∪ S.image Neg.neg
  have hinner_trunc (x : PeriodicSobolev d L m₂) :
      ⟪x, wS⟫_ℝ = ∑ k ∈ T, L ^ d * (1 + periodicFreqSq L k) ^ m₂ *
        (torusCosCoeff x.val k * torusCosCoeff w.val k +
          torusSinCoeff x.val k * torusSinCoeff w.val k) := by
    rw [inner_eq_tsum, tsum_eq_sum (s := T) fun k hk ↦ by
      simp [wS, torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, T, hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [wS, torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, T, hk]
  have htend_wS : Tendsto (fun j ↦ ⟪u (φ j), wS⟫_ℝ) atTop (𝓝 ⟪uStar, wS⟫_ℝ) := by
    simp_rw [hinner_trunc]
    exact tendsto_finset_sum_real T fun k _ ↦
      (((hcos_lim k).mul_const _).add ((hsin_lim k).mul_const _)).const_mul _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_wS (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, show ⟪u (φ j), w⟫_ℝ - ⟪uStar, w⟫_ℝ =
      (⟪u (φ j), wS⟫_ℝ - ⟪uStar, wS⟫_ℝ) + ⟪u (φ j), w - wS⟫_ℝ - ⟪uStar, w - wS⟫_ℝ by
      rw [inner_sub_right, inner_sub_right]; ring]
  have h1 : |⟪u (φ j), wS⟫_ℝ - ⟪uStar, wS⟫_ℝ| < ε / 2 := by simpa [Real.dist_eq] using hN j hj
  have h2 : |⟪u (φ j), w - wS⟫_ℝ| ≤ M * ‖w - wS‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM (φ j)) (norm_nonneg _))
  have h3 : |⟪uStar, w - wS⟫_ℝ| ≤ M * ‖w - wS‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right huStar_norm (norm_nonneg _))
  have hMlt : M * ‖w - wS‖ < ε / 4 := by
    have hle1 : M * ‖w - wS‖ ≤ (M + 1) * ‖w - wS‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt1 := mul_lt_mul_of_pos_left hwS_dist (by linarith : (0 : ℝ) < M + 1)
    have hsimp : (M + 1) * (ε / (4 * (M + 1))) = ε / 4 := by field_simp [show M + 1 ≠ 0 by linarith]
    linarith
  have ha := abs_add_le (⟪u (φ j), wS⟫_ℝ - ⟪uStar, wS⟫_ℝ) ⟪u (φ j), w - wS⟫_ℝ
  have hb := abs_sub (⟪u (φ j), wS⟫_ℝ - ⟪uStar, wS⟫_ℝ + ⟪u (φ j), w - wS⟫_ℝ) ⟪uStar, w - wS⟫_ℝ
  linarith

/-- Zero-mean preservation under weak convergence in `PeriodicSobolev d L m`. -/
theorem isPeriodicZeroMean_of_weak_tendsto {m : ℕ}
    {u : ℕ → PeriodicSobolev d L m} {uStar : PeriodicSobolev d L m}
    (hweak : ∀ w : PeriodicSobolev d L m,
      Tendsto (fun n ↦ ⟪u n, w⟫_ℝ) atTop (𝓝 ⟪uStar, w⟫_ℝ))
    (hzm : ∀ n, IsPeriodicZeroMean (toL2 (u n))) :
    IsPeriodicZeroMean (toL2 uStar) := by
  let e0 : PeriodicSobolev d L m :=
    ofRealFourierCoeffs (fun k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ 0)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [hk])
  have hc0 : torusCosCoeff e0.val 0 = 1 := by
    simpa only [↓reduceIte] using torusCosCoeff_ofRealFourierCoeffs
      (d := d) (L := L) (m := m) (fun k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ 0
  have hs0 : torusSinCoeff e0.val 0 = 0 :=
    torusSinCoeff_ofRealFourierCoeffs (d := d) (L := L) (m := m) _ _ _ _ _ 0
  have hinner (x : PeriodicSobolev d L m) : ⟪x, e0⟫_ℝ = L ^ d * torusCosCoeff x.val 0 := by
    rw [inner_eq_tsum, tsum_eq_sum (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      rw [torusCosCoeff_ofRealFourierCoeffs, torusSinCoeff_ofRealFourierCoeffs]; simp [hk],
      Finset.sum_singleton, hc0, hs0, periodicFreqSq_zero]; ring
  have hlim := hweak e0
  have hzero : (fun n ↦ ⟪u n, e0⟫_ℝ) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    rw [hinner (u n)]
    have h0 := hzm n; rw [toL2_apply, isPeriodicZeroMean_iff] at h0; rw [h0, mul_zero]
  rw [hzero] at hlim
  have heq : ⟪uStar, e0⟫_ℝ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [hinner uStar] at heq; rw [toL2_apply, isPeriodicZeroMean_iff]
  exact (mul_eq_zero.1 heq).resolve_left (pow_pos hL.out d).ne'

end RellichKondrachov

end PeriodicSobolev

end UnitAddTorus
