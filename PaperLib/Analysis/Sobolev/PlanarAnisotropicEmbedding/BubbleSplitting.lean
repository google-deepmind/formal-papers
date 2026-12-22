module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.CombinedFunctional

import PaperLib.MeasureTheory.Function.BrezisLieb

/-!
# Weak-Limit PDE and Brezis--Lieb Single-Bubble Splitting for KP-II

Weak-limit elliptic equation, nonzero profile norm lower bound under negative Lagrange
multipliers, multiplier boundedness on `L²`-spheres, and Brezis--Lieb energy and Fr\'echet
derivative splitting for bounded Palais--Smale sequences in `PlanarKPEnergy`
(cf. Willem, *Minimax Theorems*, Chapter 7).

## Main declarations

* `PlanarKP.kpValDual`, `PlanarKP.kpValDual_apply`,
  `PlanarKP.norm_fderiv_sub_kpValDual_translate`, `PlanarKP.kpCombinedNonlin_self_integral_eq`,
  `PlanarKP.ps_multiplier_bdd`: `L²`-sphere dual functional, translation invariance of the
  Palais--Smale residual norm, and multiplier boundedness.
* `PlanarKP.tendsto_integral_rpow_restrict_of_tendsto_eLpNorm`, `PlanarKP.weak_limit_pde`,
  `PlanarKP.exists_nonzero_pde_norm_lb`: passage to the weak-limit PDE via $C_c^\infty$ test
  functions and positive norm lower bound for nonzero solutions with `lam₀ ≤ -η < 0`.
* `PlanarKP.brezisLieb_single_bubble_split`: Hilbert weak splitting, Brezis--Lieb splitting of
  `kpCombinedFunctional`, and $C^1$ Palais--Smale residual splitting for `v n - w`.

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarKP

open Filter MeasureTheory Metric Set TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

section BubbleSplitting

/-- Continuous linear functional `v ↦ ⟪u.val, v.val⟫_ℝ` on `PlanarKPEnergy`. -/
def kpValDual (u : PlanarKPEnergy) : PlanarKPEnergy →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂)) u.val : _ →L[ℝ] ℝ).comp valCLM

/-- Definitional unfolding lemma for `kpValDual`. -/
theorem kpValDual_def (u : PlanarKPEnergy) :
    kpValDual u =
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂)) u.val :
        _ →L[ℝ] ℝ).comp valCLM := by
  rfl

/-- Evaluation formula for `kpValDual`. -/
@[simp] theorem kpValDual_apply (u v : PlanarKPEnergy) : kpValDual u v = ⟪u.val, v.val⟫_ℝ := by
  simp [kpValDual, InnerProductSpace.toDual_apply_apply]

/-- Spatial translation invariance of the Palais--Smale residual norm
`‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (translate z u) - l • kpValDual (translate z u)‖`. -/
theorem norm_fderiv_sub_kpValDual_translate (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (z : E₂) (u : PlanarKPEnergy) (l : ℝ) :
    ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (translate z u) -
        l • kpValDual (translate z u)‖ =
      ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) u - l • kpValDual u‖ := by
  have heq : ∀ z' : E₂, ∀ w v : PlanarKPEnergy,
      (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (translate z' w) -
          l • kpValDual (translate z' w)) v =
        (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) w - l • kpValDual w) (translate (-z') v) := by
    intro z' w v
    simp only [sub_apply, smul_apply, smul_eq_mul,
      fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp, kpValDual_apply, homoInner_translate_left,
      inner_val_translate_left]
    have hae : (fun x : E₂ ↦
          kpCombinedNonlin c₁ c₂ q p ((translate z' w).val x) * v.val x) =ᵐ[volume]
        fun x ↦ kpCombinedNonlin c₁ c₂ q p (w.val (x - z')) *
          (translate (-z') v).val (x - z') := by
      have hv : (v.val : E₂ → ℝ) =ᵐ[volume] fun x ↦ (translate (-z') v).val (x - z') := by
        nth_rw 1 [← translate_translate_neg z' v]; exact translate_val_ae z' (translate (-z') v)
      filter_upwards [translate_val_ae z' w, hv] with x hx1 hx2; rw [hx1, hx2]
    rw [integral_congr_ae hae]; congr 2
    exact (measurePreserving_sub_right (volume : Measure E₂) z').integral_comp'
      (f := MeasurableEquiv.subRight z')
      (fun x ↦ kpCombinedNonlin c₁ c₂ q p (w.val x) * (translate (-z') v).val x)
  have hle : ∀ z' : E₂, ∀ w : PlanarKPEnergy,
      ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (translate z' w) -
          l • kpValDual (translate z' w)‖ ≤
        ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) w - l • kpValDual w‖ := fun z' w ↦
    ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) w - l • kpValDual w))
        fun v ↦ by
      rw [heq z' w v, ← norm_translate (-z') v]; exact ContinuousLinearMap.le_opNorm _ _
  refine le_antisymm (hle z u) ?_
  have hrev := hle (-z) (translate z u); rwa [translate_neg_translate] at hrev

private lemma signedRpow_self_mul {r : ℝ} (hr : 2 < r) (t : ℝ) :
    |t| ^ (r - 2) * t * t = |t| ^ r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1; push_cast; ring

/-- Self-pairing identity for `kpCombinedNonlin`:
`∫ z, kpCombinedNonlin c₁ c₂ q p (u.val z) * u.val z = c₁ * ∫ |u.val|^q + c₂ * ∫ |u.val|^p`. -/
theorem kpCombinedNonlin_self_integral_eq (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (u : PlanarKPEnergy) :
    ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (u.val z) * u.val z =
      c₁ * (∫ z : E₂, |u.val z| ^ q) + c₂ * (∫ z : E₂, |u.val z| ^ p) := by
  rw [kpCombinedNonlin_integral_eq c₁ c₂ hq hqp hp u u]
  congr 1 <;> congr 1 <;> exact integral_congr_ae (.of_forall fun z ↦
    signedRpow_self_mul (by linarith) _)

/-- Uniform eventual bound on the Lagrange multipliers `(lam n)` along a bounded Palais--Smale
sequence on the `L²`-sphere `‖(u n).val‖ = a > 0`. -/
theorem ps_multiplier_bdd (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6)
    {a M : ℝ} (ha : 0 < a) {u : ℕ → PlanarKPEnergy} (hu_sphere : ∀ n, ‖(u n).val‖ = a)
    (hu_bdd : ∀ n, ‖u n‖ ≤ M) {lam : ℕ → ℝ}
    (hPS : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) -
      lam n • kpValDual (u n)‖) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |lam n| ≤ B := by
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hu_bdd 0)
  obtain ⟨Cq, hCq0, hCq⟩ := exists_integral_abs_rpow_le_of_two_le_le_six hq.le (hqp.trans hp.le)
  obtain ⟨Cp, hCp0, hCp⟩ := exists_integral_abs_rpow_le_of_two_le_le_six (hq.trans_le hqp).le hp.le
  let D : ℝ := M ^ 2 + |c₁| * (Cq * M ^ q) + |c₂| * (Cp * M ^ p)
  refine ⟨(M + D) / a ^ 2, by positivity, ?_⟩
  filter_upwards [hPS.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg
    (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) - lam n • kpValDual (u n)))] at hn
  have hf_le : |fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) (u n)| ≤ D := by
    rw [fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp, homoInner_self,
      kpCombinedNonlin_self_integral_eq c₁ c₂ hq hqp hp]
    have h1 := homoNormSq_le_norm_sq (u n)
    have hq_bd := (hCq (u n)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hu_bdd n) (by linarith)) hCq0.le)
    have hp_bd := (hCp (u n)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hu_bdd n) (by linarith)) hCp0.le)
    have hM2 : ‖u n‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (u n), hu_bdd n]
    have hab1 := abs_sub (homoNormSq (u n))
      (c₁ * (∫ z, |(u n).val z| ^ q) + c₂ * (∫ z, |(u n).val z| ^ p))
    have hab2 := abs_add_le (c₁ * ∫ z, |(u n).val z| ^ q) (c₂ * ∫ z, |(u n).val z| ^ p)
    rw [abs_mul, abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      abs_mul, abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hab2
    have hq_mul : |c₁| * ∫ z, |(u n).val z| ^ q ≤ |c₁| * (Cq * M ^ q) :=
      mul_le_mul_of_nonneg_left hq_bd (abs_nonneg _)
    have hp_mul : |c₂| * ∫ z, |(u n).val z| ^ p ≤ |c₂| * (Cp * M ^ p) :=
      mul_le_mul_of_nonneg_left hp_bd (abs_nonneg _)
    rw [abs_of_nonneg (homoNormSq_nonneg (u n))] at hab1
    dsimp only [D]; linarith
  have hres : |fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) (u n) - lam n * a ^ 2| ≤ M := by
    rw [show a ^ 2 = kpValDual (u n) (u n) from by
      rw [kpValDual_apply, real_inner_self_eq_norm_sq, hu_sphere n]]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hn.le (hu_bdd n) (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
  have hlam : |lam n| * a ^ 2 ≤ M + D := by
    rw [← abs_of_pos (sq_pos_of_pos ha), ← abs_mul]
    calc |lam n * a ^ 2| = |(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) (u n)) -
          (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) (u n) - lam n * a ^ 2)| := by ring_nf
      _ ≤ |fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) (u n)| +
            |fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) (u n) - lam n * a ^ 2| := abs_sub _ _
      _ ≤ M + D := by linarith
  exact (le_div_iff₀ (sq_pos_of_pos ha)).2 hlam

private lemma weak_norm_le_of_tendsto_toWeakSpace {v : ℕ → PlanarKPEnergy} {w : PlanarKPEnergy}
    {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (v n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w))) : ‖w‖ ≤ M := by
  by_cases hw0 : w = 0
  · subst hw0; simpa using (norm_nonneg (v 0)).trans (hv 0)
  have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
    (InnerProductSpace.toDual ℝ PlanarKPEnergy w)
  simp only [InnerProductSpace.toDual_apply_apply] at hlim
  have hle : ‖w‖ ^ 2 ≤ ‖w‖ * M := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_of_tendsto hlim (.of_forall fun n ↦
      (real_inner_le_norm w (v n)).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)))
  exact le_of_mul_le_mul_left (hle.trans_eq' (sq ‖w‖)) (norm_pos_iff.mpr hw0)

private lemma tendsto_weak_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : PlanarKPEnergy →L[ℝ] H) {v : ℕ → PlanarKPEnergy} {w : PlanarKPEnergy}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (v n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (T (v n))) atTop (𝓝 (toWeakSpace ℝ H (T w))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (g.comp T)

/-- Conversion from local `eLpNorm` convergence on `K` (`2 ≤ r ≤ 6`) to convergence of
`(∫ x in K, |(v n).val x - w.val x| ^ r) ^ (1 / r)`. -/
theorem tendsto_integral_rpow_restrict_of_tendsto_eLpNorm {r : ℝ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    {K : Set E₂} {v : ℕ → PlanarKPEnergy} {w : PlanarKPEnergy}
    (ht : Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal r)
      (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x in K, |(v n).val x - w.val x| ^ r) ^ (1 / r)) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have heq : ∀ n : ℕ, (∫ x in K, |(v n).val x - w.val x| ^ r) ^ (1 / r) =
      (eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal r) (volume.restrict K)).toReal :=
    fun n ↦ by
      have hm := ((memLp_val_of_two_le_le_six hr2 hr6 (v n)).sub
        (memLp_val_of_two_le_le_six hr2 hr6 w)).restrict K
      rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 hr0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr0.le, one_div,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _)]
      rfl
  simp_rw [heq]
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa only [Function.comp_def, ENNReal.toReal_zero] using h0

private lemma setIntegral_rpow_le_norm {r Kr : ℝ} (hr2 : 2 < r) (hr6 : r < 6)
    (hKr : ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ Kr * ‖v‖)
    {S : Set E₂} (hS : MeasurableSet S) (ψ : PlanarKPEnergy) :
    (∫ z in S, |ψ.val z| ^ r) ^ (1 / r) ≤ Kr * ‖ψ‖ :=
  (Real.rpow_le_rpow (setIntegral_nonneg hS fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (setIntegral_le_integral ((exists_integral_abs_rpow_le_of_two_le_le_six hr2.le
      hr6.le).choose_spec.2 ψ).1 (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (by positivity)).trans (hKr ψ)

private lemma setIntegral_signed_rpow_mul_le_norm {r Kr : ℝ} (hr2 : 2 < r) (hr6 : r < 6)
    (hKr : ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ Kr * ‖v‖)
    {S : Set E₂} (hS : MeasurableSet S) (u ψ : PlanarKPEnergy) :
    |∫ z in S, |u.val z| ^ (r - 2) * u.val z * ψ.val z| ≤
      (∫ z in S, |u.val z| ^ r) ^ ((r - 1) / r) * (Kr * ‖ψ‖) :=
  (integrable_signed_rpow_mul (μ := volume.restrict S) hr2
    ((memLp_val_of_two_le_le_six hr2.le hr6.le u).restrict S)
    ((memLp_val_of_two_le_le_six hr2.le hr6.le ψ).restrict S)).2.trans
    (mul_le_mul_of_nonneg_left (setIntegral_rpow_le_norm hr2 hr6 hKr hS ψ)
      (Real.rpow_nonneg (setIntegral_nonneg hS fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))

private lemma setIntegral_signed_rpow_diff_le_norm {r Kr B : ℝ} (hr2 : 2 < r) (hr6 : r < 6)
    (hKr0 : 0 < Kr) (hKr : ∀ v : PlanarKPEnergy, (∫ z : E₂, |v.val z| ^ r) ^ (1 / r) ≤ Kr * ‖v‖)
    {S : Set E₂} (hS : MeasurableSet S) {u₁ u₂ : PlanarKPEnergy} (hB : ‖u₁‖ + ‖u₂‖ ≤ B)
    (ψ : PlanarKPEnergy) :
    |(∫ z in S, |u₁.val z| ^ (r - 2) * u₁.val z * ψ.val z) -
        (∫ z in S, |u₂.val z| ^ (r - 2) * u₂.val z * ψ.val z)| ≤
      (r - 1) * (2 * Kr * B) ^ (r - 2) * (∫ z in S, |u₁.val z - u₂.val z| ^ r) ^ (1 / r) *
        (Kr * ‖ψ‖) := by
  have hr0 : 0 < r := by linarith
  have hB0 : 0 ≤ B := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hB
  have hmem := (memLp_val_of_two_le_le_six hr2.le hr6.le u₁).abs.add
    (memLp_val_of_two_le_le_six hr2.le hr6.le u₂).abs
  have hint_s : Integrable (fun z : E₂ ↦ (|u₁.val z| + |u₂.val z|) ^ r) volume :=
    ((integrable_norm_rpow_iff hmem.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.2 hr0) ENNReal.ofReal_ne_top).mpr hmem).congr
      (.of_forall fun _ ↦ by
        simp [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
          ENNReal.toReal_ofReal hr0.le])
  have hsum : (∫ z in S, (|u₁.val z| + |u₂.val z|) ^ r) ^ ((r - 2) / r) ≤
      (2 * Kr * B) ^ (r - 2) := by
    calc (∫ z in S, (|u₁.val z| + |u₂.val z|) ^ r) ^ ((r - 2) / r)
        ≤ (∫ z : E₂, (|u₁.val z| + |u₂.val z|) ^ r) ^ ((r - 2) / r) :=
          Real.rpow_le_rpow (setIntegral_nonneg hS fun _ _ ↦ Real.rpow_nonneg (add_nonneg
            (abs_nonneg _) (abs_nonneg _)) _) (setIntegral_le_integral hint_s
            (.of_forall fun _ ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))
            (by positivity)
      _ ≤ (2 * Kr) ^ (r - 2) * (‖u₁‖ + ‖u₂‖) ^ (r - 2) :=
          integral_rpow_sum_rpow_le hr2 hr6 hKr0 hKr u₁ u₂
      _ ≤ (2 * Kr) ^ (r - 2) * B ^ (r - 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
            hB (by linarith)) (Real.rpow_nonneg (by positivity) _)
      _ = (2 * Kr * B) ^ (r - 2) := (Real.mul_rpow (by positivity) hB0).symm
  exact (integral_signed_rpow_diff_le_of_memLp (μ := volume.restrict S) hr2
    ((memLp_val_of_two_le_le_six hr2.le hr6.le u₁).restrict S)
    ((memLp_val_of_two_le_le_six hr2.le hr6.le u₂).restrict S)
    ((memLp_val_of_two_le_le_six hr2.le hr6.le ψ).restrict S)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by linarith))
      (Real.rpow_nonneg (setIntegral_nonneg hS fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
    (setIntegral_rpow_le_norm hr2 hr6 hKr hS ψ)
    (Real.rpow_nonneg (setIntegral_nonneg hS fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (mul_nonneg (by positivity) hB0) _))
      (Real.rpow_nonneg (setIntegral_nonneg hS fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))

/-- Passage to the weak-limit Euler--Lagrange equation: if `v n ⇀ w` in `PlanarKPEnergy`,
`v n → w` locally in `L^q` and `L^p`, `lam n → lam₀`, and
`‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) - lam n • kpValDual (v n)‖ → 0`, then `w` solves
the weak PDE against every test function `ψ : PlanarKPEnergy`. -/
theorem weak_limit_pde (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6)
    {M : ℝ} {v : ℕ → PlanarKPEnergy} (hv_bdd : ∀ n, ‖v n‖ ≤ M) {w : PlanarKPEnergy}
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (v n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w)))
    (hv_loc : ∀ K : Set E₂, MeasurableSet K → Bornology.IsBounded K →
      Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal q)
        (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal p)
        (volume.restrict K)) atTop (𝓝 0))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hPS : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) -
      lam n • kpValDual (v n)‖) atTop (𝓝 0)) :
    ∀ ψ : PlanarKPEnergy, homoInner w ψ - lam₀ * ⟪w.val, ψ.val⟫_ℝ -
      ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z = 0 := by
  have hw_bdd : ‖w‖ ≤ M := weak_norm_le_of_tendsto_toWeakSpace hv_bdd hv_weak
  have hM0 : 0 ≤ M := (norm_nonneg w).trans hw_bdd
  obtain ⟨Kq, hKq0, hKq⟩ := rpow_int_bound_of_norm hq (hqp.trans_lt hp)
  obtain ⟨Kp, hKp0, hKp⟩ := rpow_int_bound_of_norm (hq.trans_le hqp) hp
  have hcompact : ∀ {g : E₂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g),
      let ψ₀ := ofCompactSupport hg hc
      homoInner w ψ₀ - lam₀ * ⟪w.val, ψ₀.val⟫_ℝ -
        ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ₀.val z = 0 := by
    intro g hg hc ψ₀
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E₂)
    let K : Set E₂ := closedBall (0 : E₂) R
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    have hK_bdd : Bornology.IsBounded K := isBounded_closedBall
    have hψ_van : ∀ z : E₂, z ∉ K → fderiv ℝ g z e₀ = 0 := fun z hz ↦ by
      have hz_out : ∀ᶠ x in 𝓝 z, g x = 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with x hx
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR hm)
      simp [Filter.EventuallyEq.fderiv_eq hz_out]
    have hnl_lim : Tendsto (fun n ↦ ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p ((v n).val z) * ψ₀.val z)
        atTop (𝓝 (∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ₀.val z)) := by
      have hterm : ∀ {r Kr : ℝ} (hr2 : 2 < r) (hr6 : r < 6) (hKr0 : 0 < Kr)
          (hKr : ∀ u : PlanarKPEnergy, (∫ z : E₂, |u.val z| ^ r) ^ (1 / r) ≤ Kr * ‖u‖)
          (hloc : Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal r)
            (volume.restrict K)) atTop (𝓝 0)),
          Tendsto (fun n ↦ ∫ z : E₂, |(v n).val z| ^ (r - 2) * (v n).val z * ψ₀.val z)
            atTop (𝓝 (∫ z : E₂, |w.val z| ^ (r - 2) * w.val z * ψ₀.val z)) := by
        intro r Kr hr2 hr6 hKr0 hKr hloc
        have heq_set : ∀ u : PlanarKPEnergy,
            ∫ z : E₂, |u.val z| ^ (r - 2) * u.val z * ψ₀.val z =
              ∫ z in K, |u.val z| ^ (r - 2) * u.val z * ψ₀.val z := fun u ↦ by
          have hae : (fun z : E₂ ↦ |u.val z| ^ (r - 2) * u.val z * ψ₀.val z) =ᵐ[volume]
              fun z ↦ |u.val z| ^ (r - 2) * u.val z * fderiv ℝ g z e₀ :=
            (ofCompactSupport_val_ae hg hc).mono fun z hz ↦ by dsimp only; rw [hz]
          rw [integral_congr_ae hae, setIntegral_congr_ae hK_meas (hae.mono fun z hz _ ↦ hz)]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            rw [hψ_van z hz, mul_zero]).symm
        simp_rw [heq_set]
        have hloc_int := tendsto_integral_rpow_restrict_of_tendsto_eLpNorm hr2.le hr6.le hloc
        let C₀ : ℝ := (r - 1) * (2 * Kr * (2 * M)) ^ (r - 2) * (Kr * ‖ψ₀‖)
        have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg (mul_nonneg (by positivity) (by linarith)) _)) (by positivity)
        have hbound_lim := (tendsto_const_nhds (x := C₀)).mul hloc_int
        rw [mul_zero] at hbound_lim
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
          (fun _ ↦ norm_nonneg _) fun n ↦ by
            rw [Real.norm_eq_abs]
            exact (setIntegral_signed_rpow_diff_le_norm (B := 2 * M) hr2 hr6 hKr0 hKr hK_meas
              (by linarith [hv_bdd n, hw_bdd]) ψ₀).trans_eq (by dsimp only [C₀]; ring)
      simp_rw [kpCombinedNonlin_integral_eq c₁ c₂ hq hqp hp]
      exact ((hterm hq (hqp.trans_lt hp) hKq0 hKq (hv_loc K hK_meas hK_bdd).1).const_mul c₁).add
        ((hterm (hq.trans_le hqp) hp hKp0 hKp (hv_loc K hK_meas hK_bdd).2).const_mul c₂)
    have hhi_lim : Tendsto (fun n ↦ homoInner (v n) ψ₀) atTop (𝓝 (homoInner w ψ₀)) := by
      have hdx := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (tendsto_weak_clm dxCLM hv_weak)) (InnerProductSpace.toDual ℝ _ ψ₀.dx)).congr fun n ↦ by
          simp only [InnerProductSpace.toDual_apply_apply, dxCLM_apply]; exact real_inner_comm _ _
      have hdy := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (tendsto_weak_clm antiderivDyCLM hv_weak))
        (InnerProductSpace.toDual ℝ _ ψ₀.antiderivDy)).congr fun n ↦ by
          simp only [InnerProductSpace.toDual_apply_apply, antiderivDyCLM_apply]
          exact real_inner_comm _ _
      simp only [InnerProductSpace.toDual_apply_apply, dxCLM_apply, antiderivDyCLM_apply] at hdx hdy
      simpa only [homoInner_def, real_inner_comm w.dx, real_inner_comm w.antiderivDy] using
        hdx.add hdy
    have hval_lim : Tendsto (fun n ↦ lam n * ⟪(v n).val, ψ₀.val⟫_ℝ) atTop
        (𝓝 (lam₀ * ⟪w.val, ψ₀.val⟫_ℝ)) := by
      have hv2 := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (tendsto_weak_clm valCLM hv_weak)) (InnerProductSpace.toDual ℝ _ ψ₀.val)).congr fun n ↦ by
          simp only [InnerProductSpace.toDual_apply_apply, valCLM_apply]; exact real_inner_comm _ _
      simp only [InnerProductSpace.toDual_apply_apply, valCLM_apply] at hv2
      exact hlam.mul (by simpa only [real_inner_comm] using hv2)
    have hres_lim : Tendsto (fun n ↦ homoInner (v n) ψ₀ - lam n * ⟪(v n).val, ψ₀.val⟫_ℝ -
        ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p ((v n).val z) * ψ₀.val z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [show ∀ n, homoInner (v n) ψ₀ - lam n * ⟪(v n).val, ψ₀.val⟫_ℝ -
          ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p ((v n).val z) * ψ₀.val z =
        (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) - lam n • kpValDual (v n)) ψ₀ from
        fun n ↦ by
          simp only [sub_apply, smul_apply, smul_eq_mul,
            fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp, kpValDual_apply]; ring]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hPS.mul_const ‖ψ₀‖) (fun _ ↦ norm_nonneg _)
        (fun n ↦ ContinuousLinearMap.le_opNorm _ _)
    exact tendsto_nhds_unique ((hhi_lim.sub hval_lim).sub hnl_lim) hres_lim
  intro ψ; rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  let C : ℝ := ‖w‖ + |lam₀| * ‖w‖ + |c₁| * Kq ^ q * ‖w‖ ^ (q - 1) +
    |c₂| * Kp ^ p * ‖w‖ ^ (p - 1) + 1
  have hC0 : 0 < C := by positivity
  obtain ⟨g, hg, hc, hψ_lt⟩ := exists_ofCompactSupport_norm_sub_lt ψ (div_pos hε hC0)
  let ψ₀ := ofCompactSupport hg hc
  have hdiff : homoInner w ψ - lam₀ * ⟪w.val, ψ.val⟫_ℝ -
        ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z =
      homoInner w (ψ - ψ₀) - lam₀ * ⟪w.val, (ψ - ψ₀).val⟫_ℝ -
        ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * (ψ - ψ₀).val z := by
    have hint : ∀ v : PlanarKPEnergy,
        Integrable (fun z : E₂ ↦ kpCombinedNonlin c₁ c₂ q p (w.val z) * v.val z) volume :=
      fun v ↦ (((integrable_signed_rpow_mul hq (memLp_val_of_two_le_le_six hq.le
        (hqp.trans hp.le) w) (memLp_val_of_two_le_le_six hq.le (hqp.trans hp.le) v)).1.const_mul
        c₁).add ((integrable_signed_rpow_mul (hq.trans_le hqp) (memLp_val_of_two_le_le_six
        (hq.trans_le hqp).le hp.le w) (memLp_val_of_two_le_le_six (hq.trans_le hqp).le
        hp.le v)).1.const_mul c₂)).congr (.of_forall fun z ↦ by
          simp only [Pi.add_apply, kpCombinedNonlin_def]; ring)
    have hint_sub : ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * (ψ - ψ₀).val z =
        (∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z) -
          ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ₀.val z := by
      rw [← integral_sub (hint ψ) (hint ψ₀)]
      exact integral_congr_ae ((Lp.coeFn_sub ψ.val ψ₀.val).mono fun z hz ↦ by
        dsimp only; rw [val_sub, hz, Pi.sub_apply]; ring)
    have hcomp := hcompact hg hc
    rw [homoInner_sub_right, hint_sub, val_sub, inner_sub_right]; linarith
  rw [hdiff]
  have h1 : |homoInner w (ψ - ψ₀)| ≤ ‖w‖ * ‖ψ - ψ₀‖ := abs_homoInner_le_norm w (ψ - ψ₀)
  have h2 : |lam₀ * ⟪w.val, (ψ - ψ₀).val⟫_ℝ| ≤ |lam₀| * ‖w‖ * ‖ψ - ψ₀‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_val_le w) (norm_val_le _) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
  have h3 : |∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * (ψ - ψ₀).val z| ≤
      (|c₁| * Kq ^ q * ‖w‖ ^ (q - 1) + |c₂| * Kp ^ p * ‖w‖ ^ (p - 1)) * ‖ψ - ψ₀‖ := by
    rw [kpCombinedNonlin_integral_eq c₁ c₂ hq hqp hp]
    have hq_b := mul_le_mul_of_nonneg_left (integral_signed_rpow_mul_le_norm hq
      (hqp.trans_lt hp) hKq0 hKq w (ψ - ψ₀)) (abs_nonneg c₁)
    have hp_b := mul_le_mul_of_nonneg_left (integral_signed_rpow_mul_le_norm
      (hq.trans_le hqp) hp hKp0 hKp w (ψ - ψ₀)) (abs_nonneg c₂)
    rw [← abs_mul] at hq_b hp_b
    exact (abs_add_le _ _).trans ((add_le_add hq_b hp_b).trans_eq (by ring))
  have hs1 := abs_sub (homoInner w (ψ - ψ₀) - lam₀ * ⟪w.val, (ψ - ψ₀).val⟫_ℝ)
    (∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * (ψ - ψ₀).val z)
  have hs2 := abs_sub (homoInner w (ψ - ψ₀)) (lam₀ * ⟪w.val, (ψ - ψ₀).val⟫_ℝ)
  have hC_bd : C * ‖ψ - ψ₀‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hψ_lt.le hC0.le).trans_eq (mul_div_cancel₀ _ hC0.ne')
  dsimp only [C] at hC_bd; linarith [norm_nonneg (ψ - ψ₀)]

/-- Positive lower bound `δ > 0` on `‖w‖` for every nonzero weak solution `w` with multiplier
`lam₀ ≤ -η < 0`. -/
theorem exists_nonzero_pde_norm_lb (c₁ c₂ : ℝ) {q p η : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : PlanarKPEnergy} {lam₀ : ℝ}, lam₀ ≤ -η → w ≠ 0 →
      (∀ ψ : PlanarKPEnergy, homoInner w ψ - lam₀ * ⟪w.val, ψ.val⟫_ℝ -
        ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z = 0) → δ ≤ ‖w‖ := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_integral_abs_rpow_le_of_two_le_le_six hq.le (hqp.trans hp.le)
  obtain ⟨Cp, hCp0, hCp⟩ := exists_integral_abs_rpow_le_of_two_le_le_six (hq.trans_le hqp).le hp.le
  let A : ℝ := |c₁| * Cq + |c₂| * Cp + 1
  let m0 : ℝ := min 1 η
  have hA0 : 0 < A := by positivity
  have hm0 : 0 < m0 := lt_min one_pos hη
  refine ⟨min (1 / 2) ((m0 / (2 * A)) ^ (1 / (q - 2))),
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), fun {w lam₀} hlam hw hpde ↦ ?_⟩
  by_contra! hlt
  have hw1 : ‖w‖ ≤ 1 := (hlt.le.trans (min_le_left _ _)).trans (by norm_num)
  have hpow_le : ‖w‖ ^ p ≤ ‖w‖ ^ q := Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw) hw1 hqp
  have hmain : homoNormSq w - lam₀ * ‖w.val‖ ^ 2 =
      ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * w.val z := by
    have h0 := hpde w; rw [homoInner_self, real_inner_self_eq_norm_sq, sub_eq_zero] at h0; exact h0
  have hlhs : m0 * ‖w‖ ^ 2 ≤ homoNormSq w - lam₀ * ‖w.val‖ ^ 2 := by
    rw [norm_sq_eq_val_add_homoNormSq, mul_add]
    have h1 : m0 * homoNormSq w ≤ 1 * homoNormSq w :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (homoNormSq_nonneg _)
    have h2 : m0 * ‖w.val‖ ^ 2 ≤ -lam₀ * ‖w.val‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith)) (sq_nonneg _)
    linarith
  have hrhs : ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * w.val z ≤ A * ‖w‖ ^ q := by
    rw [kpCombinedNonlin_self_integral_eq c₁ c₂ hq hqp hp]
    have hterm : ∀ {r C : ℝ} (hc : ℝ) (hCr : ∫ z : E₂, |w.val z| ^ r ≤ C * ‖w‖ ^ r),
        hc * (∫ z : E₂, |w.val z| ^ r) ≤ |hc| * C * ‖w‖ ^ r := fun hc hCr ↦
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left hCr (abs_nonneg _))
    calc c₁ * (∫ z, |w.val z| ^ q) + c₂ * (∫ z, |w.val z| ^ p)
        ≤ |c₁| * Cq * ‖w‖ ^ q + |c₂| * Cp * ‖w‖ ^ p :=
          add_le_add (hterm c₁ (hCq w).2) (hterm c₂ (hCp w).2)
      _ ≤ |c₁| * Cq * ‖w‖ ^ q + |c₂| * Cp * ‖w‖ ^ q := by gcongr
      _ ≤ A * ‖w‖ ^ q := by dsimp only [A]; nlinarith [Real.rpow_nonneg (norm_nonneg w) q]
  have hw_q2 : ‖w‖ ^ (q - 2) ≤ m0 / (2 * A) := by
    have hrp := Real.rpow_le_rpow (norm_nonneg w) (hlt.trans_le (min_le_right _ _)).le
      (by linarith : 0 ≤ q - 2)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : q - 2 ≠ 0),
      Real.rpow_one] at hrp
  have hsplit_q : ‖w‖ ^ q = ‖w‖ ^ 2 * ‖w‖ ^ (q - 2) := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hw)]; congr 1; push_cast; ring
  have hcontra : m0 * ‖w‖ ^ 2 ≤ (m0 / 2) * ‖w‖ ^ 2 := calc
    m0 * ‖w‖ ^ 2 ≤ homoNormSq w - lam₀ * ‖w.val‖ ^ 2 := hlhs
    _ = ∫ z, kpCombinedNonlin c₁ c₂ q p (w.val z) * w.val z := hmain
    _ ≤ A * ‖w‖ ^ q := hrhs
    _ = A * ‖w‖ ^ (q - 2) * ‖w‖ ^ 2 := by rw [hsplit_q]; ring
    _ ≤ A * (m0 / (2 * A)) * ‖w‖ ^ 2 := by gcongr
    _ = (m0 / 2) * ‖w‖ ^ 2 := by field_simp [hA0.ne']
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]

private lemma hilbert_weak_split_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : PlanarKPEnergy →L[ℝ] H) {v : ℕ → PlanarKPEnergy}
    {w : PlanarKPEnergy} (hw : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (v n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w))) :
    Tendsto (fun n ↦ ‖T (v n - w)‖ ^ 2 + ‖T w‖ ^ 2 - ‖T (v n)‖ ^ 2) atTop (𝓝 0) := by
  have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (tendsto_weak_clm T hw))
    (InnerProductSpace.toDual ℝ H (T w))
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hlim
  simp_rw [show ∀ n : ℕ, ‖T (v n - w)‖ ^ 2 + ‖T w‖ ^ 2 - ‖T (v n)‖ ^ 2 =
      2 * (‖T w‖ ^ 2 - ⟪T w, T (v n)⟫_ℝ) from fun n ↦ by
    rw [map_sub, norm_sub_sq_real, real_inner_comm (T (v n)) (T w)]; ring]
  have h2 := ((tendsto_const_nhds (x := ‖T w‖ ^ 2)).sub hlim).const_mul (2 : ℝ)
  simpa only [sub_self, mul_zero] using h2

private lemma tendsto_integral_signed_rpow_split_zero {r : ℝ} (hr2 : 2 < r) (hr6 : r < 6)
    {M : ℝ} {v : ℕ → PlanarKPEnergy} (hv_bdd : ∀ n, ‖v n‖ ≤ M) {w : PlanarKPEnergy}
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (v n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w)))
    (hv_loc : ∀ K : Set E₂, MeasurableSet K → Bornology.IsBounded K →
      Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal r)
        (volume.restrict K)) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ψ : PlanarKPEnergy,
      |(∫ z : E₂, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
          (∫ z : E₂, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z) -
          (∫ z : E₂, |w.val z| ^ (r - 2) * w.val z * ψ.val z)| ≤ ε * ‖ψ‖ := by
  have hw_bdd : ‖w‖ ≤ M := weak_norm_le_of_tendsto_toWeakSpace hv_bdd hv_weak
  have hM0 : 0 ≤ M := (norm_nonneg w).trans hw_bdd
  have hr_bdd : ∀ n, ‖v n - w‖ ≤ 2 * M := fun n ↦ (norm_sub_le _ _).trans (by linarith [hv_bdd n])
  obtain ⟨Kr, hKr0, hKr⟩ := rpow_int_bound_of_norm hr2 hr6
  have hw_int : Integrable (fun z : E₂ ↦ |w.val z| ^ r) volume :=
    ((exists_integral_abs_rpow_le_of_two_le_le_six hr2.le hr6.le).choose_spec.2 w).1
  have htail_lim : Tendsto (fun R : ℕ ↦ ∫ z in (closedBall (0 : E₂) (R : ℝ))ᶜ, |w.val z| ^ r)
      atTop (𝓝 0) := by
    let F : ℕ → E₂ → ℝ := fun R ↦
      ((closedBall (0 : E₂) (R : ℝ))ᶜ).indicator fun z ↦ |w.val z| ^ r
    simp_rw [show ∀ R : ℕ, ∫ z in (closedBall (0 : E₂) (R : ℝ))ᶜ, |w.val z| ^ r = ∫ z, F R z
      from fun R ↦ (integral_indicator measurableSet_closedBall.compl).symm]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun z ↦ |w.val z| ^ r)
      (fun R ↦ hw_int.aestronglyMeasurable.indicator measurableSet_closedBall.compl) hw_int
      (fun R ↦ .of_forall fun z ↦ by
        change ‖((closedBall (0 : E₂) (R : ℝ))ᶜ).indicator (fun z ↦ |w.val z| ^ r) z‖ ≤
          |w.val z| ^ r
        rw [Real.norm_eq_abs]
        by_cases hz : z ∈ (closedBall (0 : E₂) (R : ℝ))ᶜ
        · simp [Set.indicator_of_mem hz, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · simp [Set.indicator_of_notMem hz, Real.rpow_nonneg (abs_nonneg _) _])
      (.of_forall fun z ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖z‖ + 1) fun R hR ↦
        Set.indicator_of_notMem (by
          simp only [Set.mem_compl_iff, not_not, mem_closedBall_zero_iff]
          exact (Nat.le_ceil ‖z‖).trans (by exact_mod_cast (Nat.le_succ _).trans hR)) _)
  intro ε hε
  have htail_fn : Tendsto (fun R : ℕ ↦ ((r - 1) * (2 * Kr * (3 * M)) ^ (r - 2) * Kr) *
      (∫ z in (closedBall (0 : E₂) (R : ℝ))ᶜ, |w.val z| ^ r) ^ (1 / r) +
      Kr * (∫ z in (closedBall (0 : E₂) (R : ℝ))ᶜ, |w.val z| ^ r) ^ ((r - 1) / r))
      atTop (𝓝 0) := by
    have ht1 := (Real.continuousAt_rpow_const 0 (1 / r)
      (Or.inr (div_nonneg zero_le_one (by linarith)))).tendsto.comp htail_lim
    rw [Real.zero_rpow (div_ne_zero one_ne_zero (by linarith))] at ht1
    have ht2 := (Real.continuousAt_rpow_const 0 ((r - 1) / r)
      (Or.inr (div_nonneg (by linarith) (by linarith)))).tendsto.comp htail_lim
    rw [Real.zero_rpow (div_ne_zero (by linarith) (by linarith))] at ht2
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htail_fn.eventually (gt_mem_nhds (half_pos hε)))
  have hR_le := (hR R le_rfl).le
  let K : Set E₂ := closedBall (0 : E₂) (R : ℝ)
  have hK_loc := tendsto_integral_rpow_restrict_of_tendsto_eLpNorm hr2.le hr6.le
    (hv_loc K measurableSet_closedBall isBounded_closedBall)
  have hK_fn : Tendsto (fun n ↦ ((r - 1) * (2 * Kr * (2 * M)) ^ (r - 2) * Kr) *
      (∫ z in K, |(v n).val z - w.val z| ^ r) ^ (1 / r) +
      Kr * (∫ z in K, |(v n - w).val z| ^ r) ^ ((r - 1) / r)) atTop (𝓝 0) := by
    have heq_sub : ∀ n : ℕ, ∫ z in K, |(v n - w).val z| ^ r =
        ∫ z in K, |(v n).val z - w.val z| ^ r := fun n ↦
      setIntegral_congr_ae measurableSet_closedBall ((Lp.coeFn_sub (v n).val w.val).mono
        fun z hz _ ↦ by rw [val_sub, hz, Pi.sub_apply])
    have ht1 : Tendsto (fun n ↦ (∫ z in K, |(v n - w).val z| ^ r) ^ (1 / r)) atTop (𝓝 0) := by
      simpa only [heq_sub] using hK_loc
    have ht2 : Tendsto (fun n ↦ (∫ z in K, |(v n - w).val z| ^ r) ^ ((r - 1) / r)) atTop (𝓝 0) := by
      simp_rw [show ∀ n : ℕ, (∫ z in K, |(v n - w).val z| ^ r) ^ ((r - 1) / r) =
          ((∫ z in K, |(v n - w).val z| ^ r) ^ (1 / r)) ^ (r - 1) from fun n ↦ by
        rw [← Real.rpow_mul (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _), one_div_mul_eq_div]]
      have h2 := (Real.continuousAt_rpow_const 0 (r - 1) (Or.inr (by linarith))).tendsto.comp ht1
      rw [Real.zero_rpow (by linarith : r - 1 ≠ 0)] at h2; exact h2
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds.mul hK_loc).add (tendsto_const_nhds.mul ht2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hK_fn.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn ψ ↦ ?_⟩
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hadd_compl : ∀ u : PlanarKPEnergy,
      ∫ z : E₂, |u.val z| ^ (r - 2) * u.val z * ψ.val z =
        (∫ z in K, |u.val z| ^ (r - 2) * u.val z * ψ.val z) +
          ∫ z in Kᶜ, |u.val z| ^ (r - 2) * u.val z * ψ.val z := fun u ↦
    (integral_add_compl hK_meas (integrable_signed_rpow_mul hr2
      (memLp_val_of_two_le_le_six hr2.le hr6.le u)
      (memLp_val_of_two_le_le_six hr2.le hr6.le ψ)).1).symm
  have hK_bd : |(∫ z in K, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
      (∫ z in K, |w.val z| ^ (r - 2) * w.val z * ψ.val z)| +
      |∫ z in K, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z| ≤ (ε / 2) * ‖ψ‖ := by
    have h1 := setIntegral_signed_rpow_diff_le_norm (u₁ := v n) (u₂ := w) (B := 2 * M) hr2 hr6
      hKr0 hKr hK_meas (by linarith [hv_bdd n, hw_bdd]) ψ
    have h2 := setIntegral_signed_rpow_mul_le_norm hr2 hr6 hKr hK_meas (v n - w) ψ
    have hmul := mul_le_mul_of_nonneg_right (hN n hn).le (norm_nonneg ψ)
    linarith [add_le_add h1 h2]
  have hKc_bd : |(∫ z in Kᶜ, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
      (∫ z in Kᶜ, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z)| +
      |∫ z in Kᶜ, |w.val z| ^ (r - 2) * w.val z * ψ.val z| ≤ (ε / 2) * ‖ψ‖ := by
    have h1 := setIntegral_signed_rpow_diff_le_norm (u₁ := v n) (u₂ := v n - w) (B := 3 * M)
      hr2 hr6 hKr0 hKr hK_meas.compl (by linarith [hv_bdd n, hr_bdd n]) ψ
    have h1_eq : ∫ z in Kᶜ, |(v n).val z - (v n - w).val z| ^ r =
        ∫ z in Kᶜ, |w.val z| ^ r :=
      setIntegral_congr_ae hK_meas.compl ((Lp.coeFn_sub (v n).val w.val).mono
        fun z hz _ ↦ by rw [val_sub, hz, Pi.sub_apply, sub_sub_cancel])
    rw [h1_eq] at h1
    have h2 := setIntegral_signed_rpow_mul_le_norm hr2 hr6 hKr hK_meas.compl w ψ
    dsimp only [K] at h1 h2
    have hmul := mul_le_mul_of_nonneg_right hR_le (norm_nonneg ψ)
    linarith [add_le_add h1 h2]
  rw [hadd_compl (v n), hadd_compl (v n - w), hadd_compl w]
  calc |(_ + _) - (_ + _) - (_ + _)|
      = |((∫ z in K, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
            (∫ z in K, |w.val z| ^ (r - 2) * w.val z * ψ.val z) -
            (∫ z in K, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z)) +
          ((∫ z in Kᶜ, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
            (∫ z in Kᶜ, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z) -
            (∫ z in Kᶜ, |w.val z| ^ (r - 2) * w.val z * ψ.val z))| := by congr 1; ring
    _ ≤ (|(∫ z in K, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
            (∫ z in K, |w.val z| ^ (r - 2) * w.val z * ψ.val z)| +
          |∫ z in K, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z|) +
        (|(∫ z in Kᶜ, |(v n).val z| ^ (r - 2) * (v n).val z * ψ.val z) -
            (∫ z in Kᶜ, |(v n - w).val z| ^ (r - 2) * (v n - w).val z * ψ.val z)| +
          |∫ z in Kᶜ, |w.val z| ^ (r - 2) * w.val z * ψ.val z|) :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    _ ≤ (ε / 2) * ‖ψ‖ + (ε / 2) * ‖ψ‖ := add_le_add hK_bd hKc_bd
    _ = ε * ‖ψ‖ := by ring

/-- Brezis--Lieb single-bubble splitting for `v n` around its weak/a.e. limit `w`:
`r n := v n - w` satisfies weak convergence to `0`, Hilbert norm and `L²`-mass splitting,
Brezis--Lieb energy splitting of `kpCombinedFunctional`, and Palais--Smale residual splitting. -/
theorem brezisLieb_single_bubble_split (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) {M : ℝ} {v : ℕ → PlanarKPEnergy} (hv_bdd : ∀ n, ‖v n‖ ≤ M) {w : PlanarKPEnergy}
    (hv_weak : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (v n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w)))
    (hv_loc : ∀ K : Set E₂, MeasurableSet K → Bornology.IsBounded K →
      Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal q)
        (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w : E₂ → ℝ)) (ENNReal.ofReal p)
        (volume.restrict K)) atTop (𝓝 0))
    (hv_ae : ∀ᵐ z ∂(volume : Measure E₂), Tendsto (fun n ↦ (v n).val z) atTop (𝓝 (w.val z)))
    {lam : ℕ → ℝ} {lam₀ : ℝ} (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hPS : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) -
      lam n • kpValDual (v n)‖) atTop (𝓝 0))
    (hpde : ∀ ψ : PlanarKPEnergy, homoInner w ψ - lam₀ * ⟪w.val, ψ.val⟫_ℝ -
      ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z = 0) :
    let r : ℕ → PlanarKPEnergy := fun n ↦ v n - w
    Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (r n)) atTop
        (𝓝 (toWeakSpace ℝ PlanarKPEnergy 0)) ∧
      Tendsto (fun n ↦ ‖r n‖ ^ 2 + ‖w‖ ^ 2 - ‖v n‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(r n).val‖ ^ 2 + ‖w.val‖ ^ 2 - ‖(v n).val‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ homoNormSq (r n) + homoNormSq w - homoNormSq (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (r n) +
        kpCombinedFunctional c₁ c₂ q p w - kpCombinedFunctional c₁ c₂ q p (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) -
        lam n • kpValDual (r n)‖) atTop (𝓝 0) := by
  intro r
  have hr_weak : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (r n)) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy 0)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
      have hf := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_weak) f).sub_const
        (f w)
      rw [sub_self] at hf; rw [map_zero]
      exact hf.congr fun n ↦ by simp only [r, map_sub]
  have hn_sq := hilbert_weak_split_norm_sq (ContinuousLinearMap.id ℝ PlanarKPEnergy) hv_weak
  have hval_sq := hilbert_weak_split_norm_sq valCLM hv_weak
  have hdx_sq := hilbert_weak_split_norm_sq dxCLM hv_weak
  have hdy_sq := hilbert_weak_split_norm_sq antiderivDyCLM hv_weak
  have hhomo_sq : Tendsto (fun n ↦ homoNormSq (r n) + homoNormSq w - homoNormSq (v n))
      atTop (𝓝 0) := by
    have hsum := hdx_sq.add hdy_sq
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by
      simp only [r, homoNormSq_def, dxCLM_apply, antiderivDyCLM_apply]; ring
  have hbl : ∀ {s : ℝ} (hs2 : 2 < s) (hs6 : s < 6),
      Tendsto (fun n ↦ (∫ z : E₂, |(r n).val z| ^ s) + (∫ z : E₂, |w.val z| ^ s) -
        ∫ z : E₂, |(v n).val z| ^ s) atTop (𝓝 0) := by
    intro s hs2 hs6; obtain ⟨Ks, hKs0, hKs⟩ := rpow_int_bound_of_norm hs2 hs6
    have h0 : 0 < s := by linarith
    have hbdd : ∃ M' < (⊤ : ℝ≥0∞), ∀ᶠ n in atTop,
        eLpNorm ((v n).val : E₂ → ℝ) (ENNReal.ofReal s) volume ≤ M' := by
      refine ⟨ENNReal.ofReal (Ks * max M 0), ENNReal.ofReal_lt_top, .of_forall fun n ↦ ?_⟩
      have hm := memLp_val_of_two_le_le_six hs2.le hs6.le (v n)
      rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 h0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal h0.le, ← one_div]
      have hn_le : (∫ z : E₂, ‖(v n : E₂ → ℝ) z‖ ^ s) ^ (1 / s) ≤ Ks * max M 0 := by
        simp only [Real.norm_eq_abs]
        exact (hKs (v n)).trans (mul_le_mul_of_nonneg_left ((hv_bdd n).trans (le_max_left _ _))
          hKs0.le)
      exact ENNReal.ofReal_le_ofReal hn_le
    have hlim := tendsto_integral_norm_rpow_sub_ofReal h0 (fun n ↦ Lp.aestronglyMeasurable _)
      (memLp_val_of_two_le_le_six hs2.le hs6.le w) hv_ae hbdd
    simp only [Real.norm_eq_abs] at hlim
    have hlim' := hlim.congr fun n ↦ by
      rw [show ∫ z : E₂, |(v n).val z - w.val z| ^ s = ∫ z : E₂, |(v n - w).val z| ^ s from
        integral_congr_ae ((Lp.coeFn_sub (v n).val w.val).mono fun z hz ↦ by
          dsimp only; rw [val_sub, hz, Pi.sub_apply])]
    have hsub := (hlim'.sub_const (∫ z : E₂, |w.val z| ^ s)).neg
    rw [sub_self, neg_zero] at hsub
    exact hsub.congr fun n ↦ by simp only [r]; ring
  have hJ_split : Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (r n) +
      kpCombinedFunctional c₁ c₂ q p w - kpCombinedFunctional c₁ c₂ q p (v n)) atTop (𝓝 0) := by
    simp_rw [show ∀ u : PlanarKPEnergy, kpCombinedFunctional c₁ c₂ q p u =
        (1 / 2 : ℝ) * (‖dxCLM u‖ ^ 2 + ‖antiderivDyCLM u‖ ^ 2) -
          (c₁ / q) * (∫ z : E₂, |u.val z| ^ q) - (c₂ / p) * (∫ z : E₂, |u.val z| ^ p) from
      fun u ↦ by
        rw [kpCombinedFunctional_def, (integrable_kpCombinedPotential hq hqp hp u).2,
          homoNormSq_def, dxCLM_apply, antiderivDyCLM_apply]; ring]
    have hlim_all := ((((hdx_sq.add hdy_sq).const_mul (1 / 2 : ℝ)).sub
      ((hbl hq (hqp.trans_lt hp)).const_mul (c₁ / q))).sub
      ((hbl (hq.trans_le hqp) hp).const_mul (c₂ / p)))
    have hz : (1 / 2 : ℝ) * (0 + 0) - (c₁ / q) * 0 - (c₂ / p) * 0 = 0 := by ring
    rw [hz] at hlim_all
    exact hlim_all.congr fun n ↦ by simp only [r]; ring
  have hPS_split : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) -
      lam n • kpValDual (r n)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := tendsto_integral_signed_rpow_split_zero hq (hqp.trans_lt hp) hv_bdd hv_weak
      (fun K hKm hKb ↦ (hv_loc K hKm hKb).1) (ε / (8 * (|c₁| + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := tendsto_integral_signed_rpow_split_zero (hq.trans_le hqp) hp hv_bdd hv_weak
      (fun K hKm hKb ↦ (hv_loc K hKm hKb).2) (ε / (8 * (|c₂| + 1))) (by positivity)
    obtain ⟨N₃, hN₃⟩ :=
      eventually_atTop.mp (hPS.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)))
    obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp hlam (ε / (8 * (‖w‖ + 1))) (by positivity)
    refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
    have hn1 := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hn2 := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hn3 := hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hn4 := hN₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg
      (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) - lam n • kpValDual (r n)))]
    have h_op : ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) - lam n • kpValDual (r n)‖ ≤
        ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun ψ ↦ ?_
      let Iq : ℝ := (∫ z : E₂, |(v n).val z| ^ (q - 2) * (v n).val z * ψ.val z) -
        (∫ z : E₂, |(r n).val z| ^ (q - 2) * (r n).val z * ψ.val z) -
        (∫ z : E₂, |w.val z| ^ (q - 2) * w.val z * ψ.val z)
      let Ip : ℝ := (∫ z : E₂, |(v n).val z| ^ (p - 2) * (v n).val z * ψ.val z) -
        (∫ z : E₂, |(r n).val z| ^ (p - 2) * (r n).val z * ψ.val z) -
        (∫ z : E₂, |w.val z| ^ (p - 2) * w.val z * ψ.val z)
      have h_ident :
          (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) - lam n • kpValDual (r n)) ψ =
            (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) - lam n • kpValDual (v n)) ψ +
            (lam n - lam₀) * ⟪w.val, ψ.val⟫_ℝ -
            (homoInner w ψ - lam₀ * ⟪w.val, ψ.val⟫_ℝ -
              ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z) +
            c₁ * Iq + c₂ * Ip := by
        simp only [Iq, Ip, sub_apply, smul_apply, smul_eq_mul,
          fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp, kpValDual_apply,
          kpCombinedNonlin_integral_eq c₁ c₂ hq hqp hp, r]
        rw [homoInner_sub_left, val_sub, inner_sub_left]; ring
      rw [h_ident, hpde ψ, sub_zero]
      have b1 : |(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) - lam n • kpValDual (v n)) ψ| ≤
          (ε / 8) * ‖ψ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hn3.le (norm_nonneg _))
      have b2 : |(lam n - lam₀) * ⟪w.val, ψ.val⟫_ℝ| ≤ (ε / 8) * ‖ψ‖ := by
        rw [Real.dist_eq] at hn4; rw [abs_mul]
        have h_in : |⟪w.val, ψ.val⟫_ℝ| ≤ (‖w‖ + 1) * ‖ψ‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (by linarith [norm_val_le w]) (norm_val_le ψ) (norm_nonneg _)
              (by positivity))
        refine (mul_le_mul hn4.le h_in (abs_nonneg _) (by positivity)).trans_eq ?_
        have hpos : ‖w‖ + 1 ≠ 0 := by positivity
        field_simp [hpos]
      have b3 : |c₁ * Iq| ≤ (ε / 8) * ‖ψ‖ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hn1 ψ) (abs_nonneg _)).trans ((by
          nlinarith [norm_nonneg ψ, show 0 ≤ ε / (8 * (|c₁| + 1)) by positivity] :
          |c₁| * (ε / (8 * (|c₁| + 1)) * ‖ψ‖) ≤ (|c₁| + 1) * (ε / (8 * (|c₁| + 1))) * ‖ψ‖).trans_eq
          (by field_simp))
      have b4 : |c₂ * Ip| ≤ (ε / 8) * ‖ψ‖ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hn2 ψ) (abs_nonneg _)).trans ((by
          nlinarith [norm_nonneg ψ, show 0 ≤ ε / (8 * (|c₂| + 1)) by positivity] :
          |c₂| * (ε / (8 * (|c₂| + 1)) * ‖ψ‖) ≤ (|c₂| + 1) * (ε / (8 * (|c₂| + 1))) * ‖ψ‖).trans_eq
          (by field_simp))
      have h123 : |((fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) -
              lam n • kpValDual (v n)) ψ +
              (lam n - lam₀) * ⟪w.val, ψ.val⟫_ℝ) + c₁ * Iq + c₂ * Ip| ≤
          |(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) - lam n • kpValDual (v n)) ψ| +
            |(lam n - lam₀) * ⟪w.val, ψ.val⟫_ℝ| + |c₁ * Iq| + |c₂ * Ip| := by
        let a₁ := (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) - lam n • kpValDual (v n)) ψ
        let a₂ := (lam n - lam₀) * ⟪w.val, ψ.val⟫_ℝ
        linarith [abs_add_le (a₁ + a₂ + c₁ * Iq) (c₂ * Ip),
          abs_add_le (a₁ + a₂) (c₁ * Iq), abs_add_le a₁ a₂]
      exact h123.trans (by linarith)
    exact h_op.trans_lt (half_lt_self hε)
  exact ⟨hr_weak, hn_sq, hval_sq.congr fun n ↦ by simp only [valCLM_apply, r], hhomo_sq,
    hJ_split, hPS_split⟩

end BubbleSplitting

end PlanarKP
