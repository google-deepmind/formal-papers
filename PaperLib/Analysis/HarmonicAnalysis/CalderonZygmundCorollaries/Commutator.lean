module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund

import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Weighted
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Truncation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Coifman–Rochberg–Weiss Commutator Theorem for Calderón–Zygmund Operators

Forward direction of the Coifman–Rochberg–Weiss commutator theorem on canonical `MeasureTheory`,
`TauCeti`, and `PaperLib` carriers, proved via Cauchy's integral formula on exponential
conjugations `exp(z b) T exp(-z b)` combined with the John–Nirenberg exponential $A_p$ weights and
Coifman–Fefferman weighted $L^p$ estimates from
`PaperLib.Analysis.HarmonicAnalysis.CalderonZygmundCorollaries.Weighted`.

## Main declarations

* `MeasureTheory.IsCalderonZygmundOperator.exists_commutator_eLpNorm_le`: for any `ℂ`-linear
  Calderón–Zygmund operator `T` on `L²(V; ℂ)` and `1 < p < ∞`, `[b, T]` satisfies an `L^p` bound
  controlled by `C * TauCeti.bmoSeminorm b volume`.
* `MeasureTheory.hilbertTransform_commutator_eLpNorm_le`: specialization of the forward
  Coifman–Rochberg–Weiss commutator bound to `hilbertTransform` on `ℝ`.

## References

* Andrei Vasin, *A T(L) theorem for the Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)*,
  arXiv:2308.10887 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Coifman–Rochberg–Weiss Forward Commutator Theorem -/

section CommutatorForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Bounded `ℂ`-linear multiplication on `L²(V; ℂ)` by a bounded measurable real function. -/
private noncomputable def realMulOp {b : V → ℝ} (hb_m : AEStronglyMeasurable b volume)
    {R : ℝ} (hR : 0 ≤ R) (hb_bd : ∀ x, |b x| ≤ R) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) := by
  have hle : ∀ f : Lp ℂ 2 (volume : Measure V),
      eLpNorm (fun x ↦ (b x : ℂ) * f x) 2 volume ≤ ENNReal.ofReal R * eLpNorm f 2 volume := fun f ↦
    (eLpNorm_mono (g := fun x ↦ R • f x)
      (show AEStronglyMeasurable (fun x ↦ (b x : ℂ) * f x) volume from
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hb_m).mul
          (Lp.aestronglyMeasurable f)) fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hR]
        exact mul_le_mul_of_nonneg_right (hb_bd x) (norm_nonneg _)).trans_eq <| by
      rw [show (fun x ↦ R • f x) = R • (f : V → ℂ) from rfl, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal hR]
  have hmem : ∀ f : Lp ℂ 2 (volume : Measure V), MemLp (fun x ↦ (b x : ℂ) * f x) 2 volume :=
    fun f ↦ (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr <|
      (hle f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top)
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (fun x ↦ (b x : ℂ) * f x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5; rw [h1, h4, mul_add, ← h2, ← h3, ← h5]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hmem f).toLp _)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢
        rw [h1, h3, mul_left_comm, ← h2, ← h4] } R fun f ↦ by
    change ‖(hmem f).toLp (fun x ↦ (b x : ℂ) * f x)‖ ≤ R * ‖f‖; rw [Lp.norm_toLp, Lp.norm_def]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR] using
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top) (hle f)

private lemma coeFn_realMulOp {b : V → ℝ} (hb_m : AEStronglyMeasurable b volume)
    {R : ℝ} (hR : 0 ≤ R) (hb_bd : ∀ x, |b x| ≤ R) (f : Lp ℂ 2 (volume : Measure V)) :
    (realMulOp hb_m hR hb_bd f : V → ℂ) =ᵐ[volume] fun x ↦ (b x : ℂ) * f x := by
  dsimp only [realMulOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma coeFn_exp_smul_realMulOp {b : V → ℝ} (hb_m : AEStronglyMeasurable b volume)
    {R : ℝ} (hR : 0 ≤ R) (hb_bd : ∀ x, |b x| ≤ R) (ζ : ℂ) (f : Lp ℂ 2 (volume : Measure V)) :
    (NormedSpace.exp (ζ • realMulOp hb_m hR hb_bd) f : V → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (ζ * (b x : ℂ)) * f x := by
  let B := realMulOp hb_m hR hb_bd
  have hpow : ∀ n : ℕ, (((ζ • B) ^ n) f : V → ℂ) =ᵐ[volume]
      fun x ↦ (ζ * (b x : ℂ)) ^ n * f x := fun n ↦ by
    induction n with
    | zero => exact .of_forall fun x ↦ by simp
    | succ n ih =>
      rw [pow_succ']
      filter_upwards [Lp.coeFn_smul ζ (B (((ζ • B) ^ n) f)),
        coeFn_realMulOp hb_m hR hb_bd (((ζ • B) ^ n) f), ih] with x h1 h2 h3
      change (ζ • B (((ζ • B) ^ n) f) : Lp ℂ 2 volume) x = _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, pow_succ']; ring
  let S : ℕ → Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
    fun N ↦ ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • (ζ • B) ^ n
  have hS_tend : Tendsto (fun N ↦ S N f) atTop (𝓝 (NormedSpace.exp (ζ • B) f)) :=
    (((ContinuousLinearMap.apply ℂ (Lp ℂ 2 (volume : Measure V)) f).continuous.tendsto _).comp
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (ζ • B)).tendsto_sum_nat).congr fun N ↦ by
      simp [S]
  obtain ⟨ns, hns, hS_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hS_tend).exists_seq_tendsto_ae
  have hall_pow : ∀ᵐ x ∂(volume : Measure V), ∀ n : ℕ,
      (((n.factorial : ℂ)⁻¹ • ((ζ • B) ^ n) f : Lp ℂ 2 volume) : V → ℂ) x =
        (n.factorial : ℂ)⁻¹ * (ζ * (b x : ℂ)) ^ n * f x :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [Lp.coeFn_smul (n.factorial : ℂ)⁻¹ (((ζ • B) ^ n) f), hpow n] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, mul_assoc]
  have hS_eval : ∀ N, (S N f : V → ℂ) =ᵐ[volume] fun x ↦
      (∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * (ζ * (b x : ℂ)) ^ n) * f x := fun N ↦ by
    filter_upwards [(show S N f = ∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ • ((ζ • B) ^ n) f by
      simp [S]) ▸ Lp.coeFn_fun_finsetSum (Finset.range N) _, hall_pow] with x h1 h2
    rw [h1, Finset.sum_congr rfl fun n _ ↦ h2 n, ← Finset.sum_mul]
  filter_upwards [hS_ae, ae_all_iff.mpr hS_eval] with x hx1 hx2
  refine tendsto_nhds_unique hx1 (((((Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp
    (ζ * (b x : ℂ))).congr_fun fun n ↦ by simp [div_eq_inv_mul]).tendsto_sum_nat.comp
      hns.tendsto_atTop).mul_const (f x)).congr fun k ↦ (hx2 (ns k)).symm)

private lemma eLpNorm_le_of_forall_inner_le {p : ℝ} (hp : 1 < p)
    {u : Lp ℂ 2 (volume : Measure V)} {D : ℝ≥0∞}
    (hdu : ∀ g : Lp ℂ 2 (volume : Measure V),
      ‖inner ℂ g u‖ₑ ≤ D * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm u (ENNReal.ofReal p) volume ≤ D := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1); have hq_pos : 0 < q := div_pos hp_pos hp1
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let u₀ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_m := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hu₀_ae : (u : V → ℂ) =ᵐ[volume] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u), ENNReal.toReal_ofReal hp_pos.le,
    lintegral_congr_ae (hu₀_ae.mono fun x hx ↦ by rw [hx])]
  let E : ℕ → Set V := fun n ↦ ball (0 : V) (n + 1) ∩ {x | ‖u₀ x‖ ≤ (n + 1 : ℝ)}
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_ball.inter (measurableSet_le hu₀_m.norm.measurable measurable_const)
  have htrunc : ∀ n : ℕ, (∫⁻ x in E n, ‖u₀ x‖ₑ ^ p) ^ (1 / p) ≤ D := fun n ↦ by
    let g_base : V → ℂ := fun x ↦ if u₀ x = 0 then 0 else ((‖u₀ x‖ ^ (p - 2) : ℝ) : ℂ) * u₀ x
    let g_fn : V → ℂ := (E n).indicator g_base
    have hg_base_m : StronglyMeasurable g_base :=
      StronglyMeasurable.ite (measurableSet_eq_fun hu₀_m.measurable measurable_const)
        stronglyMeasurable_const ((Complex.continuous_ofReal.comp_stronglyMeasurable
          (hu₀_m.norm.measurable.pow_const (p - 2)).stronglyMeasurable).mul hu₀_m)
    have hg_base_norm : ∀ x, ‖g_base x‖ = ‖u₀ x‖ ^ (p - 1) := fun x ↦ by
      by_cases hu0 : u₀ x = 0
      · simp [g_base, hu0, Real.zero_rpow hp1.ne']
      · simp only [g_base, ite_eq_right hu0, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hu0), show p - 2 + 1 = p - 1 by ring]
    have hvolE : (volume : Measure V) (E n) < ∞ :=
      (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
    have hg_mem2 : MemLp g_fn 2 (volume : Measure V) := by
      rw [memLp_iff_eLpNorm_of_pos (by norm_num),
        eLpNorm_indicator_eq_eLpNorm_restrict (hEm n).nullMeasurableSet]
      exact (eLpNorm_le_of_ae_bound hg_base_m.aestronglyMeasurable.restrict
        ((ae_restrict_mem (hEm n)).mono fun x hx ↦ by
          rw [hg_base_norm]; exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hp1.le)).trans_lt <|
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (by rw [Measure.restrict_apply_univ]; exact hvolE.ne)) ENNReal.ofReal_lt_top
    let g := hg_mem2.toLp g_fn; set I : ℝ≥0∞ := ∫⁻ x in E n, ‖u₀ x‖ₑ ^ p
    have hI_fin : I ≠ ∞ := ne_of_lt <|
      ((setLIntegral_mono' (hEm n) fun x hx ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx.2 hp_pos.le)).trans_eq
        (setLIntegral_const _ _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolE)
    have hpair : ∀ x, inner ℂ (g_fn x) (u₀ x) =
        Complex.ofRealCLM ((E n).indicator (fun y ↦ ‖u₀ y‖ ^ p) x) := fun x ↦ by
      by_cases hx : x ∈ E n
      · simp only [g_fn, g_base, indicator_of_mem hx]
        by_cases hu0 : u₀ x = 0
        · simp [hu0, Real.zero_rpow hp_pos.ne']
        · change u₀ x * starRingEnd ℂ ((if u₀ x = 0 then 0 else
              ((‖u₀ x‖ ^ (p - 2) : ℝ) : ℂ) * u₀ x)) = ((‖u₀ x‖ ^ p : ℝ) : ℂ)
          rw [ite_eq_right hu0, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj',
            ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
            ← Real.rpow_add (norm_pos_iff.mpr hu0)]; congr 2; ring
      · simp [g_fn, hx]
    have hI_eq_ind : ∫⁻ x, ENNReal.ofReal ((E n).indicator (fun y ↦ ‖u₀ y‖ ^ p) x) = I := by
      rw [show I = ∫⁻ x in E n, ‖u₀ x‖ₑ ^ p from rfl, ← lintegral_indicator (hEm n)]
      exact lintegral_congr fun x ↦ by
        by_cases hx : x ∈ E n
        · rw [indicator_of_mem hx, indicator_of_mem hx,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
        · simp [hx]
    have hnn : ∀ x, 0 ≤ (E n).indicator (fun y ↦ ‖u₀ y‖ ^ p) x :=
      fun x ↦ indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x
    have hint_real : Integrable ((E n).indicator (fun y ↦ ‖u₀ y‖ ^ p)) volume :=
      ⟨((hu₀_m.norm.measurable.pow_const p).stronglyMeasurable.indicator
        (hEm n)).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm]
        exact ((lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hnn x)).trans hI_eq_ind).trans_lt
          hI_fin.lt_top⟩
    have hinner_eq : ‖inner ℂ g u‖ₑ = I := by
      have h1 : inner ℂ g u = ∫ x, Complex.ofRealCLM ((E n).indicator (fun y ↦ ‖u₀ y‖ ^ p) x) := by
        rw [L2.inner_def]
        exact integral_congr_ae <| by
          filter_upwards [hg_mem2.coeFn_toLp, hu₀_ae] with x hgx hux; rw [hgx, hux, hpair x]
      rw [h1, Complex.ofRealCLM.integral_comp_comm hint_real, ← ofReal_norm,
        show ‖Complex.ofRealCLM (∫ x, (E n).indicator (fun y ↦ ‖u₀ y‖ ^ p) x)‖ =
          |∫ x, (E n).indicator (fun y ↦ ‖u₀ y‖ ^ p) x| by simp,
        abs_of_nonneg (integral_nonneg hnn),
        ofReal_integral_eq_lintegral_ofReal hint_real (.of_forall hnn), hI_eq_ind]
    have hgq_eq : eLpNorm g (ENNReal.ofReal q) volume = I ^ (1 / q) := by
      rw [eLpNorm_congr_ae hg_mem2.coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top (hg_base_m.indicator (hEm n)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le]
      congr 1; rw [show I = ∫⁻ x in E n, ‖u₀ x‖ₑ ^ p from rfl, ← lintegral_indicator (hEm n)]
      exact lintegral_congr fun x ↦ by
        by_cases hx : x ∈ E n
        · rw [← ofReal_norm, show ‖g_fn x‖ = ‖u₀ x‖ ^ (p - 1) by simp [g_fn, hx, hg_base_norm],
            indicator_of_mem hx,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le,
            ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
        · simp [hx, ENNReal.zero_rpow_of_pos hq_pos]
    have hstep := hdu g; rw [hinner_eq, hgq_eq] at hstep
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    · have hsplit : I ^ (1 / p) * I ^ (1 / q) = I := by
        rw [← ENNReal.rpow_add _ _ hI0 hI_fin, one_div, one_div, hpq.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_fin).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_fin)).mp (hsplit.trans_le hstep)
  have hmono : Monotone fun n : ℕ ↦ (E n).indicator (fun x ↦ ‖u₀ x‖ₑ ^ p) := fun m n hmn x ↦ by
    dsimp only; by_cases hx : x ∈ E m
    · have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hxn : x ∈ E n := ⟨ball_subset_ball hmn' hx.1, le_trans hx.2 hmn'⟩
      rw [indicator_of_mem hx, indicator_of_mem hxn]
    · rw [indicator_of_notMem hx]; exact zero_le
  have hsup : (fun x ↦ ‖u₀ x‖ₑ ^ p) = fun x ↦ ⨆ n : ℕ, (E n).indicator (fun y ↦ ‖u₀ y‖ₑ ^ p) x := by
    ext x; refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self' (fun _ _ ↦ zero_le) x)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (dist x 0) ‖u₀ x‖)
    exact le_iSup_of_le N (by rw [indicator_of_mem (show x ∈ E N from
      ⟨mem_ball.mpr (by linarith [le_max_left (dist x 0) ‖u₀ x‖]),
        by change ‖u₀ x‖ ≤ (N : ℝ) + 1; linarith [le_max_right (dist x 0) ‖u₀ x‖]⟩)])
  rw [hsup, lintegral_iSup (fun n ↦ (hu₀_m.eNorm.pow_const p).indicator (hEm n)) hmono,
    ENNReal.iSup_rpow_of_pos (by positivity)]
  exact iSup_le fun n ↦ by rw [lintegral_indicator (hEm n)]; exact htrunc n

private lemma inner_commutator_le_of_conjugate_eLpNorm_le {p : ℝ} (hp : 1 < p)
    (T B : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    {f g : Lp ℂ 2 (volume : Measure V)} {r : ℝ} (hr_pos : 0 < r) {N₁ : ℝ≥0}
    (hf_fin : eLpNorm f (ENNReal.ofReal p) volume ≠ ∞)
    (hg_fin : eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume ≠ ∞)
    (hconj : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      eLpNorm ((NormedSpace.exp (z • B) * T * NormedSpace.exp ((-z) • B)) f)
          (ENNReal.ofReal p) volume ≤
        (N₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume) :
    ‖inner ℂ g (B (T f) - T (B f))‖ₑ ≤
      ENNReal.ofReal r⁻¹ * ((N₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume *
        eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1); have hq_pos : 0 < q := div_pos hp_pos hp1
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let comm : Lp ℂ 2 (volume : Measure V) := B (T f) - T (B f)
  let Ψ : ℂ → (Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :=
    fun ζ ↦ NormedSpace.exp (ζ • B) * T * NormedSpace.exp ((-ζ) • B)
  have hΨ_deriv : ∀ ζ : ℂ, HasDerivAt Ψ
      (B * NormedSpace.exp (ζ • B) * T * NormedSpace.exp ((-ζ) • B) +
        NormedSpace.exp (ζ • B) * T * (-(B * NormedSpace.exp ((-ζ) • B)))) ζ := fun ζ ↦
    ((hasDerivAt_exp_smul_const' B ζ).mul_const T).mul <| by
      simpa only [Function.comp_def, neg_one_smul, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const' B (-ζ)).scomp ζ (hasDerivAt_neg ζ)
  let L : (Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) →L[ℂ] ℂ :=
    (innerSL ℂ g).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (volume : Measure V)) f)
  let ψ : ℂ → ℂ := fun ζ ↦ L (Ψ ζ)
  have hψ_hasDeriv : ∀ ζ : ℂ, HasDerivAt ψ
      (L (B * NormedSpace.exp (ζ • B) * T * NormedSpace.exp ((-ζ) • B) +
        NormedSpace.exp (ζ • B) * T * (-(B * NormedSpace.exp ((-ζ) • B))))) ζ :=
    fun ζ ↦ L.hasFDerivAt.comp_hasDerivAt ζ (hΨ_deriv ζ)
  have hψ_deriv0 : deriv ψ 0 = inner ℂ g comm := by
    rw [(hψ_hasDeriv 0).deriv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one, one_mul,
      add_apply, mul_apply_eq_comp, neg_apply, map_neg, sub_eq_add_neg, comm]
  set S_bd : ℝ := ((N₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume *
      eLpNorm g (ENNReal.ofReal q) volume).toReal
  have hS_fin : (N₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume *
      eLpNorm g (ENNReal.ofReal q) volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf_fin) hg_fin
  have hψ_bd : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖ψ z‖ ≤ S_bd := fun z hz ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal hS_fin]
    change ‖inner ℂ g (Ψ z f)‖ₑ ≤ _; rw [L2.inner_def]
    calc ‖∫ x, inner ℂ (g x) (Ψ z f x)‖ₑ
        ≤ ∫⁻ x, ‖Ψ z f x‖ₑ * ‖g x‖ₑ := (eNorm_integral_le_lintegral_eNorm _).trans <|
          lintegral_mono fun x ↦ by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
              mul_comm]; exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ ≤ (∫⁻ x, ‖Ψ z f x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq (Lp.aestronglyMeasurable _).eNorm
            (Lp.aestronglyMeasurable g).eNorm
      _ = eLpNorm (Ψ z f) (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
              ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
              ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g),
            ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]
      _ ≤ _ := by gcongr; exact hconj z hz
  have hcauchy : ∮ z in C(0, r), (1 / (z - 0) ^ 2) • ψ z =
      (2 * Real.pi * Complex.I) • inner ℂ g comm :=
    hψ_deriv0 ▸ DifferentiableOn.deriv_eq_smul_circleIntegral hr_pos
      (Differentiable.differentiableOn fun ζ ↦ (hψ_hasDeriv ζ).differentiableAt)
  have hnorm_ci : ‖∮ z in C(0, r), (1 / (z - 0) ^ 2) • ψ z‖ ≤
      2 * Real.pi * r * (r⁻¹ ^ 2 * S_bd) := by
    simpa only [abs_of_pos hr_pos] using circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le
      (f := fun z ↦ (1 / (z - 0) ^ 2) • ψ z) (c := 0) (C := r⁻¹ ^ 2 * S_bd) fun z hz ↦ by
        have hz' : ‖z‖ = r := by simpa [dist_zero_right] using Metric.mem_sphere.mp hz
        rw [smul_eq_mul, norm_mul, sub_zero, one_div, norm_inv, norm_pow, inv_pow, hz']
        exact mul_le_mul_of_nonneg_left (hψ_bd z hz) (by positivity)
  rw [hcauchy, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    show 2 * Real.pi * r * (r⁻¹ ^ 2 * S_bd) = 2 * Real.pi * (r⁻¹ * S_bd) by field_simp [hr_pos.ne']]
    at hnorm_ci
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖inner ℂ g comm‖
      ≤ ENNReal.ofReal (r⁻¹ * S_bd) :=
        ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hnorm_ci (by positivity))
    _ = ENNReal.ofReal r⁻¹ * ((N₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume *
          eLpNorm g (ENNReal.ofReal q) volume) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hS_fin]

/-- Core Cauchy-integral Coifman–Rochberg–Weiss bound for a bounded real-valued symbol `b`. -/
private theorem commutator_eLpNorm_le_of_bounded_real [Nontrivial V]
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ →L[ℝ] ℂ} (hT : IsCalderonZygmundOperator (T.restrictScalars ℝ) K)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {b : V → ℝ} (hb_m : AEStronglyMeasurable b volume) {R : ℝ} (hR : 0 ≤ R)
      (hb_bd : ∀ x, |b x| ≤ R) (f : Lp ℂ 2 (volume : Measure V)),
      eLpNorm (fun x ↦ (b x : ℂ) * T f x - T (realMulOp hb_m hR hb_bd f) x)
          (ENNReal.ofReal p) volume ≤
        C * TauCeti.bmoSeminorm b volume * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨A, hA, κ, hExp⟩ := exists_isMuckenhouptWeight_exp_mul_of_bmoSeminorm_le (V := V) hp
  obtain ⟨N, _, hN⟩ := hT.exists_weighted_Lp_bound hp
  let N₁ : ℝ≥0 := N κ + 1; have hN₁_pos : 0 < N₁ := add_pos_of_nonneg_of_pos zero_le one_pos
  let C : ℝ≥0 := (p / A).toNNReal * N₁
  have hC_pos : (0 : ℝ≥0∞) < C :=
    ENNReal.coe_pos.mpr (mul_pos (Real.toNNReal_pos.mpr (div_pos hp_pos hA)) hN₁_pos)
  refine ⟨C, fun {b} hb_m {R} hR hb_bd f ↦ ?_⟩
  have hb_top : MemLp b ∞ volume :=
    memLp_top_of_bound hb_m R (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb_bd x)
  have hb_loc : LocallyIntegrable b volume := hb_top.locallyIntegrable le_top
  let B := realMulOp hb_m hR hb_bd
  rcases eq_or_ne (TauCeti.bmoSeminorm b volume) 0 with hb0 | hb0
  · obtain ⟨c, hc⟩ := (TauCeti.bmoSeminorm_eq_zero_iff hb_loc).mp hb0
    have hBf : B f = (c : ℂ) • f := Lp.ext <| by
      filter_upwards [coeFn_realMulOp hb_m hR hb_bd f, Lp.coeFn_smul (c : ℂ) f, hc] with x h1 h2 h3
      rw [h1, h3, h2, Pi.smul_apply, smul_eq_mul]
    rw [eLpNorm_congr_ae (show (fun x ↦ (b x : ℂ) * T f x - T (B f) x) =ᵐ[volume] 0 by
      rw [hBf, map_smul]; filter_upwards [hc, Lp.coeFn_smul (c : ℂ) (T f)] with x h1 h2
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, sub_self]; rfl), eLpNorm_zero]; exact zero_le
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) volume) ∞ with hf_top | hf_fin
  · rw [hf_top, ENNReal.mul_top (mul_ne_zero hC_pos.ne' hb0)]; exact le_top
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) volume) 0 with hf0 | hf0
  · have hf_eq0 : f = 0 := Lp.ext (((eLpNorm_eq_zero_iff
      (ENNReal.ofReal_pos.mpr hp_pos).ne').mp hf0).trans (Lp.coeFn_zero ℂ 2 volume).symm)
    rw [eLpNorm_congr_ae (show (fun x ↦ (b x : ℂ) * T f x - T (B f) x) =ᵐ[volume] 0 by
      rw [hf_eq0, map_zero, map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure V)] with x hx; rw [hx]; simp),
      eLpNorm_zero]; exact zero_le
  set M : ℝ≥0 := (TauCeti.bmoSeminorm b volume).toNNReal
  have hM_eq : (M : ℝ≥0∞) = TauCeti.bmoSeminorm b volume :=
    ENNReal.coe_toNNReal hb_top.memBMO.bmoSeminorm_lt_top.ne
  have hM_pos : 0 < (M : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h ↦ hb0 (by rw [← hM_eq, h, ENNReal.coe_zero]))
  set r : ℝ := A / (p * (M : ℝ)); have hr_pos : 0 < r := div_pos hA (mul_pos hp_pos hM_pos)
  have hcomm_ae : ((B (T f) - T (B f) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume]
      fun x ↦ (b x : ℂ) * T f x - T (B f) x := by
    filter_upwards [Lp.coeFn_sub (B (T f)) (T (B f)),
      coeFn_realMulOp hb_m hR hb_bd (T f)] with x h1 h2; rw [h1, Pi.sub_apply, h2]
  rw [← eLpNorm_congr_ae hcomm_ae]; refine eLpNorm_le_of_forall_inner_le hp fun g ↦ ?_
  rcases eq_or_ne (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) ∞ with hg_top | hg_fin
  · rw [hg_top, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hC_pos.ne' hb0) hf0)]; exact le_top
  have hconj : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      eLpNorm ((NormedSpace.exp (z • B) * T * NormedSpace.exp ((-z) • B)) f)
          (ENNReal.ofReal p) volume ≤
        (N₁ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have ht_le : |p * z.re| * M ≤ A := by
      rw [abs_mul, abs_of_pos hp_pos]
      calc p * |z.re| * M ≤ p * ‖z‖ * M := by gcongr; exact Complex.abs_re_le_norm z
        _ = A := by rw [hz]; simp only [r]; field_simp [hp_pos.ne', hM_pos.ne']
    obtain ⟨hw_Ap, hw_le⟩ := hExp hb_loc (le_of_eq hM_eq.symm) ht_le
    let w : V → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (p * z.re * b x))
    let fz : Lp ℂ 2 (volume : Measure V) := NormedSpace.exp ((-z) • B) f
    have hnorm_exp : ∀ (ζ : ℂ) (x : V),
        ‖Complex.exp (ζ * (b x : ℂ))‖ₑ ^ p = ENNReal.ofReal (Real.exp (p * ζ.re * b x)) := by
      intro ζ x
      rw [← ofReal_norm, Complex.norm_exp, show (ζ * (b x : ℂ)).re = ζ.re * b x by simp,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp_pos.le]
    have hlhs : ∫⁻ x, ‖((NormedSpace.exp (z • B) * T * NormedSpace.exp ((-z) • B)) f) x‖ₑ ^ p =
        ∫⁻ x, ‖T fz x‖ₑ ^ p * w x :=
      lintegral_congr_ae <| (coeFn_exp_smul_realMulOp hb_m hR hb_bd z (T fz)).mono fun x hx ↦ by
        dsimp only; rw [show (NormedSpace.exp (z • B) * T * NormedSpace.exp ((-z) • B)) f =
            NormedSpace.exp (z • B) (T fz) from rfl, hx, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, hnorm_exp z x, mul_comm]
    have hrhs : ∫⁻ x, ‖fz x‖ₑ ^ p * w x = ∫⁻ x, ‖f x‖ₑ ^ p :=
      lintegral_congr_ae <| (coeFn_exp_smul_realMulOp hb_m hR hb_bd (-z) f).mono fun x hx ↦ by
        dsimp only; rw [show fz = NormedSpace.exp ((-z) • B) f from rfl, hx, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, hnorm_exp (-z) x]
        simp only [w, Complex.neg_re, mul_neg, neg_mul]
        rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [hlhs, ← hrhs]
    exact (hN w κ hw_Ap hw_le fz).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr le_self_add) _)
  refine (inner_commutator_le_of_conjugate_eLpNorm_le hp T B hr_pos hf_fin hg_fin hconj).trans_eq ?_
  rw [show r⁻¹ = (p / A) * (M : ℝ) by simp only [r]; field_simp [hA.ne', hp_pos.ne', hM_pos.ne'],
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, hM_eq]
  simp only [C, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]; ring

private lemma memBMO_comp_clm {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    TauCeti.MemBMO (fun x ↦ L (b x)) volume ∧
      TauCeti.bmoSeminorm (fun x ↦ L (b x)) volume ≤ TauCeti.bmoSeminorm b volume := by
  have hbmo : TauCeti.bmoSeminorm (fun x ↦ L (b x)) volume ≤ TauCeti.bmoSeminorm b volume :=
    TauCeti.bmoSeminorm_le fun c r ↦ by
      have hint : IntegrableOn b (ball c r) volume :=
        (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
          ball_subset_closedBall
      refine (?_ : ⨍⁻ y in ball c r, ‖L (b y) - ⨍ z in ball c r, L (b z) ∂volume‖ₑ ≤
          ⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂volume‖ₑ).trans
        (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume c r)
      rw [setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono fun y ↦ ?_) _
      rw [setAverage_eq, setAverage_eq, L.integral_comp_comm hint, ← map_smul, ← map_sub,
        ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
  exact ⟨TauCeti.memBMO_iff.mpr ⟨fun x ↦
    let ⟨s, hs, hint⟩ := hb.locallyIntegrable x; ⟨s, hs, L.integrable_comp hint⟩,
    hbmo.trans_lt hb.bmoSeminorm_lt_top⟩, hbmo⟩

private theorem commutator_eLpNorm_le_of_real [Nontrivial V]
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ →L[ℝ] ℂ} (hT : IsCalderonZygmundOperator (T.restrictScalars ℝ) K)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {b : V → ℝ}, TauCeti.MemBMO b volume →
      ∀ (f : Lp ℂ 2 (volume : Measure V)) (hbf : MemLp (fun x ↦ (b x : ℂ) * f x) 2 volume),
        eLpNorm (fun x ↦ (b x : ℂ) * T f x - T (hbf.toLp _) x) (ENNReal.ofReal p) volume ≤
          C * TauCeti.bmoSeminorm b volume * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨C₀, hC₀⟩ := commutator_eLpNorm_le_of_bounded_real hT hp
  refine ⟨2 * C₀, fun {b} hb f hbf ↦ ?_⟩
  let bn : ℕ → V → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (b x))
  have hbn_m : ∀ n, AEStronglyMeasurable (bn n) volume := fun n ↦
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf
      hb.locallyIntegrable.aestronglyMeasurable)
  have hbn_bd : ∀ n x, |bn n x| ≤ (n : ℝ) := fun n x ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hbn_le_b : ∀ n x, |bn n x| ≤ |b x| := fun n x ↦ by
    rw [abs_le]
    exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (b x)]) (neg_abs_le _)),
      max_le (by linarith [abs_nonneg (b x)]) ((min_le_right _ _).trans (le_abs_self _))⟩
  let Bn : ℕ → Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
    fun n ↦ realMulOp (hbn_m n) (Nat.cast_nonneg n) (hbn_bd n)
  have hbn_ev : ∀ x : V, ∀ᶠ n : ℕ in atTop, bn n x = b x := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |b x|
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hNn : |b x| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
    simp [bn, min_eq_right (le_of_abs_le hNn), max_eq_right (neg_le_of_abs_le hNn)]
  have hBn_tend : Tendsto (fun n ↦ Bn n f) atTop (𝓝 (hbf.toLp _)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (hbf.toLp _)).mpr <|
      TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
        (.of_forall fun _ ↦ Lp.aestronglyMeasurable _) hbf (C := 2) (.of_forall fun n ↦ ?_) ?_
    · filter_upwards [coeFn_realMulOp (hbn_m n) (Nat.cast_nonneg n) (hbn_bd n) f,
        hbf.coeFn_toLp] with x h1 h2
      rw [h1, h2, ENNReal.coe_ofNat, two_mul]
      refine eNorm_sub_le.trans (add_le_add_left ?_ _)
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbn_le_b n x) (norm_nonneg _))
    · filter_upwards [ae_all_iff.mpr fun n ↦
          coeFn_realMulOp (hbn_m n) (Nat.cast_nonneg n) (hbn_bd n) f,
        hbf.coeFn_toLp] with x hx hfx
      exact tendsto_const_nhds.congr'
        ((hbn_ev x).mono fun n hn ↦ by dsimp only [Bn]; rw [hx n, hfx, hn])
  obtain ⟨ns, hns, hTBn_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((T.continuous.tendsto _).comp hBn_tend)).exists_seq_tendsto_ae
  have hcomm_ae : ∀ᵐ x ∂(volume : Measure V),
      Tendsto (fun k ↦ ‖(bn (ns k) x : ℂ) * T f x - T (Bn (ns k) f) x‖ₑ ^ p)
        atTop (𝓝 (‖(b x : ℂ) * T f x - T (hbf.toLp _) x‖ₑ ^ p)) := by
    filter_upwards [hTBn_ae] with x hx
    have h1 : Tendsto (fun k ↦ (bn (ns k) x : ℂ) * T f x) atTop (𝓝 ((b x : ℂ) * T f x)) :=
      tendsto_const_nhds.congr'
        ((hns.tendsto_atTop.eventually (hbn_ev x)).mono fun k hk ↦ by dsimp only; rw [hk])
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      (continuous_eNorm.tendsto _ |>.comp (h1.sub hx))
  have hmeas_lim : AEStronglyMeasurable (fun x ↦ (b x : ℂ) * T f x - T (hbf.toLp _) x) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hb.locallyIntegrable.aestronglyMeasurable |>.mul (Lp.aestronglyMeasurable (T f))).sub
      (Lp.aestronglyMeasurable _)
  have hmeas_k : ∀ k, AEStronglyMeasurable
      (fun x ↦ (bn (ns k) x : ℂ) * T f x - T (Bn (ns k) f) x) volume := fun k ↦
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hbn_m (ns k))).mul
      (Lp.aestronglyMeasurable (T f))).sub (Lp.aestronglyMeasurable _)
  have hstep : ∀ k, ∫⁻ x, ‖(bn (ns k) x : ℂ) * T f x - T (Bn (ns k) f) x‖ₑ ^ p ≤
      (((2 * C₀ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b volume *
        eLpNorm f (ENNReal.ofReal p) volume) ^ p := fun k ↦ by
    have hk : eLpNorm (fun x ↦ (bn (ns k) x : ℂ) * T f x - T (Bn (ns k) f) x)
          (ENNReal.ofReal p) volume ≤
        ((2 * C₀ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b volume *
          eLpNorm f (ENNReal.ofReal p) volume :=
      (hC₀ (hbn_m (ns k)) (Nat.cast_nonneg (ns k)) (hbn_bd (ns k)) f).trans <|
        (mul_le_mul_left (mul_le_mul_right
          (TauCeti.bmoSeminorm_max_min_le hb.locallyIntegrable.aestronglyMeasurable (ns k)) _) _)
          |>.trans_eq (by push_cast; ring)
    have hpow := ENNReal.rpow_le_rpow hk hp_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (hmeas_k k), ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hfinal : ∫⁻ x, ‖(b x : ℂ) * T f x - T (hbf.toLp _) x‖ₑ ^ p ≤
      (((2 * C₀ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b volume *
        eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
    rw [lintegral_congr_ae (hcomm_ae.mono fun x hx ↦ hx.liminf_eq.symm)]
    exact (lintegral_liminf_le' fun k ↦ (hmeas_k k).eNorm.pow_const p).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall hstep)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hmeas_lim, ENNReal.toReal_ofReal hp_pos.le]
  exact (ENNReal.rpow_le_rpow hfinal (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one])

/-- **Coifman–Rochberg–Weiss Commutator Theorem** (under standard Lean axioms): for every
`ℂ`-linear Calderón–Zygmund operator `T` on `L²(V; ℂ)` and every `1 < p < ∞`, there exists a
constant `C : ℝ≥0` such that for every `b ∈ BMO(V; ℂ)` and every `f ∈ L²(V; ℂ)` with
`b * f ∈ L²(V; ℂ)`,
`eLpNorm (fun x ↦ b x * T f x - T (hbf.toLp _) x) (ofReal p) volume ≤ C * ‖b‖_{BMO} * ‖f‖_p`. -/
theorem IsCalderonZygmundOperator.exists_commutator_eLpNorm_le [Nontrivial V]
    {T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)}
    {K : V → V → ℂ →L[ℝ] ℂ} (hT : IsCalderonZygmundOperator (T.restrictScalars ℝ) K)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ (f : Lp ℂ 2 (volume : Measure V)) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
        eLpNorm (fun x ↦ b x * T f x - T (hbf.toLp _) x) (ENNReal.ofReal p) volume ≤
          C * TauCeti.bmoSeminorm b volume * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C₁, hreal⟩ := commutator_eLpNorm_le_of_real hT hp
  refine ⟨2 * C₁, fun {b} hb f hbf ↦ ?_⟩
  have hcomp : ∀ (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      TauCeti.MemBMO (fun x ↦ L (b x)) volume ∧
      TauCeti.bmoSeminorm (fun x ↦ L (b x)) volume ≤ TauCeti.bmoSeminorm b volume ∧
      MemLp (fun x ↦ (L (b x) : ℂ) * f x) 2 volume := fun L hL ↦ by
    obtain ⟨hm, hle⟩ := memBMO_comp_clm hb L hL
    have hL_m : AEStronglyMeasurable (fun x ↦ (L (b x) : ℂ) * f x) volume :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hm.locallyIntegrable.aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)
    refine ⟨hm, hle, (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr <|
      (eLpNorm_mono hL_m fun x ↦ ?_).trans_lt hbf.eLpNorm_lt_top⟩
    rw [norm_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) (norm_nonneg _)
  obtain ⟨hbr_mem, hbr_bmo, hbrf⟩ := hcomp Complex.reCLM
    (Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by simpa using Complex.abs_re_le_norm z)
  obtain ⟨hbi_mem, hbi_bmo, hbif⟩ := hcomp Complex.imCLM
    (Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by simpa using Complex.abs_im_le_norm z)
  have hsplit_bf : hbf.toLp (fun x ↦ b x * f x) = hbrf.toLp _ + Complex.I • hbif.toLp _ :=
    Lp.ext <| by
      filter_upwards [hbf.coeFn_toLp, hbrf.coeFn_toLp, hbif.coeFn_toLp,
        Lp.coeFn_add (hbrf.toLp _) (Complex.I • hbif.toLp _),
        Lp.coeFn_smul Complex.I (hbif.toLp _)] with x h1 h2 h3 h4 h5
      rw [h1, h4, Pi.add_apply, h2, h5, Pi.smul_apply, smul_eq_mul, h3]
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      conv_lhs => rw [← Complex.re_add_im (b x)]
      ring
  have hsplit_ae : (fun x ↦ b x * T f x - T (hbf.toLp _) x) =ᵐ[volume]
      (fun x ↦ ((Complex.reCLM (b x) : ℝ) : ℂ) * T f x - T (hbrf.toLp _) x) +
        Complex.I • (fun x ↦ ((Complex.imCLM (b x) : ℝ) : ℂ) * T f x - T (hbif.toLp _) x) := by
    rw [hsplit_bf, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (T (hbrf.toLp _)) (Complex.I • T (hbif.toLp _)),
      Lp.coeFn_smul Complex.I (T (hbif.toLp _))] with x h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply] at h1 h2 ⊢
    rw [h1, h2]
    conv_lhs => rw [← Complex.re_add_im (b x)]
    ring
  set q := ENNReal.ofReal p
  have hp1_enn : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le
  calc eLpNorm (fun x ↦ b x * T f x - T (hbf.toLp _) x) q volume
      ≤ eLpNorm (fun x ↦ ((Complex.reCLM (b x) : ℝ) : ℂ) * T f x - T (hbrf.toLp _) x) q volume +
          eLpNorm (Complex.I •
            fun x ↦ ((Complex.imCLM (b x) : ℝ) : ℂ) * T f x - T (hbif.toLp _) x) q volume :=
        (eLpNorm_congr_ae hsplit_ae).trans_le (eLpNorm_add_le hp1_enn)
    _ ≤ (C₁ : ℝ≥0∞) * TauCeti.bmoSeminorm (fun x ↦ Complex.reCLM (b x)) volume *
          eLpNorm f q volume + (C₁ : ℝ≥0∞) *
            TauCeti.bmoSeminorm (fun x ↦ Complex.imCLM (b x)) volume * eLpNorm f q volume := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
        exact add_le_add (hreal hbr_mem f hbrf) (hreal hbi_mem f hbif)
    _ ≤ (C₁ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume * eLpNorm f q volume +
          (C₁ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume * eLpNorm f q volume :=
        add_le_add (by gcongr) (by gcongr)
    _ = ((2 * C₁ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b volume * eLpNorm f q volume := by
        push_cast; ring

/-- **Coifman–Rochberg–Weiss Commutator Bound for the Hilbert Transform**: for `1 < p < ∞`,
there exists `C : ℝ≥0` such that `[b, H]` is bounded on `L^p(ℝ)` with constant `C * ‖b‖_{BMO}`. -/
theorem hilbertTransform_commutator_eLpNorm_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {b : ℝ → ℂ}, TauCeti.MemBMO b volume →
      ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
        eLpNorm (fun x ↦ b x * hilbertTransform f x - hilbertTransform (hbf.toLp _) x)
            (ENNReal.ofReal p) volume ≤
          C * TauCeti.bmoSeminorm b volume * eLpNorm f (ENNReal.ofReal p) volume :=
  isCalderonZygmundOperator_hilbertTransform.exists_commutator_eLpNorm_le hp

end CommutatorForward

end MeasureTheory

end
