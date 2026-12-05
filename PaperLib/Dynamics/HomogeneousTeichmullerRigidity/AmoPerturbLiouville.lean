module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoLowerChambers
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvalancheScaleJump
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoPeriodicSpectrum
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AmoSpectralContinuity
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AnalyticCocycleLdt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Perturbation Bounds, Avalanche Jumps, and Liouville Contradiction for Almost Mathieu Cocycles

Provides the shifted Almost Mathieu cocycle `amoShifted`, finite-scale Lyapunov perturbation
bounds (`abs_qpLogNormAvg_sub_le`), Dirichlet approximation helpers, the single-scale Avalanche
scale-jumping wrapper (`amo_avalanche_jump`), the Non-Liouville three-term error estimate
(`amo_nonliouville_error_bound`), and the Liouville-frequency contradiction
(`amo_lyapunov_liouville_contradiction`).
-/

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory Set Topology PaperLib.Dynamics

namespace Dynamics

public section

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ

/-! ### 1. Dirichlet Approximation and Elementary Decay Bounds -/

lemma exists_pos_dist_le_den {α : ℝ} (hα : Irrational α) (D : ℕ) :
    ∃ c > 0, ∀ (p : ℤ) (q : ℕ), 1 ≤ q → q ≤ D → c ≤ |α - (p : ℝ) / (q : ℝ)| := by
  by_cases hD : D = 0
  · subst hD; exact ⟨1, one_pos, fun _ _ hq hq0 ↦ by omega⟩
  have hne : (Finset.Icc 1 D).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let d : ℕ → ℝ := fun q ↦ min (Int.fract ((q : ℝ) * α)) (1 - Int.fract ((q : ℝ) * α))
  have hd_pos : ∀ q ∈ Finset.Icc 1 D, 0 < d q := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hlt1 : Int.fract ((q : ℝ) * α) < 1 := Int.fract_lt_one _
    have hpos0 : 0 < Int.fract ((q : ℝ) * α) := by
      rcases eq_or_lt_of_le (Int.fract_nonneg ((q : ℝ) * α)) with h0 | hpos
      · exfalso
        have hfl : (q : ℝ) * α = (⌊(q : ℝ) * α⌋ : ℝ) := by
          linarith [Int.floor_add_fract ((q : ℝ) * α)]
        have hrat : α = ((⌊(q : ℝ) * α⌋ : ℚ) / (q : ℚ) : ℚ) := by
          push_cast; rw [eq_div_iff hq_pos.ne', mul_comm]; exact hfl
        exact hα ⟨(⌊(q : ℝ) * α⌋ : ℚ) / (q : ℚ), hrat.symm⟩
      · exact hpos
    exact lt_min hpos0 (by linarith)
  set m : ℝ := (Finset.Icc 1 D).inf' hne d
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr hd_pos
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  refine ⟨m / (D : ℝ), by positivity, fun p q hq1 hqD ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq_mem : q ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hq1, hqD⟩
  have hm_le : m ≤ d q := Finset.inf'_le d hq_mem
  have hd_le : d q ≤ |(q : ℝ) * α - (p : ℝ)| := by
    dsimp only [d]
    have hfl := Int.floor_add_fract ((q : ℝ) * α)
    by_cases hp : p ≤ ⌊(q : ℝ) * α⌋
    · have hp_r : (p : ℝ) ≤ (⌊(q : ℝ) * α⌋ : ℝ) := by exact_mod_cast hp
      have hge : Int.fract ((q : ℝ) * α) ≤ (q : ℝ) * α - (p : ℝ) := by linarith
      exact (min_le_left _ _).trans (hge.trans (le_abs_self _))
    · have hp_r : (⌊(q : ℝ) * α⌋ : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast (by omega : ⌊(q : ℝ) * α⌋ + 1 ≤ p)
      have hge : 1 - Int.fract ((q : ℝ) * α) ≤ (p : ℝ) - (q : ℝ) * α := by linarith
      exact (min_le_right _ _).trans (hge.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  have hmul : (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (p : ℝ)| := by
    calc (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|
        = |(q : ℝ)| * |α - (p : ℝ) / (q : ℝ)| := by rw [abs_of_pos hq_pos]
      _ = |(q : ℝ) * (α - (p : ℝ) / (q : ℝ))| := (abs_mul _ _).symm
      _ = |(q : ℝ) * α - (p : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne']
  have hq_le_D : (q : ℝ) ≤ (D : ℝ) := by exact_mod_cast hqD
  calc m / (D : ℝ) ≤ m / (q : ℝ) := div_le_div_of_nonneg_left hm_pos.le hq_pos hq_le_D
    _ ≤ |(q : ℝ) * α - (p : ℝ)| / (q : ℝ) :=
        div_le_div_of_nonneg_right (hm_le.trans hd_le) hq_pos.le
    _ = |α - (p : ℝ) / (q : ℝ)| := by rw [← hmul, mul_div_cancel_left₀ _ hq_pos.ne']

lemma exists_dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime p.natAbs q ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (q : ℝ)) := by
  obtain ⟨r, hr_le, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α (by omega : 0 < Q)
  refine ⟨r.num, r.den, r.pos, hr_den, r.reduced, ?_⟩
  simpa [Rat.cast_def] using hr_le

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  linarith

lemma exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])

private lemma mul_exp_neg_le {c x : ℝ} (hc : 0 < c) :
    x * Real.exp (-c * x) ≤ 1 / c := by
  have h1 : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * x)).le
  rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero] at hmul
  rw [le_div_iff₀ hc]; linarith

private lemma abs_log_sub_log_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have hstep : ∀ u v : ℝ, 1 ≤ v → v ≤ u → Real.log u - Real.log v ≤ u - v := by
    intro u v hv hvu
    have hv_pos : 0 < v := by linarith
    have hu_pos : 0 < u := by linarith
    rw [← Real.log_div hu_pos.ne' hv_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    have h2 : u / v - 1 = (u - v) / v := by field_simp [hv_pos.ne']
    have h3 : (u - v) / v ≤ u - v := div_le_self (by linarith) hv
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hstep b a ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep a b hb hba

/-! ### 2. Shifted Almost Mathieu Cocycle: Analyticity, Uniform Bounds, and Perturbation -/

/-- Complexified Almost Mathieu cocycle shifted in imaginary direction by `ε`. -/
noncomputable def amoShifted (lam E' ε : ℝ) (z : ℂ) : SL2ℂ :=
  almostMathieuCocycle lam (E' : ℂ) (z + (ε : ℂ) * Complex.I)

lemma amoShifted_ofReal (lam E' ε x : ℝ) :
    amoShifted lam E' ε (x : ℂ) =
      TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E' : ℂ)) ε x := by
  rw [TransferCocycle.complexifiedSlice_apply]; rfl

private lemma isAnalyticCocycle_amoShifted (lam E' ε : ℝ) :
    TransferCocycle.IsAnalyticCocycle 1 (amoShifted lam E' ε) := by
  have hδ : (0 : ℝ) < |ε| + 2 := by positivity
  have hv := isAnalyticPotential_almostMathieuPotentialFun hδ lam
  have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (E' : ℂ)
  have hmaps : MapsTo (fun z : ℂ ↦ z + (ε : ℂ) * Complex.I)
      (TransferCocycle.horizontalStrip 1) (TransferCocycle.horizontalStrip (|ε| + 2)) := by
    intro z hz
    rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
    have him : (z + (ε : ℂ) * Complex.I).im = z.im + ε := by simp
    rw [him]
    exact (abs_add_le z.im ε).trans_lt (by linarith)
  refine ⟨one_pos, ?_, fun z hz ↦ ?_⟩
  · have hrew : (fun z : ℂ ↦ (amoShifted lam E' ε z : Mat2ℂ)) =
        (fun w : ℂ ↦ (qpSchrodingerCocycle (E' : ℂ) (almostMathieuPotentialFun lam) w : Mat2ℂ)) ∘
          (fun z : ℂ ↦ z + (ε : ℂ) * Complex.I) := by
      ext z i j; simp [amoShifted, almostMathieuCocycle_def]
    rw [hrew]
    exact hA.2.1.comp (differentiableOn_id.add (differentiableOn_const _)) hmaps
  · dsimp only [amoShifted]
    rw [almostMathieuCocycle_def,
      show z + 1 + (ε : ℂ) * Complex.I = (z + (ε : ℂ) * Complex.I) + 1 by ring]
    exact hA.2.2 _ (hmaps hz)

lemma continuous_amoShifted_real (lam E' ε : ℝ) :
    Continuous (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) := by
  have heq : (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) =
      TransferCocycle.complexifiedSlice (amoShifted lam E' ε) 0 := by
    ext x; rw [TransferCocycle.complexifiedSlice_zero_apply]
  rw [heq]
  exact (isAnalyticCocycle_amoShifted lam E' ε).continuous_complexifiedSlice
    (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)

lemma periodic_amoShifted_real (lam E' ε : ℝ) :
    Function.Periodic (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) 1 := fun x ↦ by
  have h := (isAnalyticCocycle_amoShifted lam E' ε).2.2 (x : ℂ)
    (by rw [TransferCocycle.mem_horizontalStrip]; simp)
  simpa [Complex.ofReal_add, Complex.ofReal_one] using h

lemma log_norm_amoShifted_le {lam E E' ε : ℝ} (hlam : 0 < lam) (hEE' : |E' - E| ≤ 1)
    {z : ℂ} (hz : |z.im| ≤ (7 / 8 : ℝ)) :
    Real.log ‖(amoShifted lam E' ε z : Mat2ℂ)‖ ≤
      Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1 := by
  have hpos : 0 < ‖(amoShifted lam E' ε z : Mat2ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  have hle := l2_opNorm_almostMathieuCocycle_le hlam.le (E' : ℂ) (z + (ε : ℂ) * Complex.I)
  have hE'_abs : ‖(E' : ℂ)‖ ≤ |E| + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := (abs_le.mp hEE')
    rcases le_total 0 E' with h0 | h0 <;> rcases le_total 0 E with h1 | h1 <;>
      simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
  have him : |(z + (ε : ℂ) * Complex.I).im| ≤ |ε| + 1 := by
    have : (z + (ε : ℂ) * Complex.I).im = z.im + ε := by simp
    rw [this]; exact (abs_add_le z.im ε).trans (by linarith)
  have hexp : Real.exp (2 * Real.pi * |(z + (ε : ℂ) * Complex.I).im|) ≤
      Real.exp (2 * Real.pi * (|ε| + 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hnorm_le : ‖(amoShifted lam E' ε z : Mat2ℂ)‖ ≤
      |E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1)) := by
    have h2 : 2 * lam * Real.exp (2 * Real.pi * |(z + (ε : ℂ) * Complex.I).im|) ≤
        2 * lam * Real.exp (2 * Real.pi * (|ε| + 1)) := by nlinarith
    change ‖(almostMathieuCocycle lam (E' : ℂ) (z + (ε : ℂ) * Complex.I) : Mat2ℂ)‖ ≤ _
    linarith
  have hlog_le := Real.log_le_log hpos hnorm_le
  linarith

private lemma norm_sin_two_pi_le (z : ℂ) :
    ‖Complex.sin (2 * Real.pi * z)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
  have him1 : (2 * Real.pi * z * Complex.I).re = -(2 * Real.pi * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have him2 : (-(2 * Real.pi * z) * Complex.I).re = 2 * Real.pi * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have h1 : ‖Complex.exp (2 * Real.pi * z * Complex.I)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
    rw [Complex.norm_exp, him1]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, neg_le_abs z.im])
  have h2 : ‖Complex.exp (-(2 * Real.pi * z) * Complex.I)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
    rw [Complex.norm_exp, him2]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, le_abs_self z.im])
  calc ‖Complex.sin (2 * Real.pi * z)‖
      = ‖(Complex.exp (-(2 * Real.pi * z) * Complex.I) -
          Complex.exp (2 * Real.pi * z * Complex.I)) * Complex.I / 2‖ := by
        rw [Complex.sin]
    _ = ‖Complex.exp (-(2 * Real.pi * z) * Complex.I) -
          Complex.exp (2 * Real.pi * z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-(2 * Real.pi * z) * Complex.I)‖ +
          ‖Complex.exp (2 * Real.pi * z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ Real.exp (2 * Real.pi * |z.im|) := by linarith

lemma norm_amoShifted_sub_le {lam : ℝ} (hlam : 0 < lam) (E₁ E₂ ε x₁ x₂ : ℝ) :
    ‖(amoShifted lam E₁ ε (x₁ : ℂ) : Mat2ℂ) - (amoShifted lam E₂ ε (x₂ : ℂ) : Mat2ℂ)‖ ≤
      |E₁ - E₂| + 4 * Real.pi * lam * Real.exp (2 * Real.pi * |ε|) * |x₁ - x₂| := by
  refine (l2_opNorm_le_sum_entries _).trans ?_
  simp only [Fin.sum_univ_two, Matrix.sub_apply, amoShifted, almostMathieuCocycle_def,
    coe_qpSchrodingerCocycle, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, almostMathieuPotentialFun_apply, sub_self, norm_zero, add_zero]
  have hcos_lip : ‖Complex.cos (2 * Real.pi * ((x₁ : ℂ) + (ε : ℂ) * Complex.I)) -
      Complex.cos (2 * Real.pi * ((x₂ : ℂ) + (ε : ℂ) * Complex.I))‖ ≤
      2 * Real.pi * Real.exp (2 * Real.pi * |ε|) * |x₁ - x₂| := by
    let g : ℝ → ℂ := fun t ↦ Complex.cos (2 * Real.pi * ((t : ℂ) + (ε : ℂ) * Complex.I))
    have hderiv : ∀ t : ℝ, HasDerivAt g
        (-Complex.sin (2 * Real.pi * ((t : ℂ) + (ε : ℂ) * Complex.I)) * (2 * Real.pi : ℂ)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi : ℂ) * ((s : ℂ) + (ε : ℂ) * Complex.I))
          (2 * Real.pi : ℂ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.add_const ((ε : ℂ) * Complex.I)).const_mul (2 * Real.pi : ℂ)
        simpa [mul_one] using h2
      have hcos := (Complex.hasDerivAt_cos (2 * Real.pi * ((t : ℂ) + (ε : ℂ) * Complex.I))).comp
        t hlin
      exact hcos
    have hbd : ∀ t ∈ (Set.univ : Set ℝ),
        ‖-Complex.sin (2 * Real.pi * ((t : ℂ) + (ε : ℂ) * Complex.I)) * (2 * Real.pi : ℂ)‖ ≤
          2 * Real.pi * Real.exp (2 * Real.pi * |ε|) := by
      intro t _
      rw [norm_mul, norm_neg, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have him : ((t : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
      have hsin := norm_sin_two_pi_le ((t : ℂ) + (ε : ℂ) * Complex.I)
      rw [him] at hsin
      push_cast
      nlinarith [Real.pi_pos]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbd (mem_univ x₂) (mem_univ x₁)
    simpa [g, Real.norm_eq_abs] using hmvt
  have hrew : ((E₁ : ℂ) -
        (2 * lam : ℂ) * Complex.cos (2 * Real.pi * ((x₁ : ℂ) + (ε : ℂ) * Complex.I))) -
      ((E₂ : ℂ) -
        (2 * lam : ℂ) * Complex.cos (2 * Real.pi * ((x₂ : ℂ) + (ε : ℂ) * Complex.I))) =
      (((E₁ - E₂ : ℝ) : ℂ)) - (2 * lam : ℂ) *
        (Complex.cos (2 * Real.pi * ((x₁ : ℂ) + (ε : ℂ) * Complex.I)) -
          Complex.cos (2 * Real.pi * ((x₂ : ℂ) + (ε : ℂ) * Complex.I))) := by push_cast; ring
  rw [hrew]
  calc ‖(((E₁ - E₂ : ℝ) : ℂ)) - (2 * lam : ℂ) *
          (Complex.cos (2 * Real.pi * ((x₁ : ℂ) + (ε : ℂ) * Complex.I)) -
            Complex.cos (2 * Real.pi * ((x₂ : ℂ) + (ε : ℂ) * Complex.I)))‖
      ≤ ‖(((E₁ - E₂ : ℝ) : ℂ))‖ + ‖(2 * lam : ℂ) *
          (Complex.cos (2 * Real.pi * ((x₁ : ℂ) + (ε : ℂ) * Complex.I)) -
            Complex.cos (2 * Real.pi * ((x₂ : ℂ) + (ε : ℂ) * Complex.I)))‖ := norm_sub_le _ _
    _ = |E₁ - E₂| + 2 * lam * ‖Complex.cos (2 * Real.pi * ((x₁ : ℂ) + (ε : ℂ) * Complex.I)) -
          Complex.cos (2 * Real.pi * ((x₂ : ℂ) + (ε : ℂ) * Complex.I))‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
          show (2 * lam : ℂ) = ((2 * lam : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
    _ ≤ |E₁ - E₂| + 2 * lam * (2 * Real.pi * Real.exp (2 * Real.pi * |ε|) * |x₁ - x₂|) := by
        gcongr
    _ = |E₁ - E₂| + 4 * Real.pi * lam * Real.exp (2 * Real.pi * |ε|) * |x₁ - x₂| := by ring

lemma abs_qpLogNormAvg_sub_le {α₁ α₂ M ΔE L_A : ℝ} {A₁ A₂ : ℝ → SL2ℂ}
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hM : 0 ≤ M) (hΔE : 0 ≤ ΔE) (hLA : 0 ≤ L_A)
    (hbd₁ : ∀ x, Real.log ‖(A₁ x : Mat2ℂ)‖ ≤ M)
    (hbd₂ : ∀ x, Real.log ‖(A₂ x : Mat2ℂ)‖ ≤ M)
    (hlip : ∀ x₁ x₂, ‖(A₁ x₁ : Mat2ℂ) - (A₂ x₂ : Mat2ℂ)‖ ≤ ΔE + L_A * |x₁ - x₂|)
    {N : ℕ} (hN : 1 ≤ N) :
    |qpLogNormAvg α₁ A₁ N - qpLogNormAvg α₂ A₂ N| ≤
      Real.exp ((N : ℝ) * M) * (ΔE + L_A * (N : ℝ) * |α₁ - α₂|) := by
  have hnorm_bd : ∀ (α : ℝ) (A : ℝ → SL2ℂ), (∀ x, Real.log ‖(A x : Mat2ℂ)‖ ≤ M) →
      ∀ (k : ℕ) (x : ℝ), ‖(TransferCocycle.qpIterate α A (k : ℤ) x : Mat2ℂ)‖ ≤
        Real.exp ((k : ℝ) * M) := fun α A hbd k x ↦ by
    have hpos : 0 < ‖(TransferCocycle.qpIterate α A (k : ℤ) x : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    rw [← Real.log_le_iff_le_exp hpos]
    exact log_norm_qpIterate_le_mul α hbd k x
  have hmat_diff : ∀ (k : ℕ) (x : ℝ),
      ‖(TransferCocycle.qpIterate α₁ A₁ (k : ℤ) x : Mat2ℂ) -
        (TransferCocycle.qpIterate α₂ A₂ (k : ℤ) x : Mat2ℂ)‖ ≤
        (k : ℝ) * Real.exp ((k : ℝ) * M) * (ΔE + L_A * (k : ℝ) * |α₁ - α₂|) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp [TransferCocycle.qpIterate_zero]
    | succ k ih =>
      intro x
      have hcoc1 := TransferCocycle.qpIterate_add α₁ A₁ 1 (k : ℤ) x
      have hcoc2 := TransferCocycle.qpIterate_add α₂ A₂ 1 (k : ℤ) x
      rw [show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hcoc1 hcoc2
      rw [hcoc1, hcoc2, TransferCocycle.qpIterate_one, TransferCocycle.qpIterate_one,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      set X₁ : Mat2ℂ := (A₁ (x + (k : ℤ) * α₁) : Mat2ℂ)
      set X₂ : Mat2ℂ := (A₂ (x + (k : ℤ) * α₂) : Mat2ℂ)
      set Y₁ : Mat2ℂ := (TransferCocycle.qpIterate α₁ A₁ (k : ℤ) x : Mat2ℂ)
      set Y₂ : Mat2ℂ := (TransferCocycle.qpIterate α₂ A₂ (k : ℤ) x : Mat2ℂ)
      have htel : X₁ * Y₁ - X₂ * Y₂ = (X₁ - X₂) * Y₁ + X₂ * (Y₁ - Y₂) := by
        rw [sub_mul, mul_sub]; abel
      rw [htel]
      have hX2 : ‖X₂‖ ≤ Real.exp M := by
        have hpos : 0 < ‖X₂‖ :=
          lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
        rw [← Real.log_le_iff_le_exp hpos]; exact hbd₂ _
      have hY1 : ‖Y₁‖ ≤ Real.exp ((k : ℝ) * M) := hnorm_bd α₁ A₁ hbd₁ k x
      have hdiffX : ‖X₁ - X₂‖ ≤ ΔE + L_A * (k : ℝ) * |α₁ - α₂| := by
        have hsub : (x + (k : ℤ) * α₁) - (x + (k : ℤ) * α₂) = (k : ℝ) * (α₁ - α₂) := by
          push_cast; ring
        have h := hlip (x + (k : ℤ) * α₁) (x + (k : ℤ) * α₂)
        rw [hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at h
        linarith
      have hexp_le : Real.exp ((k : ℝ) * M) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * M) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      have hexp_mul : Real.exp M * Real.exp ((k : ℝ) * M) = Real.exp (((k + 1 : ℕ) : ℝ) * M) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hterm1 : ‖(X₁ - X₂) * Y₁‖ ≤
          Real.exp (((k + 1 : ℕ) : ℝ) * M) * (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) := by
        have h1 : ‖(X₁ - X₂) * Y₁‖ ≤ ‖X₁ - X₂‖ * ‖Y₁‖ := Matrix.l2_opNorm_mul _ _
        have h2 : ‖X₁ - X₂‖ * ‖Y₁‖ ≤
            (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) * Real.exp (((k + 1 : ℕ) : ℝ) * M) :=
          mul_le_mul (hdiffX.trans (by push_cast; nlinarith [abs_nonneg (α₁ - α₂)]))
            (hY1.trans hexp_le) (norm_nonneg _) (by positivity)
        linarith
      have hterm2 : ‖X₂ * (Y₁ - Y₂)‖ ≤
          (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * M) *
            (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) := by
        have h1 : ‖X₂ * (Y₁ - Y₂)‖ ≤ ‖X₂‖ * ‖Y₁ - Y₂‖ := Matrix.l2_opNorm_mul _ _
        have h2 : ‖X₂‖ * ‖Y₁ - Y₂‖ ≤
            Real.exp M * ((k : ℝ) * Real.exp ((k : ℝ) * M) *
              (ΔE + L_A * (k : ℝ) * |α₁ - α₂|)) :=
          mul_le_mul hX2 (ih x) (norm_nonneg _) (Real.exp_pos _).le
        have h3 : Real.exp M * ((k : ℝ) * Real.exp ((k : ℝ) * M) *
            (ΔE + L_A * (k : ℝ) * |α₁ - α₂|)) =
            (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * M) *
              (ΔE + L_A * (k : ℝ) * |α₁ - α₂|) := by
          rw [← hexp_mul]; ring
        have h4 : (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * M) * (ΔE + L_A * (k : ℝ) * |α₁ - α₂|) ≤
            (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * M) *
              (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) :=
          mul_le_mul_of_nonneg_left (by push_cast; nlinarith [abs_nonneg (α₁ - α₂)]) (by positivity)
        linarith
      have hsum : ((k + 1 : ℕ) : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * M) *
          (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) =
          Real.exp (((k + 1 : ℕ) : ℝ) * M) * (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) +
          (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * M) *
            (ΔE + L_A * ((k + 1 : ℕ) : ℝ) * |α₁ - α₂|) := by push_cast; ring
      exact (norm_add_le _ _).trans (by linarith)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [qpLogNormAvg_def, qpLogNormAvg_def, ← sub_div, abs_div, abs_of_pos hN_pos,
    div_le_iff₀ hN_pos]
  have hc1 := TransferCocycle.continuous_log_norm_qpIterate α₁ hA₁ N
  have hc2 := TransferCocycle.continuous_log_norm_qpIterate α₂ hA₂ N
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc ∫ x in (0 : ℝ)..1,
        |Real.log ‖(TransferCocycle.qpIterate α₁ A₁ (N : ℤ) x : Mat2ℂ)‖ -
          Real.log ‖(TransferCocycle.qpIterate α₂ A₂ (N : ℤ) x : Mat2ℂ)‖|
      ≤ ∫ _x in (0 : ℝ)..1,
          (N : ℝ) * Real.exp ((N : ℝ) * M) * (ΔE + L_A * (N : ℝ) * |α₁ - α₂|) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hc1.sub hc2).abs.intervalIntegrable 0 1)
          intervalIntegrable_const fun x _ ↦ ?_
        calc |Real.log ‖(TransferCocycle.qpIterate α₁ A₁ (N : ℤ) x : Mat2ℂ)‖ -
                Real.log ‖(TransferCocycle.qpIterate α₂ A₂ (N : ℤ) x : Mat2ℂ)‖|
            ≤ |‖(TransferCocycle.qpIterate α₁ A₁ (N : ℤ) x : Mat2ℂ)‖ -
                ‖(TransferCocycle.qpIterate α₂ A₂ (N : ℤ) x : Mat2ℂ)‖| :=
              abs_log_sub_log_le (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
                (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
          _ ≤ ‖(TransferCocycle.qpIterate α₁ A₁ (N : ℤ) x : Mat2ℂ) -
                (TransferCocycle.qpIterate α₂ A₂ (N : ℤ) x : Mat2ℂ)‖ :=
              abs_norm_sub_norm_le _ _
          _ ≤ (N : ℝ) * Real.exp ((N : ℝ) * M) * (ΔE + L_A * (N : ℝ) * |α₁ - α₂|) :=
              hmat_diff N x
    _ = Real.exp ((N : ℝ) * M) * (ΔE + L_A * (N : ℝ) * |α₁ - α₂|) * (N : ℝ) := by
        simp; ring

/-! ### 3. LDT-to-Avalanche Bridge and Liouville / Non-Liouville Reductions -/

private lemma analytic_cocycle_ldt_avalanche {M β ε : ℝ} {A : ℂ → SL2ℂ}
    (hA : TransferCocycle.IsAnalyticCocycle 1 A) (hM : 0 < M)
    (hbound : ∀ z : ℂ, |z.im| ≤ (7 / 8 : ℝ) → Real.log ‖(A z : Mat2ℂ)‖ ≤ M)
    {a₀ : ℤ} {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N)
    (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2))
    (hε : 0 < ε)
    (hshift : 2 * (b : ℝ) * M / (N : ℝ) ≤ ε / 2)
    (hscale : 2560 * M * Real.log ((b : ℝ) + 1) / (b : ℝ) + 136 * M / (b : ℝ) ≤ ε / 4) :
    volume (Ioc (0 : ℝ) 1 ∩ {x : ℝ |
      |Real.log ‖(TransferCocycle.qpIterate β (fun t : ℝ ↦ A (t : ℂ)) (N : ℤ) x : Mat2ℂ)‖ /
          (N : ℝ) -
        qpLogNormAvg β (fun t : ℝ ↦ A (t : ℂ)) N| > ε}) ≤
      ENNReal.ofReal (10 * (b : ℝ) * Real.exp (-((b : ℝ) * ε / (16384 * M)))) := by
  have hbd' : ∀ z : ℂ, |z.im| ≤ (7 / 8 : ℝ) * 1 → Real.log ‖(A z : Mat2ℂ)‖ ≤ M := fun z hz ↦
    hbound z (by linarith)
  have hsc' : 2560 * M * Real.log ((b : ℝ) + 1) / ((1 : ℝ) * (b : ℝ)) +
      (8 + 128 / (1 : ℝ)) * M / ((1 : ℝ) ^ 2 * (b : ℝ)) ≤ ε / 4 := by
    have heq : 2560 * M * Real.log ((b : ℝ) + 1) / ((1 : ℝ) * (b : ℝ)) +
        (8 + 128 / (1 : ℝ)) * M / ((1 : ℝ) ^ 2 * (b : ℝ)) =
        2560 * M * Real.log ((b : ℝ) + 1) / (b : ℝ) + 136 * M / (b : ℝ) := by ring
    linarith
  have hldt := analytic_cocycle_ldt hA hM hbd' hb hN hcop happrox hε hshift hsc'
  have hset : Ioc (0 : ℝ) 1 ∩ {x : ℝ |
      |Real.log ‖(TransferCocycle.qpIterate β (fun t : ℝ ↦ A (t : ℂ)) (N : ℤ) x : Mat2ℂ)‖ /
          (N : ℝ) -
        qpLogNormAvg β (fun t : ℝ ↦ A (t : ℂ)) N| > ε} =
      {x ∈ Ioc (0 : ℝ) 1 |
      |(1 / (N : ℝ)) *
          Real.log ‖(TransferCocycle.qpIterate β (fun x : ℝ ↦ A (x : ℂ)) (N : ℤ) x : Mat2ℂ)‖ -
        qpLogNormAvg β (fun x : ℝ ↦ A (x : ℂ)) N| > ε} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, one_div_mul_eq_div]
  rw [hset]
  simpa only [one_mul] using hldt

private lemma hscale_of_ge_sqrt {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {b : ℕ} (hb : 2 ≤ b) (hb_ge : (41504 * M / ε) ^ 2 ≤ (b : ℝ)) :
    2560 * M * Real.log ((b : ℝ) + 1) / (b : ℝ) + 136 * M / (b : ℝ) ≤ ε / 4 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hsq_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
  have hsq_ge1 : 1 ≤ Real.sqrt (b : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb1
  have hlog : Real.log ((b : ℝ) + 1) ≤ 4 * Real.sqrt (b : ℝ) := by
    have h1 := log_le_two_mul_sqrt (by positivity : (0 : ℝ) < (b : ℝ) + 1)
    have h2 : Real.sqrt ((b : ℝ) + 1) ≤ 2 * Real.sqrt (b : ℝ) := by
      have : (b : ℝ) + 1 ≤ 4 * (b : ℝ) := by linarith
      calc Real.sqrt ((b : ℝ) + 1) ≤ Real.sqrt (4 * (b : ℝ)) := Real.sqrt_le_sqrt this
        _ = 2 * Real.sqrt (b : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    linarith
  have hsq_ge : 41504 * M / ε ≤ Real.sqrt (b : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hb_ge
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsq_b : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
  have hinv_b : (1 : ℝ) / (b : ℝ) ≤ 1 / Real.sqrt (b : ℝ) :=
    one_div_le_one_div_of_le hsq_pos (by nlinarith)
  have hterm1 : 2560 * M * Real.log ((b : ℝ) + 1) / (b : ℝ) ≤ 10240 * M / Real.sqrt (b : ℝ) := by
    have hnum : 2560 * M * Real.log ((b : ℝ) + 1) ≤ 10240 * M * Real.sqrt (b : ℝ) := by nlinarith
    calc 2560 * M * Real.log ((b : ℝ) + 1) / (b : ℝ)
        ≤ 10240 * M * Real.sqrt (b : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hnum hb_pos.le
      _ = 10240 * M / Real.sqrt (b : ℝ) := by
          field_simp [hb_pos.ne', hsq_pos.ne']; nlinarith [hsq_b]
  have hterm2 : 136 * M / (b : ℝ) ≤ 136 * M / Real.sqrt (b : ℝ) := by
    calc 136 * M / (b : ℝ) = 136 * M * (1 / (b : ℝ)) := by ring
      _ ≤ 136 * M * (1 / Real.sqrt (b : ℝ)) := mul_le_mul_of_nonneg_left hinv_b (by positivity)
      _ = 136 * M / Real.sqrt (b : ℝ) := by ring
  have hsum : 10376 * M / Real.sqrt (b : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hsq_pos]
    have := mul_le_mul_of_nonneg_left hsq_ge hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this
    linarith
  have hadd : 10240 * M / Real.sqrt (b : ℝ) + 136 * M / Real.sqrt (b : ℝ) =
      10376 * M / Real.sqrt (b : ℝ) := by ring
  linarith

lemma sq_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x ^ 2 * Real.exp (-c * x) ≤ 27 / (c ^ 3 * x) := by
  have ht : 0 < (c / 3) * x := by positivity
  have h1 : (c / 3) * x ≤ Real.exp ((c / 3) * x) := by
    linarith [Real.add_one_le_exp ((c / 3) * x)]
  have h3 : ((c / 3) * x) ^ 3 ≤ Real.exp (c * x) := by
    calc ((c / 3) * x) ^ 3 ≤ (Real.exp ((c / 3) * x)) ^ 3 :=
          pow_le_pow_left₀ ht.le h1 3
      _ = Real.exp (3 * ((c / 3) * x)) := (Real.exp_nat_mul _ 3).symm
      _ = Real.exp (c * x) := by congr 1; ring
  have hexp_pos : 0 < Real.exp (c * x) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity : 0 < c ^ 3 * x)]
  have hmul : x ^ 2 * (Real.exp (c * x))⁻¹ * (c ^ 3 * x) =
      27 * (((c / 3) * x) ^ 3 * (Real.exp (c * x))⁻¹) := by ring
  rw [hmul]
  have hle1 : ((c / 3) * x) ^ 3 * (Real.exp (c * x))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hexp_pos]; exact h3
  linarith

lemma floor_mul_ge_mul_floor {c : ℝ} (hc : 0 ≤ c) (m N : ℕ) :
    m * Nat.floor (c * (N : ℝ)) ≤ Nat.floor (c * ((m * N : ℕ) : ℝ)) := by
  refine Nat.le_floor ?_
  have hfl : (Nat.floor (c * (N : ℝ)) : ℝ) ≤ c * (N : ℝ) :=
    Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg N))
  push_cast
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma liouville_pert_scale {α β lam E E' ε M γ C_E L_A : ℝ}
    (hlam : 0 < lam) (hM_ge1 : 1 ≤ M) (hM_pos : 0 < M)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hγ_pos : 0 < γ) (hCE_pos : 0 < C_E) (hLA_pos : 0 < L_A)
    (hLA_eq : L_A = 4 * Real.pi * lam * Real.exp (2 * Real.pi * |ε|))
    {q s : ℕ} (hq_pos : 0 < q) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hβα : |β - α| ≤ Real.exp (-(16 * M * (q : ℝ))))
    (hE'_le_exp : |E' - E| ≤ C_E * Real.exp (-(8 * M * (q : ℝ))))
    (hE'_le1 : |E' - E| ≤ 1)
    (hq_pert : 100 * (C_E + 2 * L_A) / γ ≤ (q : ℝ)) :
    |qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (s * q) -
      qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) (s * q)| ≤ γ / 100 := by
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hCL_pos : 0 < C_E + 2 * L_A := by linarith
  have hbd_A : ∀ x : ℝ, Real.log ‖(amoShifted lam E ε (x : ℂ) : Mat2ℂ)‖ ≤ M := fun x ↦ by
    rw [hM_eq]; exact log_norm_amoShifted_le hlam (by simp) (by simp; norm_num)
  have hbd_A' : ∀ x : ℝ, Real.log ‖(amoShifted lam E' ε (x : ℂ) : Mat2ℂ)‖ ≤ M := fun x ↦ by
    rw [hM_eq]; exact log_norm_amoShifted_le hlam hE'_le1 (by simp; norm_num)
  have hlip : ∀ x₁ x₂ : ℝ,
      ‖(amoShifted lam E' ε (x₁ : ℂ) : Mat2ℂ) - (amoShifted lam E ε (x₂ : ℂ) : Mat2ℂ)‖ ≤
        |E' - E| + L_A * |x₁ - x₂| := fun x₁ x₂ ↦ by
    rw [hLA_eq]; exact norm_amoShifted_sub_le hlam E' E ε x₁ x₂
  have hsq_ge1 : 1 ≤ s * q := Nat.mul_pos hs1 hq_pos
  have hdiff := abs_qpLogNormAvg_sub_le (α₁ := β) (α₂ := α)
    (continuous_amoShifted_real lam E' ε) (continuous_amoShifted_real lam E ε)
    hM_pos.le (abs_nonneg _) hLA_pos.le hbd_A' hbd_A hlip hsq_ge1
  have hs_r : (s : ℝ) ≤ 2 := by exact_mod_cast hs2
  have hsq_le : ((s * q : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by push_cast; nlinarith
  have hexp_s : Real.exp (((s * q : ℕ) : ℝ) * M) ≤ Real.exp (2 * M * (q : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hq_exp : (q : ℝ) ≤ Real.exp (M * (q : ℝ)) := by
    have : M * (q : ℝ) ≤ Real.exp (M * (q : ℝ)) := by linarith [Real.add_one_le_exp (M * (q : ℝ))]
    nlinarith
  have hterm2 : L_A * ((s * q : ℕ) : ℝ) * |β - α| ≤ 2 * L_A * Real.exp (-(8 * M * (q : ℝ))) := by
    have h1 : ((s * q : ℕ) : ℝ) * |β - α| ≤
        2 * Real.exp (M * (q : ℝ)) * Real.exp (-(16 * M * (q : ℝ))) := by
      calc ((s * q : ℕ) : ℝ) * |β - α|
          ≤ (2 * (q : ℝ)) * Real.exp (-(16 * M * (q : ℝ))) :=
            mul_le_mul hsq_le hβα (abs_nonneg _) (by linarith)
        _ ≤ (2 * Real.exp (M * (q : ℝ))) * Real.exp (-(16 * M * (q : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : Real.exp (M * (q : ℝ)) * Real.exp (-(16 * M * (q : ℝ))) ≤
        Real.exp (-(8 * M * (q : ℝ))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hsum : |E' - E| + L_A * ((s * q : ℕ) : ℝ) * |β - α| ≤
      (C_E + 2 * L_A) * Real.exp (-(8 * M * (q : ℝ))) := by linarith
  have hsum_nn : 0 ≤ |E' - E| + L_A * ((s * q : ℕ) : ℝ) * |β - α| :=
    add_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg hLA_pos.le (Nat.cast_nonneg _)) (abs_nonneg _))
  have h6Mq : -(6 * M * (q : ℝ)) ≤ -(q : ℝ) := by nlinarith
  have hprod_le : Real.exp (((s * q : ℕ) : ℝ) * M) *
      (|E' - E| + L_A * ((s * q : ℕ) : ℝ) * |β - α|) ≤
      (C_E + 2 * L_A) * Real.exp (-(q : ℝ)) := by
    calc Real.exp (((s * q : ℕ) : ℝ) * M) * (|E' - E| + L_A * ((s * q : ℕ) : ℝ) * |β - α|)
        ≤ Real.exp (2 * M * (q : ℝ)) * ((C_E + 2 * L_A) * Real.exp (-(8 * M * (q : ℝ)))) :=
          mul_le_mul hexp_s hsum hsum_nn (Real.exp_pos _).le
      _ = (C_E + 2 * L_A) *
            (Real.exp (2 * M * (q : ℝ)) * Real.exp (-(8 * M * (q : ℝ)))) := by ring
      _ = (C_E + 2 * L_A) * Real.exp (-(6 * M * (q : ℝ))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (C_E + 2 * L_A) * Real.exp (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h6Mq) hCL_pos.le
  have hinv : (C_E + 2 * L_A) * Real.exp (-(q : ℝ)) ≤ γ / 100 := by
    calc (C_E + 2 * L_A) * Real.exp (-(q : ℝ))
        ≤ (C_E + 2 * L_A) * (1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_inv hq_rpos) hCL_pos.le
      _ = (C_E + 2 * L_A) / (q : ℝ) := by ring
      _ ≤ γ / 100 := by
          rw [div_le_div_iff₀ hq_rpos (by norm_num : (0 : ℝ) < 100)]
          have := (div_le_iff₀ hγ_pos).mp hq_pert
          linarith
  exact hdiff.trans (hprod_le.trans hinv)

lemma amo_lyapunov_liouville_contradiction {α lam E ε M γ L₀ L : ℝ}
    (hlam : 0 < lam) (hE : E ∈ almostMathieuSpectrum lam α)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hL₀_eq : L₀ = max (Real.log lam + 2 * Real.pi * |ε|) 0)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ L - L₀) {N₁ : ℕ}
    (hN₁ : ∀ N ≥ N₁,
      |qpLogNormAvg α (fun x : ℝ ↦ amoShifted lam E ε (x : ℂ)) N - L| ≤ γ / 100)
    (hliouv : ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ Nat.Coprime p.natAbs q ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-(16 * M * (q : ℝ)))) : False := by
  have hM_ge1 : 1 ≤ M := by
    rw [hM_eq]
    have hge1 : (1 : ℝ) ≤ |E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1)) := by
      have : 0 ≤ |E| := abs_nonneg E
      have : 0 < 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1)) := by positivity
      linarith
    linarith [Real.log_nonneg hge1]
  have hM_pos : 0 < M := by linarith
  set C_E : ℝ := 8 + 8 * Real.pi * lam
  set L_A : ℝ := 4 * Real.pi * lam * Real.exp (2 * Real.pi * |ε|)
  have hCE_pos : 0 < C_E := by dsimp [C_E]; positivity
  have hLA_pos : 0 < L_A := by dsimp [L_A]; positivity
  obtain ⟨p, q, hq_N₁, hq2, hq_CE, hq_pert, hq_log, hcop, hdist⟩ :
      ∃ (p : ℤ) (q : ℕ), N₁ ≤ q ∧ 2 ≤ q ∧ C_E ≤ (q : ℝ) ∧
        100 * (C_E + 2 * L_A) / γ ≤ (q : ℝ) ∧ 4 * (Real.log 7 + Real.log 4) / γ ≤ (q : ℝ) ∧
        Nat.Coprime p.natAbs q ∧ |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-(16 * M * (q : ℝ))) := by
    let Q : ℕ := max N₁ (max 2 (max (Nat.ceil C_E)
      (max (Nat.ceil (100 * (C_E + 2 * L_A) / γ))
        (Nat.ceil (4 * (Real.log 7 + Real.log 4) / γ)))))
    obtain ⟨p, q, hqQ, hcop, hdist⟩ := hliouv Q
    refine ⟨p, q, (le_max_left _ _).trans hqQ,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hqQ, ?_, ?_, ?_, hcop, hdist⟩
    · exact (Nat.le_ceil C_E).trans (by exact_mod_cast
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hqQ)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hqQ)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))).trans hqQ)
  have hq_pos : 0 < q := by omega
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  set β : ℝ := (p : ℝ) / (q : ℝ)
  have hβα : |β - α| ≤ Real.exp (-(16 * M * (q : ℝ))) := by rw [abs_sub_comm]; exact hdist
  obtain ⟨x₀, E', hE'_spec, hE'_dist⟩ :=
    exists_mem_spectrum_near_of_mem_almostMathieuSpectrum (α' := β) hE
  have hexp_le1 : Real.exp (-(16 * M * (q : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hβα_le1 : |β - α| ≤ 1 := hβα.trans hexp_le1
  have hE'_le_exp : |E' - E| ≤ C_E * Real.exp (-(8 * M * (q : ℝ))) := by
    have hsq : Real.sqrt |β - α| ≤ Real.exp (-(8 * M * (q : ℝ))) := by
      calc Real.sqrt |β - α| ≤ Real.sqrt (Real.exp (-(16 * M * (q : ℝ)))) :=
            Real.sqrt_le_sqrt hβα
        _ = Real.exp (-(8 * M * (q : ℝ))) := by
            rw [show -(16 * M * (q : ℝ)) = -(8 * M * (q : ℝ)) + -(8 * M * (q : ℝ)) by ring,
              Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hlin : |β - α| ≤ Real.sqrt |β - α| := by
      have h0 := abs_nonneg (β - α)
      have hsq_eq : Real.sqrt |β - α| * Real.sqrt |β - α| = |β - α| := Real.mul_self_sqrt h0
      have hsq_le1 : Real.sqrt |β - α| ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβα_le1
      nlinarith [Real.sqrt_nonneg |β - α|]
    rw [abs_of_pos hlam] at hE'_dist
    have h4pi : 0 ≤ 4 * Real.pi * lam := by positivity
    have hCE_eq : (8 + 4 * Real.pi * lam) + 4 * Real.pi * lam = C_E := by dsimp [C_E]; ring
    nlinarith [h4pi, hsq, hlin]
  have hE'_le1 : |E' - E| ≤ 1 := by
    have h1 : Real.exp (-(8 * M * (q : ℝ))) ≤ Real.exp (-(q : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(q : ℝ)) ≤ 1 / (q : ℝ) := exp_neg_le_inv hq_rpos
    have h3 : C_E * (1 / (q : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hq_rpos]; exact hq_CE
    calc |E' - E| ≤ C_E * Real.exp (-(8 * M * (q : ℝ))) := hE'_le_exp
      _ ≤ C_E * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left (h1.trans h2) hCE_pos.le
      _ ≤ 1 := h3
  have h1 := hN₁ q hq_N₁
  have h2 := hN₁ (2 * q) (by omega)
  have hp1 := liouville_pert_scale hlam hM_ge1 hM_pos hM_eq hγ_pos hCE_pos hLA_pos rfl
    hq_pos le_rfl (by omega) hβα hE'_le_exp hE'_le1 hq_pert
  have hp2 := liouville_pert_scale hlam hM_ge1 hM_pos hM_eq hγ_pos hCE_pos hLA_pos rfl
    hq_pos (by omega) le_rfl hβα hE'_le_exp hE'_le1 hq_pert
  rw [one_mul] at hp1
  have hLq_le : qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) q ≤ L + 2 * γ / 100 := by
    have := (abs_le.mp h1).2; have := (abs_le.mp hp1).2; linarith
  have hL2q_ge : L - 2 * γ / 100 ≤
      qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * q) := by
    have := (abs_le.mp h2).1; have := (abs_le.mp hp2).1; linarith
  have hcayley := qpLyapunov_periodic_ge_cayley (p := p) hq_pos
    (continuous_amoShifted_real lam E' ε) (periodic_amoShifted_real lam E' ε) (s := 1) le_rfl
  simp only [one_mul, ← qpLogNormAvg_def] at hcayley
  have hper_le := complexifiedLyapunov_periodic_le hq_pos hcop hlam hE'_spec ε
  rw [TransferCocycle.complexifiedLyapunov_def] at hper_le
  have hper_eq : TransferCocycle.qpLyapunov β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) =
      TransferCocycle.qpLyapunov ((p : ℝ) / q)
        (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E' : ℂ)) ε) :=
    congrArg (TransferCocycle.qpLyapunov β) (funext fun x ↦ amoShifted_ofReal lam E' ε x)
  have hlog_le : (Real.log 7 + Real.log 4) / (q : ℝ) ≤ γ / 4 := by
    rw [div_le_div_iff₀ hq_rpos (by norm_num : (0 : ℝ) < 4)]
    have := (div_le_iff₀ hγ_pos).mp hq_log
    linarith
  have hcomb : L - L₀ ≤ 6 * γ / 100 + (Real.log 7 + Real.log 4) / (q : ℝ) := by
    have : Real.log 7 / (q : ℝ) + Real.log 4 / (q : ℝ) = (Real.log 7 + Real.log 4) / (q : ℝ) := by
      ring
    linarith [hcayley, hper_le, hper_eq]
  linarith

lemma amo_avalanche_jump {lam E E' ε β M γ : ℝ} (hlam : 0 < lam)
    (hM_eq : M = Real.log (|E| + 3 + 2 * lam * Real.exp (2 * Real.pi * (|ε| + 1))) + 1)
    (hM_pos : 0 < M) (hEE' : |E' - E| ≤ 1) (hγ_pos : 0 < γ)
    {a₀ : ℤ} {b N m : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) (hm : 2 ≤ m)
    (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2))
    (hshift : 2 * (b : ℝ) * M / (N : ℝ) ≤ γ / 80)
    (hb_scale : (41504 * M / (γ / 40)) ^ 2 ≤ (b : ℝ))
    (hμ_ge : 16 ≤ Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ))
    (hLN : γ / 2 ≤ qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N)
    (hL2N : qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N -
      qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * N) ≤ γ / 40) :
    |qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (m * N) +
      qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) N -
      2 * qpLogNormAvg β (fun x : ℝ ↦ amoShifted lam E' ε (x : ℂ)) (2 * N)| ≤
      2 * M / (m : ℝ) + 14 / ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ)) +
        40 * (m : ℝ) * (b : ℝ) * M * Real.exp (-((b : ℝ) * γ / (655360 * M))) := by
  have hbd_c : ∀ z : ℂ, |z.im| ≤ (7 / 8 : ℝ) →
      Real.log ‖(amoShifted lam E' ε z : Mat2ℂ)‖ ≤ M := fun z hz ↦ by
    rw [hM_eq]; exact log_norm_amoShifted_le hlam hEE' hz
  have hbd_r : ∀ x : ℝ, Real.log ‖(amoShifted lam E' ε (x : ℂ) : Mat2ℂ)‖ ≤ M := fun x ↦
    hbd_c (x : ℂ) (by simp; norm_num)
  have hsc := hscale_of_ge_sqrt hM_pos (by positivity : 0 < γ / 40) hb hb_scale
  have hshift_N : 2 * (b : ℝ) * M / (N : ℝ) ≤ (γ / 40) / 2 := by linarith
  have hshift_2N : 2 * (b : ℝ) * M / ((2 * N : ℕ) : ℝ) ≤ (γ / 40) / 2 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have heq : 2 * (b : ℝ) * M / ((2 * N : ℕ) : ℝ) = (2 * (b : ℝ) * M / (N : ℝ)) / 2 := by
      push_cast; field_simp [hN_pos.ne']
    rw [heq]; linarith
  have hldt_N := analytic_cocycle_ldt_avalanche (isAnalyticCocycle_amoShifted lam E' ε)
    hM_pos hbd_c hb hN hcop happrox (by positivity : 0 < γ / 40) hshift_N hsc
  have hldt_2N := analytic_cocycle_ldt_avalanche (isAnalyticCocycle_amoShifted lam E' ε)
    hM_pos hbd_c hb (by omega : 1 ≤ 2 * N) hcop happrox (by positivity : 0 < γ / 40) hshift_2N hsc
  have hγ_div : (γ / 2) / 20 = γ / 40 := by ring
  have hexp_eq : (3 / 4 : ℝ) * (N : ℝ) * (γ / 2) = (3 / 8 : ℝ) * (N : ℝ) * γ := by ring
  have harg_eq : -((b : ℝ) * (γ / 40) / (16384 * M)) = -((b : ℝ) * γ / (655360 * M)) := by ring
  rw [harg_eq, ← hγ_div] at hldt_N hldt_2N
  have hav := avalanche_scale_jump (continuous_amoShifted_real lam E' ε)
    (periodic_amoShifted_real lam E' ε) hM_pos.le hbd_r hN hm (by positivity : 0 < γ / 2)
    (by rwa [hexp_eq]) hLN (by rwa [hγ_div])
    (by positivity : 0 ≤ 10 * (b : ℝ) * Real.exp (-((b : ℝ) * γ / (655360 * M))))
    hldt_N hldt_2N
  rw [hexp_eq] at hav
  refine hav.trans_eq ?_
  ring

lemma amo_nonliouville_error_bound {M γ : ℝ} (hM_ge1 : 1 ≤ M)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) {N b m s : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hQ2 : 2 ≤ Nat.floor ((γ / (160 * M)) * (N : ℝ)))
    (hm_eq : m = Nat.floor (Real.exp (((γ / (655360 * M) / (32 * M)) / 2) *
      Real.log ((Nat.floor ((γ / (160 * M)) * (N : ℝ)) : ℕ) : ℝ))))
    (hb_gt : Real.log ((Nat.floor ((γ / (160 * M)) * (N : ℝ)) : ℕ) : ℝ) / (16 * M) < (b : ℝ)) :
    2 * M / ((s * m : ℕ) : ℝ) + 14 / ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ)) +
      40 * ((s * m : ℕ) : ℝ) * (b : ℝ) * M * Real.exp (-((b : ℝ) * γ / (655360 * M))) ≤
      (4 * M + 14 + 160 * M / (γ / (655360 * M))) *
        Real.exp (-((γ / (655360 * M) / (32 * M)) / 2) *
          Real.log ((Nat.floor ((γ / (160 * M)) * (N : ℝ)) : ℕ) : ℝ)) := by
  have hM_pos : 0 < M := by linarith
  set Q : ℕ := Nat.floor ((γ / (160 * M)) * (N : ℝ))
  set c_star : ℝ := γ / (655360 * M)
  set κ : ℝ := c_star / (32 * M)
  set R : ℝ := Real.exp (-(κ / 2) * Real.log (Q : ℝ))
  have hc_pos : 0 < c_star := by dsimp [c_star]; positivity
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs_le2 : (s : ℝ) ≤ 2 := by exact_mod_cast hs2
  have hE_eq : Real.exp ((κ / 2) * Real.log (Q : ℝ)) = R⁻¹ := by
    dsimp [R]; rw [← Real.exp_neg]; congr 1; ring
  have hm_le_E : (m : ℝ) ≤ Real.exp ((κ / 2) * Real.log (Q : ℝ)) := by
    rw [hm_eq]; exact Nat.floor_le (Real.exp_pos _).le
  have hE_lt_m1 : Real.exp ((κ / 2) * Real.log (Q : ℝ)) < (m : ℝ) + 1 := by
    rw [hm_eq]; exact Nat.lt_floor_add_one _
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hterm1 : 2 * M / ((s * m : ℕ) : ℝ) ≤ 4 * M * R := by
    have hsm_ge : (m : ℝ) ≤ ((s * m : ℕ) : ℝ) := by push_cast; nlinarith
    have hE_le_2m : Real.exp ((κ / 2) * Real.log (Q : ℝ)) ≤ 2 * (m : ℝ) := by linarith
    have hinv : 1 / (m : ℝ) ≤ 2 * R := by
      rw [one_div_le hm_pos (by positivity : 0 < 2 * R)]
      have h1 : 1 / (2 * R) = Real.exp ((κ / 2) * Real.log (Q : ℝ)) / 2 := by
        rw [hE_eq]; field_simp [(Real.exp_pos _).ne']
      rw [h1]; linarith
    calc 2 * M / ((s * m : ℕ) : ℝ) ≤ 2 * M / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos hsm_ge
      _ = 2 * M * (1 / (m : ℝ)) := by ring
      _ ≤ 2 * M * (2 * R) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * M * R := by ring
  have hterm2 : 14 / ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ)) ≤ 14 * R := by
    have hκ_le1 : κ / 2 ≤ 1 := by
      dsimp [κ, c_star]
      have h1 : γ / (655360 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : γ / (655360 * M) / (32 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hQ_le_N : (Q : ℝ) ≤ (N : ℝ) := by
      have hfl : (Q : ℝ) ≤ (γ / (160 * M)) * (N : ℝ) :=
        Nat.floor_le (by positivity)
      have hcoef : γ / (160 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ) :=
      Real.one_le_exp (by positivity)
    have hE_le_den : Real.exp ((κ / 2) * Real.log (Q : ℝ)) ≤
        (N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ) := by
      calc Real.exp ((κ / 2) * Real.log (Q : ℝ))
          ≤ Real.exp (1 * Real.log (Q : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Q : ℝ) := by rw [one_mul, Real.exp_log hQ_pos]
        _ ≤ (N : ℝ) := hQ_le_N
        _ ≤ (N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ) :=
            le_mul_of_one_le_right hN_pos.le hexp_ge1
    have hinv : 1 / ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ)) ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : R * ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ)) ≥
          R * Real.exp ((κ / 2) * Real.log (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left hE_le_den (Real.exp_pos _).le
      rw [hE_eq, mul_inv_cancel₀ (Real.exp_pos _).ne'] at h1
      linarith
    calc 14 / ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ))
        = 14 * (1 / ((N : ℝ) * Real.exp ((3 / 8 : ℝ) * (N : ℝ) * γ))) := by ring
      _ ≤ 14 * R := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hterm3 : 40 * ((s * m : ℕ) : ℝ) * (b : ℝ) * M *
      Real.exp (-((b : ℝ) * γ / (655360 * M))) ≤ (160 * M / c_star) * R := by
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hsm_le : ((s * m : ℕ) : ℝ) ≤ 2 * Real.exp ((κ / 2) * Real.log (Q : ℝ)) := by
      push_cast; nlinarith
    have hsplit : Real.exp (-((b : ℝ) * γ / (655360 * M))) =
        Real.exp (-(c_star / 2) * (b : ℝ)) * Real.exp (-(c_star / 2) * (b : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [c_star]; ring
    have hhalf1 : (b : ℝ) * Real.exp (-(c_star / 2) * (b : ℝ)) ≤ 2 / c_star := by
      have h1 := mul_exp_neg_le (x := (b : ℝ)) (by positivity : 0 < c_star / 2)
      refine h1.trans_eq ?_; field_simp [hc_pos.ne']
    have hhalf2 : Real.exp (-(c_star / 2) * (b : ℝ)) ≤ Real.exp (-(κ * Real.log (Q : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (c_star / 2) * (Real.log (Q : ℝ) / (16 * M)) ≤ (c_star / 2) * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hb_gt.le (by positivity)
      have h2 : (c_star / 2) * (Real.log (Q : ℝ) / (16 * M)) = κ * Real.log (Q : ℝ) := by
        dsimp [κ]; field_simp [hM_pos.ne']; ring
      linarith
    have hcomb_exp : Real.exp ((κ / 2) * Real.log (Q : ℝ)) *
        Real.exp (-(κ * Real.log (Q : ℝ))) = R := by
      rw [← Real.exp_add]; dsimp [R]; congr 1; ring
    calc 40 * ((s * m : ℕ) : ℝ) * (b : ℝ) * M * Real.exp (-((b : ℝ) * γ / (655360 * M)))
        = 40 * M * ((s * m : ℕ) : ℝ) * ((b : ℝ) * Real.exp (-(c_star / 2) * (b : ℝ))) *
            Real.exp (-(c_star / 2) * (b : ℝ)) := by rw [hsplit]; ring
      _ ≤ 40 * M * (2 * Real.exp ((κ / 2) * Real.log (Q : ℝ))) * (2 / c_star) *
            Real.exp (-(κ * Real.log (Q : ℝ))) := by
          have hA : 40 * M * ((s * m : ℕ) : ℝ) ≤
              40 * M * (2 * Real.exp ((κ / 2) * Real.log (Q : ℝ))) :=
            mul_le_mul_of_nonneg_left hsm_le (by positivity)
          have hB : 40 * M * ((s * m : ℕ) : ℝ) * ((b : ℝ) * Real.exp (-(c_star / 2) * (b : ℝ))) ≤
              40 * M * (2 * Real.exp ((κ / 2) * Real.log (Q : ℝ))) * (2 / c_star) :=
            mul_le_mul hA hhalf1 (by positivity) (by positivity)
          exact mul_le_mul hB hhalf2 (Real.exp_pos _).le (by positivity)
      _ = (160 * M / c_star) *
            (Real.exp ((κ / 2) * Real.log (Q : ℝ)) * Real.exp (-(κ * Real.log (Q : ℝ)))) := by
          ring
      _ = (160 * M / c_star) * R := by rw [hcomb_exp]
  have hsum : (4 * M + 14 + 160 * M / c_star) * R = 4 * M * R + 14 * R + (160 * M / c_star) * R :=
    by ring
  linarith

end

end Dynamics
