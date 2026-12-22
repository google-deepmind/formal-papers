module

public import PaperLib.NumericalAnalysis.Approximation.SmoothingSpline
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Order-$m$ Kimeldorf--Wahba Sobolev Reproducing Kernel Hilbert Spaces and Smoothing Splines

Explicit two-sided Sobolev norm equivalence constants on `IntervalH2`, order-$m$ Kimeldorf--Wahba
spaces `IntervalHm` and zero-boundary subspaces `IntervalHm0` taking values in any real Hilbert
space $E$, scalar reproducing kernel Hilbert spaces with closed-form Taylor--Green kernels, and
order-$m$ smoothing splines with the Wahba--Duchon polynomial-plus-kernel representation.

## Source correspondence

* Kimeldorf & Wahba (1971), J. Math. Anal. Appl. 33, 82--95; Wahba, *Spline Models for
  Observational Data*, SIAM (1990), Ch. 1--2; Berlinet & Thomas-Agnan, *Reproducing Kernel Hilbert
  Spaces in Probability and Statistics*, Springer (2004), Ch. 7.

## References

* Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali, *Coded Computing for Resilient
  Distributed Computing: A Learning-Theoretic Framework*, arXiv:2406.00300 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProductSpace ENNReal NNReal Polynomial

namespace SmoothingSpline

/-! ### 1. Sharp Kimeldorf--Wahba vs. Classical $W^{2,2}(a, b; E)$ Norm Equivalence -/

private lemma finiteMeasure_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_norm_le_sqrt_mul_l2 {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hab : a ≤ b) (f : Lp E 2 (volume.restrict (Ioc a b))) :
    ∫ s in a..b, ‖(f : ℝ → E) s‖ ≤ Real.sqrt (b - a) * ‖f‖ := by
  have := finiteMeasure_Ioc a b; have h := Lp.integral_norm_le_mul_norm f
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofNat] at h
  rw [intervalIntegral.integral_of_le hab, Real.sqrt_eq_rpow]
  rwa [show (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ))).toReal = (b - a) ^ (1 / (2 : ℝ)) by
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; norm_num] at h

/-- A continuous function on `[a, b]` lies in $L^2((a, b]; E)$. -/
theorem memLp_of_continuousOn_Icc {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)) := by
  have := finiteMeasure_Ioc a b; obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t (Ioc_subset_Icc_self ht))

private lemma l2_inner_toLp {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ⟪(memLp_of_continuousOn_Icc hf).toLp f, (memLp_of_continuousOn_Icc hg).toLp g⟫_ℝ =
      ∫ r in Ioc a b, ⟪f r, g r⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(memLp_of_continuousOn_Icc hf).coeFn_toLp,
    (memLp_of_continuousOn_Icc hg).coeFn_toLp] with _ h1 h2; rw [h1, h2]

private lemma norm_intervalIntegral_sq_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : ‖∫ r in a..x, f r‖ ^ 2 ≤ (b - a) * ∫ r in Ioc a b, ‖f r‖ ^ 2 := by
  have hm := memLp_of_continuousOn_Icc hf
  have h1 : ∫ r in a..b, ‖f r‖ = ∫ r in a..b, ‖(hm.toLp f : ℝ → E) r‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun _ hr ↦ by dsimp only at hr ⊢; rw [hr])
  have h2 : ‖hm.toLp f‖ ^ 2 = ∫ r in Ioc a b, ‖f r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, l2_inner_toLp hf hf]; simp_rw [real_inner_self_eq_norm_sq]
  have hle : ‖∫ r in a..x, f r‖ ≤ Real.sqrt (b - a) * ‖hm.toLp f‖ :=
    (intervalIntegral.norm_integral_le_integral_norm hx.1).trans <|
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ fun _ ↦ norm_nonneg _) (hf.norm.intervalIntegrable_of_Icc hab)).trans <| by
        rw [h1]; exact integral_norm_le_sqrt_mul_l2 hab (hm.toLp f)
  calc _ ≤ (Real.sqrt (b - a) * ‖hm.toLp f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), h2]

private lemma setIntegral_sq_step_bounds {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hab : a < b) {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {c : E} {B : ℝ}
    (hstep : ∀ x ∈ Ioc a b, ‖f x - c‖ ^ 2 ≤ (b - a) * B) :
    (∫ x in Ioc a b, ‖f x‖ ^ 2) ≤ 2 * (b - a) * ‖c‖ ^ 2 + 2 * (b - a) ^ 2 * B ∧
    ‖c‖ ^ 2 ≤ (2 / (b - a)) * (∫ x in Ioc a b, ‖f x‖ ^ 2) + 2 * (b - a) * B := by
  set L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hab
  have hint : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioc a b) volume :=
    ((hf.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hc : ∀ C : ℝ, IntegrableOn (fun _ : ℝ ↦ C) (Ioc a b) volume :=
    fun _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine ⟨?_, ?_⟩
  · have h := setIntegral_mono_on hint (hc (2 * ‖c‖ ^ 2 + 2 * L * B)) measurableSet_Ioc
      fun x hx ↦ by
        have ht : ‖f x‖ ≤ ‖c‖ + ‖f x - c‖ := by simpa [add_sub_cancel] using norm_add_le c (f x - c)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖c‖ - ‖f x - c‖), hstep x hx]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul] at h; linarith
  · have h := setIntegral_mono_on (hc (‖c‖ ^ 2))
      ((hint.const_mul 2).add (hc (2 * L * B))) measurableSet_Ioc fun x hx ↦ by
        have ht : ‖c‖ ≤ ‖f x‖ + ‖f x - c‖ := by
          simpa [sub_sub_cancel] using norm_sub_le (f x) (f x - c)
        dsimp only [Pi.add_apply]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖f x‖ - ‖f x - c‖), hstep x hx]
    simp only [Pi.add_apply] at h
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
      integral_add (hint.const_mul 2) (hc _), MeasureTheory.integral_const_mul,
      setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul] at h
    exact le_of_mul_le_mul_left (by
      have : L * ((2 / L) * (∫ x in Ioc a b, ‖f x‖ ^ 2) + 2 * L * B) =
          2 * (∫ x in Ioc a b, ‖f x‖ ^ 2) + L * (2 * L * B) := by field_simp [hL.ne']
      linarith) hL

namespace IntervalH2
variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma h2_steps (hab : a < b) (u : IntervalH2 a b E) :
    let L := b - a
    ((∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2) ≤ 2 * L * ‖u.derivA‖ ^ 2 + 2 * L ^ 2 * ‖u.deriv2‖ ^ 2 ∧
     ‖u.derivA‖ ^ 2 ≤ (2 / L) * (∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2) + 2 * L * ‖u.deriv2‖ ^ 2) ∧
    ((∫ x in Ioc a b, ‖u.eval x‖ ^ 2) ≤
        2 * L * ‖u.valA‖ ^ 2 + 2 * L ^ 2 * ∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2 ∧
     ‖u.valA‖ ^ 2 ≤
        (2 / L) * (∫ x in Ioc a b, ‖u.eval x‖ ^ 2) + 2 * L * ∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2) :=
  ⟨setIntegral_sq_step_bounds hab (u.continuousOn_deriv1 hab.le) fun x hx ↦ by
     rw [deriv1_def, add_sub_cancel_left]
     calc _ ≤ (Real.sqrt (b - a) * ‖u.deriv2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
           (u.norm_integral_deriv2_le hab.le (Ioc_subset_Icc_self hx)) 2
       _ = (b - a) * ‖u.deriv2‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hab).le],
   setIntegral_sq_step_bounds hab (u.continuousOn_eval hab.le) fun x hx ↦ by
     rw [eval_def, add_sub_cancel_left]
     exact norm_intervalIntegral_sq_le hab.le (u.continuousOn_deriv1 hab.le)
       (Ioc_subset_Icc_self hx)⟩

/-- Explicit upper bound for $\|u\|_{W^{2,2}}^2$ in terms of $\|u\|_{H^2}^2$. -/
theorem sobolevH2Norm_sq_le (hab : a < b) (u : IntervalH2 a b E) :
    u.sobolevH2Norm ^ 2 ≤
      (2 * (b - a) * max 1 (b - a) * (2 * max 1 (b - a) ^ 2 + 1) + 1) * ‖u‖ ^ 2 := by
  set L : ℝ := b - a; set M : ℝ := max 1 L; have hL : 0 < L := sub_pos.mpr hab
  have hM1 : 1 ≤ M := le_max_left 1 L; have hML : L ≤ M := le_max_right 1 L
  have hM2L : L ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hL.le hML 2
  obtain ⟨⟨h1, _⟩, ⟨h0, _⟩⟩ := u.h2_steps hab; rw [u.sobolevH2Norm_sq, u.norm_sq_eq]
  have hcA : 2 * L ≤ 2 * L * M * (2 * M ^ 2 + 1) + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hM1 hL.le, sq_nonneg M]
  have hcB : 2 * L * (2 * L ^ 2 + 1) ≤ 2 * L * M * (2 * M ^ 2 + 1) + 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 2 * L ^ 2 + 1 ≤ 2 * M ^ 2 + 1)
      (by positivity : 0 ≤ 2 * L)
    nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 2 * L * (2 * M ^ 2 + 1))]
  have hcC : 2 * L ^ 2 * (2 * L ^ 2 + 1) + 1 ≤ 2 * L * M * (2 * M ^ 2 + 1) + 1 := by
    nlinarith [mul_le_mul (by nlinarith : 2 * L ^ 2 ≤ 2 * L * M)
      (by linarith : 2 * L ^ 2 + 1 ≤ 2 * M ^ 2 + 1) (by positivity) (by positivity)]
  nlinarith [sq_nonneg ‖u.valA‖, sq_nonneg ‖u.derivA‖, sq_nonneg ‖u.deriv2‖,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg L)]

/-- Explicit upper bound for $\|u\|_{H^2}^2$ in terms of $\|u\|_{W^{2,2}}^2$. -/
theorem norm_sq_le_sobolevH2Norm_sq (hab : a < b) (u : IntervalH2 a b E) :
    ‖u‖ ^ 2 ≤ (4 / (b - a) * max 1 (b - a) ^ 2 + 1) * u.sobolevH2Norm ^ 2 := by
  set L : ℝ := b - a; set M : ℝ := max 1 L; have hL : 0 < L := sub_pos.mpr hab
  have hM1 : 1 ≤ M := le_max_left 1 L; have hM2_1 : 1 ≤ M ^ 2 := by nlinarith
  have hM2_L : L ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hL.le (le_max_right 1 L) 2
  obtain ⟨⟨_, h1⟩, ⟨_, h0⟩⟩ := u.h2_steps hab; rw [u.norm_sq_eq, u.sobolevH2Norm_sq]
  have hI0 : 0 ≤ ∫ x in Ioc a b, ‖u.eval x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hI1 : 0 ≤ ∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hL1 : L * ‖u.derivA‖ ^ 2 ≤
      2 * (∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2) + 2 * L ^ 2 * ‖u.deriv2‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hL.le; field_simp [hL.ne'] at this; linarith
  have hL0 : L * ‖u.valA‖ ^ 2 ≤
      2 * (∫ x in Ioc a b, ‖u.eval x‖ ^ 2) + 2 * L ^ 2 * ∫ x in Ioc a b, ‖u.deriv1 x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h0 hL.le; field_simp [hL.ne'] at this; linarith
  refine le_of_mul_le_mul_left ?_ hL
  rw [show L * ((4 / L * M ^ 2 + 1) *
      ((∫ t in Ioc a b, ‖u.eval t‖ ^ 2) + (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + ‖u.deriv2‖ ^ 2)) =
      (4 * M ^ 2 + L) * ((∫ t in Ioc a b, ‖u.eval t‖ ^ 2) +
        (∫ t in Ioc a b, ‖u.deriv1 t‖ ^ 2) + ‖u.deriv2‖ ^ 2) by field_simp [hL.ne']]
  nlinarith [sq_nonneg ‖u.deriv2‖]

/-- Specialization to $[-1, 1]$: $\|u\|_{W^{2,2}}^2 \le 73\|u\|^2$. -/
theorem sobolevH2Norm_sq_le_73 (u : IntervalH2 (-1) 1 E) :
    u.sobolevH2Norm ^ 2 ≤ 73 * ‖u‖ ^ 2 := by
  have h := u.sobolevH2Norm_sq_le (by norm_num : (-1 : ℝ) < 1); norm_num at h; exact h

/-- Specialization to $[-1, 1]$: $\frac{1}{9}\|u\|_{H^2}^2 \le \|u\|_{W^{2,2}}^2$. -/
theorem one_ninth_norm_sq_le_sobolevH2Norm_sq (u : IntervalH2 (-1) 1 E) :
    (1 / 9 : ℝ) * ‖u‖ ^ 2 ≤ u.sobolevH2Norm ^ 2 := by
  have h := u.norm_sq_le_sobolevH2Norm_sq (by norm_num : (-1 : ℝ) < 1); norm_num at h; linarith

end IntervalH2

/-! ### 2. Order-$m$ Kimeldorf--Wahba Spaces `IntervalHm` and `IntervalHm0` -/
/-- Order-$m$ vector-valued Kimeldorf--Wahba Sobolev space $H^m(a, b; E)$. -/
@[ext]
structure IntervalHm (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] where
  /-- Endpoint Taylor jet `j ↦ u^{(j)}(a)` at `a` for `0 ≤ j < m`. -/
  jetA : Fin m → E
  /-- Weak `m`-th derivative in `L²(Ioc a b; E)`. -/
  derivM : Lp E 2 (volume.restrict (Ioc a b))

/-- Zero-boundary order-$m$ Kimeldorf--Wahba Sobolev space $H^m_0(a, b; E)$ ($u^{(j)}(a) = 0$). -/
@[ext]
structure IntervalHm0 (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] where
  /-- Weak `m`-th derivative in `L²(Ioc a b; E)`. -/
  derivM : Lp E 2 (volume.restrict (Ioc a b))

namespace IntervalHm
section Algebraic
variable {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
instance instAddCommGroup : AddCommGroup (IntervalHm a b m E) where
  zero := ⟨0, 0⟩; add u v := ⟨u.jetA + v.jetA, u.derivM + v.derivM⟩
  neg u := ⟨-u.jetA, -u.derivM⟩; sub u v := ⟨u.jetA - v.jetA, u.derivM - v.derivM⟩
  nsmul n u := ⟨n • u.jetA, n • u.derivM⟩; zsmul n u := ⟨n • u.jetA, n • u.derivM⟩
  add_assoc _ _ _ := IntervalHm.ext (add_assoc ..) (add_assoc ..)
  zero_add _ := IntervalHm.ext (zero_add ..) (zero_add ..)
  add_zero _ := IntervalHm.ext (add_zero ..) (add_zero ..)
  neg_add_cancel _ := IntervalHm.ext (neg_add_cancel ..) (neg_add_cancel ..)
  add_comm _ _ := IntervalHm.ext (add_comm ..) (add_comm ..)
  sub_eq_add_neg _ _ := IntervalHm.ext (sub_eq_add_neg ..) (sub_eq_add_neg ..)
  nsmul_zero _ := IntervalHm.ext (zero_nsmul ..) (zero_nsmul ..)
  nsmul_succ _ _ := IntervalHm.ext (succ_nsmul ..) (succ_nsmul ..)
  zsmul_zero' _ := IntervalHm.ext (zero_zsmul ..) (zero_zsmul ..)
  zsmul_succ' _ _ := IntervalHm.ext (SubNegMonoid.zsmul_succ' ..) (SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' _ _ := IntervalHm.ext (SubNegMonoid.zsmul_neg' ..) (SubNegMonoid.zsmul_neg' ..)

@[simp, grind =] theorem zero_jetA : (0 : IntervalHm a b m E).jetA = 0 := rfl

@[simp, grind =] theorem zero_derivM : (0 : IntervalHm a b m E).derivM = 0 := rfl

@[simp, grind =] theorem add_jetA (u v : IntervalHm a b m E) : (u + v).jetA = u.jetA + v.jetA := rfl

@[simp, grind =] theorem add_derivM (u v : IntervalHm a b m E) :
    (u + v).derivM = u.derivM + v.derivM := rfl

@[simp, grind =] theorem sub_derivM (u v : IntervalHm a b m E) :
    (u - v).derivM = u.derivM - v.derivM := rfl

theorem integrableOn_derivM (u : IntervalHm a b m E) : IntegrableOn u.derivM (Ioc a b) volume := by
  have := finiteMeasure_Ioc a b; exact (Lp.memLp u.derivM).integrable one_le_two

theorem intervalIntegrable_derivM (hab : a ≤ b) (u : IntervalHm a b m E) :
    IntervalIntegrable u.derivM volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr u.integrableOn_derivM

variable [NormedSpace ℝ E]

instance instModule : Module ℝ (IntervalHm a b m E) where
  smul c u := ⟨c • u.jetA, c • u.derivM⟩
  one_smul _ := IntervalHm.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := IntervalHm.ext (mul_smul ..) (mul_smul ..)
  smul_zero _ := IntervalHm.ext (smul_zero ..) (smul_zero ..)
  smul_add _ _ _ := IntervalHm.ext (smul_add ..) (smul_add ..)
  add_smul _ _ _ := IntervalHm.ext (add_smul ..) (add_smul ..)
  zero_smul _ := IntervalHm.ext (zero_smul ..) (zero_smul ..)

@[simp, grind =] theorem smul_jetA (c : ℝ) (u : IntervalHm a b m E) :
    (c • u).jetA = c • u.jetA := rfl

@[simp, grind =] theorem smul_derivM (c : ℝ) (u : IntervalHm a b m E) :
    (c • u).derivM = c • u.derivM := rfl

end Algebraic

section Hilbert

/-- Kimeldorf--Wahba product Hilbert-space inner product core on `IntervalHm a b m E`. -/
@[instance_reducible]
def innerCore (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace.Core ℝ (IntervalHm a b m E) where
  inner u v := (∑ j : Fin m, ⟪u.jetA j, v.jetA j⟫_ℝ) + ⟪u.derivM, v.derivM⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by
    rw [RCLike.re_to_real]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg) real_inner_self_nonneg
  add_left _ _ _ := by
    simp only [add_jetA, Pi.add_apply, add_derivM, inner_add_left, Finset.sum_add_distrib]; ring
  smul_left _ _ _ := by
    simp only [smul_jetA, Pi.smul_apply, smul_derivM, real_inner_smul_left, conj_trivial,
      ← Finset.mul_sum]; ring
  definite u hu := by
    have hnn : 0 ≤ ∑ j : Fin m, ⟪u.jetA j, u.jetA j⟫_ℝ :=
      Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    have hjet := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg).mp
      (by linarith [real_inner_self_nonneg (x := u.derivM)])
    exact IntervalHm.ext
      (funext fun j ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp (hjet j (Finset.mem_univ j)))
      ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith [real_inner_self_nonneg (x := u.derivM)]))

instance instNormedAddCommGroup {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NormedAddCommGroup (IntervalHm a b m E) :=
  (innerCore a b m E).toNormedAddCommGroup

instance instInnerProductSpace {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : InnerProductSpace ℝ (IntervalHm a b m E) :=
  InnerProductSpace.ofCore (innerCore a b m E).toCore

theorem inner_def {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : IntervalHm a b m E) :
    ⟪u, v⟫_ℝ = (∑ j : Fin m, ⟪u.jetA j, v.jetA j⟫_ℝ) + ⟪u.derivM, v.derivM⟫_ℝ := rfl

theorem norm_sq_eq {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : IntervalHm a b m E) : ‖u‖ ^ 2 = (∑ j : Fin m, ‖u.jetA j‖ ^ 2) + ‖u.derivM‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]
  simp_rw [real_inner_self_eq_norm_sq]

theorem norm_jetA_le {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : IntervalHm a b m E) (j : Fin m) : ‖u.jetA j‖ ≤ ‖u‖ := by
  have hj := Finset.single_le_sum (f := fun i : Fin m ↦ ‖u.jetA i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)
  nlinarith [u.norm_sq_eq, norm_nonneg u, norm_nonneg (u.jetA j), sq_nonneg ‖u.derivM‖]

theorem norm_derivM_le {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : IntervalHm a b m E) : ‖u.derivM‖ ≤ ‖u‖ := by
  have : 0 ≤ ∑ j : Fin m, ‖u.jetA j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [u.norm_sq_eq, norm_nonneg u, norm_nonneg u.derivM]

/-- Continuous linear projection `u ↦ u.derivM`. -/
def derivMCLM (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IntervalHm a b m E →L[ℝ] Lp E 2 (volume.restrict (Ioc a b)) :=
  LinearMap.mkContinuous ⟨⟨fun u ↦ u.derivM, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1
    fun u ↦ by simpa using u.norm_derivM_le

/-- Linear isometry equivalence `IntervalHm a b m E ≃ₗᵢ[ℝ] (Fin m →₂ E) ×₂ L²(Ioc a b; E)`. -/
def toProdEquiv (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IntervalHm a b m E ≃ₗᵢ[ℝ]
      WithLp 2 (PiLp 2 (fun _ : Fin m ↦ E) × Lp E 2 (volume.restrict (Ioc a b))) where
  toFun u := WithLp.toLp 2 (WithLp.toLp 2 u.jetA, u.derivM)
  invFun p := ⟨WithLp.ofLp (WithLp.ofLp p).1, (WithLp.ofLp p).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' u := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 u.jetA, u.derivM)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      WithLp.prod_inner_apply, PiLp.inner_apply]; simp only [real_inner_self_eq_norm_sq, norm_sq_eq]

@[simp, grind =] theorem derivMCLM_apply {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : IntervalHm a b m E) : derivMCLM a b m E u = u.derivM := rfl

instance instCompleteSpace {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CompleteSpace (IntervalHm a b m E) :=
  (completeSpace_congr (e := (toProdEquiv a b m E).toEquiv)
    ⟨(toProdEquiv a b m E).isometry.isUniformInducing, (toProdEquiv a b m E).injective⟩).mpr
    inferInstance

end Hilbert

section Calculus
variable {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstructed $k$-th derivative $u^{(k)}(t)$ ($0 \le k < m$) via Taylor--Peano. -/
def derivK (k : ℕ) (u : IntervalHm a b m E) (t : ℝ) : E :=
  if k < m then
    (∑ j : Fin m with k ≤ j.val, ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) • u.jetA j) +
      ∫ x in a..t, ((t - x) ^ (m - 1 - k) / ((m - 1 - k).factorial : ℝ)) • (u.derivM : ℝ → E) x
  else 0

/-- Reconstructed function evaluation $u(t) = u^{(0)}(t)$ on `IntervalHm a b m E`. -/
def eval (u : IntervalHm a b m E) (t : ℝ) : E := u.derivK 0 t

/-- **Taylor--Peano integral remainder formula** for every reconstructed derivative `u.derivK k`. -/
theorem derivK_eq_taylor (u : IntervalHm a b m E) {k : ℕ} (hk : k < m) (t : ℝ) :
    u.derivK k t =
      (∑ j : Fin m with k ≤
        j.val, ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) • u.jetA j) +
        ∫ x in a..t,
          ((t - x) ^ (m - 1 - k) / ((m - 1 - k).factorial : ℝ)) • (u.derivM : ℝ → E) x := by
  simp only [derivK, hk, ite_true]

/-- **Taylor--Peano integral remainder formula** for `u.eval` (`m ≥ 1`). -/
theorem eval_eq_taylor (hm : 1 ≤ m) (u : IntervalHm a b m E) (t : ℝ) :
    u.eval t = (∑ j : Fin m, ((t - a) ^ j.val / (j.val.factorial : ℝ)) • u.jetA j) +
      ∫ x in a..t, ((t - x) ^ (m - 1) / ((m - 1).factorial : ℝ)) • (u.derivM : ℝ → E) x := by
  simpa [eval] using u.derivK_eq_taylor hm t

theorem derivK_pred (u : IntervalHm a b m E) (hm : 1 ≤ m) (t : ℝ) :
    u.derivK (m - 1) t = u.jetA ⟨m - 1, by omega⟩ + ∫ x in a..t, u.derivM x := by
  rw [u.derivK_eq_taylor (by omega), show (Finset.univ.filter fun j : Fin m ↦ m - 1 ≤ j.val) =
    {⟨m - 1, by omega⟩} by ext j; simp [Fin.ext_iff]; omega]; simp

@[simp, grind =] theorem derivK_left (u : IntervalHm a b m E) {k : ℕ} (hk : k < m) :
    u.derivK k a = u.jetA ⟨k, hk⟩ := by
  rw [u.derivK_eq_taylor hk, intervalIntegral.integral_same, add_zero, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j hj hne; have hjk : k ≤ j.val := (Finset.mem_filter.mp hj).2
    have hne' : j.val - k ≠ 0 := fun h ↦ hne (Fin.ext (show j.val = k by omega)); simp [hne']
  · simp

private lemma ae_uIoc_of_ae_Ioc {t : ℝ} (ht : t ∈ Icc a b)
    {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Ioc a b), p s) :
    ∀ᵐ s ∂volume, s ∈ uIoc a t → p s := by
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hp

private lemma intervalIntegrable_taylorKernel (u : IntervalHm a b m E) (d : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun x ↦ ((t - x) ^ d / (d.factorial : ℝ)) • (u.derivM : ℝ → E) x)
      volume a t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hdm := u.integrableOn_derivM.mono_set (Ioc_subset_Ioc_right ht.2)
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  refine (hdm.norm.const_mul ((b - a) ^ d / (d.factorial : ℝ))).mono'
    (((by fun_prop : Continuous fun x : ℝ ↦ (t - x) ^ d / (d.factorial : ℝ)).aestronglyMeasurable
      ).smul hdm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hfac, abs_pow,
    abs_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1, ht.2]) d) hfac.le) (norm_nonneg _)

/-- Linearity of `derivK`: `(c • u + v).derivK k t = c • u.derivK k t + v.derivK k t`. -/
theorem derivK_smul_add (c : ℝ) (u v : IntervalHm a b m E) (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    (c • u + v).derivK k t = c • u.derivK k t + v.derivK k t := by
  by_cases hk : k < m
  · rw [derivK_eq_taylor _ hk, derivK_eq_taylor _ hk, derivK_eq_taylor _ hk]
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc a t →
        ((t - x) ^ (m - 1 - k) / ((m - 1 - k).factorial : ℝ)) • (((c • u + v).derivM : ℝ → E) x) =
        c • (((t - x) ^ (m - 1 - k) / ((m - 1 - k).factorial : ℝ)) • (u.derivM : ℝ → E) x) +
          ((t - x) ^ (m - 1 - k) / ((m - 1 - k).factorial : ℝ)) • (v.derivM : ℝ → E) x :=
      ae_uIoc_of_ae_Ioc ht <| by
        filter_upwards [Lp.coeFn_add (c • u.derivM) v.derivM, Lp.coeFn_smul c u.derivM] with x h1 h2
        change _ • (((c • u.derivM + v.derivM : Lp E 2 _) : ℝ → E) x) = _
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_add, smul_comm]
    have hu_i : IntervalIntegrable (fun x ↦ c • (((t - x) ^ (m - 1 - k) /
        ((m - 1 - k).factorial : ℝ)) • (u.derivM : ℝ → E) x)) volume a t :=
      (u.intervalIntegrable_taylorKernel _ ht).smul c
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add hu_i (v.intervalIntegrable_taylorKernel _ ht),
      intervalIntegral.integral_smul, smul_add, Finset.smul_sum,
      show (∑ j : Fin m with k ≤ j.val, ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) •
          (c • u + v).jetA j) =
          (∑ j : Fin m with k ≤ j.val, c • (((t - a) ^ (j.val - k) /
            ((j.val - k).factorial : ℝ)) • u.jetA j)) +
          ∑ j : Fin m with k ≤
            j.val, ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) • v.jetA j
        by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [add_jetA, Pi.add_apply, smul_jetA, Pi.smul_apply, smul_add, smul_comm]]
    abel
  · simp [derivK, hk]

private lemma derivK_zero (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    (0 : IntervalHm a b m E).derivK k t = 0 := by
  have h := derivK_smul_add (1 : ℝ) (0 : IntervalHm a b m E) 0 k ht
  simp only [one_smul, zero_add] at h
  simpa using (congrArg (fun x ↦ x - (0 : IntervalHm a b m E).derivK k t) h).symm

@[simp, grind =] theorem eval_zero {t : ℝ} (ht : t ∈ Icc a b) :
    (0 : IntervalHm a b m E).eval t = 0 := derivK_zero 0 ht

theorem derivK_add (u v : IntervalHm a b m E) (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    (u + v).derivK k t = u.derivK k t + v.derivK k t := by
  simpa only [one_smul] using derivK_smul_add (1 : ℝ) u v k ht

theorem derivK_smul (c : ℝ) (u : IntervalHm a b m E) (k : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    (c • u).derivK k t = c • u.derivK k t := by
  simpa [derivK_zero k ht] using derivK_smul_add c u 0 k ht

theorem eval_sub (u v : IntervalHm a b m E) {t : ℝ} (ht : t ∈ Icc a b) :
    (u - v).eval t = u.eval t - v.eval t := by
  simpa [eval, sub_eq_add_neg, neg_one_smul, add_comm] using derivK_smul_add (-1 : ℝ) v u 0 ht

/-- Pointwise bound on the Taylor--Peano integral remainder term. -/
theorem norm_taylorRemainder_le (hab : a ≤ b) (u : IntervalHm a b m E) (d : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ x in a..t, ((t - x) ^ d / (d.factorial : ℝ)) • (u.derivM : ℝ → E) x‖ ≤
      ((b - a) ^ d / (d.factorial : ℝ)) * Real.sqrt (b - a) * ‖u.derivM‖ := by
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  calc _ ≤ ∫ x in a..t, ((b - a) ^ d / (d.factorial : ℝ)) * ‖(u.derivM : ℝ → E) x‖ :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun x hx ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hfac, abs_pow,
            abs_of_nonneg (sub_nonneg.mpr hx.2)]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1, ht.2]) d) hfac.le)
            (norm_nonneg _)) (((u.intervalIntegrable_derivM hab).norm.mono_set
              (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))).const_mul _)
    _ = ((b - a) ^ d / (d.factorial : ℝ)) * ∫ x in a..t, ‖(u.derivM : ℝ → E) x‖ :=
        intervalIntegral.integral_const_mul ..
    _ ≤ ((b - a) ^ d / (d.factorial : ℝ)) * (Real.sqrt (b - a) * ‖u.derivM‖) :=
        mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun _ ↦ norm_nonneg _) (u.intervalIntegrable_derivM hab).norm).trans
          (integral_norm_le_sqrt_mul_l2 hab u.derivM)) (by positivity)
    _ = _ := by ring

private lemma integral_pow_sub_div_factorial (x t : ℝ) (d : ℕ) :
    ∫ r in x..t, (r - x) ^ d / (d.factorial : ℝ) = (t - x) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ d) x,
    sub_self, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, div_div, Nat.factorial_succ]
  push_cast; ring

private lemma integral_integral_pow_sub_smul [CompleteSpace E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioc a b) volume) (d : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ r in a..t, ∫ x in a..r, ((r - x) ^ d / (d.factorial : ℝ)) • f x) =
      ∫ x in a..t, ((t - x) ^ (d + 1) / ((d + 1).factorial : ℝ)) • f x := by
  have := finiteMeasure_Ioc a t
  have hft : IntegrableOn f (Ioc a t) volume := hf.mono_set (Ioc_subset_Ioc_right ht.2)
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  let F : ℝ → ℝ → E :=
    fun r x ↦ (Iic r).indicator (fun x ↦ ((r - x) ^ d / (d.factorial : ℝ)) • f x) x
  have hF_int : Integrable F.uncurry
      ((volume.restrict (Ioc a t)).prod (volume.restrict (Ioc a t))) := by
    rw [show F.uncurry = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p ↦ ((p.1 - p.2) ^ d / (d.factorial : ℝ)) • f p.2) by ext ⟨_, _⟩; simp [F, indicator]]
    refine (((hft.norm.comp_snd (volume.restrict (Ioc a t))).const_mul
      ((t - a) ^ d / (d.factorial : ℝ))).mono'
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        (p.1 - p.2) ^ d / (d.factorial : ℝ)).aestronglyMeasurable).smul
        hft.aestronglyMeasurable.comp_snd) ?_).indicator
      (measurableSet_le measurable_snd measurable_fst)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    change ‖((p.1 - p.2) ^ d / (d.factorial : ℝ)) • f p.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hfac, abs_pow]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr
        ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
         by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩) d) hfac.le) (norm_nonneg _)
  have hLHS : (∫ r in Ioc a t, ∫ x in Ioc a t, F r x) =
      ∫ r in Ioc a t, ∫ x in a..r, ((r - x) ^ d / (d.factorial : ℝ)) • f x :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hr.2,
        intervalIntegral.integral_of_le hr.1.le]
  have hRHS : (∫ x in Ioc a t, ∫ r in Ioc a t, F r x) =
      ∫ x in Ioc a t, ((t - x) ^ (d + 1) / ((d + 1).factorial : ℝ)) • f x :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [show (fun r ↦ F r x) = (Ici x).indicator (fun r ↦ ((r - x) ^ d / (d.factorial : ℝ)) • f x)
          by ext r; simp [F, indicator], setIntegral_indicator measurableSet_Ici,
        show Ioc a t ∩ Ici x = Icc x t by
          ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans_le h1, h2⟩, h1⟩⟩,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx.2,
        intervalIntegral.integral_smul_const, integral_pow_sub_div_factorial]
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    ← hLHS, MeasureTheory.integral_integral_swap hF_int, hRHS]

private lemma continuousOn_taylorRemainder [CompleteSpace E] (hab : a ≤ b) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc a b) volume) (d : ℕ) :
    ContinuousOn (fun t ↦ ∫ x in a..t, ((t - x) ^ d / (d.factorial : ℝ)) • f x) (Icc a b) := by
  induction d with
  | zero =>
    have hint : IntegrableOn f (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact hf.congr_set_ae Ioc_ae_eq_Icc.symm
    have h : ContinuousOn (fun t ↦ ∫ x in a..t, f x) (Icc a b) := by
      simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint
    simpa using h
  | succ d ih =>
    have hint : IntegrableOn (fun r ↦ ∫ x in a..r, ((r - x) ^ d / (d.factorial : ℝ)) • f x)
        (uIcc a b) volume := by rw [uIcc_of_le hab]; exact ih.integrableOn_Icc
    have hcont : ContinuousOn (fun t ↦ ∫ r in a..t,
        ∫ x in a..r, ((r - x) ^ d / (d.factorial : ℝ)) • f x) (Icc a b) := by
      simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint
    exact hcont.congr fun t ht ↦ (integral_integral_pow_sub_smul hf d ht).symm

/-- Continuity of every reconstructed derivative `u.derivK k` on `[a, b]`. -/
theorem continuousOn_derivK [CompleteSpace E] (hab : a ≤ b) (u : IntervalHm a b m E) (k : ℕ) :
    ContinuousOn (u.derivK k) (Icc a b) := by
  by_cases hk : k < m
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ ∑ j : Fin m with k ≤ j.val,
        ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) • u.jetA j).continuousOn.add
      (continuousOn_taylorRemainder hab u.integrableOn_derivM (m - 1 - k))).congr fun t _ ↦
        u.derivK_eq_taylor hk t
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : E)) (Icc a b)).congr
      fun t _ ↦ by simp [derivK, hk]

/-- Continuity of `u.eval` on `[a, b]`. -/
theorem continuousOn_eval [CompleteSpace E] (hab : a ≤ b) (u : IntervalHm a b m E) :
    ContinuousOn u.eval (Icc a b) := u.continuousOn_derivK hab 0

/-- Integral recursion `u.derivK k t = u.jetA k + ∫ r in a..t, u.derivK (k + 1) r` on `[a, b]`. -/
theorem derivK_lt_pred [CompleteSpace E] (hab : a ≤ b) (u : IntervalHm a b m E) {k : ℕ}
    (hk : k + 1 < m) {t : ℝ} (ht : t ∈ Icc a b) :
    u.derivK k t = u.jetA ⟨k, by omega⟩ + ∫ r in a..t, u.derivK (k + 1) r := by
  simp_rw [u.derivK_eq_taylor hk]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable a t)
      (((continuousOn_taylorRemainder hab u.integrableOn_derivM _).intervalIntegrable_of_Icc
        (μ := volume) hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))),
    intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable ..,
    integral_integral_pow_sub_smul u.integrableOn_derivM _ ht,
    show m - 1 - (k + 1) + 1 = m - 1 - k by omega, u.derivK_eq_taylor (by omega), ← add_assoc]
  congr 1
  rw [show (∑ j : Fin m with k + 1 ≤ j.val, ∫ r in a..t, ((r - a) ^ (j.val - (k + 1)) /
        ((j.val - (k + 1)).factorial : ℝ)) • u.jetA j) = ∑ j : Fin m with k + 1 ≤ j.val,
        ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) • u.jetA j from
      Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2
        rw [intervalIntegral.integral_smul_const, integral_pow_sub_div_factorial,
          show j.val - (k + 1) + 1 = j.val - k by omega],
    show (Finset.univ.filter fun j : Fin m ↦ k ≤ j.val) =
      insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin m ↦ k + 1 ≤ j.val) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.sum_insert (by simp)]
  simp

/-- Fundamental Theorem of Calculus on `[a, b]` for `u.derivK k` (`k + 1 < m`). -/
theorem hasDerivWithinAt_derivK [CompleteSpace E] (hab : a ≤ b) (u : IntervalHm a b m E) {k : ℕ}
    (hk : k + 1 < m) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (u.derivK k) (u.derivK (k + 1) t) (Icc a b) t := by
  let _ : Fact (t ∈ Icc a b) := ⟨ht⟩; have hc := u.continuousOn_derivK hab (k + 1)
  have hsum := (hasDerivWithinAt_const t (Icc a b) (u.jetA ⟨k, by omega⟩)).add
    (intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc.continuousWithinAt ht))
  rw [zero_add] at hsum
  exact hsum.congr (fun _ hr ↦ u.derivK_lt_pred hab hk hr) (u.derivK_lt_pred hab hk ht)

/-- Fundamental Theorem of Calculus on `(a, b)` for `u.derivK k` (`k + 1 < m`). -/
theorem hasDerivAt_derivK [CompleteSpace E] (hab : a ≤ b) (u : IntervalHm a b m E) {k : ℕ}
    (hk : k + 1 < m) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (u.derivK k) (u.derivK (k + 1) t) t :=
  (u.hasDerivWithinAt_derivK hab hk (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Calculus

section Bridges

/-- Linear isometry equivalence between `IntervalHm a b 2 E` and `IntervalH2 a b E`. -/
def equivIntervalH2 (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IntervalHm a b 2 E ≃ₗᵢ[ℝ] IntervalH2 a b E where
  toFun u := ⟨u.jetA 0, u.jetA 1, u.derivM⟩; invFun v := ⟨![v.valA, v.derivA], v.deriv2⟩
  left_inv u := IntervalHm.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' u := by
    change ‖(⟨u.jetA 0, u.jetA 1, u.derivM⟩ : IntervalH2 a b E)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IntervalH2.norm_sq_eq, norm_sq_eq,
      Fin.sum_univ_two]

variable {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem equivIntervalH2_deriv1 (u : IntervalHm a b 2 E) (t : ℝ) :
    (equivIntervalH2 a b E u).deriv1 t = u.derivK 1 t := by
  rw [IntervalH2.deriv1_def, u.derivK_pred (by norm_num : 1 ≤ 2)]; rfl

theorem equivIntervalH2_eval [CompleteSpace E] (hab : a ≤ b) (u : IntervalHm a b 2 E) {t : ℝ}
    (ht : t ∈ Icc a b) : (equivIntervalH2 a b E u).eval t = u.eval t := by
  rw [IntervalH2.eval_def, eval, u.derivK_lt_pred hab (by norm_num : 0 + 1 < 2) ht]
  simp_rw [equivIntervalH2_deriv1]; rfl

/-- Canonical embedding of a $C^m([a, b]; E)$ function into `IntervalHm a b m E`. -/
def ofContDiff (hab : a < b) (f : ℝ → E) (hf : ContDiffOn ℝ m f (Icc a b)) :
    IntervalHm a b m E :=
  ⟨fun j ↦ iteratedDerivWithin j.val f (Icc a b) a,
    (memLp_of_continuousOn_Icc
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))).toLp _⟩

/-- Reconstructed derivatives of `ofContDiff hab f hf` equal `iteratedDerivWithin` on `[a, b]`. -/
theorem ofContDiff_derivK [CompleteSpace E] (hab : a < b) (f : ℝ → E)
    (hf : ContDiffOn ℝ m f (Icc a b)) {k : ℕ} (hk : k < m) {t : ℝ} (ht : t ∈ Icc a b) :
    (ofContDiff hab f hf).derivK k t = iteratedDerivWithin k f (Icc a b) t := by
  have huniq := uniqueDiffOn_Icc hab
  suffices ∀ n k, m - k = n → k < m → ∀ {t : ℝ}, t ∈ Icc a b →
      (ofContDiff hab f hf).derivK k t = iteratedDerivWithin k f (Icc a b) t
    from this (m - k) k rfl hk ht
  intro n; induction n with
  | zero => intro _ _ _; omega
  | succ n ih =>
    intro k _ hk t ht
    have hftc : ∫ s in a..t, iteratedDerivWithin (k + 1) f (Icc a b) s =
        iteratedDerivWithin k f (Icc a b) t - iteratedDerivWithin k f (Icc a b) a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk.le) huniq).mono
          (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ by
          have hd := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) huniq s
            (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
          rwa [← iteratedDerivWithin_succ] at hd)
        (((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast (show k + 1 ≤ m by omega))
          huniq).intervalIntegrable_of_Icc hab.le).mono_set
          (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
    by_cases hk1 : k + 1 < m
    · rw [(ofContDiff hab f hf).derivK_lt_pred hab.le hk1 ht]
      change iteratedDerivWithin k f (Icc a b) a +
        ∫ r in a..t, (ofContDiff hab f hf).derivK (k + 1) r = _
      have hc : (∫ r in a..t, (ofContDiff hab f hf).derivK (k + 1) r) =
          ∫ s in a..t, iteratedDerivWithin (k + 1) f (Icc a b) s :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
          rw [uIoc_of_le ht.1] at hr; exact ih (k + 1) (by omega) hk1 ⟨hr.1.le, hr.2.trans ht.2⟩)
      rw [hc, hftc, add_sub_cancel]
    · have hkm : k = m - 1 := by omega
      subst hkm; rw [(ofContDiff hab f hf).derivK_pred (by omega)]
      rw [show m - 1 + 1 = m by omega] at hftc
      have hmem := memLp_of_continuousOn_Icc (hf.continuousOn_iteratedDerivWithin le_rfl huniq)
      change iteratedDerivWithin (m - 1) f (Icc a b) a + ∫ x in a..t, (hmem.toLp _) x = _
      rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioc ht hmem.coeFn_toLp),
        hftc, add_sub_cancel]

/-- Reconstructed evaluation of `ofContDiff hab f hf` equals `f` on `[a, b]` (`m ≥ 1`). -/
theorem ofContDiff_eval [CompleteSpace E] (hm : 1 ≤ m) (hab : a < b) (f : ℝ → E)
    (hf : ContDiffOn ℝ m f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    (ofContDiff hab f hf).eval t = f t := by simpa [eval] using ofContDiff_derivK hab f hf hm ht

/-- Classical Sobolev $W^{m,2}(a, b; E)$ inner product on `IntervalHm a b m E`. -/
def sobolevInner (u v : IntervalHm a b m E) : ℝ :=
  (∑ k : Fin m, ∫ t in Ioc a b, ⟪u.derivK k.val t, v.derivK k.val t⟫_ℝ) + ⟪u.derivM, v.derivM⟫_ℝ

/-- Classical Sobolev $W^{m,2}(a, b; E)$ norm on `IntervalHm a b m E`. -/
def sobolevNorm (u : IntervalHm a b m E) : ℝ :=
  Real.sqrt ((∑ k : Fin m, ∫ t in Ioc a b, ‖u.derivK k.val t‖ ^ 2) + ‖u.derivM‖ ^ 2)

theorem sobolevNorm_sq (u : IntervalHm a b m E) :
    u.sobolevNorm ^ 2 = (∑ k : Fin m, ∫ t in Ioc a b, ‖u.derivK k.val t‖ ^ 2) + ‖u.derivM‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) (sq_nonneg _))

theorem sobolevInner_self (u : IntervalHm a b m E) : u.sobolevInner u = u.sobolevNorm ^ 2 := by
  rw [sobolevInner, sobolevNorm_sq, real_inner_self_eq_norm_sq]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma norm_derivK_le (hab : a ≤ b) (u : IntervalHm a b m E) {k : ℕ} (hk : k < m)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u.derivK k t‖ ≤ ((∑ j : Fin m with k ≤
      j.val, (b - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) +
      ((b - a) ^ (m - 1 - k) / ((m - 1 - k).factorial : ℝ)) * Real.sqrt (b - a)) * ‖u‖ := by
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab; have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hpoly : ‖∑ j : Fin m with k ≤ j.val,
      ((t - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) • u.jetA j‖ ≤
      (∑ j : Fin m with k ≤ j.val, (b - a) ^ (j.val - k) / ((j.val - k).factorial : ℝ)) * ‖u‖ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
      have hfac : (0 : ℝ) < ((j.val - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hta (sub_le_sub_right ht.2 a) _) hfac.le)
        (u.norm_jetA_le j) (norm_nonneg _) (by positivity)).trans_eq (Finset.sum_mul ..).symm
  rw [u.derivK_eq_taylor hk t, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hpoly ((u.norm_taylorRemainder_le hab _ ht).trans
    (mul_le_mul_of_nonneg_left u.norm_derivM_le (by positivity))))

/-- Continuous linear point-evaluation map $u \mapsto u(t)$ on `IntervalHm a b m E`. -/
def evalCLM (hab : a ≤ b) (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Icc a b) :
    IntervalHm a b m E →L[ℝ] E :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.eval t, fun u v ↦ derivK_add u v 0 ht⟩, fun c u ↦ derivK_smul c u 0 ht⟩
    ((∑ j : Fin m, (b - a) ^ j.val / (j.val.factorial : ℝ)) +
      ((b - a) ^ (m - 1) / ((m - 1).factorial : ℝ)) * Real.sqrt (b - a)) fun u ↦ by
      simpa [eval] using u.norm_derivK_le hab hm ht

@[simp, grind =] theorem evalCLM_apply (hab : a ≤ b) (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Icc a b)
    (u : IntervalHm a b m E) : evalCLM hab hm t ht u = u.eval t := rfl

/-- Two-sided norm equivalence between `‖·‖` and `sobolevNorm` on `IntervalHm a b m E` (`a < b`). -/
theorem sobolevNorm_equiv [CompleteSpace E] (hab : a < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : IntervalHm a b m E,
      c₁ * ‖u‖ ≤ u.sobolevNorm ∧ u.sobolevNorm ≤ c₂ * ‖u‖ := by
  set L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hab
  have hlo : ∀ u : IntervalHm a b m E, ‖u‖ ^ 2 ≤ (2 / L + 2 * L + 1) * u.sobolevNorm ^ 2 := by
    intro u; rw [u.norm_sq_eq, u.sobolevNorm_sq]
    let I : ℕ → ℝ := fun k ↦ if k < m then ∫ t in Ioc a b, ‖u.derivK k t‖ ^ 2 else ‖u.derivM‖ ^ 2
    have hstep : ∀ k : Fin m, ‖u.jetA k‖ ^ 2 ≤ (2 / L) * I k.val + 2 * L * I (k.val + 1) :=
      fun k ↦ by
      simpa only [I, k.isLt, ite_true] using
        (setIntegral_sq_step_bounds hab (u.continuousOn_derivK hab.le k.val) (c := u.jetA k)
          (B := I (k.val + 1)) fun x hx ↦ by
            dsimp only [I]; split_ifs with hk1
            · rw [u.derivK_lt_pred hab.le hk1 (Ioc_subset_Icc_self hx), add_sub_cancel_left]
              exact norm_intervalIntegral_sq_le hab.le (u.continuousOn_derivK hab.le (k.val + 1))
                (Ioc_subset_Icc_self hx)
            · have hkm : k.val = m - 1 := by omega
              rw [hkm, u.derivK_pred (by omega), congrArg u.jetA (Fin.ext hkm.symm),
                add_sub_cancel_left]
              have hn := u.norm_taylorRemainder_le hab.le 0 (Ioc_subset_Icc_self hx)
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_mul]
                at hn
              calc _ ≤ (Real.sqrt L * ‖u.derivM‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
                _ = L * ‖u.derivM‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hL.le]).2
    have hshift : ∑ k : Fin m, I (k.val + 1) ≤ (∑ k : Fin m, I k.val) + ‖u.derivM‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ I (k + 1)), Fin.sum_univ_eq_sum_range I]
      have h1 := Finset.sum_range_succ' I m; have h2 := Finset.sum_range_succ I m
      have h0 : 0 ≤ I 0 := by
        dsimp only [I]; split_ifs
        · exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
        · exact sq_nonneg _
      have hIm : I m = ‖u.derivM‖ ^ 2 := by simp [I]
      linarith
    have hsumI : ∑ k : Fin m, I k.val = ∑ k : Fin m, ∫ t in Ioc a b, ‖u.derivK k.val t‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [I, k.isLt]
    have hsum_step : ∑ k : Fin m, ‖u.jetA k‖ ^ 2 ≤
        (2 / L) * (∑ k : Fin m, I k.val) + 2 * L * ∑ k : Fin m, I (k.val + 1) :=
      (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq <| by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hInn : 0 ≤ ∑ k : Fin m, I k.val := by
      rw [hsumI]; exact Finset.sum_nonneg fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    rw [← hsumI]; nlinarith [sq_nonneg ‖u.derivM‖, div_pos (by norm_num : (0 : ℝ) < 2) hL]
  let C : Fin m → ℝ := fun k ↦
    (∑ j : Fin m with k.val ≤ j.val, L ^ (j.val - k.val) / ((j.val - k.val).factorial : ℝ)) +
      (L ^ (m - 1 - k.val) / ((m - 1 - k.val).factorial : ℝ)) * Real.sqrt L
  set Cup : ℝ := L * (∑ k : Fin m, C k ^ 2) + 1; set Clo : ℝ := 2 / L + 2 * L + 1
  have hCup : 0 < Cup := by
    have : 0 ≤ ∑ k : Fin m, C k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; positivity
  have hClo : 0 < Clo := by positivity
  refine ⟨(Real.sqrt Clo)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hClo), Real.sqrt Cup,
    Real.sqrt_pos.mpr hCup, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hClo)]
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hClo.le]; exact hlo u)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · refine le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt hCup.le, u.sobolevNorm_sq]
      have hterm : ∀ k : Fin m, ∫ t in Ioc a b, ‖u.derivK k.val t‖ ^ 2 ≤ L * C k ^ 2 * ‖u‖ ^ 2 := by
        intro k
        have hint : IntegrableOn (fun t ↦ ‖u.derivK k.val t‖ ^ 2) (Ioc a b) volume :=
          (((u.continuousOn_derivK hab.le k.val).norm.pow 2).integrableOn_Icc).mono_set
            Ioc_subset_Icc_self
        have h := setIntegral_mono_on hint
          (integrableOn_const (C := (C k * ‖u‖) ^ 2) (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _)
            (u.norm_derivK_le hab.le k.isLt (Ioc_subset_Icc_self ht)) 2
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_pow] at h
        linarith
      have hsum : ∑ k : Fin m, ∫ t in Ioc a b, ‖u.derivK k.val t‖ ^ 2 ≤
          L * (∑ k : Fin m, C k ^ 2) * ‖u‖ ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq <| by rw [Finset.mul_sum, Finset.sum_mul]
      dsimp only [Cup]; linarith [pow_le_pow_left₀ (norm_nonneg _) u.norm_derivM_le 2])
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

end Bridges
end IntervalHm

namespace IntervalHm0
section Algebraic
variable {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
instance instAddCommGroup : AddCommGroup (IntervalHm0 a b m E) where
  zero := ⟨0⟩; add u v := ⟨u.derivM + v.derivM⟩
  neg u := ⟨-u.derivM⟩; sub u v := ⟨u.derivM - v.derivM⟩
  nsmul n u := ⟨n • u.derivM⟩; zsmul n u := ⟨n • u.derivM⟩
  add_assoc _ _ _ := IntervalHm0.ext (add_assoc ..); zero_add _ := IntervalHm0.ext (zero_add ..)
  add_zero _ := IntervalHm0.ext (add_zero ..)
  neg_add_cancel _ := IntervalHm0.ext (neg_add_cancel ..)
  add_comm _ _ := IntervalHm0.ext (add_comm ..)
  sub_eq_add_neg _ _ := IntervalHm0.ext (sub_eq_add_neg ..)
  nsmul_zero _ := IntervalHm0.ext (zero_nsmul ..); nsmul_succ _ _ := IntervalHm0.ext (succ_nsmul ..)
  zsmul_zero' _ := IntervalHm0.ext (zero_zsmul ..)
  zsmul_succ' _ _ := IntervalHm0.ext (SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' _ _ := IntervalHm0.ext (SubNegMonoid.zsmul_neg' ..)

variable [NormedSpace ℝ E]
instance instModule : Module ℝ (IntervalHm0 a b m E) where
  smul c u := ⟨c • u.derivM⟩
  one_smul _ := IntervalHm0.ext (one_smul ..); mul_smul _ _ _ := IntervalHm0.ext (mul_smul ..)
  smul_zero _ := IntervalHm0.ext (smul_zero ..); smul_add _ _ _ := IntervalHm0.ext (smul_add ..)
  add_smul _ _ _ := IntervalHm0.ext (add_smul ..); zero_smul _ := IntervalHm0.ext (zero_smul ..)

/-- Reconstructed evaluation on `IntervalHm0 a b m E` via its inclusion into `IntervalHm`. -/
def eval (u : IntervalHm0 a b m E) (t : ℝ) : E := (⟨0, u.derivM⟩ : IntervalHm a b m E).eval t
end Algebraic
section InnerProduct
/-- Hilbert-space inner product core on `IntervalHm0 a b m E` inherited from `L²(Ioc a b; E)`. -/
@[instance_reducible]
def innerCore (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace.Core ℝ (IntervalHm0 a b m E) where
  inner u v := ⟪u.derivM, v.derivM⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  add_left _ _ _ := inner_add_left _ _ _
  smul_left _ _ _ := by change ⟪_ • _, _⟫_ℝ = _; rw [real_inner_smul_left, conj_trivial]
  definite u hu := IntervalHm0.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp hu)

instance instNormedAddCommGroup {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NormedAddCommGroup (IntervalHm0 a b m E) :=
  (innerCore a b m E).toNormedAddCommGroup

instance instInnerProductSpace {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : InnerProductSpace ℝ (IntervalHm0 a b m E) :=
  InnerProductSpace.ofCore (innerCore a b m E).toCore

theorem inner_def {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : IntervalHm0 a b m E) : ⟪u, v⟫_ℝ = ⟪u.derivM, v.derivM⟫_ℝ := rfl

@[simp, grind =] theorem norm_eq {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : IntervalHm0 a b m E) : ‖u‖ = ‖u.derivM‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_def,
    real_inner_self_eq_norm_sq]

/-- Linear isometry equivalence `IntervalHm0 a b m E ≃ₗᵢ[ℝ] L²(Ioc a b; E)`. -/
def toLpEquiv (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IntervalHm0 a b m E ≃ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ioc a b)) where
  toFun u := u.derivM; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' u := (norm_eq u).symm

/-- Canonical isometric inclusion `IntervalHm0 a b m E →ₗᵢ[ℝ] IntervalHm a b m E`. -/
def toIntervalHm (a b : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IntervalHm0 a b m E →ₗᵢ[ℝ] IntervalHm a b m E where
  toLinearMap := ⟨⟨fun u ↦ ⟨0, u.derivM⟩, fun _ _ ↦ IntervalHm.ext (add_zero 0).symm rfl⟩,
    fun _ _ ↦ IntervalHm.ext (smul_zero _).symm rfl⟩
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IntervalHm.norm_sq_eq, norm_eq]; simp

instance instCompleteSpace {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CompleteSpace (IntervalHm0 a b m E) :=
  (completeSpace_congr (e := (toLpEquiv a b m E).toEquiv)
    ⟨(toLpEquiv a b m E).isometry.isUniformInducing, (toLpEquiv a b m E).injective⟩).mpr
    inferInstance

end InnerProduct
end IntervalHm0

/-! ### 3. Scalar Reproducing Kernel Hilbert Space Structure and Explicit Kernels -/

/-- Truncated positive-part power $(z)_+^k / k! = \max(z, 0)^k / k!$. -/
def posPartPow (k : ℕ) (z : ℝ) : ℝ := (max z 0) ^ k / (k.factorial : ℝ)

/-- Green's kernel slice $x \mapsto \mathbf{1}_{x \le t} (t - x)^{m - 1} / (m - 1)!$. -/
def greenSlice (m : ℕ) (t x : ℝ) : ℝ :=
  if x ≤ t then (t - x) ^ (m - 1) / ((m - 1).factorial : ℝ) else 0

theorem greenSlice_eq_posPartPow {m : ℕ} (hm : 2 ≤ m) (t x : ℝ) :
    greenSlice m t x = posPartPow (m - 1) (t - x) := by
  unfold greenSlice posPartPow; split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), zero_pow (by omega), zero_div]

theorem memLp_greenSlice (a b : ℝ) (m : ℕ) (t : ℝ) :
    MemLp (greenSlice m t) 2 (volume.restrict (Ioc a b)) := by
  have := finiteMeasure_Ioc a b
  have hmeas : AEStronglyMeasurable (greenSlice m t) (volume.restrict (Ioc a b)) := by
    rw [show greenSlice m t = Set.indicator (Iic t)
      (fun x ↦ (t - x) ^ (m - 1) / ((m - 1).factorial : ℝ)) by ext x; simp [greenSlice, indicator]]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      (t - x) ^ (m - 1) / ((m - 1).factorial : ℝ)).aestronglyMeasurable.indicator measurableSet_Iic
  refine MemLp.of_bound hmeas ((max |t - a| |t - b|) ^ (m - 1) / ((m - 1).factorial : ℝ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold greenSlice; split_ifs with hxt
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hfac, abs_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by have := le_abs_self (-(t - b)); rw [abs_neg] at this
          linarith [le_max_right |t - a| |t - b|, hx.2],
       by linarith [le_abs_self (t - a), le_max_left |t - a| |t - b|, hx.1]⟩) _) hfac.le
  · rw [norm_zero]; positivity

/-- Zero-boundary order-$m$ Sobolev reproducing kernel
$K_0(t, s) = \int_a^b G_m(t, x) G_m(s, x)\,dx$. -/
def intervalHm0Kernel (a b : ℝ) (m : ℕ) (t s : ℝ) : ℝ :=
  ∫ x in Ioc a b, greenSlice m t x * greenSlice m s x

/-- When `m ≥ 2`, `intervalHm0Kernel` equals the integral of `posPartPow (m - 1)` products. -/
theorem intervalHm0Kernel_eq_posPartPow (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (t s : ℝ) :
    intervalHm0Kernel a b m t s =
      ∫ x in Ioc a b, posPartPow (m - 1) (t - x) * posPartPow (m - 1) (s - x) := by
  simp_rw [intervalHm0Kernel, greenSlice_eq_posPartPow hm]

/-- Full Kimeldorf--Wahba order-$m$ Sobolev reproducing kernel
$K(t, s) = \sum_{j=0}^{m-1} \frac{(t - a)^j (s - a)^j}{(j!)^2} + K_0(t, s)$. -/
def intervalHmKernel (a b : ℝ) (m : ℕ) (t s : ℝ) : ℝ :=
  (∑ j : Fin m, (t - a) ^ j.val * (s - a) ^ j.val / ((j.val.factorial : ℝ) ^ 2)) +
    intervalHm0Kernel a b m t s

/-- Explicit reproducing feature vector $k_{0, t} \in H^m_0(a, b; \mathbb{R})$ at $t$. -/
def intervalHm0Feature (a b : ℝ) (m : ℕ) (t : ℝ) : IntervalHm0 a b m ℝ :=
  ⟨(memLp_greenSlice a b m t).toLp _⟩

/-- Explicit reproducing feature vector $k_t \in H^m(a, b; \mathbb{R})$ at $t$. -/
def intervalHmFeature (a b : ℝ) (m : ℕ) (t : ℝ) : IntervalHm a b m ℝ :=
  ⟨fun j ↦ (t - a) ^ j.val / (j.val.factorial : ℝ), (memLp_greenSlice a b m t).toLp _⟩

/-- Reproducing property on `IntervalHm0 a b m ℝ`: $\langle u, k_{0, t} \rangle_{H^m_0} = u(t)$. -/
theorem inner_intervalHm0Feature_eq_eval {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (u : IntervalHm0 a b m ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪u, intervalHm0Feature a b m t⟫_ℝ = u.eval t := by
  rw [IntervalHm0.inner_def, intervalHm0Feature, L2.inner_def, IntervalHm0.eval,
    IntervalHm.eval_eq_taylor hm]
  simp only [Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]
  let f : ℝ → ℝ := u.derivM
  have hcongr : (fun x ↦ ⟪f x, ((memLp_greenSlice a b m t).toLp _ : ℝ → ℝ) x⟫_ℝ) =ᵐ[
      volume.restrict (Ioc a b)] (Iic t).indicator
        (fun x ↦ ((t - x) ^ (m - 1) / ((m - 1).factorial : ℝ)) * f x) :=
    (memLp_greenSlice a b m t).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial]; simp [greenSlice, Set.indicator]
  change (∫ x in Ioc a b, ⟪f x, ((memLp_greenSlice a b m t).toLp _ : ℝ → ℝ) x⟫_ℝ) =
    ∫ x in a..t, (t - x) ^ (m - 1) / ((m - 1).factorial : ℝ) * f x
  rw [integral_congr_ae hcongr, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
    min_eq_right ht.2, intervalIntegral.integral_of_le ht.1]

/-- Evaluation of `intervalHm0Feature` recovers `intervalHm0Kernel`. -/
theorem intervalHm0Feature_eval {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) {t s : ℝ} (ht : t ∈ Icc a b) :
    (intervalHm0Feature a b m s).eval t = intervalHm0Kernel a b m t s := by
  rw [← inner_intervalHm0Feature_eq_eval hm (intervalHm0Feature a b m s) ht,
    IntervalHm0.inner_def, intervalHm0Feature, intervalHm0Feature, L2.inner_def, intervalHm0Kernel]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_greenSlice a b m s).coeFn_toLp,
    (memLp_greenSlice a b m t).coeFn_toLp] with _ hs ht'
  rw [hs, ht', RCLike.inner_apply, conj_trivial]

/-- Reproducing property on `IntervalHm a b m ℝ`: $\langle u, k_t \rangle_{H^m} = u(t)$. -/
theorem inner_intervalHmFeature_eq_eval {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (u : IntervalHm a b m ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪u, intervalHmFeature a b m t⟫_ℝ = u.eval t := by
  rw [IntervalHm.inner_def, u.eval_eq_taylor hm]
  have h1 : (∑ j : Fin m, ⟪u.jetA j, (intervalHmFeature a b m t).jetA j⟫_ℝ) =
      ∑ j : Fin m, ((t - a) ^ j.val / (j.val.factorial : ℝ)) • u.jetA j :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [intervalHmFeature, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have h0 := inner_intervalHm0Feature_eq_eval hm (⟨u.derivM⟩ : IntervalHm0 a b m ℝ) ht
  rw [IntervalHm0.inner_def, IntervalHm0.eval, IntervalHm.eval_eq_taylor hm] at h0
  rw [h1]; congr 1; simpa [intervalHmFeature, intervalHm0Feature] using h0

/-- Evaluation of `intervalHmFeature` recovers `intervalHmKernel`. -/
theorem intervalHmFeature_eval {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) {t s : ℝ} (ht : t ∈ Icc a b) :
    (intervalHmFeature a b m s).eval t = intervalHmKernel a b m t s := by
  rw [← inner_intervalHmFeature_eq_eval hm (intervalHmFeature a b m s) ht,
    IntervalHm.inner_def, intervalHmKernel]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [intervalHmFeature, RCLike.inner_apply, conj_trivial]; ring
  · have h0 := intervalHm0Feature_eval (a := a) (b := b) (m := m) hm (s := s) ht
    rwa [← inner_intervalHm0Feature_eq_eval hm (intervalHm0Feature a b m s) ht] at h0

/-- Uniqueness of reconstructed functions on `[a, b]` (`a < b`, `1 ≤ m`). -/
theorem IntervalHm.eq_zero_of_eval_eq_zero {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m)
    {u : IntervalHm a b m ℝ} (h : ∀ t ∈ Icc a b, u.eval t = 0) : u = 0 := by
  have hdz : ∀ k, k < m → ∀ t ∈ Icc a b, u.derivK k t = 0 := by
    intro k; induction k with
    | zero => intro _ t ht; exact h t ht
    | succ k ih =>
      intro hk1 t ht
      exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ (u.hasDerivWithinAt_derivK hab.le hk1 ht)
        ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr
          (fun r hr ↦ ih (by omega) r hr) (ih (by omega) t ht))
  have hjet : u.jetA = 0 := funext fun j ↦ by
    rw [← u.derivK_left j.isLt]; exact hdz j.val j.isLt a ⟨le_rfl, hab.le⟩
  have hint0 : ∀ t ∈ Icc a b, ∫ x in a..t, (u.derivM : ℝ → ℝ) x = 0 := fun t ht ↦ by
    have h1 := hdz (m - 1) (by omega) t ht
    rw [u.derivK_pred hm, hjet, Pi.zero_apply, zero_add] at h1; exact h1
  let f : ℝ → ℝ := u.derivM
  have hdm : f =ᵐ[volume.restrict (Ioc a b)] 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(u.intervalIntegrable_derivM hab.le).ae_hasDerivAt_integral] with t ht hmem
    exact (ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hmem) a
      (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with s hs; exact hint0 s hs)
  exact IntervalHm.ext hjet (Lp.ext (hdm.trans (Lp.coeFn_zero ℝ 2 _).symm))

/-- `RKHS` instance on `IntervalHm a b m ℝ` over `Set.Icc a b` (`a < b`, `1 ≤ m`). -/
instance IntervalHm.instRKHS (a b : ℝ) (m : ℕ) [Fact (a < b)] [Fact (1 ≤ m)] :
    RKHS ℝ (IntervalHm a b m ℝ) (Icc a b) ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    IntervalHm.evalCLM (Fact.out : a < b).le Fact.out x.val x.property
  coeCLM_injective := fun u v huv ↦ sub_eq_zero.mp <|
    IntervalHm.eq_zero_of_eval_eq_zero Fact.out Fact.out fun t ht ↦ by
      rw [IntervalHm.eval_sub u v ht, sub_eq_zero]; exact congrFun huv ⟨t, ht⟩

/-- `RKHS` instance on `IntervalHm0 a b m ℝ` over `Set.Icc a b` (`a < b`, `1 ≤ m`). -/
instance IntervalHm0.instRKHS (a b : ℝ) (m : ℕ) [Fact (a < b)] [Fact (1 ≤ m)] :
    RKHS ℝ (IntervalHm0 a b m ℝ) (Icc a b) ℝ where
  coeCLM := (RKHS.coeCLM ℝ (H := IntervalHm a b m ℝ)).comp
    (IntervalHm0.toIntervalHm a b m ℝ).toContinuousLinearMap
  coeCLM_injective := (RKHS.coeCLM_injective (𝕜 := ℝ) (H := IntervalHm a b m ℝ)).comp
    (IntervalHm0.toIntervalHm a b m ℝ).injective

/-- Identification of `RKHS.kerFun` on `IntervalHm a b m ℝ` with `intervalHmFeature`. -/
theorem kerFun_intervalHm_one (a b : ℝ) (m : ℕ) [Fact (a < b)] [Fact (1 ≤ m)] (x : Icc a b) :
    RKHS.kerFun (IntervalHm a b m ℝ) x (1 : ℝ) = intervalHmFeature a b m x.val :=
  ext_inner_left ℝ fun u ↦ by
    rw [RKHS.inner_kerFun, inner_intervalHmFeature_eq_eval Fact.out u x.property]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]; rfl

/-- Identification of `RKHS.kernel` on `IntervalHm a b m ℝ` with `intervalHmKernel`. -/
theorem kernel_intervalHm_one (a b : ℝ) (m : ℕ) [Fact (a < b)] [Fact (1 ≤ m)] (x y : Icc a b) :
    RKHS.kernel (IntervalHm a b m ℝ) x y (1 : ℝ) = intervalHmKernel a b m x.val y.val := by
  rw [← RKHS.kerFun_apply,
    kerFun_intervalHm_one a b m]; exact intervalHmFeature_eval Fact.out x.property

/-- Identification of `RKHS.kerFun` on `IntervalHm0 a b m ℝ` with `intervalHm0Feature`. -/
theorem kerFun_intervalHm0_one (a b : ℝ) (m : ℕ) [Fact (a < b)] [Fact (1 ≤ m)] (x : Icc a b) :
    RKHS.kerFun (IntervalHm0 a b m ℝ) x (1 : ℝ) = intervalHm0Feature a b m x.val :=
  ext_inner_left ℝ fun u ↦ by
    rw [RKHS.inner_kerFun, inner_intervalHm0Feature_eq_eval Fact.out u x.property]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]; rfl

/-- Identification of `RKHS.kernel` on `IntervalHm0 a b m ℝ` with `intervalHm0Kernel`. -/
theorem kernel_intervalHm0_one (a b : ℝ) (m : ℕ) [Fact (a < b)] [Fact (1 ≤ m)] (x y : Icc a b) :
    RKHS.kernel (IntervalHm0 a b m ℝ) x y (1 : ℝ) = intervalHm0Kernel a b m x.val y.val := by
  rw [← RKHS.kerFun_apply, kerFun_intervalHm0_one a b m]
  exact intervalHm0Feature_eval Fact.out x.property

/-- Under the equivalent classical Sobolev $W^{m,2}(a, b)$ inner product `sobolevInner`, every
point evaluation $u \mapsto u(t)$ ($t \in [a, b]$) admits a unique reproducing kernel representer
$k^{\mathrm{sob}}_t \in H^m(a, b; \mathbb{R})$. -/
theorem IntervalHm.existsUnique_sobolevInner_eq_eval {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃! k : IntervalHm a b m ℝ, ∀ u : IntervalHm a b m ℝ, u.sobolevInner k = u.eval t := by
  obtain ⟨c₁, hc₁, c₂, _, hequiv⟩ :=
    IntervalHm.sobolevNorm_equiv (a := a) (b := b) (m := m) (E := ℝ) hab
  have hmem (u : IntervalHm a b m ℝ) (k : Fin m) :=
    memLp_of_continuousOn_Icc (u.continuousOn_derivK hab.le k.val)
  let Φ₀ : IntervalHm a b m ℝ →ₗ[ℝ]
      WithLp 2 (PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume.restrict (Ioc a b))) ×
        Lp ℝ 2 (volume.restrict (Ioc a b))) :=
    { toFun := fun u ↦ WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ (hmem u k).toLp _), u.derivM)
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| funext fun k ↦ Lp.ext <| by
          change ((hmem (u + v) k).toLp _ : ℝ → ℝ) =ᵐ[_]
            (((hmem u k).toLp _ + (hmem v k).toLp _ : Lp ℝ 2 _) : ℝ → ℝ)
          filter_upwards [(hmem (u + v) k).coeFn_toLp, (hmem u k).coeFn_toLp,
            (hmem v k).coeFn_toLp, Lp.coeFn_add ((hmem u k).toLp _) ((hmem v k).toLp _),
            ae_restrict_mem measurableSet_Ioc] with x h1 h2 h3 h4 hx
          simpa only [h4, Pi.add_apply, h1, h2, h3] using
            IntervalHm.derivK_add u v k.val (Ioc_subset_Icc_self hx)) rfl
      map_smul' := fun r u ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| funext fun k ↦ Lp.ext <| by
          change ((hmem (r • u) k).toLp _ : ℝ → ℝ) =ᵐ[_]
            ((r • (hmem u k).toLp _ : Lp ℝ 2 _) : ℝ → ℝ)
          filter_upwards [(hmem (r • u) k).coeFn_toLp, (hmem u k).coeFn_toLp,
            Lp.coeFn_smul r ((hmem u k).toLp _),
            ae_restrict_mem measurableSet_Ioc] with x h1 h2 h3 hx
          simpa only [h3, Pi.smul_apply, h1, h2] using
            IntervalHm.derivK_smul r u k.val (Ioc_subset_Icc_self hx)) rfl }
  have hΦ_inner : ∀ u v : IntervalHm a b m ℝ, ⟪Φ₀ u, Φ₀ v⟫_ℝ = u.sobolevInner v := fun u v ↦ by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, IntervalHm.sobolevInner]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦
      l2_inner_toLp (u.continuousOn_derivK hab.le k.val) (v.continuousOn_derivK hab.le k.val))
  let Φ := Φ₀.mkContinuous c₂ fun u ↦ by
    have hnorm : ‖Φ₀ u‖ = u.sobolevNorm :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
        rw [← real_inner_self_eq_norm_sq, hΦ_inner, IntervalHm.sobolevInner_self]; rfl
    rw [hnorm]; exact (hequiv u).2
  let B := (innerSL ℝ).bilinearComp Φ Φ
  have hBeq : ∀ u v : IntervalHm a b m ℝ, B u v = u.sobolevInner v := fun u v ↦ hΦ_inner u v
  have hsym : ∀ u v : IntervalHm a b m ℝ, u.sobolevInner v = v.sobolevInner u := fun _ _ ↦ by
    simp only [IntervalHm.sobolevInner, real_inner_comm]
  have hcoerc : IsCoercive B := ⟨c₁ ^ 2, sq_pos_of_pos hc₁, fun u ↦ by
    change c₁ ^ 2 * ‖u‖ * ‖u‖ ≤ ⟪Φ₀ u, Φ₀ u⟫_ℝ; rw [hΦ_inner, IntervalHm.sobolevInner_self]
    nlinarith [pow_le_pow_left₀ (by positivity) (hequiv u).1 2]⟩
  obtain ⟨k, hk, huniq⟩ := hcoerc.existsUnique_forall_eq (IntervalHm.evalCLM hab.le hm t ht)
  exact ⟨k, fun u ↦ by rw [hsym, ← hBeq]; exact hk u,
    fun k' hk' ↦ huniq k' fun u ↦ by rw [hBeq, hsym]; exact hk' u⟩

/-! ### 4. Order-$m$ Smoothing Splines and Wahba--Duchon Kernel Representation -/
section OrderMSpline
/-- Polynomial element $t \mapsto \sum_{j < m} \frac{(t - a)^j}{j!} c_j$ in `IntervalHm a b m E`. -/
def IntervalHm.ofPoly {m : ℕ} {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (c : Fin m → E) :
    IntervalHm a b m E := ⟨c, 0⟩

theorem IntervalHm.ofPoly_eval {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hm : 1 ≤ m) (c : Fin m → E) {t : ℝ} (ht : t ∈ Icc a b) :
    (IntervalHm.ofPoly a b c).eval t =
      ∑ j : Fin m, ((t - a) ^ j.val / (j.val.factorial : ℝ)) • c j := by
  rw [IntervalHm.eval_eq_taylor hm, ofPoly,
    intervalIntegral.integral_congr_ae <|
      (IntervalHm.ae_uIoc_of_ae_Ioc ht (Lp.coeFn_zero E 2 _)).mono fun _ hx hmem ↦ by
        rw [hx hmem, Pi.zero_apply, smul_zero],
    intervalIntegral.integral_zero, add_zero]

section Objective
variable {a b : ℝ} {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Order-$m$ smoothing-spline objective on `IntervalHm a b m E`:
$J_\lambda(u) = \frac{1}{n} \sum_{i=1}^n \|u(t_i) - y_i\|^2 + \lambda \|u^{(m)}\|_{L^2}^2$. -/
def smoothingSplineHmObjective (t : Fin n → ℝ) (y : Fin n → E) (lam : ℝ)
    (u : IntervalHm a b m E) : ℝ :=
  (1 / (n : ℝ)) * (∑ i : Fin n, ‖u.eval (t i) - y i‖ ^ 2) + lam * ‖u.derivM‖ ^ 2

/-- Continuous symmetric bilinear form associated with `smoothingSplineHmObjective`. -/
def smoothingSplineHmBilin (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
    (lam : ℝ) : IntervalHm a b m E →L[ℝ] IntervalHm a b m E →L[ℝ] ℝ :=
  (1 / (n : ℝ)) • (∑ i : Fin n, (innerSL ℝ (E := E)).bilinearComp
      (IntervalHm.evalCLM hab hm (t i) (ht i)) (IntervalHm.evalCLM hab hm (t i) (ht i))) +
    lam • ((innerSL ℝ (E := Lp E 2 (volume.restrict (Ioc a b)))).bilinearComp
      (IntervalHm.derivMCLM a b m E) (IntervalHm.derivMCLM a b m E))

@[simp, grind =] theorem smoothingSplineHmBilin_apply (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (lam : ℝ) (u v : IntervalHm a b m E) :
    smoothingSplineHmBilin hab hm t ht lam u v =
      (1 / (n : ℝ)) * (∑ i : Fin n, ⟪u.eval (t i), v.eval (t i)⟫_ℝ) +
        lam * ⟪u.derivM, v.derivM⟫_ℝ := by
  simp only [smoothingSplineHmBilin, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, IntervalHm.evalCLM_apply,
    IntervalHm.derivMCLM_apply, smul_eq_mul]

private lemma jetA_eq_lagrange_sum {s : Fin m → ℝ} (hs : Function.Injective s) (a : ℝ)
    (c : Fin m → E) (j : Fin m) :
    c j = ∑ k : Fin m,
      ((j.val.factorial : ℝ) *
        ((Lagrange.basis Finset.univ (fun i : Fin m ↦ s i - a) k).coeff j.val)) •
        (∑ r : Fin m, ((s k - a) ^ r.val / (r.val.factorial : ℝ)) • c r) := by
  let L : Fin m → ℝ := fun k ↦ (Lagrange.basis Finset.univ (fun i : Fin m ↦ s i - a) k).coeff j.val
  have hbasis_id : ∀ r : Fin m,
      (∑ k : Fin m, ((s k - a) ^ r.val / (r.val.factorial : ℝ)) * L k) =
        if r = j then (j.val.factorial : ℝ)⁻¹ else 0 := fun r ↦ by
    let P : ℝ[X] := Polynomial.C ((r.val.factorial : ℝ)⁻¹) * Polynomial.X ^ r.val
    have hdeg : P.degree < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_C_mul_X_pow_le r.val _).trans_lt (Nat.cast_lt.mpr r.isLt)
    have hcoeff := congrArg (Polynomial.lcoeff ℝ j.val)
      (Lagrange.eq_interpolate (v := fun i : Fin m ↦ s i - a)
        (fun _ _ _ _ h ↦ hs (sub_left_inj.mp h)) hdeg)
    rw [Lagrange.interpolate_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply] at hcoeff
    have hLHS : P.coeff j.val = if r = j then (j.val.factorial : ℝ)⁻¹ else 0 := by
      rw [show P.coeff j.val = if j.val = r.val then (r.val.factorial : ℝ)⁻¹ else 0 by simp [P]]
      split_ifs with h1 h2 h2 <;>
        first | (subst h2; rfl) | (exfalso; exact h2 (Fin.ext h1.symm)) |
          (exfalso; exact h1 (congrArg Fin.val h2.symm)) | rfl
    rw [hLHS] at hcoeff; rw [hcoeff]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [P, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.coeff_C_mul, div_eq_mul_inv, mul_comm]
  have hfac : (j.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
  change c j = ∑ k : Fin m, ((j.val.factorial : ℝ) * L k) •
    ∑ r : Fin m, ((s k - a) ^ r.val / (r.val.factorial : ℝ)) • c r
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hinner : ∀ r : Fin m, (∑ k : Fin m, ((j.val.factorial : ℝ) * L k *
      ((s k - a) ^ r.val / (r.val.factorial : ℝ))) • c r) = (if r =
        j then (1 : ℝ) else 0) • c r := by
    intro r; rw [← Finset.sum_smul]; congr 1
    rw [show (∑ k : Fin m, (j.val.factorial : ℝ) * L k * ((s k -
      a) ^ r.val / (r.val.factorial : ℝ))) =
        (j.val.factorial : ℝ) * ∑ k : Fin m, ((s k - a) ^ r.val / (r.val.factorial : ℝ)) * L k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hbasis_id r]
    split_ifs <;> simp [hfac]
  simp_rw [hinner, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Coercivity of `smoothingSplineHmBilin`** for arbitrary real Hilbert space `E`, proved by
Lagrange interpolation on `m` distinct knots in `[a, b]`. -/
theorem isCoercive_smoothingSplineHmBilin (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) :
    IsCoercive (smoothingSplineHmBilin (E := E) hab hm t ht lam) := by
  obtain ⟨idx, hinj⟩ := hdistinct
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact (idx ⟨0, hm⟩).elim0)
  let s : Fin m → ℝ := t ∘ idx
  let Lc : Fin m → Fin m → ℝ := fun j k ↦
    (j.val.factorial : ℝ) * (Lagrange.basis Finset.univ (fun i : Fin m ↦ s i - a) k).coeff j.val
  let M_L : ℝ := ∑ j : Fin m, ∑ k : Fin m, |Lc j k| ^ 2
  let C_r : ℝ := ((b - a) ^ (m - 1) / ((m - 1).factorial : ℝ)) * Real.sqrt (b - a)
  have hML_nn : 0 ≤ M_L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCr_nn : 0 ≤ C_r := by have := sub_nonneg.mpr hab; positivity
  set K : ℝ := 2 * M_L * (n : ℝ) + (2 * (m : ℝ) * M_L * C_r ^ 2 + 1) / lam
  have hK : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ hK, smoothingSplineHmBilin_apply]
  simp_rw [real_inner_self_eq_norm_sq]
  set Bv : ℝ := (1 / (n : ℝ)) * (∑ i : Fin n, ‖u.eval (t i)‖ ^ 2) + lam * ‖u.derivM‖ ^ 2
  have hBeval : ∑ k : Fin m, ‖u.eval (s k)‖ ^ 2 ≤ (n : ℝ) * Bv := by
    have hsub : ∑ k : Fin m, ‖u.eval (t (idx k))‖ ^ 2 ≤ ∑ i : Fin n, ‖u.eval (t i)‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun i : Fin n ↦ ‖u.eval (t i)‖ ^ 2)
        fun _ _ _ _ h ↦ idx.injective h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have : (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖u.eval (t i)‖ ^ 2) =
        ∑ i : Fin n, ‖u.eval (t i)‖ ^ 2 := by field_simp [hn_pos.ne']
    have : 0 ≤ (n : ℝ) * (lam * ‖u.derivM‖ ^ 2) := by positivity
    dsimp only [s, Function.comp_apply, Bv] at *; linarith
  have hBdm : ‖u.derivM‖ ^ 2 ≤ Bv / lam := by
    rw [le_div_iff₀ hlam]
    have : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖u.eval (t i)‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [Bv]; linarith
  have hsum_p : ∑ k : Fin m, ‖∑ r : Fin m, ((s k -
    a) ^ r.val / (r.val.factorial : ℝ)) • u.jetA r‖ ^ 2 ≤
      2 * (∑ k : Fin m, ‖u.eval (s k)‖ ^ 2) + 2 * (m : ℝ) * C_r ^ 2 * ‖u.derivM‖ ^ 2 := by
    calc _ ≤ ∑ k : Fin m, (2 * ‖u.eval (s k)‖ ^ 2 + 2 * C_r ^ 2 * ‖u.derivM‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hnorm : ‖∑ r : Fin m, ((s k - a) ^ r.val / (r.val.factorial : ℝ)) • u.jetA r‖ ≤
                ‖u.eval (s k)‖ + C_r * ‖u.derivM‖ := by
              rw [show (∑ r : Fin m, ((s k - a) ^ r.val / (r.val.factorial : ℝ)) • u.jetA r) =
                u.eval (s k) - ∫ x in a..s k,
                  ((s k - x) ^ (m - 1) / ((m - 1).factorial : ℝ)) • (u.derivM : ℝ → E) x by
                rw [u.eval_eq_taylor hm (s k)]; abel]
              exact (norm_sub_le _ _).trans
                (add_le_add_right (u.norm_taylorRemainder_le hab (m - 1) (ht (idx k))) _)
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
              sq_nonneg (‖u.eval (s k)‖ - C_r * ‖u.derivM‖)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
  have hjet_bd : ∑ j : Fin m, ‖u.jetA j‖ ^ 2 ≤
      M_L * (2 * (∑ k : Fin m, ‖u.eval (s k)‖ ^ 2) + 2 * (m : ℝ) * C_r ^ 2 * ‖u.derivM‖ ^ 2) :=
    (Finset.sum_le_sum fun j _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (by
        rw [jetA_eq_lagrange_sum hinj a u.jetA j]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs])) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)).trans <|
      (Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_left hsum_p hML_nn)
  rw [u.norm_sq_eq]
  have := mul_le_mul_of_nonneg_left hBeval (by positivity : 0 ≤ 2 * M_L)
  have := mul_le_mul_of_nonneg_left hBdm (by positivity : 0 ≤ 2 * (m : ℝ) * M_L * C_r ^ 2 + 1)
  have : 2 * M_L * ((n : ℝ) * Bv) + (2 * (m : ℝ) * M_L * C_r ^ 2 + 1) * (Bv / lam) = K * Bv := by
    dsimp only [K]; ring
  linarith

variable [CompleteSpace E]

/-- Continuous linear map sending targets `y` to the smoothing-spline forcing functional. -/
def smoothingSplineHmRHSCLM (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) : (Fin n → E) →L[ℝ] StrongDual ℝ (IntervalHm a b m E) :=
  (1 / (n : ℝ)) • ∑ i : Fin n,
    ((ContinuousLinearMap.compL ℝ (IntervalHm a b m E) E ℝ).flip
      (IntervalHm.evalCLM hab hm (t i) (ht i))).comp
        ((innerSL ℝ (E := E)).comp (ContinuousLinearMap.proj i))

/-- Continuous linear data-to-minimizer map $y \mapsto \hat{u}_y$ on `IntervalHm a b m E`. -/
def smoothingSplineHmLinear (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
    (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) : (Fin n → E) →L[ℝ] IntervalHm a b m E :=
  (isCoercive_smoothingSplineHmBilin (E := E) hab hm t ht hdistinct hlam).solutionOfFunctional.comp
    (smoothingSplineHmRHSCLM hab hm t ht)

/-- Unique global minimizer of the order-$m$ smoothing-spline objective on `IntervalHm a b m E`. -/
def smoothingSplineHm (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
    (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → E) : IntervalHm a b m E :=
  smoothingSplineHmLinear hab hm t ht hdistinct hlam y

/-- Exact quadratic excess identity
$J_\lambda(u) - J_\lambda(\hat{u}) = B(u - \hat{u}, u - \hat{u})$. -/
theorem smoothingSplineHmObjective_sub_minimizer (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → E) (u : IntervalHm a b m E) :
    smoothingSplineHmObjective t y lam u -
        smoothingSplineHmObjective t y lam (smoothingSplineHm hab hm t ht hdistinct hlam y) =
      smoothingSplineHmBilin hab hm t ht lam
        (u - smoothingSplineHm hab hm t ht hdistinct hlam y)
        (u - smoothingSplineHm hab hm t ht hdistinct hlam y) := by
  set uStar := smoothingSplineHm hab hm t ht hdistinct hlam y; set d := u - uStar
  have hvar : (1 / (n : ℝ)) * (∑ i : Fin n, ⟪uStar.eval (t i), d.eval (t i)⟫_ℝ) +
      lam * ⟪uStar.derivM, d.derivM⟫_ℝ = (1 / (n : ℝ)) * ∑ i : Fin n, ⟪y i, d.eval (t i)⟫_ℝ := by
    have h0 := (isCoercive_smoothingSplineHmBilin (E := E) hab hm t ht hdistinct hlam
      ).apply_solutionOfFunctional_eq (smoothingSplineHmRHSCLM hab hm t ht y) d
    have hu : (isCoercive_smoothingSplineHmBilin (E := E) hab hm t ht hdistinct hlam
        ).solutionOfFunctional (smoothingSplineHmRHSCLM hab hm t ht y) = uStar := rfl
    rw [hu] at h0
    simpa only [smoothingSplineHmBilin_apply, smoothingSplineHmRHSCLM, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
      IntervalHm.evalCLM_apply, smul_eq_mul] using h0
  have hdata : ∀ i : Fin n, ‖u.eval (t i) - y i‖ ^ 2 - ‖uStar.eval (t i) - y i‖ ^ 2 =
      ‖d.eval (t i)‖ ^ 2 + 2 * ⟪uStar.eval (t i), d.eval (t i)⟫_ℝ - 2 * ⟪y i, d.eval (t i)⟫_ℝ :=
    fun i ↦ by
      rw [show u.eval (t i) - y i = (uStar.eval (t i) - y i) + d.eval (t i) by
          dsimp only [d]; rw [IntervalHm.eval_sub u uStar (ht i)]; abel,
        norm_add_sq_real, inner_sub_left, real_inner_comm (d.eval (t i)) (y i)]; ring
  have hdm : ‖u.derivM‖ ^ 2 - ‖uStar.derivM‖ ^ 2 =
      ‖d.derivM‖ ^ 2 + 2 * ⟪uStar.derivM, d.derivM⟫_ℝ := by
    rw [show u.derivM = uStar.derivM + d.derivM by dsimp only [d]; rw [IntervalHm.sub_derivM]; abel,
      norm_add_sq_real]; ring
  rw [smoothingSplineHmObjective, smoothingSplineHmObjective, smoothingSplineHmBilin_apply]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, hdm]
  simp_rw [hdata, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

private lemma isMinOn_smoothingSplineHm (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → E) :
    IsMinOn (smoothingSplineHmObjective t y lam) Set.univ
      (smoothingSplineHm hab hm t ht hdistinct hlam y) := fun u _ ↦ by
  change smoothingSplineHmObjective t y lam _ ≤ smoothingSplineHmObjective t y lam u
  linarith [smoothingSplineHmObjective_sub_minimizer hab hm t ht hdistinct hlam y u,
    (isCoercive_smoothingSplineHmBilin (E := E) hab hm t ht hdistinct hlam).apply_self_nonneg
      (u - smoothingSplineHm hab hm t ht hdistinct hlam y)]

/-- Combined existence and uniqueness of the order-$m$ smoothing spline on `IntervalHm a b m E`. -/
theorem existsUnique_isMinOn_smoothingSplineHmObjective (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → E) :
    ∃! u : IntervalHm a b m E, IsMinOn (smoothingSplineHmObjective t y lam) Set.univ u := by
  refine ⟨smoothingSplineHm hab hm t ht hdistinct hlam y,
    isMinOn_smoothingSplineHm hab hm t ht hdistinct hlam y, fun u hu ↦ ?_⟩
  by_contra hne; obtain ⟨c, hcpos, hle⟩ := isCoercive_smoothingSplineHmBilin (E := E) hab hm t ht
    hdistinct hlam
  have hd : 0 < ‖u - smoothingSplineHm hab hm t ht hdistinct hlam y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hBpos : 0 < smoothingSplineHmBilin hab hm t ht lam
      (u - smoothingSplineHm hab hm t ht hdistinct hlam y)
      (u - smoothingSplineHm hab hm t ht hdistinct hlam y) := lt_of_lt_of_le (by positivity) (hle _)
  have hmin : smoothingSplineHmObjective t y lam u ≤
      smoothingSplineHmObjective t y lam (smoothingSplineHm hab hm t ht hdistinct hlam y) :=
    hu (Set.mem_univ _)
  linarith [smoothingSplineHmObjective_sub_minimizer hab hm t ht hdistinct hlam y u]

/-- **Exact polynomial reproduction**: targets from a degree-$< m$ polynomial are recovered
exactly as `IntervalHm.ofPoly a b c`. -/
theorem smoothingSplineHm_ofPoly (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc a b) (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) (c : Fin m → E) :
    smoothingSplineHm hab hm t ht hdistinct hlam
        (fun i ↦ ∑ j : Fin m, ((t i - a) ^ j.val / (j.val.factorial : ℝ)) • c j) =
      IntervalHm.ofPoly a b c := by
  let y : Fin n → E := fun i ↦ ∑ j : Fin m, ((t i - a) ^ j.val / (j.val.factorial : ℝ)) • c j
  refine (existsUnique_isMinOn_smoothingSplineHmObjective (E := E) hab hm t ht hdistinct hlam
    y).unique (isMinOn_smoothingSplineHm hab hm t ht hdistinct hlam y) fun u _ ↦ ?_
  change smoothingSplineHmObjective t y lam (IntervalHm.ofPoly a b c) ≤
    smoothingSplineHmObjective t y lam u
  rw [show smoothingSplineHmObjective t y lam (IntervalHm.ofPoly a b c) = 0 by
    rw [smoothingSplineHmObjective, Finset.sum_eq_zero fun i _ ↦ by
      rw [IntervalHm.ofPoly_eval hm c (ht i), sub_self, norm_zero]; ring]
    change _ + lam * ‖(0 : Lp E 2 _)‖ ^ 2 = 0; rw [norm_zero]; ring]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hlam.le (sq_nonneg _))

end Objective

/-- **Wahba--Duchon polynomial-plus-kernel representation**: for scalar data
$y : \mathrm{Fin}\,n \to \mathbb{R}$, the unique order-$m$ smoothing spline $\hat{u}$ on
`IntervalHm a b m ℝ` satisfies
$\hat{u}(x) = \sum_{j = 0}^{m - 1} d_j (x - a)^j + \sum_{i = 0}^{n - 1} c_i K_0(x, t_i)$. -/
theorem exists_kernel_repr_smoothingSplineHm {a b : ℝ} {m n : ℕ} (hab : a ≤ b) (hm : 1 ≤ m)
    (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
    (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → ℝ) :
    ∃ (d : Fin m → ℝ) (c : Fin n → ℝ), ∀ x ∈ Icc a b,
      (smoothingSplineHm hab hm t ht hdistinct hlam y).eval x =
        (∑ j : Fin m, d j * (x - a) ^ j.val) +
          ∑ i : Fin n, c i * intervalHm0Kernel a b m x (t i) := by
  set u := smoothingSplineHm hab hm t ht hdistinct hlam y
  let u₀ : IntervalHm0 a b m ℝ := ⟨u.derivM⟩
  let V : Submodule ℝ (IntervalHm0 a b m ℝ) :=
    Submodule.span ℝ (Set.range fun i : Fin n ↦ intervalHm0Feature a b m (t i))
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hu₀_mem : u₀ ∈ V := by
    by_contra hnot
    let w₀ : IntervalHm0 a b m ℝ := V.starProjection u₀
    let w : IntervalHm a b m ℝ := ⟨u.jetA, w₀.derivM⟩
    have hw_lt : ‖w₀‖ < ‖u₀‖ := lt_of_le_of_ne (V.norm_starProjection_apply_le u₀) fun heq ↦
      hnot ((V.mem_iff_norm_starProjection u₀).mpr heq)
    have hw_eval : ∀ i : Fin n, w.eval (t i) = u.eval (t i) := fun i ↦ by
      have h0 : u₀.eval (t i) - w₀.eval (t i) = 0 := by
        rw [← inner_intervalHm0Feature_eq_eval hm u₀ (ht i),
          ← inner_intervalHm0Feature_eq_eval hm w₀ (ht i), ← inner_sub_left]
        exact V.starProjection_inner_eq_zero u₀ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hs : ∀ v : IntervalHm a b m ℝ, v.eval (t i) =
          (∑ j : Fin m, ((t i - a) ^ j.val / (j.val.factorial : ℝ)) • v.jetA j) +
            (⟨v.derivM⟩ : IntervalHm0 a b m ℝ).eval (t i) := fun v ↦ by
        rw [v.eval_eq_taylor hm, IntervalHm0.eval, IntervalHm.eval_eq_taylor hm]; simp
      have := hs u; have := hs w; dsimp only [w, u₀] at *; linarith
    have hobj_lt : smoothingSplineHmObjective t y lam w < smoothingSplineHmObjective t y lam u := by
      rw [smoothingSplineHmObjective, smoothingSplineHmObjective]; simp_rw [hw_eval]
      have hsq : ‖w.derivM‖ ^ 2 < ‖u.derivM‖ ^ 2 := by
        simpa [w, u₀, IntervalHm0.norm_eq] using
          pow_lt_pow_left₀ hw_lt (norm_nonneg w₀) (by norm_num : 2 ≠ 0)
      nlinarith
    exact hobj_lt.not_ge (isMinOn_smoothingSplineHm hab hm t ht hdistinct hlam y (Set.mem_univ w))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu₀_mem
  refine ⟨fun j ↦ u.jetA j / (j.val.factorial : ℝ), c, fun x hx ↦ ?_⟩
  rw [u.eval_eq_taylor hm]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; ring
  · rw [show (∫ r in a..x, ((x - r) ^ (m - 1) / ((m - 1).factorial : ℝ)) • (u.derivM : ℝ → ℝ) r) =
        u₀.eval x by rw [IntervalHm0.eval, IntervalHm.eval_eq_taylor hm]; simp [u₀],
      ← inner_intervalHm0Feature_eq_eval hm u₀ hx, ← hc, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [real_inner_smul_left, inner_intervalHm0Feature_eq_eval hm _ hx,
        intervalHm0Feature_eval hm hx]

/-- **Sharpness of the `m`-distinct-knots condition**: if `n < m` (`m ≥ 1`), the zero-data
objective admits a nonzero polynomial minimizer attaining `0` alongside `0`. -/
theorem not_unique_smoothingSplineHm_fewer_knots {a b : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hnm : n < m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b) {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : IntervalHm a b m ℝ, u ≠ 0 ∧
      smoothingSplineHmObjective t (fun _ ↦ (0 : ℝ)) lam u = 0 ∧
      IsMinOn (smoothingSplineHmObjective (a := a) (b := b) (m := m) t (fun _ ↦ (0 : ℝ)) lam)
        Set.univ u ∧
      IsMinOn (smoothingSplineHmObjective (a := a) (b := b) (m := m) t (fun _ ↦ (0 : ℝ)) lam)
        Set.univ 0 := by
  let P : ℝ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (t i - a))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    have h1 : ∀ i : Fin n, (Polynomial.X - Polynomial.C (t i - a)).natDegree = 1 :=
      fun i ↦ Polynomial.natDegree_X_sub_C (t i - a)
    simp_rw [h1]; simp
  let c : Fin m → ℝ := fun j ↦ (j.val.factorial : ℝ) * P.coeff j.val
  let u : IntervalHm a b m ℝ := IntervalHm.ofPoly a b c
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hcoeff := congrFun (congrArg IntervalHm.jetA h0) ⟨n, hnm⟩
    simp only [u, IntervalHm.ofPoly, IntervalHm.zero_jetA, Pi.zero_apply, c] at hcoeff
    rw [show P.coeff n = 1 by rw [← hP_deg]; exact hP_monic.leadingCoeff, mul_one] at hcoeff
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hcoeff
  have hu_eval : ∀ i : Fin n, u.eval (t i) = 0 := fun i ↦ by
    rw [IntervalHm.ofPoly_eval hm c (ht i),
      show (∑ j : Fin m, ((t i - a) ^ j.val / (j.val.factorial : ℝ)) • c j) = P.eval (t i - a) by
        rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hP_deg hnm), ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have hfac : (j.val.factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
          simp only [c, smul_eq_mul]; field_simp [hfac],
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hu_obj : smoothingSplineHmObjective t (fun _ ↦ (0 : ℝ)) lam u = 0 := by
    rw [smoothingSplineHmObjective, Finset.sum_eq_zero fun i _ ↦ by rw [hu_eval i]; simp]
    change _ + lam * ‖(0 : Lp ℝ 2 _)‖ ^ 2 = 0; rw [norm_zero]; ring
  have h0_obj :
      smoothingSplineHmObjective t (fun _ ↦ (0 : ℝ)) lam (0 : IntervalHm a b m ℝ) = 0 := by
    rw [smoothingSplineHmObjective, IntervalHm.zero_derivM, norm_zero,
      Finset.sum_eq_zero fun i _ ↦ by rw [IntervalHm.eval_zero (ht i)]; simp]; ring
  have hnn : ∀ v : IntervalHm a b m ℝ, 0 ≤ smoothingSplineHmObjective t (fun _ ↦ (0 : ℝ)) lam v :=
    fun _ ↦ add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hlam.le (sq_nonneg _))
  exact ⟨u, hu_ne, hu_obj, fun v _ ↦ hu_obj.symm ▸ hnn v, fun v _ ↦ h0_obj.symm ▸ hnn v⟩

end OrderMSpline
end SmoothingSpline
