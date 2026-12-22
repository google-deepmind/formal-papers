module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Derivative of the Hurwitz Zeta Function at Zero and Distribution Identities

This module establishes Lerch's 1887 formula for the derivative of the Hurwitz zeta function
$\zeta(s, x)$ at $s = 0$:
$$\left.\frac{\partial}{\partial s}\zeta(s, x)\right|_{s=0}
  = \log\Gamma(x) - \frac{1}{2}\log(2\pi) \qquad (x \in (0, 1]),$$
together with special-value evaluations at $s = 0$, the integer-step distribution identity
$\sum_{r=0}^{m-1} \zeta(s, (x + r)/m) = m^s \zeta(s, x)$ for $s \ne 1$, and reflection and
rational-point corollaries at $s = 0$.

## References

* Robert Reynolds, *Extended Watson-Harkins Sum*, arXiv:2302.01907 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace HurwitzZeta

/-! ### 1. Special value of `hurwitzZeta` at `s = 0` on `(0, 1)` -/

/-- Special value of the Hurwitz zeta function at $s = 0$ on the open unit interval:
for every $x \in (0, 1)$, `hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - x`. -/
theorem hurwitzZeta_apply_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - (x : ℂ) :=
  hurwitzZeta_apply_zero_of_mem_Ioc ⟨hx.1, hx.2.le⟩

/-! ### 2. Integer-step distribution identity -/

private def natDivModEquiv (m : ℕ) (hm : 0 < m) : ℕ × Fin m ≃ ℕ where
  toFun p := m * p.1 + p.2.val
  invFun n := ⟨n / m, ⟨n % m, Nat.mod_lt n hm⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨r, hr⟩⟩; ext
    · simp [Nat.mul_add_div hm, Nat.div_eq_of_lt hr]
    · simp [Nat.mod_eq_of_lt hr]
  right_inv n := Nat.div_add_mod n m

private lemma differentiableAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_hurwitzZeta_div_nat_of_one_lt_re {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {s : ℂ} (hs : 1 < s.re) :
    ∑ r ∈ Finset.range m,
        hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) s =
      (m : ℂ) ^ s * hurwitzZeta (x : UnitAddCircle) s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_pow_ne : (m : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm.ne'))
  have hfib : HasSum (fun k : ℕ ↦ ∑ r : Fin m, 1 / (((m * k + r.val : ℕ) : ℂ) + (x : ℂ)) ^ s)
      (hurwitzZeta (x : UnitAddCircle) s) :=
    ((natDivModEquiv m hm).hasSum_iff.mpr
      (hasSum_hurwitzZeta_of_one_lt_re ⟨hx.1.le, hx.2⟩ hs)).prod_fiberwise fun _ ↦ hasSum_fintype _
  have hterm : ∀ r : Fin m,
      HasSum (fun k : ℕ ↦ 1 / (((m * k + r.val : ℕ) : ℂ) + (x : ℂ)) ^ s)
        ((m : ℂ) ^ (-s) *
          hurwitzZeta (((x + (r.val : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) s) := by
    intro r
    have hxr : (x + (r.val : ℝ)) / (m : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity [hx.1], (div_le_one hm_pos).mpr ?_⟩
      have hr1 : (r.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast r.isLt
      linarith [hx.2]
    refine ((hasSum_hurwitzZeta_of_one_lt_re hxr hs).mul_left ((m : ℂ) ^ (-s))).congr_fun fun k ↦ ?_
    have hmul_real : ((m : ℕ) : ℝ) * ((k : ℝ) + (x + (r.val : ℝ)) / (m : ℝ)) =
        ((m * k + r.val : ℕ) : ℝ) + x := by push_cast; field_simp [hm_pos.ne']; ring
    have hcpow : (m : ℂ) ^ s * ((k : ℂ) + (((x + (r.val : ℝ)) / (m : ℝ) : ℝ) : ℂ)) ^ s =
        (((m * k + r.val : ℕ) : ℂ) + (x : ℂ)) ^ s := by
      have h := Complex.ofReal_mul_cpow (Nat.cast_nonneg m)
        ((((k : ℝ) + (x + (r.val : ℝ)) / (m : ℝ) : ℝ) : ℂ)) s
      have h1 : ((k : ℂ) + (((x + (r.val : ℝ)) / (m : ℝ) : ℝ) : ℂ)) =
          ((((k : ℝ) + (x + (r.val : ℝ)) / (m : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
      have h2 : (m : ℂ) = (((m : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, ← h]; congr 1; exact_mod_cast hmul_real
    rw [Complex.cpow_neg, ← hcpow]; field_simp [hm_pow_ne]
  have heq := (hasSum_sum fun r _ ↦ hterm r).unique hfib
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
    hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) s) m] at heq
  calc
    ∑ r ∈ Finset.range m, hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) s
      = (m : ℂ) ^ s * ((m : ℂ) ^ (-s) * ∑ r ∈ Finset.range m,
          hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) s) := by
          rw [← mul_assoc, Complex.cpow_neg, mul_inv_cancel₀ hm_pow_ne, one_mul]
    _ = (m : ℂ) ^ s * hurwitzZeta (x : UnitAddCircle) s := by rw [heq]

/-- **Distribution (multiplication) identity for the Hurwitz zeta function**: for every positive
integer $m \ge 1$, every $x \in (0, 1]$, and every $s \in \mathbb{C} \setminus \{1\}$,
$$\sum_{r=0}^{m-1} \zeta\!\left(s, \frac{x + r}{m}\right) = m^s\,\zeta(s, x).$$ -/
theorem sum_hurwitzZeta_div_nat {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) {s : ℂ} (hs : s ≠ 1) :
    ∑ r ∈ Finset.range m,
        hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) s =
      (m : ℂ) ^ s * hurwitzZeta (x : UnitAddCircle) s := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hU_conn : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (E := ℂ)
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have hf_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ r ∈ Finset.range m,
        hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) z) U :=
    fun z hz ↦ (differentiableAt_finset_sum (Finset.range m) _ z
      fun _ _ ↦ differentiableAt_hurwitzZeta _ hz).differentiableWithinAt
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hg_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (m : ℂ) ^ z * hurwitzZeta (x : UnitAddCircle) z) U :=
    fun z hz ↦ ((differentiable_id.const_cpow (Or.inl hm_ne) z).mul
      (differentiableAt_hurwitzZeta _ hz)).differentiableWithinAt
  have hev : (fun z : ℂ ↦ ∑ r ∈ Finset.range m,
        hurwitzZeta (((x + (r : ℝ)) / (m : ℝ) : ℝ) : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ (m : ℂ) ^ z * hurwitzZeta (x : UnitAddCircle) z) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp),
      fun _ hz ↦ sum_hurwitzZeta_div_nat_of_one_lt_re hm hx hz⟩
  exact (hf_diff.analyticOnNhd isOpen_ne).eqOn_of_preconnected_of_eventuallyEq
    (hg_diff.analyticOnNhd isOpen_ne) hU_conn (by simp [U]) hev hs

/-- Specialization of the distribution identity at $x = 1$: for every $m \ge 1$ and
$s \ne 1$, $\sum_{k=1}^{m} \zeta(s, k / m) = m^s\,\zeta(s)$. -/
theorem sum_hurwitzZeta_nat_div_eq {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : s ≠ 1) :
    ∑ k ∈ Finset.Icc 1 m,
        hurwitzZeta (((k : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) s =
      (m : ℂ) ^ s * riemannZeta s := by
  have h := sum_hurwitzZeta_div_nat hm ⟨zero_lt_one, le_rfl⟩ hs
  rw [show ((1 : ℝ) : UnitAddCircle) = 0 by simp, hurwitzZeta_zero] at h
  rw [← h, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by congr 2; push_cast; ring

/-! ### 3. Positive-real extension and second-order Euler--Maclaurin representation -/

private noncomputable def hurwitzZetaPos (x : ℝ) (s : ℂ) : ℂ :=
  hurwitzZeta (x : UnitAddCircle) s -
    ∑ k ∈ Finset.range (⌈x⌉₊ - 1), (((x - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s)

private lemma hurwitzZetaPos_eq_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (s : ℂ) :
    hurwitzZetaPos x s = hurwitzZeta (x : UnitAddCircle) s := by
  have hpos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx.1
  have hle : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx.2)
  simp [hurwitzZetaPos, show ⌈x⌉₊ - 1 = 0 by omega]

private lemma hurwitzZetaPos_shift {x : ℝ} (hx : 0 < x) (s : ℂ) :
    hurwitzZetaPos x s - hurwitzZetaPos (x + 1) s = ((x : ℂ)) ^ (-s) := by
  have hpos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hceil : ⌈x + 1⌉₊ - 1 = (⌈x⌉₊ - 1) + 1 := by rw [Nat.ceil_add_one hx.le]; omega
  simp only [hurwitzZetaPos, show ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) by simp,
    hceil, Finset.sum_range_succ']
  have hcongr : ∑ k ∈ Finset.range (⌈x⌉₊ - 1),
        (((x + 1 - ((k + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) =
      ∑ k ∈ Finset.range (⌈x⌉₊ - 1), (((x - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
  rw [hcongr, show (((x + 1 - ((0 : ℕ) : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) = ((x : ℂ)) ^ (-s) by
    congr 2; simp]
  ring

private lemma hasSum_hurwitzZetaPos_of_one_lt_re {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + (x : ℂ)) ^ s) (hurwitzZetaPos x s) := by
  set n : ℕ := ⌈x⌉₊ - 1
  have hpos : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hn_lt : (n : ℝ) < x := Nat.lt_ceil.mp (by omega)
  have hn_le : x ≤ (n : ℝ) + 1 :=
    (Nat.ceil_le.mp le_rfl).trans (by exact_mod_cast (by omega : ⌈x⌉₊ ≤ n + 1))
  set a : ℝ := x - (n : ℝ)
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcirc : (x : UnitAddCircle) = (a : UnitAddCircle) := by
    have hn0 : (((n : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩
    rw [show x = a + ((n : ℤ) : ℝ) by simp [a], QuotientAddGroup.mk_add, hn0, add_zero]
  have hsum := (hasSum_nat_add_iff' n).mpr (hasSum_hurwitzZeta_of_one_lt_re ha hs)
  rw [← hcirc] at hsum
  have hcongr_lhs : (fun k : ℕ ↦ 1 / (((k + n : ℕ) : ℂ) + (a : ℂ)) ^ s) =
      fun k : ℕ ↦ 1 / ((k : ℂ) + (x : ℂ)) ^ s := by ext k; congr 2; push_cast; simp [a]
  have hcongr_rhs : ∑ m ∈ Finset.range n, 1 / ((m : ℂ) + (a : ℂ)) ^ s =
      ∑ k ∈ Finset.range n, (((x - (k : ℝ) - 1 : ℝ) : ℂ)) ^ (-s) := by
    rw [← Finset.sum_range_reflect (fun m : ℕ ↦ 1 / ((m : ℂ) + (a : ℂ)) ^ s) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [Complex.cpow_neg, one_div]; congr 2
    have hsub_real : (((n - 1 - k : ℕ) : ℝ) + a) = x - (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp [a]; ring
    exact_mod_cast hsub_real
  rwa [hcongr_lhs, hcongr_rhs] at hsum

private lemma differentiableAt_hurwitzZetaPos {x : ℝ} {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (hurwitzZetaPos x) s := by
  refine (differentiableAt_hurwitzZeta (x : UnitAddCircle) hs).sub
    (differentiableAt_finset_sum (Finset.range (⌈x⌉₊ - 1)) _ s fun k hk ↦ ?_)
  have hk_lt : k < ⌈x⌉₊ - 1 := Finset.mem_range.mp hk
  have hk1_lt : ((k + 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by omega)
  have hbase_pos : 0 < x - (k : ℝ) - 1 := by push_cast at hk1_lt; linarith
  exact differentiable_id.neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hbase_pos.ne')) s

private noncomputable def binetKernel (t : ℝ) : ℝ :=
  Int.fract t ^ 2 - Int.fract t

private lemma binetKernel_nonpos (t : ℝ) : binetKernel t ≤ 0 := by
  dsimp [binetKernel]; nlinarith [Int.fract_nonneg t, Int.fract_lt_one t]

private lemma abs_binetKernel_le (t : ℝ) : |binetKernel t| ≤ 1 / 4 :=
  abs_le.mpr ⟨by dsimp [binetKernel]; nlinarith [sq_nonneg (Int.fract t - 1 / 2)],
    by linarith [binetKernel_nonpos t]⟩

private lemma measurable_binetKernel : Measurable binetKernel := by
  have hfl : Measurable (fun t : ℝ ↦ (⌊t⌋ : ℝ)) :=
    Monotone.measurable fun _ _ hab ↦ Int.cast_le.mpr (Int.floor_mono hab)
  have hfr : Measurable Int.fract := measurable_id.sub hfl
  exact (hfr.pow_const 2).sub hfr

private lemma continuousAt_ofReal_add_cpow_const {x t : ℝ} (htx : 0 < t + x) (w : ℂ) :
    ContinuousAt (fun r : ℝ ↦ (((r + x : ℝ) : ℂ)) ^ w) t :=
  (Complex.continuous_ofReal.continuousAt.comp
    (continuous_id.add continuous_const).continuousAt).cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.mpr htx)

private noncomputable def binetIntegral (x : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2)

private lemma integrableOn_binetIntegrand {x : ℝ} (_hx : 0 < x) {s : ℂ} (hs : -1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2)) (Ioi 0) := by
  refine ((integrableOn_add_rpow_Ioi_of_lt (a := -s.re - 2) (c := 0) (m := x)
    (by linarith) (by linarith)).const_mul (1 / 4)).mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ ↦ (((t + x : ℝ) : ℂ)) ^ (-s - 2)) (Ioi 0) :=
      fun t ht ↦ (continuousAt_ofReal_add_cpow_const
        (by linarith [mem_Ioi.mp ht]) _).continuousWithinAt
    exact (Complex.continuous_ofReal.measurable.comp
      measurable_binetKernel).aestronglyMeasurable.mul
      (hcont.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htx : 0 < t + x := by linarith [mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos htx]
    simp only [sub_re, neg_re]
    exact mul_le_mul_of_nonneg_right (abs_binetKernel_le t) (rpow_nonneg htx.le _)

private lemma hasDerivAt_ofReal_add_cpow {x t : ℝ} (htx : 0 < t + x) (w : ℂ) :
    HasDerivAt (fun r : ℝ ↦ (((r + x : ℝ) : ℂ)) ^ w)
      (w * (((t + x : ℝ) : ℂ)) ^ (w - 1)) t := by
  have hbase : HasDerivAt (fun r : ℝ ↦ (((r + x : ℝ) : ℂ))) 1 t := by
    simpa using ((hasDerivAt_id t).add_const x).ofReal_comp
  have hcp : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (((t + x : ℝ) : ℂ)) ^ (w - 1))
      (((t + x : ℝ) : ℂ)) := by
    simpa using (hasDerivAt_id (((t + x : ℝ) : ℂ))).cpow_const
      (Complex.ofReal_mem_slitPlane.mpr htx)
  simpa only [Function.comp_def, mul_one] using hcp.comp t hbase

private lemma abs_log_le_rpow {c y δ : ℝ} (hc : 0 < c) (hcy : c ≤ y) (hδ : 0 < δ) :
    |Real.log y| ≤ (|Real.log c| * c ^ (-δ) + c ^ (-δ) / δ) * y ^ δ := by
  have hy : 0 < y := lt_of_lt_of_le hc hcy
  have hlog_up : Real.log y ≤ Real.log c + (c ^ (-δ) / δ) * y ^ δ := by
    have h1 : Real.log y = Real.log c + Real.log (y / c) := by
      rw [← Real.log_mul hc.ne' (by positivity), mul_div_cancel₀ _ hc.ne']
    have h2 : Real.log (y / c) ≤ (y / c) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
    have h3 : (y / c) ^ δ / δ = (c ^ (-δ) / δ) * y ^ δ := by
      rw [Real.div_rpow hy.le hc.le, Real.rpow_neg hc.le]; ring
    linarith
  have hnonneg : 0 ≤ (c ^ (-δ) / δ) * y ^ δ := by positivity
  have hnegc : -|Real.log c| ≤ Real.log c := neg_abs_le (Real.log c)
  have hlow : Real.log c ≤ Real.log y := Real.log_le_log hc hcy
  have habs_le : |Real.log y| ≤ |Real.log c| + (c ^ (-δ) / δ) * y ^ δ :=
    abs_le.mpr ⟨by linarith, by linarith [le_abs_self (Real.log c)]⟩
  have h1_le : 1 ≤ c ^ (-δ) * y ^ δ := by
    calc (1 : ℝ) = c ^ (-δ) * c ^ δ := by
          rw [Real.rpow_neg hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc δ).ne']
      _ ≤ c ^ (-δ) * y ^ δ := by gcongr
  have h4 : |Real.log c| * 1 ≤ (|Real.log c| * c ^ (-δ)) * y ^ δ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)
  linarith

private lemma rpow_le_rpow_shift {c y a b δ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcy : c ≤ y)
    (hab_low : a - δ ≤ b) (hab_up : b ≤ a + δ) :
    y ^ (-b - 2) ≤ c ^ (-2 * δ) * y ^ (-(a - δ) - 2) := by
  have hy : 0 < y := lt_of_lt_of_le hc hcy
  have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hc).mpr hcy)
    (show -b - 2 ≤ -(a - δ) - 2 by linarith [hab_low])
  rw [Real.div_rpow hy.le hc.le, Real.div_rpow hy.le hc.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hc _)] at h1
  have hc_pow : c ^ (-b - 2) ≤ c ^ (-2 * δ) * c ^ (-(a - δ) - 2) := by
    calc c ^ (-b - 2) ≤ c ^ (-(a + δ) - 2) :=
          Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith [hab_up])
      _ = c ^ (-2 * δ + (-(a - δ) - 2)) := by congr 1; ring
      _ = c ^ (-2 * δ) * c ^ (-(a - δ) - 2) := Real.rpow_add hc _ _
  have h2 : y ^ (-(a - δ) - 2) * c ^ (-b - 2) ≤
      y ^ (-(a - δ) - 2) * (c ^ (-2 * δ) * c ^ (-(a - δ) - 2)) :=
    mul_le_mul_of_nonneg_left hc_pow (Real.rpow_nonneg hy.le _)
  have h3 : y ^ (-b - 2) * c ^ (-(a - δ) - 2) ≤
      (c ^ (-2 * δ) * y ^ (-(a - δ) - 2)) * c ^ (-(a - δ) - 2) := by linarith
  exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hc _)

private lemma differentiableAt_binetIntegral {x : ℝ} (hx : 0 < x) {s₀ : ℂ} (hs₀ : -1 / 2 < s₀.re) :
    DifferentiableAt ℂ (binetIntegral x) s₀ := by
  let δ : ℝ := (s₀.re + 1 / 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let c : ℝ := min 1 x
  have hc_pos : 0 < c := lt_min zero_lt_one hx
  let C : ℝ := (|Real.log c| * c ^ (-δ) + c ^ (-δ) / δ) * c ^ (-2 * δ)
  let bound : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * C * (t + x) ^ (-(s₀.re - 2 * δ) - 2)
  let F : ℂ → ℝ → ℂ := fun s t ↦ (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (binetKernel t : ℂ) * (-Complex.log (((t + x : ℝ) : ℂ)) * (((t + x : ℝ) : ℂ)) ^ (-s - 2))
  have hdiff_pt : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Metric.ball s₀ δ,
      HasDerivAt (fun z : ℂ ↦ F z t) (F' s t) s := by
    intro t ht s _
    have htx : 0 < t + x := by linarith [mem_Ioi.mp ht]
    have hexp : HasDerivAt (fun z : ℂ ↦ -z - 2) (-1) s := by
      simpa using ((hasDerivAt_id s).neg.sub_const (2 : ℂ))
    refine ((HasDerivAt.const_cpow hexp
      (Or.inl (Complex.ofReal_ne_zero.mpr htx.ne'))).const_mul (binetKernel t : ℂ)).congr_deriv ?_
    dsimp [F']; ring
  have hbound_pt : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ bound t := by
    intro t ht s hs
    have htx : 0 < t + x := by linarith [mem_Ioi.mp ht]
    have hct : c ≤ t + x := by linarith [mem_Ioi.mp ht, min_le_right 1 x]
    have habs : |s.re - s₀.re| < δ := (Complex.abs_re_le_norm (s - s₀)).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
    have hsplit : (t + x) ^ δ * (t + x) ^ (-(s₀.re - δ) - 2) =
        (t + x) ^ (-(s₀.re - 2 * δ) - 2) := by rw [← Real.rpow_add htx]; congr 1; ring
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, (Complex.ofReal_log htx.le).symm, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos htx]
    simp only [sub_re, neg_re]
    calc |binetKernel t| * (|Real.log (t + x)| * (t + x) ^ (-s.re - 2))
        ≤ (1 / 4 : ℝ) * (((|Real.log c| * c ^ (-δ) + c ^ (-δ) / δ) * (t + x) ^ δ) *
            (c ^ (-2 * δ) * (t + x) ^ (-(s₀.re - δ) - 2))) := by
          gcongr
          · exact abs_binetKernel_le t
          · exact abs_log_le_rpow hc_pos hct hδ
          · exact rpow_le_rpow_shift hc_pos (min_le_left 1 x) hct
              (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2])
      _ = (1 / 4 : ℝ) * C * ((t + x) ^ δ * (t + x) ^ (-(s₀.re - δ) - 2)) := by dsimp [C]; ring
      _ = (1 / 4 : ℝ) * C * (t + x) ^ (-(s₀.re - 2 * δ) - 2) := by rw [hsplit]
  have hmeas_F : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have habs : |s.re - s₀.re| < δ := (Complex.abs_re_le_norm (s - s₀)).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
    dsimp [δ] at habs
    exact (integrableOn_binetIntegrand hx (by linarith [(abs_lt.mp habs).1])).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ -((Real.log (t + x) : ℝ) : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s₀ - 2)) (Ioi 0) :=
      (Complex.continuous_ofReal.continuousOn.comp
        (Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ ne_of_gt (by dsimp; linarith [mem_Ioi.mp ht])) (mapsTo_univ _ _)).neg.mul
        fun t ht ↦ (continuousAt_ofReal_add_cpow_const
          (by linarith [mem_Ioi.mp ht]) _).continuousWithinAt
    refine AEStronglyMeasurable.congr
      ((Complex.continuous_ofReal.measurable.comp measurable_binetKernel).aestronglyMeasurable.mul
        (hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioi)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_)
    have htx : 0 < t + x := by linarith [mem_Ioi.mp ht]
    dsimp [F']; rw [(Complex.ofReal_log htx.le).symm]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hmeas_F (integrableOn_binetIntegrand hx hs₀) hmeas_F'
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound_pt))
    ((integrableOn_add_rpow_Ioi_of_lt (a := -(s₀.re - 2 * δ) - 2) (c := 0) (m := x)
      (by dsimp [δ]; linarith) (by linarith)).const_mul ((1 / 4 : ℝ) * C))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hdiff_pt))).2.differentiableAt

private lemma intervalIntegrable_ofReal_add_cpow (k : ℕ) {x : ℝ} (hx : 0 < x) (w : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ (((t + x : ℝ) : ℂ)) ^ w) volume (k : ℝ) ((k : ℝ) + 1) :=
  ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [uIcc_of_le (by linarith)] at ht
    exact (continuousAt_ofReal_add_cpow_const
      (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) w).continuousWithinAt

private lemma intervalIntegral_eulerMaclaurin_step (k : ℕ) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1 < s.re) :
    1 / ((k : ℂ) + (x : ℂ)) ^ s =
      (1 / 2 : ℂ) * ((((k : ℝ) + x : ℝ) : ℂ) ^ (-s) -
        ((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (-s)) +
      (((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s) -
        (((k : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s)) -
      (s * (s + 1) / 2 : ℂ) *
        ∫ t in (k : ℝ)..((k : ℝ) + 1), (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) := by
  have hs1 : 1 - s ≠ 0 := by intro h0; have h := congr_arg Complex.re h0; simp at h; linarith
  let P : ℝ → ℂ := fun t ↦ (s * (s + 1) / 4 : ℂ) * (((t - (k : ℝ)) ^ 2 - (t - (k : ℝ)) : ℝ) : ℂ)
  let H : ℝ → ℂ := fun t ↦
    (1 / 2 : ℂ) * ((((t + x : ℝ) : ℂ)) ^ (1 - s) / (1 - s)) +
    (1 / 2 : ℂ) * ((t - (k : ℝ) - 1 / 2 : ℝ) : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s) +
    (s / 4 : ℂ) * (((t - (k : ℝ)) ^ 2 - (t - (k : ℝ)) : ℝ) : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 1)
  let H' : ℝ → ℂ := fun t ↦ (((t + x : ℝ) : ℂ)) ^ (-s) - P t * (((t + x : ℝ) : ℂ)) ^ (-s - 2)
  have hderiv : ∀ t ∈ uIcc (k : ℝ) ((k : ℝ) + 1), HasDerivAt H (H' t) t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have htx : 0 < t + x := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
    have hu1 : HasDerivAt (fun r : ℝ ↦ ((r - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) 1 t := by
      simpa using (((hasDerivAt_id t).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)).ofReal_comp
    have hu2 : HasDerivAt (fun r : ℝ ↦ (((r - (k : ℝ)) ^ 2 - (r - (k : ℝ)) : ℝ) : ℂ))
        ((2 * (t - (k : ℝ)) - 1 : ℝ) : ℂ) t := by
      have hd1 := ((hasDerivAt_id t).sub_const (k : ℝ)).pow 2
      refine ((hd1.sub ((hasDerivAt_id t).sub_const (k : ℝ))).ofReal_comp).congr_deriv ?_
      simp only [id_eq]; push_cast; ring
    have h1 := ((hasDerivAt_ofReal_add_cpow htx (1 - s)).div_const (1 - s)).const_mul (1 / 2 : ℂ)
    have h2 := (hu1.const_mul (1 / 2 : ℂ)).mul (hasDerivAt_ofReal_add_cpow htx (-s))
    have h3 := (hu2.const_mul (s / 4 : ℂ)).mul (hasDerivAt_ofReal_add_cpow htx (-s - 1))
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [show (1 - s) - 1 = -s by ring, show -s - 1 - 1 = -s - 2 by ring]
    dsimp [H', P]; push_cast; field_simp [hs1]; ring
  have hint_term1 := intervalIntegrable_ofReal_add_cpow k hx (-s)
  have hint_term2 : IntervalIntegrable (fun t : ℝ ↦ P t * (((t + x : ℝ) : ℂ)) ^ (-s - 2))
      volume (k : ℝ) ((k : ℝ) + 1) :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      have hP : ContinuousAt P t :=
        continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (((continuous_id.sub continuous_const).pow 2).sub
            (continuous_id.sub continuous_const)).continuousAt)
      exact (hP.mul (continuousAt_ofReal_add_cpow_const
        (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) (-s - 2))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_term1.sub hint_term2)
  have hint1_val : ∫ t in (k : ℝ)..((k : ℝ) + 1), (((t + x : ℝ) : ℂ)) ^ (-s) =
      ((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s) -
        (((k : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s) := by
    have hd : ∀ t ∈ uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun r : ℝ ↦ (((r + x : ℝ) : ℂ)) ^ (1 - s) / (1 - s))
          ((((t + x : ℝ) : ℂ)) ^ (-s)) t := by
      intro t ht; rw [uIcc_of_le (by linarith)] at ht
      refine ((hasDerivAt_ofReal_add_cpow
        (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) (1 - s)).div_const (1 - s)).congr_deriv ?_
      rw [show (1 - s) - 1 = -s by ring]; field_simp [hs1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_term1]; push_cast; simp
  have hint2_val : ∫ t in (k : ℝ)..((k : ℝ) + 1),
      (((t - (k : ℝ)) ^ 2 - (t - (k : ℝ)) : ℝ) : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) =
      ∫ t in (k : ℝ)..((k : ℝ) + 1), (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ (k : ℝ) + 1} = 0)] with t ht hmem
    have hfl : ⌊t⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast hmem.1.le, by exact_mod_cast lt_of_le_of_ne hmem.2 ht⟩
    dsimp [binetKernel]; simp [Int.fract, hfl]
  have hsplit : ∫ t in (k : ℝ)..((k : ℝ) + 1), H' t =
      (∫ t in (k : ℝ)..((k : ℝ) + 1), (((t + x : ℝ) : ℂ)) ^ (-s)) -
      (s * (s + 1) / 4 : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1),
        (((t - (k : ℝ)) ^ 2 - (t - (k : ℝ)) : ℝ) : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) := by
    dsimp [H']; rw [intervalIntegral.integral_sub hint_term1 hint_term2]; congr 1
    have hconst : (fun t : ℝ ↦ P t * (((t + x : ℝ) : ℂ)) ^ (-s - 2)) =
        fun t : ℝ ↦ (s * (s + 1) / 4 : ℂ) *
          ((((t - (k : ℝ)) ^ 2 - (t - (k : ℝ)) : ℝ) : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2)) := by
      ext t; dsimp [P]; ring
    rw [hconst, intervalIntegral.integral_const_mul]
  have hHk1 : H ((k : ℝ) + 1) =
      (1 / 2 : ℂ) * (((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s)) +
      (1 / 4 : ℂ) * ((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (-s) := by dsimp [H]; push_cast; ring
  have hHk0 : H (k : ℝ) =
      (1 / 2 : ℂ) * ((((k : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s)) -
      (1 / 4 : ℂ) * (((k : ℝ) + x : ℝ) : ℂ) ^ (-s) := by dsimp [H]; push_cast; ring
  rw [show 1 / ((k : ℂ) + (x : ℂ)) ^ s = (((k : ℝ) + x : ℝ) : ℂ) ^ (-s) by
    rw [Complex.cpow_neg, one_div]; push_cast; rfl]
  rw [hHk1, hHk0, hsplit, hint1_val, hint2_val] at hftc
  linear_combination -2 * hftc

private lemma tendsto_ofReal_nat_add_cpow_atTop {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun N : ℕ ↦ (((N : ℝ) + x : ℝ) : ℂ) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun N : ℕ ↦ ‖(((N : ℝ) + x : ℝ) : ℂ) ^ w‖) =
      fun N : ℕ ↦ ((N : ℝ) + x) ^ (-(-w.re)) := by
    ext N; rw [Complex.norm_cpow_eq_rpow_re_of_pos (x := (N : ℝ) + x) (by positivity) w, neg_neg]
  rw [hnorm]
  exact (tendsto_rpow_neg_atTop (by linarith)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma hurwitzZetaPos_eq_eulerMaclaurin_of_one_lt_re {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1 < s.re) :
    hurwitzZetaPos x s =
      (1 / 2 : ℂ) * ((x : ℂ)) ^ (-s) + ((x : ℂ)) ^ (1 - s) / (s - 1) -
        (s * (s + 1) / 2 : ℂ) * binetIntegral x s := by
  have hs1 : 1 - s ≠ 0 := by intro h0; have h := congr_arg Complex.re h0; simp at h; linarith
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, 1 / ((k : ℂ) + (x : ℂ)) ^ s =
        (1 / 2 : ℂ) * (((x : ℂ)) ^ (-s) - (((N : ℝ) + x : ℝ) : ℂ) ^ (-s)) +
        ((((N : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s) - ((x : ℂ)) ^ (1 - s) / (1 - s)) -
        (s * (s + 1) / 2 : ℂ) *
          ∫ t in (0 : ℝ)..(N : ℝ), (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) := by
    intro N
    rw [Finset.sum_congr rfl fun k _ ↦ intervalIntegral_eulerMaclaurin_step k hx hs,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ht1 : ∑ k ∈ Finset.range N,
        ((((k : ℝ) + x : ℝ) : ℂ) ^ (-s) - ((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (-s)) =
        ((x : ℂ)) ^ (-s) - (((N : ℝ) + x : ℝ) : ℂ) ^ (-s) := by
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (((k : ℝ) + x : ℝ) : ℂ) ^ (-s)) N
    have ht2 : ∑ k ∈ Finset.range N,
        (((((k + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s) -
          (((k : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s)) =
        (((N : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s) - ((x : ℂ)) ^ (1 - s) / (1 - s) := by
      simpa using Finset.sum_range_sub (fun k : ℕ ↦ (((k : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s)) N
    have hint_adj : ∑ k ∈ Finset.range N,
        ∫ t in (k : ℝ)..((k : ℝ) + 1), (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) =
        ∫ t in (0 : ℝ)..(N : ℝ), (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2) := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals
        (f := fun t : ℝ ↦ (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2))
        (a := fun k : ℕ ↦ (k : ℝ)) (n := N) fun k _ ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)]
          exact (integrableOn_binetIntegrand hx (by linarith)).mono_set
            (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg k)))
    rw [ht1, ht2, hint_adj]
  have hlim1 := tendsto_ofReal_nat_add_cpow_atTop hx (w := -s) (by simp; linarith)
  have hlim2 := tendsto_ofReal_nat_add_cpow_atTop hx (w := 1 - s) (by simp; linarith)
  have hlim3 : Tendsto
      (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(N : ℝ),
        (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-s - 2))
      atTop (𝓝 (binetIntegral x s)) :=
    (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_binetIntegrand hx (by linarith)) tendsto_id).comp tendsto_natCast_atTop_atTop
  have heq := tendsto_nhds_unique
    ((hasSum_hurwitzZetaPos_of_one_lt_re hx hs).tendsto_sum_nat.congr hpartial)
    ((((tendsto_const_nhds.sub hlim1).const_mul (1 / 2 : ℂ)).add
      ((hlim2.div_const (1 - s)).sub tendsto_const_nhds)).sub
      (hlim3.const_mul (s * (s + 1) / 2 : ℂ)))
  rw [heq]
  have hdiv : -(((x : ℂ)) ^ (1 - s) / (1 - s)) = ((x : ℂ)) ^ (1 - s) / (s - 1) := by
    have hs1' : s - 1 ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
    field_simp [hs1, hs1']; ring
  linear_combination hdiv

private lemma isPreconnected_of_forall_joinedIn {X : Type*} [TopologicalSpace X] {U : Set X}
    (h : ∀ z ∈ U, ∀ w ∈ U, JoinedIn U z w) : IsPreconnected U := by
  intro u v hu hv huv ⟨z, hz, hzu⟩ ⟨w, hw, hwv⟩
  rcases h z hz w hw with ⟨γ, hγ⟩
  have hconn : IsPreconnected (Set.range γ) := by
    rw [← Set.image_univ]; exact isConnected_univ.isPreconnected.image γ γ.continuous.continuousOn
  rcases hconn u v hu hv (by rintro _ ⟨t, rfl⟩; exact huv (hγ t))
    ⟨z, ⟨⟨0, γ.source⟩, hzu⟩⟩ ⟨w, ⟨⟨1, γ.target⟩, hwv⟩⟩ with ⟨y, ⟨t, rfl⟩, hyuv⟩
  exact ⟨γ t, hγ t, hyuv⟩

private lemma isPreconnected_halfPlane_sdiff_one :
    IsPreconnected ({z : ℂ | -1 / 2 < z.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {z : ℂ | -1 / 2 < z.re} \ {(1 : ℂ)}
  have hconv : Convex ℝ {z : ℂ | -1 / 2 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · nlinarith
  have hseg : ∀ {z w : ℂ}, z ∈ U → w ∈ U →
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • z + t • w) ≠ 1) → JoinedIn U z w := by
    intro z w hz hw havoid
    refine JoinedIn.of_segment_subset fun y ⟨a, b, ha, hb, hab, hy⟩ ↦ ?_
    subst hy; refine ⟨hconv hz.1 hw.1 ha hb hab, ?_⟩
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq; exact havoid b ⟨hb, by linarith⟩
  have h2_join : ∀ z ∈ U, JoinedIn U z (2 + I) := by
    intro z hz
    by_cases him : 0 ≤ z.im
    · refine hseg hz ⟨by norm_num, by intro h; simpa using congr_arg Complex.im h⟩ fun t ht h1 ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at h1; exact absurd h1 hz.2
      · have him_eq := congr_arg Complex.im h1
        simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          one_im, I_im, im_ofNat] at him_eq
        nlinarith [ht.2]
    · push Not at him
      have h_neg_I : (2 - I : ℂ) ∈ U :=
        ⟨by norm_num, by intro h; simpa using congr_arg Complex.im h⟩
      refine (hseg hz h_neg_I fun t ht h1 ↦ ?_).trans
        (hseg h_neg_I ⟨by norm_num, by intro h; simpa using congr_arg Complex.im h⟩ fun t _ h1 ↦ ?_)
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at h1; exact absurd h1 hz.2
        · have him_eq := congr_arg Complex.im h1
          simp only [real_smul, add_im, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
            one_im, I_im, im_ofNat] at him_eq
          nlinarith [ht.2]
      · have hre := congr_arg Complex.re h1
        simp only [real_smul, add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul,
          sub_zero, one_re, I_re, re_ofNat] at hre
        linarith
  exact isPreconnected_of_forall_joinedIn fun z hz w hw ↦ (h2_join z hz).trans (h2_join w hw).symm

private lemma hurwitzZetaPos_eq_eulerMaclaurin {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs_re : -1 / 2 < s.re) (hs_ne : s ≠ 1) :
    hurwitzZetaPos x s =
      (1 / 2 : ℂ) * ((x : ℂ)) ^ (-s) + ((x : ℂ)) ^ (1 - s) / (s - 1) -
        (s * (s + 1) / 2 : ℂ) * binetIntegral x s := by
  let U : Set ℂ := {z : ℂ | -1 / 2 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hf_diff : DifferentiableOn ℂ (hurwitzZetaPos x) U :=
    fun _ hz ↦ (differentiableAt_hurwitzZetaPos hz.2).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (1 / 2 : ℂ) * ((x : ℂ)) ^ (-z) + ((x : ℂ)) ^ (1 - z) / (z - 1) -
        (z * (z + 1) / 2 : ℂ) * binetIntegral x z) U := by
    intro z hz
    have hd1 := (differentiable_id.neg.const_cpow (Or.inl hx_ne) z).const_mul (1 / 2 : ℂ)
    have hd2 := (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow
      (Or.inl hx_ne) z).div ((differentiable_id.sub (differentiable_const (1 : ℂ))) z)
      (sub_ne_zero.mpr hz.2)
    have hd3 :=
      (((differentiable_id.mul (differentiable_id.add (differentiable_const (1 : ℂ)))).div_const
        (2 : ℂ)) z).mul (differentiableAt_binetIntegral hx hz.1)
    exact ((hd1.add hd2).sub hd3).differentiableWithinAt
  have hev : hurwitzZetaPos x =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ (1 / 2 : ℂ) * ((x : ℂ)) ^ (-z) + ((x : ℂ)) ^ (1 - z) / (z - 1) -
        (z * (z + 1) / 2 : ℂ) * binetIntegral x z) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp),
      fun _ hz ↦ hurwitzZetaPos_eq_eulerMaclaurin_of_one_lt_re hx hz⟩
  exact (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hg_diff.analyticOnNhd hU_open) isPreconnected_halfPlane_sdiff_one
    ⟨by norm_num, by norm_num⟩ hev ⟨hs_re, hs_ne⟩

private noncomputable def hurwitzZetaPosDerivZeroReal (x : ℝ) : ℝ :=
  (x - 1 / 2) * Real.log x - x - (1 / 2) * ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 2

private lemma hasDerivAt_hurwitzZetaPos_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hurwitzZetaPos x) ((hurwitzZetaPosDerivZeroReal x : ℂ)) 0 := by
  let U : Set ℂ := {z : ℂ | -1 / 2 < z.re} \ {(1 : ℂ)}
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd1 : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * ((x : ℂ)) ^ (-z))
      ((1 / 2 : ℂ) * (-Complex.log (x : ℂ))) 0 :=
    ((HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg
      (Or.inl hx_ne)).const_mul (1 / 2 : ℂ)).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun z : ℂ ↦ ((x : ℂ)) ^ (1 - z) / (z - 1))
      ((x : ℂ) * Complex.log (x : ℂ) - (x : ℂ)) 0 := by
    have hexp : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
    have hden : HasDerivAt (fun z : ℂ ↦ z - 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).sub_const (1 : ℂ)
    exact ((HasDerivAt.const_cpow hexp (Or.inl hx_ne)).div hden
      (by norm_num : (0 : ℂ) - 1 ≠ 0)).congr_deriv (by simp)
  have hd3 : HasDerivAt (fun z : ℂ ↦ (z * (z + 1) / 2 : ℂ) * binetIntegral x z)
      ((1 / 2 : ℂ) * binetIntegral x 0) 0 := by
    have hpoly : HasDerivAt (fun z : ℂ ↦ z * (z + 1) / 2) (1 / 2 : ℂ) 0 :=
      (((hasDerivAt_id (0 : ℂ)).mul
        ((hasDerivAt_id (0 : ℂ)).add_const (1 : ℂ))).div_const (2 : ℂ)).congr_deriv (by simp)
    exact (hpoly.mul (differentiableAt_binetIntegral hx
      (by norm_num : (-1 / 2 : ℝ) < (0 : ℂ).re)).hasDerivAt).congr_deriv (by simp)
  have hbi0 : binetIntegral x 0 =
      (((∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 2 : ℝ) : ℂ)) := by
    dsimp [binetIntegral]
    have hcongr : (fun t : ℝ ↦ (binetKernel t : ℂ) * (((t + x : ℝ) : ℂ)) ^ (-(0 : ℂ) - 2)) =
        fun t : ℝ ↦ (((binetKernel t / (t + x) ^ 2 : ℝ) : ℂ)) := by
      ext t
      have hcp : (((t + x : ℝ) : ℂ)) ^ (-(0 : ℂ) - 2) = ((((t + x) ^ (2 : ℕ) : ℝ) : ℂ))⁻¹ := by
        rw [show -(0 : ℂ) - 2 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
          zpow_neg, zpow_ofNat]; push_cast; rfl
      rw [hcp, ofReal_div, ofReal_pow, div_eq_mul_inv]
    simp_rw [hcongr]; exact integral_ofReal
  have hev : hurwitzZetaPos x =ᶠ[𝓝 (0 : ℂ)]
      (fun z : ℂ ↦ (1 / 2 : ℂ) * ((x : ℂ)) ^ (-z) + ((x : ℂ)) ^ (1 - z) / (z - 1) -
        (z * (z + 1) / 2 : ℂ) * binetIntegral x z) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,
      ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton).mem_nhds
        ⟨by norm_num, by norm_num⟩,
      fun z hz ↦ hurwitzZetaPos_eq_eulerMaclaurin hx hz.1 hz.2⟩
  refine (((hd1.add hd2).sub hd3).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(Complex.ofReal_log hx.le).symm, hbi0]
  dsimp [hurwitzZetaPosDerivZeroReal]; push_cast; ring

/-! ### 4. Bohr--Mollerup uniqueness and Lerch's 1887 derivative formula -/

private noncomputable def logCandidateGamma (x : ℝ) : ℝ :=
  hurwitzZetaPosDerivZeroReal x + Real.log (2 * Real.pi) / 2

private noncomputable def candidateGamma (x : ℝ) : ℝ :=
  Real.exp (logCandidateGamma x)

private lemma integrableOn_binetKernel_div_pow (k : ℕ) (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ binetKernel t / (t + a) ^ k) (Ioi 0) := by
  refine ((integrableOn_add_rpow_Ioi_of_lt (a := -(k : ℝ)) (c := 0) (m := a)
    (by norm_cast; omega) (by linarith)).const_mul (1 / 4)).mono'
    ((measurable_binetKernel.div (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hta : 0 < t + a := by linarith [mem_Ioi.mp ht]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hta k), div_eq_mul_inv,
    ← Real.rpow_natCast, ← Real.rpow_neg hta.le]
  exact mul_le_mul_of_nonneg_right (abs_binetKernel_le t) (rpow_nonneg hta.le _)

private lemma hasDerivAt_integral_binetKernel_div_pow (k : ℕ) (hk : 2 ≤ k)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ k)
      (-(k : ℝ) * ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x₀) ^ (k + 1)) x₀ := by
  let r : ℝ := x₀ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let bound : ℝ → ℝ := fun t ↦ ((k : ℝ) / 4) * (t + r) ^ (-((k + 1 : ℕ) : ℝ))
  let F : ℝ → ℝ → ℝ := fun x t ↦ binetKernel t / (t + x) ^ k
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(k : ℝ) * (binetKernel t / (t + x) ^ (k + 1))
  have hxr_of_mem : ∀ {x : ℝ}, x ∈ Metric.ball x₀ r → r < x := by
    intro x hx
    have habs : |x - x₀| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
    dsimp [r] at habs ⊢; linarith [(abs_lt.mp habs).1]
  have hdiff_pt : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (fun y : ℝ ↦ F y t) (F' x t) x := by
    intro t ht x hx
    have hxr := hxr_of_mem hx
    have htx : t + x ≠ 0 := by linarith [mem_Ioi.mp ht]
    have hd : HasDerivAt (fun y : ℝ ↦ (t + y) ^ k) ((k : ℝ) * (t + x) ^ (k - 1) * 1) x :=
      ((hasDerivAt_id x).const_add t).pow k
    refine ((hd.inv (pow_ne_zero k htx)).const_mul (binetKernel t)).congr_deriv ?_
    have hpow_eq : (t + x) ^ (k - 1) * (t + x) ^ (k + 1) = ((t + x) ^ k) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    dsimp [F']
    have h1 : (t + x) ^ k ≠ 0 := pow_ne_zero k htx
    have h2 : (t + x) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) htx
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 h1) h2)
    calc
      binetKernel t * (-((k : ℝ) * (t + x) ^ (k - 1) * 1) * (((t + x) ^ k) ^ 2)⁻¹) *
          (((t + x) ^ k) ^ 2 * (t + x) ^ (k + 1))
        = -(binetKernel t * (k : ℝ)) * ((t + x) ^ (k - 1) * (t + x) ^ (k + 1)) := by field_simp [h1]
      _ = -(binetKernel t * (k : ℝ)) * ((t + x) ^ k) ^ 2 := by rw [hpow_eq]
      _ = -(k : ℝ) * (binetKernel t * ((t + x) ^ (k + 1))⁻¹) *
            (((t + x) ^ k) ^ 2 * (t + x) ^ (k + 1)) := by field_simp [h2]
  have hbound_pt : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Metric.ball x₀ r, ‖F' x t‖ ≤ bound t := by
    intro t ht x hx
    have hxr := hxr_of_mem hx
    have htr : 0 < t + r := by linarith [mem_Ioi.mp ht]
    have htx : 0 < t + x := by linarith
    dsimp [F', bound]
    simp only [abs_mul, abs_neg, Nat.abs_cast, abs_div, abs_of_pos (pow_pos htx (k + 1))]
    have hpow : (t + r) ^ (k + 1) ≤ (t + x) ^ (k + 1) :=
      pow_le_pow_left₀ htr.le (by linarith) (k + 1)
    have hrpow : (t + r) ^ (-((k + 1 : ℕ) : ℝ)) = ((t + r) ^ (k + 1))⁻¹ := by
      rw [Real.rpow_neg htr.le, Real.rpow_natCast]
    rw [hrpow, div_eq_mul_inv]
    calc (k : ℝ) * (|binetKernel t| * ((t + x) ^ (k + 1))⁻¹)
        ≤ (k : ℝ) * ((1 / 4 : ℝ) * ((t + r) ^ (k + 1))⁻¹) := by gcongr; exact abs_binetKernel_le t
      _ = ((k : ℝ) / 4) * ((t + r) ^ (k + 1))⁻¹ := by ring
  have hmeas_F : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    have hxr := hxr_of_mem hx
    exact (integrableOn_binetKernel_div_pow k hk (by linarith)).aestronglyMeasurable
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hr)
    hmeas_F (integrableOn_binetKernel_div_pow k hk hx₀)
    ((integrableOn_binetKernel_div_pow (k + 1) (by omega) hx₀).const_mul
      (-(k : ℝ))).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound_pt))
    ((integrableOn_add_rpow_Ioi_of_lt (a := -((k + 1 : ℕ) : ℝ)) (c := 0) (m := r)
      (by norm_cast; omega) (by linarith)).const_mul ((k : ℝ) / 4))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hdiff_pt))).2
  exact hres.congr_deriv (integral_const_mul (-(k : ℝ)) _)

private lemma convexOn_logCandidateGamma : ConvexOn ℝ (Ioi (0 : ℝ)) logCandidateGamma := by
  let g₁ : ℝ → ℝ :=
    fun x ↦ Real.log x - 1 / (2 * x) + ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 3
  let g₂ : ℝ → ℝ :=
    fun x ↦ 1 / x + 1 / (2 * x ^ 2) - 3 * ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 4
  have hg₁ : ∀ x ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt logCandidateGamma (g₁ x) (interior (Ioi (0 : ℝ))) x := by
    intro x hx; rw [interior_Ioi] at hx; have hx_ne : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) * Real.log y - y)
        (Real.log x - 1 / (2 * x)) x := by
      refine ((((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hx_ne)).sub
        (hasDerivAt_id x)).congr_deriv ?_
      simp only [id_eq]; field_simp [hx_ne]; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), binetKernel t / (t + y) ^ 2)
        (-2 * ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 3) x := by
      simpa using hasDerivAt_integral_binetKernel_div_pow 2 le_rfl hx
    refine (((h1.sub (h2.const_mul (1 / 2 : ℝ))).add_const
      (Real.log (2 * Real.pi) / 2)).hasDerivWithinAt (s := interior (Ioi (0 : ℝ)))).congr_deriv ?_
    dsimp [g₁]; ring
  have hg₂ : ∀ x ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt g₁ (g₂ x) (interior (Ioi (0 : ℝ))) x := by
    intro x hx; rw [interior_Ioi] at hx; have hx_ne : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log y - 1 / (2 * y)) (1 / x + 1 / (2 * x ^ 2)) x := by
      have hinv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * y)) (-2 / (2 * x) ^ 2) x := by
        convert ((hasDerivAt_id x).const_mul (2 : ℝ)).inv (mul_ne_zero two_ne_zero hx_ne) using 1
        · ext y; simp [one_div]
        · simp only [id_eq, mul_one]
      refine ((Real.hasDerivAt_log hx_ne).sub hinv).congr_deriv ?_
      field_simp [hx_ne]; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), binetKernel t / (t + y) ^ 3)
        (-3 * ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 4) x := by
      simpa using hasDerivAt_integral_binetKernel_div_pow 3 (by norm_num) hx
    refine ((h1.add h2).hasDerivWithinAt (s := interior (Ioi (0 : ℝ)))).congr_deriv ?_
    dsimp [g₂]; ring
  have hcont : ContinuousOn logCandidateGamma (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hc := (hg₁ x (by rwa [interior_Ioi])).continuousWithinAt; rwa [interior_Ioi] at hc
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0) hcont hg₁ hg₂ fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx0 : 0 < x := mem_Ioi.mp hx
  have hint_nonpos : ∫ t in Ioi (0 : ℝ), binetKernel t / (t + x) ^ 4 ≤ 0 :=
    integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦
      div_nonpos_of_nonpos_of_nonneg (binetKernel_nonpos t)
        (pow_nonneg (by linarith [mem_Ioi.mp ht]) 4)))
  have hpos1 : 0 ≤ 1 / x + 1 / (2 * x ^ 2) := by positivity
  dsimp [g₂]; linarith

private lemma candidateGamma_eq_Gamma {x : ℝ} (hx : 0 < x) : candidateGamma x = Real.Gamma x := by
  have heqOn := Real.eq_Gamma_of_log_convex (f := candidateGamma)
    (by
      have hcomp : Real.log ∘ candidateGamma = logCandidateGamma := by ext y; exact Real.log_exp _
      rw [hcomp]; exact convexOn_logCandidateGamma)
    (by
      intro y hy
      have hshift : hurwitzZetaPos (y + 1) = fun s ↦ hurwitzZetaPos y s - ((y : ℂ)) ^ (-s) := by
        ext s; linear_combination -hurwitzZetaPos_shift hy s
      have hpow : HasDerivAt (fun s : ℂ ↦ ((y : ℂ)) ^ (-s)) (-Complex.log (y : ℂ)) 0 :=
        (HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg
          (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).congr_deriv (by simp)
      have hd_sub : HasDerivAt (fun s : ℂ ↦ hurwitzZetaPos y s - ((y : ℂ)) ^ (-s))
          (((hurwitzZetaPosDerivZeroReal y : ℂ)) - (-Complex.log (y : ℂ))) 0 :=
        (hasDerivAt_hurwitzZetaPos_zero hy).sub hpow
      rw [← hshift] at hd_sub
      have hre := congr_arg Complex.re
        ((hasDerivAt_hurwitzZetaPos_zero (by linarith : 0 < y + 1)).unique hd_sub)
      rw [(Complex.ofReal_log hy.le).symm] at hre
      simp only [ofReal_re, sub_re, neg_re] at hre
      have hlog : logCandidateGamma (y + 1) = logCandidateGamma y + Real.log y := by
        dsimp [logCandidateGamma]; linarith
      dsimp [candidateGamma]; rw [hlog, Real.exp_add, Real.exp_log hy]; ring)
    (fun _ ↦ Real.exp_pos _)
    (by
      have h1 : hurwitzZetaPos 1 = riemannZeta := by
        ext s; rw [hurwitzZetaPos_eq_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩,
          show ((1 : ℝ) : UnitAddCircle) = 0 by simp, hurwitzZeta_zero]
      have hd1 := hasDerivAt_hurwitzZetaPos_zero zero_lt_one; rw [h1] at hd1
      have hlog2pi : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
        have h : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; rfl
        rw [h, Complex.ofReal_log (by positivity)]
      have hderiv_val : ((hurwitzZetaPosDerivZeroReal 1 : ℂ)) =
          -((Real.log (2 * Real.pi) : ℝ) : ℂ) / 2 := by
        rw [← hd1.deriv, deriv_riemannZeta_zero, hlog2pi]
      have hre := congr_arg Complex.re hderiv_val
      simp only [ofReal_re, div_ofNat_re, neg_re] at hre
      have hlog1 : logCandidateGamma 1 = 0 := by dsimp [logCandidateGamma]; linarith
      dsimp [candidateGamma]; rw [hlog1, Real.exp_zero])
  exact heqOn hx

/-- **Lerch's 1887 derivative formula on $(0, 1]$**: for every $x \in (0, 1]$, the Hurwitz zeta
function $s \mapsto \zeta(s, x)$ has complex derivative $\log\Gamma(x) - \frac{1}{2}\log(2\pi)$
at $s = 0$. -/
theorem hasDerivAt_hurwitzZeta_zero_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (hurwitzZeta (x : UnitAddCircle))
      (((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) 0 := by
  have heq : hurwitzZeta (x : UnitAddCircle) = hurwitzZetaPos x := by
    ext s; exact (hurwitzZetaPos_eq_of_mem_Ioc hx s).symm
  have hlog : Real.log (Real.Gamma x) = logCandidateGamma x := by
    rw [← candidateGamma_eq_Gamma hx.1]; exact Real.log_exp _
  have hval : hurwitzZetaPosDerivZeroReal x =
      Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 := by
    rw [hlog]; dsimp [logCandidateGamma]; ring
  rw [heq, ← hval]
  exact hasDerivAt_hurwitzZetaPos_zero hx.1

/-- **Lerch's 1887 derivative formula (DLMF 25.11.18)**: for every $x \in (0, 1)$,
the Hurwitz zeta function $s \mapsto \zeta(s, x)$ has derivative
$\log\Gamma(x) - \frac{1}{2}\log(2\pi)$ at $s = 0$. -/
theorem hasDerivAt_hurwitzZeta_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hurwitzZeta (x : UnitAddCircle))
      (((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) 0 :=
  hasDerivAt_hurwitzZeta_zero_of_mem_Ioc ⟨hx.1, hx.2.le⟩

/-- **Lerch's 1887 derivative formula (`deriv` form)**: for every $x \in (0, 1)$,
$\zeta'(0, x) = \log\Gamma(x) - \frac{1}{2}\log(2\pi)$. -/
theorem deriv_hurwitzZeta_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (hurwitzZeta (x : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) :=
  (hasDerivAt_hurwitzZeta_zero hx).deriv

/-- **Lerch's 1887 derivative formula on $(0, 1]$ (`deriv` form)**: for every $x \in (0, 1]$,
$\zeta'(0, x) = \log\Gamma(x) - \frac{1}{2}\log(2\pi)$. -/
theorem deriv_hurwitzZeta_zero_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    deriv (hurwitzZeta (x : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma x) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) :=
  (hasDerivAt_hurwitzZeta_zero_of_mem_Ioc hx).deriv

/-! ### 5. Reflection identity and midpoint evaluation at `s = 0` -/

/-- Reflection sum identity for the derivative of the Hurwitz zeta function at $s = 0$:
for every $x \in (0, 1)$,
$$\zeta'(0, x) + \zeta'(0, 1 - x) = -\log(2 \sin(\pi x)).$$ -/
theorem deriv_hurwitzZeta_zero_add_one_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (hurwitzZeta (x : UnitAddCircle)) 0 +
        deriv (hurwitzZeta ((1 - x : ℝ) : UnitAddCircle)) 0 =
      ((-Real.log (2 * Real.sin (Real.pi * x)) : ℝ) : ℂ) := by
  have hx1 : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [deriv_hurwitzZeta_zero hx, deriv_hurwitzZeta_zero hx1]
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (mul_lt_of_lt_one_right Real.pi_pos hx.2)
  have hlog_prod : Real.log (Real.Gamma x) + Real.log (Real.Gamma (1 - x)) =
      Real.log Real.pi - Real.log (Real.sin (Real.pi * x)) := by
    rw [← Real.log_mul (Real.Gamma_pos_of_pos hx.1).ne' (Real.Gamma_pos_of_pos hx1.1).ne',
      Real.Gamma_mul_Gamma_one_sub x, Real.log_div Real.pi_ne_zero hsin_pos.ne']
  have hlog_2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have hlog_2sin : Real.log (2 * Real.sin (Real.pi * x)) =
      Real.log 2 + Real.log (Real.sin (Real.pi * x)) :=
    Real.log_mul (by norm_num) hsin_pos.ne'
  rw [← Complex.ofReal_add]
  exact congr_arg Complex.ofReal (by linarith)

/-- Midpoint evaluation of the derivative at $s = 0$:
`deriv (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) 0 = ((-Real.log 2 / 2 : ℝ) : ℂ)`. -/
theorem deriv_hurwitzZeta_zero_one_half :
    deriv (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) 0 =
      ((-Real.log 2 / 2 : ℝ) : ℂ) := by
  have h := deriv_hurwitzZeta_zero_add_one_sub (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← two_mul,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one] at h
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [h]; push_cast; ring

end HurwitzZeta
