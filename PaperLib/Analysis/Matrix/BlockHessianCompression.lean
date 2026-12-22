module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.BlockPolarReduction
import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Block Matrix Compression Bounds via Second-Order Spectral Hessian (`3 ≤ p ≤ 4`)

For a positive semidefinite block matrix `M = fromBlocks P Q Qᴴ R`, this module proves the sharp
block compression Schatten `p`-norm lower bound in the exponent range `3 ≤ p ≤ 4`:
`‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p ≤ ‖fromBlocks P Q Qᴴ R‖_p^p`.

The proof reduces to square positive-definite blocks with `Q > 0` by continuity (`p → 4⁻`),
zero-padding to `m ⊕ n`, unitary polar reduction, and scalar-identity perturbation (`ε → 0⁺`),
then differentiates `t ↦ tr((fromBlocks P (t•Q) (t•Q) R)^p)` along `t ∈ [0, 1]`. At `p = 3` the
first derivative bound follows directly from `2 • Q ≤ P + R`
(`PaperLib.Matrix.PosSemidef.two_smul_le_add_of_fromBlocks`). For `3 < p < 4`, the second-order
Daleckii–Krein Hessian is bounded below via the divided-difference tangent inequality and the
integral representation of `x ↦ x ^ (p - 2)` (`p - 2 ∈ (1, 2)`), combined pointwise at each
resolvent parameter `s > 0` with a block variational completing-the-square test matrix.

## Main results

- `PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_of_mem_Icc_three_four`: the sharp
  `3 ≤ p ≤ 4` block compression bound for Schatten norms.

## References

* K. M. R. Audenaert, *A norm compression inequality for block partitioned positive semidefinite
  matrices*, Linear Algebra Appl. 413(1):155–176, 2006.
* R. Bhatia, *Matrix Analysis*, Springer, 1997.

All proofs use standard Lean axioms.
* Xing Li, Bin Zhou, *A negative exponent range for Audenaert's complementary McCarthy trace
  inequality*, arXiv:2608.20937 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology _root_.Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace PaperLib.Matrix

/-! ### Elementary Calculus and Mean-Value Helpers -/

section CalculusHelpers

private lemma hasDerivAt_const_mul' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y ↦ c * f y) (c * f') x := by
  have h := (hasDerivAt_const x c).hasFDerivAt.fun_mul hf.hasFDerivAt
  convert h.hasDerivAt using 1
  simp

private lemma hasDerivAt_mul_const' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun y ↦ f y * c) (f' * c) x := by
  have h := hf.hasFDerivAt.fun_mul (hasDerivAt_const x c).hasFDerivAt
  convert h.hasDerivAt using 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_zero]
  ring

private lemma le_of_forall_hasDerivAt_nonneg {h h' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hh : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt h (h' t) t ∧ 0 ≤ h' t) : h 0 ≤ h b := by
  suffices h_eps : ∀ ε : ℝ, 0 < ε → h 0 ≤ h b + ε * b by
    by_contra! hlt
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact lt_irrefl _ hlt
    have hε : 0 < (h 0 - h b) / (2 * b) := by positivity
    have hbound := h_eps _ hε
    have hmul : (h 0 - h b) / (2 * b) * b = (h 0 - h b) / 2 := by
      field_simp [hb_pos.ne']
    linarith
  intro ε hε
  let g : ℝ → ℝ := fun t ↦ h t - h 0 + ε * t
  have hg_cont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : ContinuousAt g t :=
    (((hh t ht).1.fun_sub (hasDerivAt_const t (h 0))).fun_add
      (hasDerivAt_const_mul' ε (hasDerivAt_id t))).continuousAt
  by_contra! hneg
  have hgb : g b < 0 := by simp only [g]; linarith
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) b | g t < 0}
  have hS_ne : S.Nonempty := ⟨b, ⟨hb, le_rfl⟩, hgb⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  set c : ℝ := sInf S
  have hc_ge0 : 0 ≤ c := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have hc_leb : c ≤ b := csInf_le hS_bdd ⟨⟨hb, le_rfl⟩, hgb⟩
  have hc_mem : c ∈ Icc (0 : ℝ) b := ⟨hc_ge0, hc_leb⟩
  have hgc_nonneg : 0 ≤ g c := by
    by_contra! hgc
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc_ge0 with hc0 | hc0
      · simp [g, ← hc0] at hgc
      · exact hc0
    have hlt_ev : ∀ᶠ t in 𝓝 c, g t < 0 := (hg_cont c hc_mem).eventually (gt_mem_nhds hgc)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlt_ev
    let t := max (c / 2) (c - δ / 2)
    have htc : t < c := max_lt (half_lt_self hc_pos) (by linarith)
    have ht0 : 0 < t := lt_of_lt_of_le (half_pos hc_pos) (le_max_left _ _)
    have htd : dist t c < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htc.le)]
      linarith [le_max_right (c / 2) (c - δ / 2)]
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht0.le, htc.le.trans hc_leb⟩, hball htd⟩) htc
  have hdg : HasDerivAt g (h' c + ε) c := by
    have hid := hasDerivAt_const_mul' ε (hasDerivAt_id c)
    exact (((hh c hc_mem).1.fun_sub (hasDerivAt_const c (h 0))).fun_add hid).congr_deriv
      (by simp)
  have hbound : ∀ᶠ t in 𝓝 c, ‖g t - g c - (t - c) • (h' c + ε)‖ ≤ (ε / 2) * ‖t - c‖ :=
    (hasDerivAt_iff_isLittleO.mp hdg).bound (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  obtain ⟨t, htS, htd⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hδ)
  have hct_le : c ≤ t := csInf_le hS_bdd htS
  have hct_ne : t ≠ c := fun htc ↦ not_lt_of_ge hgc_nonneg (htc ▸ htS.2)
  have hct : c < t := lt_of_le_of_ne hct_le hct_ne.symm
  have hdist : dist t c < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hct)]
    linarith
  have hstep := hball hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hct), smul_eq_mul, abs_le]
    at hstep
  have hpos : 0 < (h' c + ε / 2) * (t - c) := mul_pos (by linarith [(hh c hc_mem).2])
    (sub_pos.mpr hct)
  linarith [htS.2, hstep.1]

private lemma le_one_of_continuousOn_of_hasDerivAt_nonneg {h h' : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc (0 : ℝ) 1))
    (hh : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt h (h' t) t ∧ 0 ≤ h' t) : h 0 ≤ h 1 := by
  have hle : ∀ b ∈ Ico (0 : ℝ) 1, h 0 ≤ h b := fun b hb ↦
    le_of_forall_hasDerivAt_nonneg hb.1 fun t ht ↦ hh t ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hmem : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hle_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.Eventually.mono hmem fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩))
  have htend : Tendsto h (𝓝[<] (1 : ℝ)) (𝓝 (h 1)) :=
    (hcont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono_left hle_nhds
  have hev : ∀ᶠ b in 𝓝[<] (1 : ℝ), h 0 ≤ h b :=
    Filter.Eventually.mono hmem fun b hb ↦ hle b ⟨hb.1.le, hb.2⟩
  exact ge_of_tendsto htend hev

private lemma hasDerivAt_realExp (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  rw [Real.exp_eq_exp_ℝ]
  exact hasDerivAt_exp

private lemma hasDerivAt_realLog {x : ℝ} (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by
  refine HasDerivAt.of_local_left_inverse (Real.continuousAt_log hx.ne')
    ((hasDerivAt_realExp (Real.log x)).congr_deriv (Real.exp_log hx)) hx.ne' ?_
  exact Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ Real.exp_log hy

private lemma hasDerivAt_rpow_of_pos (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ q) (q * x ^ (q - 1)) x := by
  have hlogq : HasDerivAt (fun y : ℝ ↦ Real.log y * q) (x⁻¹ * q) x :=
    hasDerivAt_mul_const' (hasDerivAt_realLog hx) q
  have hexp : HasDerivAt Real.exp (Real.exp (Real.log x * q)) (Real.log x * q) :=
    hasDerivAt_realExp (Real.log x * q)
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.exp (Real.log y * q))
      (Real.exp (Real.log x * q) * (x⁻¹ * q)) x := by
    change HasDerivAt (Real.exp ∘ fun y : ℝ ↦ Real.log y * q) _ x
    exact hexp.comp x hlogq
  have hderiv : Real.exp (Real.log x * q) * (x⁻¹ * q) = q * x ^ (q - 1) := by
    rw [← Real.rpow_def_of_pos hx, Real.rpow_sub_one hx.ne']; ring
  refine (hcomp.congr_deriv hderiv).congr_of_eventuallyEq ?_
  exact Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ Real.rpow_def_of_pos hy q

private lemma continuousOn_rpow_Ioi (q : ℝ) : ContinuousOn (fun y : ℝ ↦ y ^ q) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun y : ℝ ↦ Real.exp (Real.log y * q)) ?_ fun y hy ↦
    Real.rpow_def_of_pos hy q
  exact Real.continuous_exp.continuousOn.comp
    ((Real.continuousOn_log.mono fun y (hy : y ∈ Ioi (0 : ℝ)) ↦ hy.ne').mul continuousOn_const)
    (mapsTo_univ _ _)

private def toSpanRealLM : ℝ →ₗ[ℝ] (ℝ →L[ℝ] ℝ) where
  toFun := ContinuousLinearMap.toSpanSingleton ℝ
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp; ring
  map_smul' r a := ContinuousLinearMap.ext fun y ↦ by
    change y * (r * a) = r * (y * a)
    ring

private def toSpanRealCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ⟨toSpanRealLM, LinearMap.continuous_of_finiteDimensional toSpanRealLM⟩

private lemma toSpanRealCLM_apply (c : ℝ) :
    toSpanRealCLM c = ContinuousLinearMap.toSpanSingleton ℝ c := by
  ext; rfl

private lemma contDiffOn_two_rpow_Ioi (q : ℝ) : ContDiffOn ℝ 2 (fun y : ℝ ↦ y ^ q) (Ioi 0) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro x hx
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  let f' : ℝ → ℝ →L[ℝ] ℝ := fun y ↦ toSpanRealCLM (q * y ^ (q - 1))
  refine ⟨f', ⟨Ioi 0, Ioi_mem_nhds hx, fun y hy ↦ ?_⟩, ?_⟩
  · simpa only [f', toSpanRealCLM_apply] using (hasDerivAt_rpow_of_pos q hy).hasFDerivAt
  rw [show ((1 : ℕ) : WithTop ℕ∞) = 1 from rfl, contDiffAt_one_iff]
  let f'' : ℝ → ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := fun y ↦
    toSpanRealCLM.comp (toSpanRealCLM (q * (q - 1) * y ^ (q - 2)))
  refine ⟨f'', Ioi 0, Ioi_mem_nhds hx, ?_, fun y hy ↦ ?_⟩
  · have hc2 : ContinuousOn (fun y : ℝ ↦ q * (q - 1) * y ^ (q - 2)) (Ioi 0) :=
      continuousOn_const.mul (continuousOn_rpow_Ioi (q - 2))
    let compToSpan : (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
      (ContinuousLinearMap.compL ℝ ℝ ℝ (ℝ →L[ℝ] ℝ)) toSpanRealCLM
    exact (compToSpan.comp toSpanRealCLM).continuous.comp_continuousOn hc2
  · have hd : HasDerivAt (fun z : ℝ ↦ q * z ^ (q - 1)) (q * (q - 1) * y ^ (q - 2)) y := by
      simpa only [mul_assoc, show q - 1 - 1 = q - 2 by ring] using
        hasDerivAt_const_mul' q (hasDerivAt_rpow_of_pos (q - 1) hy)
    have hfd : HasFDerivAt (fun z : ℝ ↦ q * z ^ (q - 1))
        (toSpanRealCLM (q * (q - 1) * y ^ (q - 2))) y := by
      simpa only [toSpanRealCLM_apply] using hd.hasFDerivAt
    exact toSpanRealCLM.hasFDerivAt.comp y hfd

private lemma rpow_tangent_ineq {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) {m y : ℝ}
    (hm : 0 < m) (hy : 0 < y) :
    m ^ r + r * m ^ (r - 1) * (y - m) ≤ y ^ r := by
  let x : ℝ → ℝ := fun t ↦ (1 - t) * m + t * y
  let φ : ℝ → ℝ := fun t ↦ (x t) ^ r - (m ^ r + t * r * m ^ (r - 1) * (y - m))
  let φ' : ℝ → ℝ := fun t ↦ r * (y - m) * ((x t) ^ (r - 1) - m ^ (r - 1))
  have hx_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < x t := by
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [x] using hm
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hm.le) (mul_pos ht0 hy)
  have hx_deriv (t : ℝ) : HasDerivAt x (y - m) t := by
    have h := hasDerivAt_mul_const' ((hasDerivAt_const t 1).fun_sub (hasDerivAt_id t)) m
    have h2 := hasDerivAt_mul_const' (hasDerivAt_id t) y
    exact (h.fun_add h2).congr_deriv (by ring)
  have hle : φ 0 ≤ φ 1 := le_of_forall_hasDerivAt_nonneg (h' := φ') zero_le_one fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hpow := (hasDerivAt_rpow_of_pos r (hx_pos t ht)).comp t (hx_deriv t)
      have hlin : HasDerivAt (fun u : ℝ ↦ m ^ r + u * r * m ^ (r - 1) * (y - m))
          (r * m ^ (r - 1) * (y - m)) t := by
        have hid := hasDerivAt_mul_const' (hasDerivAt_id t) (r * m ^ (r - 1) * (y - m))
        have hlin' := (hasDerivAt_const t (m ^ r)).fun_add hid
        refine (hlin'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [id_eq]; ring)).congr_deriv (by ring)
      exact (hpow.fun_sub hlin).congr_deriv (by ring)
    · have hr1 : 0 < r - 1 := sub_pos.mpr hr.1
      rcases le_total m y with hmy | hym
      · have hle_x : m ≤ x t := by
          have : (1 - t) * m + t * y - m = t * (y - m) := by ring
          linarith [mul_nonneg ht.1 (sub_nonneg.mpr hmy)]
        have hp : m ^ (r - 1) ≤ (x t) ^ (r - 1) := Real.rpow_le_rpow hm.le hle_x hr1.le
        exact mul_nonneg (mul_nonneg (by linarith [hr.1]) (sub_nonneg.mpr hmy)) (sub_nonneg.mpr hp)
      · have hle_x : x t ≤ m := by
          have : m - ((1 - t) * m + t * y) = t * (m - y) := by ring
          linarith [mul_nonneg ht.1 (sub_nonneg.mpr hym)]
        have hp : (x t) ^ (r - 1) ≤ m ^ (r - 1) :=
          Real.rpow_le_rpow (hx_pos t ht).le hle_x hr1.le
        have ha : r * (y - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.1])
          (sub_nonpos.mpr hym)
        exact mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hp)
  have hφ0 : φ 0 = 0 := by simp [φ, x]
  have hφ1 : φ 1 = y ^ r - (m ^ r + r * m ^ (r - 1) * (y - m)) := by
    simp [φ, x, mul_assoc]
  linarith

end CalculusHelpers

/-! ### Local Spectral and Integrability Helpers -/

section LocalHelpers

private lemma integrable_and_integral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have has := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha1 := hf a (Finset.mem_insert_self a s)
    refine ⟨(ha1.add has.1).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp [Finset.sum_insert ha]), ?_⟩
    simpa only [Finset.sum_insert ha] using (integral_add ha1 has.1).trans
      (congrArg (_ + ·) has.2)

private lemma posDef_spectrum_subset_Ioi {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : spectrum ℝ A ⊆ Ioi 0 := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩; exact hA.eigenvalues_pos i

private lemma re_trace_mul_le_of_fromBlocks {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {P Q R X : Matrix n n 𝕜} (hM : (fromBlocks P Q Q R).PosSemidef) (hQ : Q.IsHermitian)
    (hX : X.PosSemidef) :
    2 * RCLike.re (Q * X).trace ≤ RCLike.re ((P + R) * X).trace := by
  classical
  have hdiff : (P + R - (2 : ℝ) • Q).PosSemidef :=
    Matrix.le_iff.mp (PosSemidef.two_smul_le_add_of_fromBlocks hM hQ)
  have hsqrt_herm : (CFC.sqrt X).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hsand : (CFC.sqrt X * (P + R - (2 : ℝ) • Q) * CFC.sqrt X).PosSemidef := by
    simpa only [hsqrt_herm.eq] using hdiff.conjTranspose_mul_mul_same (CFC.sqrt X)
  have hnonneg : 0 ≤ RCLike.re ((P + R - (2 : ℝ) • Q) * X).trace := by
    rw [← hX.trace_sqrt_mul_mul_sqrt (P + R - (2 : ℝ) • Q)]
    simpa only [map_zero] using (RCLike.le_iff_re_im.mp hsand.trace_nonneg).1
  rw [sub_mul, trace_sub, map_sub, smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul] at hnonneg
  linarith

end LocalHelpers

/-! ### Endpoint `p = 3` via First-Order Trace Differentiation -/

section CaseThree

private lemma le_re_trace_fromBlocks_cube_of_square {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hQ : Q.PosSemidef)
    (hM : (fromBlocks P Q Q R).PosSemidef) :
    RCLike.re (P ^ (3 : ℕ)).trace + RCLike.re (R ^ (3 : ℕ)).trace +
        6 * RCLike.re (Q ^ (3 : ℕ)).trace ≤
      RCLike.re ((fromBlocks P Q Q R) ^ (3 : ℕ)).trace := by
  have hP_herm : P.IsHermitian := by
    ext i j; simpa using hM.isHermitian.apply (Sum.inl i) (Sum.inl j)
  have hR_herm : R.IsHermitian := by
    ext i j; simpa using hM.isHermitian.apply (Sum.inr i) (Sum.inr j)
  let M₀ : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    ⟨fromBlocks P 0 0 R, isHermitian_iff_isSelfAdjoint.mp <| by
      simp only [IsHermitian, fromBlocks_conjTranspose, hP_herm.eq, hR_herm.eq, conjTranspose_zero]⟩
  let J : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    ⟨fromBlocks 0 Q Q 0, isHermitian_iff_isSelfAdjoint.mp <| by
      simp only [IsHermitian, fromBlocks_conjTranspose, hQ.isHermitian.eq, conjTranspose_zero]⟩
  let M_sa : ℝ → selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := fun t ↦ M₀ + t • J
  have hM_coe (t : ℝ) : (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜) = fromBlocks P (t • Q) (t • Q) R := by
    ext (i | i) (j | j) <;> simp [M_sa, M₀, J]
  let f : ℝ → ℝ := fun x ↦ x ^ (3 : ℕ)
  have hf_diff : ContDiff ℝ 1 f := contDiff_id.pow 3
  have hf_deriv : deriv f = fun x : ℝ ↦ 3 * x ^ 2 := by
    ext x; dsimp only [f]; rw [(hasDerivAt_pow 3 x).deriv]; norm_num
  let F : ℝ → ℝ := fun t ↦ RCLike.re (traceSpectralFun f (M_sa t))
  let G : ℝ → ℝ := fun t ↦ 6 * t ^ 2 * RCLike.re (Q ^ (3 : ℕ)).trace
  let F' : ℝ → ℝ := fun t ↦ 6 * t * RCLike.re ((P + R) * Q ^ 2).trace
  let G' : ℝ → ℝ := fun t ↦ 12 * t * RCLike.re (Q ^ (3 : ℕ)).trace
  have hF_deriv (t : ℝ) : HasDerivAt F (F' t) t := by
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℝ (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := Matrix.l2OpNormedAlgebraReal
    let _ : NormedSpace ℝ (selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜)) :=
      { norm_smul_le := fun r x ↦ norm_smul_le r (x : Matrix (n ⊕ n) (n ⊕ n) 𝕜) }
    have hM_deriv : HasDerivAt M_sa J t :=
      ((hasDerivAt_const t M₀).fun_add ((hasDerivAt_id t).smul_const J)).congr_deriv
        (by rw [one_smul, zero_add])
    have hd : HasDerivAt (fun s ↦ traceSpectralFun f (M_sa s))
        (traceSpectralGradCLM f (M_sa t) J) t :=
      (hasFDerivAt_traceSpectralFun hf_diff (M_sa t)).comp_hasDerivAt t hM_deriv
    refine (RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    rw [RCLike.reCLM_apply, traceSpectralGradCLM_apply, hf_deriv]
    have hcfc3 : cfc (fun x : ℝ ↦ 3 * x ^ 2) (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜) =
        (3 : ℝ) • (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜) ^ 2 := by
      rw [cfc_const_mul (3 : ℝ) (fun x : ℝ ↦ x ^ 2) (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜)
        ((M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜).finite_real_spectrum.continuousOn _),
        cfc_pow_id (R := ℝ) (p := IsSelfAdjoint) (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜) 2
          (M_sa t).property]
    rw [hcfc3, smul_mul_assoc, trace_smul, hM_coe t,
      show (J : Matrix (n ⊕ n) (n ⊕ n) 𝕜) = fromBlocks 0 Q Q 0 from rfl,
      sq, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, zero_add, add_zero, trace_fromBlocks, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, Matrix.mul_assoc,
      RCLike.real_smul_eq_coe_mul, map_add, RCLike.re_ofReal_mul]
    rw [trace_mul_comm Q (R * Q), Matrix.mul_assoc R Q Q, trace_mul_comm Q (P * Q),
      Matrix.mul_assoc P Q Q, ← sq]
    dsimp only [F']; rw [Matrix.add_mul, trace_add, map_add]; ring
  have hG_deriv (t : ℝ) : HasDerivAt G (G' t) t :=
    (hasDerivAt_mul_const' (hasDerivAt_const_mul' 6 (hasDerivAt_pow 2 t))
      (RCLike.re (Q ^ (3 : ℕ)).trace)).congr_deriv (by ring)
  have hQ2_psd : (Q ^ 2).PosSemidef := by
    rw [sq]; nth_rw 1 [← hQ.isHermitian.eq]; exact posSemidef_conjTranspose_mul_self Q
  have hle : (F - G) 0 ≤ (F - G) 1 := by
    refine le_one_of_continuousOn_of_hasDerivAt_nonneg (h' := F' - G')
      (fun t _ ↦ ((hF_deriv t).sub (hG_deriv t)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    refine ⟨(hF_deriv t).sub (hG_deriv t), ?_⟩
    have htr := re_trace_mul_le_of_fromBlocks hM hQ.isHermitian hQ2_psd
    rw [← pow_succ'] at htr
    change 0 ≤ F' t - G' t; dsimp only [F', G']; nlinarith [ht.1]
  have hF0 : F 0 = RCLike.re (P ^ (3 : ℕ)).trace + RCLike.re (R ^ (3 : ℕ)).trace := by
    dsimp only [F, f]
    rw [traceSpectralFun_def,
      cfc_pow_id (R := ℝ) (p := IsSelfAdjoint) (M_sa 0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) 3
        (M_sa 0).property,
      hM_coe 0, zero_smul]
    have hpow : (fromBlocks P (0 : Matrix n n 𝕜) 0 R) ^ (3 : ℕ) =
        fromBlocks (P ^ (3 : ℕ)) 0 0 (R ^ (3 : ℕ)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
    rw [hpow, trace_fromBlocks, map_add]
  have hF1 : F 1 = RCLike.re ((fromBlocks P Q Q R) ^ (3 : ℕ)).trace := by
    dsimp only [F, f]
    rw [traceSpectralFun_def,
      cfc_pow_id (R := ℝ) (p := IsSelfAdjoint) (M_sa 1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) 3
        (M_sa 1).property,
      hM_coe 1, one_smul]
  change F 0 - G 0 ≤ F 1 - G 1 at hle
  simp only [G, sq, mul_zero, mul_one] at hle
  linarith [hle, hF0, hF1]

end CaseThree

/-! ### Interior `3 < p < 4` via Second-Order Hessian and Integral Representation -/

section CaseThreeFour

private lemma dslope_deriv_rpow_ge {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : p ∈ Ioo (3 : ℝ) 4) {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i j : ι) :
    p * (p - 1) * ((hA.isHermitian.eigenvalues i + hA.isHermitian.eigenvalues j) / 2) ^ (p - 2) ≤
      dslope (deriv (fun x : ℝ ↦ x ^ p))
        (hA.isHermitian.eigenvalues i) (hA.isHermitian.eigenvalues j) := by
  let f : ℝ → ℝ := fun x ↦ x ^ p
  let a := hA.isHermitian.eigenvalues i
  let b := hA.isHermitian.eigenvalues j
  have ha : 0 < a := hA.eigenvalues_pos i
  have hb : 0 < b := hA.eigenvalues_pos j
  let m := (a + b) / 2
  have hm : 0 < m := by positivity
  let r := p - 2
  have hr : r ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    (contDiffOn_two_rpow_Ioi p).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hseg_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * a + u * b := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) ha.le) (mul_pos hu0 hb)
  have hdd (y : ℝ) (hy : 0 < y) : deriv (deriv f) y = p * (p - 1) * y ^ r := by
    have hfg : deriv f =ᶠ[𝓝 y] fun z : ℝ ↦ p * z ^ (p - 1) :=
      Filter.Eventually.mono (Ioi_mem_nhds hy) fun z hz ↦ (hasDerivAt_rpow_of_pos p hz).deriv
    rw [hfg.deriv_eq, (hasDerivAt_const_mul' p (hasDerivAt_rpow_of_pos (p - 1) hy)).deriv]
    dsimp only [r]; ring_nf
  have hd_int := dividedDiffMatrix_eq_integral isOpen_Ioi (convex_Ioi 0) hf1 A hA.isHermitian
    (posDef_spectrum_subset_Ioi hA) i j
  rw [dividedDiffMatrix_apply] at hd_int
  have hd_eq : dslope (deriv f) a b =
      ∫ u in (0 : ℝ)..1, p * (p - 1) * ((1 - u) * a + u * b) ^ r := by
    rw [hd_int]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hdd _ (hseg_pos u hu)
  rw [hd_eq]
  let g_lb : ℝ → ℝ := fun u ↦ p * (p - 1) * (m ^ r + r * m ^ (r - 1) * (u - 1 / 2) * (b - a))
  have hmono : ∫ u in (0 : ℝ)..1, g_lb u ≤
      ∫ u in (0 : ℝ)..1, p * (p - 1) * ((1 - u) * a + u * b) ^ r := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous g_lb).intervalIntegrable 0 1)
      ((continuousOn_const.mul ((continuousOn_rpow_Ioi r).comp (by fun_prop)
        fun u hu ↦ hseg_pos u hu)).intervalIntegrable_of_Icc zero_le_one) fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith [hp.1]) (by linarith [hp.1]))
    have hdiff : (1 - u) * a + u * b - m = (u - 1 / 2) * (b - a) := by dsimp [m]; ring
    simpa only [hdiff, mul_assoc] using rpow_tangent_ineq hr hm (hseg_pos u hu)
  have hval : ∫ u in (0 : ℝ)..1, g_lb u = p * (p - 1) * m ^ r := by
    have hlin : ∫ u in (0 : ℝ)..1, (u - 1 / 2 : ℝ) = 0 := by
      have hsymm :
          (∫ u in (0 : ℝ)..1, (1 - u - 1 / 2 : ℝ)) = ∫ u in (0 : ℝ)..1, (u - 1 / 2 : ℝ) := by
        simpa using intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u - 1 / 2) 1
          (a := 0) (b := 1)
      have hneg :
          (∫ u in (0 : ℝ)..1, (1 - u - 1 / 2 : ℝ)) = -∫ u in (0 : ℝ)..1, (u - 1 / 2 : ℝ) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      linarith
    have hg_eq : ∀ u : ℝ, g_lb u = p * (p - 1) * m ^ r +
        (p * (p - 1) * r * m ^ (r - 1) * (b - a)) * (u - 1 / 2) := fun u ↦ by
      dsimp [g_lb]; ring
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ p * (p - 1) * m ^ r)
        (g := fun u : ℝ ↦ p * (p - 1) * r * m ^ (r - 1) * (b - a) * (u - 1 / 2))
        intervalIntegrable_const
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlin]
    simp
  exact hval ▸ hmono

private lemma re_trace_hermitian_sq_eq_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι 𝕜) (hU : U ∈ unitaryGroup ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    ∑ i : ι, ∑ j : ι, ‖(Uᴴ * B * U) i j‖ ^ 2 = RCLike.re (B ^ 2).trace := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hBU : (Uᴴ * B * U).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hB.eq, Matrix.mul_assoc]
  have hsq : (Uᴴ * B * U) ^ 2 = Uᴴ * B ^ 2 * U := by
    rw [sq, sq, Matrix.mul_assoc (Uᴴ * B) U, ← Matrix.mul_assoc U (Uᴴ * B),
      ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have htr : (B ^ 2).trace = ((Uᴴ * B * U) ^ 2).trace := by
    rw [hsq, Matrix.mul_assoc Uᴴ, trace_mul_comm, Matrix.mul_assoc (B ^ 2) U Uᴴ, hUU,
      Matrix.mul_one]
  rw [htr, sq, trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar : (Uᴴ * B * U) j i = star ((Uᴴ * B * U) i j) := (hBU.apply j i).symm
  rw [hstar, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma re_trace_mul_hermitian_pair {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M A B : Matrix ι ι 𝕜} (hM : M.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (M * (A * B)).trace =
      ∑ i : ι, hM.eigenvalues i * ∑ j : ι, RCLike.re
        (star (((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * A * hM.eigenvectorUnitary) i j) *
          ((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * B * hM.eigenvectorUnitary) i j) := by
  let U : Matrix ι ι 𝕜 := (hM.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
  have hBU : (Uᴴ * B * U).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hB.eq, Matrix.mul_assoc]
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  have hconj : Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    rw [Matrix.mul_assoc (Uᴴ * A) U, ← Matrix.mul_assoc U (Uᴴ * B),
      ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have htr : (M * (A * B)).trace =
      (diagonal (RCLike.ofReal ∘ hM.eigenvalues) * ((Uᴴ * A * U) * (Uᴴ * B * U))).trace := by
    calc (M * (A * B)).trace
        = (U * (diagonal (RCLike.ofReal ∘ hM.eigenvalues) * (Uᴴ * (A * B)))).trace := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
      _ = (diagonal (RCLike.ofReal ∘ hM.eigenvalues) * (Uᴴ * (A * B)) * U).trace :=
            trace_mul_comm U _
      _ = _ := by rw [Matrix.mul_assoc _ (Uᴴ * (A * B)) U, hconj]
  rw [htr, trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Function.comp_apply, RCLike.re_ofReal_mul]
  congr 1
  have hstar : (Uᴴ * B * U) j i = star ((Uᴴ * B * U) i j) := (hBU.apply j i).symm
  rw [hstar, ← RCLike.conj_re (_ * _), ← RCLike.star_def, star_mul, star_star, mul_comm]

private lemma re_trace_mul_hermitian_mul_eq_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M X J : Matrix ι ι 𝕜} (hM : M.IsHermitian) (hX : X.IsHermitian) (hJ : J.IsHermitian) :
    2 * ∑ i : ι, ∑ j : ι, ((hM.eigenvalues i + hM.eigenvalues j) / 2) *
        RCLike.re (star (((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * X *
          hM.eigenvectorUnitary) i j) *
          ((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * J * hM.eigenvectorUnitary) i j) =
      RCLike.re (M * (X * J + J * X)).trace := by
  let U : Matrix ι ι 𝕜 := (hM.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hXU : (Uᴴ * X * U).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hX.eq, Matrix.mul_assoc]
  have hJU : (Uᴴ * J * U).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hJ.eq, Matrix.mul_assoc]
  have h1 : RCLike.re (M * (X * J)).trace = ∑ i : ι, hM.eigenvalues i * ∑ j : ι,
      RCLike.re (star ((Uᴴ * X * U) i j) * (Uᴴ * J * U) i j) :=
    re_trace_mul_hermitian_pair hM hJ (A := X)
  have h2 : RCLike.re (M * (J * X)).trace = ∑ i : ι, hM.eigenvalues i * ∑ j : ι,
      RCLike.re (star ((Uᴴ * J * U) i j) * (Uᴴ * X * U) i j) :=
    re_trace_mul_hermitian_pair hM hX (A := J)
  have hswap : ∑ i : ι, ∑ j : ι, hM.eigenvalues j *
        RCLike.re (star ((Uᴴ * X * U) i j) * (Uᴴ * J * U) i j) = RCLike.re (M * (J * X)).trace := by
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsi : (Uᴴ * J * U) j i = star ((Uᴴ * J * U) i j) := (hJU.apply j i).symm
    have hsx : (Uᴴ * X * U) i j = star ((Uᴴ * X * U) j i) := (hXU.apply i j).symm
    rw [hsx, hsi, star_star, star_star, mul_comm ((Uᴴ * X * U) j i)]
  rw [Matrix.mul_add, trace_add, map_add, h1, ← hswap]
  dsimp only [U]
  simp_rw [Finset.mul_sum, add_div, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma re_trace_mul_hermitian_sq_eq_sum {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M B : Matrix ι ι 𝕜} (hM : M.IsHermitian) (hB : B.IsHermitian) :
    ∑ i : ι, ∑ j : ι, ((hM.eigenvalues i + hM.eigenvalues j) / 2) *
        ‖((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * B * hM.eigenvectorUnitary) i j‖ ^ 2 =
      RCLike.re (M * B ^ 2).trace := by
  have hm := re_trace_mul_hermitian_mul_eq_sum hM hB hB
  have hsq_term (i j : ι) : RCLike.re (star (((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * B *
      hM.eigenvectorUnitary) i j) * ((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * B *
      hM.eigenvectorUnitary) i j) = ‖((hM.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * B *
      hM.eigenvectorUnitary) i j‖ ^ 2 := by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simp_rw [hsq_term] at hm
  have htr : RCLike.re (M * (B * B + B * B)).trace = 2 * RCLike.re (M * B ^ 2).trace := by
    rw [sq, ← two_smul ℝ (B * B), Matrix.mul_smul, trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul]
  linarith

private lemma point_completing_square_rpowIntegrand₁₂ {𝕜 : Type*} [RCLike 𝕜] {r s x : ℝ}
    (hs : 0 < s) (hx : 0 < x) (w z : 𝕜) :
    s ^ (r - 1) * ((x / s) * (2 * RCLike.re (star w * z) - ‖w‖ ^ 2) - ‖w‖ ^ 2) ≤
      Real.rpowIntegrand₁₂ r s x * ‖z‖ ^ 2 := by
  let a : ℝ := x / (x + s)
  have hnorm (u : 𝕜) : ‖u‖ ^ 2 = RCLike.re (star u * u) := by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hsq_exp : ‖w - (a : 𝕜) * z‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * a * RCLike.re (star w * z) + a ^ 2 * ‖z‖ ^ 2 := by
    rw [hnorm (w - (a : 𝕜) * z), hnorm w, hnorm z, star_sub, star_mul, RCLike.star_def,
      RCLike.conj_ofReal, ← RCLike.star_def]
    have hmul : (star w - star z * (a : 𝕜)) * (w - (a : 𝕜) * z) =
        star w * w - ((a : 𝕜) * (star w * z) + (a : 𝕜) * (star z * w)) +
          ((a ^ 2 : ℝ) : 𝕜) * (star z * z) := by push_cast; ring
    have hsym : RCLike.re (star z * w) = RCLike.re (star w * z) := by
      rw [← RCLike.conj_re (star w * z), ← RCLike.star_def, star_mul, star_star]
    rw [hmul, map_add, map_sub, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul, hsym]; ring
  have hnonneg : 0 ≤ ((x + s) / s) * ‖w - (a : 𝕜) * z‖ ^ 2 := by positivity
  rw [hsq_exp] at hnonneg
  have hid : ((x + s) / s) * (‖w‖ ^ 2 - 2 * a * RCLike.re (star w * z) + a ^ 2 * ‖z‖ ^ 2) =
      (s⁻¹ * x + s * (s + x)⁻¹ - 1) * ‖z‖ ^ 2 -
        ((x / s) * (2 * RCLike.re (star w * z) - ‖w‖ ^ 2) - ‖w‖ ^ 2) := by
    dsimp only [a]; field_simp [hs.ne', (by linarith : x + s ≠ 0), (by linarith : s + x ≠ 0)]; ring
  have hmul := mul_le_mul_of_nonneg_left (show (x / s) * (2 * RCLike.re (star w * z) - ‖w‖ ^ 2) -
      ‖w‖ ^ 2 ≤ (s⁻¹ * x + s * (s + x)⁻¹ - 1) * ‖z‖ ^ 2 by linarith)
    (Real.rpow_nonneg hs.le (r - 1))
  simpa only [Real.rpowIntegrand₁₂, ← mul_assoc] using hmul

private lemma cfc_block_resolvent_pointwise_bound {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hQ : Q.PosDef)
    (hM_blk : (fromBlocks P Q Q R).PosSemidef) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hMt : (fromBlocks P (t • Q) (t • Q) R).PosDef) {r s : ℝ} (hs : 0 < s) :
    ∑ k : n, hQ.isHermitian.eigenvalues k ^ 2 *
        (Real.rpowIntegrand₁₂ r s ((1 + t) * hQ.isHermitian.eigenvalues k) +
          Real.rpowIntegrand₁₂ r s ((1 - t) * hQ.isHermitian.eigenvalues k)) ≤
      let U : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := (hMt.isHermitian.eigenvectorUnitary : Matrix _ _ 𝕜)
      let J : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks 0 Q Q 0
      ∑ i : n ⊕ n, ∑ j : n ⊕ n,
        Real.rpowIntegrand₁₂ r s
          ((hMt.isHermitian.eigenvalues i + hMt.isHermitian.eigenvalues j) / 2) *
          ‖(Uᴴ * J * U) i j‖ ^ 2 := by
  let M : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks P (t • Q) (t • Q) R
  let J : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks 0 Q Q 0
  let U : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := (hMt.isHermitian.eigenvectorUnitary : Matrix _ _ 𝕜)
  let lam := hMt.isHermitian.eigenvalues
  let φp : ℝ → ℝ := fun q ↦ (1 + t) * q / ((1 + t) * q + s)
  let φm : ℝ → ℝ := fun q ↦ (1 - t) * q / ((1 - t) * q + s)
  let gA : ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * q * (φp q - φm q)
  let gB : ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * q * (φp q + φm q)
  let A : Matrix n n 𝕜 := cfc gA Q
  let B : Matrix n n 𝕜 := cfc gB Q
  let X₀ : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks A B B A
  have hX₀_herm : X₀.IsHermitian := by
    have hA : A.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate gA Q)
    have hB : B.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate gB Q)
    simp [X₀, IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  have hJ_herm : J.IsHermitian := by
    simp [J, IsHermitian, fromBlocks_conjTranspose, hQ.isHermitian.eq]
  have hpoint :
      ∑ i : n ⊕ n, ∑ j : n ⊕ n,
          s ^ (r - 1) * ((((lam i + lam j) / 2) / s) *
            (2 * RCLike.re (star ((Uᴴ * X₀ * U) i j) * (Uᴴ * J * U) i j) -
              ‖(Uᴴ * X₀ * U) i j‖ ^ 2) - ‖(Uᴴ * X₀ * U) i j‖ ^ 2) ≤
        ∑ i : n ⊕ n, ∑ j : n ⊕ n,
          Real.rpowIntegrand₁₂ r s ((lam i + lam j) / 2) * ‖(Uᴴ * J * U) i j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      point_completing_square_rpowIntegrand₁₂ hs
        (by linarith [hMt.eigenvalues_pos i, hMt.eigenvalues_pos j])
        ((Uᴴ * X₀ * U) i j) ((Uᴴ * J * U) i j)
  have hLHS_sum :
      ∑ i : n ⊕ n, ∑ j : n ⊕ n,
          s ^ (r - 1) * ((((lam i + lam j) / 2) / s) *
            (2 * RCLike.re (star ((Uᴴ * X₀ * U) i j) * (Uᴴ * J * U) i j) -
              ‖(Uᴴ * X₀ * U) i j‖ ^ 2) - ‖(Uᴴ * X₀ * U) i j‖ ^ 2) =
        s ^ (r - 1) * (s⁻¹ * RCLike.re (M * (X₀ * J + J * X₀ - X₀ ^ 2)).trace -
          RCLike.re (X₀ ^ 2).trace) := by
    have h1 := re_trace_mul_hermitian_mul_eq_sum hMt.isHermitian hX₀_herm hJ_herm
    have h2 := re_trace_mul_hermitian_sq_eq_sum hMt.isHermitian hX₀_herm
    have h3 := re_trace_hermitian_sq_eq_sum U hMt.isHermitian.eigenvectorUnitary.property hX₀_herm
    have hsum_split :
        ∑ i : n ⊕ n, ∑ j : n ⊕ n,
            s ^ (r - 1) * ((((lam i + lam j) / 2) / s) *
              (2 * RCLike.re (star ((Uᴴ * X₀ * U) i j) * (Uᴴ * J * U) i j) -
                ‖(Uᴴ * X₀ * U) i j‖ ^ 2) - ‖(Uᴴ * X₀ * U) i j‖ ^ 2) =
          s ^ (r - 1) * (s⁻¹ * (2 * (∑ i, ∑ j, ((lam i + lam j) / 2) *
              RCLike.re (star ((Uᴴ * X₀ * U) i j) * (Uᴴ * J * U) i j)) -
            ∑ i, ∑ j, ((lam i + lam j) / 2) * ‖(Uᴴ * X₀ * U) i j‖ ^ 2) -
            ∑ i, ∑ j, ‖(Uᴴ * X₀ * U) i j‖ ^ 2) := by
      simp only [← Finset.mul_sum, div_eq_inv_mul, mul_sub, Finset.sum_sub_distrib]
      congr 2
      · congr 1
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum_split, h1, h2, h3, Matrix.mul_sub, trace_sub, map_sub]
  let gDiag : ℝ → ℝ := fun q ↦ 2 * gB q * q - gA q ^ 2 - gB q ^ 2
  let gOff : ℝ → ℝ := fun q ↦ 2 * gA q * (q - gB q)
  let gSq : ℝ → ℝ := fun q ↦ gA q ^ 2 + gB q ^ 2
  have hQ_cont (h : ℝ → ℝ) : ContinuousOn h (spectrum ℝ Q) := Q.finite_real_spectrum.continuousOn _
  have hc_add (f₁ f₂ : ℝ → ℝ) : cfc (fun q ↦ f₁ q + f₂ q) Q = cfc f₁ Q + cfc f₂ Q :=
    cfc_add Q f₁ f₂ (hQ_cont f₁) (hQ_cont f₂)
  have hc_sub (f₁ f₂ : ℝ → ℝ) : cfc (fun q ↦ f₁ q - f₂ q) Q = cfc f₁ Q - cfc f₂ Q :=
    cfc_sub f₁ f₂ Q (hQ_cont f₁) (hQ_cont f₂)
  have hc_mul (f₁ f₂ : ℝ → ℝ) : cfc (fun q ↦ f₁ q * f₂ q) Q = cfc f₁ Q * cfc f₂ Q :=
    cfc_mul f₁ f₂ Q (hQ_cont f₁) (hQ_cont f₂)
  have hc_smul (c : ℝ) (f₁ : ℝ → ℝ) : cfc (fun q ↦ c * f₁ q) Q = c • cfc f₁ Q :=
    cfc_const_mul c f₁ Q (hQ_cont f₁)
  have hQ_id : cfc (fun q : ℝ ↦ q) Q = Q := cfc_id' (R := ℝ) Q hQ.isHermitian.isSelfAdjoint
  have hDiag_eq : cfc gDiag Q = B * Q + Q * B - (A * A + B * B) := by
    rw [show gDiag = fun q ↦ (gB q * q + q * gB q) - (gA q * gA q + gB q * gB q) by
      ext q; dsimp [gDiag]; ring]
    rw [hc_sub _ _, hc_add _ _, hc_add _ _, hc_mul gB _, hc_mul _ gB, hc_mul gA gA, hc_mul gB gB,
      hQ_id]
  have hOff_eq : cfc gOff Q = A * Q + Q * A - (A * B + B * A) := by
    rw [show gOff = fun q ↦ (gA q * q + q * gA q) - (gA q * gB q + gB q * gA q) by
      ext q; dsimp [gOff]; ring]
    rw [hc_sub _ _, hc_add _ _, hc_add _ _, hc_mul gA _, hc_mul _ gA, hc_mul gA gB, hc_mul gB gA,
      hQ_id]
  have hSq_eq : cfc gSq Q = A * A + B * B := by
    rw [show gSq = fun q ↦ gA q * gA q + gB q * gB q by ext q; dsimp [gSq]; ring]
    rw [hc_add _ _, hc_mul gA gA, hc_mul gB gB]
  have hblk_comb : X₀ * J + J * X₀ - X₀ ^ 2 =
      fromBlocks (cfc gDiag Q) (cfc gOff Q) (cfc gOff Q) (cfc gDiag Q) := by
    rw [hDiag_eq, hOff_eq]
    simp only [X₀, J, sq, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    ext (i | i) (j | j)
    · simp
    · simp
    · simp [add_comm (B * A) (A * B)]
    · simp [add_comm (B * B) (A * A)]
  have htr_M : RCLike.re (M * (X₀ * J + J * X₀ - X₀ ^ 2)).trace =
      RCLike.re ((P + R) * cfc gDiag Q).trace + 2 * t * RCLike.re (Q * cfc gOff Q).trace := by
    rw [hblk_comb]
    simp only [M, fromBlocks_multiply, trace_fromBlocks, Matrix.smul_mul, trace_add, trace_smul,
      map_add, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    rw [Matrix.add_mul, trace_add, map_add]; ring
  have htr_X₀sq : RCLike.re (X₀ ^ 2).trace = 2 * RCLike.re (cfc gSq Q).trace := by
    simp only [X₀, sq, fromBlocks_multiply, trace_fromBlocks, hSq_eq, map_add,
      add_comm (B * B) (A * A), two_mul]
  have hgDiag_psd : (cfc gDiag Q).PosSemidef := by
    refine posSemidef_cfc_of_nonneg fun q hq ↦ ?_
    have hq_pos : 0 < q := posDef_spectrum_subset_Ioi hQ hq
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hden1 : 0 < (1 + t) * q + s := add_pos (mul_pos (by linarith [ht.1]) hq_pos) hs
    have hden2 : 0 < (1 - t) * q + s := add_pos (mul_pos h1t hq_pos) hs
    have hp_lt : φp q ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (mul_pos (by linarith [ht.1]) hq_pos) hden1,
        (div_lt_one hden1).mpr (lt_add_of_pos_right _ hs)⟩
    have hm_lt : φm q ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (mul_pos h1t hq_pos) hden2,
        (div_lt_one hden2).mpr (lt_add_of_pos_right _ hs)⟩
    rw [show gDiag q = (1 / 2 : ℝ) * q ^ 2 * ((2 * φp q - φp q ^ 2) + (2 * φm q - φm q ^ 2)) by
      dsimp only [gDiag, gA, gB]; ring]
    have h1 : 0 ≤ 2 * φp q - φp q ^ 2 := by nlinarith [hp_lt.1, hp_lt.2]
    have h2 : 0 ≤ 2 * φm q - φm q ^ 2 := by nlinarith [hm_lt.1, hm_lt.2]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg q)) (add_nonneg h1 h2)
  have hLoew := re_trace_mul_le_of_fromBlocks hM_blk hQ.isHermitian hgDiag_psd
  let gTot : ℝ → ℝ := fun q ↦ s⁻¹ * (2 * q * gDiag q + 2 * t * q * gOff q) - 2 * gSq q
  have hTot_eq : s⁻¹ * (2 * RCLike.re (Q * cfc gDiag Q).trace +
        2 * t * RCLike.re (Q * cfc gOff Q).trace) - 2 * RCLike.re (cfc gSq Q).trace =
      RCLike.re (cfc gTot Q).trace := by
    have hcfc_tot : cfc gTot Q =
        s⁻¹ • ((2 : ℝ) • (Q * cfc gDiag Q) + (2 * t) • (Q * cfc gOff Q)) - (2 : ℝ) • cfc gSq Q := by
      rw [show gTot = fun q ↦ s⁻¹ * (2 * (q * gDiag q) + (2 * t) * (q * gOff q)) - 2 * gSq q by
        ext q; dsimp [gTot]; ring]
      rw [hc_sub _ _, hc_smul _ _, hc_add _ _, hc_smul _ _, hc_smul _ _, hc_smul _ _,
        hc_mul _ gDiag, hc_mul _ gOff, hQ_id]
    rw [hcfc_tot, trace_sub, map_sub, trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, trace_add, map_add, trace_smul, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  have hcfc_eval : s ^ (r - 1) * RCLike.re (cfc gTot Q).trace =
      ∑ k : n, hQ.isHermitian.eigenvalues k ^ 2 *
        (Real.rpowIntegrand₁₂ r s ((1 + t) * hQ.isHermitian.eigenvalues k) +
          Real.rpowIntegrand₁₂ r s ((1 - t) * hQ.isHermitian.eigenvalues k)) := by
    rw [IsHermitian.trace_cfc hQ.isHermitian gTot, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.ofReal_re]
    set q := hQ.isHermitian.eigenvalues k
    have hq_pos : 0 < q := hQ.eigenvalues_pos k
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h2t : 0 < 1 - t := sub_pos.mpr ht.2
    have hx1 : (1 + t) * q + s ≠ 0 := ne_of_gt (add_pos (mul_pos h1t hq_pos) hs)
    have hx2 : (1 - t) * q + s ≠ 0 := ne_of_gt (add_pos (mul_pos h2t hq_pos) hs)
    have hrhs_p : Real.rpowIntegrand₁₂ r s ((1 + t) * q) =
        s ^ (r - 1) * (s⁻¹ * ((1 + t) * q) * φp q) := by
      dsimp only [Real.rpowIntegrand₁₂, φp]
      congr 1; rw [add_comm s ((1 + t) * q)]
      field_simp [hs.ne', hx1]; ring
    have hrhs_m : Real.rpowIntegrand₁₂ r s ((1 - t) * q) =
        s ^ (r - 1) * (s⁻¹ * ((1 - t) * q) * φm q) := by
      dsimp only [Real.rpowIntegrand₁₂, φm]
      congr 1; rw [add_comm s ((1 - t) * q)]
      field_simp [hs.ne', hx2]; ring
    have hsp : s * φp q = (1 + t) * q * (1 - φp q) := by
      have hp : φp q * ((1 + t) * q + s) = (1 + t) * q := div_mul_cancel₀ _ hx1
      calc s * φp q = φp q * ((1 + t) * q + s) - (1 + t) * q * φp q := by ring
        _ = (1 + t) * q - (1 + t) * q * φp q := by rw [hp]
        _ = _ := by ring
    have hsm : s * φm q = (1 - t) * q * (1 - φm q) := by
      have hm : φm q * ((1 - t) * q + s) = (1 - t) * q := div_mul_cancel₀ _ hx2
      calc s * φm q = φm q * ((1 - t) * q + s) - (1 - t) * q * φm q := by ring
        _ = (1 - t) * q - (1 - t) * q * φm q := by rw [hm]
        _ = _ := by ring
    have htot_mul : s * gTot q = q ^ 2 * ((1 + t) * q * φp q + (1 - t) * q * φm q) := by
      have hgSq_mul : s * (2 * gSq q) =
          q ^ 2 * ((1 + t) * q * (φp q - φp q ^ 2) + (1 - t) * q * (φm q - φm q ^ 2)) := by
        calc s * (2 * gSq q)
            = q ^ 2 * (φp q * (s * φp q) + φm q * (s * φm q)) := by
                dsimp only [gSq, gA, gB]; ring
          _ = q ^ 2 * (φp q * ((1 + t) * q * (1 - φp q)) +
                φm q * ((1 - t) * q * (1 - φm q))) := by rw [hsp, hsm]
          _ = _ := by ring
      have hsub : s * gTot q = (2 * q * gDiag q + 2 * t * q * gOff q) - s * (2 * gSq q) := by
        dsimp only [gTot]; rw [mul_sub, ← mul_assoc s s⁻¹, mul_inv_cancel₀ hs.ne', one_mul]
      rw [hsub, hgSq_mul]
      dsimp only [gDiag, gOff, gA, gB]; ring
    have htot_eq :
        gTot q = q ^ 2 * (s⁻¹ * ((1 + t) * q) * φp q + s⁻¹ * ((1 - t) * q) * φm q) := by
      calc gTot q = s⁻¹ * (s * gTot q) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
        _ = s⁻¹ * (q ^ 2 * ((1 + t) * q * φp q + (1 - t) * q * φm q)) := by rw [htot_mul]
        _ = _ := by ring
    rw [hrhs_p, hrhs_m, htot_eq]; ring
  have hcombine : s ^ (r - 1) * RCLike.re (cfc gTot Q).trace ≤
      s ^ (r - 1) * (s⁻¹ * RCLike.re (M * (X₀ * J + J * X₀ - X₀ ^ 2)).trace -
        RCLike.re (X₀ ^ 2).trace) := by
    rw [← hTot_eq, htr_M, htr_X₀sq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.le (r - 1))
    nlinarith [inv_pos.mpr hs, hLoew]
  exact hcfc_eval ▸ (hcombine.trans (hLHS_sum ▸ hpoint))

private lemma hessian_lower_bound_of_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P Q R : Matrix n n 𝕜} (hQ : Q.PosDef) (hM_blk : (fromBlocks P Q Q R).PosSemidef)
    {p : ℝ} (hp : p ∈ Ioo (3 : ℝ) 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hMt : (fromBlocks P (t • Q) (t • Q) R).PosDef) :
    p * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) * RCLike.re (Q ^ p).trace ≤
      RCLike.re (traceSpectralHessianCLM (fun x : ℝ ↦ x ^ p)
        ⟨fromBlocks P (t • Q) (t • Q) R, hMt.isHermitian.isSelfAdjoint⟩
        ⟨fromBlocks 0 Q Q 0, (by simp only [IsHermitian, fromBlocks_conjTranspose,
          hQ.isHermitian.eq, conjTranspose_zero] :
          (fromBlocks (0 : Matrix n n 𝕜) Q Q 0).IsHermitian).isSelfAdjoint⟩
        ⟨fromBlocks 0 Q Q 0, (by simp only [IsHermitian, fromBlocks_conjTranspose,
          hQ.isHermitian.eq, conjTranspose_zero] :
          (fromBlocks (0 : Matrix n n 𝕜) Q Q 0).IsHermitian).isSelfAdjoint⟩) := by
  let r : ℝ := p - 2
  have hr : r ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂ hr
  let M_sa : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    ⟨fromBlocks P (t • Q) (t • Q) R, hMt.isHermitian.isSelfAdjoint⟩
  let J_sa : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    ⟨fromBlocks 0 Q Q 0, (by simp only [IsHermitian, fromBlocks_conjTranspose,
      hQ.isHermitian.eq, conjTranspose_zero] :
      (fromBlocks (0 : Matrix n n 𝕜) Q Q 0).IsHermitian).isSelfAdjoint⟩
  let U : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := (hMt.isHermitian.eigenvectorUnitary : Matrix _ _ 𝕜)
  let lam := hMt.isHermitian.eigenvalues
  let mu := hQ.isHermitian.eigenvalues
  have hlam (k : n ⊕ n) : 0 < lam k := hMt.eigenvalues_pos k
  have hmu (k : n) : 0 < mu k := hQ.eigenvalues_pos k
  have hhess : p * (p - 1) * ∑ i : n ⊕ n, ∑ j : n ⊕ n,
        ((lam i + lam j) / 2) ^ r * ‖(Uᴴ * (J_sa : Matrix (n ⊕ n) (n ⊕ n) 𝕜) * U) i j‖ ^ 2 ≤
      RCLike.re (traceSpectralHessianCLM (fun x : ℝ ↦ x ^ p) M_sa J_sa J_sa) := by
    rw [re_traceSpectralHessianCLM_self_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (dslope_deriv_rpow_ge hp hMt i j)
      (sq_nonneg _)
  let L : ℝ → ℝ := fun s ↦ ∑ k : n, mu k ^ 2 *
    (Real.rpowIntegrand₁₂ r s ((1 + t) * mu k) + Real.rpowIntegrand₁₂ r s ((1 - t) * mu k))
  let Ufun : ℝ → ℝ := fun s ↦ ∑ i : n ⊕ n, ∑ j : n ⊕ n,
    Real.rpowIntegrand₁₂ r s ((lam i + lam j) / 2) *
      ‖(Uᴴ * (J_sa : Matrix (n ⊕ n) (n ⊕ n) 𝕜) * U) i j‖ ^ 2
  have hL_pair := integrable_and_integral_finset_sum' Finset.univ (μ := μ.restrict (Ioi 0))
      (f := fun k s ↦ mu k ^ 2 * (Real.rpowIntegrand₁₂ r s ((1 + t) * mu k) +
        Real.rpowIntegrand₁₂ r s ((1 - t) * mu k))) fun k _ ↦ by
    exact ((hμ ((1 + t) * mu k) (mul_nonneg (by linarith [ht.1]) (hmu k).le)).1.add
      (hμ ((1 - t) * mu k) (mul_nonneg (sub_nonneg.mpr ht.2.le) (hmu k).le)).1).const_mul _
  have hU_in (i j : n ⊕ n) :
      IntegrableOn (fun s ↦ Real.rpowIntegrand₁₂ r s ((lam i + lam j) / 2) *
        ‖(Uᴴ * (J_sa : Matrix (n ⊕ n) (n ⊕ n) 𝕜) * U) i j‖ ^ 2) (Ioi 0) μ :=
    (hμ ((lam i + lam j) / 2)
      (div_nonneg (add_nonneg (hlam i).le (hlam j).le) zero_le_two)).1.mul_const _
  have hU_pair := integrable_and_integral_finset_sum' Finset.univ (μ := μ.restrict (Ioi 0))
    (f := fun i s ↦ ∑ j : n ⊕ n, Real.rpowIntegrand₁₂ r s ((lam i + lam j) / 2) *
      ‖(Uᴴ * (J_sa : Matrix (n ⊕ n) (n ⊕ n) 𝕜) * U) i j‖ ^ 2)
    fun i _ ↦ (integrable_and_integral_finset_sum' Finset.univ fun j _ ↦ hU_in i j).1
  have hmono := setIntegral_mono_on hL_pair.1 hU_pair.1 measurableSet_Ioi fun s hs ↦
    cfc_block_resolvent_pointwise_bound hQ hM_blk ht hMt hs
  have hL_eval : ∫ s in Ioi 0, L s ∂μ = ((1 + t) ^ r + (1 - t) ^ r) * RCLike.re (Q ^ p).trace := by
    change ∫ s, ∑ k : n, mu k ^ 2 * _ ∂(μ.restrict (Ioi 0)) = _
    rw [hL_pair.2, CFC.rpow_eq_cfc_real hQ.posSemidef.nonneg,
      IsHermitian.trace_cfc hQ.isHermitian, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := hμ ((1 + t) * mu k) (mul_nonneg (by linarith [ht.1]) (hmu k).le)
    have h2 := hμ ((1 - t) * mu k) (mul_nonneg (sub_nonneg.mpr ht.2.le) (hmu k).le)
    change ∫ s in Ioi 0, mu k ^ 2 * _ ∂μ = _
    rw [integral_const_mul, integral_add h1.1 h2.1, ← h1.2, ← h2.2,
      Real.mul_rpow (by linarith [ht.1]) (hmu k).le,
      Real.mul_rpow (sub_nonneg.mpr ht.2.le) (hmu k).le, RCLike.ofReal_re]
    have hp_pow : mu k ^ p = mu k ^ 2 * mu k ^ r := by
      rw [← show mu k ^ (2 : ℝ) = mu k ^ (2 : ℕ) by norm_cast, ← Real.rpow_add (hmu k),
        show (2 : ℝ) + r = p by dsimp [r]; ring]
    rw [hp_pow]; ring
  have hU_eval : ∫ s in Ioi 0, Ufun s ∂μ = ∑ i : n ⊕ n, ∑ j : n ⊕ n,
      ((lam i + lam j) / 2) ^ r * ‖(Uᴴ * (J_sa : Matrix (n ⊕ n) (n ⊕ n) 𝕜) * U) i j‖ ^ 2 := by
    change ∫ s, ∑ i : n ⊕ n, _ ∂(μ.restrict (Ioi 0)) = _
    rw [hU_pair.2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(integrable_and_integral_finset_sum' Finset.univ (μ := μ.restrict (Ioi 0))
      fun j _ ↦ hU_in i j).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∫ s in Ioi 0, _ ∂μ = _
    rw [integral_mul_const,
      ← (hμ ((lam i + lam j) / 2)
        (div_nonneg (add_nonneg (hlam i).le (hlam j).le) zero_le_two)).2]
  rw [hL_eval, hU_eval] at hmono
  simpa only [mul_assoc,
    r] using (mul_le_mul_of_nonneg_left hmono (by nlinarith [hp.1])).trans hhess

private lemma le_re_trace_fromBlocks_rpow_of_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hM : (fromBlocks P Q Q R).PosDef) {p : ℝ} (hp : p ∈ Ioo (3 : ℝ) 4) :
    RCLike.re (P ^ p).trace + RCLike.re (R ^ p).trace +
        ((2 : ℝ) ^ p - 2) * RCLike.re (Q ^ p).trace ≤
      RCLike.re ((fromBlocks P Q Q R) ^ p).trace := by
  have hM' : (fromBlocks P Q Qᴴ R).PosDef := by simpa only [hQ.isHermitian.eq] using hM
  let M₀ : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    ⟨fromBlocks P 0 0 R, isHermitian_iff_isSelfAdjoint.mp <| by
      simp only [IsHermitian, fromBlocks_conjTranspose, hP.isHermitian.eq, hR.isHermitian.eq,
        conjTranspose_zero]⟩
  let J : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    ⟨fromBlocks 0 Q Q 0, isHermitian_iff_isSelfAdjoint.mp <| by
      simp only [IsHermitian, fromBlocks_conjTranspose, hQ.isHermitian.eq, conjTranspose_zero]⟩
  let M_sa : ℝ → selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := fun t ↦ M₀ + t • J
  have hM_coe (t : ℝ) : (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜) = fromBlocks P (t • Q) (t • Q) R := by
    ext (i | i) (j | j) <;> simp [M_sa, M₀, J]
  have hMt_pd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (M_sa t : Matrix (n ⊕ n) (n ⊕ n) 𝕜).PosDef :=
    hM_coe t ▸ PosDef.fromBlocks_smul_offDiag hM' hQ.isHermitian ht
  let f : ℝ → ℝ := fun x ↦ x ^ p
  have hf2 : ContDiffOn ℝ 2 f (Ioi 0) := contDiffOn_two_rpow_Ioi p
  have hf1 : ContDiffOn ℝ 1 f (Ioi 0) := hf2.of_le (by norm_num)
  let cQ : ℝ := RCLike.re (Q ^ p).trace
  let F : ℝ → ℝ := fun t ↦ RCLike.re (traceSpectralFun f (M_sa t))
  let F₁ : ℝ → ℝ := fun t ↦ RCLike.re (traceSpectralGradCLM f (M_sa t) J)
  let F₂ : ℝ → ℝ := fun t ↦ RCLike.re (traceSpectralHessianCLM f (M_sa t) J J)
  let G : ℝ → ℝ := fun t ↦ ((1 + t) ^ p + (1 - t) ^ p - 2) * cQ
  let G₁ : ℝ → ℝ := fun t ↦ p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * cQ
  let G₂ : ℝ → ℝ := fun t ↦ p * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2)) * cQ
  have hF_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (F₁ t) t := by
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℝ (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := Matrix.l2OpNormedAlgebraReal
    let _ : NormedSpace ℝ (selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜)) :=
      { norm_smul_le := fun r x ↦ norm_smul_le r (x : Matrix (n ⊕ n) (n ⊕ n) 𝕜) }
    have hM_deriv : HasDerivAt M_sa J t :=
      ((hasDerivAt_const t M₀).fun_add ((hasDerivAt_id t).smul_const J)).congr_deriv
        (by rw [one_smul, zero_add])
    have hd : HasDerivAt (fun s ↦ traceSpectralFun f (M_sa s))
        (traceSpectralGradCLM f (M_sa t) J) t :=
      (hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hf1
        (posDef_spectrum_subset_Ioi (hMt_pd t ht))).comp_hasDerivAt t hM_deriv
    exact RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hF₁_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F₁ (F₂ t) t := by
    let T_J : Matrix (n ⊕ n) (n ⊕ n) 𝕜 →L[ℝ] 𝕜 :=
      { toFun := fun X ↦ (X * (J : Matrix (n ⊕ n) (n ⊕ n) 𝕜)).trace
        map_add' := fun _ _ ↦ by simp [add_mul]
        map_smul' := fun r X ↦ by simp [RCLike.real_smul_eq_coe_mul]
        cont := (continuous_id.matrix_mul continuous_const).matrix_trace }
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℝ (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := Matrix.l2OpNormedAlgebraReal
    let _ : NormedSpace ℝ (selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜)) :=
      { norm_smul_le := fun r x ↦ norm_smul_le r (x : Matrix (n ⊕ n) (n ⊕ n) 𝕜) }
    have hM_deriv : HasDerivAt M_sa J t :=
      ((hasDerivAt_const t M₀).fun_add ((hasDerivAt_id t).smul_const J)).congr_deriv
        (by rw [one_smul, zero_add])
    have hd_spec : HasDerivAt (fun s ↦ spectralFun (deriv f) (M_sa s))
        (daleckiiKreinCLM (deriv f) (M_sa t) J) t :=
      (hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
        (hf2.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
        (posDef_spectrum_subset_Ioi (hMt_pd t ht))).comp_hasDerivAt t hM_deriv
    have hd : HasDerivAt (fun s ↦ traceSpectralGradCLM f (M_sa s) J)
        (traceSpectralHessianCLM f (M_sa t) J J) t :=
      ((T_J.hasFDerivAt.comp_hasDerivAt t hd_spec).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          simp only [T_J, Function.comp_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
            AddHom.coe_mk, spectralFun_def, traceSpectralGradCLM_apply])).congr_deriv
        (by simp only [T_J, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          traceSpectralHessianCLM_apply])
    exact RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hG_deriv (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt G (G₁ t) t := by
    have hd1 := (hasDerivAt_rpow_of_pos p (by linarith [ht.1] : 0 < 1 + t)).comp t
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t))
    have hd2 := (hasDerivAt_rpow_of_pos p (sub_pos.mpr ht.2)).comp t
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
    exact (hasDerivAt_mul_const' ((hd1.fun_add hd2).sub_const 2) cQ).congr_deriv (by ring)
  have hG₁_deriv (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt G₁ (G₂ t) t := by
    have hd1 := (hasDerivAt_rpow_of_pos (p - 1) (by linarith [ht.1] : 0 < 1 + t)).comp t
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t))
    have hd2 := (hasDerivAt_rpow_of_pos (p - 1) (sub_pos.mpr ht.2)).comp t
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
    exact (hasDerivAt_mul_const' (hasDerivAt_const_mul' p (hd1.fun_sub hd2)) cQ).congr_deriv
      (by dsimp only [G₂]; rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have hF₁_0 : F₁ 0 = 0 := by
    have hcfc : cfc (deriv f) (M_sa 0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) =
        fromBlocks (cfc (deriv f) P) 0 0 (cfc (deriv f) R) := by
      rw [hM_coe 0, zero_smul, cfc_fromBlocks_diag hP.isHermitian hR.isHermitian]
    simp only [F₁, traceSpectralGradCLM_apply, hcfc]
    change RCLike.re (fromBlocks (cfc (deriv f) P) 0 0 (cfc (deriv f) R) *
      fromBlocks (0 : Matrix n n 𝕜) Q Q 0).trace = 0
    simp [fromBlocks_multiply]
  have hG₁_0 : G₁ 0 = 0 := by simp [G₁]
  have hF₁_ge_G₁ (b : ℝ) (hb : b ∈ Ico (0 : ℝ) 1) : G₁ b ≤ F₁ b := by
    have hle := le_of_forall_hasDerivAt_nonneg (h := F₁ - G₁) (h' := F₂ - G₂) hb.1 fun t ht ↦ by
      have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hb.2⟩
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb.2.le⟩
      refine ⟨(hF₁_deriv t ht_icc).sub (hG₁_deriv t ht_ico), ?_⟩
      change 0 ≤ F₂ t - G₂ t
      have hlb := hessian_lower_bound_of_posDef hQ hM.posSemidef hp ht_ico
        (PosDef.fromBlocks_smul_offDiag hM' hQ.isHermitian ht_icc)
      have hF₂_eq : F₂ t = RCLike.re (traceSpectralHessianCLM f
          ⟨fromBlocks P (t • Q) (t • Q) R,
            (PosDef.fromBlocks_smul_offDiag hM' hQ.isHermitian
              ht_icc).isHermitian.isSelfAdjoint⟩ J J) :=
        congrArg (fun X ↦ RCLike.re (traceSpectralHessianCLM f X J J)) (Subtype.ext (hM_coe t))
      linarith [hF₂_eq, hlb]
    simp only [Pi.sub_apply, hF₁_0, hG₁_0, sub_zero] at hle; linarith
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (((((Real.continuous_rpow_const (by linarith [hp.1])).comp (by fun_prop)).add
      ((Real.continuous_rpow_const (by linarith [hp.1])).comp (by fun_prop))).sub
      continuous_const).mul continuous_const).continuousOn
  have hfinal := le_one_of_continuousOn_of_hasDerivAt_nonneg (h := F - G) (h' := F₁ - G₁)
    (ContinuousOn.sub (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt) hG_cont)
    fun t ht ↦ ⟨(hF_deriv t ⟨ht.1, ht.2.le⟩).sub (hG_deriv t ht), sub_nonneg.mpr (hF₁_ge_G₁ t ht)⟩
  have hF0 : F 0 = RCLike.re (P ^ p).trace + RCLike.re (R ^ p).trace := by
    dsimp only [F, f]
    rw [traceSpectralFun_def, hM_coe 0, zero_smul,
      ← CFC.rpow_eq_cfc_real (PosSemidef.fromBlocks_diag hP.posSemidef hR.posSemidef).nonneg,
      fromBlocks_diag_rpow hP.posSemidef hR.posSemidef p, trace_fromBlocks, map_add]
  have hF1 : F 1 = RCLike.re ((fromBlocks P Q Q R) ^ p).trace := by
    dsimp only [F, f]
    rw [traceSpectralFun_def, hM_coe 1, one_smul, ← CFC.rpow_eq_cfc_real hM.posSemidef.nonneg]
  have hG0 : G 0 = 0 := by simp only [G, add_zero, sub_zero, Real.one_rpow]; norm_num
  have hG1 : G 1 = ((2 : ℝ) ^ p - 2) * cQ := by
    dsimp only [G]
    rw [sub_self, Real.zero_rpow (by linarith [hp.1] : p ≠ 0), add_zero,
      show (1 : ℝ) + 1 = 2 by norm_num]
  simp only [Pi.sub_apply, hF0, hF1, hG0, hG1, sub_zero] at hfinal; linarith

private lemma le_schattenNorm_rpow_fromBlocks_of_square {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hQ : Q.PosSemidef)
    (hM : (fromBlocks P Q Q R).PosSemidef) {p : ℝ} (hp : p ∈ Ico (3 : ℝ) 4) :
    schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      schattenNorm p (fromBlocks P Q Q R) ^ p := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hP_psd : P.PosSemidef :=
    (show (fromBlocks P Q Q R).submatrix (Sum.inl : n → n ⊕ n) Sum.inl = P by ext i j; rfl) ▸
      hM.submatrix Sum.inl
  have hR_psd : R.PosSemidef :=
    (show (fromBlocks P Q Q R).submatrix (Sum.inr : n → n ⊕ n) Sum.inr = R by ext i j; rfl) ▸
      hM.submatrix Sum.inr
  rw [PosSemidef.schattenNorm_rpow_eq_re_trace hP_psd hp0,
    PosSemidef.schattenNorm_rpow_eq_re_trace hR_psd hp0,
    PosSemidef.schattenNorm_rpow_eq_re_trace hQ hp0,
    PosSemidef.schattenNorm_rpow_eq_re_trace hM hp0]
  rcases eq_or_lt_of_le hp.1 with rfl | hp3
  · have h3 := le_re_trace_fromBlocks_cube_of_square hQ hM
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast P 3 hP_psd.nonneg,
      CFC.rpow_natCast R 3 hR_psd.nonneg, CFC.rpow_natCast Q 3 hQ.nonneg,
      CFC.rpow_natCast _ 3 hM.nonneg]
    norm_num at h3 ⊢; exact h3
  · have hp1 : 1 < p := by linarith [hp.1]
    have h_two_eps (X : Matrix n n 𝕜) (hX : X.PosSemidef) :
        Tendsto (fun ε : ℝ ↦ RCLike.re ((X + (2 * ε) • (1 : Matrix n n 𝕜)) ^ p).trace)
          (𝓝[>] 0) (𝓝 (RCLike.re (X ^ p).trace)) :=
      (PosSemidef.tendsto_re_trace_rpow_add_smul hX
        (_root_.Matrix.PosSemidef.one (n := n) (R := 𝕜)) hp1).comp <|
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp),
          by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact mul_pos two_pos hε⟩
    have hL_tend := ((h_two_eps P hP_psd).add (h_two_eps R hR_psd)).add
      ((PosSemidef.tendsto_re_trace_rpow_add_smul hQ
        (_root_.Matrix.PosSemidef.one (n := n) (R := 𝕜)) hp1).const_mul ((2 : ℝ) ^ p - 2))
    have hR_tend :
        Tendsto (fun ε : ℝ ↦ RCLike.re ((fromBlocks (P + (2 * ε) • (1 : Matrix n n 𝕜))
          (Q + ε • 1) (Q + ε • 1) (R + (2 * ε) • 1)) ^ p).trace) (𝓝[>] 0)
          (𝓝 (RCLike.re ((fromBlocks P Q Q R) ^ p).trace)) := by
      refine (PosSemidef.tendsto_re_trace_rpow_add_smul hM
        (PosDef.fromBlocks_two_one_one_two (𝕜 := 𝕜) (n := n)).posSemidef hp1).congr' ?_
      filter_upwards with ε; congr 3
      ext (i | i) (j | j) <;>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul,
          RCLike.ofReal_ofNat] <;>
        ring
    refine le_of_tendsto_of_tendsto hL_tend hR_tend ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hQε, hMε⟩ := PosSemidef.fromBlocks_add_two_smul_one_posDef hM hQ hε
    have hMε' : (fromBlocks (P + (2 * ε) • (1 : Matrix n n 𝕜)) (Q + ε • 1) (Q + ε • 1)
        (R + (2 * ε) • 1)).PosDef := by
      simpa only [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one,
        hQ.isHermitian.eq] using hMε
    exact le_re_trace_fromBlocks_rpow_of_posDef
      (_root_.Matrix.PosDef.posSemidef_add hP_psd
        ((_root_.Matrix.PosDef.one (n := n) (R := 𝕜)).smul (mul_pos two_pos hε)))
      hQε
      (_root_.Matrix.PosDef.posSemidef_add hR_psd
        ((_root_.Matrix.PosDef.one (n := n) (R := 𝕜)).smul (mul_pos two_pos hε)))
      hMε' ⟨hp3, hp.2⟩

end CaseThreeFour

/-! ### Main Compression Inequality and Equality Witness (`3 ≤ p ≤ 4`) -/

section MainTheorems

private lemma le_schattenNorm_rpow_fromBlocks_of_mem_Ico_three_four {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : p ∈ Ico (3 : ℝ) 4) :
    schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
  have hp0 : 0 < p := by linarith [hp.1]
  obtain ⟨Q'', R'', hQ''_psd, hM''_psd, hnorms⟩ :=
    PosSemidef.exists_polar_reduction_fromBlocks (PosSemidef.fromBlocks_pad hM)
  obtain ⟨hQ''_eq, hR''_eq, hM''_eq⟩ := hnorms hp0
  have hmain := le_schattenNorm_rpow_fromBlocks_of_square hQ''_psd hM''_psd hp
  rw [hQ''_eq, hR''_eq, hM''_eq, schattenNorm_fromBlocks_topLeft P hp0,
    schattenNorm_fromBlocks_topRight Q hp0, schattenNorm_fromBlocks_botRight R hp0,
    schattenNorm_fromBlocks_pad P Q R hp0] at hmain
  exact hmain

/-- **Block compression Schatten `p`-norm lower bound for `3 ≤ p ≤ 4`**. For any positive
semidefinite block matrix `fromBlocks P Q Qᴴ R` over `𝕜` and any `p ∈ [3, 4]`,
`‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p ≤ ‖fromBlocks P Q Qᴴ R‖_p^p`. -/
theorem PosSemidef.le_schattenNorm_rpow_fromBlocks_of_mem_Icc_three_four {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : p ∈ Icc (3 : ℝ) 4) :
    schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
  rcases eq_or_lt_of_le hp.2 with rfl | hp4
  · have hp4_pos : (0 : ℝ) < 4 := by norm_num
    have hc2 : Tendsto (fun q : ℝ ↦ (2 : ℝ) ^ q - 2) (𝓝[<] 4) (𝓝 ((2 : ℝ) ^ (4 : ℝ) - 2)) :=
      ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds).sub tendsto_const_nhds
    have hL := ((tendsto_schattenNorm_rpow_left P hp4_pos).add
      (tendsto_schattenNorm_rpow_left R hp4_pos)).add
      (hc2.mul (tendsto_schattenNorm_rpow_left Q hp4_pos))
    have hR := tendsto_schattenNorm_rpow_left (fromBlocks P Q Qᴴ R) hp4_pos
    exact le_of_tendsto_of_tendsto hL hR <| by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 : ℝ) < 4)] with q hq
      exact le_schattenNorm_rpow_fromBlocks_of_mem_Ico_three_four hM ⟨hq.1.le, hq.2⟩
  · exact le_schattenNorm_rpow_fromBlocks_of_mem_Ico_three_four hM ⟨hp.1, hp4⟩

-- Equality witness on `Fin 1 ⊕ Fin 1` (`3 ≤ p ≤ 4`): taking `P = Q = R = 1` attains equality.
example {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : p ∈ Icc (3 : ℝ) 4) :
    let P : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let Q : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    let R : Matrix (Fin 1) (Fin 1) 𝕜 := 1
    (fromBlocks P Q Qᴴ R).PosSemidef ∧
      schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p =
        schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
  dsimp only
  have hp0 : 0 < p := by linarith [hp.1]
  let I₁ : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  have hM_psd : (fromBlocks I₁ I₁ I₁ᴴ I₁).PosSemidef := by
    rw [show I₁ᴴ = I₁ from conjTranspose_one]; exact posSemidef_fromBlocks_one_one
  refine ⟨hM_psd, ?_⟩
  have h1_norm : schattenNorm p I₁ ^ p = 1 := by
    rw [PosSemidef.schattenNorm_rpow_eq_re_trace (_root_.Matrix.PosSemidef.one (n := Fin 1)
      (R := 𝕜)) hp0, CFC.one_rpow, trace_one, Fintype.card_fin, Nat.cast_one, RCLike.one_re]
  have hM_sq : fromBlocks I₁ I₁ I₁ᴴ I₁ * fromBlocks I₁ I₁ I₁ᴴ I₁ =
      (2 : ℝ) • fromBlocks I₁ I₁ I₁ᴴ I₁ := by
    simp only [I₁, conjTranspose_one, fromBlocks_multiply, Matrix.one_mul]
    ext (i | i) (j | j) <;> simp [two_smul]
  have heig_sq (i : Fin 1 ⊕ Fin 1) :
      hM_psd.isHermitian.eigenvalues i = 0 ∨ hM_psd.isHermitian.eigenvalues i = 2 := by
    let v := hM_psd.isHermitian.eigenvectorBasis i
    have hv0 : v ≠ 0 := fun h ↦ by
      have h1 := hM_psd.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
      simp [v, h] at h1
    have hv : (fromBlocks I₁ I₁ I₁ᴴ I₁) *ᵥ v.ofLp =
        (hM_psd.isHermitian.eigenvalues i : 𝕜) • v.ofLp := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hM_psd.isHermitian.mulVec_eigenvectorBasis i
    have hmul : ((2 * hM_psd.isHermitian.eigenvalues i : ℝ) : 𝕜) • v.ofLp =
        ((hM_psd.isHermitian.eigenvalues i ^ 2 : ℝ) : 𝕜) • v.ofLp := by
      calc _ = ((2 : ℝ) • fromBlocks I₁ I₁ I₁ᴴ I₁) *ᵥ v.ofLp := by
              rw [smul_mulVec, hv, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
                ← RCLike.ofReal_mul]
        _ = (fromBlocks I₁ I₁ I₁ᴴ I₁ * fromBlocks I₁ I₁ I₁ᴴ I₁) *ᵥ v.ofLp := by rw [hM_sq]
        _ = _ := by
              rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, ← RCLike.ofReal_mul, ← sq]
    have hne : v.ofLp ≠ 0 := fun h ↦ hv0 (WithLp.ofLp_injective 2 (by simpa using h))
    have hreal : hM_psd.isHermitian.eigenvalues i ^ 2 = 2 * hM_psd.isHermitian.eigenvalues i :=
      (RCLike.ofReal_injective (smul_left_injective 𝕜 hne hmul)).symm
    rcases mul_eq_zero.mp (by linarith : hM_psd.isHermitian.eigenvalues i *
        (hM_psd.isHermitian.eigenvalues i - 2) = 0) with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h2)
  have htr_sum : hM_psd.isHermitian.eigenvalues (Sum.inl 0) +
      hM_psd.isHermitian.eigenvalues (Sum.inr 0) = 2 := by
    have htr := hM_psd.isHermitian.trace_eq_sum_eigenvalues
    have htr2 : (fromBlocks I₁ I₁ I₁ᴴ I₁).trace = (2 : 𝕜) := by
      simp only [I₁, trace, diag_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
        Matrix.one_apply_eq]
      norm_num
    rw [htr2, ← RCLike.ofReal_ofNat (K := 𝕜) 2] at htr
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ← RCLike.ofReal_add] at htr
    exact (RCLike.ofReal_injective htr).symm
  have hM_norm : schattenNorm p (fromBlocks I₁ I₁ I₁ᴴ I₁) ^ p = (2 : ℝ) ^ p := by
    rw [PosSemidef.schattenNorm_rpow_eq_re_trace hM_psd hp0,
      CFC.rpow_eq_cfc_real hM_psd.nonneg, IsHermitian.trace_cfc hM_psd.isHermitian, map_sum]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.ofReal_re]
    rcases heig_sq (Sum.inl 0) with hL0 | hL2 <;> rcases heig_sq (Sum.inr 0) with hR0 | hR2
    · linarith
    · rw [hL0, hR2, Real.zero_rpow hp0.ne', zero_add]
    · rw [hL2, hR0, Real.zero_rpow hp0.ne', add_zero]
    · linarith
  rw [show (1 : Matrix (Fin 1) (Fin 1) 𝕜) = I₁ from rfl, h1_norm, hM_norm]; ring

end MainTheorems

end PaperLib.Matrix
