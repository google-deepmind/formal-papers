module

public import PaperLib.InformationTheory.QuantumEntropy.PositiveMap
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.InformationTheory.QuantumEntropy.SandwichedRenyi
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Data Processing Inequality for Umegaki Relative Entropy under Positive Trace-Preserving Maps

This module proves the Müller–Hermes–Reeb (2017) data processing inequality for Umegaki quantum
relative entropy under arbitrary positive, trace-preserving linear maps
`Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ`. Starting from Beigi's sandwiched Rényi data processing
inequality (`α > 1`) in `PaperLib.InformationTheory.QuantumEntropy.SandwichedRenyi`, it takes
the derivative limit `α → 1⁺` to establish monotonicity for positive definite references `σ` with
`(Ψ σ).PosDef`, proves support preservation `ker (Ψ σ) ≤ ker (Ψ ρ)` from `ker σ ≤ ker ρ` via a
`2 × 2` projective pinching channel, and extends to arbitrary positive semidefinite operators `ρ, σ`
by depolarizing regularization and operator-monotonicity of the matrix logarithm.

## Main declarations

- `Matrix.relativeEntropy_map_le_of_isPositive_isTracePreserving`: for every positive
  trace-preserving linear map `Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` and all positive semidefinite
  matrices `ρ, σ : Matrix n n ℂ`, `relativeEntropy (Ψ ρ) (Ψ σ) ≤ relativeEntropy ρ σ`.
- `Matrix.exists_strict_data_processing_gap_fin_two`: concrete `Fin 2` non-vacuity witness showing
  strict contraction of relative entropy from `log 2` to `0` under the depolarizing channel.

## References

* Eric A. Carlen, *A monotonicity version of a concavity theorem of Lieb*, arXiv:2203.02789
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Topology
open scoped ComplexOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

section MatrixAux

variable {m : Type*} [Fintype m]

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero
    {A : Matrix m m ℂ} (hA : A.PosSemidef) {w : m → ℂ} (hw : star w ⬝ᵥ (A *ᵥ w) = 0) :
    A *ᵥ w = 0 := by
  classical
  let S : Matrix m m ℂ := cfc Real.sqrt A
  have hS_herm : S.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hSS : S * S = A := by
    dsimp only [S]
    rw [← cfc_mul Real.sqrt Real.sqrt A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
    refine cfc_congr fun x hx ↦ ?_
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hvec : star w ᵥ* S = star (S *ᵥ w) := by
    ext i
    simp only [vecMul, dotProduct, Pi.star_apply, mulVec, star_sum, star_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : S j i = star (S i j) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun hS_herm.eq j) i).symm
    rw [hij, mul_comm]
  have hsum_zero : ∑ i : m, ‖(S *ᵥ w) i‖ ^ 2 = 0 := by
    have hdot : star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = 0 := by
      rw [← hvec, dotProduct_mulVec, vecMul_vecMul, hSS, ← dotProduct_mulVec, hw]
    have hre := congrArg RCLike.re hdot
    simp only [dotProduct, Pi.star_apply, map_sum, map_zero, RCLike.star_def, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
    exact hre
  have hSw : S *ᵥ w = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖(S *ᵥ w) j‖).mp
      hsum_zero i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [← hSS, ← mulVec_mulVec, hSw, mulVec_zero]

private lemma trace_rankOne_mul
    (u : EuclideanSpace ℂ m) (A : Matrix m m ℂ) :
    ((Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)) * A).trace =
      star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma posSemidef_trace_mul_pos
    {Q τ : Matrix m m ℂ} (hQ : Q.PosSemidef) (hQ0 : Q ≠ 0) (hτ : τ.PosDef) :
    0 < RCLike.re (Q * τ).trace := by
  classical
  have h1 : Q * τ = cfc (fun x : ℝ ↦ x) Q * cfc (fun x : ℝ ↦ x) τ := by
    rw [cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint, cfc_id' ℝ τ hτ.isHermitian.isSelfAdjoint]
  rw [h1, IsHermitian.re_trace_cfc_mul_cfc hQ.isHermitian hτ.isHermitian]
  obtain ⟨i, hi⟩ : ∃ i : m, 0 < hQ.isHermitian.eigenvalues i := by
    by_contra hnone; push Not at hnone
    apply hQ0
    rw [hQ.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hall : ∀ i, hQ.isHermitian.eigenvalues i = 0 := fun i ↦
      le_antisymm (hnone i) (hQ.eigenvalues_nonneg i)
    have hdiag : diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues) = (0 : Matrix m m ℂ) := by
      ext a b; simp [diagonal_apply, hall]
    rw [hdiag, mul_zero, zero_mul]
  have hsum_one : ∑ j : m,
      ‖⟪hQ.isHermitian.eigenvectorBasis i, hτ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
    simpa using hτ.isHermitian.eigenvectorBasis.sum_sq_norm_inner_left
      (hQ.isHermitian.eigenvectorBasis i)
  have hj : ∃ j : m,
      0 < ‖⟪hQ.isHermitian.eigenvectorBasis i, hτ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ j : m,
        ‖⟪hQ.isHermitian.eigenvectorBasis i, hτ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (sq_nonneg _)
    linarith
  obtain ⟨j, hj⟩ := hj
  let term (a b : m) : ℝ :=
    hQ.isHermitian.eigenvalues a * hτ.isHermitian.eigenvalues b *
      ‖⟪hQ.isHermitian.eigenvectorBasis a, hτ.isHermitian.eigenvectorBasis b⟫_ℂ‖ ^ 2
  have hterm_nn (a b : m) : 0 ≤ term a b :=
    mul_nonneg (mul_nonneg (hQ.eigenvalues_nonneg a) (hτ.eigenvalues_pos b).le) (sq_nonneg _)
  have hterm : 0 < term i j := mul_pos (mul_pos hi (hτ.eigenvalues_pos j)) hj
  have hinner_le : term i j ≤ ∑ b : m, term i b :=
    Finset.single_le_sum (fun b _ ↦ hterm_nn i b) (Finset.mem_univ j)
  exact lt_of_lt_of_le (hterm.trans_le hinner_le)
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nn a b)
      (Finset.mem_univ i))

end MatrixAux

section RelativeEntropyDPI

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma neg_exp_taylor_bound {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.exp (-y) - 1 + y ∧ Real.exp (-y) - 1 + y ≤ y ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-y)], ?_⟩
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) - 1 + u)
  have hg_deriv (u : ℝ) : HasDerivAt g (u + Real.exp (-u) - 1) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const 2 using 1
      norm_num
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1 + x) (-Real.exp (-u) + 1) u := by
      convert (hexp.fun_sub (hasDerivAt_const u 1)).fun_add (hasDerivAt_id' u) using 1
      ring
    convert h1.fun_sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u _ ↦ ?_
    rw [(hg_deriv u).deriv]
    linarith [Real.add_one_le_exp (-u)]
  have hle := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, sub_self, add_zero] at hle
  linarith

private lemma pos_exp_taylor_bound {M v : ℝ} (hM : 0 ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    0 ≤ Real.exp v - 1 - v ∧ Real.exp v - 1 - v ≤ v ^ 2 / 2 * Real.exp M := by
  refine ⟨by linarith [Real.add_one_le_exp v], ?_⟩
  have hk (u : ℝ) (hu0 : 0 ≤ u) (huM : u ≤ M) : Real.exp u - 1 ≤ u * Real.exp M := by
    let k : ℝ → ℝ := fun x ↦ x * Real.exp M - (Real.exp x - 1)
    have hk_deriv (x : ℝ) : HasDerivAt k (Real.exp M - Real.exp x) x := by
      have hmul : HasDerivAt (fun z : ℝ ↦ z * Real.exp M) (Real.exp M) x := by
        simpa only [one_mul] using (hasDerivAt_id' x).mul_const (Real.exp M)
      convert hmul.fun_sub ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x 1)) using 1
      simp
    have hmono : MonotoneOn k (Set.Icc 0 M) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
        (fun x _ ↦ (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hk_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [(hk_deriv x).deriv]
          linarith [Real.exp_le_exp.mpr (interior_subset hx).2]
    have hle := hmono (Set.left_mem_Icc.mpr hM) ⟨hu0, huM⟩ hu0
    simp only [k, zero_mul, Real.exp_zero, sub_self] at hle
    linarith
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 * Real.exp M - (Real.exp u - 1 - u)
  have hg_deriv (u : ℝ) : HasDerivAt g (u * Real.exp M - (Real.exp u - 1)) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 * Real.exp M) (u * Real.exp M) u := by
      convert ((hasDerivAt_pow 2 u).div_const 2).mul_const (Real.exp M) using 1
      norm_num
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp u - 1) u := by
      convert ((Real.hasDerivAt_exp u).fun_sub (hasDerivAt_const u 1)).fun_sub
        (hasDerivAt_id' u) using 1
      simp
    exact h1.fun_sub h2
  have hmono : MonotoneOn g (Set.Icc 0 M) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        have hx' := interior_subset hx
        linarith [hk x hx'.1 hx'.2]
  have hle := hmono (Set.left_mem_Icc.mpr hM) ⟨hv0, hvM⟩ hv0
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
    Real.exp_zero, sub_self] at hle
  linarith

private lemma scalar_rpow_one_add_sub_bound {C t x : ℝ} (hC : 1 ≤ C) (hx0 : 0 ≤ x)
    (hxC : x ≤ C) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |x ^ (1 + t) - x + t * Real.negMulLog x| ≤ t ^ 2 * (C * (Real.log C) ^ 2 * C / 2 + 2) := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [Real.zero_rpow (by linarith : 1 + t ≠ 0), sub_self, Real.negMulLog_zero,
      mul_zero, add_zero, abs_zero]
    positivity
  rcases le_or_gt x 1 with hx1 | hx1
  · set z := -Real.log x
    have hz_nn : 0 ≤ z := neg_nonneg.mpr (Real.log_nonpos hxpos.le hx1)
    have htz_nn : 0 ≤ t * z := mul_nonneg ht0.le hz_nn
    have h_id : x ^ (1 + t) - x + t * Real.negMulLog x =
        x * (Real.exp (-(t * z)) - 1 + t * z) := by
      rw [Real.rpow_add hxpos, Real.rpow_one, Real.rpow_def_of_pos hxpos, Real.negMulLog]
      have hexp : Real.exp (Real.log x * t) = Real.exp (-(t * z)) := by
        congr 1; simp only [z]; ring
      rw [hexp]
      ring
    have htb := neg_exp_taylor_bound htz_nn
    have hxz : x * z ^ 2 / 2 ≤ 2 := by
      have hexp_half : z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
      have hz_sq : z ^ 2 / 4 ≤ Real.exp z := by
        calc z ^ 2 / 4 = (z / 2) ^ 2 := by ring
          _ ≤ (Real.exp (z / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp_half 2
          _ = Real.exp z := by rw [← Real.exp_natCast_mul]; congr 1; ring
      have hx_exp : x = (Real.exp z)⁻¹ := by
        rw [← Real.exp_neg, show -z = Real.log x by simp [z], Real.exp_log hxpos]
      rw [hx_exp]
      calc (Real.exp z)⁻¹ * z ^ 2 / 2 = 2 * ((z ^ 2 / 4) / Real.exp z) := by ring
        _ ≤ 2 * 1 := by gcongr; exact (div_le_one (Real.exp_pos z)).mpr hz_sq
        _ = 2 := mul_one 2
    have h2le : (2 : ℝ) ≤ C * (Real.log C) ^ 2 * C / 2 + 2 := by
      simp only [le_add_iff_nonneg_left]; positivity
    rw [h_id, abs_of_nonneg (mul_nonneg hxpos.le htb.1)]
    calc x * (Real.exp (-(t * z)) - 1 + t * z) ≤ x * ((t * z) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left htb.2 hxpos.le
      _ = t ^ 2 * (x * z ^ 2 / 2) := by ring
      _ ≤ t ^ 2 * 2 := mul_le_mul_of_nonneg_left hxz (sq_nonneg t)
      _ ≤ t ^ 2 * (C * (Real.log C) ^ 2 * C / 2 + 2) :=
          mul_le_mul_of_nonneg_left h2le (sq_nonneg t)
  · have hlog_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
    have hlog_le : Real.log x ≤ Real.log C := Real.log_le_log hxpos hxC
    have hClog_nn : 0 ≤ Real.log C := hlog_nn.trans hlog_le
    have htlog_le : t * Real.log x ≤ Real.log C :=
      (mul_le_of_le_one_left hlog_nn ht1).trans hlog_le
    have h_id : x ^ (1 + t) - x + t * Real.negMulLog x =
        x * (Real.exp (t * Real.log x) - 1 - t * Real.log x) := by
      rw [Real.rpow_add hxpos, Real.rpow_one, Real.rpow_def_of_pos hxpos, Real.negMulLog]
      rw [mul_comm (Real.log x) t]
      ring
    have htb := pos_exp_taylor_bound hClog_nn (mul_nonneg ht0.le hlog_nn) htlog_le
    rw [Real.exp_log (zero_lt_one.trans_le hC)] at htb
    rw [h_id, abs_of_nonneg (mul_nonneg hxpos.le htb.1)]
    calc x * (Real.exp (t * Real.log x) - 1 - t * Real.log x)
        ≤ x * ((t * Real.log x) ^ 2 / 2 * C) := mul_le_mul_of_nonneg_left htb.2 hxpos.le
      _ ≤ C * ((t * Real.log C) ^ 2 / 2 * C) := by gcongr
      _ = t ^ 2 * (C * (Real.log C) ^ 2 * C / 2) := by ring
      _ ≤ t ^ 2 * (C * (Real.log C) ^ 2 * C / 2 + 2) := by gcongr; linarith

private lemma tendsto_sandwichedRenyiTrace_sub_trace_div
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    Tendsto (fun t : ℝ ↦ (sandwichedRenyiTrace (1 + t) ρ σ - RCLike.re ρ.trace) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace)) := by
  let s : ℝ → ℝ := fun t ↦ -t / (2 * (1 + t))
  let A : ℝ → Matrix n n ℂ := fun t ↦ cfc (fun x : ℝ ↦ x ^ s t) σ
  let M : ℝ → Matrix n n ℂ := fun t ↦ A t * ρ * A t
  have hs_eq (t : ℝ) : (1 - (1 + t)) / (2 * (1 + t)) = s t := by
    simp only [s]; ring
  have hs_tendsto : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt s 0 :=
      ContinuousAt.div continuousAt_neg (continuousAt_const.mul
        (continuousAt_const.add continuousAt_id)) (by norm_num)
    simpa [s] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hA_tendsto : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (1 : Matrix n n ℂ)) := by
    have hA_eq : A = fun t ↦ spectralCpow σ (s t : ℂ) :=
      funext fun t ↦ (hσ.spectralCpow_ofReal (s t)).symm
    rw [hA_eq]
    have h0 := (hσ.continuous_spectralCpow.comp Complex.continuous_ofReal).tendsto 0
    dsimp only [Function.comp_def] at h0
    rw [Complex.ofReal_zero, hσ.spectralCpow_zero] at h0
    exact h0.comp hs_tendsto
  have hM_tendsto : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
    simpa only [one_mul, mul_one] using (hA_tendsto.mul tendsto_const_nhds).mul hA_tendsto
  have hterm1 : Tendsto (fun t : ℝ ↦ (RCLike.re (M t).trace - RCLike.re ρ.trace) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-RCLike.re (ρ * cfc Real.log σ).trace)) := by
    have hMtr (t : ℝ) :
        RCLike.re (M t).trace =
          ∑ i : n, ∑ j : n,
            (hσ.isHermitian.eigenvalues i) ^ (2 * s t) * hρ.isHermitian.eigenvalues j *
              ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      have hcyc : (M t).trace =
          (cfc (fun x : ℝ ↦ x ^ (2 * s t)) σ * cfc (fun x : ℝ ↦ x) ρ).trace := by
        dsimp only [M, A]
        rw [trace_mul_cycle (cfc (fun x ↦ x ^ s t) σ) ρ (cfc (fun x ↦ x ^ s t) σ),
          hσ.cfc_rpow_mul_cfc_rpow (s t) (s t), ← two_mul,
          cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
      rw [hcyc, IsHermitian.re_trace_cfc_mul_cfc hσ.isHermitian hρ.isHermitian]
    have hρtr :
        RCLike.re ρ.trace =
          ∑ i : n, ∑ j : n,
            (1 : ℝ) * hρ.isHermitian.eigenvalues j *
              ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      have hid : ρ = cfc (fun _ : ℝ ↦ (1 : ℝ)) σ * cfc (fun x : ℝ ↦ x) ρ := by
        rw [cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint, one_mul,
          cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
      conv_lhs => rw [hid, IsHermitian.re_trace_cfc_mul_cfc hσ.isHermitian hρ.isHermitian]
    have hlogtr :
        -RCLike.re (ρ * cfc Real.log σ).trace =
          ∑ i : n, ∑ j : n,
            (-Real.log (hσ.isHermitian.eigenvalues i)) * hρ.isHermitian.eigenvalues j *
              ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      rw [trace_mul_comm ρ (cfc Real.log σ),
        show cfc Real.log σ * ρ = cfc Real.log σ * cfc (fun x : ℝ ↦ x) ρ by
          rw [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint],
        IsHermitian.re_trace_cfc_mul_cfc hσ.isHermitian hρ.isHermitian, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    let g_sum : ℝ → ℝ := fun t ↦
      ∑ i : n, ∑ j : n,
        (hσ.isHermitian.eigenvalues i) ^ (2 * s t) * hρ.isHermitian.eigenvalues j *
          ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2
    have hg_deriv : HasDerivAt g_sum (-RCLike.re (ρ * cfc Real.log σ).trace) 0 := by
      rw [hlogtr]
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      have hpos : 0 < hσ.isHermitian.eigenvalues i := hσ.eigenvalues_pos i
      have hs2_deriv : HasDerivAt (fun t : ℝ ↦ 2 * s t) (-1) 0 := by
        have h2s : (fun t : ℝ ↦ 2 * s t) = fun t ↦ -t / (1 + t) := by
          ext t; simp only [s]
          by_cases h : 1 + t = 0
          · simp [h]
          · field_simp [h]
        rw [h2s]
        have hd := (hasDerivAt_id' (0 : ℝ)).neg.div ((hasDerivAt_id' (0 : ℝ)).const_add 1)
          (by norm_num)
        convert hd using 1
        norm_num
      have hrpow_deriv : HasDerivAt (fun t : ℝ ↦ (hσ.isHermitian.eigenvalues i) ^ (2 * s t))
          (-Real.log (hσ.isHermitian.eigenvalues i)) 0 := by
        convert hs2_deriv.const_rpow hpos using 1
        simp only [s, neg_zero, zero_div, mul_zero, Real.rpow_zero]
        ring
      exact (hrpow_deriv.mul_const _).mul_const _
    have hg0 : g_sum 0 = RCLike.re ρ.trace := by
      simp only [g_sum, s, neg_zero, zero_div, mul_zero, Real.rpow_zero, hρtr]
    refine ((hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsGT_le_nhdsNE 0)).congr' (eventually_mem_nhdsWithin.mono fun t _ ↦ ?_)
    simp only [slope_def_field, g_sum, hMtr t, hg0, sub_zero]
  have hterm2 : Tendsto (fun t : ℝ ↦ -(M t).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (-ρ.vonNeumannEntropy)) := by
    have hent_cont : ContinuousOn (fun X : Matrix n n ℂ ↦ -X.vonNeumannEntropy)
        {X : Matrix n n ℂ | X.IsHermitian} := by
      have hvn : (fun X : Matrix n n ℂ ↦ -X.vonNeumannEntropy) =
          fun X ↦ -RCLike.re (cfc Real.negMulLog X).trace :=
        funext fun X ↦ by rw [vonNeumannEntropy_def]
      rw [hvn]
      exact ((RCLike.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn
        (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)).neg
    exact (hent_cont.continuousWithinAt hρ.isHermitian).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_tendsto
        (eventually_mem_nhdsWithin.mono fun t _ ↦
          (sandwichedRenyiTrace_posSemidef_inner (σ := σ) hρ (s t)).isHermitian))
  have hterm3 : Tendsto (fun t : ℝ ↦
        (sandwichedRenyiTrace (1 + t) ρ σ - RCLike.re (M t).trace +
          t * (M t).vonNeumannEntropy) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hMbdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖M t‖ ≤ ‖ρ‖ + 1 := by
      have hnorm_t := (continuous_norm.tendsto ρ).comp hM_tendsto
      exact (hnorm_t.eventually (gt_mem_nhds (by linarith : ‖ρ‖ < ‖ρ‖ + 1))).mono
        fun _ h ↦ h.le
    let C : ℝ := ‖ρ‖ + 1
    have hC : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg ρ]
    let K : ℝ := C * (Real.log C) ^ 2 * C / 2 + 2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖(sandwichedRenyiTrace (1 + t) ρ σ - RCLike.re (M t).trace +
          t * (M t).vonNeumannEntropy) / t‖ ≤
          ((Fintype.card n : ℝ) * K) * t := by
      filter_upwards [eventually_mem_nhdsWithin,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), hMbdd] with t ht ht1 hMt
      have ht_pos : 0 < t := ht
      have hMt_psd := sandwichedRenyiTrace_posSemidef_inner (σ := σ) hρ (s t)
      have hLHS : sandwichedRenyiTrace (1 + t) ρ σ =
          ∑ j : n, hMt_psd.isHermitian.eigenvalues j ^ (1 + t) := by
        rw [sandwichedRenyiTrace_def, hs_eq t]
        change RCLike.re (cfc (fun x : ℝ ↦ x ^ (1 + t)) (M t)).trace = _
        rw [hMt_psd.isHermitian.trace_cfc, map_sum]
        simp only [RCLike.ofReal_re]
      have hMtr_sum : RCLike.re (M t).trace = ∑ j : n, hMt_psd.isHermitian.eigenvalues j := by
        rw [hMt_psd.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
      have hMent_sum : (M t).vonNeumannEntropy =
          ∑ j : n, Real.negMulLog (hMt_psd.isHermitian.eigenvalues j) :=
        hMt_psd.isHermitian.vonNeumannEntropy_eq_sum_negMulLog
      have hsum_diff :
          sandwichedRenyiTrace (1 + t) ρ σ - RCLike.re (M t).trace +
            t * (M t).vonNeumannEntropy =
            ∑ j : n, (hMt_psd.isHermitian.eigenvalues j ^ (1 + t) -
              hMt_psd.isHermitian.eigenvalues j +
              t * Real.negMulLog (hMt_psd.isHermitian.eigenvalues j)) := by
        rw [hLHS, hMtr_sum, hMent_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
      have heig_le (j : n) : hMt_psd.isHermitian.eigenvalues j ≤ C := by
        have h1 : |hMt_psd.isHermitian.eigenvalues j| ≤ ‖M t‖ := by
          rw [hMt_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
          exact norm_le_pi_norm hMt_psd.isHermitian.eigenvalues j
        exact (le_abs_self _).trans (h1.trans hMt)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos, hsum_diff]
      calc |∑ j : n, (hMt_psd.isHermitian.eigenvalues j ^ (1 + t) -
              hMt_psd.isHermitian.eigenvalues j +
              t * Real.negMulLog (hMt_psd.isHermitian.eigenvalues j))| / t
          ≤ (∑ j : n, |hMt_psd.isHermitian.eigenvalues j ^ (1 + t) -
              hMt_psd.isHermitian.eigenvalues j +
              t * Real.negMulLog (hMt_psd.isHermitian.eigenvalues j)|) / t :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) ht_pos.le
        _ ≤ (∑ _j : n, t ^ 2 * K) / t :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun j _ ↦ scalar_rpow_one_add_sub_bound hC
                (hMt_psd.eigenvalues_nonneg j) (heig_le j) ht_pos ht1.2.le)
              ht_pos.le
        _ = ((Fintype.card n : ℝ) * K) * t := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [ht_pos.ne']
    have hzero : Tendsto (fun t : ℝ ↦ ((Fintype.card n : ℝ) * K) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ ((Fintype.card n : ℝ) * K) * t) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hzero
  have hsum : Tendsto (fun t : ℝ ↦
        (RCLike.re (M t).trace - RCLike.re ρ.trace) / t + (-(M t).vonNeumannEntropy) +
        (sandwichedRenyiTrace (1 + t) ρ σ - RCLike.re (M t).trace +
          t * (M t).vonNeumannEntropy) / t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-RCLike.re (ρ * cfc Real.log σ).trace + (-ρ.vonNeumannEntropy) + 0)) :=
    (hterm1.add hterm2).add hterm3
  have hlim_eq : (-RCLike.re (ρ * cfc Real.log σ).trace + (-ρ.vonNeumannEntropy) + 0 : ℝ) =
      -ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace := by ring
  rw [hlim_eq] at hsum
  refine hsum.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  have ht_ne : t ≠ 0 := ne_of_gt ht
  field_simp [ht_ne]
  ring

private lemma relativeEntropy_map_le_posDef
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosDef) (hΨσ : (Ψ σ).PosDef) :
    relativeEntropy (Ψ ρ) (Ψ σ) ≤ relativeEntropy ρ σ := by
  have hker₁ : LinearMap.ker (Ψ σ).mulVecLin ≤ LinearMap.ker (Ψ ρ).mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hΨσ.mulVec_injective]; exact bot_le
  have hker₂ : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le
  rw [(hΨ hρ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁,
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₂, EReal.coe_le_coe_iff]
  have hL := tendsto_sandwichedRenyiTrace_sub_trace_div (hΨ hρ) hΨσ
  have hR := tendsto_sandwichedRenyiTrace_sub_trace_div hρ hσ
  refine le_of_tendsto_of_tendsto hL hR (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  have ht_pos : 0 < t := ht
  have h1t : 1 < 1 + t := by linarith
  have htr : RCLike.re (Ψ ρ).trace = RCLike.re ρ.trace := by rw [htp ρ]
  rw [htr]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right
      (sandwichedRenyiTrace_map_le_of_isPositive_isTracePreserving hΨ htp hρ hσ hΨσ h1t) _)
    ht_pos.le

private lemma cfc_diagonal_real {p : Type*} [Fintype p] [DecidableEq p]
    (f : ℝ → ℝ) (d : p → ℝ) :
    cfc f (diagonal fun k ↦ (d k : ℂ)) = diagonal fun k ↦ (f (d k) : ℂ) := by
  let D : Matrix p p ℂ := diagonal fun k ↦ (d k : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    simp only [D, conjTranspose_apply, diagonal_apply]
    split_ifs with h <;> simp_all
  ext i j
  let e : p → EuclideanSpace ℂ p := fun k ↦ EuclideanSpace.basisFun p ℂ k
  have heig (k : p) : D.toEuclideanLin (e k) = (d k : ℂ) • e k := by
    ext l
    simp only [toLpLin_apply, e, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hlk : l = k <;> simp [hlk, D]
  have hcfc_e := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heig j)
  have hcol := congrArg (fun v : EuclideanSpace ℂ p ↦ v.ofLp i) hcfc_e
  have hlhs : ((cfc f D).toEuclideanLin (e j)).ofLp i = (cfc f D) i j := by
    simp [toLpLin_apply, e, EuclideanSpace.basisFun_apply]
  rw [hlhs] at hcol
  rw [hcol]
  simp [e, EuclideanSpace.basisFun_apply, diagonal_apply]
  split_ifs with h <;> simp [h]

private lemma relativeEntropy_diagonal_pos {a b : Fin 2 → ℝ} (hb : ∀ k, 0 < b k) :
    relativeEntropy (diagonal fun k : Fin 2 ↦ (a k : ℂ))
        (diagonal fun k : Fin 2 ↦ (b k : ℂ)) =
      ((∑ k : Fin 2, (a k * Real.log (a k) - a k * Real.log (b k)) : ℝ) : EReal) := by
  let Da : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k ↦ (a k : ℂ)
  let Db : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k ↦ (b k : ℂ)
  have hDb : Db.PosDef := by
    rw [posDef_diagonal_iff]; intro k; exact RCLike.ofReal_pos.mpr (hb k)
  rw [relativeEntropy_of_posDef hDb, EReal.coe_eq_coe_iff]
  dsimp only [Da, Db]
  rw [cfc_diagonal_real Real.log a, cfc_diagonal_real Real.log b, diagonal_sub,
    diagonal_mul_diagonal, trace_diagonal, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (a k : ℂ) * ((Real.log (a k) : ℂ) - (Real.log (b k) : ℂ)) =
      ((a k * Real.log (a k) - a k * Real.log (b k) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc]
  exact Complex.ofReal_re _

private lemma posSemidef_le_re_trace_smul_one {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    A ≤ (RCLike.re A.trace) • (1 : Matrix m m ℂ) := by
  have htr : RCLike.re A.trace = ∑ i : m, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
  have h1 : (RCLike.re A.trace) • (1 : Matrix m m ℂ) =
      cfc (fun _ : ℝ ↦ RCLike.re A.trace) A := by
    rw [cfc_const (RCLike.re A.trace) A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [h1]
  conv_lhs => rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  refine cfc_mono (fun x hx ↦ ?_) (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [htr]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

private lemma posSemidef_rankOne_proj (u : EuclideanSpace ℂ m) (hu : ‖u‖ = 1) :
    let P : Matrix m m ℂ := Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)
    P.PosSemidef ∧ (1 - P).PosSemidef ∧ P.trace = 1 := by
  intro P
  have hP_herm : P.IsHermitian := by
    ext i j; simp [P, conjTranspose_apply, mul_comm]
  have hu_dot (w : m → ℂ) : star w ⬝ᵥ (P *ᵥ w) =
      (∑ i : m, star (w i) * u.ofLp i) * star (∑ j : m, star (w j) * u.ofLp j) := by
    simp only [dotProduct, mulVec, P, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
      star_sum, star_mul, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hP_psd : P.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hP_herm, fun w ↦ ?_⟩
    rw [hu_dot w, RCLike.star_def, RCLike.mul_conj]
    exact pow_nonneg (RCLike.ofReal_nonneg.mpr (norm_nonneg _)) 2
  have h1P_psd : (1 - P).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_one.sub hP_herm, fun w ↦ ?_⟩
    simp only [sub_mulVec, one_mulVec, dotProduct_sub]
    let wL : EuclideanSpace ℂ m := WithLp.toLp 2 w
    have hww : star w ⬝ᵥ w = ((‖wL‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ‖wL‖ ^ 2 = ∑ i : m, ‖w i‖ ^ 2 := by
        simpa [wL] using EuclideanSpace.norm_sq_eq wL
      rw [hsq]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
      norm_cast
    have hwP : star w ⬝ᵥ (P *ᵥ w) = ((‖inner ℂ wL u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hu_dot w, RCLike.star_def, RCLike.mul_conj]
      have hi : inner ℂ wL u = ∑ i : m, (starRingEnd ℂ) (w i) * u.ofLp i := by
        simp [PiLp.inner_apply, RCLike.inner_apply, wL, mul_comm]
      rw [← hi]
      norm_cast
    rw [hww, hwP, ← Complex.ofReal_sub]
    have hcs : ‖inner ℂ wL u‖ ≤ ‖wL‖ * ‖u‖ := norm_inner_le_norm wL u
    rw [hu, mul_one] at hcs
    have hsq_le : ‖inner ℂ wL u‖ ^ 2 ≤ ‖wL‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hsq_le)
  have hP_tr : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply]
    have hsq : ∑ i : m, u.ofLp i * star (u.ofLp i) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [RCLike.star_def, RCLike.mul_conj]
      norm_cast
    rw [hsq, hu, one_pow, Complex.ofReal_one]
  exact ⟨hP_psd, h1P_psd, hP_tr⟩

private lemma relativeEntropy_add_smul_one_le
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) {ε : ℝ} (hε : 0 < ε) :
    relativeEntropy ρ (σ + ε • 1) ≤ relativeEntropy ρ σ := by
  have hσε : (σ + ε • 1).PosDef := by
    simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hσ
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (by rw [LinearMap.ker_eq_bot.mpr hσε.mulVec_injective]; exact bot_le),
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff]
  have hcomp : cfc Real.log (σ + ε • 1) = cfc (fun x : ℝ ↦ Real.log (x + ε)) σ := by
    have hadd : σ + ε • (1 : Matrix n n ℂ) = cfc (fun x : ℝ ↦ x + ε) σ := by
      have hfin := σ.finite_real_spectrum
      rw [cfc_add σ (fun x : ℝ ↦ x) (fun _ : ℝ ↦ ε) (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint, cfc_const ε σ hσ.isHermitian.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    rw [hadd, ← cfc_comp' Real.log (fun x : ℝ ↦ x + ε) σ
      ((σ.finite_real_spectrum.image _).continuousOn _)
      (σ.finite_real_spectrum.continuousOn _) hσ.isHermitian.isSelfAdjoint]
  have htr_le : RCLike.re (ρ * cfc Real.log σ).trace ≤
      RCLike.re (ρ * cfc Real.log (σ + ε • 1)).trace := by
    rw [hcomp,
      show ρ * cfc Real.log σ = cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ by
        rw [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint],
      show ρ * cfc (fun x : ℝ ↦ Real.log (x + ε)) σ =
        cfc (fun x : ℝ ↦ x) ρ * cfc (fun x : ℝ ↦ Real.log (x + ε)) σ by
        rw [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint],
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian,
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj0 | hj_pos
    · rcases eq_or_ne ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ 0
        with hij | hij
      · simp [hij]
      · have hi0 := hρ.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hσ.isHermitian hker hij
          hj0.symm
        simp [hi0]
    · refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hj_pos (by linarith)) (hρ.eigenvalues_nonneg i))
        (sq_nonneg _)
  linarith

private lemma relativeEntropy_map_le_nonempty
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) [Nonempty m] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Ψ ρ) (Ψ σ) ≤ relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker]; exact le_top
  rcases eq_or_ne σ 0 with rfl | hσ_ne
  · have hker_top : LinearMap.ker ρ.mulVecLin = ⊤ := by
      rw [eq_top_iff]; refine le_trans ?_ hker; simp
    have hρ0 : ρ = 0 := by
      ext i j
      have hv : ρ *ᵥ Pi.single j (1 : ℂ) = 0 := hker_top.ge trivial
      simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hv i
    subst hρ0
    simp
  have hσ_tr_pos : 0 < RCLike.re σ.trace := hσ.re_trace_pos_of_ne_zero hσ_ne
  have hD_fin : ∃ D_val : ℝ, relativeEntropy ρ σ = (D_val : EReal) :=
    ⟨RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace, relativeEntropy_of_ker_le hker⟩
  obtain ⟨D_val, hD_eq⟩ := hD_fin
  let Mmix : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)
  have hMmix_pd : Mmix.PosDef := posDef_inv_card_smul_one
  have hMmix_dm : Mmix.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  let Ψε (ε : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun A ↦ (1 - ε : ℂ) • Ψ A + (ε : ℂ) • (A.trace • Mmix)
      map_add' := fun A₁ A₂ ↦ by simp only [map_add, trace_add, add_smul, smul_add]; abel
      map_smul' := fun c A ↦ by
        ext i j
        simp only [map_smul, trace_smul, smul_eq_mul, RingHom.id_apply, Matrix.add_apply,
          Matrix.smul_apply]
        ring }
  have hcoe_smul (r : ℝ) (M : Matrix m m ℂ) : (r : ℂ) • M = r • M := by
    ext i j; simp [Complex.real_smul]
  have hΨε_pos (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : IsPositiveLinearMap (Ψε ε) := by
    intro A hA
    have hA_tr := Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg hA)
    have hA_re : 0 ≤ RCLike.re A.trace := by
      have h := hA_tr.1
      rwa [Complex.zero_re] at h
    have hterm1 : ((1 - ε : ℂ) • Ψ A).PosSemidef := by
      rw [show (1 - ε : ℂ) = ((1 - ε : ℝ) : ℂ) from by push_cast; rfl, hcoe_smul]
      exact (hΨ hA).smul (sub_pos.mpr hε1).le
    have hterm2 : ((ε : ℂ) • (A.trace • Mmix)).PosSemidef := by
      have htr_eq : A.trace = (RCLike.re A.trace : ℂ) := Complex.ext rfl hA_tr.2.symm
      rw [smul_smul, htr_eq, ← Complex.ofReal_mul, hcoe_smul]
      exact hMmix_pd.posSemidef.smul (mul_nonneg hε0.le hA_re)
    exact hterm1.add hterm2
  have hΨε_tp (ε : ℝ) : IsTracePreservingLinearMap (Ψε ε) := by
    intro A
    simp only [Ψε, LinearMap.coe_mk, AddHom.coe_mk, trace_add, trace_smul, smul_eq_mul, htp A,
      hMmix_dm.trace, mul_one]
    ring
  have hΨε_σ_pd (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : (Ψε ε (σ + ε • 1)).PosDef := by
    have hσε : (σ + ε • (1 : Matrix n n ℂ)).PosDef := by
      simpa only [add_comm] using (PosDef.one.smul hε0).add_posSemidef hσ
    have hσε_tr := Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg hσε.posSemidef)
    have htr_pos : 0 < RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace := by
      have hre : RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace =
          RCLike.re σ.trace + ε * Fintype.card n := by
        simp only [trace_add, trace_smul, trace_one, map_add, RCLike.smul_re, RCLike.natCast_re]
      have hσ_nn : 0 ≤ RCLike.re σ.trace := hσ_tr_pos.le
      linarith [show (0 : ℝ) ≤ ε * Fintype.card n by positivity]
    have h1 : ((1 - ε : ℂ) • Ψ (σ + ε • 1)).PosSemidef := by
      rw [show (1 - ε : ℂ) = ((1 - ε : ℝ) : ℂ) from by push_cast; rfl, hcoe_smul]
      exact (hΨ hσε.posSemidef).smul (sub_pos.mpr hε1).le
    have h2 : ((ε : ℂ) • ((σ + ε • 1).trace • Mmix)).PosDef := by
      have htr_eq : (σ + ε • (1 : Matrix n n ℂ)).trace =
          (RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace : ℂ) :=
        Complex.ext rfl hσε_tr.2.symm
      rw [smul_smul, htr_eq, ← Complex.ofReal_mul, hcoe_smul]
      exact hMmix_pd.smul (mul_pos hε0 htr_pos)
    simpa only [Ψε, LinearMap.coe_mk, AddHom.coe_mk, add_comm] using h2.add_posSemidef h1
  have hbound_ε (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      relativeEntropy (Ψε ε ρ) (Ψε ε (σ + ε • 1)) ≤ relativeEntropy ρ σ := by
    have hσε : (σ + ε • (1 : Matrix n n ℂ)).PosDef := by
      simpa only [add_comm] using (PosDef.one.smul hε0).add_posSemidef hσ
    exact (relativeEntropy_map_le_posDef (hΨε_pos ε hε0 hε1) (hΨε_tp ε) hρ hσε
      (hΨε_σ_pd ε hε0 hε1)).trans (relativeEntropy_add_smul_one_le hρ hσ hker hε0)
  have hker_out : LinearMap.ker (Ψ σ).mulVecLin ≤ LinearMap.ker (Ψ ρ).mulVecLin := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    let vE : EuclideanSpace ℂ m := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
    let u : EuclideanSpace ℂ m := ‖vE‖⁻¹ • vE
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvE_ne)]
    let P : Matrix m m ℂ := Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)
    obtain ⟨hP_psd, h1P_psd, hP_tr⟩ := posSemidef_rankOne_proj u hu_norm
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have : P.trace = 0 := by rw [h0, trace_zero]
      rw [hP_tr] at this; exact one_ne_zero this
    have hu_ker : (Ψ σ) *ᵥ u.ofLp = 0 := by
      have hu_vec : u.ofLp = (‖vE‖⁻¹ : ℂ) • v := by ext i; simp [u, vE]
      rw [hu_vec, Matrix.mulVec_smul, show (Ψ σ) *ᵥ v = 0 from hv, smul_zero]
    have hP_Ψσ : (P * Ψ σ).trace = 0 := by
      rw [trace_rankOne_mul, hu_ker, dotProduct_zero]
    have h1P_ne : 1 - P ≠ 0 := fun h0 ↦ by
      have hP1 : P = 1 := (sub_eq_zero.mp h0).symm
      have htr0 : (Ψ σ).trace = 0 := by simpa only [hP1, one_mul] using hP_Ψσ
      rw [htp σ] at htr0
      have hre0 : RCLike.re σ.trace = 0 := by rw [htr0, map_zero]
      linarith
    let E : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun A ↦
          diagonal fun k : Fin 2 ↦ if k = 0 then (P * A).trace else ((1 - P) * A).trace
        map_add' := fun A₁ A₂ ↦ by
          ext i j; simp only [Matrix.add_apply, mul_add, trace_add, diagonal_apply]
          split_ifs <;> simp
        map_smul' := fun c A ↦ by
          ext i j; simp only [mul_smul_comm, trace_smul, smul_eq_mul, RingHom.id_apply,
            diagonal_apply, Matrix.smul_apply]
          split_ifs <;> simp }
    have hE_pos : IsPositiveLinearMap E := by
      intro A hA
      dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      rw [posSemidef_diagonal_iff]
      intro k
      split_ifs
      · exact hP_psd.trace_mul_nonneg_complex hA
      · exact h1P_psd.trace_mul_nonneg_complex hA
    have hE_tp : IsTracePreservingLinearMap E := by
      intro A
      simp [E, trace_diagonal, Fin.sum_univ_two, ← trace_add, ← add_mul]
    have hE_pd (τ : Matrix m m ℂ) (hτ : τ.PosDef) : (E τ).PosDef := by
      dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      rw [posDef_diagonal_iff]
      intro k
      split_ifs
      · have hnn := Complex.le_def.mp (hP_psd.trace_mul_nonneg_complex hτ.posSemidef)
        exact Complex.lt_def.mpr ⟨posSemidef_trace_mul_pos hP_psd hP_ne hτ, hnn.2⟩
      · have hnn := Complex.le_def.mp (h1P_psd.trace_mul_nonneg_complex hτ.posSemidef)
        exact Complex.lt_def.mpr ⟨posSemidef_trace_mul_pos h1P_psd h1P_ne hτ, hnn.2⟩
    let p_ρ : ℝ := RCLike.re (P * Ψ ρ).trace
    have hp_ρ_nn : 0 ≤ p_ρ := by
      have h := (Complex.le_def.mp (hP_psd.trace_mul_nonneg_complex (hΨ hρ))).1
      rwa [Complex.zero_re] at h
    have hp_ρ_zero : p_ρ = 0 := by
      by_contra hne
      have hp_ρ_pos : 0 < p_ρ := lt_of_le_of_ne hp_ρ_nn (Ne.symm hne)
      have hPΨ1_nn : 0 ≤ RCLike.re (P * Ψ (1 : Matrix n n ℂ)).trace := by
        have h := (Complex.le_def.mp
          (hP_psd.trace_mul_nonneg_complex (hΨ PosDef.one.posSemidef))).1
        rwa [Complex.zero_re] at h
      have hPM_nn : 0 ≤ RCLike.re (P * Mmix).trace := by
        have h := (Complex.le_def.mp
          (hP_psd.trace_mul_nonneg_complex hMmix_pd.posSemidef)).1
        rwa [Complex.zero_re] at h
      have h1PM_nn : 0 ≤ RCLike.re ((1 - P) * Mmix).trace := by
        have h := (Complex.le_def.mp
          (h1P_psd.trace_mul_nonneg_complex hMmix_pd.posSemidef)).1
        rwa [Complex.zero_re] at h
      have hPM_le : RCLike.re (P * Mmix).trace ≤ 1 := by
        have hsum : RCLike.re (P * Mmix).trace + RCLike.re ((1 - P) * Mmix).trace = 1 := by
          rw [← map_add, ← trace_add, ← add_mul, add_sub_cancel, one_mul, hMmix_dm.trace,
            RCLike.one_re]
        linarith
      let K_b : ℝ :=
        RCLike.re (P * Ψ (1 : Matrix n n ℂ)).trace + RCLike.re σ.trace + Fintype.card n + 1
      have hK_b : 0 < K_b := by
        dsimp only [K_b]
        have : (0 : ℝ) ≤ RCLike.re (P * Ψ (1 : Matrix n n ℂ)).trace + RCLike.re σ.trace +
            Fintype.card n := add_nonneg (add_nonneg hPΨ1_nn hσ_tr_pos.le) (Nat.cast_nonneg _)
        linarith
      let M_val : ℝ :=
        (|D_val| + 1 + RCLike.re σ.trace + Fintype.card n + 1) / (p_ρ / 2)
      have hM_val_pos : 0 < M_val := by
        dsimp only [M_val]
        refine div_pos ?_ (by linarith)
        have : (0 : ℝ) ≤ |D_val| + 1 + RCLike.re σ.trace + Fintype.card n :=
          add_nonneg (add_nonneg (add_nonneg (abs_nonneg D_val) zero_le_one) hσ_tr_pos.le)
            (Nat.cast_nonneg _)
        linarith
      let ε : ℝ := min (2⁻¹ : ℝ) ((Real.exp (-M_val) / K_b) / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_half : ε ≤ 2⁻¹ := min_le_left _ _
      have hε_lt1 : ε < 1 := hε_half.trans_lt (by norm_num)
      have hε_exp : ε * K_b ≤ Real.exp (-M_val) := by
        have h1 : ε ≤ Real.exp (-M_val) / K_b / 2 := min_le_right _ _
        have h2 : ε * K_b ≤ Real.exp (-M_val) / 2 := by
          calc ε * K_b ≤ (Real.exp (-M_val) / K_b / 2) * K_b :=
                mul_le_mul_of_nonneg_right h1 hK_b.le
            _ = Real.exp (-M_val) / 2 := by field_simp [hK_b.ne']
        linarith [Real.exp_pos (-M_val)]
      have hE_dpi :=
        (relativeEntropy_map_le_posDef hE_pos hE_tp (hΨε_pos ε hε_pos hε_lt1 hρ)
          (hΨε_σ_pd ε hε_pos hε_lt1) (hE_pd _ (hΨε_σ_pd ε hε_pos hε_lt1))).trans
          (hbound_ε ε hε_pos hε_lt1)
      let a : Fin 2 → ℝ := fun k ↦
        if k = 0 then RCLike.re (P * Ψε ε ρ).trace else RCLike.re ((1 - P) * Ψε ε ρ).trace
      let b : Fin 2 → ℝ := fun k ↦
        if k = 0 then RCLike.re (P * Ψε ε (σ + ε • 1)).trace
        else RCLike.re ((1 - P) * Ψε ε (σ + ε • 1)).trace
      have ha_eq : E (Ψε ε ρ) = diagonal fun k ↦ (a k : ℂ) := by
        ext i j
        simp only [E, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply, a]
        split_ifs
        · have htr := Complex.le_def.mp
            (hP_psd.trace_mul_nonneg_complex (hΨε_pos ε hε_pos hε_lt1 hρ))
          exact Complex.ext rfl htr.2.symm
        · have htr := Complex.le_def.mp
            (h1P_psd.trace_mul_nonneg_complex (hΨε_pos ε hε_pos hε_lt1 hρ))
          exact Complex.ext rfl htr.2.symm
        · rfl
      have hb_eq : E (Ψε ε (σ + ε • 1)) = diagonal fun k ↦ (b k : ℂ) := by
        ext i j
        simp only [E, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply, b]
        split_ifs
        · have htr := Complex.le_def.mp
            (hP_psd.trace_mul_nonneg_complex (hΨε_σ_pd ε hε_pos hε_lt1).posSemidef)
          exact Complex.ext rfl htr.2.symm
        · have htr := Complex.le_def.mp
            (h1P_psd.trace_mul_nonneg_complex (hΨε_σ_pd ε hε_pos hε_lt1).posSemidef)
          exact Complex.ext rfl htr.2.symm
        · rfl
      have hb_pos (k : Fin 2) : 0 < b k := by
        have hpd := hE_pd _ (hΨε_σ_pd ε hε_pos hε_lt1)
        rw [hb_eq, posDef_diagonal_iff] at hpd
        exact RCLike.ofReal_pos.mp (hpd k)
      have ha_nn (k : Fin 2) : 0 ≤ a k := by
        have hpsd := hE_pos (hΨε_pos ε hε_pos hε_lt1 hρ)
        rw [ha_eq, posSemidef_diagonal_iff] at hpsd
        exact RCLike.ofReal_nonneg.mp (hpsd k)
      rw [ha_eq, hb_eq, relativeEntropy_diagonal_pos hb_pos, hD_eq, EReal.coe_le_coe_iff,
        Fin.sum_univ_two] at hE_dpi
      have hre_mul (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
        rw [show (r : ℂ) = RCLike.ofReal r from rfl, RCLike.re_ofReal_mul]
      have hre_coe (r : ℝ) : RCLike.re (r : ℂ) = r := Complex.ofReal_re r
      have ha0_lb : p_ρ / 2 ≤ a 0 := by
        have hρ_tr := Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg hρ)
        have hρ_re : 0 ≤ RCLike.re ρ.trace := by
          have h := hρ_tr.1
          rwa [Complex.zero_re] at h
        have h1coe : (1 - ε : ℂ) = ((1 - ε : ℝ) : ℂ) := by push_cast; rfl
        have htr_eq : ρ.trace = (RCLike.re ρ.trace : ℂ) := Complex.ext rfl hρ_tr.2.symm
        have ha0_eq : a 0 = (1 - ε) * p_ρ + ε * RCLike.re ρ.trace * RCLike.re (P * Mmix).trace := by
          dsimp only [a, p_ρ]
          simp only [↓reduceIte, Ψε, LinearMap.coe_mk, AddHom.coe_mk, mul_add, trace_add,
            mul_smul_comm, trace_smul, smul_eq_mul, map_add]
          rw [h1coe, htr_eq, hre_mul, hre_mul, hre_mul, hre_coe, mul_assoc]
        have hrem : 0 ≤ ε * RCLike.re ρ.trace * RCLike.re (P * Mmix).trace :=
          mul_nonneg (mul_nonneg hε_pos.le hρ_re) hPM_nn
        have h1m : 2⁻¹ * p_ρ ≤ (1 - ε) * p_ρ :=
          mul_le_mul_of_nonneg_right (by linarith) hp_ρ_nn
        linarith
      have hb0_ub : b 0 ≤ ε * K_b := by
        have hσε_psd : (σ + ε • (1 : Matrix n n ℂ)).PosSemidef :=
          hσ.add (PosDef.one.posSemidef.smul hε_pos.le)
        have hσε_tr := Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg hσε_psd)
        have hσε_re_le : RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace ≤
            RCLike.re σ.trace + Fintype.card n := by
          simp only [trace_add, trace_smul, trace_one, map_add, RCLike.smul_re,
            RCLike.natCast_re]
          nlinarith [show (0 : ℝ) ≤ Fintype.card n by positivity]
        have h1coe : (1 - ε : ℂ) = ((1 - ε : ℝ) : ℂ) := by push_cast; rfl
        have hσε_eq : (σ + ε • (1 : Matrix n n ℂ)).trace =
            (RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace : ℂ) :=
          Complex.ext rfl hσε_tr.2.symm
        have hb0_eq : b 0 = (1 - ε) * ε * RCLike.re (P * Ψ (1 : Matrix n n ℂ)).trace +
            ε * RCLike.re (σ + ε • 1).trace * RCLike.re (P * Mmix).trace := by
          have hP_smul : (P * Ψ (σ + ε • (1 : Matrix n n ℂ))).trace =
              (ε : ℂ) * (P * Ψ (1 : Matrix n n ℂ)).trace := by
            have h1 : Ψ (σ + ε • (1 : Matrix n n ℂ)) =
                Ψ σ + (ε : ℂ) • Ψ (1 : Matrix n n ℂ) := by
              have hsm : ε • (1 : Matrix n n ℂ) = (ε : ℂ) • 1 := by
                ext i j; simp [Complex.real_smul]
              rw [map_add, hsm, map_smul]
            rw [h1, mul_add, trace_add, hP_Ψσ, zero_add, mul_smul_comm, trace_smul, smul_eq_mul]
          dsimp only [b]
          simp only [↓reduceIte, Ψε, LinearMap.coe_mk, AddHom.coe_mk]
          rw [mul_add, trace_add, map_add, mul_smul_comm, trace_smul, smul_eq_mul,
            mul_smul_comm, trace_smul, smul_eq_mul, mul_smul_comm, trace_smul, smul_eq_mul,
            hP_smul, h1coe, hσε_eq]
          simp_rw [hre_mul, hre_coe]
          ring
        rw [hb0_eq]
        have h1 : (1 - ε) * ε * RCLike.re (P * Ψ (1 : Matrix n n ℂ)).trace ≤
            ε * RCLike.re (P * Ψ (1 : Matrix n n ℂ)).trace := by
          have : (1 - ε) * ε ≤ ε := by nlinarith
          exact mul_le_mul_of_nonneg_right this hPΨ1_nn
        have h2 : ε * RCLike.re (σ + ε • 1).trace * RCLike.re (P * Mmix).trace ≤
            ε * (RCLike.re σ.trace + Fintype.card n) := by
          have hσε_re_nn : 0 ≤ RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace := by
            have h := hσε_tr.1
            rwa [Complex.zero_re] at h
          calc ε * RCLike.re (σ + ε • 1).trace * RCLike.re (P * Mmix).trace
              ≤ ε * RCLike.re (σ + ε • 1).trace * 1 :=
                mul_le_mul_of_nonneg_left hPM_le (mul_nonneg hε_pos.le hσε_re_nn)
            _ = ε * RCLike.re (σ + ε • 1).trace := mul_one _
            _ ≤ ε * (RCLike.re σ.trace + Fintype.card n) :=
                mul_le_mul_of_nonneg_left hσε_re_le hε_pos.le
        dsimp only [K_b]
        nlinarith
      have hb1_ub : b 1 ≤ RCLike.re σ.trace + Fintype.card n := by
        have hsum_b : b 0 + b 1 = RCLike.re (σ + ε • 1).trace := by
          have htr_E := hE_tp (Ψε ε (σ + ε • 1))
          rw [hΨε_tp ε] at htr_E
          have hE_diag : (E (Ψε ε (σ + ε • 1))).trace = ((b 0 + b 1 : ℝ) : ℂ) := by
            rw [hb_eq, trace_diagonal, Fin.sum_univ_two]; push_cast; rfl
          have hre := congrArg RCLike.re htr_E
          rw [hE_diag, hre_coe] at hre
          exact hre
        have hσε_re_le : RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace ≤
            RCLike.re σ.trace + Fintype.card n := by
          simp only [trace_add, trace_smul, trace_one, map_add, RCLike.smul_re,
            RCLike.natCast_re]
          nlinarith [show (0 : ℝ) ≤ Fintype.card n by positivity]
        linarith [hb_pos 0]
      have hk0_log : -1 ≤ a 0 * Real.log (a 0) := by
        have h := Real.sub_le_mul_log_sub_mul_log (ha_nn 0) zero_le_one
          (fun h ↦ absurd h one_ne_zero)
        simp only [Real.log_one, mul_zero, sub_zero] at h
        linarith [ha_nn 0]
      have hk1_kl : a 1 - b 1 ≤ a 1 * Real.log (a 1) - a 1 * Real.log (b 1) :=
        Real.sub_le_mul_log_sub_mul_log (ha_nn 1) (hb_pos 1).le
          (fun h ↦ absurd h (hb_pos 1).ne')
      have hlog_b0 : M_val ≤ -Real.log (b 0) := by
        have hle : Real.log (b 0) ≤ -M_val := by
          calc Real.log (b 0) ≤ Real.log (Real.exp (-M_val)) :=
                Real.log_le_log (hb_pos 0) (hb0_ub.trans hε_exp)
            _ = -M_val := Real.log_exp (-M_val)
        linarith
      have ha0_log_b0 : (p_ρ / 2) * M_val ≤ -(a 0 * Real.log (b 0)) := by
        calc (p_ρ / 2) * M_val ≤ a 0 * M_val :=
              mul_le_mul_of_nonneg_right ha0_lb hM_val_pos.le
          _ ≤ a 0 * (-Real.log (b 0)) := mul_le_mul_of_nonneg_left hlog_b0 (ha_nn 0)
          _ = -(a 0 * Real.log (b 0)) := by ring
      have hM_mul : (p_ρ / 2) * M_val = |D_val| + 1 + RCLike.re σ.trace + Fintype.card n + 1 := by
        dsimp only [M_val]
        field_simp [hp_ρ_pos.ne']
      linarith [ha_nn 1, le_abs_self D_val]
    have hdot_zero : star u.ofLp ⬝ᵥ (Ψ ρ *ᵥ u.ofLp) = 0 := by
      rw [← trace_rankOne_mul]
      have htr := Complex.le_def.mp (hP_psd.trace_mul_nonneg_complex (hΨ hρ))
      exact Complex.ext hp_ρ_zero htr.2.symm
    have hu_ker_ρ : (Ψ ρ) *ᵥ u.ofLp = 0 :=
      posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero (hΨ hρ) hdot_zero
    have hv_eq : v = ‖vE‖ • u.ofLp := by
      ext i
      simp only [Pi.smul_apply, u, vE, PiLp.smul_apply]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hvE_ne), one_smul]
    change (Ψ ρ) *ᵥ v = 0
    rw [hv_eq, Matrix.mulVec_smul, hu_ker_ρ, smul_zero]
  have hη_bound (η : ℝ) (hη : 0 < η) :
      relativeEntropy (Ψ ρ) (Ψ σ + η • 1) ≤ relativeEntropy ρ σ := by
    have hΨση : (Ψ σ + η • (1 : Matrix m m ℂ)).PosDef := by
      simpa only [add_comm] using (PosDef.one.smul hη).add_posSemidef (hΨ hσ)
    let C_err : ℝ := RCLike.re (Ψ (1 : Matrix n n ℂ)).trace + RCLike.re σ.trace +
      Fintype.card n + 1
    have hΨ1_nn : 0 ≤ RCLike.re (Ψ (1 : Matrix n n ℂ)).trace := by
      have h := (Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg (hΨ PosDef.one.posSemidef))).1
      rwa [Complex.zero_re] at h
    have hσ_nn : 0 ≤ RCLike.re σ.trace := hσ_tr_pos.le
    have hC_err : 0 < C_err := by
      dsimp only [C_err]
      have : (0 : ℝ) ≤ RCLike.re (Ψ (1 : Matrix n n ℂ)).trace + RCLike.re σ.trace +
          Fintype.card n := add_nonneg (add_nonneg hΨ1_nn hσ_nn) (Nat.cast_nonneg _)
      linarith
    have hε_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        -(Ψε ε ρ).vonNeumannEntropy -
          RCLike.re (Ψε ε ρ * cfc Real.log (Ψ σ + η • 1)).trace ≤ D_val := by
      filter_upwards [eventually_mem_nhdsWithin,
        Ioo_mem_nhdsGT (lt_min one_pos (div_pos hη hC_err))] with ε hε hε_mem
      have hε0 : 0 < ε := hε
      have hε1 : ε < 1 := hε_mem.2.trans_le (min_le_left _ _)
      have hεη : ε * C_err < η := (lt_div_iff₀ hC_err).mp (hε_mem.2.trans_le (min_le_right _ _))
      have hΨε_pd := hΨε_σ_pd ε hε0 hε1
      have hΨε_ρ_psd := hΨε_pos ε hε0 hε1 hρ
      have hstep := hbound_ε ε hε0 hε1
      rw [hΨε_ρ_psd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
          (by rw [LinearMap.ker_eq_bot.mpr hΨε_pd.mulVec_injective]; exact bot_le),
        hD_eq, EReal.coe_le_coe_iff] at hstep
      let R_mat : Matrix m m ℂ :=
        (1 - ε : ℂ) • Ψ (1 : Matrix n n ℂ) + ((σ + ε • 1).trace • Mmix)
      have hR_psd : R_mat.PosSemidef := by
        have h1 : ((1 - ε : ℂ) • Ψ (1 : Matrix n n ℂ)).PosSemidef := by
          have hcoe : (1 - ε : ℂ) • Ψ (1 : Matrix n n ℂ) = (1 - ε) • Ψ (1 : Matrix n n ℂ) := by
            ext i j; simp [Complex.real_smul]
          rw [hcoe]
          exact (hΨ PosDef.one.posSemidef).smul (sub_pos.mpr hε1).le
        have hσε : (σ + ε • (1 : Matrix n n ℂ)).PosSemidef :=
          hσ.add (PosDef.one.posSemidef.smul hε0.le)
        have htr := Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg hσε)
        have htr_re : 0 ≤ RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace := by
          have h := htr.1
          rwa [Complex.zero_re] at h
        have htr_eq : (σ + ε • (1 : Matrix n n ℂ)).trace =
            (RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace : ℂ) :=
          Complex.ext rfl htr.2.symm
        have h2 : ((σ + ε • (1 : Matrix n n ℂ)).trace • Mmix).PosSemidef := by
          have hsmul : (RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace : ℂ) • Mmix =
              RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace • Mmix := by
            ext i j; simp [Complex.real_smul]
          rw [htr_eq, hsmul]
          exact hMmix_pd.posSemidef.smul htr_re
        exact h1.add h2
      have hR_tr_le : RCLike.re R_mat.trace ≤ C_err := by
        have hΨ1_tr := Complex.le_def.mp
          (Matrix.PosSemidef.trace_nonneg (hΨ PosDef.one.posSemidef))
        have hσε : (σ + ε • (1 : Matrix n n ℂ)).PosSemidef :=
          hσ.add (PosDef.one.posSemidef.smul hε0.le)
        have hσε_le : RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace ≤
            RCLike.re σ.trace + Fintype.card n := by
          simp only [trace_add, trace_smul, trace_one, map_add, RCLike.smul_re,
            RCLike.natCast_re]
          nlinarith [show (0 : ℝ) ≤ Fintype.card n by positivity]
        have h1coe : (1 - ε : ℂ) = ((1 - ε : ℝ) : ℂ) := by push_cast; rfl
        have hre_mul (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
          rw [show (r : ℂ) = RCLike.ofReal r from rfl, RCLike.re_ofReal_mul]
        have hR_re : RCLike.re R_mat.trace =
            (1 - ε) * RCLike.re (Ψ (1 : Matrix n n ℂ)).trace +
              RCLike.re (σ + ε • (1 : Matrix n n ℂ)).trace := by
          simp only [R_mat, trace_add, trace_smul, smul_eq_mul, map_add, hMmix_dm.trace, mul_one,
            h1coe, hre_mul]
        have h1m : (1 - ε) * RCLike.re (Ψ (1 : Matrix n n ℂ)).trace ≤
            RCLike.re (Ψ (1 : Matrix n n ℂ)).trace := by nlinarith [hΨ1_nn]
        dsimp only [C_err]
        linarith
      have horder : Ψε ε (σ + ε • 1) ≤ Ψ σ + η • 1 := by
        have hdecomp : Ψε ε (σ + ε • 1) = (1 - ε) • Ψ σ + ε • R_mat := by
          ext i j
          simp only [Ψε, R_mat, LinearMap.coe_mk, AddHom.coe_mk, map_add,
            LinearMap.map_smul_of_tower, trace_add, trace_smul, smul_eq_mul, Matrix.add_apply,
            Matrix.smul_apply, Complex.real_smul]
          push_cast
          ring
        have hle1 : (1 - ε) • Ψ σ ≤ Ψ σ := by
          rw [Matrix.le_iff, show Ψ σ - (1 - ε) • Ψ σ = ε • Ψ σ by
            rw [sub_smul, one_smul]; abel]
          exact (hΨ hσ).smul hε0.le
        have hle2 : ε • R_mat ≤ η • (1 : Matrix m m ℂ) := by
          have h1 := smul_le_smul_of_nonneg_left (posSemidef_le_re_trace_smul_one hR_psd) hε0.le
          rw [smul_smul] at h1
          refine h1.trans (Matrix.le_iff.mpr ?_)
          rw [← sub_smul]
          refine PosDef.one.posSemidef.smul ?_
          have : ε * RCLike.re R_mat.trace ≤ ε * C_err :=
            mul_le_mul_of_nonneg_left hR_tr_le hε0.le
          linarith
        exact hdecomp ▸ add_le_add hle1 hle2
      have hlog_le : cfc Real.log (Ψε ε (σ + ε • 1)) ≤ cfc Real.log (Ψ σ + η • 1) :=
        cfc_log_le_cfc_log_of_le hΨε_pd horder
      have htr_log : RCLike.re (Ψε ε ρ * cfc Real.log (Ψε ε (σ + ε • 1))).trace ≤
          RCLike.re (Ψε ε ρ * cfc Real.log (Ψ σ + η • 1)).trace := by
        have hdiff := (Complex.le_def.mp
          (hΨε_ρ_psd.trace_mul_nonneg_complex (Matrix.le_iff.mp hlog_le))).1
        rw [Complex.zero_re, mul_sub, trace_sub, Complex.sub_re, sub_nonneg] at hdiff
        exact hdiff
      linarith
    have hΨε_tendsto : Tendsto (fun ε : ℝ ↦ Ψε ε ρ) (𝓝[>] (0 : ℝ)) (𝓝 (Ψ ρ)) := by
      have hc : Continuous (fun ε : ℝ ↦ Ψε ε ρ) := by
        dsimp only [Ψε, LinearMap.coe_mk, AddHom.coe_mk]
        fun_prop
      simpa [Ψε] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcont_ent : ContinuousOn (fun X : Matrix m m ℂ ↦ -X.vonNeumannEntropy)
        {X : Matrix m m ℂ | X.IsHermitian} := by
      have hvn : (fun X : Matrix m m ℂ ↦ -X.vonNeumannEntropy) =
          fun X ↦ -RCLike.re (cfc Real.negMulLog X).trace :=
        funext fun X ↦ by rw [vonNeumannEntropy_def]
      rw [hvn]
      exact ((RCLike.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn
        (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)).neg
    have hΨε_herm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Ψε ε ρ ∈ {X : Matrix m m ℂ | X.IsHermitian} := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      exact (hΨε_pos ε hε.1 hε.2 hρ).isHermitian
    have hlim_ent : Tendsto (fun ε : ℝ ↦ -(Ψε ε ρ).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
        (𝓝 (-(Ψ ρ).vonNeumannEntropy)) :=
      (hcont_ent.continuousWithinAt (hΨ hρ).isHermitian).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hΨε_tendsto hΨε_herm)
    have hlim_tr_ε : Tendsto
        (fun ε : ℝ ↦ RCLike.re (Ψε ε ρ * cfc Real.log (Ψ σ + η • 1)).trace)
        (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re (Ψ ρ * cfc Real.log (Ψ σ + η • 1)).trace)) :=
      (((RCLike.continuous_re.comp continuous_id.matrix_trace).comp
        (continuous_id.mul continuous_const)).tendsto _).comp hΨε_tendsto
    rw [(hΨ hρ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
        (by rw [LinearMap.ker_eq_bot.mpr hΨση.mulVec_injective]; exact bot_le),
      hD_eq, EReal.coe_le_coe_iff]
    exact le_of_tendsto (hlim_ent.sub hlim_tr_ε) hε_bound
  rw [(hΨ hρ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_out, hD_eq,
    EReal.coe_le_coe_iff]
  have hη_real (η : ℝ) (hη : 0 < η) :
      -(Ψ ρ).vonNeumannEntropy - RCLike.re (Ψ ρ * cfc Real.log (Ψ σ + η • 1)).trace ≤ D_val := by
    have h := hη_bound η hη
    have hΨση : (Ψ σ + η • (1 : Matrix m m ℂ)).PosDef := by
      simpa only [add_comm] using (PosDef.one.smul hη).add_posSemidef (hΨ hσ)
    rw [(hΨ hρ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
        (by rw [LinearMap.ker_eq_bot.mpr hΨση.mulVec_injective]; exact bot_le),
      hD_eq, EReal.coe_le_coe_iff] at h
    exact h
  have hlim_tr : Tendsto (fun η : ℝ ↦ RCLike.re (Ψ ρ * cfc Real.log (Ψ σ + η • 1)).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (RCLike.re (Ψ ρ * cfc Real.log (Ψ σ)).trace)) := by
    have hcomp (η : ℝ) :
        RCLike.re (Ψ ρ * cfc Real.log (Ψ σ + η • 1)).trace =
          ∑ i : m, ∑ j : m,
            (hΨ hρ).isHermitian.eigenvalues i * Real.log ((hΨ hσ).isHermitian.eigenvalues j + η) *
              ‖⟪(hΨ hρ).isHermitian.eigenvectorBasis i,
                (hΨ hσ).isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      have hcfc_add : cfc Real.log (Ψ σ + η • 1) = cfc (fun x : ℝ ↦ Real.log (x + η)) (Ψ σ) := by
        have hadd : Ψ σ + η • (1 : Matrix m m ℂ) = cfc (fun x : ℝ ↦ x + η) (Ψ σ) := by
          have hfin := (Ψ σ).finite_real_spectrum
          rw [cfc_add (Ψ σ) (fun x : ℝ ↦ x) (fun _ : ℝ ↦ η) (hfin.continuousOn _)
            (hfin.continuousOn _), cfc_id' ℝ (Ψ σ) (hΨ hσ).isHermitian.isSelfAdjoint,
            cfc_const η (Ψ σ) (hΨ hσ).isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
        rw [hadd, ← cfc_comp' Real.log (fun x : ℝ ↦ x + η) (Ψ σ)
          (((Ψ σ).finite_real_spectrum.image _).continuousOn _)
          ((Ψ σ).finite_real_spectrum.continuousOn _) (hΨ hσ).isHermitian.isSelfAdjoint]
      rw [hcfc_add, show Ψ ρ * cfc (fun x ↦ Real.log (x + η)) (Ψ σ) =
          cfc (fun x : ℝ ↦ x) (Ψ ρ) * cfc (fun x ↦ Real.log (x + η)) (Ψ σ) by
            rw [cfc_id' ℝ (Ψ ρ) (hΨ hρ).isHermitian.isSelfAdjoint],
        IsHermitian.re_trace_cfc_mul_cfc (hΨ hρ).isHermitian (hΨ hσ).isHermitian]
    have htarget :
        RCLike.re (Ψ ρ * cfc Real.log (Ψ σ)).trace =
          ∑ i : m, ∑ j : m,
            (hΨ hρ).isHermitian.eigenvalues i * Real.log ((hΨ hσ).isHermitian.eigenvalues j) *
              ‖⟪(hΨ hρ).isHermitian.eigenvectorBasis i,
                (hΨ hσ).isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      rw [show Ψ ρ * cfc Real.log (Ψ σ) = cfc (fun x : ℝ ↦ x) (Ψ ρ) * cfc Real.log (Ψ σ) by
            rw [cfc_id' ℝ (Ψ ρ) (hΨ hρ).isHermitian.isSelfAdjoint],
        IsHermitian.re_trace_cfc_mul_cfc (hΨ hρ).isHermitian (hΨ hσ).isHermitian]
    rw [htarget]
    refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun η _ ↦ (hcomp η).symm) ?_
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    rcases ((hΨ hσ).eigenvalues_nonneg j).eq_or_lt with hj0 | hj_pos
    · rcases eq_or_ne
          ⟪(hΨ hρ).isHermitian.eigenvectorBasis i, (hΨ hσ).isHermitian.eigenvectorBasis j⟫_ℂ 0
        with hij | hij
      · simp [hij]
      · have hi0 := (hΨ hρ).isHermitian.eigenvalues_eq_zero_of_inner_ne_zero
          (hΨ hσ).isHermitian hker_out hij hj0.symm
        simp [hi0]
    · refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
      have hlin : Continuous (fun η : ℝ ↦ (hΨ hσ).isHermitian.eigenvalues j + η) := by fun_prop
      have hne0 : (fun η : ℝ ↦ (hΨ hσ).isHermitian.eigenvalues j + η) 0 ≠ 0 := by
        simpa only [add_zero] using hj_pos.ne'
      have ht := ((Real.continuousAt_log hne0).comp hlin.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [Function.comp_def, add_zero] using ht
  exact le_of_tendsto (tendsto_const_nhds.sub hlim_tr)
    (eventually_mem_nhdsWithin.mono fun η hη ↦ hη_real η hη)

/-- **Müller–Hermes–Reeb (2017) Data Processing Inequality**: for any positive trace-preserving
linear map `Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` and any positive semidefinite matrices
`ρ, σ : Matrix n n ℂ`, Umegaki's relative entropy contracts:
`relativeEntropy (Ψ ρ) (Ψ σ) ≤ relativeEntropy ρ σ`. -/
theorem relativeEntropy_map_le_of_isPositive_isTracePreserving
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Ψ ρ) (Ψ σ) ≤ relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty m with hm | hm
  · have htr1 := htp (1 : Matrix n n ℂ)
    have hm0 : (Ψ (1 : Matrix n n ℂ)).trace = 0 := by simp [Matrix.trace]
    rw [hm0, trace_one, eq_comm, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at htr1
    have : IsEmpty n := htr1
    simp only [Subsingleton.elim ρ 0, Subsingleton.elim σ 0, map_zero, relativeEntropy_zero_left,
      le_rfl]
  · exact relativeEntropy_map_le_nonempty hΨ htp hρ hσ

end RelativeEntropyDPI

/-! ### Non-Vacuity Witness (`Fin 2`) -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness for the Müller–Hermes–Reeb data processing inequality:
under the completely depolarizing channel `Ψ(A) = Tr(A) · (I₂ / 2)`, the relative entropy
between `ρ = diag(1, 0)` and `σ = I₂ / 2` drops strictly from `log 2` to `0`. -/
theorem exists_strict_data_processing_gap_fin_two :
    ∃ (Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      IsPositiveLinearMap Ψ ∧ IsTracePreservingLinearMap Ψ ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      relativeEntropy (Ψ ρ) (Ψ σ) = 0 ∧
      relativeEntropy ρ σ = (Real.log 2 : EReal) ∧
      relativeEntropy (Ψ ρ) (Ψ σ) < relativeEntropy ρ σ := by
  let Mmix : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hMmix_dm : Mmix.IsDensityMatrix := by
    simpa [Mmix] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A ↦ A.trace • Mmix
      map_add' := fun A₁ A₂ ↦ by simp only [trace_add, add_smul]
      map_smul' := fun c A ↦ by simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul] }
  have hΨ_pos : IsPositiveLinearMap Ψ := by
    intro A hA
    have htr := Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg hA)
    have hcoe : A.trace = (A.trace.re : ℂ) := Complex.ext rfl htr.2.symm
    have hsmul : (A.trace.re : ℂ) • Mmix = A.trace.re • Mmix := by ext i j; simp
    change (A.trace • Mmix).PosSemidef
    rw [hcoe, hsmul]
    exact hMmix_dm.posSemidef.smul htr.1
  have hΨ_tp : IsTracePreservingLinearMap Ψ := by
    intro A
    simp [Ψ, trace_smul, hMmix_dm.trace]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  have hρ_psd : ρ.PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hρ_dm : ρ.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hρ_psd, by simp [ρ, trace_diagonal, Fin.sum_univ_two]⟩
  have hΨρ : Ψ ρ = Mmix := by simp [Ψ, hρ_dm.trace]
  have hΨMmix : Ψ Mmix = Mmix := by simp [Ψ, hMmix_dm.trace]
  have hout : relativeEntropy (Ψ ρ) (Ψ Mmix) = 0 := by
    rw [hΨρ, hΨMmix, relativeEntropy_self]
  have hρ_ent : ρ.vonNeumannEntropy = 0 := by
    rw [vonNeumannEntropy_def]
    have hcfc : cfc Real.negMulLog ρ = 0 := by
      have hρ_eq : ρ = diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i : ℝ) : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
      rw [hρ_eq, cfc_diagonal_real]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hcfc, trace_zero, map_zero]
  have hin : relativeEntropy ρ Mmix = (Real.log 2 : EReal) := by
    dsimp only [Mmix]
    rw [hρ_dm.isHermitian.relativeEntropy_smul_one (c := (2⁻¹ : ℝ)) (by norm_num),
      hρ_ent, hρ_dm.re_trace, Real.log_inv]
    simp
  refine ⟨Ψ, ρ, Mmix, hΨ_pos, hΨ_tp, hρ_dm, hMmix_dm, hout, hin, ?_⟩
  rw [hout, hin, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact Real.log_pos one_lt_two

end Witness

end Matrix
