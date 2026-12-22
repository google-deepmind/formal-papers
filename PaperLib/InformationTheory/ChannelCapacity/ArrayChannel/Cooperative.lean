module

import Mathlib.Tactic.Ring
public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs

/-!
# Double-Reflection Channels and Cooperative Phase Alignment

Double-reflection reconfigurable intelligent surface (RIS) channel factorization, triangle
inequality bounds, and cooperative passive beamforming alignment:

1. **Double-reflection RIS channel (`PaperLib.InformationTheory.doubleReflectChannel`)**:
   Cascaded channel $g_{\mathrm{r},2}^H \Phi_2 G_{12} \Phi_1 g_{\mathrm{t},1}$, dot-product form
   `PaperLib.InformationTheory.doubleReflectChannel_eq_dotProduct`, rank-one inter-surface
   factorization `PaperLib.InformationTheory.doubleReflectChannel_rankOne`, symmetric LoS
   outer-product splitting `PaperLib.InformationTheory.losChannelMatrix_eq_vecMulVec_balanced`, and
   coherent upper bound `PaperLib.InformationTheory.norm_doubleReflectChannel_rankOne_le`.
2. **Cooperative phase-shift matrices (`PaperLib.InformationTheory.coopPhaseShift₁`,
   `PaperLib.InformationTheory.coopPhaseShift₂`)**:
   Coupled passive beamforming matrices using the conjugate-consistent inner-product phases
   $\arg(t_1^H g_{\mathrm{t},2})$ and $\arg(g_{\mathrm{r},1}^H t_2)$, single-reflection
   characterizations `PaperLib.InformationTheory.coopPhaseShift₁_eq_optSingleReflectPhase` and
   `PaperLib.InformationTheory.coopPhaseShift₂_eq_optSingleReflectPhase`, polar evaluation
   `PaperLib.InformationTheory.doubleReflectChannel_coop_eq`, global double-reflection norm
   attainment `PaperLib.InformationTheory.norm_doubleReflectChannel_coop`, and simultaneous phase
   alignment of both single-reflection links
   (`PaperLib.InformationTheory.coop_singleReflect_aligned`,
   `PaperLib.InformationTheory.norm_coop_superposition_eq`,
   `PaperLib.InformationTheory.norm_coop_totalChannel_ge`).
3. **Multi-reflection superposition bounds and full-alignment attainment**:
   General superposition triangle bound
   `PaperLib.InformationTheory.norm_multiReflectSuperposition_le`, exact bound attainment under
   full alignment `PaperLib.InformationTheory.norm_multiReflectSuperposition_eq_of_aligned`,
   constant-modulus specialization
   `PaperLib.InformationTheory.norm_multiReflectSuperposition_coop_constModulus`, and
   single-reflection uniqueness `PaperLib.InformationTheory.eq_optSingleReflectPhase_of_norm_eq`.

## Main declarations

* `PaperLib.InformationTheory.doubleReflectChannel`,
  `PaperLib.InformationTheory.doubleReflectChannel_def`,
  `PaperLib.InformationTheory.doubleReflectChannel_eq_dotProduct_of_offDiag_zero`,
  `PaperLib.InformationTheory.doubleReflectChannel_eq_dotProduct`,
  `PaperLib.InformationTheory.doubleReflectChannel_rankOne`,
  `PaperLib.InformationTheory.losChannelMatrix_eq_vecMulVec_balanced`,
  `PaperLib.InformationTheory.norm_doubleReflectChannel_rankOne_le`.
* `PaperLib.InformationTheory.coopPhaseShift₁`,
  `PaperLib.InformationTheory.coopPhaseShift₁_def`,
  `PaperLib.InformationTheory.coopPhaseShift₁_eq_optSingleReflectPhase`,
  `PaperLib.InformationTheory.coopPhaseShift₁_apply_self`,
  `PaperLib.InformationTheory.coopPhaseShift₁_apply_ne`,
  `PaperLib.InformationTheory.isUnimodularDiag_coopPhaseShift₁`.
* `PaperLib.InformationTheory.coopPhaseShift₂`,
  `PaperLib.InformationTheory.coopPhaseShift₂_def`,
  `PaperLib.InformationTheory.coopPhaseShift₂_eq_optSingleReflectPhase`,
  `PaperLib.InformationTheory.coopPhaseShift₂_apply_self`,
  `PaperLib.InformationTheory.coopPhaseShift₂_apply_ne`,
  `PaperLib.InformationTheory.isUnimodularDiag_coopPhaseShift₂`.
* `PaperLib.InformationTheory.doubleReflectChannel_coop_eq`,
  `PaperLib.InformationTheory.norm_doubleReflectChannel_coop`,
  `PaperLib.InformationTheory.norm_doubleReflectChannel_le_coop`,
  `PaperLib.InformationTheory.singleReflectChannel_coopPhaseShift₁`,
  `PaperLib.InformationTheory.singleReflectChannel_coopPhaseShift₂`,
  `PaperLib.InformationTheory.coop_singleReflect_aligned`,
  `PaperLib.InformationTheory.norm_coop_superposition_eq`,
  `PaperLib.InformationTheory.norm_coop_totalChannel_ge`,
  `PaperLib.InformationTheory.norm_coop_totalChannel_constModulus_ge`.
* `PaperLib.InformationTheory.norm_multiReflectSuperposition_le`,
  `PaperLib.InformationTheory.norm_multiReflectSuperposition_eq_of_aligned`,
  `PaperLib.InformationTheory.norm_multiReflectSuperposition_coop_constModulus`,
  `PaperLib.InformationTheory.eq_optSingleReflectPhase_of_norm_eq`.

## References

* B. Zheng, C. You, and R. Zhang, *Double-IRS Assisted Multi-User MIMO: Cooperative Passive
  Beamforming Design*, IEEE Trans. Wireless Commun. (2021), doi:10.1109/twc.2021.3059945.
* Q. Wu and R. Zhang, *Intelligent Reflecting Surface Enhanced Wireless Network via Joint Active
  and Passive Beamforming*, IEEE Trans. Wireless Commun. (2019), doi:10.1109/twc.2019.2936025.
* Zhenyu Kang, Changsheng You, Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and
  Capacity Scaling*, arXiv:2105.08495 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.InformationTheory

/-! ### Polar Alignment Helpers -/

section PolarHelpers

private lemma mul_exp_neg_arg_mul_I (z : ℂ) :
    z * Complex.exp (-(Complex.arg z : ℂ) * Complex.I) = ‖z‖ := by
  conv_lhs =>
    lhs
    rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero,
    mul_one]

private lemma exp_I_mul_arg_star (z : ℂ) :
    Complex.exp ((Complex.arg (star z) : ℂ) * Complex.I) =
      Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    apply mul_left_cancel₀ hnorm
    calc
      (‖z‖ : ℂ) * Complex.exp ((Complex.arg (star z) : ℂ) * Complex.I)
        = (‖star z‖ : ℂ) * Complex.exp ((Complex.arg (star z) : ℂ) * Complex.I) := by
          rw [norm_star]
      _ = star z := Complex.norm_mul_exp_arg_mul_I (star z)
      _ = star ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I z]
      _ = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
          rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_I]
          congr 2
          ring

private lemma exp_neg_I_mul_arg_star (z : ℂ) :
    Complex.exp (-(Complex.arg (star z) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  have h := (exp_I_mul_arg_star (star z)).symm
  rwa [star_star] at h

private lemma exp_I_mul_coop_angle (α₁ α₂ : ℝ) :
    Complex.exp ((α₁ : ℂ) * Complex.I) * Complex.exp ((α₂ : ℂ) * Complex.I) =
      Complex.exp (((α₁ + α₂ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exp_phase_split (α β γ : ℝ) :
    Complex.exp (Complex.I * ((α - β - γ : ℝ) : ℂ)) =
      Complex.exp ((α : ℂ) * Complex.I) *
        Complex.exp (-(β : ℂ) * Complex.I) *
        Complex.exp (-(γ : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_mul_exp_phase_mul (α : ℝ) (gR gT : ℂ) :
    star gR *
        Complex.exp (Complex.I * ((α - Complex.arg (star gR) - Complex.arg gT : ℝ) : ℂ)) *
        gT =
      ((‖gR‖ * ‖gT‖ : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  rw [exp_phase_split]
  calc
    star gR *
        (Complex.exp ((α : ℂ) * Complex.I) *
          Complex.exp (-(Complex.arg (star gR) : ℂ) * Complex.I) *
          Complex.exp (-(Complex.arg gT : ℂ) * Complex.I)) *
        gT
      = (star gR * Complex.exp (-(Complex.arg (star gR) : ℂ) * Complex.I)) *
          (gT * Complex.exp (-(Complex.arg gT : ℂ) * Complex.I)) *
          Complex.exp ((α : ℂ) * Complex.I) := by ring
    _ = ((‖gR‖ * ‖gT‖ : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
        rw [mul_exp_neg_arg_mul_I (star gR), mul_exp_neg_arg_mul_I gT, norm_star,
          Complex.ofReal_mul]

private lemma sum_phaseShiftDiag_mul {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) (gR gT : n → ℂ) :
    (∑ i : n,
        star (gR i) *
          phaseShiftDiag (fun k ↦ α - Complex.arg (star (gR k)) - Complex.arg (gT k)) i i *
          gT i) =
      ((∑ i : n, ‖gR i‖ * ‖gT i‖ : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  simp_rw [phaseShiftDiag_apply_self, star_mul_exp_phase_mul, ← Finset.sum_mul,
    ← Complex.ofReal_sum]

private lemma norm_real_mul_exp_I_mul {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hr]

private lemma eq_norm_mul_of_re_eq {q : ℂ} (hq : q.re = ‖q‖) : q = (‖q‖ : ℂ) := by
  have hsq : q.re ^ 2 + q.im ^ 2 = q.re ^ 2 := by
    calc
      q.re ^ 2 + q.im ^ 2 = Complex.normSq q := by rw [Complex.normSq_apply]; ring
      _ = ‖q‖ ^ 2 := Complex.normSq_eq_norm_sq q
      _ = q.re ^ 2 := by rw [hq]
  have him : q.im = 0 := sq_eq_zero_iff.mp (by linarith)
  apply Complex.ext
  · exact hq
  · simp [him]

private lemma eq_of_norm_add_sum_eq {ι : Type*} (s : Finset ι) (z₀ : ℂ) (hz₀ : z₀ ≠ 0)
    (f : ι → ℂ) (h : ‖z₀ + ∑ i ∈ s, f i‖ = ‖z₀‖ + ∑ i ∈ s, ‖f i‖) :
    ∀ i ∈ s, f i = (‖f i‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) := by
  set u : ℂ := Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)
  set W : ℂ := ∑ i ∈ s, f i
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg z₀)
  have hu_mul : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu_norm]
    norm_num
  have hW_le : ‖W‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hW_ge : ∑ i ∈ s, ‖f i‖ ≤ ‖W‖ := by
    have htri : ‖z₀ + W‖ ≤ ‖z₀‖ + ‖W‖ := norm_add_le z₀ W
    linarith
  have hW_eq : ‖W‖ = ∑ i ∈ s, ‖f i‖ := le_antisymm hW_le hW_ge
  have hsum_norm : ‖z₀ + W‖ = ‖z₀‖ + ‖W‖ := by rw [h, hW_eq]
  have hsq : Complex.normSq (z₀ + W) = (‖z₀‖ + ‖W‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, hsum_norm]
  have hre_W : (W * star z₀).re = ‖z₀‖ * ‖W‖ := by
    have hexp :
        Complex.normSq (z₀ + W) =
          Complex.normSq z₀ + Complex.normSq W + 2 * (W * star z₀).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hexp, Complex.normSq_eq_norm_sq z₀, Complex.normSq_eq_norm_sq W] at hsq
    linarith
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hre_u : (W * star u).re = ∑ i ∈ s, ‖f i‖ := by
    have hz₀_polar : z₀ = (‖z₀‖ : ℂ) * u := (Complex.norm_mul_exp_arg_mul_I z₀).symm
    have hmul : W * star z₀ = (‖z₀‖ : ℂ) * (W * star u) := by
      conv_lhs => rw [hz₀_polar]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hmul, Complex.re_ofReal_mul, hW_eq] at hre_W
    exact mul_left_cancel₀ hz₀_pos.ne' hre_W
  have hsum_zero : ∑ i ∈ s, (‖f i‖ - (f i * star u).re) = 0 := by
    rw [Finset.sum_sub_distrib, ← hre_u, Finset.sum_mul, Complex.re_sum]
    ring
  have hterm_zero : ∀ i ∈ s, ‖f i‖ - (f i * star u).re = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_zero
    · exact hsum_zero
    · intro i _
      have hle : (f i * star u).re ≤ ‖f i‖ := by
        calc
          (f i * star u).re ≤ ‖f i * star u‖ := Complex.re_le_norm _
          _ = ‖f i‖ * ‖star u‖ := norm_mul _ _
          _ = ‖f i‖ := by rw [norm_star, hu_norm, mul_one]
      linarith
  intro i hi
  have hre_i : (f i * star u).re = ‖f i * star u‖ := by
    have h1 : (f i * star u).re = ‖f i‖ := by linarith [hterm_zero i hi]
    rw [norm_mul, norm_star, hu_norm, mul_one]
    exact h1
  have hq : f i * star u = (‖f i‖ : ℂ) := by
    have hq0 := eq_norm_mul_of_re_eq hre_i
    rwa [norm_mul, norm_star, hu_norm, mul_one] at hq0
  calc
    f i = f i * (star u * u) := by rw [hu_mul, mul_one]
    _ = (f i * star u) * u := (mul_assoc _ _ _).symm
    _ = (‖f i‖ : ℂ) * u := by rw [hq]

end PolarHelpers

/-! ### 1. Double-Reflection RIS Channel and Rank-One Factorization -/

section DoubleReflectChannel

/-- Effective SISO double-reflection RIS channel `gR₂^H * Φ₂ * G₁₂ * Φ₁ * gT₁` induced by
receiver-to-RIS₂ channel `gR₂`, inter-surface channel matrix `G₁₂`, transmitter-to-RIS₁ channel
`gT₁`, and reflection matrices `Φ₁`, `Φ₂`. Only the diagonal entries `Φ₁ i i` and `Φ₂ j j` are
used, matching `singleReflectChannel` and coinciding with the matrix-vector product
`dotProduct (star gR₂) (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)))` whenever `Φ₁` and `Φ₂` are diagonal. -/
def doubleReflectChannel {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) : ℂ :=
  ∑ j : m₂, ∑ i : m₁, star (gR₂ j) * Φ₂ j j * G₁₂ j i * Φ₁ i i * gT₁ i

/-- Definitional unfolding of `doubleReflectChannel`. -/
theorem doubleReflectChannel_def {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) :
    doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ =
      ∑ j : m₂, ∑ i : m₁, star (gR₂ j) * Φ₂ j j * G₁₂ j i * Φ₁ i i * gT₁ i := by
  rfl

/-- Double-reflection channel vanishes when the receiver-to-RIS₂ channel is zero. -/
@[simp]
theorem doubleReflectChannel_zero_left {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) :
    doubleReflectChannel 0 G₁₂ gT₁ Φ₁ Φ₂ = 0 := by
  simp [doubleReflectChannel_def]

/-- Double-reflection channel vanishes when the inter-surface matrix is zero. -/
@[simp]
theorem doubleReflectChannel_zero_mid {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (gT₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) :
    doubleReflectChannel gR₂ 0 gT₁ Φ₁ Φ₂ = 0 := by
  simp [doubleReflectChannel_def]

/-- Double-reflection channel vanishes when the transmitter-to-RIS₁ channel is zero. -/
@[simp]
theorem doubleReflectChannel_zero_right {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) :
    doubleReflectChannel gR₂ G₁₂ 0 Φ₁ Φ₂ = 0 := by
  simp [doubleReflectChannel_def]

/-- Evaluation of `doubleReflectChannel` at diagonal phase-shift matrices `phaseShiftDiag θ₁`
and `phaseShiftDiag θ₂`. -/
theorem doubleReflectChannel_phaseShiftDiag {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ : m₁ → ℂ)
    (θ₁ : m₁ → ℝ) (θ₂ : m₂ → ℝ) :
    doubleReflectChannel gR₂ G₁₂ gT₁ (phaseShiftDiag θ₁) (phaseShiftDiag θ₂) =
      ∑ j : m₂, ∑ i : m₁,
        star (gR₂ j) * Complex.exp (Complex.I * θ₂ j) * G₁₂ j i *
          Complex.exp (Complex.I * θ₁ i) * gT₁ i := by
  rw [doubleReflectChannel_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phaseShiftDiag_apply_self, phaseShiftDiag_apply_self]

/-- Matrix-vector dot-product representation
`dotProduct (star gR₂) (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)))` for any diagonal reflection matrices `Φ₁`
and `Φ₂` (requiring only vanishing off-diagonal entries, without unimodularity). -/
theorem doubleReflectChannel_eq_dotProduct_of_offDiag_zero {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ : m₁ → ℂ)
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : ∀ i k, i ≠ k → Φ₁ i k = 0) (hΦ₂ : ∀ j l, j ≠ l → Φ₂ j l = 0) :
    doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ =
      dotProduct (star gR₂) (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁))) := by
  rw [doubleReflectChannel_def, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁))) j = Φ₂ j j * (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)) j := by
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_eq_single j (fun l _ hlj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    rw [hΦ₂ j l hlj.symm, zero_mul]
  have h1 : (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)) j = ∑ i : m₁, G₁₂ j i * (Φ₁ i i * gT₁ i) := by
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hΦ₁ i k hki.symm, zero_mul]
  rw [Pi.star_apply, h2, h1, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix-vector dot-product representation
`dotProduct (star gR₂) (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)))` for unimodular diagonal reflection
matrices `Φ₁` and `Φ₂`. -/
theorem doubleReflectChannel_eq_dotProduct {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (gR₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (gT₁ : m₁ → ℂ)
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : IsUnimodularDiag Φ₁) (hΦ₂ : IsUnimodularDiag Φ₂) :
    doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ =
      dotProduct (star gR₂) (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁))) := by
  rw [doubleReflectChannel_def, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (Φ₂ *ᵥ (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁))) j = Φ₂ j j * (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)) j :=
    mulVec_of_isUnimodularDiag hΦ₂ _ j
  have h1 : (G₁₂ *ᵥ (Φ₁ *ᵥ gT₁)) j = ∑ i : m₁, G₁₂ j i * (Φ₁ i i * gT₁ i) := by
    rw [Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_of_isUnimodularDiag hΦ₁]
  rw [Pi.star_apply, h2, h1, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Outer-product decoupling of `doubleReflectChannel` when the inter-surface channel has rank at
most one (`G₁₂ = Matrix.vecMulVec t₁ (star t₂)`). -/
theorem doubleReflectChannel_rankOne {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (gR₂ t₁ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) :
    doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂ =
      (∑ j : m₂, star (gR₂ j) * Φ₂ j j * t₁ j) *
        (∑ i : m₁, star (t₂ i) * Φ₁ i i * gT₁ i) := by
  rw [doubleReflectChannel_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.vecMulVec_apply, Pi.star_apply]
  ring

/-- Expression of a rank-one `doubleReflectChannel` as the product of two zero-direct-link
single-reflection channels. -/
theorem doubleReflectChannel_rankOne_eq_singleReflect {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (gR₂ t₁ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ) :
    doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂ =
      singleReflectChannel 0 gR₂ t₁ Φ₂ * singleReflectChannel 0 t₂ gT₁ Φ₁ := by
  rw [doubleReflectChannel_rankOne, singleReflectChannel_def, singleReflectChannel_def,
    zero_add, zero_add]

/-- Symmetric outer-product factorization `losChannelMatrix g ... = Matrix.vecMulVec t₁ (star t₂)`
using the balanced complex path-gain square root `ζ = √‖g‖ * exp ((arg g / 2) * I)`. -/
theorem losChannelMatrix_eq_vecMulVec_balanced (g : ℂ) (d wavelength azR elR azT elT : ℝ)
    (mrh mrv mth mtv : ℕ) :
    let ζ : ℂ := ((Real.sqrt ‖g‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg g / 2 : ℝ) : ℂ) * Complex.I)
    losChannelMatrix g d wavelength azR elR azT elT mrh mrv mth mtv =
      Matrix.vecMulVec
        (fun i ↦ ζ * upaResponse d wavelength azR elR mrh mrv i)
        (star fun j ↦ star ζ * upaResponse d wavelength azT elT mth mtv j) := by
  intro ζ
  have hζ : ζ * ζ = g := by
    have hhalf : ((Complex.arg g / 2 + Complex.arg g / 2 : ℝ) : ℂ) = (Complex.arg g : ℂ) := by
      push_cast
      ring
    calc
      ζ * ζ
        = ((Real.sqrt ‖g‖ * Real.sqrt ‖g‖ : ℝ) : ℂ) *
            (Complex.exp (((Complex.arg g / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((Complex.arg g / 2 : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_mul]
          ring
      _ = (‖g‖ : ℂ) * Complex.exp ((Complex.arg g : ℂ) * Complex.I) := by
          rw [Real.mul_self_sqrt (norm_nonneg g), exp_I_mul_coop_angle, hhalf]
      _ = g := Complex.norm_mul_exp_arg_mul_I g
  rw [losChannelMatrix_eq_vecMulVec hζ]
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star]
  ring

/-- Coherent-combining upper bound on a rank-one `doubleReflectChannel` for any unimodular
diagonal reflection matrices `Φ₁` and `Φ₂`. -/
theorem norm_doubleReflectChannel_rankOne_le {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (gR₂ t₁ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ)
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : IsUnimodularDiag Φ₁) (hΦ₂ : IsUnimodularDiag Φ₂) :
    ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂‖ ≤
      (∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖) := by
  rw [doubleReflectChannel_rankOne_eq_singleReflect, norm_mul]
  have h₂ : ‖singleReflectChannel 0 gR₂ t₁ Φ₂‖ ≤ ∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖ := by
    simpa using norm_singleReflectChannel_le 0 gR₂ t₁ hΦ₂
  have h₁ : ‖singleReflectChannel 0 t₂ gT₁ Φ₁‖ ≤ ∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖ := by
    simpa using norm_singleReflectChannel_le 0 t₂ gT₁ hΦ₁
  exact mul_le_mul h₂ h₁ (norm_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (gR₂ j)) (norm_nonneg (t₁ j)))

end DoubleReflectChannel

/-! ### 2. Cooperative Phase-Shift Matrices and Simultaneous Alignment -/

section CooperativePhaseShift

/-- Cooperative passive beamforming matrix `coopPhaseShift₁` on the first surface, aligning
`t₂^H * Φ₁ * gT₁` with the inter-surface phase `arg (∑ j, star (t₁ j) * gT₂ j)`. -/
def coopPhaseShift₁ {m₁ m₂ : Type*} [Fintype m₂] [DecidableEq m₁]
    (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ) : Matrix m₁ m₁ ℂ :=
  phaseShiftDiag
    (fun i ↦ Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) -
      Complex.arg (star (t₂ i)) - Complex.arg (gT₁ i))

/-- Definitional unfolding of `coopPhaseShift₁`. -/
theorem coopPhaseShift₁_def {m₁ m₂ : Type*} [Fintype m₂] [DecidableEq m₁]
    (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ) :
    coopPhaseShift₁ t₁ gT₂ t₂ gT₁ =
      phaseShiftDiag
        (fun i ↦ Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) -
          Complex.arg (star (t₂ i)) - Complex.arg (gT₁ i)) := by
  rfl

/-- Characterization of `coopPhaseShift₁` as `optSingleReflectPhase` with reference gain
`∑ j, star (t₁ j) * gT₂ j`. -/
theorem coopPhaseShift₁_eq_optSingleReflectPhase {m₁ m₂ : Type*}
    [Fintype m₂] [DecidableEq m₁] (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ) :
    coopPhaseShift₁ t₁ gT₂ t₂ gT₁ =
      optSingleReflectPhase (∑ j : m₂, star (t₁ j) * gT₂ j) t₂ gT₁ := by
  rw [coopPhaseShift₁_def, optSingleReflectPhase_def]

/-- Diagonal entry of `coopPhaseShift₁`. -/
@[simp]
theorem coopPhaseShift₁_apply_self {m₁ m₂ : Type*} [Fintype m₂] [DecidableEq m₁]
    (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ) (i : m₁) :
    coopPhaseShift₁ t₁ gT₂ t₂ gT₁ i i =
      Complex.exp
        (Complex.I *
          ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) -
            Complex.arg (star (t₂ i)) - Complex.arg (gT₁ i) : ℝ) : ℂ)) :=
  phaseShiftDiag_apply_self _ i

/-- Off-diagonal vanishing of `coopPhaseShift₁`. -/
@[simp]
theorem coopPhaseShift₁_apply_ne {m₁ m₂ : Type*} [Fintype m₂] [DecidableEq m₁]
    (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ) {i k : m₁} (hik : i ≠ k) :
    coopPhaseShift₁ t₁ gT₂ t₂ gT₁ i k = 0 :=
  phaseShiftDiag_apply_ne _ hik

/-- `coopPhaseShift₁` is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_coopPhaseShift₁ {m₁ m₂ : Type*} [Fintype m₂] [DecidableEq m₁]
    (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ : m₁ → ℂ) :
    IsUnimodularDiag (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) :=
  isUnimodularDiag_phaseShiftDiag _

/-- Cooperative passive beamforming matrix `coopPhaseShift₂` on the second surface, aligning
`gR₂^H * Φ₂ * t₁` with the conjugate-consistent inner-product phase
`arg (∑ i, star (gR₁ i) * t₂ i)`. -/
def coopPhaseShift₂ {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₂]
    (t₂ gR₁ : m₁ → ℂ) (gR₂ t₁ : m₂ → ℂ) : Matrix m₂ m₂ ℂ :=
  phaseShiftDiag
    (fun j ↦ Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) -
      Complex.arg (star (gR₂ j)) - Complex.arg (t₁ j))

/-- Definitional unfolding of `coopPhaseShift₂`. -/
theorem coopPhaseShift₂_def {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₂]
    (t₂ gR₁ : m₁ → ℂ) (gR₂ t₁ : m₂ → ℂ) :
    coopPhaseShift₂ t₂ gR₁ gR₂ t₁ =
      phaseShiftDiag
        (fun j ↦ Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) -
          Complex.arg (star (gR₂ j)) - Complex.arg (t₁ j)) := by
  rfl

/-- Characterization of `coopPhaseShift₂` as `optSingleReflectPhase` with reference gain
`∑ i, star (gR₁ i) * t₂ i`. -/
theorem coopPhaseShift₂_eq_optSingleReflectPhase {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₂] (t₂ gR₁ : m₁ → ℂ) (gR₂ t₁ : m₂ → ℂ) :
    coopPhaseShift₂ t₂ gR₁ gR₂ t₁ =
      optSingleReflectPhase (∑ i : m₁, star (gR₁ i) * t₂ i) gR₂ t₁ := by
  rw [coopPhaseShift₂_def, optSingleReflectPhase_def]

/-- Diagonal entry of `coopPhaseShift₂`. -/
@[simp]
theorem coopPhaseShift₂_apply_self {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₂]
    (t₂ gR₁ : m₁ → ℂ) (gR₂ t₁ : m₂ → ℂ) (j : m₂) :
    coopPhaseShift₂ t₂ gR₁ gR₂ t₁ j j =
      Complex.exp
        (Complex.I *
          ((Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) -
            Complex.arg (star (gR₂ j)) - Complex.arg (t₁ j) : ℝ) : ℂ)) :=
  phaseShiftDiag_apply_self _ j

/-- Off-diagonal vanishing of `coopPhaseShift₂`. -/
@[simp]
theorem coopPhaseShift₂_apply_ne {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₂]
    (t₂ gR₁ : m₁ → ℂ) (gR₂ t₁ : m₂ → ℂ) {j l : m₂} (hjl : j ≠ l) :
    coopPhaseShift₂ t₂ gR₁ gR₂ t₁ j l = 0 :=
  phaseShiftDiag_apply_ne _ hjl

/-- `coopPhaseShift₂` is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_coopPhaseShift₂ {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₂]
    (t₂ gR₁ : m₁ → ℂ) (gR₂ t₁ : m₂ → ℂ) :
    IsUnimodularDiag (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) :=
  isUnimodularDiag_phaseShiftDiag _

/-- Explicit polar representation of the rank-one double-reflection channel evaluated at the
cooperative phase-shift pair `(coopPhaseShift₁ t₁ gT₂ t₂ gT₁, coopPhaseShift₂ t₂ gR₁ gR₂ t₁)`. -/
theorem doubleReflectChannel_coop_eq {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ) :
    doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
        (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) =
      (((∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖) : ℝ) : ℂ) *
        Complex.exp
          ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
            Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) * Complex.I) := by
  rw [doubleReflectChannel_rankOne, coopPhaseShift₁_def, coopPhaseShift₂_def,
    sum_phaseShiftDiag_mul, sum_phaseShiftDiag_mul, Complex.ofReal_mul]
  calc
    (((∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖ : ℝ) : ℂ) *
        Complex.exp ((Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℂ) * Complex.I)) *
      (((∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖ : ℝ) : ℂ) *
        Complex.exp ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) : ℂ) * Complex.I))
      = (((∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖ : ℝ) : ℂ) *
          ((∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖ : ℝ) : ℂ)) *
        (Complex.exp ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℂ) * Complex.I)) := by ring
    _ = (((∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖ : ℝ) : ℂ) *
          ((∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖ : ℝ) : ℂ)) *
        Complex.exp
          ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
            Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) * Complex.I) := by
        rw [exp_I_mul_coop_angle]

/-- Exact attainment of the double-reflection norm upper bound by the cooperative phase-shift
pair `(coopPhaseShift₁, coopPhaseShift₂)`. -/
@[simp]
theorem norm_doubleReflectChannel_coop {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ) :
    ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
        (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ =
      (∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖) := by
  rw [doubleReflectChannel_coop_eq]
  refine norm_real_mul_exp_I_mul (mul_nonneg ?_ ?_) _
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (gR₂ j)) (norm_nonneg (t₁ j))
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg (t₂ i)) (norm_nonneg (gT₁ i))

/-- Global optimality of `(coopPhaseShift₁, coopPhaseShift₂)` for the rank-one double-reflection
channel norm over all unimodular diagonal pairs `(Φ₁, Φ₂)`. -/
theorem norm_doubleReflectChannel_le_coop {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : IsUnimodularDiag Φ₁) (hΦ₂ : IsUnimodularDiag Φ₂) :
    ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂‖ ≤
      ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
        (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ := by
  rw [norm_doubleReflectChannel_coop]
  exact norm_doubleReflectChannel_rankOne_le gR₂ t₁ t₂ gT₁ hΦ₁ hΦ₂

/-- Closed-form polar evaluation of the first single-reflection channel at `coopPhaseShift₁`
under constant-modulus element gains `‖gT₁ i‖ = cT₁` and `‖t₂ i‖ = c₂ > 0`. -/
theorem singleReflectChannel_coopPhaseShift₁ {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁]
    (t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (cT₁ c₂ : ℝ) (hc₂ : 0 < c₂)
    (hgT₁ : ∀ i : m₁, ‖gT₁ i‖ = cT₁) (ht₂ : ∀ i : m₁, ‖t₂ i‖ = c₂) :
    singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) =
      (((cT₁ / c₂) * ‖∑ i : m₁, star (gR₁ i) * t₂ i‖ : ℝ) : ℂ) *
        Complex.exp
          ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
            Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) * Complex.I) := by
  set s₁ : ℂ := ∑ j : m₂, star (t₁ j) * gT₂ j
  set s₂ : ℂ := ∑ i : m₁, star (gR₁ i) * t₂ i
  have hc₂_ne : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂.ne'
  have hterm : ∀ i : m₁,
      star (gR₁ i) * coopPhaseShift₁ t₁ gT₂ t₂ gT₁ i i * gT₁ i =
        ((cT₁ / c₂ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
          (star (gR₁ i) * t₂ i) := by
    intro i
    rw [coopPhaseShift₁_apply_self, exp_phase_split]
    have ht₂_eq :
        Complex.exp (-(Complex.arg (star (t₂ i)) : ℂ) * Complex.I) =
          (c₂ : ℂ)⁻¹ * t₂ i := by
      rw [exp_neg_I_mul_arg_star]
      conv_rhs =>
        rw [← Complex.norm_mul_exp_arg_mul_I (t₂ i), ht₂ i]
      rw [← mul_assoc, inv_mul_cancel₀ hc₂_ne, one_mul]
    rw [ht₂_eq]
    calc
      star (gR₁ i) *
          (Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
            ((c₂ : ℂ)⁻¹ * t₂ i) *
            Complex.exp (-(Complex.arg (gT₁ i) : ℂ) * Complex.I)) *
          gT₁ i
        = (gT₁ i * Complex.exp (-(Complex.arg (gT₁ i) : ℂ) * Complex.I)) * (c₂ : ℂ)⁻¹ *
            Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) * (star (gR₁ i) * t₂ i) := by ring
      _ = (cT₁ : ℂ) * (c₂ : ℂ)⁻¹ * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
            (star (gR₁ i) * t₂ i) := by
          rw [mul_exp_neg_arg_mul_I (gT₁ i), hgT₁ i]
      _ = ((cT₁ / c₂ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
            (star (gR₁ i) * t₂ i) := by
          rw [Complex.ofReal_div, div_eq_mul_inv]
  rw [singleReflectChannel_def, zero_add]
  simp_rw [hterm, ← Finset.mul_sum]
  change ((cT₁ / c₂ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) * s₂ = _
  conv_lhs =>
    rhs
    rw [← Complex.norm_mul_exp_arg_mul_I s₂]
  rw [Complex.ofReal_mul]
  calc
    ((cT₁ / c₂ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
        ((‖s₂‖ : ℂ) * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I))
      = ((cT₁ / c₂ : ℝ) : ℂ) * (‖s₂‖ : ℂ) *
          (Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I)) := by ring
    _ = ((cT₁ / c₂ : ℝ) : ℂ) * (‖s₂‖ : ℂ) *
          Complex.exp (((Complex.arg s₁ + Complex.arg s₂ : ℝ) : ℂ) * Complex.I) := by
        rw [exp_I_mul_coop_angle]

/-- Closed-form polar evaluation of the second single-reflection channel at `coopPhaseShift₂`
under constant-modulus element gains `‖t₁ j‖ = c₁ > 0` and `‖gR₂ j‖ = cR₂`. -/
theorem singleReflectChannel_coopPhaseShift₂ {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gR₁ : m₁ → ℂ)
    (c₁ cR₂ : ℝ) (hc₁ : 0 < c₁)
    (ht₁ : ∀ j : m₂, ‖t₁ j‖ = c₁) (hgR₂ : ∀ j : m₂, ‖gR₂ j‖ = cR₂) :
    singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) =
      (((cR₂ / c₁) * ‖∑ j : m₂, star (t₁ j) * gT₂ j‖ : ℝ) : ℂ) *
        Complex.exp
          ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
            Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) * Complex.I) := by
  set s₁ : ℂ := ∑ j : m₂, star (t₁ j) * gT₂ j
  set s₂ : ℂ := ∑ i : m₁, star (gR₁ i) * t₂ i
  have hc₁_ne : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁.ne'
  have hterm : ∀ j : m₂,
      star (gR₂ j) * coopPhaseShift₂ t₂ gR₁ gR₂ t₁ j j * gT₂ j =
        ((cR₂ / c₁ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
          (star (t₁ j) * gT₂ j) := by
    intro j
    rw [coopPhaseShift₂_apply_self, exp_phase_split]
    have ht₁_eq :
        Complex.exp (-(Complex.arg (t₁ j) : ℂ) * Complex.I) =
          (c₁ : ℂ)⁻¹ * star (t₁ j) := by
      rw [← exp_I_mul_arg_star (t₁ j)]
      conv_rhs =>
        rw [← Complex.norm_mul_exp_arg_mul_I (star (t₁ j)), norm_star, ht₁ j]
      rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul]
    rw [ht₁_eq]
    calc
      star (gR₂ j) *
          (Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
            Complex.exp (-(Complex.arg (star (gR₂ j)) : ℂ) * Complex.I) *
            ((c₁ : ℂ)⁻¹ * star (t₁ j))) *
          gT₂ j
        = (star (gR₂ j) * Complex.exp (-(Complex.arg (star (gR₂ j)) : ℂ) * Complex.I)) *
            (c₁ : ℂ)⁻¹ * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
            (star (t₁ j) * gT₂ j) := by ring
      _ = (cR₂ : ℂ) * (c₁ : ℂ)⁻¹ * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
            (star (t₁ j) * gT₂ j) := by
          rw [mul_exp_neg_arg_mul_I (star (gR₂ j)), norm_star, hgR₂ j]
      _ = ((cR₂ / c₁ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
            (star (t₁ j) * gT₂ j) := by
          rw [Complex.ofReal_div, div_eq_mul_inv]
  rw [singleReflectChannel_def, zero_add]
  simp_rw [hterm, ← Finset.mul_sum]
  change ((cR₂ / c₁ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) * s₁ = _
  conv_lhs =>
    rhs
    rw [← Complex.norm_mul_exp_arg_mul_I s₁]
  rw [Complex.ofReal_mul]
  calc
    ((cR₂ / c₁ : ℝ) : ℂ) * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
        ((‖s₁‖ : ℂ) * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I))
      = ((cR₂ / c₁ : ℝ) : ℂ) * (‖s₁‖ : ℂ) *
          (Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I)) := by ring
    _ = ((cR₂ / c₁ : ℝ) : ℂ) * (‖s₁‖ : ℂ) *
          Complex.exp (((Complex.arg s₁ + Complex.arg s₂ : ℝ) : ℂ) * Complex.I) := by
        rw [exp_I_mul_coop_angle]

/-- Simultaneous phase alignment of both single-reflection channels `h_sr1` and `h_sr2` with the
double-reflection phase `arg (∑ j, star (t₁ j) * gT₂ j) + arg (∑ i, star (gR₁ i) * t₂ i)` under
constant-modulus element gains. -/
theorem coop_singleReflect_aligned {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (cT₁ c₂ c₁ cR₂ : ℝ) (hc₂ : 0 < c₂) (hc₁ : 0 < c₁)
    (hgT₁ : ∀ i : m₁, ‖gT₁ i‖ = cT₁) (ht₂ : ∀ i : m₁, ‖t₂ i‖ = c₂)
    (ht₁ : ∀ j : m₂, ‖t₁ j‖ = c₁) (hgR₂ : ∀ j : m₂, ‖gR₂ j‖ = cR₂) :
    singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) =
        (((cT₁ / c₂) * ‖∑ i : m₁, star (gR₁ i) * t₂ i‖ : ℝ) : ℂ) *
          Complex.exp
            ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
              Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) * Complex.I) ∧
      singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) =
        (((cR₂ / c₁) * ‖∑ j : m₂, star (t₁ j) * gT₂ j‖ : ℝ) : ℂ) *
          Complex.exp
            ((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
              Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) * Complex.I) :=
  ⟨singleReflectChannel_coopPhaseShift₁ t₁ gT₂ t₂ gT₁ gR₁ cT₁ c₂ hc₂ hgT₁ ht₂,
    singleReflectChannel_coopPhaseShift₂ gR₂ t₁ gT₂ t₂ gR₁ c₁ cR₂ hc₁ ht₁ hgR₂⟩

private lemma nonneg_ratio_mul_norm {ι : Type*} [Fintype ι] (u f : ι → ℂ) (cU cV : ℝ)
    (hcV : 0 < cV) (hu : ∀ i : ι, ‖u i‖ = cU) :
    0 ≤ (cU / cV) * ‖∑ i : ι, f i‖ := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hcU : 0 ≤ cU := hu i₀ ▸ norm_nonneg (u i₀)
    exact mul_nonneg (div_nonneg hcU hcV.le) (norm_nonneg _)
  · rw [not_nonempty_iff] at hne
    simp

/-- Constructive (phase-cancellation-free) superposition of the double-reflection channel and
both single-reflection channels at `(coopPhaseShift₁, coopPhaseShift₂)` under constant-modulus
element gains. -/
theorem norm_coop_superposition_eq {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (cT₁ c₂ c₁ cR₂ : ℝ) (hc₂ : 0 < c₂) (hc₁ : 0 < c₁)
    (hgT₁ : ∀ i : m₁, ‖gT₁ i‖ = cT₁) (ht₂ : ∀ i : m₁, ‖t₂ i‖ = c₂)
    (ht₁ : ∀ j : m₂, ‖t₁ j‖ = c₁) (hgR₂ : ∀ j : m₂, ‖gR₂ j‖ = cR₂) :
    ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
        (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
      singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
      singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ =
      ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ +
        ‖singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁)‖ +
        ‖singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ := by
  set ψ : ℝ := Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
    Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i)
  set r_dr : ℝ := (∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖)
  set r₁ : ℝ := (cT₁ / c₂) * ‖∑ i : m₁, star (gR₁ i) * t₂ i‖
  set r₂ : ℝ := (cR₂ / c₁) * ‖∑ j : m₂, star (t₁ j) * gT₂ j‖
  have hr_dr : 0 ≤ r_dr := mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hr₁ : 0 ≤ r₁ := nonneg_ratio_mul_norm gT₁ (fun i ↦ star (gR₁ i) * t₂ i) cT₁ c₂ hc₂ hgT₁
  have hr₂ : 0 ≤ r₂ := nonneg_ratio_mul_norm gR₂ (fun j ↦ star (t₁ j) * gT₂ j) cR₂ c₁ hc₁ hgR₂
  have hdr := doubleReflectChannel_coop_eq gR₂ t₁ gT₂ t₂ gT₁ gR₁
  have hsr₁ := singleReflectChannel_coopPhaseShift₁ t₁ gT₂ t₂ gT₁ gR₁ cT₁ c₂ hc₂ hgT₁ ht₂
  have hsr₂ := singleReflectChannel_coopPhaseShift₂ gR₂ t₁ gT₂ t₂ gR₁ c₁ cR₂ hc₁ ht₁ hgR₂
  have hnorm_sr₁ :
      ‖singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁)‖ = r₁ := by
    rw [hsr₁]
    exact norm_real_mul_exp_I_mul hr₁ ψ
  have hnorm_sr₂ :
      ‖singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ = r₂ := by
    rw [hsr₂]
    exact norm_real_mul_exp_I_mul hr₂ ψ
  rw [norm_doubleReflectChannel_coop, hnorm_sr₁, hnorm_sr₂, hdr, hsr₁, hsr₂]
  have hsum :
      (r_dr : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) +
        (r₁ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) +
        (r₂ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) =
      ((r_dr + r₁ + r₂ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_add]
    ring
  rw [hsum]
  exact norm_real_mul_exp_I_mul (by linarith) ψ

/-- Cooperative lower bound on the total superimposed channel norm
`‖g₀ + h_dr + h_sr1 + h_sr2‖ ≥ max (‖h_dr‖ - ‖g₀‖) 0` under constant-modulus element gains. -/
theorem norm_coop_totalChannel_ge {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (cT₁ c₂ c₁ cR₂ : ℝ) (hc₂ : 0 < c₂) (hc₁ : 0 < c₁)
    (hgT₁ : ∀ i : m₁, ‖gT₁ i‖ = cT₁) (ht₂ : ∀ i : m₁, ‖t₂ i‖ = c₂)
    (ht₁ : ∀ j : m₂, ‖t₁ j‖ = c₁) (hgR₂ : ∀ j : m₂, ‖gR₂ j‖ = cR₂) :
    ‖g₀ +
        doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
        singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
        singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ ≥
      max
        (‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
            (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ -
          ‖g₀‖)
        0 := by
  set h_dr := doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
    (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)
  set h_sr1 := singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁)
  set h_sr2 := singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)
  have hsup := norm_coop_superposition_eq gR₂ t₁ gT₂ t₂ gT₁ gR₁ cT₁ c₂ c₁ cR₂
    hc₂ hc₁ hgT₁ ht₂ ht₁ hgR₂
  have hrev : ‖h_dr + h_sr1 + h_sr2‖ - ‖g₀‖ ≤ ‖g₀ + (h_dr + h_sr1 + h_sr2)‖ := by
    have htri := norm_sub_norm_le (h_dr + h_sr1 + h_sr2) (-g₀)
    simpa [sub_neg_eq_add, add_comm] using htri
  have hle : ‖h_dr‖ - ‖g₀‖ ≤ ‖g₀ + h_dr + h_sr1 + h_sr2‖ := by
    have h1 : ‖h_dr‖ ≤ ‖h_dr + h_sr1 + h_sr2‖ := by
      rw [hsup]
      linarith [norm_nonneg h_sr1, norm_nonneg h_sr2]
    have h2 : g₀ + h_dr + h_sr1 + h_sr2 = g₀ + (h_dr + h_sr1 + h_sr2) := by ring
    rw [h2]
    linarith
  exact max_le hle (norm_nonneg _)

/-- Constant-modulus cooperative lower bound
`‖g₀ + h_dr + h_sr1 + h_sr2‖ ≥ max (M₂ * M₁ * cR₂ * c₁ * c₂ * cT₁ - ‖g₀‖) 0`. -/
theorem norm_coop_totalChannel_constModulus_ge {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (cT₁ c₂ c₁ cR₂ : ℝ) (hc₂ : 0 < c₂) (hc₁ : 0 < c₁)
    (hgT₁ : ∀ i : m₁, ‖gT₁ i‖ = cT₁) (ht₂ : ∀ i : m₁, ‖t₂ i‖ = c₂)
    (ht₁ : ∀ j : m₂, ‖t₁ j‖ = c₁) (hgR₂ : ∀ j : m₂, ‖gR₂ j‖ = cR₂) :
    ‖g₀ +
        doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
        singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
        singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ ≥
      max
        ((Fintype.card m₂ : ℝ) * (Fintype.card m₁ : ℝ) * cR₂ * c₁ * c₂ * cT₁ - ‖g₀‖)
        0 := by
  have hge := norm_coop_totalChannel_ge g₀ gR₂ t₁ gT₂ t₂ gT₁ gR₁ cT₁ c₂ c₁ cR₂
    hc₂ hc₁ hgT₁ ht₂ ht₁ hgR₂
  have hdr :
      ‖doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ =
        (Fintype.card m₂ : ℝ) * (Fintype.card m₁ : ℝ) * cR₂ * c₁ * c₂ * cT₁ := by
    rw [norm_doubleReflectChannel_coop]
    simp [hgR₂, ht₁, ht₂, hgT₁]
    ring
  rwa [hdr] at hge

end CooperativePhaseShift

/-! ### 3. Superposition Bounds, Full-Alignment Attainment, and Uniqueness -/

section SuperpositionOpt

/-- Triangle-inequality upper bound on the superimposed channel `g₀ + h_dr + h_sr1 + h_sr2` for a
rank-one inter-surface link `G₁₂ = Matrix.vecMulVec t₁ (star t₂)` and any unimodular diagonal
reflection matrices `Φ₁` and `Φ₂`. -/
theorem norm_multiReflectSuperposition_le {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (hG : G₁₂ = Matrix.vecMulVec t₁ (star t₂))
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : IsUnimodularDiag Φ₁) (hΦ₂ : IsUnimodularDiag Φ₂) :
    ‖g₀ + doubleReflectChannel gR₂ G₁₂ gT₁ Φ₁ Φ₂ +
        singleReflectChannel 0 gR₁ gT₁ Φ₁ + singleReflectChannel 0 gR₂ gT₂ Φ₂‖ ≤
      ‖g₀‖ + (∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖) +
        (∑ i : m₁, ‖gR₁ i‖ * ‖gT₁ i‖) + (∑ j : m₂, ‖gR₂ j‖ * ‖gT₂ j‖) := by
  subst hG
  have hdr := norm_doubleReflectChannel_rankOne_le gR₂ t₁ t₂ gT₁ hΦ₁ hΦ₂
  have hsr₁ : ‖singleReflectChannel 0 gR₁ gT₁ Φ₁‖ ≤ ∑ i : m₁, ‖gR₁ i‖ * ‖gT₁ i‖ := by
    simpa using norm_singleReflectChannel_le 0 gR₁ gT₁ hΦ₁
  have hsr₂ : ‖singleReflectChannel 0 gR₂ gT₂ Φ₂‖ ≤ ∑ j : m₂, ‖gR₂ j‖ * ‖gT₂ j‖ := by
    simpa using norm_singleReflectChannel_le 0 gR₂ gT₂ hΦ₂
  have htri₁ := norm_add_le
    (g₀ + doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂ +
      singleReflectChannel 0 gR₁ gT₁ Φ₁)
    (singleReflectChannel 0 gR₂ gT₂ Φ₂)
  have htri₂ := norm_add_le
    (g₀ + doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂)
    (singleReflectChannel 0 gR₁ gT₁ Φ₁)
  have htri₃ := norm_add_le g₀
    (doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂)
  linarith

/-- Exact attainment of the multi-reflection superposition upper bound by
`(coopPhaseShift₁, coopPhaseShift₂)` when both single-reflection channels align with their
respective inter-surface inner products and `g₀` shares the cooperative phase. -/
theorem norm_multiReflectSuperposition_eq_of_aligned {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (hG : G₁₂ = Matrix.vecMulVec t₁ (star t₂))
    (ha : ∀ i : m₁, gR₁ i * gT₁ i ≠ 0 →
      Complex.exp (((Complex.arg (t₂ i) - Complex.arg (gR₁ i) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (∑ k : m₁, star (gR₁ k) * t₂ k) : ℂ) * Complex.I))
    (hb : ∀ j : m₂, gR₂ j * gT₂ j ≠ 0 →
      Complex.exp (((Complex.arg (gT₂ j) - Complex.arg (t₁ j) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (∑ k : m₂, star (t₁ k) * gT₂ k) : ℂ) * Complex.I))
    (hc : g₀ = (‖g₀‖ : ℂ) * Complex.exp
      (((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
        Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) : ℂ) * Complex.I)) :
    ‖g₀ +
        doubleReflectChannel gR₂ G₁₂ gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
        singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
        singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ =
      ‖g₀‖ + (∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖) +
        (∑ i : m₁, ‖gR₁ i‖ * ‖gT₁ i‖) + (∑ j : m₂, ‖gR₂ j‖ * ‖gT₂ j‖) := by
  subst hG
  set s₁ : ℂ := ∑ j : m₂, star (t₁ j) * gT₂ j
  set s₂ : ℂ := ∑ i : m₁, star (gR₁ i) * t₂ i
  set ψ : ℝ := Complex.arg s₁ + Complex.arg s₂
  have hsr₁_term : ∀ i : m₁,
      star (gR₁ i) * coopPhaseShift₁ t₁ gT₂ t₂ gT₁ i i * gT₁ i =
        ((‖gR₁ i‖ * ‖gT₁ i‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    intro i
    by_cases hzero : gR₁ i * gT₁ i = 0
    · rcases mul_eq_zero.mp hzero with hR | hT
      · simp [hR]
      · simp [hT]
    · rw [coopPhaseShift₁_apply_self, exp_phase_split]
      have halign :
          Complex.exp ((Complex.arg (star (gR₁ i)) : ℂ) * Complex.I) *
              Complex.exp (-(Complex.arg (star (t₂ i)) : ℂ) * Complex.I) =
            Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) := by
        rw [exp_I_mul_arg_star (gR₁ i), exp_neg_I_mul_arg_star (t₂ i), ← Complex.exp_add]
        have harg_eq :
            (-(Complex.arg (gR₁ i) : ℂ) * Complex.I + (Complex.arg (t₂ i) : ℂ) * Complex.I) =
              (((Complex.arg (t₂ i) - Complex.arg (gR₁ i) : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg_eq]
        exact ha i hzero
      calc
        star (gR₁ i) *
            (Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
              Complex.exp (-(Complex.arg (star (t₂ i)) : ℂ) * Complex.I) *
              Complex.exp (-(Complex.arg (gT₁ i) : ℂ) * Complex.I)) *
            gT₁ i
          = (‖star (gR₁ i)‖ : ℂ) *
              (Complex.exp ((Complex.arg (star (gR₁ i)) : ℂ) * Complex.I) *
                Complex.exp (-(Complex.arg (star (t₂ i)) : ℂ) * Complex.I)) *
              (gT₁ i * Complex.exp (-(Complex.arg (gT₁ i) : ℂ) * Complex.I)) *
              Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) := by
            conv_lhs =>
              lhs
              lhs
              rw [← Complex.norm_mul_exp_arg_mul_I (star (gR₁ i))]
            ring
        _ = ((‖gR₁ i‖ * ‖gT₁ i‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
            rw [halign, mul_exp_neg_arg_mul_I (gT₁ i), norm_star]
            calc
              (‖gR₁ i‖ : ℂ) * Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
                  (‖gT₁ i‖ : ℂ) * Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I)
                = ((‖gR₁ i‖ : ℂ) * (‖gT₁ i‖ : ℂ)) *
                    (Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) *
                      Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I)) := by ring
              _ = ((‖gR₁ i‖ * ‖gT₁ i‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
                  rw [← Complex.ofReal_mul, exp_I_mul_coop_angle]
  have hsr₂_term : ∀ j : m₂,
      star (gR₂ j) * coopPhaseShift₂ t₂ gR₁ gR₂ t₁ j j * gT₂ j =
        ((‖gR₂ j‖ * ‖gT₂ j‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    intro j
    by_cases hzero : gR₂ j * gT₂ j = 0
    · rcases mul_eq_zero.mp hzero with hR | hT
      · simp [hR]
      · simp [hT]
    · rw [coopPhaseShift₂_apply_self, exp_phase_split]
      have halign :
          Complex.exp (-(Complex.arg (t₁ j) : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg (gT₂ j) : ℂ) * Complex.I) =
            Complex.exp ((Complex.arg s₁ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        have harg_eq :
            (-(Complex.arg (t₁ j) : ℂ) * Complex.I + (Complex.arg (gT₂ j) : ℂ) * Complex.I) =
              (((Complex.arg (gT₂ j) - Complex.arg (t₁ j) : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg_eq]
        exact hb j hzero
      calc
        star (gR₂ j) *
            (Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) *
              Complex.exp (-(Complex.arg (star (gR₂ j)) : ℂ) * Complex.I) *
              Complex.exp (-(Complex.arg (t₁ j) : ℂ) * Complex.I)) *
            gT₂ j
          = (star (gR₂ j) * Complex.exp (-(Complex.arg (star (gR₂ j)) : ℂ) * Complex.I)) *
              (‖gT₂ j‖ : ℂ) *
              (Complex.exp (-(Complex.arg (t₁ j) : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg (gT₂ j) : ℂ) * Complex.I)) *
              Complex.exp ((Complex.arg s₂ : ℂ) * Complex.I) := by
            conv_lhs =>
              rhs
              rw [← Complex.norm_mul_exp_arg_mul_I (gT₂ j)]
            ring
        _ = ((‖gR₂ j‖ * ‖gT₂ j‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
            rw [mul_exp_neg_arg_mul_I (star (gR₂ j)), norm_star, halign, Complex.ofReal_mul,
              mul_assoc, exp_I_mul_coop_angle]
  have hsr₁ :
      singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) =
        ((∑ i : m₁, ‖gR₁ i‖ * ‖gT₁ i‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [singleReflectChannel_def, zero_add]
    simp_rw [hsr₁_term, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hsr₂ :
      singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) =
        ((∑ j : m₂, ‖gR₂ j‖ * ‖gT₂ j‖ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [singleReflectChannel_def, zero_add]
    simp_rw [hsr₂_term, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hdr := doubleReflectChannel_coop_eq gR₂ t₁ gT₂ t₂ gT₁ gR₁
  set r_dr : ℝ := (∑ j : m₂, ‖gR₂ j‖ * ‖t₁ j‖) * (∑ i : m₁, ‖t₂ i‖ * ‖gT₁ i‖)
  set r_sr₁ : ℝ := ∑ i : m₁, ‖gR₁ i‖ * ‖gT₁ i‖
  set r_sr₂ : ℝ := ∑ j : m₂, ‖gR₂ j‖ * ‖gT₂ j‖
  have hr_dr : 0 ≤ r_dr := mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hr_sr₁ : 0 ≤ r_sr₁ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr_sr₂ : 0 ≤ r_sr₂ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set r_tot : ℝ := ‖g₀‖ + r_dr + r_sr₁ + r_sr₂
  have hr_tot : 0 ≤ r_tot := by linarith [norm_nonneg g₀]
  have htot :
      g₀ +
          doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
            (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
          singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
          singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) =
        (r_tot : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    change
      doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) =
        (r_dr : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) at hdr
    rw [hc, hdr, hsr₁, hsr₂]
    simp only [r_tot, r_dr, r_sr₁, r_sr₂, Complex.ofReal_add]
    ring
  rw [htot]
  exact norm_real_mul_exp_I_mul hr_tot ψ

private lemma exp_arg_sub_eq_of_constModulus_sum {ι : Type*} [Fintype ι]
    (u v : ι → ℂ) (cU cV : ℝ) (hcV : 0 < cV)
    (hu : ∀ k : ι, ‖u k‖ = cU) (hv : ∀ k : ι, ‖v k‖ = cV)
    (hsum : ‖∑ k : ι, star (u k) * v k‖ = (Fintype.card ι : ℝ) * cU * cV) :
    ∀ i : ι, u i ≠ 0 →
      Complex.exp (((Complex.arg (v i) - Complex.arg (u i) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (∑ k : ι, star (u k) * v k) : ℂ) * Complex.I) := by
  classical
  intro i hui
  set s : ℂ := ∑ k : ι, star (u k) * v k
  set z₀ : ℂ := star (u i) * v i
  have hcU : 0 < cU := hu i ▸ norm_pos_iff.mpr hui
  have hvi : v i ≠ 0 := norm_pos_iff.mp (hv i ▸ hcV)
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hui) hvi
  have hcU_ne : (cU : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcU.ne'
  have hcV_ne : (cV : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcV.ne'
  have hz₀_norm : ‖z₀‖ = cU * cV := by rw [norm_mul, norm_star, hu i, hv i]
  have hsplit : s = z₀ + ∑ k ∈ Finset.univ.erase i, star (u k) * v k :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ star (u k) * v k) (Finset.mem_univ i)).symm
  have hnorm_split :
      ‖z₀ + ∑ k ∈ Finset.univ.erase i, star (u k) * v k‖ =
        ‖z₀‖ + ∑ k ∈ Finset.univ.erase i, ‖star (u k) * v k‖ := by
    rw [← hsplit, hsum]
    have hnorm_term : ∀ k : ι, ‖star (u k) * v k‖ = cU * cV := fun k ↦ by
      rw [norm_mul, norm_star, hu k, hv k]
    simp_rw [hnorm_term, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, nsmul_eq_mul]
    rw [Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨i⟩), hz₀_norm]
    ring
  have halign := eq_of_norm_add_sum_eq (Finset.univ.erase i) z₀ hz₀
    (fun k ↦ star (u k) * v k) hnorm_split
  have hall : ∀ k : ι,
      star (u k) * v k = (cU * cV : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · have hk_norm : ‖star (u k) * v k‖ = cU * cV := by
        rw [norm_mul, norm_star, hu k, hv k]
      conv_lhs =>
        rw [← Complex.norm_mul_exp_arg_mul_I (star (u k) * v k), hk_norm, Complex.ofReal_mul]
    · have hk := halign k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
      have hkn : ‖star (u k) * v k‖ = cU * cV := by rw [norm_mul, norm_star, hu k, hv k]
      rwa [hkn, Complex.ofReal_mul] at hk
  have hs_eq :
      s = ((Fintype.card ι : ℝ) * cU * cV : ℂ) *
        Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) := by
    change ∑ k : ι, star (u k) * v k = _
    simp_rw [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Complex.ofReal_natCast]
    ring
  have hexp_s :
      Complex.exp ((Complex.arg s : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) := by
    have h1 : (‖s‖ : ℂ) * Complex.exp ((Complex.arg s : ℂ) * Complex.I) = s :=
      Complex.norm_mul_exp_arg_mul_I s
    rw [hsum, Complex.ofReal_mul, Complex.ofReal_mul] at h1
    have hcard_ne : ((Fintype.card ι : ℝ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    have hne : ((Fintype.card ι : ℝ) * cU * cV : ℂ) ≠ 0 := by
      push_cast
      exact mul_ne_zero (mul_ne_zero hcard_ne hcU_ne) hcV_ne
    exact mul_left_cancel₀ hne (h1.trans hs_eq)
  rw [hexp_s]
  have hz₀_norm_ne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀)
  have hexp_z₀ :
      Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) =
        ((cU : ℂ)⁻¹ * star (u i)) * ((cV : ℂ)⁻¹ * v i) := by
    apply mul_left_cancel₀ hz₀_norm_ne
    rw [Complex.norm_mul_exp_arg_mul_I z₀, hz₀_norm, Complex.ofReal_mul]
    calc
      z₀ = ((cU : ℂ) * (cU : ℂ)⁻¹) * ((cV : ℂ) * (cV : ℂ)⁻¹) * (star (u i) * v i) := by
          rw [mul_inv_cancel₀ hcU_ne, mul_inv_cancel₀ hcV_ne, one_mul, one_mul]
      _ = (cU : ℂ) * (cV : ℂ) * (((cU : ℂ)⁻¹ * star (u i)) * ((cV : ℂ)⁻¹ * v i)) := by ring
  have hu_exp : (cU : ℂ)⁻¹ * star (u i) = Complex.exp (-(Complex.arg (u i) : ℂ) * Complex.I) := by
    rw [← exp_I_mul_arg_star (u i)]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (star (u i)), norm_star, hu i]
    rw [← mul_assoc, inv_mul_cancel₀ hcU_ne, one_mul]
  have hv_exp : (cV : ℂ)⁻¹ * v i = Complex.exp ((Complex.arg (v i) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (v i), hv i]
    rw [← mul_assoc, inv_mul_cancel₀ hcV_ne, one_mul]
  rw [hexp_z₀, hu_exp, hv_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Constant-modulus full-alignment attainment for the multi-reflection superposition channel. -/
theorem norm_multiReflectSuperposition_coop_constModulus {m₁ m₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (G₁₂ : Matrix m₂ m₁ ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (hG : G₁₂ = Matrix.vecMulVec t₁ (star t₂))
    (cT₁ cR₁ c₂ c₁ cR₂ cT₂ : ℝ) (hc₂ : 0 < c₂) (hc₁ : 0 < c₁)
    (hgT₁ : ∀ i : m₁, ‖gT₁ i‖ = cT₁) (hgR₁ : ∀ i : m₁, ‖gR₁ i‖ = cR₁)
    (ht₂ : ∀ i : m₁, ‖t₂ i‖ = c₂) (ht₁ : ∀ j : m₂, ‖t₁ j‖ = c₁)
    (hgR₂ : ∀ j : m₂, ‖gR₂ j‖ = cR₂) (hgT₂ : ∀ j : m₂, ‖gT₂ j‖ = cT₂)
    (hs₁ : ‖∑ j : m₂, star (t₁ j) * gT₂ j‖ = (Fintype.card m₂ : ℝ) * c₁ * cT₂)
    (hs₂ : ‖∑ i : m₁, star (gR₁ i) * t₂ i‖ = (Fintype.card m₁ : ℝ) * cR₁ * c₂)
    (hc : g₀ = (‖g₀‖ : ℂ) * Complex.exp
      (((Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) +
        Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) : ℝ) : ℂ) * Complex.I)) :
    ‖g₀ +
        doubleReflectChannel gR₂ G₁₂ gT₁
          (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) (coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
        singleReflectChannel 0 gR₁ gT₁ (coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
        singleReflectChannel 0 gR₂ gT₂ (coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ =
      ‖g₀‖ + (Fintype.card m₂ : ℝ) * (Fintype.card m₁ : ℝ) * cR₂ * c₁ * c₂ * cT₁ +
        (Fintype.card m₁ : ℝ) * cR₁ * cT₁ + (Fintype.card m₂ : ℝ) * cR₂ * cT₂ := by
  have ha : ∀ i : m₁, gR₁ i * gT₁ i ≠ 0 →
      Complex.exp (((Complex.arg (t₂ i) - Complex.arg (gR₁ i) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (∑ k : m₁, star (gR₁ k) * t₂ k) : ℂ) * Complex.I) :=
    fun i hi ↦ exp_arg_sub_eq_of_constModulus_sum gR₁ t₂ cR₁ c₂ hc₂ hgR₁ ht₂ hs₂ i
      (left_ne_zero_of_mul hi)
  have hb : ∀ j : m₂, gR₂ j * gT₂ j ≠ 0 →
      Complex.exp (((Complex.arg (gT₂ j) - Complex.arg (t₁ j) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (∑ k : m₂, star (t₁ k) * gT₂ k) : ℂ) * Complex.I) := by
    intro j hj
    have ht₁j : t₁ j ≠ 0 := norm_pos_iff.mp (ht₁ j ▸ hc₁)
    have hcT₂ : 0 < cT₂ := hgT₂ j ▸ norm_pos_iff.mpr (right_ne_zero_of_mul hj)
    exact exp_arg_sub_eq_of_constModulus_sum t₁ gT₂ c₁ cT₂ hcT₂ ht₁ hgT₂ hs₁ j ht₁j
  rw [norm_multiReflectSuperposition_eq_of_aligned g₀ gR₂ t₁ gT₂ G₁₂ t₂ gT₁ gR₁ hG ha hb hc]
  simp [hgR₂, ht₁, ht₂, hgT₁, hgR₁, hgT₂]
  ring

/-- Uniqueness of the optimal single-reflection matrix `optSingleReflectPhase g₀ gR gT` among
all unimodular diagonal matrices whenever `g₀ ≠ 0` and `gR i * gT i ≠ 0` for all `i`. -/
theorem eq_optSingleReflectPhase_of_norm_eq {n : Type*} [Fintype n] [DecidableEq n]
    (g₀ : ℂ) (gR gT : n → ℂ) {Φ : Matrix n n ℂ} (hΦ : IsUnimodularDiag Φ)
    (hg₀ : g₀ ≠ 0) (hgt : ∀ i : n, gR i * gT i ≠ 0)
    (hmax : ‖singleReflectChannel g₀ gR gT Φ‖ = ‖g₀‖ + ∑ i : n, ‖gR i‖ * ‖gT i‖) :
    Φ = optSingleReflectPhase g₀ gR gT := by
  have hnorm_term : ∀ i : n, ‖star (gR i) * Φ i i * gT i‖ = ‖gR i‖ * ‖gT i‖ := fun i ↦ by
    rw [norm_mul, norm_mul, norm_star, hΦ.norm_diag i, mul_one]
  have hsum :
      ‖g₀ + ∑ i : n, star (gR i) * Φ i i * gT i‖ =
        ‖g₀‖ + ∑ i : n, ‖star (gR i) * Φ i i * gT i‖ := by
    rw [← singleReflectChannel_def]
    simp_rw [hnorm_term]
    exact hmax
  have halign := eq_of_norm_add_sum_eq Finset.univ g₀ hg₀
    (fun i ↦ star (gR i) * Φ i i * gT i) hsum
  ext i j
  by_cases hij : i = j
  · subst hij
    have hi := halign i (Finset.mem_univ i)
    rw [hnorm_term i] at hi
    have hopt :
        star (gR i) * optSingleReflectPhase g₀ gR gT i i * gT i =
          ((‖gR i‖ * ‖gT i‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg g₀ : ℂ) * Complex.I) := by
      rw [optSingleReflectPhase_apply_self, star_mul_exp_phase_mul]
    have heq :
        star (gR i) * Φ i i * gT i = star (gR i) * optSingleReflectPhase g₀ gR gT i i * gT i :=
      hi.trans hopt.symm
    have hgR_ne : star (gR i) ≠ 0 := star_ne_zero.mpr (left_ne_zero_of_mul (hgt i))
    have hgT_ne : gT i ≠ 0 := right_ne_zero_of_mul (hgt i)
    exact mul_left_cancel₀ hgR_ne (mul_right_cancel₀ hgT_ne heq)
  · rw [hΦ.off_diag hij, optSingleReflectPhase_apply_ne g₀ gR gT hij]

end SuperpositionOpt

end PaperLib.InformationTheory

end
