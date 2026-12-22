/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergZeta.Defs
public import PaperLib.NumberTheory.LSeries.SelbergZeta.ResolventInjective
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Spectral Decomposition and Parseval Resolvent Trace Identity for `Γ \ ℍ`

For a cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`, this module diagonalizes the
compact self-adjoint injective automorphic resolvent operator `resolventOp Γ h2` on
`L²(dirichletMeasure Γ)` and establishes the Parseval resolvent trace identity.

## Main results

- `AutomorphicSpectrum`: bundled spectral data of the discrete Laplacian on `Γ \ ℍ` (countable
  orthonormal eigenbasis, nonnegative eigenvalues `λ_i ≥ 0`, simple zero eigenvalue `λ_{i₀} = 0`
  from constant functions, positive spectral gap `λ₁ > 0`, Hilbert–Schmidt summability
  `∑_i (λ_i + 2)⁻² < ∞` and `∑_{i ≠ i₀} λ_i⁻² < ∞`, and the Parseval resolvent trace identity
  for all `1 < s < a`).
- `exists_automorphicSpectrum`: constructs an `AutomorphicSpectrum Γ` under standard Lean axioms.

## References

- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), Chapters 4 and 10, DOI `10.1090/gsm/053`.
- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 1.
- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane TauCeti TauCeti.Fuchsian
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Real

namespace PaperLib.NumberTheory.SelbergZeta

/-- Discrete Laplacian spectral data on `Γ \ ℍ` extracted from the compact self-adjoint
resolvent `resolventOp Γ (by norm_num : (1 : ℝ) < 2)`. -/
structure AutomorphicSpectrum (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] where
  /-- Countable index type of orthonormal eigenfunctions. -/
  Index : Type
  /-- Countability of the spectrum. -/
  countable : Countable Index
  /-- Nonnegative Laplace–Beltrami eigenvalues `λ_i ≥ 0`. -/
  eigenvalue : Index → ℝ
  /-- All eigenvalues are nonnegative. -/
  eigenvalue_nonneg : ∀ i, 0 ≤ eigenvalue i
  /-- Unique index of the constant eigenfunction (`λ_{i₀} = 0`). -/
  zeroIdx : Index
  /-- The constant eigenfunction has eigenvalue `0`. -/
  eigenvalue_zeroIdx : eigenvalue zeroIdx = 0
  /-- Every non-constant eigenfunction has strictly positive eigenvalue. -/
  eigenvalue_pos_of_ne : ∀ {i}, i ≠ zeroIdx → 0 < eigenvalue i
  /-- Positive spectral gap `λ₁ > 0` for all non-constant eigenfunctions. -/
  exists_spectral_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ i, i ≠ zeroIdx → δ ≤ eigenvalue i
  /-- Hilbert–Schmidt square-summability `∑_i (λ_i + 2)⁻² < ∞`. -/
  summable_inv_add_two_sq : Summable fun i ↦ ((eigenvalue i + 2)⁻¹) ^ 2
  /-- Square-summability of inverse nonzero eigenvalues `∑_{i ≠ i₀} λ_i⁻² < ∞`. -/
  summable_inv_sq_ne : Summable fun i : {i // i ≠ zeroIdx} ↦ (eigenvalue i)⁻¹ ^ 2
  /-- Summability of resolvent eigenvalue differences for all `1 < s < a`. -/
  summable_resolvent_diff : ∀ {s a : ℝ}, 1 < s → 1 < a → s < a →
    Summable fun i ↦ (eigenvalue i + s * (s - 1))⁻¹ - (eigenvalue i + a * (a - 1))⁻¹
  /-- Parseval resolvent trace identity for all `1 < s < a`. -/
  tsum_resolvent_diff_eq : ∀ {s a : ℝ}, 1 < s → 1 < a → s < a →
    ∑' i, ((eigenvalue i + s * (s - 1))⁻¹ - (eigenvalue i + a * (a - 1))⁻¹) =
      ∑' δ : Γ, ∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ)

private theorem summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hne : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le (fun i ↦ hf i) (c := (∑' i, ENNReal.ofReal (f i)).toReal) fun s ↦ ?_
  rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hf i)]
  refine ENNReal.toReal_mono hne ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i]
  exact sum_le_tsum s

private theorem automorphicKernel_pos_everywhere (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℝ} (hs : 1 < s) (z w : ℍ) :
    0 < automorphicKernel Γ s z w := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hker_eq : automorphicKernel Γ s z w = ∑' γ : Γ, greenKernel s (dist z (γ • w)) := by
    have h1 := ofReal_automorphicKernel Γ hs (z := z) (w := w)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ greenKernel_nonneg hs0)
      (summable_greenKernel_orbit Γ hs z w)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (automorphicKernel_nonneg Γ hs0 z w)
      (tsum_nonneg fun _ ↦ greenKernel_nonneg hs0)).1 h1
  rw [hker_eq]
  by_cases hzw : z = w
  · subst hzw
    obtain ⟨P⟩ := PrimitiveGeodesic.nonempty (Γ := Γ)
    obtain ⟨γ, hγ, _⟩ := P.exists_rep
    have hγ1 : γ ≠ 1 := (isPrimitiveElement_iff Γ γ).1 hγ |>.1
    have hne : z ≠ γ • z := fun h ↦ hγ1 (IsCancelSMul.eq_one_of_smul h.symm)
    have hpos : 0 < greenKernel s (dist z (γ • z)) := greenKernel_pos hs0 (dist_pos.2 hne)
    exact lt_of_lt_of_le hpos ((summable_greenKernel_orbit Γ hs z z).le_tsum γ
      (fun δ _ ↦ greenKernel_nonneg hs0))
  · have hpos : 0 < greenKernel s (dist z ((1 : Γ) • w)) := by
      simpa using greenKernel_pos hs0 (dist_pos.2 hzw)
    exact lt_of_lt_of_le hpos ((summable_greenKernel_orbit Γ hs z w).le_tsum 1
      (fun δ _ ↦ greenKernel_nonneg hs0))

/-- Existence of the discrete Laplacian spectral decomposition `AutomorphicSpectrum Γ` for every
cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`. -/
theorem exists_automorphicSpectrum (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    Nonempty (AutomorphicSpectrum Γ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hcomp := isCompactOperator_resolventOp Γ h2
  have hsym := isSymmetric_resolventOp Γ h2
  have hker := ker_resolventOp_eq_bot Γ
  obtain ⟨S, b, nu, hb_coe, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hcomp hsym hker
  have hR2_eq : ∀ i : S, resolventOp Γ h2 (b i) = nu i • b i := fun i ↦ by
    have h := (hev i).apply_eq_smul
    simpa [hb_coe] using h
  -- Step 1: Eigenvalues `nu i` are real and nonzero.
  have hnu_im : ∀ i : S, (nu i).im = 0 := by
    intro i
    have h1 : ⟪b i, resolventOp Γ h2 (b i)⟫_ℂ = ⟪resolventOp Γ h2 (b i), b i⟫_ℂ :=
      (inner_resolventOp_left Γ h2 (b i) (b i)).symm
    rw [hR2_eq i, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
    simp only [one_pow, mul_one, RCLike.ofReal_one, starRingEnd_apply] at h1
    have him := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  let μ : S → ℝ := fun i ↦ (nu i).re
  have hnu_eq : ∀ i : S, nu i = (μ i : ℂ) := fun i ↦
    Complex.ext rfl (by simp [μ, hnu_im i])
  have hμ_ne : ∀ i : S, μ i ≠ 0 := fun i h ↦
    hnu_ne i (by rw [hnu_eq i, h, Complex.ofReal_zero])
  let lam : S → ℝ := fun i ↦ (μ i)⁻¹ - 2
  -- Step 2: Simultaneous eigenbasis for all `resolventOp Γ hs` (`s > 1`).
  have hlam_add_ne : ∀ (i : S) {s : ℝ} (hs : 1 < s), lam i + s * (s - 1) ≠ 0 := by
    intro i s hs hzero
    have hid := congrArg (fun T ↦ T (b i)) (resolventOp_sub_resolventOp Γ hs h2)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hR2_eq i, map_smul, smul_smul, hnu_eq i] at hid
    have hcoeff : ((2 * (2 - 1) - s * (s - 1) : ℝ) : ℂ) * (μ i : ℂ) = 1 := by
      have hreal : (2 * (2 - 1) - s * (s - 1)) * μ i = 1 := by
        have hμ0 : μ i ≠ 0 := hμ_ne i
        dsimp only [lam] at hzero
        field_simp [hμ0] at hzero ⊢
        linarith
      exact_mod_cast hreal
    rw [hcoeff, one_smul] at hid
    have h0 : (μ i : ℂ) • b i = 0 := by
      have hsub := congrArg (fun v ↦ resolventOp Γ hs (b i) - v) hid
      simpa using hsub
    have hnorm := congrArg norm h0
    rw [norm_smul, b.orthonormal.1 i, mul_one, norm_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_eq_zero] at hnorm
    exact hμ_ne i hnorm
  have hRs_eq : ∀ (i : S) {s : ℝ} (hs : 1 < s),
      resolventOp Γ hs (b i) = (((lam i + s * (s - 1) : ℝ) : ℂ)⁻¹) • b i := by
    intro i s hs
    have hid := congrArg (fun T ↦ T (b i)) (resolventOp_sub_resolventOp Γ hs h2)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hR2_eq i, map_smul, smul_smul, hnu_eq i] at hid
    have hlin : (1 - ((2 * (2 - 1) - s * (s - 1) : ℝ) : ℂ) * (μ i : ℂ)) •
        resolventOp Γ hs (b i) = (μ i : ℂ) • b i := by
      rw [sub_smul, one_smul, ← hid]
      abel
    have hfac : (1 - ((2 * (2 - 1) - s * (s - 1) : ℝ) : ℂ) * (μ i : ℂ)) =
        (μ i : ℂ) * ((lam i + s * (s - 1) : ℝ) : ℂ) := by
      have hreal : 1 - (2 * (2 - 1) - s * (s - 1)) * μ i = μ i * (lam i + s * (s - 1)) := by
        have hμ0 : μ i ≠ 0 := hμ_ne i
        dsimp only [lam]
        field_simp [hμ0]
        ring
      exact_mod_cast hreal
    rw [hfac] at hlin
    have hstep :=
      congrArg (fun v ↦ ((μ i : ℂ) * ((lam i + s * (s - 1) : ℝ) : ℂ))⁻¹ • v) hlin
    have hμc : (μ i : ℂ) ≠ 0 := by exact_mod_cast hμ_ne i
    have hlc : ((lam i + s * (s - 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam_add_ne i hs
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hμc hlc), one_smul, smul_smul] at hstep
    rw [hstep]
    congr 1
    field_simp [hμc, hlc]
  -- Step 3: Nonnegativity `0 ≤ lam i`.
  have hlam_nn : ∀ i : S, 0 ≤ lam i := by
    intro i
    by_contra hlt
    push Not at hlt
    let t : ℝ := (1 + Real.sqrt (1 - 4 * lam i)) / 2
    have hsq : 1 < Real.sqrt (1 - 4 * lam i) :=
      Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < 1 - 4 * lam i)
    have ht : 1 < t := by dsimp only [t]; linarith
    have hzero : lam i + t * (t - 1) = 0 := by
      have hsq2 : Real.sqrt (1 - 4 * lam i) ^ 2 = 1 - 4 * lam i :=
        Real.sq_sqrt (by linarith)
      dsimp only [t]
      nlinarith
    exact hlam_add_ne i ht hzero
  -- Step 4: Hilbert–Schmidt square-summability and countability of `S`.
  have hsum_hs : Summable fun i : S ↦ ((lam i + 2)⁻¹) ^ 2 := by
    have hfin := hilbertSchmidtEnergy_resolventOp_ne_top Γ h2 b
    have hlt_top : ∑' i : S, ENNReal.ofReal (((lam i + 2)⁻¹) ^ 2) < ⊤ := by
      refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.2 hfin)
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      refine tsum_congr fun i ↦ ?_
      have hpos : 0 < lam i + 2 := by linarith [hlam_nn i]
      rw [hRs_eq i h2, show (2 : ℝ) * (2 - 1) = 2 by norm_num, ← ofReal_norm,
        norm_smul, b.orthonormal.1 i, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ENNReal.ofReal_pow (inv_nonneg.2 hpos.le)]
    exact summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) hlt_top.ne
  have hS_cnt : Countable S := by
    have hsupp : Function.support (fun i : S ↦ ((lam i + 2)⁻¹) ^ 2) = Set.univ := by
      ext i
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      have hpos : 0 < lam i + 2 := by linarith [hlam_nn i]
      exact pow_ne_zero 2 (inv_ne_zero hpos.ne')
    have hcnt := hsum_hs.countable_support
    rw [hsupp] at hcnt
    exact Set.countable_univ_iff.1 hcnt
  -- Step 5: Simplicity of the `lam = 0` eigenvalue (constant functions).
  have hc1_mem : MemLp (fun _ : ℍ ↦ (1 : ℂ)) 2 (dirichletMeasure Γ) :=
    memLp_const (1 : ℂ)
  let c₁ : Lp ℂ 2 (dirichletMeasure Γ) := hc1_mem.toLp (fun _ : ℍ ↦ (1 : ℂ))
  have hc1_ae : c₁ =ᵐ[dirichletMeasure Γ] fun _ ↦ (1 : ℂ) := hc1_mem.coeFn_toLp
  have hc1_ne : c₁ ≠ 0 := by
    intro h0
    have hae0 : c₁ =ᵐ[dirichletMeasure Γ] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℂ 2 (dirichletMeasure Γ)
    have h10 : ∀ᵐ _ : ℍ ∂(dirichletMeasure Γ), (1 : ℂ) = 0 := by
      filter_upwards [hc1_ae, hae0] with z hz1 hz0
      exact hz1.symm.trans hz0
    have hmeas0 : dirichletMeasure Γ Set.univ = 0 := by
      have hsub : Set.univ ⊆ {z : ℍ | ¬ ((1 : ℂ) = 0)} := fun _ _ h ↦ one_ne_zero h
      exact measure_mono_null hsub (ae_iff.1 h10)
    exact (dirichletMeasure_univ_pos Γ).ne' hmeas0
  have hR2_c1 : resolventOp Γ h2 c₁ = ((2 : ℝ)⁻¹ : ℂ) • c₁ := by
    apply Lp.ext_iff.2
    filter_upwards [resolventOp_ae_eq Γ h2 c₁, Lp.coeFn_smul (((2 : ℝ)⁻¹ : ℂ)) c₁, hc1_ae]
      with z hRz hsmul hc1z
    rw [hRz, hsmul, Pi.smul_apply, smul_eq_mul, hc1z, mul_one]
    rw [resolventFun_def]
    have hcongr : ∫ ζ, (automorphicKernel Γ 2 z ζ : ℂ) * c₁ ζ ∂(dirichletMeasure Γ) =
        ∫ ζ, (automorphicKernel Γ 2 z ζ : ℂ) ∂(dirichletMeasure Γ) := by
      refine integral_congr_ae ?_
      filter_upwards [hc1_ae] with ζ hζ
      rw [hζ, mul_one]
    rw [hcongr, integral_complex_ofReal, integral_automorphicKernel_eq Γ h2 z]
    norm_num
  have hex_zero : ∃ i₀ : S, lam i₀ = 0 := by
    have hne : ∃ i₀ : S, ⟪b i₀, c₁⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrep : b.repr c₁ = 0 := by
        ext i
        rw [b.repr_apply_apply]
        exact hall i
      exact hc1_ne (b.repr.injective (by simp [hrep]))
    obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨i₀, ?_⟩
    have h1 : ((2 : ℝ)⁻¹ : ℂ) * ⟪b i₀, c₁⟫_ℂ =
        (((lam i₀ + 2 : ℝ) : ℂ)⁻¹) * ⟪b i₀, c₁⟫_ℂ := by
      calc
        ((2 : ℝ)⁻¹ : ℂ) * ⟪b i₀, c₁⟫_ℂ = ⟪b i₀, ((2 : ℝ)⁻¹ : ℂ) • c₁⟫_ℂ :=
          (inner_smul_right _ _ _).symm
        _ = ⟪b i₀, resolventOp Γ h2 c₁⟫_ℂ := by rw [← hR2_c1]
        _ = ⟪resolventOp Γ h2 (b i₀), c₁⟫_ℂ := (inner_resolventOp_left Γ h2 (b i₀) c₁).symm
        _ = ⟪(((lam i₀ + 2 : ℝ) : ℂ)⁻¹) • b i₀, c₁⟫_ℂ := by
            rw [hRs_eq i₀ h2]; norm_num
        _ = starRingEnd ℂ (((lam i₀ + 2 : ℝ) : ℂ)⁻¹) * ⟪b i₀, c₁⟫_ℂ := inner_smul_left _ _ _
        _ = (((lam i₀ + 2 : ℝ) : ℂ)⁻¹) * ⟪b i₀, c₁⟫_ℂ := by
            rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    have hinv := mul_right_cancel₀ hi₀ h1
    have hreal : (2 : ℝ)⁻¹ = (lam i₀ + 2)⁻¹ := by
      have h2' := congrArg Complex.re hinv
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re] at h2'
      exact h2'
    have heq : lam i₀ + 2 = 2 := inv_injective hreal.symm
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_zero
  have hzero_const : ∀ i : S, lam i = 0 → ∃ α : ℂ, b i = α • c₁ := by
    intro i hli
    have hR2_i : resolventOp Γ h2 (b i) = ((2 : ℝ)⁻¹ : ℂ) • b i := by
      rw [hRs_eq i h2, hli]; norm_num
    let μF := dirichletMeasure Γ
    have hK_int : ∀ z, Integrable (fun w ↦ automorphicKernel Γ 2 z w) μF :=
      fun z ↦ integrable_automorphicKernel Γ h2 z
    have hK_nn : ∀ z w, 0 ≤ automorphicKernel Γ 2 z w :=
      fun z w ↦ automorphicKernel_nonneg Γ (by norm_num) z w
    have hbi_sq_int : Integrable (fun z ↦ ‖b i z‖ ^ 2) μF :=
      (Lp.memLp (b i)).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
        (.of_forall fun z ↦ by simp)
    have hterm1_meas : AEStronglyMeasurable
        (fun p : ℍ × ℍ ↦ automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2) (μF.prod μF) :=
      ((measurable_automorphicKernel Γ h2).mul
        ((((Lp.stronglyMeasurable (b i)).measurable.norm).pow_const 2).comp
          measurable_fst)).aestronglyMeasurable
    have hterm1 : Integrable (fun p : ℍ × ℍ ↦ automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2)
        (μF.prod μF) := by
      rw [integrable_prod_iff hterm1_meas]
      refine ⟨.of_forall fun z ↦ (hK_int z).mul_const (‖b i z‖ ^ 2), ?_⟩
      refine (hbi_sq_int.const_mul (2⁻¹ : ℝ)).congr (.of_forall fun z ↦ ?_)
      dsimp only [μF]
      rw [integral_congr_ae (.of_forall fun w ↦
        Real.norm_of_nonneg (mul_nonneg (hK_nn z w) (sq_nonneg _))),
        integral_mul_const, integral_automorphicKernel_eq Γ h2 z]
      norm_num
    have hterm2 : Integrable (fun p : ℍ × ℍ ↦ automorphicKernel Γ 2 p.1 p.2 * ‖b i p.2‖ ^ 2)
        (μF.prod μF) := by
      have hswap :=
        (Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).2 hterm1
      refine hswap.congr (.of_forall fun p ↦ ?_)
      simp only [Function.comp_apply, Prod.swap, automorphicKernel_symm Γ 2 p.2 p.1]
    have h12_int : Integrable
        (fun p : ℍ × ℍ ↦ automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2 +
          automorphicKernel Γ 2 p.1 p.2 * ‖b i p.2‖ ^ 2) (μF.prod μF) :=
      hterm1.add hterm2
    have hdiff_int : Integrable
        (fun p : ℍ × ℍ ↦ automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1 - b i p.2‖ ^ 2)
        (μF.prod μF) := by
      refine Integrable.mono' (h12_int.const_mul 2) ?_ ?_
      · exact ((measurable_automorphicKernel Γ h2).mul
          (((((Lp.stronglyMeasurable (b i)).measurable.comp measurable_fst).sub
            ((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd)).norm).pow_const 2)
            ).aestronglyMeasurable
      · refine .of_forall fun p ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn p.1 p.2) (sq_nonneg _))]
        have hpar : ‖b i p.1 - b i p.2‖ ^ 2 ≤ 2 * (‖b i p.1‖ ^ 2 + ‖b i p.2‖ ^ 2) := by
          have h1 : ‖b i p.1 - b i p.2‖ ≤ ‖b i p.1‖ + ‖b i p.2‖ := norm_sub_le _ _
          have hsq : ‖b i p.1 - b i p.2‖ ^ 2 ≤ (‖b i p.1‖ + ‖b i p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖b i p.1‖ - ‖b i p.2‖)]
        have h2' := mul_le_mul_of_nonneg_left hpar (hK_nn p.1 p.2)
        have h3 : automorphicKernel Γ 2 p.1 p.2 * (2 * (‖b i p.1‖ ^ 2 + ‖b i p.2‖ ^ 2)) =
            2 * (automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2 +
              automorphicKernel Γ 2 p.1 p.2 * ‖b i p.2‖ ^ 2) := by ring
        linarith
    have hdiff_zero : ∫ p : ℍ × ℍ,
        automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1 - b i p.2‖ ^ 2 ∂(μF.prod μF) = 0 := by
      have hexp : ∀ p : ℍ × ℍ,
          automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1 - b i p.2‖ ^ 2 =
            (automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2 +
              automorphicKernel Γ 2 p.1 p.2 * ‖b i p.2‖ ^ 2) -
            2 * (automorphicKernel Γ 2 p.1 p.2 *
              (starRingEnd ℂ (b i p.1) * b i p.2).re) := by
        intro p
        have hsq : ‖b i p.1 - b i p.2‖ ^ 2 =
            ‖b i p.1‖ ^ 2 + ‖b i p.2‖ ^ 2 - 2 * (starRingEnd ℂ (b i p.1) * b i p.2).re := by
          have hc : ‖b i p.1 - b i p.2‖ ^ 2 =
              ‖b i p.1‖ ^ 2 - 2 * (inner ℂ (b i p.1) (b i p.2)).re + ‖b i p.2‖ ^ 2 := by
            simpa [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) (b i p.1) (b i p.2)
          rw [hc, RCLike.inner_apply, mul_comm (b i p.2)]
          ring
        rw [hsq]; ring
      have hcross_int : Integrable
          (fun p : ℍ × ℍ ↦ automorphicKernel Γ 2 p.1 p.2 *
            (starRingEnd ℂ (b i p.1) * b i p.2).re) (μF.prod μF) := by
        refine Integrable.mono' h12_int ?_ ?_
        · exact ((measurable_automorphicKernel Γ h2).mul
            (Complex.continuous_re.measurable.comp
              ((Complex.continuous_conj.measurable.comp
                ((Lp.stronglyMeasurable (b i)).measurable.comp measurable_fst)).mul
                ((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd)))
              ).aestronglyMeasurable
        · refine .of_forall fun p ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p.1 p.2)]
          have hre : |(starRingEnd ℂ (b i p.1) * b i p.2).re| ≤
              ‖b i p.1‖ ^ 2 + ‖b i p.2‖ ^ 2 := by
            calc |(starRingEnd ℂ (b i p.1) * b i p.2).re|
                ≤ ‖starRingEnd ℂ (b i p.1) * b i p.2‖ := Complex.abs_re_le_norm _
              _ = ‖b i p.1‖ * ‖b i p.2‖ := by rw [norm_mul, Complex.norm_conj]
              _ ≤ ‖b i p.1‖ ^ 2 + ‖b i p.2‖ ^ 2 := by
                  nlinarith [sq_nonneg (‖b i p.1‖ - ‖b i p.2‖), norm_nonneg (b i p.1),
                    norm_nonneg (b i p.2)]
          have hle := mul_le_mul_of_nonneg_left hre (hK_nn p.1 p.2)
          have h3 : automorphicKernel Γ 2 p.1 p.2 * (‖b i p.1‖ ^ 2 + ‖b i p.2‖ ^ 2) =
              automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2 +
                automorphicKernel Γ 2 p.1 p.2 * ‖b i p.2‖ ^ 2 := by ring
          linarith
      simp_rw [hexp]
      rw [integral_sub h12_int (hcross_int.const_mul 2),
        integral_add hterm1 hterm2, integral_const_mul]
      have hnorm_bi : ∫ z, ‖b i z‖ ^ 2 ∂μF = 1 := by
        have h1 : ⟪b i, b i⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
        have h2' := congrArg Complex.reCLM h1
        rw [L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (b i) (b i))]
          at h2'
        have hcongr : ∫ z, Complex.reCLM (inner ℂ (b i z) (b i z)) ∂μF =
            ∫ z, ‖b i z‖ ^ 2 ∂μF := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          rw [inner_self_eq_norm_sq_to_K, Complex.reCLM_apply]
          change ((‖b i z‖ : ℂ) ^ 2).re = ‖b i z‖ ^ 2
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        dsimp only [μF] at hcongr
        rw [hcongr] at h2'
        simpa using h2'
      have hI1 : ∫ p : ℍ × ℍ, automorphicKernel Γ 2 p.1 p.2 * ‖b i p.1‖ ^ 2 ∂(μF.prod μF) =
          2⁻¹ := by
        rw [integral_prod _ hterm1]
        have hcongr : (fun z ↦ ∫ w, automorphicKernel Γ 2 z w * ‖b i z‖ ^ 2 ∂μF) =
            fun z ↦ 2⁻¹ * ‖b i z‖ ^ 2 := funext fun z ↦ by
          rw [integral_mul_const, integral_automorphicKernel_eq Γ h2 z]; norm_num
        rw [hcongr, integral_const_mul, hnorm_bi, mul_one]
      have hI2 : ∫ p : ℍ × ℍ, automorphicKernel Γ 2 p.1 p.2 * ‖b i p.2‖ ^ 2 ∂(μF.prod μF) =
          2⁻¹ := by
        rw [integral_prod_symm _ hterm2]
        have hcongr : (fun w ↦ ∫ z, automorphicKernel Γ 2 z w * ‖b i w‖ ^ 2 ∂μF) =
            fun w ↦ 2⁻¹ * ‖b i w‖ ^ 2 := funext fun w ↦ by
          simp_rw [automorphicKernel_symm Γ 2 _ w]
          rw [integral_mul_const, integral_automorphicKernel_eq Γ h2 w]; norm_num
        rw [hcongr, integral_const_mul, hnorm_bi, mul_one]
      have hI3 : ∫ p : ℍ × ℍ, automorphicKernel Γ 2 p.1 p.2 *
          (starRingEnd ℂ (b i p.1) * b i p.2).re ∂(μF.prod μF) = 2⁻¹ := by
        rw [integral_prod _ hcross_int]
        have hinner : Complex.reCLM ⟪b i, resolventOp Γ h2 (b i)⟫_ℂ = 2⁻¹ := by
          rw [hR2_i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
          simp
        rw [← hinner, L2.inner_def,
          ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (b i) (resolventOp Γ h2 (b i)))]
        refine integral_congr_ae ?_
        filter_upwards [resolventOp_ae_eq Γ h2 (b i)] with z hz
        rw [hz, Complex.reCLM_apply, RCLike.inner_apply, mul_comm (resolventFun Γ 2 (b i) z),
          resolventFun_def, ← integral_const_mul]
        have hcomm := Complex.reCLM.integral_comp_comm
          ((integrable_automorphicKernel_mul Γ h2 (b i) z).const_mul (starRingEnd ℂ (b i z)))
        rw [← Complex.reCLM_apply, ← hcomm]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        have hmul : starRingEnd ℂ (b i z) * ((automorphicKernel Γ 2 z w : ℂ) * b i w) =
            (automorphicKernel Γ 2 z w : ℂ) * (starRingEnd ℂ (b i z) * b i w) := by ring
        dsimp only
        rw [Complex.reCLM_apply, hmul, Complex.re_ofReal_mul]
      rw [hI1, hI2, hI3]
      ring
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun p : ℍ × ℍ ↦ mul_nonneg (hK_nn p.1 p.2) (sq_nonneg _)) hdiff_int).1 hdiff_zero
    have hae_eq : ∀ᵐ z ∂μF, ∀ᵐ w ∂μF, b i z = b i w := by
      have h1 := Measure.ae_ae_of_ae_prod hae_zero
      filter_upwards [h1] with z hz
      filter_upwards [hz] with w hw
      have hpos := automorphicKernel_pos_everywhere Γ h2 z w
      have hsq0 : ‖b i z - b i w‖ ^ 2 = 0 := (mul_eq_zero.1 hw).resolve_left hpos.ne'
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    have hne_ae : (ae μF).NeBot := by
      rw [ae_neBot]
      intro h0
      have h1 : μF Set.univ = 0 := by rw [h0]; rfl
      exact (dirichletMeasure_univ_pos Γ).ne' h1
    obtain ⟨z₀, hz₀⟩ := hae_eq.exists
    refine ⟨b i z₀, Lp.ext_iff.2 ?_⟩
    filter_upwards [hz₀, Lp.coeFn_smul (b i z₀) c₁, hc1_ae] with w hw hsmul hc1w
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hc1w, mul_one, ← hw]
  have hlam_pos_of_ne : ∀ {i : S}, i ≠ i₀ → 0 < lam i := by
    intro i hne
    refine lt_of_le_of_ne (hlam_nn i) (fun h0 ↦ ?_)
    obtain ⟨α, hα⟩ := hzero_const i h0.symm
    obtain ⟨β, hβ⟩ := hzero_const i₀ hi₀
    have hα0 : α ≠ 0 := fun h ↦ by
      have := congrArg norm hα
      rw [h, zero_smul, norm_zero, b.orthonormal.1 i] at this
      exact one_ne_zero this
    have hβ0 : β ≠ 0 := fun h ↦ by
      have := congrArg norm hβ
      rw [h, zero_smul, norm_zero, b.orthonormal.1 i₀] at this
      exact one_ne_zero this
    have horth : ⟪b i, b i₀⟫_ℂ = 0 := b.orthonormal.2 hne
    rw [hα, hβ, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at horth
    have hc1_norm : (‖c₁‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.2 hc1_ne)
    have hprod_ne : starRingEnd ℂ α * (β * (‖c₁‖ : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (star_ne_zero.2 hα0) (mul_ne_zero hβ0 hc1_norm)
    exact hprod_ne (by simpa [mul_assoc] using horth)
  -- Step 6: Positive spectral gap and `∑_{i ≠ i₀} λ_i⁻² < ∞`.
  have hex_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ i : S, i ≠ i₀ → δ ≤ lam i := by
    have htend : Tendsto (fun i : S ↦ ((lam i + 2)⁻¹) ^ 2) cofinite (𝓝 0) :=
      hsum_hs.tendsto_cofinite_zero
    have hev_lt : ∀ᶠ i : S in cofinite, ((lam i + 2)⁻¹) ^ 2 < ((1 + 2 : ℝ)⁻¹) ^ 2 :=
      (tendsto_order.1 htend).2 _ (by positivity)
    have hfin : Set.Finite {i : S | i ≠ i₀ ∧ lam i ≤ 1} := by
      refine Set.Finite.subset (Filter.mem_cofinite.1 hev_lt) fun i hi ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      have hpos : 0 < lam i + 2 := by linarith [hlam_nn i]
      have hle : (1 + 2 : ℝ)⁻¹ ≤ (lam i + 2)⁻¹ :=
        inv_anti₀ hpos (by linarith [hi.2])
      exact pow_le_pow_left₀ (by positivity) hle 2
    let F_set : Finset S := hfin.toFinset
    let δ : ℝ := F_set.fold min 1 lam
    have hδ_pos : 0 < δ := by
      have hfold : ∀ (T : Finset S), (∀ j ∈ T, 0 < lam j) → 0 < T.fold min 1 lam := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _; simp
        | cons a s ha ih =>
          intro hpos
          rw [Finset.fold_cons]
          exact lt_min (hpos a (Finset.mem_cons_self a s))
            (ih fun j hj ↦ hpos j (Finset.mem_cons_of_mem hj))
      exact hfold F_set fun j hj ↦ hlam_pos_of_ne (hfin.mem_toFinset.1 hj).1
    have hδ_le_one : δ ≤ 1 := by
      have hfold : ∀ (T : Finset S), T.fold min 1 lam ≤ 1 := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.fold_cons]
          exact min_le_of_right_le ih
      exact hfold F_set
    have hδ_le_mem : ∀ j ∈ F_set, δ ≤ lam j := by
      have hfold : ∀ (T : Finset S) (j : S), j ∈ T → T.fold min 1 lam ≤ lam j := by
        intro T
        induction T using Finset.cons_induction with
        | empty => intro _ hj; simp at hj
        | cons a s ha ih =>
          intro j hj
          rw [Finset.fold_cons]
          rcases Finset.mem_cons.1 hj with rfl | hjs
          · exact min_le_left _ _
          · exact min_le_of_right_le (ih j hjs)
      exact hfold F_set
    refine ⟨δ, hδ_pos, fun i hne ↦ ?_⟩
    by_cases h1 : lam i ≤ 1
    · exact hδ_le_mem i (hfin.mem_toFinset.2 ⟨hne, h1⟩)
    · linarith
  have hsum_inv_ne : Summable fun i : {i : S // i ≠ i₀} ↦ (lam i)⁻¹ ^ 2 := by
    obtain ⟨δ, hδ, hgap⟩ := hex_gap
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      ((hsum_hs.comp_injective Subtype.val_injective).mul_left ((1 + 2 / δ) ^ 2))
    have hli : δ ≤ lam i.val := hgap i.val i.property
    have hli_pos : 0 < lam i.val := lt_of_lt_of_le hδ hli
    have hle : (lam i.val)⁻¹ ≤ (1 + 2 / δ) * (lam i.val + 2)⁻¹ := by
      have h1 : lam i.val + 2 ≤ (1 + 2 / δ) * lam i.val := by
        have h2' : 2 ≤ (2 / δ) * lam i.val := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          linarith
        linarith
      rw [inv_le_iff_one_le_mul₀ hli_pos, mul_assoc, mul_comm ((lam i.val + 2)⁻¹), ← mul_assoc]
      rw [← div_eq_mul_inv, one_le_div (by linarith)]
      exact h1
    calc
      (lam i.val)⁻¹ ^ 2 ≤ ((1 + 2 / δ) * (lam i.val + 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hli_pos.le) hle 2
      _ = (1 + 2 / δ) ^ 2 * ((lam i.val + 2)⁻¹) ^ 2 := mul_pow _ _ 2
  -- Step 7: Parseval resolvent trace identity for `1 < s < a`.
  have htrace : ∀ {s a : ℝ} (hs : 1 < s) (ha : 1 < a) (hsa : s < a),
      Summable (fun i : S ↦ (lam i + s * (s - 1))⁻¹ - (lam i + a * (a - 1))⁻¹) ∧
      ∑' i : S, ((lam i + s * (s - 1))⁻¹ - (lam i + a * (a - 1))⁻¹) =
        ∑' δ : Γ, ∫ z, greenDiff s a (dist z (δ • z)) ∂(dirichletMeasure Γ) := by
    intro s a hs ha hsa
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have ha0 : 0 < a := lt_trans zero_lt_one ha
    have hs1 : 0 < s * (s - 1) := by nlinarith
    have ha1 : 0 < a * (a - 1) := by nlinarith
    have hden : 0 < a * (a - 1) - s * (s - 1) := by nlinarith
    have hden_ne : a * (a - 1) - s * (s - 1) ≠ 0 := hden.ne'
    let μF := dirichletMeasure Γ
    have hterm_ae : ∀ i : S, ∀ᵐ z ∂μF,
        ⟪automorphicKernelSlice Γ hs z, b i⟫_ℂ * ⟪b i, automorphicKernelSlice Γ ha z⟫_ℂ =
          ((((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      filter_upwards [resolventOp_ae_eq Γ hs (b i), resolventOp_ae_eq Γ ha (b i),
        Lp.coeFn_smul (((lam i + s * (s - 1) : ℝ) : ℂ)⁻¹) (b i),
        Lp.coeFn_smul (((lam i + a * (a - 1) : ℝ) : ℂ)⁻¹) (b i)]
        with z hRs hRa hsm_s hsm_a
      rw [inner_automorphicKernelSlice Γ hs z (b i),
        ← inner_conj_symm (b i) (automorphicKernelSlice Γ ha z),
        inner_automorphicKernelSlice Γ ha z (b i),
        ← hRs, ← hRa, hRs_eq i hs, hRs_eq i ha, hsm_s, hsm_a,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [map_mul, ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.conj_ofReal,
        show (((lam i + s * (s - 1))⁻¹ : ℝ) : ℂ) * b i z *
          ((((lam i + a * (a - 1))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (b i z)) =
          (((lam i + s * (s - 1))⁻¹ : ℝ) : ℂ) * (((lam i + a * (a - 1))⁻¹ : ℝ) : ℂ) *
            (b i z * starRingEnd ℂ (b i z)) by ring,
        Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_inv]
    have hparseval_ae : ∀ᵐ z ∂μF,
        ∑' i : S, ENNReal.ofReal
            (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2) =
          ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z) ∂μF := by
      have hall : ∀ᵐ z ∂μF, ∀ i : S,
          ⟪automorphicKernelSlice Γ hs z, b i⟫_ℂ * ⟪b i, automorphicKernelSlice Γ ha z⟫_ℂ =
            ((((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2 : ℝ) : ℂ) :=
        ae_all_iff.2 hterm_ae
      filter_upwards [hall] with z hz
      set x := automorphicKernelSlice Γ hs z
      set y := automorphicKernelSlice Γ ha z
      have hsum := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x y)
      have hre_term : ∀ i : S,
          Complex.reCLM (⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ) =
            ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2 := fun i ↦ by
        rw [hz i, Complex.reCLM_apply, Complex.ofReal_re]
      have hre_tot : Complex.reCLM ⟪x, y⟫_ℂ =
          ∫ ζ, automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z ∂μF := by
        rw [Complex.reCLM_apply, L2.inner_def]
        have hxy_ae : ∀ᵐ ζ ∂μF,
            inner ℂ (x ζ) (y ζ) =
              ((automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z : ℝ) : ℂ) := by
          filter_upwards [automorphicKernelSlice_ae_eq Γ hs z,
            automorphicKernelSlice_ae_eq Γ ha z] with ζ hζs hζa
          rw [hζs, hζa, RCLike.inner_apply, Complex.conj_ofReal,
            automorphicKernel_symm Γ a z ζ, ← Complex.ofReal_mul, mul_comm]
        rw [integral_congr_ae hxy_ae, integral_complex_ofReal, Complex.ofReal_re]
      have hsum_real : HasSum
          (fun i : S ↦ ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2)
          (∫ ζ, automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z ∂μF) := by
        simpa only [hre_term, hre_tot] using hsum
      have hnn_term : ∀ i : S,
          0 ≤ ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2 := fun i ↦
        mul_nonneg (inv_nonneg.2 (mul_nonneg (by linarith [hlam_nn i]) (by linarith [hlam_nn i])))
          (sq_nonneg _)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsum_real.summable, hsum_real.tsum_eq]
      have hint_prod : Integrable
          (fun ζ ↦ automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z) μF := by
        have h1 := memLp_automorphicKernel_right Γ hs z
        have h2' := memLp_automorphicKernel_right Γ ha z
        have hmul := h1.integrable_mul h2'
        refine Integrable.mono' hmul.norm
          (((measurable_automorphicKernel_right Γ hs z).mul
            (measurable_automorphicKernel_left Γ ha z)).aestronglyMeasurable)
          (.of_forall fun ζ ↦ ?_)
        dsimp only [Pi.mul_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (automorphicKernel_nonneg Γ hs0 _ _)
          (automorphicKernel_nonneg Γ ha0 _ _)), norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (automorphicKernel_nonneg Γ hs0 _ _),
          Real.norm_of_nonneg (automorphicKernel_nonneg Γ ha0 _ _),
          automorphicKernel_symm Γ a z ζ]
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod
        (.of_forall fun ζ ↦ mul_nonneg (automorphicKernel_nonneg Γ hs0 _ _)
          (automorphicKernel_nonneg Γ ha0 _ _))]
    have hcont_gd : ∀ δ : Γ, Continuous fun z : ℍ ↦ greenDiff s a (dist z (δ • z)) := fun δ ↦
      (continuousOn_greenDiff hs0 ha0).comp_continuous
        (continuous_id.dist (continuous_const_smul δ)) fun _ ↦ dist_nonneg
    have hlint_eq : ∑' i : S,
          ENNReal.ofReal (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹) =
        ∑' δ : Γ, ∫⁻ z, ENNReal.ofReal
          (greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1))) ∂μF := by
      have hLHS : ∫⁻ z, ∑' i : S, ENNReal.ofReal
            (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2) ∂μF =
          ∑' i : S, ENNReal.ofReal (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹) := by
        have hm_term : ∀ i : S, Measurable fun z : ℍ ↦
            ENNReal.ofReal (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ * ‖b i z‖ ^ 2) :=
          fun i ↦ (measurable_const.mul
            (((Lp.stronglyMeasurable (b i)).measurable.norm).pow_const 2)).ennreal_ofReal
        rw [lintegral_tsum (fun i ↦ (hm_term i).aemeasurable)]
        refine tsum_congr fun i ↦ ?_
        have hc_nn : 0 ≤ ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ :=
          inv_nonneg.2 (mul_nonneg (by linarith [hlam_nn i]) (by linarith [hlam_nn i]))
        simp_rw [ENNReal.ofReal_mul hc_nn]
        rw [lintegral_const_mul _
          ((((Lp.stronglyMeasurable (b i)).measurable.norm).pow_const 2).ennreal_ofReal)]
        have hbi_norm : ∫⁻ z, ENNReal.ofReal (‖b i z‖ ^ 2) ∂μF = 1 := by
          have h1 : ‖b i‖ₑ ^ 2 = ∫⁻ z, ‖b i z‖ₑ ^ 2 ∂μF := by
            rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
          rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one, one_pow] at h1
          rw [h1]
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [hbi_norm, mul_one]
      have hRHS : ∫⁻ z, ∫⁻ ζ,
            ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z) ∂μF ∂μF =
          ∑' δ : Γ, ∫⁻ z, ENNReal.ofReal
            (greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1))) ∂μF := by
        dsimp only [μF]
        simp_rw [lintegral_automorphicKernel_mul_automorphicKernel Γ hs ha hsa _ _]
        rw [lintegral_tsum
          (fun δ ↦ (((hcont_gd δ).measurable.div_const _).ennreal_ofReal).aemeasurable)]
      rw [← hLHS, lintegral_congr_ae hparseval_ae, hRHS]
    have hlt_top : ∫⁻ z, ∫⁻ ζ,
        ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z) ∂μF ∂μF < ⊤ := by
      have hle : ∫⁻ z, ∫⁻ ζ,
            ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z) ∂μF ∂μF ≤
          (∫⁻ z, ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ s z ζ ^ 2) ∂μF ∂μF) +
          (∫⁻ z, ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ a z ζ ^ 2) ∂μF ∂μF) := by
        have hmeas_s : Measurable fun z ↦
            ∫⁻ ζ, ENNReal.ofReal (automorphicKernel Γ s z ζ ^ 2) ∂μF :=
          ((measurable_automorphicKernel Γ hs).pow_const 2).ennreal_ofReal.lintegral_prod_right'
        rw [← lintegral_add_left hmeas_s]
        refine lintegral_mono fun z ↦ ?_
        rw [← lintegral_add_left
          (((measurable_automorphicKernel_right Γ hs z).pow_const 2).ennreal_ofReal)]
        refine lintegral_mono fun ζ ↦ ?_
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), automorphicKernel_symm Γ a ζ z]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (automorphicKernel Γ s z ζ - automorphicKernel Γ a z ζ),
          automorphicKernel_nonneg Γ hs0 z ζ, automorphicKernel_nonneg Γ ha0 z ζ]
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.2
        ⟨lintegral_lintegral_automorphicKernel_sq_lt_top Γ hs,
         lintegral_lintegral_automorphicKernel_sq_lt_top Γ ha⟩)
    have hLHS_lt : ∑' i : S,
        ENNReal.ofReal (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹) < ⊤ := by
      have hEq : ∑' i : S,
            ENNReal.ofReal (((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹) =
          ∫⁻ z, ∫⁻ ζ,
            ENNReal.ofReal (automorphicKernel Γ s z ζ * automorphicKernel Γ a ζ z) ∂μF ∂μF := by
        rw [hlint_eq]
        dsimp only [μF]
        simp_rw [lintegral_automorphicKernel_mul_automorphicKernel Γ hs ha hsa _ _]
        rw [lintegral_tsum
          (fun δ ↦ (((hcont_gd δ).measurable.div_const _).ennreal_ofReal).aemeasurable)]
      rwa [hEq]
    have hsum_prod : Summable fun i : S ↦
        ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ :=
      summable_of_tsum_ofReal_ne_top
        (fun i ↦ inv_nonneg.2 (mul_nonneg (by linarith [hlam_nn i]) (by linarith [hlam_nn i])))
        hLHS_lt.ne
    have hdiff_id : ∀ i : S,
        (lam i + s * (s - 1))⁻¹ - (lam i + a * (a - 1))⁻¹ =
          (a * (a - 1) - s * (s - 1)) *
            ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ := fun i ↦ by
      have h1 : lam i + s * (s - 1) ≠ 0 := by linarith [hlam_nn i]
      have h2' : lam i + a * (a - 1) ≠ 0 := by linarith [hlam_nn i]
      field_simp [h1, h2']
      ring
    have hsum_diff : Summable fun i : S ↦
        (lam i + s * (s - 1))⁻¹ - (lam i + a * (a - 1))⁻¹ := by
      simpa only [hdiff_id] using hsum_prod.mul_left (a * (a - 1) - s * (s - 1))
    have hgd_pos : ∀ {ρ : ℝ}, 0 < ρ → 0 ≤ greenDiff s a ρ := by
      intro ρ hρ
      rw [greenDiff_of_ne_zero hρ.ne']
      have h1 := greenKernel_le_exp_mul_greenKernel hs0 hsa.le hρ
      have hexp : Real.exp (-(a - s) * ρ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2' := mul_le_mul_of_nonneg_right hexp (greenKernel_nonneg hs0 (ρ := ρ))
      linarith
    have hgd_nn : ∀ (δ : Γ) (z : ℍ), 0 ≤ greenDiff s a (dist z (δ • z)) := by
      intro δ z
      by_cases h0 : dist z (δ • z) = 0
      · rw [h0]
        have ht : Tendsto (greenDiff s a) (𝓝[>] (0 : ℝ)) (𝓝 (greenDiff s a 0)) :=
          ((continuousOn_greenDiff hs0 ha0).continuousWithinAt (Set.mem_Ici.2 le_rfl)).mono
            Set.Ioi_subset_Ici_self
        exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ρ hρ ↦ hgd_pos hρ)
      · exact hgd_pos (lt_of_le_of_ne dist_nonneg (Ne.symm h0))
    have hRHS_lt : ∑' δ : Γ, ∫⁻ z, ENNReal.ofReal
        (greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1))) ∂μF < ⊤ := by
      rwa [← hlint_eq]
    have hint_δ : ∀ δ : Γ,
        Integrable (fun z : ℍ ↦ greenDiff s a (dist z (δ • z)) /
          (a * (a - 1) - s * (s - 1))) μF := by
      intro δ
      have hlt_δ : ∫⁻ z, ENNReal.ofReal
          (greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1))) ∂μF < ⊤ :=
        lt_of_le_of_lt
          (le_tsum (fun γ : Γ ↦ ∫⁻ z, ENNReal.ofReal
            (greenDiff s a (dist z (γ • z)) / (a * (a - 1) - s * (s - 1))) ∂μF) δ)
          hRHS_lt
      refine ⟨((hcont_gd δ).div_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine lt_of_eq_of_lt ?_ hlt_δ
      refine lintegral_congr fun z ↦ ?_
      exact Real.eNorm_eq_ofReal (div_nonneg (hgd_nn δ z) hden.le)
    have hRHS_ofReal : ∑' δ : Γ, ∫⁻ z, ENNReal.ofReal
          (greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1))) ∂μF =
        ∑' δ : Γ, ENNReal.ofReal
          (∫ z, greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1)) ∂μF) := by
      refine tsum_congr fun δ ↦ ?_
      exact (ofReal_integral_eq_lintegral_ofReal (hint_δ δ)
        (.of_forall fun z ↦ div_nonneg (hgd_nn δ z) hden.le)).symm
    have hsum_δ : Summable fun δ : Γ ↦
        ∫ z, greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1)) ∂μF := by
      refine summable_of_tsum_ofReal_ne_top
        (fun δ ↦ integral_nonneg fun z ↦ div_nonneg (hgd_nn δ z) hden.le) ?_
      rw [← hRHS_ofReal]
      exact hRHS_lt.ne
    have hreal_eq : ∑' i : S, ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ =
        ∑' δ : Γ, ∫ z, greenDiff s a (dist z (δ • z)) / (a * (a - 1) - s * (s - 1)) ∂μF := by
      rw [hRHS_ofReal] at hlint_eq
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ inv_nonneg.2 (mul_nonneg (by linarith [hlam_nn i]) (by linarith [hlam_nn i])))
          hsum_prod,
        ← ENNReal.ofReal_tsum_of_nonneg
          (fun δ ↦ integral_nonneg fun z ↦ div_nonneg (hgd_nn δ z) hden.le) hsum_δ] at hlint_eq
      exact (ENNReal.ofReal_eq_ofReal_iff
        (tsum_nonneg fun i ↦ inv_nonneg.2 (mul_nonneg (by linarith [hlam_nn i])
          (by linarith [hlam_nn i])))
        (tsum_nonneg fun δ ↦ integral_nonneg fun z ↦ div_nonneg (hgd_nn δ z) hden.le)).1 hlint_eq
    refine ⟨hsum_diff, ?_⟩
    calc
      ∑' i : S, ((lam i + s * (s - 1))⁻¹ - (lam i + a * (a - 1))⁻¹)
          = (a * (a - 1) - s * (s - 1)) *
              ∑' i : S, ((lam i + s * (s - 1)) * (lam i + a * (a - 1)))⁻¹ := by
            simp_rw [hdiff_id, tsum_mul_left]
      _ = (a * (a - 1) - s * (s - 1)) *
            ∑' δ : Γ, ∫ z, greenDiff s a (dist z (δ • z)) /
              (a * (a - 1) - s * (s - 1)) ∂μF := by
            rw [hreal_eq]
      _ = ∑' δ : Γ, (a * (a - 1) - s * (s - 1)) *
            ((∫ z, greenDiff s a (dist z (δ • z)) ∂μF) / (a * (a - 1) - s * (s - 1))) := by
            rw [← tsum_mul_left]
            refine tsum_congr fun δ ↦ by rw [integral_div]
      _ = ∑' δ : Γ, ∫ z, greenDiff s a (dist z (δ • z)) ∂μF := by
            refine tsum_congr fun δ ↦ mul_div_cancel₀ _ hden_ne
  exact ⟨{
    Index := S
    countable := hS_cnt
    eigenvalue := lam
    eigenvalue_nonneg := hlam_nn
    zeroIdx := i₀
    eigenvalue_zeroIdx := hi₀
    eigenvalue_pos_of_ne := hlam_pos_of_ne
    exists_spectral_gap := hex_gap
    summable_inv_add_two_sq := hsum_hs
    summable_inv_sq_ne := hsum_inv_ne
    summable_resolvent_diff := fun hs ha hsa ↦ (htrace hs ha hsa).1
    tsum_resolvent_diff_eq := fun hs ha hsa ↦ (htrace hs ha hsa).2
  }⟩

end PaperLib.NumberTheory.SelbergZeta
