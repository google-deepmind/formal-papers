module

public import PaperLib.InformationTheory.QuantumChannel.BkmMetric
public import PaperLib.InformationTheory.QuantumChannel.HockeyStickIntegral

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hockey–Stick Integral Representation and Quantum Data Processing Inequalities

General positive semidefinite extension of Frenkel's Hockey–Stick integral representation of Umegaki
quantum relative entropy, joint convexity of quantum relative entropy, the Lindblad–Uhlmann quantum
data processing inequality, and the Lesniewski–Ruskai data processing inequality for the
Bogoliubov–Kubo–Mori (BKM) metric. All declarations are proved under standard Lean axioms.

## Main declarations

- **Hockey–Stick integral & joint convexity (`Matrix`)**:
  `Matrix.PosSemidef.relativeEntropy_eq_lintegral_hockeyStick`,
  `Matrix.IsDensityMatrix.relativeEntropy_eq_lintegral_hockeyStick`,
  `Matrix.PosSemidef.integrableOn_hockeyStick`,
  `Matrix.PosSemidef.relativeEntropy_eq_integral_hockeyStick`,
  `Matrix.PosSemidef.relativeEntropy_convexComb_le`,
  `Matrix.IsDensityMatrix.relativeEntropy_convexComb_le`,
  `Matrix.PosSemidef.toReal_relativeEntropy_convexComb_le`.
- **Quantum data processing & witnesses (`InformationTheory.QuantumChannel`)**:
  `InformationTheory.QuantumChannel.relativeEntropy_map_le`,
  `InformationTheory.QuantumChannel.relativeEntropy_map_le_of_isDensityMatrix`,
  `InformationTheory.QuantumChannel.bkmMetric_map_le`,
  `InformationTheory.QuantumChannel.relativeEntropy_replacer_fin_two_lt`,
  `InformationTheory.QuantumChannel.bkmMetric_replacer_fin_two_lt`.

## References

* Paula Belzig, Li Gao, Graeme Smith, Peixue Wu, *Reverse-Type Data Processing Inequality*,
  arXiv:2411.19890 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

private lemma IsHermitian.spectral_conj {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.IsHermitian) :
    let U : Matrix k k ℂ := ↑hM.eigenvectorUnitary; let e : k → ℝ := hM.eigenvalues
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ M = U * diagonal (fun i ↦ (e i : ℂ)) * Uᴴ ∧
      Uᴴ * M * U = diagonal (fun i ↦ (e i : ℂ)) := by
  intro U e
  have h1 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have h3 : M = U * diagonal (fun i ↦ (e i : ℂ)) * Uᴴ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM.spectral_theorem
  refine ⟨h1, h2, h3, ?_⟩
  calc Uᴴ * M * U = (Uᴴ * U) * diagonal (fun i ↦ (e i : ℂ)) * (Uᴴ * U) := by
        conv_lhs => enter [1, 2]; rw [h3]
        simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (e i : ℂ)) := by rw [h1, Matrix.one_mul, Matrix.mul_one]


private lemma re_trace_cfc_mul_eq_sum {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℂ} (hB : B.IsHermitian) (X : Matrix k k ℂ) (f : ℝ → ℝ) :
    RCLike.re (cfc f B * X).trace = ∑ i : k, f (hB.eigenvalues i) *
      RCLike.re (((↑hB.eigenvectorUnitary : Matrix k k ℂ)ᴴ * X *
        (↑hB.eigenvectorUnitary : Matrix k k ℂ)) i i) := by
  set U : Matrix k k ℂ := ↑hB.eigenvectorUnitary; rw [hB.cfc_eq f, IsHermitian.cfc]
  have hcyc : (((Unitary.conjStarAlgAut ℂ (Matrix k k ℂ)) hB.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues))) * X).trace =
        (diagonal (fun i ↦ (f (hB.eigenvalues i) : ℂ)) * (Uᴴ * X * U)).trace := by
    dsimp only [U]; simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Function.comp_def, Matrix.mul_assoc]; rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]; rfl
  rw [hcyc, Matrix.trace]
  simp only [RCLike.re_eq_complex_re, Complex.re_sum, diag_apply, diagonal_mul,
    Complex.re_ofReal_mul]


/-! ### Hockey–Stick Integral Representation and Joint Convexity of Quantum Relative Entropy -/

/-- **Frenkel's Hockey–Stick Integral Representation of Quantum Relative Entropy**:
for any positive semidefinite matrices `ρ, σ : Matrix m m ℂ` with equal trace, Umegaki quantum
relative entropy equals the improper Lebesgue integral of the weighted Hockey–Stick divergences
over `(1, ∞)`. -/
theorem PosSemidef.relativeEntropy_eq_lintegral_hockeyStick
    {m : Type*} [Fintype m] [DecidableEq m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace) :
    relativeEntropy ρ σ =
      ENNReal.toEReal (∫⁻ s in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2)) := by
  by_cases hne : Nonempty m
  · have : Nonempty m := hne
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let A : ℕ → Matrix m m ℂ := fun n ↦ ρ + δ n • 1
    let B : ℕ → Matrix m m ℂ := fun n ↦ σ + δ n • 1
    have hδ_pos (n : ℕ) : 0 < δ n := by positivity
    have hδ_anti : Antitone δ := fun n₁ n₂ hn ↦ inv_anti₀ (by positivity) (by gcongr)
    have hδ_tend : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hAn (n : ℕ) : (A n).PosDef := by
      rw [show A n = δ n • 1 + ρ from add_comm _ _]
      exact (PosDef.one.smul (hδ_pos n)).add_posSemidef hρ
    have hBn (n : ℕ) : (B n).PosDef := by
      rw [show B n = δ n • 1 + σ from add_comm _ _]
      exact (PosDef.one.smul (hδ_pos n)).add_posSemidef hσ
    have htrn (n : ℕ) : (A n).trace = (B n).trace := by simp [A, B, htr]
    let F : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
      ENNReal.ofReal (hockeyStick s (A n) (B n) / s + hockeyStick s (B n) (A n) / s ^ 2)
    let F₀ : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2)
    have hF_meas (n : ℕ) : AEMeasurable (F n) (volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hc : ContinuousOn (fun s ↦
          hockeyStick s (A n) (B n) / s + hockeyStick s (B n) (A n) / s ^ 2) (Set.Ioi 1) :=
        (((continuous_hockeyStick (hAn n).1 (hBn n).1).continuousOn.div (continuousOn_id' _)
          fun s hs ↦ by linarith [hs.out]).add
          ((continuous_hockeyStick (hBn n).1 (hAn n).1).continuousOn.div (continuousOn_pow 2)
            fun s hs ↦ pow_ne_zero 2 (by linarith [hs.out])))
      exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Ioi
    have hhs_mono {X Y : Matrix m m ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
        {s : ℝ} (hs : 1 < s) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
        hockeyStick s (X + δ n₁ • 1) (Y + δ n₁ • 1) ≤
          hockeyStick s (X + δ n₂ • 1) (Y + δ n₂ • 1) := by
      have hH₁ : ((X + δ n₁ • 1) - s • (Y + δ n₁ • 1)).IsHermitian :=
        (hX.add (isHermitian_one.smul (IsSelfAdjoint.all _))).sub
          ((hY.add (isHermitian_one.smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all s))
      have hH₂ : ((X + δ n₂ • 1) - s • (Y + δ n₂ • 1)).IsHermitian :=
        (hX.add (isHermitian_one.smul (IsSelfAdjoint.all _))).sub
          ((hY.add (isHermitian_one.smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all s))
      rw [Matrix.hockeyStick_def, Matrix.hockeyStick_def]
      refine hH₁.re_trace_posPart_le_of_le hH₂ (Matrix.le_iff.mpr ?_)
      have heq : ((X + δ n₂ • 1) - s • (Y + δ n₂ • 1)) -
          ((X + δ n₁ • 1) - s • (Y + δ n₁ • 1)) = ((s - 1) * (δ n₁ - δ n₂)) • 1 := by
        simp only [smul_add, smul_smul]; module
      rw [heq]
      exact PosSemidef.one.smul (mul_nonneg (by linarith) (sub_nonneg.mpr (hδ_anti hn)))
    have hF_mono_pt {s : ℝ} (hs : s ∈ Set.Ioi (1 : ℝ)) : Monotone fun n ↦ F n s :=
      fun n₁ n₂ hn ↦ ENNReal.ofReal_le_ofReal <| add_le_add
        (div_le_div_of_nonneg_right (hhs_mono hρ.1 hσ.1 hs hn) (by linarith [hs.out]))
        (div_le_div_of_nonneg_right (hhs_mono hσ.1 hρ.1 hs hn) (by positivity))
    have hF_mono : ∀ᵐ s ∂(volume.restrict (Set.Ioi (1 : ℝ))), Monotone fun n ↦ F n s :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hs ↦ hF_mono_pt hs)
    have hhs_shift_cont {X Y : Matrix m m ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (s : ℝ) :
        Continuous fun x : ℝ ↦ hockeyStick s (X + x • 1) (Y + x • 1) := by
      have hc : Continuous fun x : ℝ ↦
          (X + x • (1 : Matrix m m ℂ)) - s • (Y + x • (1 : Matrix m m ℂ)) := by fun_prop
      have hH (x : ℝ) : ((X + x • 1) - s • (Y + x • 1)).IsHermitian :=
        (hX.add (isHermitian_one.smul (IsSelfAdjoint.all x))).sub
          ((hY.add (isHermitian_one.smul (IsSelfAdjoint.all x))).smul (IsSelfAdjoint.all s))
      simpa only [hockeyStick_def, posPart_def, Function.comp_def, traceLinearMap_apply] using
        RCLike.continuous_re.comp <| (traceLinearMap m ℂ ℂ).continuous_of_finiteDimensional.comp <|
          (TauCeti.continuousOn_matrix_cfc (continuous_id'.max continuous_const)).comp_continuous
            hc hH
    have hF_sup : ∀ᵐ s ∂(volume.restrict (Set.Ioi (1 : ℝ))), (⨆ n, F n s) = F₀ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hc : Continuous fun x : ℝ ↦ ENNReal.ofReal
          (hockeyStick s (ρ + x • 1) (σ + x • 1) / s +
            hockeyStick s (σ + x • 1) (ρ + x • 1) / s ^ 2) :=
        ENNReal.continuous_ofReal.comp <|
          ((hhs_shift_cont hρ.1 hσ.1 s).div_const s).add
            ((hhs_shift_cont hσ.1 hρ.1 s).div_const (s ^ 2))
      have htend : Tendsto (fun n ↦ F n s) atTop (𝓝 (F₀ s)) := by
        simpa [F, F₀, A, B, Function.comp_def] using (hc.tendsto 0).comp hδ_tend
      exact tendsto_nhds_unique (tendsto_atTop_iSup (hF_mono_pt hs)) htend
    let φ : ℕ → ℝ := fun n ↦ RCLike.re (A n * (cfc Real.log (A n) - cfc Real.log (B n))).trace
    have hI_eq : ∫⁻ s in Set.Ioi (1 : ℝ), F₀ s = ⨆ n, ENNReal.ofReal (φ n) := by
      rw [← lintegral_congr_ae hF_sup, lintegral_iSup' hF_meas hF_mono]
      exact iSup_congr fun n ↦ (hAn n).lintegral_hockeyStick_eq (hBn n)
        (htrn n)
    have hφ_mono : Monotone fun n ↦ ENNReal.ofReal (φ n) := fun n₁ n₂ hn ↦ by
      dsimp only
      rw [← (hAn n₁).lintegral_hockeyStick_eq (hBn n₁) (htrn n₁),
        ← (hAn n₂).lintegral_hockeyStick_eq (hBn n₂) (htrn n₂)]
      exact lintegral_mono_ae (hF_mono.mono fun _ hs ↦ hs hn)
    obtain ⟨hUU1, hUU2, -, hσ_diag⟩ := hσ.1.spectral_conj
    set U : Matrix m m ℂ := ↑hσ.1.eigenvectorUnitary
    set b : m → ℝ := hσ.1.eigenvalues
    set R₀ : Matrix m m ℂ := Uᴴ * ρ * U
    have hR₀ : R₀.PosSemidef := hρ.conjTranspose_mul_mul_same U
    let p : m → ℝ := fun i ↦ RCLike.re (R₀ i i)
    have hR₀_quad (i : m) : star (Pi.single i (1 : ℂ)) ⬝ᵥ (R₀ *ᵥ Pi.single i 1) = R₀ i i := by
      simp [mulVec, dotProduct, Pi.single_apply]
    have hp_nn (i : m) : 0 ≤ p i := by
      have h := (RCLike.le_iff_re_im.mp (hR₀.dotProduct_mulVec_nonneg (Pi.single i 1))).1
      rwa [hR₀_quad] at h
    have hp_zero_iff (i : m) : p i = 0 ↔ R₀ *ᵥ Pi.single i 1 = 0 := by
      have him : Complex.im (R₀ i i) = 0 := by
        simpa [hR₀_quad] using hR₀.1.im_star_dotProduct_mulVec_self (Pi.single i 1)
      rw [← hR₀.dotProduct_mulVec_zero_iff, hR₀_quad, Complex.ext_iff]
      simp [p, him]
    have hker_iff : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ↔
        ∀ i : m, b i = 0 → p i = 0 := by
      constructor
      · intro hker i hbi
        let v : m → ℂ := U *ᵥ Pi.single i 1
        have hvσ : σ *ᵥ v = 0 := by
          have h1 : Uᴴ *ᵥ (σ *ᵥ v) = 0 := by
            change Uᴴ *ᵥ (σ *ᵥ (U *ᵥ Pi.single i 1)) = 0
            rw [mulVec_mulVec, mulVec_mulVec, hσ_diag]
            ext j; by_cases hji : j = i <;> simp [mulVec_diagonal, hji, hbi]
          calc σ *ᵥ v = (U * Uᴴ) *ᵥ (σ *ᵥ v) := by rw [hUU2, one_mulVec]
            _ = U *ᵥ (Uᴴ *ᵥ (σ *ᵥ v)) := (mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h1, mulVec_zero]
        have hvρ : ρ *ᵥ v = 0 := hker hvσ
        exact (hp_zero_iff i).mpr (by
          simp only [R₀, v, mulVec_mulVec, Matrix.mul_assoc] at hvρ ⊢
          rw [← mulVec_mulVec, hvρ, mulVec_zero])
      · intro hp0 v hv
        have hv0 : σ *ᵥ v = 0 := hv
        set w : m → ℂ := Uᴴ *ᵥ v
        have hUw : U *ᵥ w = v := by rw [mulVec_mulVec, hUU2, one_mulVec]
        have hdw : diagonal (fun j ↦ (b j : ℂ)) *ᵥ w = 0 := by
          rw [← hσ_diag, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hUw, hv0, mulVec_zero]
        have hR₀w : R₀ *ᵥ w = 0 := by
          ext j; rw [mulVec, dotProduct, Pi.zero_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hbw : (b i : ℂ) * w i = 0 := by simpa [mulVec_diagonal] using congrFun hdw i
          rcases mul_eq_zero.mp hbw with hbi | hwi
          · have hr0 : (R₀ *ᵥ Pi.single i 1) j = 0 :=
              congrFun ((hp_zero_iff i).mp (hp0 i (Complex.ofReal_eq_zero.mp hbi))) j
            rw [show R₀ j i = (R₀ *ᵥ Pi.single i 1) j by simp [mulVec], hr0, zero_mul]
          · rw [hwi, mul_zero]
        change ρ *ᵥ v = 0
        rw [← hUw, mulVec_mulVec]
        have hUR : ρ * U = U * R₀ := by
          simp only [R₀, ← Matrix.mul_assoc, hUU2, Matrix.one_mul]
        rw [hUR, ← mulVec_mulVec, hR₀w, mulVec_zero]
    have hφ_eq (n : ℕ) : φ n = -RCLike.re (cfc Real.negMulLog (A n)).trace -
        ∑ i : m, (p i + δ n) * Real.log (b i + δ n) := by
      have hvn := (hAn n).1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
      rw [vonNeumannEntropy_def] at hvn
      have hBn_cfc : cfc Real.log (B n) = cfc (fun t : ℝ ↦ Real.log (t + δ n)) σ := by
        have hlin : B n = cfc (fun t : ℝ ↦ t + δ n) σ := by
          rw [cfc_add σ (fun t : ℝ ↦ t) (fun _ ↦ δ n) (by fun_prop) (by fun_prop),
            cfc_id' ℝ σ hσ.1.isSelfAdjoint, cfc_const (δ n) σ hσ.1.isSelfAdjoint,
            Algebra.algebraMap_eq_smul_one]
        rw [hlin, ← cfc_comp' Real.log (fun t : ℝ ↦ t + δ n) σ
          ((σ.finite_real_spectrum.image _).continuousOn _) (by fun_prop) hσ.1.isSelfAdjoint]
      have htrB : RCLike.re (A n * cfc Real.log (B n)).trace =
          ∑ i : m, (p i + δ n) * Real.log (b i + δ n) := by
        rw [hBn_cfc, Matrix.trace_mul_comm (A n), re_trace_cfc_mul_eq_sum hσ.1 (A n)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag_i : (Uᴴ * A n * U) i i = R₀ i i + δ n := by
          change (Uᴴ * (ρ + δ n • 1) * U) i i = R₀ i i + δ n
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hUU1]
          simp [R₀, Complex.real_smul]
        rw [hdiag_i]; simp only [p, b, RCLike.re_eq_complex_re, Complex.add_re, Complex.ofReal_re]
        ring
      simp only [φ, Matrix.mul_sub, trace_sub, map_sub]; linarith
    have hneg_tend : Tendsto (fun n : ℕ ↦ -RCLike.re (cfc Real.negMulLog (A n)).trace) atTop
        (𝓝 (-RCLike.re (cfc Real.negMulLog ρ).trace)) := by
      have hAc : Continuous fun x : ℝ ↦ ρ + x • 1 :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hAH (x : ℝ) : (ρ + x • 1).IsHermitian :=
        hρ.1.add (isHermitian_one.smul (IsSelfAdjoint.all x))
      have hc : Continuous fun x : ℝ ↦ -RCLike.re (cfc Real.negMulLog (ρ + x • 1)).trace := by
        simpa only [Function.comp_def, traceLinearMap_apply] using
          continuous_neg.comp <| RCLike.continuous_re.comp <|
            (traceLinearMap m ℂ ℂ).continuous_of_finiteDimensional.comp <|
              (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog).comp_continuous hAc hAH
      simpa [A, Function.comp_def] using (hc.tendsto 0).comp hδ_tend
    by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
    · have hterm_tend (i : m) :
          Tendsto (fun n : ℕ ↦ (p i + δ n) * Real.log (b i + δ n)) atTop
            (𝓝 (p i * Real.log (b i))) := by
        by_cases hbi : b i = 0
        · have hpi : p i = 0 := hker_iff.mp hker i hbi
          have hc := (Real.continuous_negMulLog.tendsto 0).comp hδ_tend
          simpa [hbi, hpi, Real.negMulLog, neg_mul, Function.comp_def] using hc.neg
        · have hp_t : Tendsto (fun n : ℕ ↦ p i + δ n) atTop (𝓝 (p i)) := by
            simpa using (tendsto_const_nhds (x := p i)).add hδ_tend
          have hb_t : Tendsto (fun n : ℕ ↦ b i + δ n) atTop (𝓝 (b i)) := by
            simpa using (tendsto_const_nhds (x := b i)).add hδ_tend
          have hlog_t : Tendsto (fun n : ℕ ↦ Real.log (b i + δ n)) atTop (𝓝 (Real.log (b i))) := by
            simpa [Function.comp_def] using (Real.continuousAt_log hbi).tendsto.comp hb_t
          exact hp_t.mul hlog_t
      let φ₀ : ℝ := RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace
      have hφ₀_eq : φ₀ = -RCLike.re (cfc Real.negMulLog ρ).trace -
          ∑ i : m, p i * Real.log (b i) := by
        have hvn := hρ.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
        rw [vonNeumannEntropy_def] at hvn
        have htrσ : RCLike.re (ρ * cfc Real.log σ).trace = ∑ i : m, p i * Real.log (b i) := by
          rw [Matrix.trace_mul_comm ρ, re_trace_cfc_mul_eq_sum hσ.1 ρ Real.log]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        simp only [φ₀, Matrix.mul_sub, trace_sub, map_sub]; linarith
      have hφ_tend : Tendsto φ atTop (𝓝 φ₀) := by
        refine Tendsto.congr (fun n ↦ (hφ_eq n).symm) ?_
        rw [hφ₀_eq]
        exact hneg_tend.sub (tendsto_finsetSum _ fun i _ ↦ hterm_tend i)
      have hsup_eq : (⨆ n, ENNReal.ofReal (φ n)) = ENNReal.ofReal φ₀ :=
        tendsto_nhds_unique (tendsto_atTop_iSup hφ_mono)
          ((ENNReal.continuous_ofReal.tendsto φ₀).comp hφ_tend)
      have hφ₀_nn : 0 ≤ φ₀ := by
        have h0 := hρ.relativeEntropy_nonneg hσ htr
        rw [relativeEntropy_of_ker_le hker, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
        exact h0
      rw [relativeEntropy_of_ker_le hker]
      change (φ₀ : EReal) = ENNReal.toEReal (∫⁻ s in Set.Ioi (1 : ℝ), F₀ s)
      rw [hI_eq, hsup_eq, EReal.coe_ennreal_ofReal, max_eq_left hφ₀_nn]
    · have hex : ∃ i₀ : m, b i₀ = 0 ∧ p i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hker (hker_iff.mpr hall)
      obtain ⟨i₀, hbi₀, hpi₀_ne⟩ := hex
      have hpi₀_pos : 0 < p i₀ := lt_of_le_of_ne (hp_nn i₀) hpi₀_ne.symm
      set S0 : Finset m := Finset.univ.filter fun i ↦ b i = 0
      set S1 : Finset m := Finset.univ.filter fun i ↦ ¬b i = 0
      have hfin_tend : Tendsto (fun n : ℕ ↦ -RCLike.re (cfc Real.negMulLog (A n)).trace -
          ∑ i ∈ S1, (p i + δ n) * Real.log (b i + δ n)) atTop
          (𝓝 (-RCLike.re (cfc Real.negMulLog ρ).trace -
            ∑ i ∈ S1, p i * Real.log (b i))) := by
        refine hneg_tend.sub (tendsto_finsetSum S1 fun i hi ↦ ?_)
        have hp_t : Tendsto (fun n : ℕ ↦ p i + δ n) atTop (𝓝 (p i)) := by
          simpa using (tendsto_const_nhds (x := p i)).add hδ_tend
        have hb_t : Tendsto (fun n : ℕ ↦ b i + δ n) atTop (𝓝 (b i)) := by
          simpa using (tendsto_const_nhds (x := b i)).add hδ_tend
        have hlog_t : Tendsto (fun n : ℕ ↦ Real.log (b i + δ n)) atTop (𝓝 (Real.log (b i))) := by
          simpa [Function.comp_def] using
            (Real.continuousAt_log (Finset.mem_filter.mp hi).2).tendsto.comp hb_t
        exact hp_t.mul hlog_t
      have hdiv_tend : Tendsto (fun n : ℕ ↦ p i₀ * Real.log ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hpi₀_pos <| Real.tendsto_log_atTop.comp <|
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have hφ_atTop : Tendsto φ atTop atTop := by
        refine tendsto_atTop_mono (fun n ↦ ?_) (hfin_tend.add_atTop hdiv_tend)
        rw [hφ_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ b i = 0)]
        change (-RCLike.re (cfc Real.negMulLog (A n)).trace -
            ∑ i ∈ S1, (p i + δ n) * Real.log (b i + δ n)) + p i₀ * Real.log ((n : ℝ) + 1) ≤
          -RCLike.re (cfc Real.negMulLog (A n)).trace -
            (∑ i ∈ S0, (p i + δ n) * Real.log (b i + δ n) +
              ∑ i ∈ S1, (p i + δ n) * Real.log (b i + δ n))
        have hS0_sum : p i₀ * Real.log ((n : ℝ) + 1) ≤
            -(∑ i ∈ S0, (p i + δ n) * Real.log (b i + δ n)) := by
          rw [← Finset.sum_neg_distrib]
          have hrew_i : ∀ i ∈ S0, -((p i + δ n) * Real.log (b i + δ n)) =
              (p i + δ n) * Real.log ((n : ℝ) + 1) := fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2, zero_add]
            simp only [δ, Real.log_inv]; ring
          rw [Finset.sum_congr rfl hrew_i]
          have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
          have hle1 : p i₀ * Real.log ((n : ℝ) + 1) ≤ (p i₀ + δ n) * Real.log ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith [hδ_pos n]) hlog_nn
          exact hle1.trans <| Finset.single_le_sum
            (fun i _ ↦ mul_nonneg (add_nonneg (hp_nn i) (hδ_pos n).le) hlog_nn)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hbi₀⟩)
        linarith
      have hsup_top : (⨆ n, ENNReal.ofReal (φ n)) = ⊤ := by
        rw [eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
        obtain ⟨n, hn⟩ := (hφ_atTop.eventually (Filter.eventually_ge_atTop (x.toReal + 1))).exists
        have hlt : x < ENNReal.ofReal (φ n) := by
          rw [← ENNReal.ofReal_toReal hx.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff
            (by linarith [ENNReal.toReal_nonneg (a := x)])).mpr (by linarith)
        exact hlt.trans_le (le_iSup (fun k ↦ ENNReal.ofReal (φ k)) n)
      rw [relativeEntropy_of_not_ker_le hker]
      change (⊤ : EReal) = ENNReal.toEReal (∫⁻ s in Set.Ioi (1 : ℝ), F₀ s)
      rw [hI_eq, hsup_top, EReal.coe_ennreal_top]
  · rw [not_nonempty_iff] at hne; have : IsEmpty m := hne
    have hρ0 : ρ = 0 := Subsingleton.elim _ _
    have hσ0 : σ = 0 := Subsingleton.elim _ _
    subst hρ0; subst hσ0
    simp [relativeEntropy_self, hockeyStick_def]

/-- Hockey–Stick integral representation of Umegaki quantum relative entropy for density
matrices. -/
theorem IsDensityMatrix.relativeEntropy_eq_lintegral_hockeyStick
    {m : Type*} [Fintype m] [DecidableEq m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    relativeEntropy ρ σ =
      ENNReal.toEReal (∫⁻ s in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2)) :=
  hρ.posSemidef.relativeEntropy_eq_lintegral_hockeyStick hσ.posSemidef
    (hρ.trace.trans hσ.trace.symm)

/-- When `ker σ ≤ ker ρ` and `ρ.trace = σ.trace`, the Frenkel Hockey–Stick integrand is Bochner
integrable on `(1, ∞)`. -/
theorem PosSemidef.integrableOn_hockeyStick
    {m : Type*} [Fintype m] [DecidableEq m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    IntegrableOn (fun s : ℝ ↦ hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2)
      (Set.Ioi (1 : ℝ)) volume := by
  let f : ℝ → ℝ := fun s ↦ hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2
  have hc : ContinuousOn f (Set.Ioi 1) :=
    (((continuous_hockeyStick hρ.1 hσ.1).continuousOn.div (continuousOn_id' _) fun s hs ↦
      by linarith [hs.out]).add
      ((continuous_hockeyStick hσ.1 hρ.1).continuousOn.div (continuousOn_pow 2) fun s hs ↦
        pow_ne_zero 2 (by linarith [hs.out])))
  have hmeas : AEMeasurable (fun s ↦ ENNReal.ofReal (f s)) (volume.restrict (Set.Ioi 1)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Ioi
  have hne_top : ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (f s) ≠ ⊤ := by
    intro htop
    have hrel := hρ.relativeEntropy_eq_lintegral_hockeyStick hσ htr
    rw [relativeEntropy_of_ker_le hker, htop, EReal.coe_ennreal_top] at hrel
    exact EReal.coe_ne_top _ hrel
  refine (integrable_toReal_of_lintegral_ne_top hmeas hne_top).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact ENNReal.toReal_ofReal <| add_nonneg
    (div_nonneg (hockeyStick_nonneg s ρ σ) (by linarith [hs.out]))
    (div_nonneg (hockeyStick_nonneg s σ ρ) (by positivity))

/-- Real Bochner integral form of Frenkel's Hockey–Stick representation when `ker σ ≤ ker ρ`. -/
theorem PosSemidef.relativeEntropy_eq_integral_hockeyStick
    {m : Type*} [Fintype m] [DecidableEq m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    (relativeEntropy ρ σ).toReal =
      ∫ s in Set.Ioi (1 : ℝ), (hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2) := by
  let f : ℝ → ℝ := fun s ↦ hockeyStick s ρ σ / s + hockeyStick s σ ρ / s ^ 2
  have hf_nn : ∀ s ∈ Set.Ioi (1 : ℝ), 0 ≤ f s := fun s hs ↦
    add_nonneg (div_nonneg (hockeyStick_nonneg s ρ σ) (by linarith [hs.out]))
      (div_nonneg (hockeyStick_nonneg s σ ρ) (by positivity))
  have hint := hρ.integrableOn_hockeyStick hσ htr hker
  rw [hρ.relativeEntropy_eq_lintegral_hockeyStick hσ htr,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_nn)),
    EReal.toReal_coe_ennreal,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hf_nn)]

private lemma hockeyStick_convexComb_le {m : Type*} [Fintype m] [DecidableEq m]
    (s : ℝ) {A₁ A₂ B₁ B₂ : Matrix m m ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hockeyStick s ((1 - t) • A₁ + t • A₂) ((1 - t) • B₁ + t • B₂) ≤
      (1 - t) * hockeyStick s A₁ B₁ + t * hockeyStick s A₂ B₂ := by
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hX₁ : (A₁ - s • B₁).IsHermitian := hA₁.sub (hB₁.smul (IsSelfAdjoint.all s))
  have hX₂ : (A₂ - s • B₂).IsHermitian := hA₂.sub (hB₂.smul (IsSelfAdjoint.all s))
  have hsplit : ((1 - t) • A₁ + t • A₂) - s • ((1 - t) • B₁ + t • B₂) =
      (1 - t) • (A₁ - s • B₁) + t • (A₂ - s • B₂) := by
    simp only [smul_add, smul_sub, smul_smul, mul_comm s]; abel
  rw [hockeyStick_def, hsplit]
  have hle := (hX₁.smul (IsSelfAdjoint.all (1 - t))).re_trace_posPart_add_le
    (hX₂.smul (IsSelfAdjoint.all t))
  rw [posPart_smul_of_nonneg ht1', posPart_smul_of_nonneg ht0, trace_smul, trace_smul,
    Complex.real_smul, Complex.real_smul] at hle
  simp only [hockeyStick_def, RCLike.re_eq_complex_re, Complex.re_ofReal_mul] at hle ⊢
  exact hle

/-- **Joint Convexity of Quantum Relative Entropy** on positive semidefinite matrices of matching
traces, valid unconditionally in `EReal` (including when either summand is `⊤` or `t ∈ {0, 1}`). -/
theorem PosSemidef.relativeEntropy_convexComb_le
    {m : Type*} [Fintype m] [DecidableEq m] {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (htr₁ : ρ₁.trace = σ₁.trace) (htr₂ : ρ₂.trace = σ₂.trace)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    relativeEntropy ((1 - t) • ρ₁ + t • ρ₂) ((1 - t) • σ₁ + t • σ₂) ≤
      ENNReal.toEReal (ENNReal.ofReal (1 - t)) * relativeEntropy ρ₁ σ₁ +
        ENNReal.toEReal (ENNReal.ofReal t) * relativeEntropy ρ₂ σ₂ := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hρm : ((1 - t) • ρ₁ + t • ρ₂).PosSemidef := (hρ₁.smul ht1).add (hρ₂.smul ht0)
  have hσm : ((1 - t) • σ₁ + t • σ₂).PosSemidef := (hσ₁.smul ht1).add (hσ₂.smul ht0)
  have htrm : ((1 - t) • ρ₁ + t • ρ₂).trace = ((1 - t) • σ₁ + t • σ₂).trace := by
    simp [htr₁, htr₂]
  rw [hρm.relativeEntropy_eq_lintegral_hockeyStick hσm htrm,
    hρ₁.relativeEntropy_eq_lintegral_hockeyStick hσ₁ htr₁,
    hρ₂.relativeEntropy_eq_lintegral_hockeyStick hσ₂ htr₂,
    ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  let f₁ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (hockeyStick s ρ₁ σ₁ / s + hockeyStick s σ₁ ρ₁ / s ^ 2)
  let f₂ : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (hockeyStick s ρ₂ σ₂ / s + hockeyStick s σ₂ ρ₂ / s ^ 2)
  have hm₁ : AEMeasurable f₁ (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (((continuous_hockeyStick hρ₁.1 hσ₁.1).continuousOn.div (continuousOn_id' _)
        fun s hs ↦ by linarith [hs.out]).add
        ((continuous_hockeyStick hσ₁.1 hρ₁.1).continuousOn.div (continuousOn_pow 2)
          fun s hs ↦ pow_ne_zero 2 (by linarith [hs.out])))).aemeasurable measurableSet_Ioi
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (hm₁.const_mul _)]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s hs ↦ ?_)
  have hs_pos : 0 < s := by linarith [hs.out]
  have hc1 := hockeyStick_convexComb_le s hρ₁.1 hρ₂.1 hσ₁.1 hσ₂.1 ht0 ht.2
  have hc2 := hockeyStick_convexComb_le s hσ₁.1 hσ₂.1 hρ₁.1 hρ₂.1 ht0 ht.2
  have hnn1 : 0 ≤ hockeyStick s ρ₁ σ₁ / s + hockeyStick s σ₁ ρ₁ / s ^ 2 :=
    add_nonneg (div_nonneg (hockeyStick_nonneg s ρ₁ σ₁) hs_pos.le)
      (div_nonneg (hockeyStick_nonneg s σ₁ ρ₁) (by positivity))
  have hnn2 : 0 ≤ hockeyStick s ρ₂ σ₂ / s + hockeyStick s σ₂ ρ₂ / s ^ 2 :=
    add_nonneg (div_nonneg (hockeyStick_nonneg s ρ₂ σ₂) hs_pos.le)
      (div_nonneg (hockeyStick_nonneg s σ₂ ρ₂) (by positivity))
  dsimp only [f₁, f₂]
  rw [← ENNReal.ofReal_mul ht1, ← ENNReal.ofReal_mul ht0,
    ← ENNReal.ofReal_add (mul_nonneg ht1 hnn1) (mul_nonneg ht0 hnn2)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd1 := div_le_div_of_nonneg_right hc1 hs_pos.le
  have hd2 := div_le_div_of_nonneg_right hc2 (sq_nonneg s)
  linarith [ (show ((1 - t) * hockeyStick s ρ₁ σ₁ + t * hockeyStick s ρ₂ σ₂) / s +
      ((1 - t) * hockeyStick s σ₁ ρ₁ + t * hockeyStick s σ₂ ρ₂) / s ^ 2 =
      (1 - t) * (hockeyStick s ρ₁ σ₁ / s + hockeyStick s σ₁ ρ₁ / s ^ 2) +
        t * (hockeyStick s ρ₂ σ₂ / s + hockeyStick s σ₂ ρ₂ / s ^ 2) by ring) ]

/-- Joint convexity of Umegaki quantum relative entropy for density matrices. -/
theorem IsDensityMatrix.relativeEntropy_convexComb_le
    {m : Type*} [Fintype m] [DecidableEq m] {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m ℂ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix)
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₂ : σ₂.IsDensityMatrix)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    relativeEntropy ((1 - t) • ρ₁ + t • ρ₂) ((1 - t) • σ₁ + t • σ₂) ≤
      ENNReal.toEReal (ENNReal.ofReal (1 - t)) * relativeEntropy ρ₁ σ₁ +
        ENNReal.toEReal (ENNReal.ofReal t) * relativeEntropy ρ₂ σ₂ :=
  hρ₁.posSemidef.relativeEntropy_convexComb_le hρ₂.posSemidef hσ₁.posSemidef hσ₂.posSemidef
    (hρ₁.trace.trans hσ₁.trace.symm) (hρ₂.trace.trans hσ₂.trace.symm) ht

/-- Finite real-valued joint convexity of Umegaki quantum relative entropy when `ker σ₁ ≤ ker ρ₁`
and `ker σ₂ ≤ ker ρ₂`. -/
theorem PosSemidef.toReal_relativeEntropy_convexComb_le
    {m : Type*} [Fintype m] [DecidableEq m] {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (htr₁ : ρ₁.trace = σ₁.trace) (htr₂ : ρ₂.trace = σ₂.trace)
    (hker₁ : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin)
    (hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (relativeEntropy ((1 - t) • ρ₁ + t • ρ₂) ((1 - t) • σ₁ + t • σ₂)).toReal ≤
      (1 - t) * (relativeEntropy ρ₁ σ₁).toReal + t * (relativeEntropy ρ₂ σ₂).toReal := by
  have hle := hρ₁.relativeEntropy_convexComb_le hρ₂ hσ₁ hσ₂ htr₁ htr₂ ht
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [relativeEntropy_of_ker_le hker₁, relativeEntropy_of_ker_le hker₂] at hle ⊢
  rw [EReal.coe_ennreal_ofReal, max_eq_left ht1, EReal.coe_ennreal_ofReal, max_eq_left ht.1,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hle
  rw [EReal.toReal_coe, EReal.toReal_coe]
  have hnn : (0 : EReal) ≤ relativeEntropy ((1 - t) • ρ₁ + t • ρ₂) ((1 - t) • σ₁ + t • σ₂) :=
    ((hρ₁.smul ht1).add (hρ₂.smul ht.1)).relativeEntropy_nonneg
      ((hσ₁.smul ht1).add (hσ₂.smul ht.1)) (by simp [htr₁, htr₂])
  have hne_bot : relativeEntropy ((1 - t) • ρ₁ + t • ρ₂) ((1 - t) • σ₁ + t • σ₂) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)
  simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hle hne_bot (EReal.coe_ne_top _)

end Matrix

namespace InformationTheory

namespace QuantumChannel

/-! ### Lindblad–Uhlmann and Lesniewski–Ruskai Quantum Data Processing Inequalities -/

/-- **Lindblad–Uhlmann Quantum Data Processing Inequality**: every quantum channel `N` contracts
Umegaki quantum relative entropy on positive semidefinite matrices of equal trace. -/
theorem relativeEntropy_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace) :
    Matrix.relativeEntropy (N ρ) (N σ) ≤ Matrix.relativeEntropy ρ σ := by
  rw [(N.map_posSemidef hρ).relativeEntropy_eq_lintegral_hockeyStick (N.map_posSemidef hσ)
      (by rw [N.map_trace, N.map_trace, htr]),
    hρ.relativeEntropy_eq_lintegral_hockeyStick hσ htr, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s hs ↦
    ENNReal.ofReal_le_ofReal ?_)
  have hs_pos : 0 < s := by linarith [hs.out]
  exact add_le_add (div_le_div_of_nonneg_right (Matrix.hockeyStick_map_le N s hρ.1 hσ.1) hs_pos.le)
    (div_le_div_of_nonneg_right (Matrix.hockeyStick_map_le N s hσ.1 hρ.1) (sq_nonneg s))

/-- Specialization of the Lindblad–Uhlmann quantum data processing inequality to density
matrices. -/
theorem relativeEntropy_map_le_of_isDensityMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Matrix.relativeEntropy (N ρ) (N σ) ≤ Matrix.relativeEntropy ρ σ :=
  N.relativeEntropy_map_le hρ.posSemidef hσ.posSemidef (hρ.trace.trans hσ.trace.symm)

private lemma inv_add_pos_smul_eq_cfc {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k k ℂ} (hP : P.PosSemidef) {r : ℝ} (hr : 0 < r) :
    (P + r • 1)⁻¹ = cfc (fun t : ℝ ↦ (max t (r / 2))⁻¹) (P + r • 1) ∧
      (P + r • 1)⁻¹ * (P + r • 1) = 1 := by
  set M : Matrix k k ℂ := P + r • 1
  have hM : M.PosDef := by
    rw [show M = r • 1 + P from add_comm _ _]
    exact (Matrix.PosDef.one.smul hr).add_posSemidef hP
  have hmul : cfc (fun t : ℝ ↦ (max t (r / 2))⁻¹) M * M = 1 := by
    conv_lhs => enter [2]; rw [← cfc_id' ℝ M hM.1.isSelfAdjoint]
    rw [← cfc_mul (fun t : ℝ ↦ (max t (r / 2))⁻¹) (fun t : ℝ ↦ t) M
      (M.finite_real_spectrum.continuousOn _) (by fun_prop)]
    have hcongr : cfc (fun t : ℝ ↦ (max t (r / 2))⁻¹ * t) M = cfc (fun _ : ℝ ↦ (1 : ℝ)) M := by
      refine cfc_congr fun t ht ↦ ?_
      rw [hM.1.spectrum_real_eq_range_eigenvalues] at ht; obtain ⟨i, rfl⟩ := ht
      set v : k → ℂ := (hM.1.eigenvectorBasis i).ofLp
      have hv_norm : star v ⬝ᵥ v = 1 := by
        have h1 := orthonormal_iff_ite.mp hM.1.eigenvectorBasis.orthonormal i i
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        simpa [v] using h1
      have hv_eig : M *ᵥ v = (hM.1.eigenvalues i : ℂ) • v := by
        simpa [v, Complex.real_smul] using hM.1.mulVec_eigenvectorBasis i
      have hPv : P = M + -(r • 1) := by simp [M]
      have h1 := (RCLike.le_iff_re_im.mp (hP.dotProduct_mulVec_nonneg v)).1
      rw [hPv, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig,
        dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul, hv_norm] at h1
      simp only [Complex.real_smul, smul_eq_mul, mul_one, RCLike.re_eq_complex_re, Complex.zero_re,
        Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h1
      have hri : r ≤ hM.1.eigenvalues i := by linarith
      have hi_pos : 0 < hM.1.eigenvalues i := by linarith
      rw [max_eq_left (by linarith : r / 2 ≤ hM.1.eigenvalues i), inv_mul_cancel₀ hi_pos.ne']
    rw [hcongr, cfc_const 1 M hM.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
  have hinv : M⁻¹ = cfc (fun t : ℝ ↦ (max t (r / 2))⁻¹) M := Matrix.inv_eq_left_inv hmul
  exact ⟨hinv, hinv ▸ hmul⟩

private lemma bkmMetric_one_kronecker_diag {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosSemidef) (Y : Matrix k k ℂ) :
    Matrix.bkmMetric ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)
      (Matrix.diagonal ![(1 : ℂ), -1] ⊗ₖ Y) = 2 * Matrix.bkmMetric A Y := by
  set I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  set Z₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  have hZ₂H : Z₂ᴴ = Z₂ := by ext a b; fin_cases a <;> fin_cases b <;> simp [Z₂, Matrix.diagonal]
  have hZ₂_sq : Z₂ * I₂ * Z₂ * I₂ = I₂ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Z₂, I₂, Matrix.diagonal, Matrix.mul_apply]
  have htrI₂ : I₂.trace = 2 := by simp [I₂, Matrix.trace]
  have hint_eq (r : ℝ) (hr : 0 < r) :
      Matrix.bkmIntegrand (I₂ ⊗ₖ A) (Z₂ ⊗ₖ Y) r = 2 * Matrix.bkmIntegrand A Y r := by
    set P : Matrix k k ℂ := A + r • 1
    have hshift : I₂ ⊗ₖ A + r • (1 : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) = I₂ ⊗ₖ P := by
      ext ⟨a, i⟩ ⟨b, j⟩
      by_cases hab : a = b <;> by_cases hij : i = j <;>
        simp [I₂, P, hab, hij, mul_add, Complex.real_smul]
    have hP_inv : P⁻¹ * P = 1 := (inv_add_pos_smul_eq_cfc hA hr).2
    have hk_inv : (I₂ ⊗ₖ P)⁻¹ = I₂ ⊗ₖ P⁻¹ := Matrix.inv_eq_left_inv <| by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hP_inv, Matrix.one_kronecker_one]
    have hprod : (Z₂ ⊗ₖ Y)ᴴ * (I₂ ⊗ₖ P)⁻¹ * (Z₂ ⊗ₖ Y) * (I₂ ⊗ₖ P)⁻¹ =
        I₂ ⊗ₖ (Yᴴ * P⁻¹ * Y * P⁻¹) := by
      rw [hk_inv, Matrix.conjTranspose_kronecker, hZ₂H]
      simp only [← Matrix.mul_kronecker_mul, hZ₂_sq]
    simp only [Matrix.bkmIntegrand_def, Complex.coe_smul, hshift]
    rw [hprod, Matrix.trace_kronecker, htrI₂]; simp [P]
  simp only [Matrix.bkmMetric_def]
  rw [← lintegral_const_mul' 2 _ (by norm_num)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [hint_eq r hr, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

private lemma bkmMetric_map_le_posDef_traceless {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : QuantumChannel p q) {τ : Matrix p p ℂ} (hτ : τ.PosDef)
    {H : Matrix p p ℂ} (hH : H.IsHermitian) (htr : H.trace = 0) :
    Matrix.bkmMetric (M τ) (M H) ≤ Matrix.bkmMetric τ H := by
  have hmem (t : ℝ) : τ + (t : ℂ) • H ∈ selfAdjoint (Matrix p p ℂ) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp <|
      hτ.1.add (show ((t : ℂ) • H).IsHermitian by simp [Matrix.IsHermitian, hH.eq])
  have hopen : IsOpen {t : ℝ | (τ + (t : ℂ) • H).PosDef} :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
      (Continuous.subtype_mk
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)) hmem)
  have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (τ + (t : ℂ) • H).PosDef :=
    hopen.mem_nhds (by simpa using hτ)
  have hnhds_ne : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (τ + (t : ℂ) • H).PosDef ∧ t ≠ 0 :=
    (hnhds.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t₀, ht₀_pd, ht₀_ne⟩ := hnhds_ne.exists
  have hkerM : LinearMap.ker (M τ).mulVecLin ≤ LinearMap.ker (M H).mulVecLin := by
    have hle0 := M.relativeEntropy_map_le ht₀_pd.posSemidef hτ.posSemidef (by simp [htr])
    rw [Matrix.relativeEntropy_of_posDef hτ] at hle0
    have hker_t₀ : LinearMap.ker (M τ).mulVecLin ≤
        LinearMap.ker (M (τ + (t₀ : ℂ) • H)).mulVecLin := by
      by_contra hnk
      rw [Matrix.relativeEntropy_of_not_ker_le hnk, top_le_iff] at hle0
      exact EReal.coe_ne_top _ hle0
    intro v hv
    have h1 : M (τ + (t₀ : ℂ) • H) *ᵥ v = 0 := hker_t₀ hv
    have h2 : M τ *ᵥ v = 0 := hv
    rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, h2, zero_add] at h1
    exact (smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr ht₀_ne)
  have hkerτ : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker H.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hτ.mulVec_injective]; exact bot_le
  have hlim_rhs := (hτ.posSemidef.hasDerivAt_relativeEntropy_line hH htr hkerτ).2.2.2
  have hlim_lhs := ((M.map_posSemidef hτ.posSemidef).hasDerivAt_relativeEntropy_line
    (M.map_isHermitian hH) (by rw [M.map_trace, htr]) hkerM).2.2.2
  have hev_le : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      (Matrix.relativeEntropy (M τ + (t : ℂ) • M H) (M τ)).toReal / (t ^ 2 / 2) ≤
        (Matrix.relativeEntropy (τ + (t : ℂ) • H) τ).toReal / (t ^ 2 / 2) := by
    refine hnhds_ne.mono fun t ⟨ht_pd, _⟩ ↦ ?_
    have hmap : M τ + (t : ℂ) • M H = M (τ + (t : ℂ) • H) := by rw [map_add, map_smul]
    rw [hmap]
    have hrel_le := M.relativeEntropy_map_le ht_pd.posSemidef hτ.posSemidef (by simp [htr])
    have hrel_nn := (M.map_posSemidef ht_pd.posSemidef).relativeEntropy_nonneg
      (M.map_posSemidef hτ.posSemidef) (by simp [M.map_trace, htr])
    have htop_rhs : Matrix.relativeEntropy (τ + (t : ℂ) • H) τ ≠ ⊤ := by
      rw [Matrix.relativeEntropy_of_posDef hτ]; exact EReal.coe_ne_top _
    have hbot_lhs : Matrix.relativeEntropy (M (τ + (t : ℂ) • H)) (M τ) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hrel_nn)
    exact div_le_div_of_nonneg_right (EReal.toReal_le_toReal hrel_le hbot_lhs htop_rhs)
      (by positivity)
  have htoReal_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_le
  have hfin_rhs : Matrix.bkmMetric τ H ≠ ⊤ := hτ.bkmMetric_ne_top H
  have hfin_lhs : Matrix.bkmMetric (M τ) (M H) ≠ ⊤ :=
    ((M.map_posSemidef hτ.posSemidef).bkmMetric_ne_top_iff_of_isHermitian
      (M.map_isHermitian hH)).mpr hkerM
  rw [← ENNReal.ofReal_toReal hfin_lhs, ← ENNReal.ofReal_toReal hfin_rhs]
  exact ENNReal.ofReal_le_ofReal htoReal_le

private lemma bkmMetric_map_le_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) {σ : Matrix m m ℂ}
    (hσ : σ.PosDef) (X : Matrix m m ℂ) :
    Matrix.bkmMetric (N σ) (N X) ≤ Matrix.bkmMetric σ X := by
  have gen_herm : ∀ {H : Matrix m m ℂ}, H.IsHermitian →
      Matrix.bkmMetric (N σ) (N H) ≤ Matrix.bkmMetric σ H := fun {H} hH ↦ by
    set Z₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    have hZ₂H : Z₂.IsHermitian := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Z₂, Matrix.diagonal]
    have hZH : (Z₂ ⊗ₖ H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hZ₂H.eq, hH.eq]
    have hZtr : (Z₂ ⊗ₖ H).trace = 0 := by
      rw [Matrix.trace_kronecker, show Z₂.trace = 0 by simp [Z₂, Matrix.trace], zero_mul]
    have h1_pd : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := Matrix.PosDef.one
    have hle2 := bkmMetric_map_le_posDef_traceless (N.tensorId (Fin 2)) (h1_pd.kronecker hσ)
      hZH hZtr
    rw [tensorId_kronecker (Fin 2) N, tensorId_kronecker (Fin 2) N,
      bkmMetric_one_kronecker_diag (N.map_posSemidef hσ.posSemidef) (N H),
      bkmMetric_one_kronecker_diag hσ.posSemidef H] at hle2
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hle2
  rw [(N.map_posSemidef hσ.posSemidef).bkmMetric_eq_add_hermitianPart (N X),
    hσ.posSemidef.bkmMetric_eq_add_hermitianPart X]
  set H₁ : Matrix m m ℂ := (2⁻¹ : ℂ) • (X + Xᴴ)
  set H₂ : Matrix m m ℂ := ((2⁻¹ : ℂ) * (-Complex.I)) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by simp [Matrix.IsHermitian, H₁, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      RCLike.star_def, map_mul, map_inv₀, map_ofNat, map_neg, Complex.conj_I, neg_neg,
      RingHom.map_sub, starRingEnd_self_apply]
    ring
  have hNH₁ : (2⁻¹ : ℂ) • (N X + (N X)ᴴ) = N H₁ := by
    simp [H₁, map_smul, map_add, N.map_conjTranspose]
  have hNH₂ : ((2⁻¹ : ℂ) * (-Complex.I)) • (N X - (N X)ᴴ) = N H₂ := by
    rw [show H₂ = ((2⁻¹ : ℂ) * (-Complex.I)) • (X - Xᴴ) from rfl, map_smul, map_sub,
      N.map_conjTranspose]
  rw [hNH₁, hNH₂]
  exact add_le_add (gen_herm hH₁) (gen_herm hH₂)

/-- **Lesniewski–Ruskai Data Processing Inequality for the Bogoliubov–Kubo–Mori Metric**:
every quantum channel `N` contracts the BKM metric `Matrix.bkmMetric` at every positive
semidefinite base matrix `σ` and every tangent matrix `X`. -/
theorem bkmMetric_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : QuantumChannel m n) {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (X : Matrix m m ℂ) :
    Matrix.bkmMetric (N σ) (N X) ≤ Matrix.bkmMetric σ X := by
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let σ_seq : ℕ → Matrix m m ℂ := fun k ↦ σ + δ k • 1
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hσ_pd (k : ℕ) : (σ_seq k).PosDef := by
    rw [show σ_seq k = δ k • 1 + σ from add_comm _ _]
    exact (Matrix.PosDef.one.smul (hδ_pos k)).add_posSemidef hσ
  have hbound (k : ℕ) : Matrix.bkmMetric (N (σ_seq k)) (N X) ≤ Matrix.bkmMetric σ X :=
    (bkmMetric_map_le_posDef N (hσ_pd k) X).trans <|
      hσ.bkmMetric_le_of_sub_posSemidef (hσ_pd k).posSemidef
        (by simpa [σ_seq] using Matrix.PosSemidef.one.smul (hδ_pos k).le) X
  let g : ℕ → ℝ → ℝ≥0∞ := fun k r ↦
    ENNReal.ofReal (Matrix.bkmIntegrand (N (σ_seq k)) (N X) r)
  have hg_meas (k : ℕ) : AEMeasurable (g k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hNk : (N (σ_seq k)).PosSemidef := N.map_posSemidef (hσ_pd k).posSemidef
    exact ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_const.div ((measurable_const.add measurable_id).mul
        (measurable_const.add measurable_id))).ennreal_ofReal.aemeasurable).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| Eventually.of_forall fun r hr ↦
        congrArg ENNReal.ofReal (Matrix.bkmIntegrand_eq_sum hNk (N X) hr).symm)
  have hg_lim : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (Matrix.bkmIntegrand (N σ) (N X) r) =
        Filter.liminf (fun k ↦ g k r) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := hr
    let M_x : ℝ → Matrix n n ℂ := fun x ↦ N σ + x • N 1 + r • 1
    have hMc : Continuous M_x :=
      (continuous_const.add (continuous_id.smul continuous_const)).add continuous_const
    have hMH (x : ℝ) : (M_x x).IsHermitian :=
      ((N.map_posSemidef hσ).1.add
        ((N.map_posSemidef Matrix.PosSemidef.one).1.smul (IsSelfAdjoint.all x))).add
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r))
    let R_x : ℝ → Matrix n n ℂ := fun x ↦ cfc (fun t : ℝ ↦ (max t (r / 2))⁻¹) (M_x x)
    have hRc : Continuous R_x :=
      (TauCeti.continuousOn_matrix_cfc <|
        (continuous_id'.max continuous_const).inv₀ fun t ↦
          ne_of_gt (lt_of_lt_of_le (half_pos hr_pos) (le_max_right _ _))).comp_continuous hMc hMH
    have hint_c : Continuous fun x : ℝ ↦ ENNReal.ofReal
        (RCLike.re ((N X)ᴴ * R_x x * (N X) * R_x x).trace) := by
      have hprod : Continuous fun x : ℝ ↦ (N X)ᴴ * R_x x * (N X) * R_x x :=
        ((continuous_const.mul hRc).mul continuous_const).mul hRc
      simpa only [Function.comp_def, Matrix.traceLinearMap_apply] using
        ENNReal.continuous_ofReal.comp <| RCLike.continuous_re.comp <|
          (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional.comp hprod
    have hR0 : R_x 0 = (N σ + r • 1)⁻¹ := by
      simpa [R_x, M_x] using (inv_add_pos_smul_eq_cfc (N.map_posSemidef hσ) hr_pos).1.symm
    have hRk (k : ℕ) : R_x (δ k) = (N (σ_seq k) + r • 1)⁻¹ := by
      have hlin : N (σ_seq k) = N σ + δ k • N 1 := by simp [σ_seq, map_add]
      simpa [R_x, M_x, hlin] using
        (inv_add_pos_smul_eq_cfc (N.map_posSemidef (hσ_pd k).posSemidef) hr_pos).1.symm
    have htend : Tendsto (fun k ↦ g k r) atTop
        (𝓝 (ENNReal.ofReal (Matrix.bkmIntegrand (N σ) (N X) r))) := by
      have h0 := (hint_c.tendsto 0).comp hδ_tend
      simpa only [Function.comp_def, hR0, hRk, g, Matrix.bkmIntegrand_def, Complex.coe_smul] using
        h0
    exact htend.liminf_eq.symm
  calc Matrix.bkmMetric (N σ) (N X)
      = ∫⁻ r in Set.Ioi (0 : ℝ), Filter.liminf (fun k ↦ g k r) atTop := by
          rw [Matrix.bkmMetric_def]; exact lintegral_congr_ae hg_lim
    _ ≤ Filter.liminf (fun k ↦ Matrix.bkmMetric (N (σ_seq k)) (N X)) atTop := by
          simpa only [Matrix.bkmMetric_def, g] using MeasureTheory.lintegral_liminf_le' hg_meas
    _ ≤ Matrix.bkmMetric σ X :=
          Filter.liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently

/-! ### Non-Vacuity and Strict Contraction Witnesses on `Fin 2` -/

/-- Strict contraction witness for quantum relative entropy on `Fin 2`: the replacer channel to
the maximally mixed qubit state strictly contracts `Matrix.relativeEntropy` between `E₀₀` and
`(1 / 2) • 1` from a positive value down to `0`. -/
theorem relativeEntropy_replacer_fin_two_lt :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1
    let N : QuantumChannel (Fin 2) (Fin 2) :=
      replacer σ Matrix.isDensityMatrix_maxMixed_fin_two
    Matrix.relativeEntropy (N ρ) (N σ) < Matrix.relativeEntropy ρ σ := by
  intro ρ σ N
  have hρ : ρ.IsDensityMatrix := Matrix.isPureState_single_fin_two.isDensityMatrix
  have hσ : σ.IsDensityMatrix := Matrix.isDensityMatrix_maxMixed_fin_two
  have hne : ρ ≠ σ := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
    norm_num [ρ, σ, Matrix.single] at h11
  have hNρ : N ρ = σ := by simp [N, hρ.trace]
  have hNσ : N σ = σ := by simp [N, hσ.trace]
  rw [hNρ, hNσ, Matrix.relativeEntropy_self]
  exact hρ.relativeEntropy_pos_of_ne hσ hne

/-- Strict contraction witness for the BKM metric on `Fin 2`: the replacer channel to the
maximally mixed qubit state strictly contracts `Matrix.bkmMetric` on the traceless Pauli matrix
`diagonal ![1, -1]` from `4` down to `0`. -/
theorem bkmMetric_replacer_fin_two_lt :
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    let N : QuantumChannel (Fin 2) (Fin 2) :=
      replacer σ Matrix.isDensityMatrix_maxMixed_fin_two
    Matrix.bkmMetric (N σ) (N Z) < Matrix.bkmMetric σ Z := by
  intro σ Z N
  have hZtr : Z.trace = 0 := by simp [Z, Matrix.trace]
  have hNZ : N Z = 0 := by simp [N, hZtr]
  have hσ_eq : σ = (2⁻¹ : ℝ) • 1 := by simp [σ, one_div]
  rw [hNZ, Matrix.bkmMetric_zero_right, hσ_eq, Matrix.bkmMetric_fin_two_half_one_diagonal_eq]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

end QuantumChannel

end InformationTheory

end

