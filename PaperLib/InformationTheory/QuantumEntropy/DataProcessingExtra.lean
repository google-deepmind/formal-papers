module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel

import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Quantum Relative Entropy Joint Convexity and the Data Processing Inequality

This module establishes the continuity and tensor-product additivity of von Neumann entropy, the
isometric and ancilla-tensor invariance of Umegaki quantum relative entropy, and the
Lindblad–Uhlmann joint subadditivity and completely positive trace-preserving (CPTP) Data Processing
Inequality for quantum relative entropy.

## Main declarations

- `QuantumInformation.continuousOn_vonNeumannEntropy_isHermitian`,
  `QuantumInformation.continuousOn_vonNeumannEntropy_posSemidef`,
  `QuantumInformation.vonNeumannEntropy_kronecker_of_isDensityMatrix`.
- `QuantumInformation.relativeEntropy_conj_of_conjTranspose_mul_self`,
  `QuantumInformation.relativeEntropy_kronecker_of_isDensityMatrix`.
- `QuantumInformation.relativeEntropy_add_le`,
  `QuantumInformation.IsQuantumChannel.relativeEntropy_le`.

## References

* Arindam Mitra, Gautam Sharma, Sibasish Ghosh, *Information leak and incompatibility of
  physical context: A modified approach*, arXiv:2102.07732 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace QuantumInformation

/-! ### Section 1: Continuity and Isometric Invariance -/

section ContinuityAndIsometry

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {T : Set α} (h : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eigUnitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigUnitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma continuous_finset_sum_complex {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Von Neumann entropy is continuous on the set of Hermitian matrices. -/
theorem continuousOn_vonNeumannEntropy_isHermitian {n : Type*} [Fintype n] [DecidableEq n] :
    ContinuousOn (fun M : Matrix n n ℂ ↦ M.vonNeumannEntropy) {M | M.IsHermitian} := by
  have htr : Continuous (fun M : Matrix n n ℂ ↦ M.trace.re) :=
    Complex.continuous_re.comp (continuous_finset_sum_complex _ fun i _ ↦
      (continuous_apply i).comp (continuous_apply i))
  have hfun : (fun M : Matrix n n ℂ ↦ M.vonNeumannEntropy) =
      (fun M : Matrix n n ℂ ↦ M.trace.re) ∘ cfc Real.negMulLog := by
    funext M
    simp [Matrix.vonNeumannEntropy_def]
  rw [hfun]
  exact htr.comp_continuousOn (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)

/-- Von Neumann entropy is continuous on the cone of positive semidefinite matrices. -/
theorem continuousOn_vonNeumannEntropy_posSemidef {n : Type*} [Fintype n] [DecidableEq n] :
    ContinuousOn (fun M : Matrix n n ℂ ↦ M.vonNeumannEntropy) {M | M.PosSemidef} :=
  continuousOn_vonNeumannEntropy_isHermitian.mono fun _ hM ↦ hM.isHermitian

/-- Von Neumann entropy is additive under Kronecker product of density matrices:
`S(ρ ⊗ₖ σ) = S(ρ) + S(σ)`. -/
theorem vonNeumannEntropy_kronecker_of_isDensityMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).vonNeumannEntropy = ρ.vonNeumannEntropy + σ.vonNeumannEntropy := by
  have : Nonempty m := hρ.nonempty
  have : Nonempty n := hσ.nonempty
  let ρt : ℝ → Matrix m m ℂ := fun t ↦ (1 - t) • ρ + t • ((Fintype.card m : ℝ)⁻¹ • 1)
  let σt : ℝ → Matrix n n ℂ := fun t ↦ (1 - t) • σ + t • ((Fintype.card n : ℝ)⁻¹ • 1)
  have hpos_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (ρt t ⊗ₖ σt t).vonNeumannEntropy =
        (ρt t).vonNeumannEntropy + (σt t).vonNeumannEntropy := by
    intro t ⟨ht0, ht1⟩
    have hρt_pd : (ρt t).PosDef :=
      (posDef_inv_card_smul_one.smul ht0).posSemidef_add
        (hρ.posSemidef.smul (sub_nonneg.mpr ht1.le))
    have hσt_pd : (σt t).PosDef :=
      (posDef_inv_card_smul_one.smul ht0).posSemidef_add
        (hσ.posSemidef.smul (sub_nonneg.mpr ht1.le))
    have hρt_dm : (ρt t).IsDensityMatrix := convex_setOf_isDensityMatrix hρ
      isDensityMatrix_inv_card_smul_one (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hσt_dm : (σt t).IsDensityMatrix := convex_setOf_isDensityMatrix hσ
      isDensityMatrix_inv_card_smul_one (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [(hρt_pd.kronecker hσt_pd).1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρt_pd.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hσt_pd.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hρt_pd.cfc_log_kronecker hσt_pd, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.trace_add, Matrix.trace_kronecker,
      Matrix.trace_kronecker, hρt_dm.trace, hσt_dm.trace, mul_one, one_mul, map_add]
    ring
  have hcont_ρ : Continuous ρt := by fun_prop
  have hcont_σ : Continuous σt := by fun_prop
  have hcont_kr : Continuous (fun t : ℝ ↦ ρt t ⊗ₖ σt t) := by
    refine continuous_matrix fun p q ↦ ?_
    simp only [kroneckerMap_apply]
    have h1 : Continuous fun t : ℝ ↦ ρt t p.1 q.1 :=
      (continuous_apply q.1).comp ((continuous_apply p.1).comp hcont_ρ)
    have h2 : Continuous fun t : ℝ ↦ σt t p.2 q.2 :=
      (continuous_apply q.2).comp ((continuous_apply p.2).comp hcont_σ)
    exact h1.mul h2
  have hρ_herm (t : ℝ) : (ρt t).IsHermitian :=
    (hρ.isHermitian.smul (IsSelfAdjoint.all _)).add
      (isDensityMatrix_inv_card_smul_one.isHermitian.smul (IsSelfAdjoint.all _))
  have hσ_herm (t : ℝ) : (σt t).IsHermitian :=
    (hσ.isHermitian.smul (IsSelfAdjoint.all _)).add
      (isDensityMatrix_inv_card_smul_one.isHermitian.smul (IsSelfAdjoint.all _))
  have hkr_herm (t : ℝ) : (ρt t ⊗ₖ σt t).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, (hρ_herm t).eq, (hσ_herm t).eq]
  have hL : Tendsto (fun t : ℝ ↦ (ρt t ⊗ₖ σt t).vonNeumannEntropy) (𝓝[>] 0)
      (𝓝 (ρ ⊗ₖ σ).vonNeumannEntropy) := by
    have h0 : ρt 0 ⊗ₖ σt 0 = ρ ⊗ₖ σ := by simp [ρt, σt]
    rw [← h0]
    exact ((continuousOn_vonNeumannEntropy_isHermitian.comp_continuous hcont_kr hkr_herm).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ ↦ (ρt t).vonNeumannEntropy + (σt t).vonNeumannEntropy) (𝓝[>] 0)
      (𝓝 (ρ.vonNeumannEntropy + σ.vonNeumannEntropy)) := by
    have h0ρ : ρt 0 = ρ := by simp [ρt]
    have h0σ : σt 0 = σ := by simp [σt]
    rw [← h0ρ, ← h0σ]
    exact (((continuousOn_vonNeumannEntropy_isHermitian.comp_continuous hcont_ρ hρ_herm).add
      (continuousOn_vonNeumannEntropy_isHermitian.comp_continuous hcont_σ hσ_herm)).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ (ρt t ⊗ₖ σt t).vonNeumannEntropy) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ (ρt t).vonNeumannEntropy + (σt t).vonNeumannEntropy) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hpos_eq t ht
  exact tendsto_nhds_unique (hL.congr' hev) hR

private lemma ker_conj_le_iff_of_conjTranspose_mul_self {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq n] {W : Matrix k n ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix n n ℂ) :
    LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    have hv : W *ᵥ u ∈ LinearMap.ker (W * σ * Wᴴ).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc (W * σ) Wᴴ W,
        hW, Matrix.mul_one, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    have hv' := LinearMap.mem_ker.mp (h hv)
    rw [mulVecLin_apply] at hv'
    have hback := congrArg (Wᴴ *ᵥ ·) hv'
    have hsimp : Wᴴ *ᵥ ((W * ρ * Wᴴ) *ᵥ (W *ᵥ u)) = ρ *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hm : Wᴴ * (W * ρ * Wᴴ) * W = ρ := by
        calc Wᴴ * (W * ρ * Wᴴ) * W = (Wᴴ * W) * ρ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
          _ = ρ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
      rw [hm]
    rwa [hsimp, Matrix.mulVec_zero] at hback
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hu : Wᴴ *ᵥ v ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      have hback := congrArg (Wᴴ *ᵥ ·) hv
      have hsimp : Wᴴ *ᵥ ((W * σ * Wᴴ) *ᵥ v) = σ *ᵥ (Wᴴ *ᵥ v) := by
        calc Wᴴ *ᵥ ((W * σ * Wᴴ) *ᵥ v)
            = (Wᴴ * (W * σ * Wᴴ)) *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = ((Wᴴ * W) * σ * Wᴴ) *ᵥ v := by simp only [Matrix.mul_assoc]
          _ = (σ * Wᴴ) *ᵥ v := by rw [hW, Matrix.one_mul]
          _ = σ *ᵥ (Wᴴ *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      rwa [hsimp, Matrix.mulVec_zero] at hback
    have hu' := LinearMap.mem_ker.mp (h hu)
    rw [mulVecLin_apply] at hu'
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu', Matrix.mulVec_zero]

/-- Isometric invariance of Umegaki quantum relative entropy: for any isometry `W` (`Wᴴ * W = 1`),
`D(W * ρ * Wᴴ ‖ W * σ * Wᴴ) = D(ρ ‖ σ)`. -/
theorem relativeEntropy_conj_of_conjTranspose_mul_self {k n : Type*}
    [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    {W : Matrix k n ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix n n ℂ) :
    Matrix.relativeEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) = Matrix.relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerW := (ker_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mpr hker
    rw [Matrix.relativeEntropy_of_ker_le hkerW, Matrix.relativeEntropy_of_ker_le hker,
      Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
      Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hmul : (W * ρ * Wᴴ) * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ) =
        W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
      calc (W * ρ * Wᴴ) * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ)
          = W * (ρ * (Wᴴ * W) * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
            simp only [Matrix.mul_assoc]
        _ = W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by rw [hW, Matrix.mul_one]
    rw [hmul, Matrix.trace_conj_of_conjTranspose_mul_self hW]
  · rw [Matrix.relativeEntropy_of_not_ker_le
      (mt (ker_conj_le_iff_of_conjTranspose_mul_self hW ρ σ).mp hker),
      Matrix.relativeEntropy_of_not_ker_le hker]

end ContinuityAndIsometry

/-! ### Section 2: Lindblad–Uhlmann Joint Subadditivity and Channel DPI -/

section LindbladUhlmann

section PosDefSubadditivity

variable {n : Type*} [Fintype n] [DecidableEq n]

private def invLR (A : Matrix n n ℂ) (hA : A.PosDef) (B : Matrix n n ℂ) (hB : B.PosDef)
    (s : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (hA.1.eigenvectorUnitary : Matrix n n ℂ) * Matrix.of (fun i j ↦
    (((hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ : ℝ) : ℂ) *
      ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
        (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j) *
    (hB.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ

private lemma eig_denom_pos {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs : 0 ≤ s) (i j : n) :
    0 < hA.1.eigenvalues i + s * hB.1.eigenvalues j :=
  add_pos_of_pos_of_nonneg (hA.eigenvalues_pos i) (mul_nonneg hs (hB.eigenvalues_pos j).le)

private lemma conj_eigenvectorUnitary_invLR (A : Matrix n n ℂ) (hA : A.PosDef)
    (B : Matrix n n ℂ) (hB : B.PosDef) (s : ℝ) (X : Matrix n n ℂ) (i j : n) :
    ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * invLR A hA B hB s X *
      (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j =
      (((hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ : ℝ) : ℂ) *
        ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X *
          (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j := by
  dsimp only [invLR]
  have hmul : ∀ M : Matrix n n ℂ, (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      ((hA.1.eigenvectorUnitary : Matrix n n ℂ) * M *
        (hB.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
      (hB.1.eigenvectorUnitary : Matrix n n ℂ) = M := fun M ↦ by
    calc _ = ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ)) * M *
          ((hB.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hB.1.eigenvectorUnitary : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [eigUnitary_conj_mul hA.1, eigUnitary_conj_mul hB.1, Matrix.one_mul,
          Matrix.mul_one]
  rw [hmul, Matrix.of_apply]

private lemma conj_sylvester_apply {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (s : ℝ) (Y : Matrix n n ℂ) (i j : n) :
    ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (A * Y + (s : ℂ) • (Y * B)) *
      (hB.eigenvectorUnitary : Matrix n n ℂ)) i j =
      ((hA.eigenvalues i + s * hB.eigenvalues j : ℝ) : ℂ) *
        ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Y *
          (hB.eigenvectorUnitary : Matrix n n ℂ)) i j := by
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  let V : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  have hUA : Uᴴ * A = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    calc Uᴴ * A = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) := by
          conv_lhs => rhs; rw [hspec, star_eq_conjTranspose]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
          rw [eigUnitary_conj_mul hA, Matrix.one_mul]
  have hBV : B * V = V * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
    have hspec := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    calc B * V = (V * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Vᴴ) * V := by
          conv_lhs => lhs; rw [hspec, star_eq_conjTranspose]
      _ = V * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
          rw [eigUnitary_conj_mul hB, Matrix.mul_one]
  change (Uᴴ * (A * Y + (s : ℂ) • (Y * B)) * V) i j = _
  have hexp : Uᴴ * (A * Y + (s : ℂ) • (Y * B)) * V =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (Uᴴ * Y * V) +
        (s : ℂ) • ((Uᴴ * Y * V) * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · calc Uᴴ * (A * Y) * V = (Uᴴ * A) * Y * V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUA]; simp only [Matrix.mul_assoc]
    · congr 1
      calc Uᴴ * (Y * B) * V = Uᴴ * Y * (B * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBV]; simp only [Matrix.mul_assoc]
  rw [hexp, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Function.comp_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma sylvester_invLR {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs : 0 ≤ s) (X : Matrix n n ℂ) :
    A * invLR A hA B hB s X + (s : ℂ) • (invLR A hA B hB s X * B) = X := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let V : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  have hconj : Uᴴ * (A * invLR A hA B hB s X + (s : ℂ) • (invLR A hA B hB s X * B)) * V =
      Uᴴ * X * V := by
    ext i j
    rw [conj_sylvester_apply hA.1 hB.1 s _ i j, conj_eigenvectorUnitary_invLR A hA B hB s X i j,
      ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (eig_denom_pos hA hB hs i j).ne',
      Complex.ofReal_one, one_mul]
  have hback (M : Matrix n n ℂ) : U * (Uᴴ * M * V) * Vᴴ = M := by
    calc U * (Uᴴ * M * V) * Vᴴ = (U * Uᴴ) * M * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [eigUnitary_mul_conj hA.1, eigUnitary_mul_conj hB.1, Matrix.one_mul,
          Matrix.mul_one]
  rw [← hback (A * invLR A hA B hB s X + (s : ℂ) • (invLR A hA B hB s X * B)), hconj, hback]

private lemma invLR_sylvester {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs : 0 ≤ s) (Y : Matrix n n ℂ) :
    invLR A hA B hB s (A * Y + (s : ℂ) • (Y * B)) = Y := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let V : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  have hmat : Matrix.of (fun i j ↦ (((hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ : ℝ) : ℂ) *
      (Uᴴ * (A * Y + (s : ℂ) • (Y * B)) * V) i j) = Uᴴ * Y * V := by
    ext i j
    rw [Matrix.of_apply, conj_sylvester_apply hA.1 hB.1 s Y i j, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (eig_denom_pos hA hB hs i j).ne',
      Complex.ofReal_one, one_mul]
  change U * _ * Vᴴ = Y
  rw [hmat]
  calc U * (Uᴴ * Y * V) * Vᴴ = (U * Uᴴ) * Y * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [eigUnitary_mul_conj hA.1, eigUnitary_mul_conj hB.1, Matrix.one_mul,
        Matrix.mul_one]

private lemma invLR_sub (A : Matrix n n ℂ) (hA : A.PosDef) (B : Matrix n n ℂ) (hB : B.PosDef)
    (s : ℝ) (X Y : Matrix n n ℂ) :
    invLR A hA B hB s (X - Y) = invLR A hA B hB s X - invLR A hA B hB s Y := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let V : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  change U * _ * Vᴴ = U * _ * Vᴴ - U * _ * Vᴴ
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma re_trace_conjTranspose_mul_invLR (A : Matrix n n ℂ) (hA : A.PosDef)
    (B : Matrix n n ℂ) (hB : B.PosDef) (s : ℝ) (W Z : Matrix n n ℂ) :
    (Wᴴ * invLR A hA B hB s Z).trace.re =
      ∑ i, ∑ j, (hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ *
        (star (((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * W *
          (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j) *
          (((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Z *
            (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j)).re := by
  let U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  let V : Matrix n n ℂ := (hB.1.eigenvectorUnitary : Matrix n n ℂ)
  let M : Matrix n n ℂ := Matrix.of fun i j ↦
    (((hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ : ℝ) : ℂ) * (Uᴴ * Z * V) i j
  have htr : (Wᴴ * (U * M * Vᴴ)).trace = (M * (Uᴴ * W * V)ᴴ).trace := by
    calc (Wᴴ * (U * M * Vᴴ)).trace = ((Wᴴ * U) * M * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (Wᴴ * U) * M).trace := Matrix.trace_mul_cycle (Wᴴ * U) M Vᴴ
      _ = (M * (Vᴴ * (Wᴴ * U))).trace := Matrix.trace_mul_comm _ M
      _ = (M * (Uᴴ * W * V)ᴴ).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  change (Wᴴ * (U * M * Vᴴ)).trace.re =
    ∑ i, ∑ j, (hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ *
      (star ((Uᴴ * W * V) i j) * (Uᴴ * Z * V) i j).re
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [M, Matrix.of_apply, conjTranspose_apply]
  rw [show (((hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ : ℝ) : ℂ) * (Uᴴ * Z * V) i j *
      star ((Uᴴ * W * V) i j) =
      (((hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ : ℝ) : ℂ) *
        (star ((Uᴴ * W * V) i j) * (Uᴴ * Z * V) i j) by ring,
    Complex.re_ofReal_mul]

private lemma re_trace_conjTranspose_mul_invLR_self_eq (A : Matrix n n ℂ) (hA : A.PosDef)
    (B : Matrix n n ℂ) (hB : B.PosDef) (s : ℝ) (Z : Matrix n n ℂ) :
    (Zᴴ * invLR A hA B hB s Z).trace.re =
      ∑ i, ∑ j, (hA.1.eigenvalues i + s * hB.1.eigenvalues j)⁻¹ *
        Complex.normSq (((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Z *
          (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
  rw [re_trace_conjTranspose_mul_invLR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let z : ℂ := ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Z *
    (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j
  change _ * (star z * z).re = _ * Complex.normSq z
  have hz (w : ℂ) : (star w * w).re = Complex.normSq w := by
    rw [Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  exact congrArg _ (hz z)

private lemma re_trace_conjTranspose_mul_invLR_self_nonneg {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {s : ℝ} (hs : 0 ≤ s) (Z : Matrix n n ℂ) :
    0 ≤ (Zᴴ * invLR A hA B hB s Z).trace.re := by
  rw [re_trace_conjTranspose_mul_invLR_self_eq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (eig_denom_pos hA hB hs i j).le) (Complex.normSq_nonneg _)

private lemma re_trace_conjTranspose_mul_invLR_symm (A : Matrix n n ℂ) (hA : A.PosDef)
    (B : Matrix n n ℂ) (hB : B.PosDef) (s : ℝ) (W Z : Matrix n n ℂ) :
    (Wᴴ * invLR A hA B hB s Z).trace.re = (Zᴴ * invLR A hA B hB s W).trace.re := by
  rw [re_trace_conjTranspose_mul_invLR, re_trace_conjTranspose_mul_invLR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  let w : ℂ := ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * W *
    (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j
  let z : ℂ := ((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * Z *
    (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j
  change (star w * z).re = (star z * w).re
  have hst : star (star w * z) = star z * w := by rw [star_mul, star_star, mul_comm]
  rw [← hst, RCLike.star_def, Complex.conj_re]

private def quadFormS (A : Matrix n n ℂ) (hA : A.PosDef) (B : Matrix n n ℂ) (hB : B.PosDef)
    (s : ℝ) : ℝ :=
  ((A - B)ᴴ * invLR A hA B hB s (A - B)).trace.re

private lemma quadFormS_add_le {A₁ A₂ B₁ B₂ : Matrix n n ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    quadFormS (A₁ + A₂) (hA₁.add hA₂) (B₁ + B₂) (hB₁.add hB₂) s ≤
      quadFormS A₁ hA₁ B₁ hB₁ s + quadFormS A₂ hA₂ B₂ hB₂ s := by
  let A := A₁ + A₂; let B := B₁ + B₂
  have hA : A.PosDef := hA₁.add hA₂; have hB : B.PosDef := hB₁.add hB₂
  let X₁ := A₁ - B₁; let X₂ := A₂ - B₂; let X := A - B
  have hX : X₁ + X₂ = X := by dsimp [X₁, X₂, X, A, B]; abel
  let Y := invLR A hA B hB s X
  let L₁ := A₁ * Y + (s : ℂ) • (Y * B₁)
  let L₂ := A₂ * Y + (s : ℂ) • (Y * B₂)
  have hL : L₁ + L₂ = X := by
    have hsum : L₁ + L₂ = A * Y + (s : ℂ) • (Y * B) := by
      dsimp [L₁, L₂, A, B]; rw [Matrix.add_mul, Matrix.mul_add, smul_add]; abel
    rw [hsum]; exact sylvester_invLR hA hB hs X
  have hre_symm (M N : Matrix n n ℂ) : (Mᴴ * N).trace.re = (Nᴴ * M).trace.re := by
    have htr : (Mᴴ * N).trace = star (Nᴴ * M).trace := by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [htr, RCLike.star_def, Complex.conj_re]
  have hquad_step {Ak Bk : Matrix n n ℂ} (hAk : Ak.PosDef) (hBk : Bk.PosDef) :
      0 ≤ quadFormS Ak hAk Bk hBk s - 2 * ((Ak - Bk)ᴴ * Y).trace.re +
        ((Ak * Y + (s : ℂ) • (Y * Bk))ᴴ * Y).trace.re := by
    let Lk : Matrix n n ℂ := Ak * Y + (s : ℂ) • (Y * Bk)
    have hnn := re_trace_conjTranspose_mul_invLR_self_nonneg hAk hBk hs ((Ak - Bk) - Lk)
    rw [invLR_sub, invLR_sylvester hAk hBk hs Y, conjTranspose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re] at hnn
    have hcross : (Lkᴴ * invLR Ak hAk Bk hBk s (Ak - Bk)).trace.re =
        ((Ak - Bk)ᴴ * Y).trace.re := by
      rw [re_trace_conjTranspose_mul_invLR_symm, invLR_sylvester hAk hBk hs Y, hre_symm]
    rw [hcross] at hnn
    change 0 ≤ quadFormS Ak hAk Bk hBk s - 2 * ((Ak - Bk)ᴴ * Y).trace.re + (Lkᴴ * Y).trace.re
    dsimp only [quadFormS] at hnn ⊢
    linarith
  have hk1 := hquad_step hA₁ hB₁
  have hk2 := hquad_step hA₂ hB₂
  have hsumX : (X₁ᴴ * Y).trace.re + (X₂ᴴ * Y).trace.re = quadFormS A hA B hB s := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← conjTranspose_add, hX]; rfl
  have hsumL : (L₁ᴴ * Y).trace.re + (L₂ᴴ * Y).trace.re = quadFormS A hA B hB s := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← conjTranspose_add, hL]; rfl
  linarith

private lemma quadFormS_eq_sum (A : Matrix n n ℂ) (hA : A.PosDef)
    (B : Matrix n n ℂ) (hB : B.PosDef) (s : ℝ) :
    quadFormS A hA B hB s =
      ∑ i, ∑ j, ((hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 /
        (hA.1.eigenvalues i + s * hB.1.eigenvalues j)) *
          Complex.normSq (((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
            (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
  dsimp only [quadFormS]
  rw [re_trace_conjTranspose_mul_invLR_self_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := conj_sylvester_apply hA.1 hB.1 (-1) (1 : Matrix n n ℂ) i j
  have hAB : A * (1 : Matrix n n ℂ) + ((-1 : ℝ) : ℂ) • ((1 : Matrix n n ℂ) * B) = A - B := by
    simp [sub_eq_add_neg]
  have hU1 : (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (1 : Matrix n n ℂ) =
      (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := Matrix.mul_one _
  rw [hAB, hU1] at h1
  rw [h1, map_mul, Complex.normSq_ofReal]
  ring_nf

private def bregmanAntideriv (a b s : ℝ) : ℝ :=
  a * Real.log (1 + s) + (a - b) * (1 + s)⁻¹ - a * Real.log (a + s * b)

private lemma hasDerivAt_bregmanAntideriv {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    HasDerivAt (bregmanAntideriv a b)
      (s * (a - b) ^ 2 / ((1 + s) ^ 2 * (a + s * b))) s := by
  have h1s : 0 < 1 + s := by linarith
  have hasb : 0 < a + s * b := add_pos_of_pos_of_nonneg ha (mul_nonneg hs hb.le)
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * Real.log (1 + t)) (a * (1 / (1 + s))) s := by
    simpa using (((hasDerivAt_id s).const_add 1).log h1s.ne').const_mul a
  have hd2 : HasDerivAt (fun t : ℝ ↦ (a - b) * (1 + t)⁻¹) ((a - b) * (-(1 / (1 + s) ^ 2))) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    exact ((hlin.inv h1s.ne').const_mul (a - b)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ ↦ a * Real.log (a + t * b)) (a * (b / (a + s * b))) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b s := by
      simpa using ((hasDerivAt_id s).mul_const b).const_add a
    simpa using (hlin.log hasb.ne').const_mul a
  have hcomb : HasDerivAt (bregmanAntideriv a b)
      (a * (1 / (1 + s)) + (a - b) * (-(1 / (1 + s) ^ 2)) - a * (b / (a + s * b))) s :=
    (hd1.add hd2).sub hd3
  refine hcomb.congr_deriv ?_
  have h1s_ne : 1 + s ≠ 0 := h1s.ne'
  have hasb_ne : a + s * b ≠ 0 := hasb.ne'
  field_simp [h1s_ne, hasb_ne]
  ring

private lemma tendsto_bregmanAntideriv_sub_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun T : ℝ ↦ bregmanAntideriv a b T - bregmanAntideriv a b 0)
      atTop (𝓝 (a * Real.log a - a * Real.log b - (a - b))) := by
  have h0 : bregmanAntideriv a b 0 = (a - b) - a * Real.log a := by
    simp [bregmanAntideriv]
  have hT_eq : (fun T : ℝ ↦ bregmanAntideriv a b T) =ᶠ[atTop]
      fun T : ℝ ↦ a * Real.log ((T⁻¹ + 1) / (a * T⁻¹ + b)) + (a - b) * (T⁻¹ / (T⁻¹ + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h1T : 0 < 1 + T := by linarith
    have haTb : 0 < a + T * b := by positivity
    dsimp only [bregmanAntideriv]
    have hlog : a * Real.log (1 + T) - a * Real.log (a + T * b) =
        a * Real.log ((1 + T) / (a + T * b)) := by
      rw [← mul_sub, ← Real.log_div h1T.ne' haTb.ne']
    have hrat1 : (1 + T) / (a + T * b) = (T⁻¹ + 1) / (a * T⁻¹ + b) := by
      field_simp [hT.ne', haTb.ne']
    have hrat2 : (a - b) * (1 + T)⁻¹ = (a - b) * (T⁻¹ / (T⁻¹ + 1)) := by
      field_simp [hT.ne', h1T.ne']
    rw [hrat2]
    linarith [hlog, congrArg (fun u ↦ a * Real.log u) hrat1]
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hlim1 : Tendsto (fun T : ℝ ↦ (T⁻¹ + 1) / (a * T⁻¹ + b)) atTop (𝓝 b⁻¹) := by
    have hnum : Tendsto (fun T : ℝ ↦ T⁻¹ + 1) atTop (𝓝 (0 + 1)) := hinv.add tendsto_const_nhds
    have hden : Tendsto (fun T : ℝ ↦ a * T⁻¹ + b) atTop (𝓝 (a * 0 + b)) :=
      (hinv.const_mul a).add tendsto_const_nhds
    have hdiv : Tendsto (fun T : ℝ ↦ (T⁻¹ + 1) / (a * T⁻¹ + b)) atTop
        (𝓝 ((0 + 1) / (a * 0 + b))) := hnum.div hden (by positivity)
    simpa only [zero_add, mul_zero, one_div] using hdiv
  have hlim_log : Tendsto (fun T : ℝ ↦ a * Real.log ((T⁻¹ + 1) / (a * T⁻¹ + b)))
      atTop (𝓝 (-a * Real.log b)) := by
    have hlog := (Real.continuousAt_log (inv_ne_zero hb.ne')).tendsto.comp hlim1
    simpa [Real.log_inv] using hlog.const_mul a
  have hlim2 : Tendsto (fun T : ℝ ↦ (a - b) * (T⁻¹ / (T⁻¹ + 1))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun T : ℝ ↦ T⁻¹ / (T⁻¹ + 1)) atTop (𝓝 ((0 : ℝ) / (0 + 1))) :=
      hinv.div (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    have hq : Tendsto (fun T : ℝ ↦ T⁻¹ / (T⁻¹ + 1)) atTop (𝓝 0) := by
      simpa only [zero_add, zero_div] using hdiv
    simpa using hq.const_mul (a - b)
  have hlimT : Tendsto (fun T : ℝ ↦ bregmanAntideriv a b T) atTop (𝓝 (-a * Real.log b)) := by
    simpa using (hlim_log.add hlim2).congr' hT_eq.symm
  rw [h0]
  have hsub := hlimT.sub (tendsto_const_nhds (x := (a - b) - a * Real.log a))
  convert hsub using 2
  ring

private lemma tendsto_integral_quadFormS {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, (s / (1 + s) ^ 2) * quadFormS A hA B hB s)
      atTop (𝓝 ((A * (cfc Real.log A - cfc Real.log B)).trace.re - (A.trace.re - B.trace.re))) := by
  let w : n → n → ℝ := fun i j ↦
    Complex.normSq (((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hB.1.eigenvectorUnitary : Matrix n n ℂ)) i j)
  have hF (s : ℝ) : (s / (1 + s) ^ 2) * quadFormS A hA B hB s =
      ∑ i, ∑ j, w i j * (s * (hA.1.eigenvalues i - hB.1.eigenvalues j) ^ 2 /
        ((1 + s) ^ 2 * (hA.1.eigenvalues i + s * hB.1.eigenvalues j))) := by
    rw [quadFormS_eq_sum A hA B hB s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hev : (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T, (s / (1 + s) ^ 2) * quadFormS A hA B hB s) =ᶠ[atTop]
      fun T : ℝ ↦ ∑ i, ∑ j, w i j *
        (bregmanAntideriv (hA.1.eigenvalues i) (hB.1.eigenvalues j) T -
          bregmanAntideriv (hA.1.eigenvalues i) (hB.1.eigenvalues j) 0) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    let G : ℝ → ℝ := fun s ↦ ∑ i, ∑ j, w i j *
      bregmanAntideriv (hA.1.eigenvalues i) (hB.1.eigenvalues j) s
    have hderiv : ∀ s ∈ Set.uIcc 0 T,
        HasDerivAt G ((s / (1 + s) ^ 2) * quadFormS A hA B hB s) s := by
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      rw [hF s]
      have hd := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.sum (u := Finset.univ) fun j _ ↦
          (hasDerivAt_bregmanAntideriv (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
            hs.1).const_mul (w i j)
      dsimp only [G]
      convert hd using 1
      ext t
      simp
    have hint : IntervalIntegrable (fun s : ℝ ↦ (s / (1 + s) ^ 2) * quadFormS A hA B hB s)
        MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT]
      refine ContinuousOn.congr ?_ (fun s _ ↦ hF s)
      refine continuousOn_sum_finset _ fun i _ ↦ continuousOn_sum_finset _ fun j _ ↦ ?_
      refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_)
      exact mul_ne_zero (pow_ne_zero 2 (by linarith [hs.1]))
        (eig_denom_pos hA hB hs.1 i j).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [G, ← Finset.sum_sub_distrib, ← mul_sub]
  have hsum_lim := tendsto_sum_finset Finset.univ fun i _ ↦
    tendsto_sum_finset Finset.univ fun j _ ↦
      (tendsto_bregmanAntideriv_sub_zero (hA.eigenvalues_pos i)
        (hB.eigenvalues_pos j)).const_mul (w i j)
  have htarget : (∑ i, ∑ j, w i j *
      (hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) -
        hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) -
        (hA.1.eigenvalues i - hB.1.eigenvalues j))) =
      (A * (cfc Real.log A - cfc Real.log B)).trace.re - (A.trace.re - B.trace.re) := by
    have hnorm (i j : n) : w i j =
        ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      have hinner := hA.1.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply hB.1 i j
      dsimp only [w]
      rw [← star_eq_conjTranspose, hinner, Complex.normSq_eq_norm_sq]
    have h1 : RCLike.re (A * cfc Real.log A).trace =
        ∑ i, ∑ j, (hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i)) *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      simpa only [hA.1.mul_cfc, cfc_const_one ℝ B hB.1.isSelfAdjoint, Matrix.mul_one, mul_one] using
        hA.1.re_trace_cfc_mul_cfc hB.1 (fun x ↦ x * Real.log x) (fun _ ↦ 1)
    have h2 : RCLike.re (A * cfc Real.log B).trace =
        ∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      simpa only [cfc_id' ℝ A hA.1.isSelfAdjoint] using
        hA.1.re_trace_cfc_mul_cfc hB.1 (fun x ↦ x) Real.log
    have h3 : RCLike.re A.trace =
        ∑ i, ∑ j, hA.1.eigenvalues i *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      simpa only [cfc_const_one ℝ B hB.1.isSelfAdjoint, Matrix.mul_one,
        cfc_id' ℝ A hA.1.isSelfAdjoint, mul_one] using
        hA.1.re_trace_cfc_mul_cfc hB.1 (fun x ↦ x) (fun _ ↦ 1)
    have h4 : RCLike.re B.trace =
        ∑ i, ∑ j, hB.1.eigenvalues j *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      simpa only [cfc_const_one ℝ A hA.1.isSelfAdjoint, Matrix.one_mul,
        cfc_id' ℝ B hB.1.isSelfAdjoint, one_mul] using
        hA.1.re_trace_cfc_mul_cfc hB.1 (fun _ ↦ 1) (fun x ↦ x)
    change _ = RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace -
      (RCLike.re A.trace - RCLike.re B.trace)
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, h1, h2, h3, h4]
    simp_rw [hnorm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← htarget]
  exact hsum_lim.congr' hev.symm

private lemma relativeEntropy_add_le_of_posDef {A₁ A₂ B₁ B₂ : Matrix n n ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    ((A₁ + A₂) * (cfc Real.log (A₁ + A₂) - cfc Real.log (B₁ + B₂))).trace.re ≤
      (A₁ * (cfc Real.log A₁ - cfc Real.log B₁)).trace.re +
        (A₂ * (cfc Real.log A₂ - cfc Real.log B₂)).trace.re := by
  have hcont (A : Matrix n n ℂ) (hA : A.PosDef) (B : Matrix n n ℂ) (hB : B.PosDef)
      {T : ℝ} (hT : 0 ≤ T) :
      IntervalIntegrable (fun s : ℝ ↦ (s / (1 + s) ^ 2) * quadFormS A hA B hB s)
        MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_id (by fun_prop) fun s hs ↦
      pow_ne_zero 2 (by linarith [hs.1])) ?_
    refine ContinuousOn.congr ?_ (fun s _ ↦ quadFormS_eq_sum A hA B hB s)
    refine continuousOn_sum_finset (T := Set.Icc 0 T) _ fun i _ ↦
      continuousOn_sum_finset (T := Set.Icc 0 T) _ fun j _ ↦ ?_
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun s hs ↦
      (eig_denom_pos hA hB hs.1 i j).ne') continuousOn_const
  have hint_le : ∀ᶠ T : ℝ in atTop,
      (∫ s in (0 : ℝ)..T,
        (s / (1 + s) ^ 2) * quadFormS (A₁ + A₂) (hA₁.add hA₂) (B₁ + B₂) (hB₁.add hB₂) s) ≤
      (∫ s in (0 : ℝ)..T, (s / (1 + s) ^ 2) * quadFormS A₁ hA₁ B₁ hB₁ s) +
        (∫ s in (0 : ℝ)..T, (s / (1 + s) ^ 2) * quadFormS A₂ hA₂ B₂ hB₂ s) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [← intervalIntegral.integral_add (hcont A₁ hA₁ B₁ hB₁ hT) (hcont A₂ hA₂ B₂ hB₂ hT)]
    refine intervalIntegral.integral_mono_on hT
      (hcont (A₁ + A₂) (hA₁.add hA₂) (B₁ + B₂) (hB₁.add hB₂) hT)
      ((hcont A₁ hA₁ B₁ hB₁ hT).add (hcont A₂ hA₂ B₂ hB₂ hT)) fun s hs ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (quadFormS_add_le hA₁ hA₂ hB₁ hB₂ hs.1)
      (div_nonneg hs.1 (sq_nonneg _))
  have hbreg := le_of_tendsto_of_tendsto
    (tendsto_integral_quadFormS (hA₁.add hA₂) (hB₁.add hB₂))
    ((tendsto_integral_quadFormS hA₁ hB₁).add (tendsto_integral_quadFormS hA₂ hB₂))
    hint_le
  simp only [Matrix.trace_add, Complex.add_re] at hbreg
  linarith

private lemma posDefRelEnt_sum_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {A B : ι → Matrix n n ℂ} (hA : ∀ i ∈ s, (A i).PosDef) (hB : ∀ i ∈ s, (B i).PosDef) :
    ((∑ i ∈ s, A i) * (cfc Real.log (∑ i ∈ s, A i) - cfc Real.log (∑ i ∈ s, B i))).trace.re ≤
      ∑ i ∈ s, (A i * (cfc Real.log (A i) - cfc Real.log (B i))).trace.re := by
  classical
  have hsum_pd : ∀ {u : Finset ι} (hu : u.Nonempty) {F : ι → Matrix n n ℂ},
      (∀ i ∈ u, (F i).PosDef) → (∑ i ∈ u, F i).PosDef := by
    intro u hu F hF
    induction hu using Finset.Nonempty.cons_induction with
    | singleton x => simpa using hF x (Finset.mem_singleton_self x)
    | cons x v hxv hv ihv =>
      rw [Finset.sum_cons]
      exact (hF x (Finset.mem_cons_self x v)).add
        (ihv fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    have hAa := hA a (Finset.mem_cons_self a t)
    have hBa := hB a (Finset.mem_cons_self a t)
    have hAt_m : ∀ i ∈ t, (A i).PosDef := fun i hi ↦ hA i (Finset.mem_cons_of_mem hi)
    have hBt_m : ∀ i ∈ t, (B i).PosDef := fun i hi ↦ hB i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
    exact (relativeEntropy_add_le_of_posDef hAa (hsum_pd ht hAt_m) hBa
      (hsum_pd ht hBt_m)).trans (add_le_add le_rfl (ih hAt_m hBt_m))

end PosDefSubadditivity

section PartialTracePosDef

private lemma posDef_partialTraceRight {n m : Type*} [Finite n] [Fintype m] [Nonempty m]
    {M : Matrix (n × m) (n × m) ℂ} (hM : M.PosDef) : M.partialTraceRight.PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.posSemidef.partialTraceRight.isHermitian, fun x hx ↦ ?_⟩
  let w : m → n × m → ℂ := fun k p ↦ if p.2 = k then x p.1 else 0
  have hsum : star x ⬝ᵥ M.partialTraceRight *ᵥ x = ∑ k : m, star (w k) ⬝ᵥ M *ᵥ (w k) := by
    simp only [w, dotProduct, Matrix.mulVec, Matrix.partialTraceRight_apply, Fintype.sum_prod_type,
      Pi.star_apply, apply_ite star, star_zero]
    calc ∑ i : n, star (x i) * ∑ j : n, (∑ k : m, M (i, k) (j, k)) * x j
        = ∑ i : n, ∑ k : m, star (x i) * ∑ j : n, M (i, k) (j, k) * x j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ k : m, ∑ i : n, star (x i) * ∑ j : n, M (i, k) (j, k) * x j := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single k (fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ by
            simp [hb]) (by simp)]
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (by simp)]
          simp
  rw [hsum]
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hwk₀ : w k₀ ≠ 0 := by
    intro h0
    apply hx
    ext i
    simpa [w] using congrFun h0 (i, k₀)
  exact Finset.sum_pos' (fun k _ ↦ hM.posSemidef.dotProduct_mulVec_nonneg (w k))
    ⟨k₀, Finset.mem_univ k₀, Matrix.posDef_iff_dotProduct_mulVec.mp hM |>.2 hwk₀⟩

private lemma posDefRelEnt_smul_kronecker_inv_card {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c • (A ⊗ₖ ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)))) *
      (cfc Real.log (c • (A ⊗ₖ ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)))) -
        cfc Real.log (c • (B ⊗ₖ ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)))))).trace.re =
      c * (A * (cfc Real.log A - cfc Real.log B)).trace.re := by
  let τ : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • 1
  have hτ_pd : τ.PosDef := posDef_inv_card_smul_one
  have hτ_dm : τ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  have hc_log (M : Matrix n n ℂ) (hM : M.PosDef) :
      cfc Real.log ((c • M) ⊗ₖ τ) =
        (cfc Real.log M + Real.log c • 1) ⊗ₖ (1 : Matrix m m ℂ) +
          (1 : Matrix n n ℂ) ⊗ₖ cfc Real.log τ := by
    rw [(hM.smul hc).cfc_log_kronecker hτ_pd]
    congr 2
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    have hmul : c • M = (c • (1 : Matrix n n ℂ)) * M := by rw [smul_mul_assoc, Matrix.one_mul]
    have hcomm : Commute (c • (1 : Matrix n n ℂ)) M := (Commute.one_left M).smul_left c
    have hlog : cfc Real.log ((c • (1 : Matrix n n ℂ)) * M) =
        cfc Real.log (c • (1 : Matrix n n ℂ)) + cfc Real.log M :=
      CFC.log_mul_of_commute hcomm
        (isStrictlyPositive_iff_posDef.mpr (PosDef.one.smul hc))
        (isStrictlyPositive_iff_posDef.mpr hM)
    have hc1 : cfc Real.log (c • (1 : Matrix n n ℂ)) = Real.log c • (1 : Matrix n n ℂ) := by
      rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    rw [hmul, hlog, hc1, add_comm]
  have hsub_kron (X Y : Matrix n n ℂ) (Z : Matrix m m ℂ) :
      X ⊗ₖ Z - Y ⊗ₖ Z = (X - Y) ⊗ₖ Z := by
    ext p q; simp [kroneckerMap_apply, sub_mul]
  change ((c • (A ⊗ₖ τ)) * (cfc Real.log (c • (A ⊗ₖ τ)) - cfc Real.log (c • (B ⊗ₖ τ)))).trace.re = _
  rw [← smul_kronecker, ← smul_kronecker, hc_log A hA, hc_log B hB, add_sub_add_right_eq_sub,
    hsub_kron, add_sub_add_right_eq_sub, ← mul_kronecker_mul, Matrix.mul_one,
    smul_mul_assoc, smul_kronecker, Matrix.trace_smul, Matrix.trace_kronecker, hτ_dm.trace,
    mul_one, Complex.real_smul, Complex.re_ofReal_mul]

private lemma weylHeisenberg_twirl_sum {n : Type*} [Fintype n] [DecidableEq n]
    {d : ℕ} [NeZero d] (M : Matrix (n × ZMod d) (n × ZMod d) ℂ) :
    ∑ uv : ZMod d × ZMod d,
      ((1 : Matrix n n ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2) * M *
        ((1 : Matrix n n ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2)ᴴ =
      (d : ℂ) • (M.partialTraceRight ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply, Matrix.partialTraceRight_apply, Matrix.one_apply]
  have hterm (u v : ZMod d) :
      (((1 : Matrix n n ℂ) ⊗ₖ Matrix.weylHeisenberg u v) * M *
        ((1 : Matrix n n ℂ) ⊗ₖ Matrix.weylHeisenberg u v)ᴴ) (i₁, y₁) (i₂, y₂) =
      WeylHeisenberg.rootOfUnity ((y₁ - y₂) * v) * M (i₁, y₁ - u) (i₂, y₂ - u) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
      Matrix.one_apply, Matrix.weylHeisenberg_apply]
    have hinner (a : n) (b : ZMod d) :
        (∑ x : n, ∑ z : ZMod d,
          (if i₁ = x then (1 : ℂ) else 0) *
            (if y₁ = z + u then WeylHeisenberg.rootOfUnity (v * z) else 0) * M (x, z) (a, b)) =
        WeylHeisenberg.rootOfUnity (v * (y₁ - u)) * M (i₁, y₁ - u) (a, b) := by
      rw [Finset.sum_eq_single i₁ (fun x _ hx ↦ Finset.sum_eq_zero fun z _ ↦ by
        simp [hx.symm]) (by simp)]
      rw [Finset.sum_eq_single (y₁ - u) (fun z _ hz ↦ by
        have hne : y₁ ≠ z + u := fun h ↦ hz (eq_sub_of_add_eq h.symm)
        simp [hne]) (by simp)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single i₂ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [ha.symm]) (by simp)]
    rw [Finset.sum_eq_single (y₂ - u) (fun b _ hb ↦ by
      have hne : y₂ ≠ b + u := fun h ↦ hb (eq_sub_of_add_eq h.symm)
      simp [hne]) (by simp)]
    simp only [sub_add_cancel, ↓reduceIte, one_mul, WeylHeisenberg.rootOfUnity_star]
    rw [show WeylHeisenberg.rootOfUnity (v * (y₁ - u)) * M (i₁, y₁ - u) (i₂, y₂ - u) *
        WeylHeisenberg.rootOfUnity (-(v * (y₂ - u))) =
        (WeylHeisenberg.rootOfUnity (v * (y₁ - u)) *
          WeylHeisenberg.rootOfUnity (-(v * (y₂ - u)))) * M (i₁, y₁ - u) (i₂, y₂ - u) by ring,
      ← WeylHeisenberg.rootOfUnity_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hchar (a : ZMod d) :
      ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (a * v) = if a = 0 then (d : ℂ) else 0 := by
    have htr := Matrix.trace_weylHeisenberg (0 : ZMod d) a
    rw [Matrix.trace] at htr
    simpa only [Matrix.diag_apply, Matrix.weylHeisenberg_apply, add_zero, ↓reduceIte, true_and]
      using htr
  simp_rw [hchar (y₁ - y₂)]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [sub_self, ↓reduceIte, ← Finset.mul_sum, mul_one]
    congr 1
    exact (Equiv.subLeft y₁).sum_comp (fun z : ZMod d ↦ M (i₁, z) (i₂, z))
  · simp [hy, sub_ne_zero.mpr hy]

private lemma posDefRelEnt_partialTraceRight_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty m]
    {M N : Matrix (n × m) (n × m) ℂ} (hM : M.PosDef) (hN : N.PosDef) :
    (M.partialTraceRight * (cfc Real.log M.partialTraceRight -
      cfc Real.log N.partialTraceRight)).trace.re ≤
      (M * (cfc Real.log M - cfc Real.log N)).trace.re := by
  classical
  let d : ℕ := Fintype.card m
  have hd_pos : 0 < d := Fintype.card_pos
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  let _ : Nonempty (ZMod d) := ⟨0⟩
  let em : ZMod d ≃ m := Fintype.equivOfCardEq (ZMod.card d)
  let e : n × ZMod d ≃ n × m := Equiv.prodCongr (Equiv.refl n) em
  let M' : Matrix (n × ZMod d) (n × ZMod d) ℂ := M.submatrix e e
  let N' : Matrix (n × ZMod d) (n × ZMod d) ℂ := N.submatrix e e
  have hM' : M'.PosDef := hM.submatrix e.injective
  have hN' : N'.PosDef := hN.submatrix e.injective
  have hptr (X : Matrix (n × m) (n × m) ℂ) : (X.submatrix e e).partialTraceRight =
      X.partialTraceRight := by
    ext i j
    simp only [Matrix.partialTraceRight_apply, submatrix_apply, e, Equiv.prodCongr_apply]
    exact em.sum_comp (fun k ↦ X (i, k) (j, k))
  let W_e : Matrix (n × ZMod d) (n × m) ℂ := (1 : Matrix (n × m) (n × m) ℂ).submatrix e id
  have hW_e : W_eᴴ * W_e = 1 := by
    ext p q
    simp only [W_e, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm p)]
    · simp
    · intro r hr
      simp [show e r ≠ p from fun h ↦ hr (e.injective (by simpa using h))]
  have hsub_conj (X : Matrix (n × m) (n × m) ℂ) : X.submatrix e e = W_e * X * W_eᴴ := by
    ext p q; simp [W_e, Matrix.mul_apply, Matrix.one_apply]
  have hrel_eq : (M' * (cfc Real.log M' - cfc Real.log N')).trace.re =
      (M * (cfc Real.log M - cfc Real.log N)).trace.re := by
    have hE := relativeEntropy_conj_of_conjTranspose_mul_self hW_e M N
    rw [← hsub_conj M, ← hsub_conj N, Matrix.relativeEntropy_of_posDef hN',
      Matrix.relativeEntropy_of_posDef hN, EReal.coe_eq_coe_iff] at hE
    exact hE
  rw [← hptr M, ← hptr N, ← hrel_eq]
  let U : ZMod d × ZMod d → Matrix (n × ZMod d) (n × ZMod d) ℂ :=
    fun uv ↦ (1 : Matrix n n ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2
  have hU_iso (uv : ZMod d × ZMod d) : (U uv)ᴴ * U uv = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.weylHeisenberg_conjTranspose_mul_self, one_kronecker_one]
  have hU_iso' (uv : ZMod d × ZMod d) : U uv * (U uv)ᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.weylHeisenberg_mul_conjTranspose_self, one_kronecker_one]
  have hUX_pd {X : Matrix (n × ZMod d) (n × ZMod d) ℂ} (hX : X.PosDef) (uv : ZMod d × ZMod d) :
      (U uv * X * (U uv)ᴴ).PosDef := by
    have hinj : Function.Injective (U uv)ᴴ.mulVec := fun x y hxy ↦ by
      simpa [Matrix.mulVec_mulVec, hU_iso' uv] using congrArg (U uv).mulVec hxy
    simpa using hX.conjTranspose_mul_mul_same hinj
  have hsum_le := posDefRelEnt_sum_le (s := Finset.univ) Finset.univ_nonempty
    (fun uv _ ↦ hUX_pd hM' uv) (fun uv _ ↦ hUX_pd hN' uv)
  have hterm_eq (uv : ZMod d × ZMod d) :
      ((U uv * M' * (U uv)ᴴ) * (cfc Real.log (U uv * M' * (U uv)ᴴ) -
        cfc Real.log (U uv * N' * (U uv)ᴴ))).trace.re =
        (M' * (cfc Real.log M' - cfc Real.log N')).trace.re := by
    have hE := relativeEntropy_conj_of_conjTranspose_mul_self (hU_iso uv) M' N'
    rw [Matrix.relativeEntropy_of_posDef (hUX_pd hN' uv),
      Matrix.relativeEntropy_of_posDef hN', EReal.coe_eq_coe_iff] at hE
    exact hE
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card d,
    nsmul_eq_mul, Nat.cast_mul, ← sq] at hsum_le
  have htwirl (X : Matrix (n × ZMod d) (n × ZMod d) ℂ) :
      ∑ uv : ZMod d × ZMod d, U uv * X * (U uv)ᴴ =
        (d ^ 2 : ℝ) • (X.partialTraceRight ⊗ₖ ((Fintype.card (ZMod d) : ℝ)⁻¹ •
          (1 : Matrix (ZMod d) (ZMod d) ℂ))) := by
    rw [weylHeisenberg_twirl_sum X, ZMod.card d, kronecker_smul, smul_smul]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [sq, mul_assoc, mul_inv_cancel₀ hd_ne, mul_one, ← Complex.coe_smul, Complex.ofReal_natCast]
  have hd2_pos : 0 < (d : ℝ) ^ 2 := by positivity
  rw [htwirl M', htwirl N',
    posDefRelEnt_smul_kronecker_inv_card (posDef_partialTraceRight hM')
      (posDef_partialTraceRight hN') hd2_pos] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hd2_pos

end PartialTracePosDef

section GeneralPosSemidefDPI

private lemma ker_add_le_add {n : Type*} [Fintype n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ} (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (hker₁ : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin)
    (hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin) :
    LinearMap.ker (σ₁ + σ₂).mulVecLin ≤ LinearMap.ker (ρ₁ + ρ₂).mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hsum : star v ⬝ᵥ σ₁ *ᵥ v + star v ⬝ᵥ σ₂ *ᵥ v = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hv, dotProduct_zero]
  have h1 := hσ₁.dotProduct_mulVec_nonneg v
  have h2 := hσ₂.dotProduct_mulVec_nonneg v
  have hv₁ : v ∈ LinearMap.ker σ₁.mulVecLin :=
    LinearMap.mem_ker.mpr (hσ₁.dotProduct_mulVec_zero_iff.mp
      (le_antisymm ((le_add_of_nonneg_right h2).trans_eq hsum) h1))
  have hv₂ : v ∈ LinearMap.ker σ₂.mulVecLin :=
    LinearMap.mem_ker.mpr (hσ₂.dotProduct_mulVec_zero_iff.mp
      (le_antisymm ((le_add_of_nonneg_left h1).trans_eq hsum) h2))
  have hρv₁ := LinearMap.mem_ker.mp (hker₁ hv₁)
  have hρv₂ := LinearMap.mem_ker.mp (hker₂ hv₂)
  rw [mulVecLin_apply] at hρv₁ hρv₂
  rw [Matrix.add_mulVec, hρv₁, hρv₂, add_zero]

private lemma ker_map_le_of_isCPMap {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΦ : IsCPMap Φ)
    {ρ σ : Matrix n₁ n₁ ℂ} (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (Φ σ).mulVecLin ≤ LinearMap.ker (Φ ρ).mulVecLin := by
  obtain ⟨K, hK⟩ := isCPMap_iff_exists_kraus.mp hΦ
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hquad (M : Matrix n₁ n₁ ℂ) (s : n₁ × n₂) :
      star v ⬝ᵥ (K s * M * (K s)ᴴ) *ᵥ v = star ((K s)ᴴ *ᵥ v) ⬝ᵥ M *ᵥ ((K s)ᴴ *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    conv_rhs => rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
  have hsum : ∑ s : n₁ × n₂, star ((K s)ᴴ *ᵥ v) ⬝ᵥ σ *ᵥ ((K s)ᴴ *ᵥ v) = 0 := by
    have h0 : star v ⬝ᵥ (Φ σ) *ᵥ v = 0 := by rw [hv, dotProduct_zero]
    rwa [hK σ, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_congr rfl fun s _ ↦ hquad σ s] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    hσ.dotProduct_mulVec_nonneg ((K s)ᴴ *ᵥ v)).mp hsum
  rw [hK ρ, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_ker : (K s)ᴴ *ᵥ v ∈ LinearMap.ker σ.mulVecLin :=
    LinearMap.mem_ker.mpr (hσ.dotProduct_mulVec_zero_iff.mp (hall s hs))
  have hs_ρ := LinearMap.mem_ker.mp (hker hs_ker)
  rw [mulVecLin_apply] at hs_ρ
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hs_ρ, Matrix.mulVec_zero]

private lemma tendsto_posDefRelEnt_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun ε : ℝ ↦ ((ρ + (ε : ℂ) • 1) *
        (cfc Real.log (ρ + (ε : ℂ) • 1) - cfc Real.log (σ + (ε : ℂ) • 1))).trace.re)
      (𝓝[>] 0) (𝓝 ((ρ * (cfc Real.log ρ - cfc Real.log σ)).trace.re)) := by
  have hshift (M : Matrix n n ℂ) (hM : M.IsHermitian) (ε : ℝ) :
      M + (ε : ℂ) • 1 = cfc (fun x : ℝ ↦ x + ε) M := by
    have h1 : (ε : ℂ) • (1 : Matrix n n ℂ) = algebraMap ℝ (Matrix n n ℂ) ε := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [h1]
    conv_lhs => rw [← cfc_id (R := ℝ) M hM.isSelfAdjoint]
    rw [← cfc_add_const ε id M (M.finite_real_spectrum.continuousOn _) hM.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ by simp [add_comm]
  have hlog_shift (M : Matrix n n ℂ) (hM : M.IsHermitian) (ε : ℝ) :
      cfc Real.log (M + (ε : ℂ) • 1) = cfc (fun x : ℝ ↦ Real.log (x + ε)) M := by
    rw [hshift M hM ε, ← cfc_comp' Real.log (fun x : ℝ ↦ x + ε) M
      ((M.finite_real_spectrum.image _).continuousOn _)
      (M.finite_real_spectrum.continuousOn _) hM.isSelfAdjoint]
  have h1_lim : Tendsto (fun ε : ℝ ↦ ((ρ + (ε : ℂ) • 1) *
      cfc Real.log (ρ + (ε : ℂ) • 1)).trace.re) (𝓝[>] 0)
      (𝓝 ((ρ * cfc Real.log ρ).trace.re)) := by
    have heq (ε : ℝ) : ((ρ + (ε : ℂ) • 1) * cfc Real.log (ρ + (ε : ℂ) • 1)).trace.re =
        -(ρ + (ε : ℂ) • 1).vonNeumannEntropy := by
      have hherm : (ρ + (ε : ℂ) • 1).IsHermitian := by
        rw [Complex.coe_smul]
        exact hρ.1.add (isHermitian_one.smul (IsSelfAdjoint.all ε))
      rw [hherm.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
      change _ = - -(((ρ + (ε : ℂ) • 1) * cfc Real.log (ρ + (ε : ℂ) • 1)).trace.re)
      ring
    have h0 : -(ρ + ((0 : ℝ) : ℂ) • 1).vonNeumannEntropy = (ρ * cfc Real.log ρ).trace.re := by
      simp [hρ.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    simp_rw [heq, ← h0]
    have hcont : Continuous (fun ε : ℝ ↦ ρ + (ε : ℂ) • (1 : Matrix n n ℂ)) := by fun_prop
    have hherm (ε : ℝ) : (ρ + (ε : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
      rw [Complex.coe_smul]
      exact hρ.1.add (isHermitian_one.smul (IsSelfAdjoint.all ε))
    exact (((continuousOn_vonNeumannEntropy_isHermitian.comp_continuous hcont hherm).neg).tendsto
      0).mono_left nhdsWithin_le_nhds
  have h2_lim : Tendsto (fun ε : ℝ ↦ ((ρ + (ε : ℂ) • 1) *
      cfc Real.log (σ + (ε : ℂ) • 1)).trace.re) (𝓝[>] 0)
      (𝓝 ((ρ * cfc Real.log σ).trace.re)) := by
    have hexp (ε : ℝ) : ((ρ + (ε : ℂ) • 1) * cfc Real.log (σ + (ε : ℂ) • 1)).trace.re =
        ∑ i, ∑ j, (hρ.1.eigenvalues i + ε) * Real.log (hσ.1.eigenvalues j + ε) *
          ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      rw [hshift ρ hρ.1 ε, hlog_shift σ hσ.1 ε]
      simpa only [RCLike.re_eq_complex_re] using hρ.1.re_trace_cfc_mul_cfc hσ.1 _ _
    have h0 : (ρ * cfc Real.log σ).trace.re =
        ∑ i, ∑ j, hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j) *
          ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      simpa only [cfc_id' ℝ ρ hρ.1.isSelfAdjoint, RCLike.re_eq_complex_re] using
        hρ.1.re_trace_cfc_mul_cfc hσ.1 (fun x ↦ x) Real.log
    simp_rw [hexp, h0]
    refine tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_sum_finset Finset.univ fun j _ ↦ ?_
    by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ = 0
    · simp [hij]
    · rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hμ0 | hμ_pos
      · have hlam0 := hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij hμ0.symm
        rw [hlam0, ← hμ0]
        simp only [zero_add, zero_mul]
        have hnml : (fun ε : ℝ ↦ ε * Real.log ε *
            ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2) =
            fun ε ↦ (-Real.negMulLog ε) *
              ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
          ext ε; simp [Real.negMulLog]
        rw [hnml]
        have hlim :=
          ((Real.continuous_negMulLog.neg.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const
            (‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2)
        simpa using hlim
      · have hlim_a : Tendsto (fun ε : ℝ ↦ hρ.1.eigenvalues i + ε) (𝓝[>] 0)
            (𝓝 (hρ.1.eigenvalues i)) := by
          simpa using ((continuous_id.const_add (hρ.1.eigenvalues i)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        have hlim_b : Tendsto (fun ε : ℝ ↦ Real.log (hσ.1.eigenvalues j + ε)) (𝓝[>] 0)
            (𝓝 (Real.log (hσ.1.eigenvalues j))) := by
          have hadd : Tendsto (fun ε : ℝ ↦ hσ.1.eigenvalues j + ε) (𝓝[>] 0)
              (𝓝 (hσ.1.eigenvalues j)) := by
            simpa using ((continuous_id.const_add (hσ.1.eigenvalues j)).tendsto 0).mono_left
              nhdsWithin_le_nhds
          exact (Real.continuousAt_log hμ_pos.ne').tendsto.comp hadd
        exact (hlim_a.mul hlim_b).mul_const _
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] using h1_lim.sub h2_lim

/-- **Lindblad–Uhlmann Joint Subadditivity of Quantum Relative Entropy**: for positive semidefinite
matrices `ρ₁, ρ₂, σ₁, σ₂`,
`D(ρ₁ + ρ₂ ‖ σ₁ + σ₂) ≤ D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)`. -/
theorem relativeEntropy_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) :
    Matrix.relativeEntropy (ρ₁ + ρ₂) (σ₁ + σ₂) ≤
      Matrix.relativeEntropy ρ₁ σ₁ + Matrix.relativeEntropy ρ₂ σ₂ := by
  have hnot_bot (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
      Matrix.relativeEntropy A B ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hA.re_trace_sub_trace_le_relativeEntropy hB)
  by_cases hker₁ : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin
  · by_cases hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
    · have hker := ker_add_le_add hσ₁ hσ₂ hker₁ hker₂
      rw [Matrix.relativeEntropy_of_ker_le hker, Matrix.relativeEntropy_of_ker_le hker₁,
        Matrix.relativeEntropy_of_ker_le hker₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (((ρ₁ + ρ₂) + ((2 * ε : ℝ) : ℂ) • 1) *
            (cfc Real.log ((ρ₁ + ρ₂) + ((2 * ε : ℝ) : ℂ) • 1) -
              cfc Real.log ((σ₁ + σ₂) + ((2 * ε : ℝ) : ℂ) • 1))).trace.re ≤
          ((ρ₁ + (ε : ℂ) • 1) *
            (cfc Real.log (ρ₁ + (ε : ℂ) • 1) - cfc Real.log (σ₁ + (ε : ℂ) • 1))).trace.re +
          ((ρ₂ + (ε : ℂ) • 1) *
            (cfc Real.log (ρ₂ + (ε : ℂ) • 1) - cfc Real.log (σ₂ + (ε : ℂ) • 1))).trace.re := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hpd (M : Matrix n n ℂ) (hM : M.PosSemidef) : (M + (ε : ℂ) • 1).PosDef := by
          rw [Complex.coe_smul]
          exact (PosDef.one.smul hε).posSemidef_add hM
        have hsum_eq (M₁ M₂ : Matrix n n ℂ) :
            (M₁ + (ε : ℂ) • 1) + (M₂ + (ε : ℂ) • 1) = (M₁ + M₂) + ((2 * ε : ℝ) : ℂ) • 1 := by
          ext i j
          simp [Matrix.add_apply, Matrix.smul_apply]
          ring
        simpa only [hsum_eq] using
          relativeEntropy_add_le_of_posDef (hpd ρ₁ hρ₁) (hpd ρ₂ hρ₂) (hpd σ₁ hσ₁) (hpd σ₂ hσ₂)
      have hmul2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((continuous_id.const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using mul_pos zero_lt_two hε
      exact le_of_tendsto_of_tendsto
        ((tendsto_posDefRelEnt_add_smul_one (hρ₁.add hρ₂) (hσ₁.add hσ₂) hker).comp hmul2)
        ((tendsto_posDefRelEnt_add_smul_one hρ₁ hσ₁ hker₁).add
          (tendsto_posDefRelEnt_add_smul_one hρ₂ hσ₂ hker₂)) hev
    · rw [Matrix.relativeEntropy_of_not_ker_le hker₂,
        EReal.add_top_of_ne_bot (hnot_bot ρ₁ σ₁ hρ₁ hσ₁)]
      exact le_top
  · rw [Matrix.relativeEntropy_of_not_ker_le hker₁,
      EReal.top_add_of_ne_bot (hnot_bot ρ₂ σ₂ hρ₂ hσ₂)]
    exact le_top

private lemma posDefRelEnt_stinespring_add_smul_one {k n : Type*}
    [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    {W : Matrix k n ℂ} (hW : Wᴴ * W = 1) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (η : ℝ) :
    ((W * ρ * Wᴴ + (η : ℂ) • 1) *
      (cfc Real.log (W * ρ * Wᴴ + (η : ℂ) • 1) -
        cfc Real.log (W * σ * Wᴴ + (η : ℂ) • 1))).trace.re =
      ((ρ + (η : ℂ) • 1) *
        (cfc Real.log (ρ + (η : ℂ) • 1) - cfc Real.log (σ + (η : ℂ) • 1))).trace.re := by
  let M : Matrix k k ℂ := W * ρ * Wᴴ + (η : ℂ) • 1
  let N : Matrix k k ℂ := W * σ * Wᴴ + (η : ℂ) • 1
  let A : Matrix n n ℂ := ρ + (η : ℂ) • 1
  let B : Matrix n n ℂ := σ + (η : ℂ) • 1
  let P : Matrix k k ℂ := 1 - W * Wᴴ
  have hM : M.IsHermitian := by
    dsimp [M]
    simpa only [Complex.coe_smul] using
      (hρ.mul_mul_conjTranspose_same W).isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all η))
  have hN : N.IsHermitian := by
    dsimp [N]
    simpa only [Complex.coe_smul] using
      (hσ.mul_mul_conjTranspose_same W).isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all η))
  have hA : A.IsHermitian := by
    dsimp [A]
    simpa only [Complex.coe_smul] using
      hρ.isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all η))
  have hB : B.IsHermitian := by
    dsimp [B]
    simpa only [Complex.coe_smul] using
      hσ.isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all η))
  have hη1 : ((η : ℂ) • (1 : Matrix k k ℂ)).IsHermitian := by
    rw [Complex.coe_smul]; exact isHermitian_one.smul (IsSelfAdjoint.all η)
  have hintW (X : Matrix n n ℂ) : (W * X * Wᴴ + (η : ℂ) • 1) * W = W * (X + (η : ℂ) • 1) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (W * X) Wᴴ W, hW, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hintP (X : Matrix n n ℂ) :
      (W * X * Wᴴ + (η : ℂ) • 1) * P = P * ((η : ℂ) • (1 : Matrix k k ℂ)) := by
    have hW_P : Wᴴ * P = 0 := by
      dsimp [P]; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul,
        sub_self]
    rw [Matrix.add_mul, Matrix.mul_assoc (W * X) Wᴴ P, hW_P, Matrix.mul_zero, zero_add,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hMW := hM.cfc_mul_eq_mul_cfc hA (hintW ρ) Real.log
  have hNW := hN.cfc_mul_eq_mul_cfc hB (hintW σ) Real.log
  have hMP := hM.cfc_mul_eq_mul_cfc hη1 (hintP ρ) Real.log
  have hNP := hN.cfc_mul_eq_mul_cfc hη1 (hintP σ) Real.log
  have hdiffP : (cfc Real.log M - cfc Real.log N) * P = 0 := by
    rw [Matrix.sub_mul, hMP, hNP, sub_self]
  have hdiff : cfc Real.log M - cfc Real.log N =
      W * (cfc Real.log A - cfc Real.log B) * Wᴴ := by
    have h1 : cfc Real.log M - cfc Real.log N =
        (cfc Real.log M - cfc Real.log N) * (W * Wᴴ) := by
      simpa only [P, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] using hdiffP
    rw [h1, ← Matrix.mul_assoc, Matrix.sub_mul, hMW, hNW, ← Matrix.mul_sub]
  have hWMW : Wᴴ * M * W = A := by
    rw [Matrix.mul_assoc Wᴴ M W, hintW ρ, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  change (M * (cfc Real.log M - cfc Real.log N)).trace.re =
    (A * (cfc Real.log A - cfc Real.log B)).trace.re
  congr 1
  rw [hdiff, ← Matrix.mul_assoc M, Matrix.trace_mul_cycle M (W * _) Wᴴ,
    ← Matrix.mul_assoc (Wᴴ * M) W, hWMW]

/-- **Quantum Data Processing Inequality (Lindblad–Uhlmann)**: every quantum channel `Λ`
contracts Umegaki quantum relative entropy on positive semidefinite operators:
`D(Λ ρ ‖ Λ σ) ≤ D(ρ ‖ σ)`. -/
theorem IsQuantumChannel.relativeEntropy_le {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Λ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hΛ : IsQuantumChannel Λ)
    {ρ σ : Matrix n₁ n₁ ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (Λ ρ) (Λ σ) ≤ Matrix.relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty n₁ with hn₁ | hn₁
  · rw [Subsingleton.elim ρ 0, Subsingleton.elim σ 0, map_zero, Matrix.relativeEntropy_zero_left,
      Matrix.relativeEntropy_zero_left]
  · have : Nonempty n₂ := hΛ.nonempty
    by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
    · have hkerΛ := ker_map_le_of_isCPMap hΛ.isCPMap hσ hker
      rw [Matrix.relativeEntropy_of_ker_le hkerΛ, Matrix.relativeEntropy_of_ker_le hker,
        EReal.coe_le_coe_iff]
      obtain ⟨W, hW, hSt⟩ := hΛ.exists_isometry_partialTraceRight
      let c : ℝ := Fintype.card (n₁ × n₂)
      have hc_pos : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
      have hev : ∀ᶠ η : ℝ in 𝓝[>] 0,
          ((Λ ρ + ((c * η : ℝ) : ℂ) • 1) *
            (cfc Real.log (Λ ρ + ((c * η : ℝ) : ℂ) • 1) -
              cfc Real.log (Λ σ + ((c * η : ℝ) : ℂ) • 1))).trace.re ≤
          ((ρ + (η : ℂ) • 1) *
            (cfc Real.log (ρ + (η : ℂ) • 1) - cfc Real.log (σ + (η : ℂ) • 1))).trace.re := by
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        have hpdW (X : Matrix n₁ n₁ ℂ) (hX : X.PosSemidef) :
            (W * X * Wᴴ + (η : ℂ) • 1).PosDef := by
          rw [Complex.coe_smul]
          exact (PosDef.one.smul hη).posSemidef_add (hX.mul_mul_conjTranspose_same W)
        have hptr_eq (X : Matrix n₁ n₁ ℂ) :
            (W * X * Wᴴ + (η : ℂ) • 1).partialTraceRight = Λ X + ((c * η : ℝ) : ℂ) • 1 := by
          rw [Matrix.partialTraceRight_add, ← hSt X, Matrix.partialTraceRight_smul,
            Matrix.partialTraceRight_one, smul_smul, mul_comm]
          simp [c]
        have hineq := posDefRelEnt_partialTraceRight_le (hpdW ρ hρ) (hpdW σ hσ)
        rwa [hptr_eq ρ, hptr_eq σ, posDefRelEnt_stinespring_add_smul_one hW hρ hσ η] at hineq
      have hmulc : Tendsto (fun η : ℝ ↦ c * η) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using ((continuous_id.const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) using mul_pos hc_pos hη
      exact le_of_tendsto_of_tendsto
        ((tendsto_posDefRelEnt_add_smul_one (hΛ.posSemidef hρ) (hΛ.posSemidef hσ)
          hkerΛ).comp hmulc)
        (tendsto_posDefRelEnt_add_smul_one hρ hσ hker) hev
    · rw [Matrix.relativeEntropy_of_not_ker_le hker]
      exact le_top

private def partialTraceRightLinearMap (n m : Type*) [Fintype m] :
    Matrix (n × m) (n × m) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := Matrix.partialTraceRight
  map_add' := Matrix.partialTraceRight_add
  map_smul' c X := by simp [Matrix.partialTraceRight_smul]

private lemma isQuantumChannel_partialTraceRight (n m : Type*) [Fintype n] [Fintype m] :
    IsQuantumChannel (partialTraceRightLinearMap n m) := by
  classical
  refine isQuantumChannel_iff.mpr
    ⟨isCPMap_iff_choiMatrix_posSemidef.mpr ?_, Matrix.trace_partialTraceRight⟩
  let u : m → (n × m) × n → ℂ := fun k p ↦ if p.1.1 = p.2 ∧ p.1.2 = k then 1 else 0
  have hchoi :
      choiMatrix (partialTraceRightLinearMap n m) = ∑ k : m, vecMulVec (u k) (star (u k)) := by
    ext ⟨⟨i₁, k₁⟩, a⟩ ⟨⟨i₂, k₂⟩, b⟩
    simp only [choiMatrix_apply, partialTraceRightLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.partialTraceRight_apply, Matrix.single_apply, Prod.mk.injEq, Matrix.sum_apply,
      vecMulVec_apply, Pi.star_apply, u]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁ (fun k _ hne ↦ by simp [hne.symm]) (by simp)]
      rw [Finset.sum_eq_single k₁ (fun k _ hne ↦ by simp [hne.symm]) (by simp)]
      by_cases ha : i₁ = a <;> by_cases hb : i₂ = b <;> simp [ha, hb]
    · have hL : (∑ k : m, if (i₁ = a ∧ k₁ = k) ∧ (i₂ = b ∧ k₂ = k) then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases h1 : k₁ = k
          · subst h1; simp [Ne.symm hk]
          · simp [h1]
      have hR : (∑ k : m, (if i₁ = a ∧ k₁ = k then (1 : ℂ) else 0) *
          star (if i₂ = b ∧ k₂ = k then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases h1 : k₁ = k
          · subst h1; simp [Ne.symm hk]
          · simp [h1]
      rw [hL, hR]
  rw [hchoi]
  exact posSemidef_sum _ fun k _ ↦ posSemidef_vecMulVec_self_star (u k)

private def kroneckerRightLinearMap (n : Type*) {m : Type*} (τ : Matrix m m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun X := X ⊗ₖ τ
  map_add' X Y := add_kronecker X Y τ
  map_smul' c X := by simp [smul_kronecker]

private lemma isQuantumChannel_kroneckerRight (n : Type*) [Fintype n] {m : Type*} [Fintype m]
    {τ : Matrix m m ℂ} (hτ : τ.IsDensityMatrix) :
    IsQuantumChannel (kroneckerRightLinearMap n τ) := by
  classical
  refine isQuantumChannel_iff.mpr
    ⟨isCPMap_iff_choiMatrix_posSemidef.mpr ?_, fun X ↦ ?_⟩
  · let e : (n × n) × m ≃ n × (n × m) :=
      { toFun p := (p.1.1, (p.1.2, p.2))
        invFun q := ((q.1, q.2.1), q.2.2)
        left_inv _ := rfl
        right_inv _ := rfl }
    let v : n × n → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
    have hchoi : choiMatrix (kroneckerRightLinearMap n τ) =
        (vecMulVec v (star v) ⊗ₖ τ).submatrix e.symm e.symm := by
      ext ⟨i₁, ⟨j₁, k₁⟩⟩ ⟨i₂, ⟨j₂, k₂⟩⟩
      simp only [choiMatrix_apply, kroneckerRightLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        kroneckerMap_apply, Matrix.single_apply, submatrix_apply, e, Equiv.coe_fn_symm_mk,
        vecMulVec_apply, Pi.star_apply, v]
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
    rw [hchoi]
    exact ((posSemidef_vecMulVec_self_star v).kronecker hτ.posSemidef).submatrix e.symm
  · simp [kroneckerRightLinearMap, Matrix.trace_kronecker, hτ.trace]

/-- Tensoring both arguments with a fixed density matrix leaves quantum relative entropy unchanged:
`D(ρ ⊗ₖ τ ‖ σ ⊗ₖ τ) = D(ρ ‖ σ)`. -/
theorem relativeEntropy_kronecker_of_isDensityMatrix {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {ρ σ : Matrix n n ℂ} {τ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hτ : τ.IsDensityMatrix) :
    Matrix.relativeEntropy (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = Matrix.relativeEntropy ρ σ := by
  apply le_antisymm
  · exact (isQuantumChannel_kroneckerRight n hτ).relativeEntropy_le hρ hσ
  · have hle := (isQuantumChannel_partialTraceRight n m).relativeEntropy_le
      (hρ.kronecker hτ.posSemidef) (hσ.kronecker hτ.posSemidef)
    simpa only [partialTraceRightLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.partialTraceRight_kronecker, hτ.trace, one_smul] using hle

end GeneralPosSemidefDPI

end LindbladUhlmann

end QuantumInformation
