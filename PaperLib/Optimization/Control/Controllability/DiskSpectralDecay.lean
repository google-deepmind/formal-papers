module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Hermitian
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Open-Unit-Disk Spectral Radius and Stable Generalized-Eigenspace Decay

This module defines the open-unit-disk spectral radius `Matrix.spectralRadiusInOpenUnitDisk` of a
complex square matrix `A : Matrix n n ℂ` and establishes sharp R-linear power decay along the sum
of maximal generalized eigenspaces associated with eigenvalues strictly inside the open unit disk
under standard Lean axioms, even when `A` also possesses eigenvalues on or outside the unit circle:

1. **Open-unit-disk spectral radius**: `Matrix.spectralRadiusInOpenUnitDisk` together with
   nonnegativity (`Matrix.spectralRadiusInOpenUnitDisk_nonneg`), strict sub-unity bound
   (`Matrix.spectralRadiusInOpenUnitDisk_lt_one`), individual eigenvalue upper bound
   (`Matrix.norm_le_spectralRadiusInOpenUnitDisk`), and agreement with the full spectral radius
   `(spectralRadius ℂ A).toReal` when `A ^ k → 0`
   (`Matrix.spectralRadiusInOpenUnitDisk_eq_sSup_spectrum_of_tendsto_pow_zero`,
   `Matrix.spectralRadiusInOpenUnitDisk_eq_of_isComplexSchurStable`).
2. **Exponential power decay on the stable generalized eigenspace**: for every rate
   `γ > spectralRadiusInOpenUnitDisk A`, R-linear `O(γ ^ k)` bounds for `(A ^ k) *ᵥ v` in both
   the supremum norm (`Matrix.exists_pow_mulVec_bound_on_stable_genEigenspace`) and the Euclidean
   `PiLp 2` norm (`Matrix.exists_pow_toLp_two_mulVec_bound_on_stable_genEigenspace`), as well as
   `O(γ ^ k)` Euclidean operator-norm bounds for matrix products `(A ^ k) * M` whose columns lie
   in the open-unit-disk generalized eigenspace
   (`Matrix.exists_l2_opNorm_pow_mul_bound_of_col_mem_stable_genEigenspace`,
   `Matrix.exists_l2_opNorm_pow_mul_bound_of_mulVec_mem_stable_genEigenspace`), accompanied by an
   explicit two-dimensional complex witness
   (`Matrix.spectralRadiusInOpenUnitDisk_diagonal_fin_two_witness`).

## Main declarations

- `Matrix.spectralRadiusInOpenUnitDisk`, `Matrix.spectralRadiusInOpenUnitDisk_def`,
  `Matrix.spectralRadiusInOpenUnitDisk_nonneg`, `Matrix.spectralRadiusInOpenUnitDisk_lt_one`,
  `Matrix.norm_le_spectralRadiusInOpenUnitDisk`,
  `Matrix.spectralRadiusInOpenUnitDisk_eq_sSup_spectrum_of_tendsto_pow_zero`,
  `Matrix.spectralRadiusInOpenUnitDisk_eq_of_isComplexSchurStable`.
- `Matrix.exists_pow_mulVec_bound_on_stable_genEigenspace`,
  `Matrix.exists_pow_toLp_two_mulVec_bound_on_stable_genEigenspace`,
  `Matrix.exists_l2_opNorm_pow_mul_bound_of_col_mem_stable_genEigenspace`,
  `Matrix.exists_l2_opNorm_pow_mul_bound_of_mulVec_mem_stable_genEigenspace`,
  `Matrix.spectralRadiusInOpenUnitDisk_diagonal_fin_two_witness`.

## References

* Chun-Yueh Chiang, Hung-Yuan Fan, *An efficient iteration for the extremal solutions of
  discrete-time algebraic Riccati equations*, arXiv:2111.08923 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix NNReal ENNReal

namespace Matrix

/-! ### 1. Open-unit-disk spectral radius and basic bounds -/

section DiskSpectralRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **open-unit-disk spectral radius** `Matrix.spectralRadiusInOpenUnitDisk A` of a complex
square matrix `A : Matrix n n ℂ`, defined as the supremum of `0` and `‖lam‖` over all eigenvalues
`lam ∈ spectrum ℂ A` lying strictly inside the open unit disk `‖lam‖ < 1`. -/
noncomputable def spectralRadiusInOpenUnitDisk (A : Matrix n n ℂ) : ℝ :=
  sSup ({0} ∪ (norm '' {lam ∈ spectrum ℂ A | ‖lam‖ < 1}))

/-- Definitional unfolding of `Matrix.spectralRadiusInOpenUnitDisk`. -/
theorem spectralRadiusInOpenUnitDisk_def (A : Matrix n n ℂ) :
    spectralRadiusInOpenUnitDisk A =
      sSup ({0} ∪ (norm '' {lam ∈ spectrum ℂ A | ‖lam‖ < 1})) := by rfl

private lemma finite_spectrum_complex_matrix (A : Matrix n n ℂ) : (spectrum ℂ A).Finite := by
  have heq : spectrum ℂ A = {lam : ℂ | Module.End.HasEigenvalue A.mulVecLin lam} := by
    ext lam
    change lam ∈ spectrum ℂ A ↔ Module.End.HasEigenvalue A.mulVecLin lam
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Module.End.hasEigenvalue_iff,
      Submodule.ne_bot_iff]
    exact ⟨fun ⟨v, hv, hAv⟩ ↦ ⟨v, Module.End.mem_eigenspace_iff.mpr hAv, hv⟩,
      fun ⟨v, hvm, hv⟩ ↦ ⟨v, hv, Module.End.mem_eigenspace_iff.mp hvm⟩⟩
  rw [heq]
  exact Module.End.finite_hasEigenvalue A.mulVecLin

private lemma finite_diskSpectrumSet (A : Matrix n n ℂ) :
    ({0} ∪ (norm '' {lam ∈ spectrum ℂ A | ‖lam‖ < 1}) : Set ℝ).Finite := by
  refine Set.Finite.union (Set.finite_singleton 0) ?_
  have hsub : {lam : ℂ | lam ∈ spectrum ℂ A ∧ ‖lam‖ < 1} ⊆ spectrum ℂ A := fun _ h ↦ h.1
  exact ((finite_spectrum_complex_matrix A).subset hsub).image norm

private lemma spectralRadiusInOpenUnitDisk_mem (A : Matrix n n ℂ) :
    spectralRadiusInOpenUnitDisk A ∈
      ({0} ∪ (norm '' {lam ∈ spectrum ℂ A | ‖lam‖ < 1}) : Set ℝ) := by
  classical
  let S : Set ℝ := {0} ∪ (norm '' {lam ∈ spectrum ℂ A | ‖lam‖ < 1})
  have hfin := finite_diskSpectrumSet A
  let fs : Finset ℝ := hfin.toFinset
  have hne : fs.Nonempty := ⟨0, hfin.mem_toFinset.mpr (Or.inl rfl)⟩
  obtain ⟨m, hm_fs, hsup_eq⟩ := fs.exists_mem_eq_sup' hne id
  have hm_mem : m ∈ S := hfin.mem_toFinset.mp hm_fs
  have hm_eq : sSup S = m := le_antisymm
    (csSup_le ⟨0, Or.inl rfl⟩ fun x hx ↦
      (fs.le_sup' id (hfin.mem_toFinset.mpr hx)).trans_eq hsup_eq)
    (le_csSup hfin.bddAbove hm_mem)
  rw [spectralRadiusInOpenUnitDisk_def]
  change sSup S ∈ S
  rwa [hm_eq]

/-- `Matrix.spectralRadiusInOpenUnitDisk A` is always nonnegative. -/
theorem spectralRadiusInOpenUnitDisk_nonneg (A : Matrix n n ℂ) :
    0 ≤ spectralRadiusInOpenUnitDisk A := by
  rw [spectralRadiusInOpenUnitDisk_def]
  exact le_csSup (finite_diskSpectrumSet A).bddAbove (Or.inl rfl)

/-- Because `spectrum ℂ A` is finite, `Matrix.spectralRadiusInOpenUnitDisk A` is strictly less
than `1` for every `A : Matrix n n ℂ`. -/
theorem spectralRadiusInOpenUnitDisk_lt_one (A : Matrix n n ℂ) :
    spectralRadiusInOpenUnitDisk A < 1 := by
  rcases spectralRadiusInOpenUnitDisk_mem A with h0 | ⟨lam, ⟨_, hlt⟩, heq⟩
  · rw [Set.mem_singleton_iff.mp h0]; exact zero_lt_one
  · rwa [← heq]

/-- Every eigenvalue `lam ∈ spectrum ℂ A` with `‖lam‖ < 1` satisfies
`‖lam‖ ≤ spectralRadiusInOpenUnitDisk A`. -/
theorem norm_le_spectralRadiusInOpenUnitDisk {A : Matrix n n ℂ} {lam : ℂ}
    (hmem : lam ∈ spectrum ℂ A) (hlt : ‖lam‖ < 1) :
    ‖lam‖ ≤ spectralRadiusInOpenUnitDisk A := by
  rw [spectralRadiusInOpenUnitDisk_def]
  exact le_csSup (finite_diskSpectrumSet A).bddAbove (Or.inr ⟨lam, ⟨hmem, hlt⟩, rfl⟩)

/-- When `A ^ k → 0` as `k → ∞` (complex Schur stability), every eigenvalue of `A` has norm
strictly less than `1`, so `spectralRadiusInOpenUnitDisk A` equals
`sSup ({0} ∪ (norm '' spectrum ℂ A))`. -/
theorem spectralRadiusInOpenUnitDisk_eq_sSup_spectrum_of_tendsto_pow_zero
    {A : Matrix n n ℂ} (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) :
    spectralRadiusInOpenUnitDisk A = sSup ({0} ∪ (norm '' spectrum ℂ A)) := by
  have hspec :=
    isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp (isComplexSchurStable_iff.mpr hA)
  rw [spectralRadiusInOpenUnitDisk_def]
  have hset : {lam ∈ spectrum ℂ A | ‖lam‖ < 1} = spectrum ℂ A :=
    Set.ext fun lam ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hspec lam h⟩⟩
  rw [hset]

/-- When `A ^ k → 0` as `k → ∞` (complex Schur stability), `spectralRadiusInOpenUnitDisk A`
coincides with `(spectralRadius ℂ A).toReal`. -/
theorem spectralRadiusInOpenUnitDisk_eq_of_isComplexSchurStable
    {A : Matrix n n ℂ} (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) :
    spectralRadiusInOpenUnitDisk A = (spectralRadius ℂ A).toReal := by
  have hspec :=
    isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp (isComplexSchurStable_iff.mpr hA)
  let ρ : ℝ≥0 := ⟨spectralRadiusInOpenUnitDisk A, spectralRadiusInOpenUnitDisk_nonneg A⟩
  have hsr_le : spectralRadius ℂ A ≤ (ρ : ℝ≥0∞) := by
    rw [spectralRadius]
    refine iSup₂_le fun lam hlam ↦ ENNReal.coe_le_coe.mpr ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hlam
    rcases hlam with hmem | h0
    · exact_mod_cast norm_le_spectralRadiusInOpenUnitDisk hmem (hspec lam hmem)
    · rw [Set.mem_singleton_iff.mp h0, nnNorm_zero]; exact zero_le
  have hsr_ne_top : spectralRadius ℂ A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hsr_le
  refine le_antisymm ?_ ?_
  · rcases spectralRadiusInOpenUnitDisk_mem A with h0 | ⟨lam, ⟨hlam, _⟩, heq⟩
    · rw [Set.mem_singleton_iff.mp h0]; exact ENNReal.toReal_nonneg
    · rw [← heq]
      have hq : lam ∈ quasispectrum ℂ A := by
        rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hlam
      have hle_sr : (‖lam‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A :=
        le_biSup (fun x ↦ (‖x‖₊ : ℝ≥0∞)) hq
      have htr := ENNReal.toReal_mono hsr_ne_top hle_sr
      rwa [ENNReal.coe_toReal, coe_nnNorm] at htr
  · have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hsr_le
    rwa [ENNReal.coe_toReal] at htr

/-! ### 2. Exponential power decay on the open-unit-disk generalized eigenspace -/

private lemma sub_smul_end_pow_apply (A : Matrix n n ℂ) (lam : ℂ) (k : ℕ) (x : n → ℂ) :
    (((A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ k) x) =
      ((A - lam • 1) ^ k) *ᵥ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have happ : (((A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ (k + 1)) x) =
        (A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ)))
          (((A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ k) x) := by
      rw [pow_succ']; rfl
    rw [happ, ih, pow_succ', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      sub_mulVec, smul_mulVec, ← mulVec_mulVec]
    rfl

private lemma mem_spectrum_of_mem_maxGenEigenspace_ne_zero {A : Matrix n n ℂ} {lam : ℂ}
    {w : n → ℂ} (hw : w ∈ Module.End.maxGenEigenspace A.mulVecLin lam) (hw_ne : w ≠ 0) :
    lam ∈ spectrum ℂ A := by
  obtain ⟨m₀, hm₀⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin lam w).mp hw
  have hMw : ((A - lam • 1) ^ m₀) *ᵥ w = 0 := by rwa [← sub_smul_end_pow_apply]
  by_contra hnot
  rw [spectrum.mem_iff, not_not] at hnot
  have hunit_sub : IsUnit (A - lam • 1) := by
    rw [show A - lam • 1 = -(algebraMap ℂ (Matrix n n ℂ) lam - A) by
      rw [Algebra.algebraMap_eq_smul_one]; abel]
    exact hnot.neg
  obtain ⟨u, hu⟩ := hunit_sub.pow m₀
  have hinv : (↑u⁻¹ : Matrix n n ℂ) * ((A - lam • 1) ^ m₀) = 1 := by
    rw [← hu]; exact Units.inv_mul u
  refine hw_ne ?_
  calc w = 1 *ᵥ w := (one_mulVec w).symm
    _ = ((↑u⁻¹ : Matrix n n ℂ) * ((A - lam • 1) ^ m₀)) *ᵥ w := by rw [hinv]
    _ = (↑u⁻¹ : Matrix n n ℂ) *ᵥ (((A - lam • 1) ^ m₀) *ᵥ w) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hMw, mulVec_zero]

private lemma exists_bound_choose_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (j : ℕ) :
    ∃ B > 0, ∀ k : ℕ, (k.choose j : ℝ) * q ^ (k - j) ≤ B := by
  have hlim_shift : Tendsto (fun m : ℕ ↦ ((m + j).choose j : ℝ) * q ^ m) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun m : ℕ ↦ ((j + 1 : ℝ) ^ j) * ((m + 1 : ℝ) ^ j * q ^ m))
        atTop (𝓝 0) := by
      by_cases hq_zero : q = 0
      · subst hq_zero
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with m hm; simp [zero_pow hm]
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
        have hbase := (tendsto_pow_const_mul_const_pow_of_lt_one j hq0 hq1).comp
          (tendsto_add_atTop_nat 1)
        have hmul := (hbase.const_mul q⁻¹).const_mul ((j + 1 : ℝ) ^ j)
        simp only [mul_zero] at hmul
        refine hmul.congr fun m ↦ ?_
        dsimp only [Function.comp_def]
        push_cast
        calc ((j : ℝ) + 1) ^ j * (q⁻¹ * (((m : ℝ) + 1) ^ j * q ^ (m + 1)))
            = ((j : ℝ) + 1) ^ j * (((m : ℝ) + 1) ^ j * ((q⁻¹ * q) * q ^ m)) := by
                rw [pow_succ']; ring
          _ = ((j : ℝ) + 1) ^ j * (((m : ℝ) + 1) ^ j * q ^ m) := by
                rw [inv_mul_cancel₀ hq_pos.ne', one_mul]
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) hpow_lim
    have hch_nat : (m + j).choose j ≤ (m + j) ^ j :=
      Nat.choose_eq_descFactorial_div_factorial (m + j) j ▸
        (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow (m + j) j)
    have hmj_le : (m + j : ℝ) ≤ (j + 1 : ℝ) * (m + 1 : ℝ) := by
      exact_mod_cast (show m + j ≤ (j + 1) * (m + 1) by nlinarith)
    have hpow_le : ((m + j).choose j : ℝ) ≤ (j + 1 : ℝ) ^ j * (m + 1 : ℝ) ^ j := by
      calc ((m + j).choose j : ℝ)
          ≤ ((m + j : ℕ) : ℝ) ^ j := by exact_mod_cast hch_nat
        _ = (m + j : ℝ) ^ j := by push_cast; rfl
        _ ≤ ((j + 1 : ℝ) * (m + 1 : ℝ)) ^ j := by gcongr
        _ = (j + 1 : ℝ) ^ j * (m + 1 : ℝ) ^ j := mul_pow _ _ _
    calc ((m + j).choose j : ℝ) * q ^ m
        ≤ ((j + 1 : ℝ) ^ j * (m + 1 : ℝ) ^ j) * q ^ m := by gcongr
      _ = (j + 1 : ℝ) ^ j * ((m + 1 : ℝ) ^ j * q ^ m) := by ring
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim_shift 1 zero_lt_one
  let K := M + j
  let B : ℝ := 1 + ∑ r ∈ Finset.range K, |(r.choose j : ℝ) * q ^ (r - j)|
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range K, |(r.choose j : ℝ) * q ^ (r - j)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B, by dsimp [B]; linarith, fun k ↦ ?_⟩
  by_cases hk : k < K
  · have hle_sum := Finset.single_le_sum (f := fun r : ℕ ↦ |(r.choose j : ℝ) * q ^ (r - j)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk)
    dsimp [B]; linarith [le_abs_self ((k.choose j : ℝ) * q ^ (k - j))]
  · have hkj : j ≤ k := by omega
    have hdist := hM (k - j) (by omega)
    rw [Nat.sub_add_cancel hkj, Real.dist_0_eq_abs] at hdist
    have h1 : (k.choose j : ℝ) * q ^ (k - j) ≤ 1 := (le_abs_self _).trans hdist.le
    dsimp [B]; linarith

/-- **Exponential decay on the open-unit-disk generalized eigenspace**: for every
`A : Matrix n n ℂ`, every vector
`v ∈ ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam`, and every
rate `γ : ℝ` satisfying `spectralRadiusInOpenUnitDisk A < γ`, there exists `C > 0` such that
`‖(A ^ k) *ᵥ v‖ ≤ C * γ ^ k` for all `k : ℕ`. -/
theorem exists_pow_mulVec_bound_on_stable_genEigenspace {A : Matrix n n ℂ} {v : n → ℂ}
    (hv : v ∈ ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam)
    {γ : ℝ} (hγ : spectralRadiusInOpenUnitDisk A < γ) :
    ∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ v‖ ≤ C * γ ^ k := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (spectralRadiusInOpenUnitDisk_nonneg A) hγ
  have hzero : ∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ (0 : n → ℂ)‖ ≤ C * γ ^ k :=
    ⟨1, zero_lt_one, fun k ↦ by simp only [mulVec_zero, norm_zero, one_mul]; positivity⟩
  have hadd : ∀ x y : n → ℂ,
      (∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ x‖ ≤ C * γ ^ k) →
      (∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ y‖ ≤ C * γ ^ k) →
      (∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ (x + y)‖ ≤ C * γ ^ k) := by
    rintro x y ⟨C₁, hC₁, hx⟩ ⟨C₂, hC₂, hy⟩
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun k ↦ ?_⟩
    calc ‖(A ^ k) *ᵥ (x + y)‖
        = ‖(A ^ k) *ᵥ x + (A ^ k) *ᵥ y‖ := by rw [mulVec_add]
      _ ≤ ‖(A ^ k) *ᵥ x‖ + ‖(A ^ k) *ᵥ y‖ := norm_add_le _ _
      _ ≤ C₁ * γ ^ k + C₂ * γ ^ k := add_le_add (hx k) (hy k)
      _ = (C₁ + C₂) * γ ^ k := by ring
  refine Submodule.iSup_induction _
    (motive := fun w ↦ ∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ w‖ ≤ C * γ ^ k)
    hv (fun lam w hw ↦ ?_) hzero hadd
  refine Submodule.iSup_induction _
    (motive := fun w ↦ ∃ C > 0, ∀ k : ℕ, ‖(A ^ k) *ᵥ w‖ ≤ C * γ ^ k)
    hw (fun hlam u hu ↦ ?_) hzero hadd
  by_cases hu_zero : u = 0
  · subst hu_zero; exact hzero
  · have hlam_lt_γ : ‖lam‖ < γ := lt_of_le_of_lt
      (norm_le_spectralRadiusInOpenUnitDisk
        (mem_spectrum_of_mem_maxGenEigenspace_ne_zero hu hu_zero) hlam) hγ
    let q : ℝ := ‖lam‖ / γ
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg lam) hγ_pos.le
    have hq1 : q < 1 := (div_lt_one hγ_pos).mpr hlam_lt_γ
    have hlam_eq : ‖lam‖ = q * γ := (div_mul_cancel₀ ‖lam‖ hγ_pos.ne').symm
    let N : Matrix n n ℂ := A - lam • 1
    obtain ⟨m₀, hm₀⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin lam u).mp hu
    have hNu_zero : ∀ j ≥ m₀, (N ^ j) *ᵥ u = 0 := fun j hj ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h0 : (N ^ m₀) *ᵥ u = 0 := by dsimp [N]; rwa [← sub_smul_end_pow_apply]
      rw [add_comm m₀ d, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
    choose B hB_pos hB_le using fun j : ℕ ↦ exists_bound_choose_mul_pow hq0 hq1 j
    let C : ℝ := 1 + ∑ j ∈ Finset.range m₀, B j * (γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖
    have hC_pos : 0 < C := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m₀, B j * (γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖ :=
        Finset.sum_nonneg fun j _ ↦ by have := hB_pos j; positivity
      dsimp [C]; linarith
    refine ⟨C, hC_pos, fun k ↦ ?_⟩
    have hcomm : Commute N (lam • (1 : Matrix n n ℂ)) :=
      Commute.smul_right (Commute.one_right N) lam
    have hcast : ∀ r : ℕ, (r : Matrix n n ℂ) = (r : ℂ) • 1 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih => push_cast; rw [ih, add_smul, one_smul]
    have hAk : A ^ k = ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) • ((lam ^ (k - j)) • (N ^ j)) := by
      conv_lhs => rw [show A = N + lam • 1 by dsimp [N]; abel]
      rw [hcomm.add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcast, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.mul_one]
    have hAk_u : (A ^ k) *ᵥ u = ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * lam ^ (k - j)) • ((N ^ j) *ᵥ u) := by
      rw [hAk, sum_mulVec]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, smul_mulVec, smul_smul]
    rw [hAk_u]
    refine (norm_sum_le _ _).trans ?_
    let term : ℕ → ℝ := fun j ↦ B j * (γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖ * γ ^ k
    have hterm_nn : ∀ j : ℕ, 0 ≤ term j := fun j ↦ by have := hB_pos j; positivity
    have hsummand_le : ∀ j ∈ Finset.range (k + 1),
        ‖((k.choose j : ℂ) * lam ^ (k - j)) • ((N ^ j) *ᵥ u)‖ ≤
          if j < m₀ then term j else 0 := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjm : j < m₀
      · simp only [hjm, ↓reduceIte, term]
        have hγ_split : γ ^ (k - j) = (γ ^ j)⁻¹ * γ ^ k :=
          (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero j hγ_pos.ne')).mpr
            (by rw [← pow_add, Nat.add_sub_of_le hjk])
        rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, hlam_eq, mul_pow, hγ_split]
        calc (k.choose j : ℝ) * (q ^ (k - j) * ((γ ^ j)⁻¹ * γ ^ k)) * ‖(N ^ j) *ᵥ u‖
            = ((k.choose j : ℝ) * q ^ (k - j)) *
                ((γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖ * γ ^ k) := by ring
          _ ≤ B j * ((γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖ * γ ^ k) := by
              have : 0 ≤ (γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖ * γ ^ k := by positivity
              gcongr; exact hB_le j k
          _ = B j * (γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖ * γ ^ k := by ring
      · simp only [hjm, ↓reduceIte, hNu_zero j (Nat.le_of_not_lt hjm), smul_zero, norm_zero,
          le_rfl]
    refine (Finset.sum_le_sum hsummand_le).trans ?_
    have htrunc : (∑ j ∈ Finset.range (k + 1), if j < m₀ then term j else 0) ≤
        ∑ j ∈ Finset.range m₀, term j := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) fun j _ _ ↦ hterm_nn j
    refine htrunc.trans ?_
    have hfactor : (∑ j ∈ Finset.range m₀, term j) =
        (∑ j ∈ Finset.range m₀, B j * (γ ^ j)⁻¹ * ‖(N ^ j) *ᵥ u‖) * γ ^ k := by
      dsimp [term]; rw [Finset.sum_mul]
    rw [hfactor]
    have hγk_pos : 0 ≤ γ ^ k := by positivity
    dsimp [C]; nlinarith

/-- Euclidean (`PiLp 2`) norm variant of `Matrix.exists_pow_mulVec_bound_on_stable_genEigenspace`:
for `v ∈ ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam` and
`spectralRadiusInOpenUnitDisk A < γ`, there exists `C > 0` such that
`‖WithLp.toLp 2 ((A ^ k) *ᵥ v)‖ ≤ C * γ ^ k` for all `k : ℕ`. -/
theorem exists_pow_toLp_two_mulVec_bound_on_stable_genEigenspace {A : Matrix n n ℂ} {v : n → ℂ}
    (hv : v ∈ ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam)
    {γ : ℝ} (hγ : spectralRadiusInOpenUnitDisk A < γ) :
    ∃ C > 0, ∀ k : ℕ, ‖WithLp.toLp 2 ((A ^ k) *ᵥ v)‖ ≤ C * γ ^ k := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (spectralRadiusInOpenUnitDisk_nonneg A) hγ
  obtain ⟨C₀, hC₀, hbound⟩ := exists_pow_mulVec_bound_on_stable_genEigenspace hv hγ
  let C : ℝ := (Fintype.card n + 1 : ℝ) * C₀
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  let w : n → ℂ := (A ^ k) *ᵥ v
  have hw_sq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ((Fintype.card n : ℝ) * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (∑ i : n, ‖w i‖ ^ 2)
        ≤ ∑ _i : n, ‖w‖ ^ 2 := by gcongr with i _; exact norm_le_pi_norm w i
      _ = (Fintype.card n : ℝ) * ‖w‖ ^ 2 := by simp
      _ ≤ ((Fintype.card n : ℝ) * ‖w‖) ^ 2 := by
          by_cases hc0 : Fintype.card n = 0
          · simp [hc0]
          · have hc1 : (1 : ℝ) ≤ Fintype.card n := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc0
            nlinarith [sq_nonneg ‖w‖]
  calc ‖WithLp.toLp 2 w‖
      ≤ (Fintype.card n : ℝ) * ‖w‖ := le_of_sq_le_sq hw_sq (by positivity)
    _ ≤ (Fintype.card n + 1 : ℝ) * (C₀ * γ ^ k) := by
        have h1 : (Fintype.card n : ℝ) * ‖w‖ ≤ (Fintype.card n + 1 : ℝ) * ‖w‖ := by
          nlinarith [norm_nonneg w]
        exact h1.trans (mul_le_mul_of_nonneg_left (hbound k) (by positivity))
    _ = C * γ ^ k := by dsimp [C]; ring

omit [DecidableEq n] in
open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_sum_col_toLp_norm {p : Type*} [Fintype p] [DecidableEq p]
    (B : Matrix n p ℂ) :
    ‖B‖ ≤ ∑ j : p, ‖WithLp.toLp 2 (fun i ↦ B i j)‖ := by
  let T : EuclideanSpace ℂ p →L[ℂ] EuclideanSpace ℂ n :=
    (toEuclideanLin (𝕜 := ℂ) (m := n) (n := p)).trans LinearMap.toContinuousLinearMap B
  rw [l2_opNorm_def]
  refine T.opNorm_le_bound (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) fun x ↦ ?_
  have hTx : T x = ∑ j : p, x.ofLp j • WithLp.toLp 2 (fun i ↦ B i j) :=
    PiLp.ext fun i ↦ by simp [T, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm]
  rw [hTx, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, mul_comm ‖x.ofLp j‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsq : ‖x.ofLp j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖x.ofLp l‖) (Finset.mem_univ j)
  exact le_of_sq_le_sq hsq (norm_nonneg x)

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean operator-norm decay for matrix products on the stable generalized eigenspace**:
if every column `fun i ↦ M i j` of `M : Matrix n p ℂ` belongs to
`⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam`, then for every
`γ > spectralRadiusInOpenUnitDisk A` there exists `C > 0` such that `‖(A ^ k) * M‖ ≤ C * γ ^ k`
for all `k : ℕ`. -/
theorem exists_l2_opNorm_pow_mul_bound_of_col_mem_stable_genEigenspace
    {p : Type*} [Fintype p] [DecidableEq p] {A : Matrix n n ℂ} {M : Matrix n p ℂ}
    (hM : ∀ j : p, (fun i ↦ M i j) ∈
      ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam)
    {γ : ℝ} (hγ : spectralRadiusInOpenUnitDisk A < γ) :
    ∃ C > 0, ∀ k : ℕ, ‖(A ^ k) * M‖ ≤ C * γ ^ k := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (spectralRadiusInOpenUnitDisk_nonneg A) hγ
  choose C_col hC_pos hC_bound using fun j : p ↦
    exists_pow_toLp_two_mulVec_bound_on_stable_genEigenspace (hM j) hγ
  let C : ℝ := 1 + ∑ j : p, C_col j
  have hsum_nn : 0 ≤ ∑ j : p, C_col j := Finset.sum_nonneg fun j _ ↦ (hC_pos j).le
  refine ⟨C, by dsimp [C]; linarith, fun k ↦ ?_⟩
  have hcol_eq : ∀ j : p, (fun i ↦ ((A ^ k) * M) i j) = (A ^ k) *ᵥ (fun i ↦ M i j) :=
    fun j ↦ by ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  calc ‖(A ^ k) * M‖
      ≤ ∑ j : p, ‖WithLp.toLp 2 (fun i ↦ ((A ^ k) * M) i j)‖ :=
        l2_opNorm_le_sum_col_toLp_norm ((A ^ k) * M)
    _ = ∑ j : p, ‖WithLp.toLp 2 ((A ^ k) *ᵥ (fun i ↦ M i j))‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcol_eq j]
    _ ≤ ∑ j : p, C_col j * γ ^ k := Finset.sum_le_sum fun j _ ↦ hC_bound j k
    _ = (∑ j : p, C_col j) * γ ^ k := (Finset.sum_mul _ _ _).symm
    _ ≤ C * γ ^ k := by
        have hγk : 0 ≤ γ ^ k := by positivity
        dsimp [C]; nlinarith

open scoped Matrix.Norms.L2Operator in
/-- Range-inclusion variant of
`Matrix.exists_l2_opNorm_pow_mul_bound_of_col_mem_stable_genEigenspace`: if `M *ᵥ v` lies in
`⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam` for every `v : p → ℂ`,
then for every `γ > spectralRadiusInOpenUnitDisk A` there exists `C > 0` such that
`‖(A ^ k) * M‖ ≤ C * γ ^ k` for all `k : ℕ`. -/
theorem exists_l2_opNorm_pow_mul_bound_of_mulVec_mem_stable_genEigenspace
    {p : Type*} [Fintype p] [DecidableEq p] {A : Matrix n n ℂ} {M : Matrix n p ℂ}
    (hM : ∀ v : p → ℂ, M *ᵥ v ∈
      ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam)
    {γ : ℝ} (hγ : spectralRadiusInOpenUnitDisk A < γ) :
    ∃ C > 0, ∀ k : ℕ, ‖(A ^ k) * M‖ ≤ C * γ ^ k := by
  refine exists_l2_opNorm_pow_mul_bound_of_col_mem_stable_genEigenspace (fun j ↦ ?_) hγ
  have hcol : (fun i ↦ M i j) = M *ᵥ Pi.single j 1 := by
    ext i; simp [mulVec_single]
  rw [hcol]
  exact hM (Pi.single j 1)

end DiskSpectralRadius

/-! ### 3. Two-dimensional complex disk-radius witness -/

section FinTwoWitness

/-- Concrete `Fin 2` witness for `Matrix.spectralRadiusInOpenUnitDisk`: for
`A = diagonal ![2 * I, (1 / 2) * I]`, `2 * I ∈ spectrum ℂ A` lies outside the open unit disk
while `spectralRadiusInOpenUnitDisk A = 1 / 2`. -/
theorem spectralRadiusInOpenUnitDisk_diagonal_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2 * Complex.I, (1 / 2 : ℂ) * Complex.I]
    2 * Complex.I ∈ spectrum ℂ A ∧ spectralRadiusInOpenUnitDisk A = 1 / 2 := by
  intro A
  have hmem2 : 2 * Complex.I ∈ spectrum ℂ A :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨![1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0),
        by ext i; fin_cases i <;> simp [A, mulVec, dotProduct]⟩
  have hmem_half : (1 / 2 : ℂ) * Complex.I ∈ spectrum ℂ A :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨![0, 1], fun h0 ↦ one_ne_zero (congrFun h0 1),
        by ext i; fin_cases i <;> simp [A, mulVec, dotProduct]⟩
  refine ⟨hmem2, le_antisymm ?_ ?_⟩
  · rcases spectralRadiusInOpenUnitDisk_mem A with h0 | ⟨lam, ⟨hlam, hlt⟩, heq⟩
    · rw [Set.mem_singleton_iff.mp h0]; norm_num
    · rw [← heq]
      obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
        have h0eq := congrFun hAv 0
        simp only [A, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0eq
        rw [mul_right_cancel₀ hv0 h0eq.symm, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          mul_one] at hlt
        norm_num at hlt
      · have h1eq := congrFun hAv 1
        simp only [A, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero] at h1eq
        rw [mul_right_cancel₀ hv1 h1eq.symm, norm_mul, Complex.norm_I, mul_one]; norm_num
  · have hnorm_half : ‖(1 / 2 : ℂ) * Complex.I‖ = (1 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one]; norm_num
    have hle := norm_le_spectralRadiusInOpenUnitDisk hmem_half (by rw [hnorm_half]; norm_num)
    rwa [hnorm_half] at hle

end FinTwoWitness

end Matrix
