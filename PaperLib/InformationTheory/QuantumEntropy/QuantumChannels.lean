module

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Data.Matrix.Basis

import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Channels, POVM Effects, and Quantum Hockey-Stick Divergence

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the spectral positive-part trace `Matrix.posPartTrace`, the quantum hockey-stick
divergence `Matrix.hockeyStickDiv`, POVM effects (`Matrix.IsEffect`) and finite POVM families
(`Matrix.IsPOVM`), the variational effect/POVM duality and joint convexity of the hockey-stick
divergence, positive, star-preserving, trace-preserving, and completely positive maps
(`Matrix.IsPositiveMap`, `Matrix.IsStarPreservingMap`, `Matrix.IsTracePreserving`,
`Matrix.idTensorMap`, `Matrix.IsCompletelyPositive`, `Matrix.IsQuantumChannel`), unitary/isometry,
Kraus, and partial-trace channels, the Hilbert–Schmidt adjoint (`Matrix.adjointMap`), the Data
Processing Inequality for quantum hockey-stick divergence, and explicit `Fin 2` eigenvalue formulas
together with contraction and non-CP transpose witnesses.

## Main declarations

- `Matrix.posPartTrace`, `Matrix.posPartTrace_def`, `Matrix.posPartTrace_eq`,
  `Matrix.posPartTrace_nonneg`, `Matrix.posPartTrace_zero`, `Matrix.posPartTrace_smul`,
  `Matrix.posPartTrace_diagonal`, `Matrix.IsHermitian.posPartTrace_eq_sum_eigenvalues`,
  `Matrix.PosSemidef.posPartTrace_eq`, `Matrix.hockeyStickDiv`, `Matrix.hockeyStickDiv_def`,
  `Matrix.hockeyStickDiv_eq`, `Matrix.posPartTrace_conj_of_conjTranspose_mul_self`,
  `Matrix.hockeyStickDiv_conj_of_conjTranspose_mul_self`.
- `Matrix.IsEffect`, `Matrix.isEffect_def`, `Matrix.isEffect_iff`, `Matrix.isEffect_zero`,
  `Matrix.isEffect_one`, `Matrix.IsEffect.one_sub`, `Matrix.IsEffect.posSemidef`,
  `Matrix.IsEffect.isHermitian`, `Matrix.IsPOVM`, `Matrix.isPOVM_iff`, `Matrix.IsPOVM.isEffect`.
- `Matrix.re_trace_mul_le_posPartTrace`, `Matrix.exists_isEffect_re_trace_mul_eq_posPartTrace`,
  `Matrix.re_trace_mul_sub_le_hockeyStickDiv`, `Matrix.hockeyStickDiv_le_iff_isEffect`,
  `Matrix.sum_max_re_trace_mul_sub_le_hockeyStickDiv`, `Matrix.hockeyStickDiv_le_iff_isPOVM`,
  `Matrix.hockeyStickDiv_le_iff_isPOVM_sum`, `Matrix.posPartTrace_add_le`,
  `Matrix.hockeyStickDiv_convex_sum`, `Matrix.hockeyStickDiv_convex`,
  `Matrix.convexOn_hockeyStickDiv`.
- `Matrix.IsPositiveMap`, `Matrix.isPositiveMap_iff`, `Matrix.IsStarPreservingMap`,
  `Matrix.isStarPreservingMap_iff`, `Matrix.IsPositiveMap.isStarPreservingMap`,
  `Matrix.IsTracePreserving`, `Matrix.isTracePreserving_iff`, `Matrix.idTensorMap`,
  `Matrix.IsCompletelyPositive`, `Matrix.IsQuantumChannel`, `Matrix.IsQuantumChannel.isPositiveMap`,
  `Matrix.IsQuantumChannel.isStarPreservingMap`, `Matrix.IsQuantumChannel.isTracePreserving`,
  `Matrix.IsQuantumChannel.isDensityMatrix`, `Matrix.IsQuantumChannel.id`,
  `Matrix.IsQuantumChannel.comp`, `Matrix.unitaryChannel`,
  `Matrix.isQuantumChannel_unitaryChannel`, `Matrix.krausChannel`,
  `Matrix.isQuantumChannel_krausChannel`, `Matrix.marginalChannel`,
  `Matrix.isQuantumChannel_marginalCLM`.
- `Matrix.adjointMap`, `Matrix.trace_mul_adjointMap_eq`,
  `Matrix.IsQuantumChannel.adjointMap_isEffect`, `Matrix.IsQuantumChannel.hockeyStickDiv_le`.
- `Matrix.IsHermitian.posPartTrace_fin_two`, `Matrix.posPartTrace_fin_two`,
  `Matrix.exists_hockeyStickDiv_witness_fin_two`, `Matrix.transposeMap`,
  `Matrix.not_isCompletelyPositive_transpose_fin_two`.

## References

* Daniel J. Spencer, Kaiyan Shi, Emil T. Khabiboulline, Gorjan Alagic, Alexey V. Gorshkov,
  *Differentially private quantum sensor networks*, arXiv:2607.06521 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

/-! ### Section 1: Spectral Positive-Part Trace and Quantum Hockey-Stick Divergence -/

section PosPartTrace

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The spectral positive-part trace `Tr (A_+)` of a matrix `A : Matrix m m 𝕜`:
`RCLike.re hA.posSemidefPart.trace` when `A` is Hermitian, and `0` otherwise. -/
def posPartTrace (A : Matrix m m 𝕜) : ℝ :=
  by classical exact if h : A.IsHermitian then RCLike.re h.posSemidefPart.trace else 0

/-- Definitional expansion of `Matrix.posPartTrace`. -/
theorem posPartTrace_def (A : Matrix m m 𝕜) :
    posPartTrace A =
      by classical exact if h : A.IsHermitian then RCLike.re h.posSemidefPart.trace else 0 :=
  rfl

/-- For a Hermitian matrix `A`, `posPartTrace A` equals `RCLike.re hA.posSemidefPart.trace`. -/
theorem posPartTrace_eq {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    posPartTrace A = RCLike.re hA.posSemidefPart.trace := by
  classical
  rw [posPartTrace_def]
  split_ifs
  rfl

/-- For every matrix `A`, `posPartTrace A` equals the real trace of `cfc (fun t : ℝ ↦ max t 0) A`.
-/
theorem posPartTrace_eq_re_trace_cfc (A : Matrix m m 𝕜) :
    posPartTrace A = RCLike.re (cfc (fun t : ℝ ↦ max t 0) A).trace := by
  by_cases hA : A.IsHermitian
  · rw [posPartTrace_eq hA, hA.posSemidefPart_eq_cfc]
  · rw [posPartTrace_def]
    classical
    split_ifs
    have hsa : ¬IsSelfAdjoint A := mt isHermitian_iff_isSelfAdjoint.mpr hA
    rw [cfc_apply_of_not_predicate (R := ℝ) _ hsa, trace_zero, map_zero]

/-- The spectral positive-part trace `posPartTrace A` is always nonnegative. -/
theorem posPartTrace_nonneg (A : Matrix m m 𝕜) : 0 ≤ posPartTrace A := by
  by_cases hA : A.IsHermitian
  · rw [posPartTrace_eq hA]
    exact (RCLike.nonneg_iff.mp hA.posSemidef_posSemidefPart.trace_nonneg).1
  · rw [posPartTrace_def]
    classical
    split_ifs
    exact le_rfl

/-- The spectral positive-part trace of `0` is `0`. -/
@[simp]
theorem posPartTrace_zero : posPartTrace (0 : Matrix m m 𝕜) = 0 := by
  rw [posPartTrace_eq isHermitian_zero, IsHermitian.posSemidefPart_zero, trace_zero, map_zero]

/-- Positive homogeneity of `Matrix.posPartTrace`: for `0 ≤ c`,
`posPartTrace (c • A) = c * posPartTrace A`. -/
theorem posPartTrace_smul {c : ℝ} (hc : 0 ≤ c) (A : Matrix m m 𝕜) :
    posPartTrace (c • A) = c * posPartTrace A := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · by_cases hA : A.IsHermitian
    · have hcA : (c • A).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
      rw [posPartTrace_eq hcA, posPartTrace_eq hA, hA.posSemidefPart_smul hc_pos.le hcA,
        trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    · have hncA : ¬(c • A).IsHermitian := fun hcA ↦ hA <| by
        have hinv : A = c⁻¹ • (c • A) := by
          rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
        rw [hinv, IsHermitian, conjTranspose_smul, star_trivial, hcA.eq]
      rw [posPartTrace_def, posPartTrace_def]
      classical
      split_ifs
      simp

/-- The spectral positive-part trace of a real diagonal matrix is `∑ i, max (d i) 0`. -/
@[simp]
theorem posPartTrace_diagonal (d : m → ℝ) :
    posPartTrace (diagonal fun i ↦ (d i : 𝕜)) = ∑ i, max (d i) 0 := by
  have hd : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [posPartTrace_eq hd, hd.posSemidefPart_diagonal d, trace_diagonal, map_sum]
  simp

/-- For a Hermitian matrix `A`, `posPartTrace A` equals `∑ i, max (hA.eigenvalues i) 0`. -/
theorem IsHermitian.posPartTrace_eq_sum_eigenvalues {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    posPartTrace A = ∑ i, max (hA.eigenvalues i) 0 := by
  rw [posPartTrace_eq_re_trace_cfc, hA.trace_cfc, map_sum]
  simp

/-- For a positive semidefinite matrix `A`, `posPartTrace A = RCLike.re A.trace`. -/
theorem PosSemidef.posPartTrace_eq {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    posPartTrace A = RCLike.re A.trace := by
  rw [Matrix.posPartTrace_eq hA.isHermitian,
    IsHermitian.posSemidefPart_eq_self_of_posSemidef hA]

/-- The **quantum hockey-stick divergence** `E_γ(ρ ‖ σ) = Tr ((ρ - γ σ)_+)` of matrices `ρ, σ`
at parameter `γ : ℝ`. -/
def hockeyStickDiv (γ : ℝ) (ρ σ : Matrix m m 𝕜) : ℝ :=
  posPartTrace (ρ - (γ : 𝕜) • σ)

/-- Definitional expansion of `Matrix.hockeyStickDiv`. -/
theorem hockeyStickDiv_def (γ : ℝ) (ρ σ : Matrix m m 𝕜) :
    hockeyStickDiv γ ρ σ = posPartTrace (ρ - (γ : 𝕜) • σ) := rfl

/-- When `ρ - (γ : 𝕜) • σ` is Hermitian, `hockeyStickDiv γ ρ σ` equals
`RCLike.re h.posSemidefPart.trace`. -/
theorem hockeyStickDiv_eq {γ : ℝ} {ρ σ : Matrix m m 𝕜}
    (h : (ρ - (γ : 𝕜) • σ).IsHermitian) :
    hockeyStickDiv γ ρ σ = RCLike.re h.posSemidefPart.trace :=
  posPartTrace_eq h

/-- The quantum hockey-stick divergence is always nonnegative. -/
theorem hockeyStickDiv_nonneg (γ : ℝ) (ρ σ : Matrix m m 𝕜) : 0 ≤ hockeyStickDiv γ ρ σ :=
  posPartTrace_nonneg _

/-- The quantum hockey-stick divergence at `γ = 1` vanishes on identical arguments. -/
@[simp]
theorem hockeyStickDiv_self_one (ρ : Matrix m m 𝕜) : hockeyStickDiv 1 ρ ρ = 0 := by
  simp [hockeyStickDiv_def]

end PosPartTrace

section PosPartTraceConj

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Conjugating any matrix `A` by an isometry `W` (`Wᴴ * W = 1`) preserves `Matrix.posPartTrace`.
-/
theorem posPartTrace_conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (A : Matrix m m 𝕜) : posPartTrace (W * A * Wᴴ) = posPartTrace A := by
  rw [posPartTrace_eq_re_trace_cfc, posPartTrace_eq_re_trace_cfc,
    cfc_conj_of_conjTranspose_mul_self hW (by simp) A, trace_conj_of_conjTranspose_mul_self hW]

/-- Conjugating `ρ` and `σ` by an isometry `W` (`Wᴴ * W = 1`) preserves `Matrix.hockeyStickDiv`.
-/
theorem hockeyStickDiv_conj_of_conjTranspose_mul_self {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1)
    (γ : ℝ) (ρ σ : Matrix m m 𝕜) :
    hockeyStickDiv γ (W * ρ * Wᴴ) (W * σ * Wᴴ) = hockeyStickDiv γ ρ σ := by
  have hdiff : W * ρ * Wᴴ - (γ : 𝕜) • (W * σ * Wᴴ) = W * (ρ - (γ : 𝕜) • σ) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hockeyStickDiv_def, hdiff, posPartTrace_conj_of_conjTranspose_mul_self hW, hockeyStickDiv_def]

end PosPartTraceConj

/-! ### Section 2: POVM Effects, Finite POVMs, and Variational Characterization -/

section EffectAndPOVM

variable {𝕜 m : Type*} [RCLike 𝕜] [DecidableEq m]

/-- A matrix `P : Matrix m m 𝕜` is a **POVM effect** if `0 ≤ P` and `0 ≤ 1 - P` in the Loewner
order. -/
def IsEffect (P : Matrix m m 𝕜) : Prop :=
  P.PosSemidef ∧ (1 - P).PosSemidef

/-- Definitional expansion of `Matrix.IsEffect`. -/
theorem isEffect_def (P : Matrix m m 𝕜) :
    P.IsEffect = (P.PosSemidef ∧ (1 - P).PosSemidef) := rfl

/-- Characterization of `Matrix.IsEffect`. -/
@[simp, grind =]
theorem isEffect_iff {P : Matrix m m 𝕜} :
    P.IsEffect ↔ P.PosSemidef ∧ (1 - P).PosSemidef := Iff.rfl

/-- The zero matrix is a POVM effect. -/
theorem isEffect_zero : (0 : Matrix m m 𝕜).IsEffect := by
  simp [PosSemidef.zero, PosSemidef.one]

/-- The identity matrix is a POVM effect. -/
theorem isEffect_one : (1 : Matrix m m 𝕜).IsEffect := by
  simp [PosSemidef.one, PosSemidef.zero]

/-- If `P` is a POVM effect, then `1 - P` is also a POVM effect. -/
theorem IsEffect.one_sub {P : Matrix m m 𝕜} (hP : P.IsEffect) : (1 - P).IsEffect :=
  ⟨hP.2, by simpa using hP.1⟩

/-- Every POVM effect is positive semidefinite. -/
theorem IsEffect.posSemidef {P : Matrix m m 𝕜} (hP : P.IsEffect) : P.PosSemidef := hP.1

/-- Every POVM effect is Hermitian. -/
theorem IsEffect.isHermitian {P : Matrix m m 𝕜} (hP : P.IsEffect) : P.IsHermitian :=
  hP.1.isHermitian

/-- A finite family `P : ι → Matrix m m 𝕜` is a **POVM** (positive operator-valued measure) if
every `P i` is positive semidefinite and `∑ i, P i = 1`. -/
def IsPOVM {ι : Type*} [Fintype ι] (P : ι → Matrix m m 𝕜) : Prop :=
  (∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1

/-- Definitional expansion of `Matrix.IsPOVM`. -/
theorem isPOVM_def {ι : Type*} [Fintype ι] (P : ι → Matrix m m 𝕜) :
    IsPOVM P = ((∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1) := rfl

/-- Characterization of `Matrix.IsPOVM`. -/
@[simp, grind =]
theorem isPOVM_iff {ι : Type*} [Fintype ι] {P : ι → Matrix m m 𝕜} :
    IsPOVM P ↔ (∀ i, (P i).PosSemidef) ∧ ∑ i, P i = 1 := Iff.rfl

/-- Every element of a POVM is a POVM effect. -/
theorem IsPOVM.isEffect {ι : Type*} [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsPOVM P) (i : ι) : (P i).IsEffect := by
  classical
  refine ⟨hP.1 i, ?_⟩
  have hsum : 1 - P i = ∑ j ∈ Finset.univ.erase i, P j := by
    have hsplit := Finset.add_sum_erase Finset.univ P (Finset.mem_univ i)
    rw [hP.2] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  rw [hsum]
  exact posSemidef_sum _ fun j _ ↦ hP.1 j

end EffectAndPOVM

section Variational

variable {𝕜 m : Type*} [RCLike 𝕜]

private lemma isHermitian_sub_smul {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (γ : ℝ) : (ρ - (γ : 𝕜) • σ).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    hρ.eq, hσ.eq]

variable [Fintype m]

open scoped Matrix.Norms.Frobenius InnerProductSpace in
private theorem PosSemidef.re_trace_mul_nonneg {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  have h : 0 ≤ RCLike.re ⟪A, B⟫_𝕜 := hA.re_frobenius_inner_nonneg hB
  rwa [frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq] at h

private theorem PosSemidef.trace_mul_nonneg {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hreal : (A * B).trace = ((RCLike.re (A * B).trace : ℝ) : 𝕜) := by
    refine (RCLike.conj_eq_iff_re.mp ?_).symm
    rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, hA.isHermitian.eq,
      hB.isHermitian.eq, trace_mul_comm]
  rw [hreal]
  exact RCLike.ofReal_nonneg.mpr (hA.re_trace_mul_nonneg hB)

variable [DecidableEq m]

/-- For a Hermitian matrix `A` and a POVM effect `P`,
`RCLike.re (P * A).trace ≤ posPartTrace A`. -/
theorem re_trace_mul_le_posPartTrace {A P : Matrix m m 𝕜}
    (hA : A.IsHermitian) (hP : P.IsEffect) :
    RCLike.re (P * A).trace ≤ posPartTrace A := by
  have hdecomp : P * A = P * hA.posSemidefPart - P * hA.neg.posSemidefPart := by
    conv_lhs => rw [← hA.posSemidefPart_sub_neg]
    rw [mul_sub]
  have h1 : 0 ≤ RCLike.re (P * hA.neg.posSemidefPart).trace :=
    hP.posSemidef.re_trace_mul_nonneg hA.neg.posSemidef_posSemidefPart
  have h2 : 0 ≤ RCLike.re ((1 - P) * hA.posSemidefPart).trace :=
    hP.one_sub.posSemidef.re_trace_mul_nonneg hA.posSemidef_posSemidefPart
  rw [sub_mul, one_mul, trace_sub, map_sub, sub_nonneg] at h2
  rw [hdecomp, trace_sub, map_sub]
  linarith [posPartTrace_eq hA]

/-- **Spectral witness attaining `posPartTrace`**: for any Hermitian matrix `A`, there exists a
POVM effect `P` such that `RCLike.re (P * A).trace = posPartTrace A`. -/
theorem exists_isEffect_re_trace_mul_eq_posPartTrace {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    ∃ P : Matrix m m 𝕜, P.IsEffect ∧ RCLike.re (P * A).trace = posPartTrace A := by
  let d : m → ℝ := fun i ↦ if 0 < hA.eigenvalues i then 1 else 0
  let D : Matrix m m 𝕜 := diagonal (RCLike.ofReal ∘ d)
  let P : Matrix m m 𝕜 := Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary D
  have hD : D.PosSemidef := PosSemidef.diagonal fun i ↦ by
    dsimp [d]
    split_ifs <;> simp
  have h1D : (1 - D).PosSemidef := by
    have hdiag : 1 - D =
        diagonal fun i ↦ ((if 0 < hA.eigenvalues i then (0 : ℝ) else 1 : ℝ) : 𝕜) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, D, diagonal_apply, Function.comp_apply, d]
      by_cases hij : i = j <;> split_ifs <;> simp_all
    rw [hdiag]
    exact PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  have hP_eff : P.IsEffect := by
    refine ⟨?_, ?_⟩
    · simpa [P, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hD.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix m m 𝕜)
    · have h1P : 1 - P = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary (1 - D) := by
        simp only [P, map_sub, map_one]
      rw [h1P]
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        h1D.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix m m 𝕜)
  have hmul : P * A = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (D * diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_mul]
  have htr : (P * A).trace = ∑ i, ((max (hA.eigenvalues i) 0 : ℝ) : 𝕜) := by
    rw [hmul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    have hdiag_mul : D * diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        diagonal fun i ↦ ((max (hA.eigenvalues i) 0 : ℝ) : 𝕜) := by
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      simp only [Function.comp_apply, d]
      split_ifs with hpos
      · simp [max_eq_left hpos.le]
      · simp [max_eq_right (not_lt.mp hpos)]
    rw [hdiag_mul, trace_diagonal]
  refine ⟨P, hP_eff, ?_⟩
  rw [htr, map_sum, hA.posPartTrace_eq_sum_eigenvalues]
  simp

/-- For Hermitian `ρ, σ` and any POVM effect `P`,
`RCLike.re (P * ρ).trace - γ * RCLike.re (P * σ).trace ≤ hockeyStickDiv γ ρ σ`. -/
theorem re_trace_mul_sub_le_hockeyStickDiv (γ : ℝ) {ρ σ P : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hP : P.IsEffect) :
    RCLike.re (P * ρ).trace - γ * RCLike.re (P * σ).trace ≤ hockeyStickDiv γ ρ σ := by
  have hdiff : RCLike.re (P * (ρ - (γ : 𝕜) • σ)).trace =
      RCLike.re (P * ρ).trace - γ * RCLike.re (P * σ).trace := by
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, map_sub,
      RCLike.re_ofReal_mul]
  rw [← hdiff, hockeyStickDiv_def]
  exact re_trace_mul_le_posPartTrace (isHermitian_sub_smul hρ hσ γ) hP

/-- **Variational effect characterization of `Matrix.hockeyStickDiv`**: for Hermitian `ρ, σ`,
`(∀ P, P.IsEffect → RCLike.re (P * ρ).trace ≤ γ * RCLike.re (P * σ).trace + δ)` iff
`hockeyStickDiv γ ρ σ ≤ δ`. -/
theorem hockeyStickDiv_le_iff_isEffect {γ δ : ℝ} {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (∀ P : Matrix m m 𝕜, P.IsEffect →
        RCLike.re (P * ρ).trace ≤ γ * RCLike.re (P * σ).trace + δ) ↔
      hockeyStickDiv γ ρ σ ≤ δ := by
  refine ⟨fun h ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨P, hP_eff, hP_eq⟩ :=
      exists_isEffect_re_trace_mul_eq_posPartTrace (isHermitian_sub_smul hρ hσ γ)
    have hdiff : RCLike.re (P * (ρ - (γ : 𝕜) • σ)).trace =
        RCLike.re (P * ρ).trace - γ * RCLike.re (P * σ).trace := by
      rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, map_sub,
        RCLike.re_ofReal_mul]
    rw [hockeyStickDiv_def, ← hP_eq, hdiff]
    linarith [h P hP_eff]
  · linarith [re_trace_mul_sub_le_hockeyStickDiv γ hρ hσ hP]

/-- **POVM data-processing bound**: for Hermitian `ρ, σ` and any finite POVM `P`,
`∑ i, max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 ≤ hockeyStickDiv γ ρ σ`.
-/
theorem sum_max_re_trace_mul_sub_le_hockeyStickDiv {ι : Type*} [Fintype ι] {γ : ℝ}
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {P : ι → Matrix m m 𝕜} (hP : IsPOVM P) :
    ∑ i, max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 ≤
      hockeyStickDiv γ ρ σ := by
  classical
  let s : Finset ι := Finset.univ.filter fun i ↦
    0 ≤ RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace
  let Q : Matrix m m 𝕜 := ∑ i ∈ s, P i
  have hQ_eff : Q.IsEffect := by
    refine ⟨posSemidef_sum s fun i _ ↦ hP.1 i, ?_⟩
    have h1Q : 1 - Q = ∑ i ∈ Finset.univ \ s, P i := by
      have hpart := Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ) (Finset.subset_univ s)
        (f := P)
      rw [hP.2] at hpart
      exact (eq_sub_of_add_eq hpart).symm
    rw [h1Q]
    exact posSemidef_sum _ fun i _ ↦ hP.1 i
  have hsum : ∑ i, max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 =
      RCLike.re (Q * ρ).trace - γ * RCLike.re (Q * σ).trace := by
    have hs_eq : ∑ i, max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 =
        ∑ i ∈ s, (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ 0 ≤ RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace)]
      have h0 : ∑ i ∈ Finset.univ.filter
            (fun i ↦ ¬(0 ≤ RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace)),
          max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hlt := (Finset.mem_filter.mp hi).2
          exact max_eq_right (le_of_not_ge hlt)
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact max_eq_left (Finset.mem_filter.mp hi).2
    rw [hs_eq]
    simp only [Q, Finset.sum_mul, trace_sum, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum]
  exact re_trace_mul_sub_le_hockeyStickDiv γ hρ hσ hQ_eff

/-- **Variational POVM characterization of `Matrix.hockeyStickDiv`** (single-outcome form): for
Hermitian `ρ, σ`, a bound holds uniformly over all finite POVMs `P` and outcomes `i` iff
`hockeyStickDiv γ ρ σ ≤ δ` (`Fin 2` suffices). -/
theorem hockeyStickDiv_le_iff_isPOVM {γ δ : ℝ} {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (∀ {ι : Type} [Fintype ι] (P : ι → Matrix m m 𝕜), IsPOVM P →
        ∀ i : ι, RCLike.re (P i * ρ).trace ≤ γ * RCLike.re (P i * σ).trace + δ) ↔
      hockeyStickDiv γ ρ σ ≤ δ := by
  rw [← hockeyStickDiv_le_iff_isEffect hρ hσ]
  refine ⟨fun h E hE ↦ ?_, fun h ι _ P hP i ↦ h (P i) (hP.isEffect i)⟩
  let P : Fin 2 → Matrix m m 𝕜 := fun i ↦ if i = 0 then E else 1 - E
  have hP : IsPOVM P := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa [P] using hE.posSemidef
      · simpa [P] using hE.one_sub.posSemidef
    · simp [P, Fin.sum_univ_two]
  simpa [P] using h P hP 0

/-- **Variational POVM characterization of `Matrix.hockeyStickDiv`** (total-variation sum form).
-/
theorem hockeyStickDiv_le_iff_isPOVM_sum {γ δ : ℝ} {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (∀ {ι : Type} [Fintype ι] (P : ι → Matrix m m 𝕜), IsPOVM P →
        ∑ i, max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 ≤ δ) ↔
      hockeyStickDiv γ ρ σ ≤ δ := by
  refine ⟨fun h ↦ (hockeyStickDiv_le_iff_isPOVM hρ hσ).mp (fun P hP i ↦ ?_), fun h ι _ P hP ↦ ?_⟩
  · have hi : RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace ≤ δ :=
      calc RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace
          ≤ max (RCLike.re (P i * ρ).trace - γ * RCLike.re (P i * σ).trace) 0 := le_max_left _ _
        _ ≤ ∑ j, max (RCLike.re (P j * ρ).trace - γ * RCLike.re (P j * σ).trace) 0 :=
          Finset.single_le_sum
            (f := fun j ↦ max (RCLike.re (P j * ρ).trace - γ * RCLike.re (P j * σ).trace) 0)
            (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)
        _ ≤ δ := h P hP
    linarith
  · exact (sum_max_re_trace_mul_sub_le_hockeyStickDiv hρ hσ hP).trans h

/-- Subadditivity of `Matrix.posPartTrace` on Hermitian matrices. -/
theorem posPartTrace_add_le {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posPartTrace (A + B) ≤ posPartTrace A + posPartTrace B := by
  obtain ⟨P, hP, hP_eq⟩ := exists_isEffect_re_trace_mul_eq_posPartTrace (hA.add hB)
  rw [← hP_eq, mul_add, trace_add, map_add]
  exact add_le_add (re_trace_mul_le_posPartTrace hA hP) (re_trace_mul_le_posPartTrace hB hP)

/-- Finite-sum joint convexity (sublinearity) of `Matrix.hockeyStickDiv` for nonnegative weights.
-/
theorem hockeyStickDiv_convex_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (γ : ℝ) {ρ σ : ι → Matrix m m 𝕜}
    (hρ : ∀ i ∈ s, (ρ i).IsHermitian) (hσ : ∀ i ∈ s, (σ i).IsHermitian) :
    hockeyStickDiv γ (∑ i ∈ s, w i • ρ i) (∑ i ∈ s, w i • σ i) ≤
      ∑ i ∈ s, w i * hockeyStickDiv γ (ρ i) (σ i) := by
  classical
  have hlin : (∑ i ∈ s, w i • ρ i) - (γ : 𝕜) • (∑ i ∈ s, w i • σ i) =
      ∑ i ∈ s, w i • (ρ i - (γ : 𝕜) • σ i) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub, smul_comm]
  rw [hockeyStickDiv_def, hlin]
  have hmain : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ w i) → (∀ i ∈ t, (ρ i).IsHermitian) →
      (∀ i ∈ t, (σ i).IsHermitian) →
      posPartTrace (∑ i ∈ t, w i • (ρ i - (γ : 𝕜) • σ i)) ≤
        ∑ i ∈ t, w i * hockeyStickDiv γ (ρ i) (σ i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ _ _; simp
    | @insert i t hi ih =>
      intro hwt hρt hσt
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hwi : 0 ≤ w i := hwt i (Finset.mem_insert_self i t)
      have hρi : (ρ i).IsHermitian := hρt i (Finset.mem_insert_self i t)
      have hσi : (σ i).IsHermitian := hσt i (Finset.mem_insert_self i t)
      have hhead : (w i • (ρ i - (γ : 𝕜) • σ i)).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_sub_smul hρi hσi γ).eq]
      have htail : (∑ j ∈ t, w j • (ρ j - (γ : 𝕜) • σ j)).IsHermitian := by
        rw [IsHermitian, conjTranspose_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hwj : (w j • (ρ j - (γ : 𝕜) • σ j)).IsHermitian := by
          rw [IsHermitian, conjTranspose_smul, star_trivial,
            (isHermitian_sub_smul (hρt j (Finset.mem_insert_of_mem hj))
              (hσt j (Finset.mem_insert_of_mem hj)) γ).eq]
        exact hwj.eq
      calc posPartTrace (w i • (ρ i - (γ : 𝕜) • σ i) + ∑ j ∈ t, w j • (ρ j - (γ : 𝕜) • σ j))
          ≤ posPartTrace (w i • (ρ i - (γ : 𝕜) • σ i)) +
              posPartTrace (∑ j ∈ t, w j • (ρ j - (γ : 𝕜) • σ j)) :=
            posPartTrace_add_le hhead htail
        _ ≤ w i * hockeyStickDiv γ (ρ i) (σ i) +
              ∑ j ∈ t, w j * hockeyStickDiv γ (ρ j) (σ j) := by
            rw [posPartTrace_smul hwi, hockeyStickDiv_def]
            exact add_le_add le_rfl
              (ih (fun j hj ↦ hwt j (Finset.mem_insert_of_mem hj))
                (fun j hj ↦ hρt j (Finset.mem_insert_of_mem hj))
                (fun j hj ↦ hσt j (Finset.mem_insert_of_mem hj)))
  exact hmain s hw hρ hσ

/-- Binary joint convexity (sublinearity) of `Matrix.hockeyStickDiv` on Hermitian matrices for
nonnegative weights `a, b ≥ 0`. -/
theorem hockeyStickDiv_convex (γ : ℝ) {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m 𝕜}
    (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian)
    (hσ₁ : σ₁.IsHermitian) (hσ₂ : σ₂.IsHermitian)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hockeyStickDiv γ (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤
      a * hockeyStickDiv γ ρ₁ σ₁ + b * hockeyStickDiv γ ρ₂ σ₂ := by
  have hlin : (a • ρ₁ + b • ρ₂) - (γ : 𝕜) • (a • σ₁ + b • σ₂) =
      a • (ρ₁ - (γ : 𝕜) • σ₁) + b • (ρ₂ - (γ : 𝕜) • σ₂) := by
    rw [smul_add, smul_sub, smul_sub, smul_comm (γ : 𝕜) a σ₁, smul_comm (γ : 𝕜) b σ₂]
    abel
  have h1 : (a • (ρ₁ - (γ : 𝕜) • σ₁)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_sub_smul hρ₁ hσ₁ γ).eq]
  have h2 : (b • (ρ₂ - (γ : 𝕜) • σ₂)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_sub_smul hρ₂ hσ₂ γ).eq]
  rw [hockeyStickDiv_def, hlin]
  calc posPartTrace (a • (ρ₁ - (γ : 𝕜) • σ₁) + b • (ρ₂ - (γ : 𝕜) • σ₂))
      ≤ posPartTrace (a • (ρ₁ - (γ : 𝕜) • σ₁)) + posPartTrace (b • (ρ₂ - (γ : 𝕜) • σ₂)) :=
        posPartTrace_add_le h1 h2
    _ = a * hockeyStickDiv γ ρ₁ σ₁ + b * hockeyStickDiv γ ρ₂ σ₂ := by
        rw [posPartTrace_smul ha, posPartTrace_smul hb, hockeyStickDiv_def, hockeyStickDiv_def]

/-- `ConvexOn ℝ` formulation of joint convexity of `Matrix.hockeyStickDiv` on the subspace of
pairs of Hermitian matrices. -/
theorem convexOn_hockeyStickDiv (γ : ℝ) :
    ConvexOn ℝ {p : Matrix m m 𝕜 × Matrix m m 𝕜 | p.1.IsHermitian ∧ p.2.IsHermitian}
      (fun p ↦ hockeyStickDiv γ p.1 p.2) := by
  refine ⟨?_, fun p hp q hq a b ha hb _ ↦ ?_⟩
  · intro p hp q hq a b ha hb _
    refine ⟨?_, ?_⟩
    · change (a • p.1 + b • q.1).IsHermitian
      rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
        star_trivial, hp.1.eq, hq.1.eq]
    · change (a • p.2 + b • q.2).IsHermitian
      rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
        star_trivial, hp.2.eq, hq.2.eq]
  · change hockeyStickDiv γ (a • p.1 + b • q.1) (a • p.2 + b • q.2) ≤
        a * hockeyStickDiv γ p.1 p.2 + b * hockeyStickDiv γ q.1 q.2
    exact hockeyStickDiv_convex γ hp.1 hq.1 hp.2 hq.2 ha hb

end Variational

/-! ### Section 3: Quantum Maps, Quantum Channels, Adjoint, and Data Processing -/

section LinearMapPredicates

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- A `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` is **positive** if it maps positive
semidefinite matrices to positive semidefinite matrices. -/
def IsPositiveMap (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : Prop :=
  ∀ ⦃A⦄, A.PosSemidef → (Φ A).PosSemidef

/-- Definitional expansion of `Matrix.IsPositiveMap`. -/
theorem isPositiveMap_def (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    IsPositiveMap Φ = ∀ ⦃A⦄, A.PosSemidef → (Φ A).PosSemidef := rfl

/-- Characterization of `Matrix.IsPositiveMap`. -/
@[simp, grind =]
theorem isPositiveMap_iff {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsPositiveMap Φ ↔ ∀ ⦃A⦄, A.PosSemidef → (Φ A).PosSemidef := Iff.rfl

/-- A `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` is **star-preserving** if
`Φ Aᴴ = (Φ A)ᴴ` for every matrix `A`. -/
def IsStarPreservingMap (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : Prop :=
  ∀ A, Φ Aᴴ = (Φ A)ᴴ

/-- Definitional expansion of `Matrix.IsStarPreservingMap`. -/
theorem isStarPreservingMap_def (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    IsStarPreservingMap Φ = ∀ A, Φ Aᴴ = (Φ A)ᴴ := rfl

/-- Characterization of `Matrix.IsStarPreservingMap`. -/
@[simp, grind =]
theorem isStarPreservingMap_iff {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsStarPreservingMap Φ ↔ ∀ A, Φ Aᴴ = (Φ A)ᴴ := Iff.rfl

/-- A star-preserving linear map sends Hermitian matrices to Hermitian matrices. -/
theorem IsStarPreservingMap.isHermitian {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsStarPreservingMap Φ) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (Φ A).IsHermitian := by
  rw [IsHermitian, ← hΦ A, hA.eq]

/-- A positive linear map sends Hermitian matrices to Hermitian matrices. -/
theorem IsPositiveMap.isHermitian [Finite m] {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsPositiveMap Φ) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (Φ A).IsHermitian := by
  classical
  have := Fintype.ofFinite m
  rw [← hA.posSemidefPart_sub_neg, map_sub]
  exact (hΦ hA.posSemidef_posSemidefPart).isHermitian.sub
    (hΦ hA.neg.posSemidef_posSemidefPart).isHermitian

/-- Over `ℂ`, every positive linear map is star-preserving (`Φ Aᴴ = (Φ A)ᴴ`). -/
theorem IsPositiveMap.isStarPreservingMap [Finite m] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsPositiveMap Φ) : IsStarPreservingMap Φ := by
  intro A
  let H₁ : Matrix m m ℂ := (2⁻¹ : ℂ) • (A + Aᴴ)
  let H₂ : Matrix m m ℂ := (-(Complex.I / 2)) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm Aᴴ A]
    have hs : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [hs]
  have hH₂ : H₂.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by simp [neg_div]
    rw [hs, ← neg_sub A Aᴴ, smul_neg, ← neg_smul]
  have hΦH₁ : (Φ H₁).IsHermitian := hΦ.isHermitian hH₁
  have hΦH₂ : (Φ H₂).IsHermitian := hΦ.isHermitian hH₂
  have hA_eq : A = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hAh_eq : Aᴴ = H₁ - Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  calc Φ Aᴴ = Φ (H₁ - Complex.I • H₂) := by rw [hAh_eq]
    _ = Φ H₁ - Complex.I • Φ H₂ := by
        rw [map_sub, Φ.map_smul Complex.I H₂]
    _ = (Φ H₁)ᴴ + star Complex.I • (Φ H₂)ᴴ := by
        rw [hΦH₁.eq, hΦH₂.eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = (Φ H₁ + Complex.I • Φ H₂)ᴴ := by
        rw [conjTranspose_add, conjTranspose_smul]
    _ = (Φ (H₁ + Complex.I • H₂))ᴴ := by
        rw [map_add, Φ.map_smul Complex.I H₂]
    _ = (Φ A)ᴴ := by rw [← hA_eq]

/-- A `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` is **trace-preserving** if
`(Φ A).trace = A.trace` for every `A`. -/
def IsTracePreservingMap [Fintype m] [Fintype n] (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : Prop :=
  ∀ A, (Φ A).trace = A.trace

/-- Definitional expansion of `Matrix.IsTracePreservingMap`. -/
theorem isTracePreservingMap_def [Fintype m] [Fintype n]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    IsTracePreservingMap Φ = ∀ A, (Φ A).trace = A.trace := rfl

/-- Characterization of `Matrix.IsTracePreservingMap`. -/
@[simp, grind =]
theorem isTracePreservingMap_iff [Fintype m] [Fintype n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsTracePreservingMap Φ ↔ ∀ A, (Φ A).trace = A.trace := Iff.rfl

/-- Blockwise tensor extension `id_k ⊗ Φ` of a `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜`
to `Matrix (k × m) (k × m) 𝕜 →ₗ[𝕜] Matrix (k × n) (k × n) 𝕜`. -/
def idTensorMap (k : Type*) (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    Matrix (k × m) (k × m) 𝕜 →ₗ[𝕜] Matrix (k × n) (k × n) 𝕜 where
  toFun X := Matrix.of fun p q ↦ Φ (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2
  map_add' X Y := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply]
    have hsub : (X + Y).submatrix (p.1, ·) (q.1, ·) =
        X.submatrix (p.1, ·) (q.1, ·) + Y.submatrix (p.1, ·) (q.1, ·) := rfl
    rw [hsub, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    have hsub : (c • X).submatrix (p.1, ·) (q.1, ·) =
        c • X.submatrix (p.1, ·) (q.1, ·) := rfl
    rw [hsub, map_smul, Matrix.smul_apply]

/-- Definitional expansion of `Matrix.idTensorMap`. -/
theorem idTensorMap_def (k : Type*) (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    idTensorMap k Φ =
      { toFun := fun X ↦ Matrix.of fun p q ↦ Φ (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2
        map_add' := fun X Y ↦ by
          ext p q; exact congr_fun₂ (map_add Φ _ _) p.2 q.2
        map_smul' := fun c X ↦ by
          ext p q; exact congr_fun₂ (map_smul Φ c _) p.2 q.2 } := rfl

/-- Entrywise application formula for `Matrix.idTensorMap`. -/
@[simp, grind =]
theorem idTensorMap_apply (k : Type*) (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (X : Matrix (k × m) (k × m) 𝕜) (p q : k × n) :
    idTensorMap k Φ X p q = Φ (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2 := rfl

/-- `Matrix.idTensorMap` sends the identity map to the identity map. -/
@[simp]
theorem idTensorMap_id (k : Type*) :
    idTensorMap k (LinearMap.id : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) = LinearMap.id := by
  ext1 X; ext p q; rfl

/-- `Matrix.idTensorMap` is functorial under linear-map composition. -/
theorem idTensorMap_comp {p : Type*} (k : Type*)
    (Ψ : Matrix n n 𝕜 →ₗ[𝕜] Matrix p p 𝕜) (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    idTensorMap k (Ψ.comp Φ) = (idTensorMap k Ψ).comp (idTensorMap k Φ) := by
  ext1 X; ext a b; rfl

/-- `Matrix.idTensorMap` preserves trace-preservation. -/
theorem IsTracePreservingMap.idTensorMap {k : Type*} [Fintype k] [Fintype m] [Fintype n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsTracePreservingMap Φ) :
    IsTracePreservingMap (idTensorMap k Φ) := by
  intro X
  simp only [trace, diag_apply, Fintype.sum_prod_type, idTensorMap_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact hΦ (X.submatrix (a, ·) (a, ·))

/-- A `𝕜`-linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` is **completely positive** if
`idTensorMap (Fin k) Φ` is a positive map for every `k : ℕ`. -/
def IsCompletelyPositiveMap (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) : Prop :=
  ∀ k : ℕ, IsPositiveMap (idTensorMap (Fin k) Φ)

/-- Definitional expansion of `Matrix.IsCompletelyPositiveMap`. -/
theorem isCompletelyPositiveMap_def (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    IsCompletelyPositiveMap Φ = ∀ k : ℕ, IsPositiveMap (idTensorMap (Fin k) Φ) := rfl

/-- Characterization of `Matrix.IsCompletelyPositiveMap`. -/
@[simp, grind =]
theorem isCompletelyPositiveMap_iff {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} :
    IsCompletelyPositiveMap Φ ↔ ∀ k : ℕ, IsPositiveMap (idTensorMap (Fin k) Φ) := Iff.rfl

/-- Complete positivity implies positivity of `idTensorMap ι Φ` for every finite index type `ι`.
-/
theorem IsCompletelyPositiveMap.isPositiveMap_idTensorMap {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) (ι : Type*) [Finite ι] :
    IsPositiveMap (idTensorMap ι Φ) := by
  intro X hX
  have := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eM : (ι × m) ≃ (Fin (Fintype.card ι) × m) := e.prodCongr (Equiv.refl m)
  let eN : (ι × n) ≃ (Fin (Fintype.card ι) × n) := e.prodCongr (Equiv.refl n)
  have hsub : (idTensorMap ι Φ X).submatrix eN.symm eN.symm =
      idTensorMap (Fin (Fintype.card ι)) Φ (X.submatrix eM.symm eM.symm) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rfl
  rw [← posSemidef_submatrix_equiv eN.symm, hsub]
  exact hΦ (Fintype.card ι) (hX.submatrix eM.symm)

/-- Every completely positive map is positive. -/
theorem IsCompletelyPositiveMap.isPositiveMap {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (hΦ : IsCompletelyPositiveMap Φ) : IsPositiveMap Φ := by
  intro A hA
  let X : Matrix (Fin 1 × m) (Fin 1 × m) 𝕜 := A.submatrix Prod.snd Prod.snd
  have hX : (idTensorMap (Fin 1) Φ X).PosSemidef := hΦ 1 (hA.submatrix Prod.snd)
  have hA_eq : (idTensorMap (Fin 1) Φ X).submatrix (0, ·) (0, ·) = Φ A := by
    ext i j
    rfl
  rw [← hA_eq]
  exact hX.submatrix (0, ·)

end LinearMapPredicates

section QuantumChannels

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- A `ℂ`-linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is a **quantum channel** (CPTP map) if
it is completely positive and trace-preserving. -/
def IsQuantumChannel [Fintype m] [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  IsCompletelyPositiveMap Φ ∧ IsTracePreservingMap Φ

/-- Definitional expansion of `Matrix.IsQuantumChannel`. -/
theorem isQuantumChannel_def [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel Φ = (IsCompletelyPositiveMap Φ ∧ IsTracePreservingMap Φ) := rfl

/-- Characterization of `Matrix.IsQuantumChannel`. -/
@[simp, grind =]
theorem isQuantumChannel_iff [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsQuantumChannel Φ ↔ IsCompletelyPositiveMap Φ ∧ IsTracePreservingMap Φ := Iff.rfl

/-- A quantum channel is completely positive. -/
theorem IsQuantumChannel.isCompletelyPositiveMap [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    IsCompletelyPositiveMap Φ := hΦ.1

/-- A quantum channel is trace-preserving. -/
theorem IsQuantumChannel.isTracePreservingMap [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    IsTracePreservingMap Φ := hΦ.2

/-- A quantum channel is positive. -/
theorem IsQuantumChannel.isPositiveMap [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    IsPositiveMap Φ := hΦ.1.isPositiveMap

/-- A quantum channel is star-preserving (`Φ Aᴴ = (Φ A)ᴴ`). -/
theorem IsQuantumChannel.isStarPreservingMap [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ) :
    IsStarPreservingMap Φ := hΦ.isPositiveMap.isStarPreservingMap

/-- A quantum channel preserves Hermiticity. -/
theorem IsQuantumChannel.isHermitian [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) : (Φ A).IsHermitian :=
  hΦ.isPositiveMap.isHermitian hA

/-- A quantum channel maps density matrices to density matrices. -/
theorem IsQuantumChannel.isDensityMatrix [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hΦ.isPositiveMap hρ.posSemidef, (hΦ.isTracePreservingMap ρ).trans hρ.trace⟩

/-- The identity linear map is a quantum channel. -/
theorem IsQuantumChannel.id [Fintype m] :
    IsQuantumChannel (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ rfl⟩
  simpa only [idTensorMap_id, LinearMap.id_apply] using hX

/-- The composition of two quantum channels is a quantum channel. -/
theorem IsQuantumChannel.comp {p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : IsQuantumChannel Ψ) (hΦ : IsQuantumChannel Φ) :
    IsQuantumChannel (Ψ.comp Φ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · rw [idTensorMap_comp, LinearMap.comp_apply]
    exact hΨ.1 k (hΦ.1 k hX)
  · simp only [LinearMap.comp_apply]
    exact (hΨ.2 (Φ A)).trans (hΦ.2 A)

/-- Conjugation channel `X ↦ U * X * Uᴴ` associated with a matrix `U : Matrix n m 𝕜`. -/
def unitaryChannel [Fintype m] (U : Matrix n m 𝕜) : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional expansion of `Matrix.unitaryChannel`. -/
theorem unitaryChannel_def [Fintype m] (U : Matrix n m 𝕜) :
    unitaryChannel U =
      { toFun := fun X ↦ U * X * Uᴴ
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } := rfl

/-- Evaluation of `Matrix.unitaryChannel`. -/
@[simp, grind =]
theorem unitaryChannel_apply [Fintype m] (U : Matrix n m 𝕜) (X : Matrix m m 𝕜) :
    unitaryChannel U X = U * X * Uᴴ := rfl

private lemma idTensorMap_conj [Fintype m] {k : Type*} [Fintype k] [DecidableEq k]
    (U : Matrix n m 𝕜) (X : Matrix (k × m) (k × m) 𝕜) :
    idTensorMap k (unitaryChannel U) X =
      ((1 : Matrix k k 𝕜) ⊗ₖ U) * X * ((1 : Matrix k k 𝕜) ⊗ₖ U)ᴴ := by
  have hleft (a : k) (i : n) (d : k) (q : m) :
      (((1 : Matrix k k 𝕜) ⊗ₖ U) * X) (a, i) (d, q) =
        ∑ p : m, U i p * X (a, p) (d, q) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      simp [hca.symm]
    · simp
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [idTensorMap_apply, unitaryChannel_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    hleft, conjTranspose_apply, kronecker_apply, Matrix.one_apply, submatrix_apply]
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_mul, mul_assoc]
  · intro d _ hdb
    simp [hdb.symm]
  · simp

/-- Conjugation by an isometry `U : Matrix n m ℂ` (`Uᴴ * U = 1`) defines a quantum channel. -/
theorem isQuantumChannel_unitaryChannel [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) : IsQuantumChannel (unitaryChannel U) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · rw [idTensorMap_conj]
    exact hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ U)
  · exact trace_conj_of_conjTranspose_mul_self hU A

/-- Conjugation by a unitary matrix `U ∈ Matrix.unitaryGroup m ℂ` defines a quantum channel. -/
theorem isQuantumChannel_unitaryChannel_of_mem_unitaryGroup [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    IsQuantumChannel (unitaryChannel U) :=
  isQuantumChannel_unitaryChannel
    (by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU)

/-- Kraus operator-sum map `X ↦ ∑ r, K r * X * (K r)ᴴ` for a finite family `K : ι → Matrix n m 𝕜`.
-/
def krausChannel {ι : Type*} [Fintype ι] [Fintype m] (K : ι → Matrix n m 𝕜) :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := ∑ r, K r * X * (K r)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional expansion of `Matrix.krausChannel`. -/
theorem krausChannel_def {ι : Type*} [Fintype ι] [Fintype m] (K : ι → Matrix n m 𝕜) :
    krausChannel K =
      { toFun := fun X ↦ ∑ r, K r * X * (K r)ᴴ
        map_add' := fun X Y ↦ by
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        map_smul' := fun c X ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] } := rfl

/-- Evaluation of `Matrix.krausChannel`. -/
@[simp, grind =]
theorem krausChannel_apply {ι : Type*} [Fintype ι] [Fintype m]
    (K : ι → Matrix n m 𝕜) (X : Matrix m m 𝕜) :
    krausChannel K X = ∑ r, K r * X * (K r)ᴴ := rfl

/-- A Kraus map `X ↦ ∑ r, K r * X * (K r)ᴴ` satisfying `∑ r, (K r)ᴴ * K r = 1` is a quantum
channel. -/
theorem isQuantumChannel_krausChannel {ι : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] {K : ι → Matrix n m ℂ} (hK : ∑ r, (K r)ᴴ * K r = 1) :
    IsQuantumChannel (krausChannel K) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hsum : idTensorMap (Fin k) (krausChannel K) X =
        ∑ r, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r) * X *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r)ᴴ := by
      ext ⟨a, i⟩ ⟨b, j⟩
      have hterm (r : ι) :
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r) * X *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r)ᴴ) (a, i) (b, j) =
            (K r * X.submatrix (a, ·) (b, ·) * (K r)ᴴ) i j := by
        simpa [idTensorMap_apply, unitaryChannel_apply] using
          (congr_fun₂ (idTensorMap_conj (K r) X) (a, i) (b, j)).symm
      simp only [idTensorMap_apply, krausChannel_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ (hterm r).symm
    rw [hsum]
    exact posSemidef_sum _ fun r _ ↦
      hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K r)
  · simp only [krausChannel_apply, trace_sum]
    have hcyc (r : ι) : (K r * A * (K r)ᴴ).trace = ((K r)ᴴ * K r * A).trace := by
      rw [trace_mul_cycle]
    simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- The `i`-th partial trace `Matrix.marginalCLM i` over `ℂ`, lifted to a `ℂ`-linear map. -/
def marginalChannel {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (i : ι) :
    Matrix (∀ j, α j) (∀ j, α j) ℂ →ₗ[ℂ] Matrix (α i) (α i) ℂ where
  toFun := marginalCLM i
  map_add' x y := by simp [marginal_add]
  map_smul' c Γ := by simp [marginal_smul]

/-- Definitional expansion of `Matrix.marginalChannel`. -/
theorem marginalChannel_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (i : ι) :
    marginalChannel (α := α) i =
      { toFun := marginalCLM i
        map_add' := fun x y ↦ by simp [marginal_add]
        map_smul' := fun c Γ ↦ by simp [marginal_smul] } := rfl

/-- Evaluation of `Matrix.marginalChannel` agrees with `Matrix.marginalCLM`. -/
@[simp, grind =]
theorem marginalChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (i : ι) (Γ : Matrix (∀ j, α j) (∀ j, α j) ℂ) :
    marginalChannel i Γ = marginalCLM i Γ := rfl

/-- The `i`-th partial trace `Matrix.marginalCLM i` (promoted to `Matrix.marginalChannel i`) is a
quantum channel over `ℂ`. -/
theorem isQuantumChannel_marginalCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (i : ι) : IsQuantumChannel (marginalChannel (α := α) i) := by
  refine ⟨fun k X hX ↦ ?_, fun Γ ↦ ?_⟩
  · let e : (∀ j : {j : ι // j ≠ i}, α j) × (Fin k × α i) ≃ Fin k × (∀ j, α j) :=
      { toFun := fun (τ, (a, x)) ↦ (a, (piSplitRight i α).symm (τ, x))
        invFun := fun (a, σ) ↦ ((piSplitRight i α σ).1, (a, (piSplitRight i α σ).2))
        left_inv := fun (τ, (a, x)) ↦ by simp
        right_inv := fun (a, σ) ↦ by
          change (a, (piSplitRight i α).symm (piSplitRight i α σ)) = (a, σ)
          rw [Equiv.symm_apply_apply] }
    have hpt : idTensorMap (Fin k) (marginalChannel i) X = partialTraceLeft (X.submatrix e e) := by
      ext ⟨a, x⟩ ⟨b, y⟩
      simp [idTensorMap_apply, marginalChannel_apply, marginalCLM_apply, marginal_apply,
        partialTraceLeft_apply, e]
    rw [hpt]
    exact (hX.submatrix e).partialTraceLeft
  · simp [marginalChannel_apply, marginalCLM_apply]

end QuantumChannels

section AdjointAndDPI

variable {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [Fintype n]

/-- The Hilbert–Schmidt adjoint `Φ† : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜` of a linear map
`Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜`, defined explicitly via
`(adjointMap Φ P) i j = (P * Φ (Matrix.single j i 1)).trace`. -/
def adjointMap (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜 where
  toFun P := Matrix.of fun i j ↦ (P * Φ (Matrix.single j i 1)).trace
  map_add' P Q := by
    ext i j
    simp [Matrix.add_mul, trace_add]
  map_smul' c P := by
    ext i j
    simp [Matrix.smul_mul, trace_smul]

/-- Definitional expansion of `Matrix.adjointMap`. -/
theorem adjointMap_def (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :
    adjointMap Φ =
      { toFun := fun P ↦ Matrix.of fun i j ↦ (P * Φ (Matrix.single j i 1)).trace
        map_add' := fun P Q ↦ by ext i j; simp [Matrix.add_mul, trace_add]
        map_smul' := fun c P ↦ by ext i j; simp [Matrix.smul_mul, trace_smul] } := rfl

/-- Entrywise evaluation of `Matrix.adjointMap`. -/
@[simp, grind =]
theorem adjointMap_apply (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (P : Matrix n n 𝕜) (i j : m) :
    adjointMap Φ P i j = (P * Φ (Matrix.single j i 1)).trace := rfl

/-- **Hilbert–Schmidt duality** for `Matrix.adjointMap`:
`(adjointMap Φ P * A).trace = (P * Φ A).trace`. -/
theorem trace_mul_adjointMap_eq [Fintype m] (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (P : Matrix n n 𝕜) (A : Matrix m m 𝕜) :
    (adjointMap Φ P * A).trace = (P * Φ A).trace := by
  have hA : A = ∑ j, ∑ i, A j i • Matrix.single j i (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single A]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_single, smul_eq_mul, mul_one]
  calc (adjointMap Φ P * A).trace
      = ∑ i, ∑ j, (P * Φ (Matrix.single j i 1)).trace * A j i := by
        simp [trace, diag_apply, Matrix.mul_apply, adjointMap_apply]
    _ = ∑ j, ∑ i, A j i * (P * Φ (Matrix.single j i 1)).trace := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = (P * Φ A).trace := by
        conv_rhs => rw [hA]
        simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
          smul_eq_mul]

/-- The Hilbert–Schmidt adjoint of a trace-preserving map is unital: `adjointMap Φ 1 = 1`. -/
theorem IsTracePreservingMap.adjointMap_one [Fintype m] [DecidableEq n]
    {Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hΦ : IsTracePreservingMap Φ) :
    adjointMap Φ 1 = 1 := by
  ext i j
  rw [adjointMap_apply, Matrix.one_mul, hΦ (Matrix.single j i 1), trace]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun k _ ↦ single_apply_of_ne j i (1 : 𝕜) k k ?_
    rintro ⟨rfl, h2⟩
    exact hij h2

/-- Over `ℂ`, the Hilbert–Schmidt adjoint of a positive linear map is positive. -/
theorem IsPositiveMap.adjointMap [Finite m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsPositiveMap Φ) :
    IsPositiveMap (Matrix.adjointMap Φ) := by
  have := Fintype.ofFinite m
  intro P hP
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    rw [conjTranspose_apply, adjointMap_apply, adjointMap_apply, ← trace_conjTranspose,
      conjTranspose_mul, hP.isHermitian.eq, ← hΦ.isStarPreservingMap, trace_mul_comm]
    congr 2
    rw [conjTranspose_single, star_one]
  · have hquad : star x ⬝ᵥ (Matrix.adjointMap Φ P) *ᵥ x =
        (Matrix.adjointMap Φ P * Matrix.vecMulVec x (star x)).trace := by
      simp only [dotProduct, Matrix.mulVec, trace, diag_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, trace_mul_adjointMap_eq]
    exact hP.trace_mul_nonneg (hΦ (posSemidef_vecMulVec_self_star x))

/-- The Hilbert–Schmidt adjoint of a quantum channel preserves POVM effects. -/
theorem IsQuantumChannel.adjointMap_isEffect [Fintype m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    {P : Matrix n n ℂ} (hP : P.IsEffect) : (adjointMap Φ P).IsEffect := by
  refine ⟨hΦ.isPositiveMap.adjointMap hP.posSemidef, ?_⟩
  have hsub : 1 - adjointMap Φ P = adjointMap Φ (1 - P) := by
    rw [map_sub, hΦ.isTracePreservingMap.adjointMap_one]
  rw [hsub]
  exact hΦ.isPositiveMap.adjointMap hP.one_sub.posSemidef

/-- **Data Processing Inequality for quantum hockey-stick divergence**: every quantum channel `Φ`
contracts `hockeyStickDiv γ` on Hermitian matrices `ρ, σ` for all `γ : ℝ`:
`hockeyStickDiv γ (Φ ρ) (Φ σ) ≤ hockeyStickDiv γ ρ σ`. -/
theorem IsQuantumChannel.hockeyStickDiv_le [Fintype m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsQuantumChannel Φ)
    (γ : ℝ) {ρ σ : Matrix m m ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    hockeyStickDiv γ (Φ ρ) (Φ σ) ≤ hockeyStickDiv γ ρ σ := by
  refine (hockeyStickDiv_le_iff_isEffect (hΦ.isHermitian hρ) (hΦ.isHermitian hσ)).mp ?_
  intro P hP
  have hρ_eq : (P * Φ ρ).trace = (adjointMap Φ P * ρ).trace :=
    (trace_mul_adjointMap_eq Φ P ρ).symm
  have hσ_eq : (P * Φ σ).trace = (adjointMap Φ P * σ).trace :=
    (trace_mul_adjointMap_eq Φ P σ).symm
  rw [hρ_eq, hσ_eq]
  linarith [re_trace_mul_sub_le_hockeyStickDiv γ hρ hσ (hΦ.adjointMap_isEffect hP)]

end AdjointAndDPI

/-! ### Section 4: Explicit `Fin 2` Formula and Non-Vacuity / Non-CP Witnesses -/

section FinTwoFormula

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma finTwo_card_symm_zero :
    (finCongr (Fintype.card_fin 2)).symm 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl

private lemma finTwo_card_symm_one :
    (finCongr (Fintype.card_fin 2)).symm 1 =
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Fin.ext (by change (1 : ℕ) = Fintype.card (Fin 2) - 1; rw [Fintype.card_fin])

/-- Exact eigenvalue formula for `posPartTrace A` on an arbitrary `2 × 2` Hermitian matrix
`A : Matrix (Fin 2) (Fin 2) 𝕜`. -/
theorem IsHermitian.posPartTrace_fin_two {A : Matrix (Fin 2) (Fin 2) 𝕜} (hA : A.IsHermitian) :
    posPartTrace A =
      max 0 (((RCLike.re (A 0 0) + RCLike.re (A 1 1)) +
          √((RCLike.re (A 0 0) - RCLike.re (A 1 1)) ^ 2 + 4 * ‖A 0 1‖ ^ 2)) / 2) +
        max 0 (((RCLike.re (A 0 0) + RCLike.re (A 1 1)) -
          √((RCLike.re (A 0 0) - RCLike.re (A 1 1)) ^ 2 + 4 * ‖A 0 1‖ ^ 2)) / 2) := by
  have hsum_eig : posPartTrace A = max 0 hA.maxEigenvalue + max 0 hA.minEigenvalue := by
    rw [hA.posPartTrace_eq_sum_eigenvalues,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))]
    simp only [hA.eigenvalues_apply_equivOfCardEq]
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two,
      IsHermitian.maxEigenvalue_def, IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
      finTwo_card_symm_zero, finTwo_card_symm_one, max_comm (hA.eigenvalues₀ _) 0,
      max_comm (hA.eigenvalues₀ _) 0]
  have htr : RCLike.re A.trace = RCLike.re (A 0 0) + RCLike.re (A 1 1) := by
    rw [trace_fin_two, map_add]
  have h00 : A 0 0 = (RCLike.re (A 0 0) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hA.apply 0 0)).symm
  have h11 : A 1 1 = (RCLike.re (A 1 1) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hA.apply 1 1)).symm
  have h01_10 : RCLike.re (A 0 1 * A 1 0) = ‖A 0 1‖ ^ 2 := by
    simp [← hA.apply 1 0, RCLike.star_def, RCLike.mul_conj]
  have hdet : RCLike.re A.det = RCLike.re (A 0 0) * RCLike.re (A 1 1) - ‖A 0 1‖ ^ 2 := by
    rw [det_fin_two, map_sub, h01_10]
    conv_lhs => lhs; rw [h00, h11, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hdisc : (RCLike.re A.trace) ^ 2 - 4 * RCLike.re A.det =
      (RCLike.re (A 0 0) - RCLike.re (A 1 1)) ^ 2 + 4 * ‖A 0 1‖ ^ 2 := by
    rw [htr, hdet]; ring
  rw [hsum_eig, hA.maxEigenvalue_fin_two, hA.minEigenvalue_fin_two, hdisc, htr]

/-- Exact `2 × 2` Hermitian positive-part trace formula for
`A = Matrix.of !![(a : 𝕜), b; star b, (d : 𝕜)]` (expressed via `Matrix.of`). -/
theorem posPartTrace_fin_two (a d : ℝ) (b : 𝕜) :
    posPartTrace (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then if j = 0 then (a : 𝕜) else b
        else if j = 0 then star b else (d : 𝕜)) =
      max 0 (((a + d) + √((a - d) ^ 2 + 4 * ‖b‖ ^ 2)) / 2) +
        max 0 (((a + d) - √((a - d) ^ 2 + 4 * ‖b‖ ^ 2)) / 2) := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then (a : 𝕜) else b else if j = 0 then star b else (d : 𝕜)
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have h00 : RCLike.re (A 0 0) = a := by simp [A]
  have h11 : RCLike.re (A 1 1) = d := by simp [A]
  have h01 : A 0 1 = b := by simp [A]
  simpa only [h00, h11, h01] using hA.posPartTrace_fin_two

end FinTwoFormula

section Witnesses

/-- **Non-commuting `Fin 2` witness**: on qubits (`Fin 2` over `ℂ`), the pure states `|0⟩⟨0|` and
`|+⟩⟨+|` are non-commuting density matrices with `hockeyStickDiv 1 ρ σ = √2 / 2`, and the
completely dephasing channel `Φ` strictly contracts the divergence to
`hockeyStickDiv 1 (Φ ρ) (Φ σ) = 1 / 2 < √2 / 2`. -/
theorem exists_hockeyStickDiv_witness_fin_two :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ * σ ≠ σ * ρ ∧
      IsQuantumChannel Φ ∧
      0 < hockeyStickDiv 1 (Φ ρ) (Φ σ) ∧
      hockeyStickDiv 1 (Φ ρ) (Φ σ) < hockeyStickDiv 1 ρ σ ∧
      hockeyStickDiv 1 ρ σ = √2 / 2 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ Matrix.single r r 1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := krausChannel K
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    refine ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [ρ, trace_diagonal, Fin.sum_univ_two]
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr <| by
    have hone : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)).PosSemidef := by
      convert posSemidef_vecMulVec_self_star (fun _ : Fin 2 ↦ (1 : ℂ)) using 1
      ext i j
      simp [Matrix.vecMulVec_apply]
    refine ⟨hone.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹), ?_⟩
    simp [σ, trace]
  have hnc : ρ * σ ≠ σ * ρ := fun heq ↦ by
    have h10 := congr_fun₂ heq 1 0
    simp [ρ, σ, Matrix.mul_apply, Fin.sum_univ_two] at h10
  have hK : ∑ r, (K r)ᴴ * K r = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hΦ : IsQuantumChannel Φ := isQuantumChannel_krausChannel hK
  have hdiff : ρ - σ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then (RCLike.ofReal (2⁻¹ : ℝ) : ℂ) else (-2⁻¹ : ℂ)
      else if j = 0 then star (-2⁻¹ : ℂ) else (RCLike.ofReal (-2⁻¹ : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ, σ]; norm_num
  have hval : hockeyStickDiv 1 ρ σ = √2 / 2 := by
    rw [hockeyStickDiv_def, RCLike.ofReal_one, one_smul, hdiff]
    have hpt := posPartTrace_fin_two (2⁻¹ : ℝ) (-2⁻¹ : ℝ) (-2⁻¹ : ℂ)
    rw [hpt]
    have hnorm : ‖(-2⁻¹ : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    have hdisc : ((2⁻¹ : ℝ) - (-2⁻¹ : ℝ)) ^ 2 + 4 * ‖(-2⁻¹ : ℂ)‖ ^ 2 = 2 := by
      rw [hnorm]; norm_num
    have hsum0 : (2⁻¹ : ℝ) + (-2⁻¹ : ℝ) = 0 := by norm_num
    rw [hsum0, hdisc, zero_add, zero_sub]
    have hpos : 0 ≤ √2 / 2 := by positivity
    rw [max_eq_right hpos, max_eq_left (by linarith : (-√2) / 2 ≤ 0), add_zero]
  have hΦρ : Φ ρ = diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, krausChannel_apply, K, ρ, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hΦσ : Φ σ = diagonal ![2⁻¹, 2⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, krausChannel_apply, K, σ, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
  have hΦdiff : Φ ρ - Φ σ =
      diagonal fun i : Fin 2 ↦ (RCLike.ofReal (![2⁻¹, -2⁻¹] i) : ℂ) := by
    rw [hΦρ, hΦσ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp; norm_num
  have hΦval : hockeyStickDiv 1 (Φ ρ) (Φ σ) = 1 / 2 := by
    rw [hockeyStickDiv_def, RCLike.ofReal_one, one_smul, hΦdiff]
    have hpt := posPartTrace_diagonal (𝕜 := ℂ) ![2⁻¹, -2⁻¹]
    rw [hpt, Fin.sum_univ_two]
    norm_num
  have hstrict : (1 / 2 : ℝ) < √2 / 2 := by
    have h1lt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  refine ⟨ρ, σ, Φ, hρ, hσ, hnc, hΦ, ?_, ?_, hval⟩
  · rw [hΦval]; norm_num
  · rw [hΦval, hval]; exact hstrict

/-- Matrix transposition `A ↦ Aᵀ` bundled as a `𝕜`-linear map. -/
def transposeMap (𝕜 m : Type*) [CommSemiring 𝕜] :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜 where
  toFun A := Aᵀ
  map_add' := transpose_add
  map_smul' := transpose_smul

/-- Definitional expansion of `Matrix.transposeMap`. -/
theorem transposeMap_def (𝕜 m : Type*) [CommSemiring 𝕜] :
    transposeMap 𝕜 m =
      { toFun := fun A ↦ Aᵀ
        map_add' := transpose_add
        map_smul' := transpose_smul } := rfl

/-- Evaluation of `Matrix.transposeMap`. -/
@[simp, grind =]
theorem transposeMap_apply (𝕜 m : Type*) [CommSemiring 𝕜] (A : Matrix m m 𝕜) :
    transposeMap 𝕜 m A = Aᵀ := rfl

/-- **Choi / Bell-state counterexample**: on `Fin 2` over `[RCLike 𝕜]`, matrix transposition is
positive and trace-preserving yet NOT completely positive (its `id ⊗ transpose` image on the Bell
projector has quadratic form `-2 < 0` on the singlet vector). -/
theorem not_isCompletelyPositiveMap_transpose_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsPositiveMap (transposeMap 𝕜 (Fin 2)) ∧
      IsTracePreservingMap (transposeMap 𝕜 (Fin 2)) ∧
      ¬IsCompletelyPositiveMap (transposeMap 𝕜 (Fin 2)) := by
  refine ⟨fun A hA ↦ posSemidef_transpose_iff.mpr hA, fun A ↦ trace_transpose A, fun hcp ↦ ?_⟩
  let v : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  let Ω : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := Matrix.vecMulVec v (star v)
  have hΩ : Ω.PosSemidef := posSemidef_vecMulVec_self_star v
  have hΦΩ : (idTensorMap (Fin 2) (transposeMap 𝕜 (Fin 2)) Ω).PosSemidef := hcp 2 hΩ
  let w : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hquad : 0 ≤ star w ⬝ᵥ (idTensorMap (Fin 2) (transposeMap 𝕜 (Fin 2)) Ω) *ᵥ w :=
    hΦΩ.dotProduct_mulVec_nonneg w
  have hval : star w ⬝ᵥ (idTensorMap (Fin 2) (transposeMap 𝕜 (Fin 2)) Ω) *ᵥ w = (-2 : 𝕜) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      idTensorMap_apply, transposeMap_apply, transpose_apply, submatrix_apply, Ω,
      Matrix.vecMulVec_apply, v, w]
    norm_num
  rw [hval] at hquad
  have hre : (0 : ℝ) ≤ RCLike.re (-2 : 𝕜) := (RCLike.nonneg_iff.mp hquad).1
  simp at hre
  norm_num at hre

end Witnesses

end Matrix
