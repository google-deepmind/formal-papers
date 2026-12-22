module

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Schatten Isometric Invariance, Powers–Størmer Inequality, and Root-Fidelity Complements

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
extends `PaperLib.InformationTheory.QuantumEntropy.Fidelity` with:

1. General `p > 0` isometric invariance of Schatten norms
   (`Matrix.schattenNorm_conj_of_conjTranspose_mul_self`).
2. Root-fidelity trace and diagonal evaluation identities
   (`Matrix.re_trace_sqrt_mul_sqrt_le_rootFidelity`,
   `Matrix.rootFidelity_le_sqrt_re_trace_mul_re_trace`, `Matrix.rootFidelity_diagonal`).
3. Identification of the quantum trace distance `Matrix.traceDist` with the quantum hockey-stick
   divergence at `γ = 1` (`Matrix.traceDist_eq_hockeyStickDiv`).
4. The **Powers–Størmer inequality** (1970):
   `‖√ρ - √σ‖₂² ≤ ‖ρ - σ‖₁` for positive semidefinite matrices `ρ` and `σ`
   (`Matrix.PosSemidef.sq_schattenNorm_two_sqrt_sub_le_schattenNorm_one`).
5. Explicit `Fin 2` qubit witnesses exhibiting both strict inequality for non-commuting pure states
   and exact equality for orthogonal pure states (`Matrix.exists_powersStormer_witness_fin_two`,
   `Matrix.exists_powersStormer_equality_fin_two`).

## Main declarations

- `Matrix.schattenNorm_conj_of_conjTranspose_mul_self`.
- `Matrix.re_trace_sqrt_mul_sqrt_le_rootFidelity`,
  `Matrix.rootFidelity_le_sqrt_re_trace_mul_re_trace`, `Matrix.rootFidelity_diagonal`.
- `Matrix.traceDist_eq_hockeyStickDiv`.
- `Matrix.PosSemidef.sq_schattenNorm_two_sqrt_sub_le_schattenNorm_one`.
- `Matrix.exists_powersStormer_witness_fin_two`, `Matrix.exists_powersStormer_equality_fin_two`.

## References

* Youle Wang, Guangxi Li, Xin Wang, *Variational quantum Gibbs state preparation with a
  truncated Taylor series*, arXiv:2005.08797 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. General Schatten-p Isometric Invariance and Root-Fidelity Complements -/

section RootFidelityComplements

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma re_trace_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace :=
  (RCLike.nonneg_iff.mp hA.trace_nonneg).1

omit [DecidableEq n] in
open scoped Matrix.Norms.Frobenius in
private lemma re_trace_mul_nonneg_of_posSemidef {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  have h := hA.re_frobenius_inner_nonneg hB
  rwa [frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq] at h

/-- Isometric conjugation `A ↦ W * A * Wᴴ` (`Wᴴ * W = 1`) preserves `Matrix.schattenNorm` for
all `p > 0`. -/
theorem schattenNorm_conj_of_conjTranspose_mul_self {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1)
    {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    schattenNorm p (W * A * Wᴴ) = schattenNorm p A := by
  have hS : (W * CFC.abs A * Wᴴ).PosSemidef :=
    (posSemidef_conj_iff_of_conjTranspose_mul_self hW).mpr (posSemidef_abs A)
  have habs_conj : CFC.abs (W * A * Wᴴ) = W * CFC.abs A * Wᴴ := by
    have hsq : (W * CFC.abs A * Wᴴ) * (W * CFC.abs A * Wᴴ) = (W * A * Wᴴ)ᴴ * (W * A * Wᴴ) := by
      calc (W * CFC.abs A * Wᴴ) * (W * CFC.abs A * Wᴴ)
          = W * CFC.abs A * (Wᴴ * W) * CFC.abs A * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (CFC.abs A * CFC.abs A) * Wᴴ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
        _ = W * (Aᴴ * A) * Wᴴ := by rw [abs_mul_self]
        _ = (W * Aᴴ) * (Wᴴ * W) * (A * Wᴴ) := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
        _ = (W * A * Wᴴ)ᴴ * (W * A * Wᴴ) := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [CFC.abs, star_eq_conjTranspose, ← hsq]
    exact CFC.sqrt_mul_self _ hS.nonneg
  rw [schattenNorm_eq_re_trace_rpow, schattenNorm_eq_re_trace_rpow,
    habs_conj, CFC.rpow_eq_cfc_real hS.nonneg, CFC.rpow_eq_cfc_real (CFC.abs_nonneg A),
    cfc_conj_of_conjTranspose_mul_self hW (f := fun x : ℝ ↦ x ^ p) (Real.zero_rpow hp.ne')
      (CFC.abs A),
    trace_conj_of_conjTranspose_mul_self hW]

/-- For any square matrices `ρ, σ : Matrix n n 𝕜`, `Re Tr(√ρ √σ) ≤ rootFidelity ρ σ`. -/
theorem re_trace_sqrt_mul_sqrt_le_rootFidelity (ρ σ : Matrix n n 𝕜) :
    RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace ≤ rootFidelity ρ σ := by
  rw [rootFidelity_def]
  exact re_trace_le_schattenNorm_one _

/-- **Cauchy–Schwarz upper bound on root fidelity**: for positive semidefinite matrices `ρ, σ`,
`rootFidelity ρ σ ≤ √(Re Tr ρ * Re Tr σ)`. -/
theorem rootFidelity_le_sqrt_re_trace_mul_re_trace {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ Real.sqrt (RCLike.re ρ.trace * RCLike.re σ.trace) := by
  have hsq : rootFidelity ρ σ ^ 2 ≤ RCLike.re ρ.trace * RCLike.re σ.trace := by
    rw [rootFidelity_def]
    calc schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) ^ 2
        ≤ RCLike.re ((CFC.sqrt ρ)ᴴ * CFC.sqrt ρ).trace *
            RCLike.re ((CFC.sqrt σ)ᴴ * CFC.sqrt σ).trace :=
          schattenNorm_one_mul_sq_le_re_trace (CFC.sqrt ρ) (CFC.sqrt σ)
      _ = RCLike.re ρ.trace * RCLike.re σ.trace := by
          rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq,
            (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq,
            CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Diagonal evaluation of root fidelity**: for nonnegative `a, b : n → ℝ`,
`rootFidelity (diag a) (diag b) = ∑ i, √(a i * b i)`. -/
theorem rootFidelity_diagonal {a b : n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    rootFidelity (diagonal fun i ↦ (a i : 𝕜)) (diagonal fun i ↦ (b i : 𝕜)) =
      ∑ i, Real.sqrt (a i * b i) := by
  have hdiag_psd (c : n → ℝ) (hc : ∀ i, 0 ≤ c i) :
      (diagonal fun i ↦ (c i : 𝕜)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ by simp [RCLike.ofReal_nonneg, hc i]
  have hsqrt_diag (c : n → ℝ) (hc : ∀ i, 0 ≤ c i) :
      CFC.sqrt (diagonal fun i ↦ (c i : 𝕜)) = diagonal fun i ↦ (Real.sqrt (c i) : 𝕜) := by
    let D : Matrix n n 𝕜 := diagonal fun i ↦ (Real.sqrt (c i) : 𝕜)
    have hD : D.PosSemidef := hdiag_psd (fun i ↦ Real.sqrt (c i)) fun i ↦ Real.sqrt_nonneg _
    refine CFC.sqrt_unique ?_ hD.nonneg
    rw [diagonal_mul_diagonal]
    congr 1; funext i; rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hc i)]
  have hmul : (diagonal fun i ↦ (Real.sqrt (a i) : 𝕜)) * (diagonal fun i ↦ (b i : 𝕜)) *
      (diagonal fun i ↦ (Real.sqrt (a i) : 𝕜)) = diagonal fun i ↦ ((a i * b i : ℝ) : 𝕜) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, mul_right_comm, Real.mul_self_sqrt (ha i)]
  rw [(hdiag_psd b hb).rootFidelity_eq_re_trace_sqrt, hsqrt_diag a ha, hmul,
    hsqrt_diag (fun i ↦ a i * b i) (fun i ↦ mul_nonneg (ha i) (hb i)),
    trace_diagonal, map_sum]
  simp

end RootFidelityComplements

/-! ### 2. Hockey-Stick Representation of Trace Distance and Powers–Størmer Inequality -/

section HockeyStickAndPowersStormer

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_abs_eq_posPart_add_negPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    CFC.abs A = hA.posSemidefPart + hA.neg.posSemidefPart := by
  have hsum : (hA.posSemidefPart + hA.neg.posSemidefPart).PosSemidef :=
    hA.posSemidef_posSemidefPart.add hA.neg.posSemidef_posSemidefPart
  have hsq : (hA.posSemidefPart + hA.neg.posSemidefPart) *
      (hA.posSemidefPart + hA.neg.posSemidefPart) = Aᴴ * A := by
    have hmul : (hA.posSemidefPart + hA.neg.posSemidefPart) *
        (hA.posSemidefPart + hA.neg.posSemidefPart) =
        (hA.posSemidefPart - hA.neg.posSemidefPart) *
        (hA.posSemidefPart - hA.neg.posSemidefPart) := by
      rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub,
        hA.posSemidefPart_mul_neg, hA.neg_mul_posSemidefPart]
      abel
    rw [hmul, hA.posSemidefPart_sub_neg, hA.eq]
  rw [CFC.abs, star_eq_conjTranspose, ← hsq]
  exact CFC.sqrt_mul_self _ hsum.nonneg

/-- **Identification of trace distance with the hockey-stick divergence at `γ = 1`**: for Hermitian
matrices `ρ, σ` of equal trace, `traceDist ρ σ = hockeyStickDiv 1 ρ σ`. -/
theorem traceDist_eq_hockeyStickDiv {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (htr : ρ.trace = σ.trace) :
    traceDist ρ σ = hockeyStickDiv 1 ρ σ := by
  have hA : (ρ - σ).IsHermitian := hρ.sub hσ
  have hAtr : RCLike.re (ρ - σ).trace = 0 := by rw [trace_sub, htr, sub_self, map_zero]
  have hbal : RCLike.re hA.neg.posSemidefPart.trace = RCLike.re hA.posSemidefPart.trace := by
    have h := congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) hA.posSemidefPart_sub_neg
    rw [trace_sub, map_sub, hAtr] at h
    linarith
  rw [traceDist_def, schattenNorm_eq_re_trace_rpow,
    CFC.rpow_one _ (CFC.abs_nonneg _), div_self one_ne_zero, Real.rpow_one,
    cfc_abs_eq_posPart_add_negPart hA, trace_add, map_add, hbal,
    show hockeyStickDiv 1 ρ σ = posPartTrace (ρ - σ) by simp [hockeyStickDiv_def],
    posPartTrace_eq hA]
  ring

/-- **Powers–Størmer inequality** (1970): for positive semidefinite matrices `ρ, σ : Matrix n n 𝕜`,
`‖√ρ - √σ‖₂² ≤ ‖ρ - σ‖₁`. -/
theorem PosSemidef.sq_schattenNorm_two_sqrt_sub_le_schattenNorm_one {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 ≤ schattenNorm 1 (ρ - σ) := by
  let A : Matrix n n 𝕜 := CFC.sqrt ρ
  let B : Matrix n n 𝕜 := CFC.sqrt σ
  let X : Matrix n n 𝕜 := A - B
  have hA_psd : A.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hB_psd : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hX : X.IsHermitian := hA_psd.isHermitian.sub hB_psd.isHermitian
  have hA2 : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hB2 : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  let S : Matrix n n 𝕜 := cfc (fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1) X
  let Xp : Matrix n n 𝕜 := hX.posSemidefPart
  let Xm : Matrix n n 𝕜 := hX.neg.posSemidefPart
  have hS_herm : S.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hS_unit : star S * S = 1 := by
    rw [Matrix.star_eq_conjTranspose, hS_herm.eq, ← cfc_mul _ _ X
      (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
    have hone : (fun t : ℝ ↦ (if 0 ≤ t then (1 : ℝ) else -1) *
        (if 0 ≤ t then (1 : ℝ) else -1)) = fun _ ↦ (1 : ℝ) := by
      funext t; split_ifs <;> norm_num
    rw [hone, cfc_const (1 : ℝ) X hX.isSelfAdjoint, map_one]
  let U : unitaryGroup n 𝕜 := ⟨S, Unitary.mem_iff.mpr ⟨hS_unit, by
    rw [Matrix.star_eq_conjTranspose, hS_herm.eq] at hS_unit ⊢; exact hS_unit⟩⟩
  have hSX : S * X = Xp + Xm := by
    dsimp only [S, Xp, Xm]
    rw [hX.cfc_mul, hX.posSemidefPart_eq_cfc, hX.neg.posSemidefPart_eq_cfc,
      ← cfc_comp_neg (fun t : ℝ ↦ max t 0) X,
      ← cfc_add X _ _ (X.finite_real_spectrum.continuousOn _)
        (X.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 ≤ t
    · simp [ht]
    · have hlt : t < 0 := lt_of_not_ge ht
      simp [ht, max_eq_right hlt.le, max_eq_left (neg_nonneg.mpr hlt.le)]
  have hcomm : S * X = X * S := by rw [hX.cfc_mul, hX.mul_cfc]; simp_rw [mul_comm]
  have hdiff : (2 : ℝ) • (ρ - σ) = (A + B) * X + X * (A + B) := by
    rw [← hA2, ← hB2, two_smul]
    change (A * A - B * B) + (A * A - B * B) = (A + B) * (A - B) + (A - B) * (A + B)
    noncomm_ring
  have htrace_eq : RCLike.re (S * (ρ - σ)).trace = RCLike.re ((Xp + Xm) * (A + B)).trace := by
    have h2tr : 2 * RCLike.re (S * (ρ - σ)).trace =
        2 * RCLike.re ((Xp + Xm) * (A + B)).trace := by
      calc 2 * RCLike.re (S * (ρ - σ)).trace
          = RCLike.re (S * ((2 : ℝ) • (ρ - σ))).trace := by
              rw [mul_smul_comm, trace_smul, RCLike.smul_re]
        _ = RCLike.re (S * (A + B) * X).trace + RCLike.re (S * X * (A + B)).trace := by
              rw [hdiff, mul_add, trace_add, map_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = RCLike.re (X * S * (A + B)).trace + RCLike.re (S * X * (A + B)).trace := by
              rw [trace_mul_cycle S (A + B) X]
        _ = 2 * RCLike.re ((Xp + Xm) * (A + B)).trace := by rw [← hcomm, hSX]; ring
    linarith
  have hprod_id : (Xp + Xm) * (A + B) = X * X + (2 : ℝ) • (Xp * B) + (2 : ℝ) • (Xm * A) := by
    have hX_sub : Xp - Xm = X := hX.posSemidefPart_sub_neg
    have hAB1 : A + B = (2 : ℝ) • B + (Xp - Xm) := by
      rw [hX_sub, two_smul]; change A + B = B + B + (A - B); abel
    have hAB2 : A + B = (2 : ℝ) • A - (Xp - Xm) := by
      rw [hX_sub, two_smul]; change A + B = A + A - (A - B); abel
    have hXp_mul : Xp * (A + B) = Xp * Xp + (2 : ℝ) • (Xp * B) := by
      rw [hAB1, mul_add, mul_sub, hX.posSemidefPart_mul_neg, sub_zero, mul_smul_comm]; abel
    have hXm_mul : Xm * (A + B) = Xm * Xm + (2 : ℝ) • (Xm * A) := by
      rw [hAB2, mul_sub, mul_sub, hX.neg_mul_posSemidefPart, zero_sub, sub_neg_eq_add,
        mul_smul_comm]; abel
    have hXX : X * X = Xp * Xp + Xm * Xm := by
      rw [← hX_sub, sub_mul, mul_sub, mul_sub, hX.posSemidefPart_mul_neg,
        hX.neg_mul_posSemidefPart]; abel
    rw [add_mul, hXp_mul, hXm_mul, hXX]; abel
  have hb1 : 0 ≤ RCLike.re ((2 : ℝ) • (Xp * B)).trace := by
    rw [trace_smul, RCLike.smul_re]
    exact mul_nonneg (by norm_num)
      (re_trace_mul_nonneg_of_posSemidef hX.posSemidef_posSemidefPart hB_psd)
  have hb2 : 0 ≤ RCLike.re ((2 : ℝ) • (Xm * A)).trace := by
    rw [trace_smul, RCLike.smul_re]
    exact mul_nonneg (by norm_num)
      (re_trace_mul_nonneg_of_posSemidef hX.neg.posSemidef_posSemidefPart hA_psd)
  calc schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2
      = RCLike.re (X * X).trace := by rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hX.eq]
    _ ≤ RCLike.re ((Xp + Xm) * (A + B)).trace := by
          rw [hprod_id, trace_add, trace_add, map_add, map_add]; linarith
    _ = RCLike.re ((U : Matrix n n 𝕜) * (ρ - σ)).trace := htrace_eq.symm
    _ ≤ schattenNorm 1 ((U : Matrix n n 𝕜) * (ρ - σ)) := re_trace_le_schattenNorm_one _
    _ = schattenNorm 1 (ρ - σ) := schattenNorm_unitary_mul 1 U (ρ - σ)

end HockeyStickAndPowersStormer

/-! ### 3. `Fin 2` Qubit Witnesses for Powers–Størmer -/

section Witnesses

/-- **Non-commuting `Fin 2` strict Powers–Størmer witness**: on qubits (`Fin 2` over any
`[RCLike 𝕜]`), `ρ = |+⟩⟨+|` and `σ = |0⟩⟨0|` are non-commuting pure density matrices satisfying
`‖√ρ - √σ‖₂² = 1`, `‖ρ - σ‖₁ = √2`, and strict inequality `0 < ‖√ρ - √σ‖₂² < ‖ρ - σ‖₁`. -/
theorem exists_powersStormer_witness_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ * σ ≠ σ * ρ ∧
      schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 = 1 ∧
      schattenNorm 1 (ρ - σ) = √2 ∧
      0 < schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 ∧
      schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 < schattenNorm 1 (ρ - σ) := by
  let ψ : Fin 2 → 𝕜 := ![((√2 / 2 : ℝ) : 𝕜), ((√2 / 2 : ℝ) : 𝕜)]
  let φ : Fin 2 → 𝕜 := ![1, 0]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := vecMulVec ψ (star ψ)
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := vecMulVec φ (star φ)
  have hsq2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hmul2 : (√2 / 2 : ℝ) * (√2 / 2 : ℝ) = 1 / 2 := by rw [← sq]; exact hsq2
  have hψ : ∑ i : Fin 2, ‖ψ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.norm_ofReal, sq_abs, hsq2]
    norm_num
  have hφ : ∑ i : Fin 2, ‖φ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]; simp [φ]
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_vecMulVec_of_norm_sq hψ
  have hσ : σ.IsDensityMatrix := isDensityMatrix_vecMulVec_of_norm_sq hφ
  have hdot : ‖star ψ ⬝ᵥ φ‖ = √2 / 2 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [ψ, φ, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
      RCLike.star_def, RCLike.conj_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ √2 / 2)]
  have hnc : ρ * σ ≠ σ * ρ := fun heq ↦ by
    have h01 := congr_fun₂ heq 0 1
    simp only [ρ, σ, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ψ, φ,
      RCLike.star_def, RCLike.conj_ofReal, map_one, map_zero,
      mul_zero, zero_mul, one_mul, add_zero] at h01
    have hre := congrArg RCLike.re h01
    rw [map_zero, ← RCLike.ofReal_mul, RCLike.ofReal_re, hmul2] at hre
    norm_num at hre
  have hsqrt_ρ : CFC.sqrt ρ = ρ := sqrt_vecMulVec_self hψ
  have hsqrt_σ : CFC.sqrt σ = σ := sqrt_vecMulVec_self hφ
  have hρ2 : ρ * ρ = ρ := by
    calc ρ * ρ = CFC.sqrt ρ * CFC.sqrt ρ := by rw [hsqrt_ρ]
      _ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hσ2 : σ * σ = σ := by
    calc σ * σ = CFC.sqrt σ * CFC.sqrt σ := by rw [hsqrt_σ]
      _ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have htr_ρσ : RCLike.re (ρ * σ).trace = 1 / 2 := by
    have htr : (ρ * σ).trace = ((1 / 2 : ℝ) : 𝕜) := by
      simp only [ρ, σ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ψ, φ, RCLike.star_def, RCLike.conj_ofReal, map_one, map_zero,
        mul_zero, mul_one, zero_mul, add_zero]
      rw [← RCLike.ofReal_mul, hmul2]
    rw [htr, RCLike.ofReal_re]
  have hn2 : schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 = 1 := by
    rw [hsqrt_ρ, hsqrt_σ, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      (hρ.isHermitian.sub hσ.isHermitian).eq, sub_mul, mul_sub, mul_sub, hρ2, hσ2,
      trace_sub, trace_sub, trace_sub, map_sub, map_sub, map_sub, trace_mul_comm σ ρ,
      hρ.re_trace, hσ.re_trace, htr_ρσ]
    ring
  have hn1 : schattenNorm 1 (ρ - σ) = √2 := by
    have htd := traceDist_vecMulVec hψ hφ
    change traceDist ρ σ = √(1 - ‖star ψ ⬝ᵥ φ‖ ^ 2) at htd
    rw [traceDist_def] at htd
    have hsqrt_half : √(1 - (√2 / 2 : ℝ) ^ 2) = √2 / 2 := by
      rw [hsq2, show (1 : ℝ) - 1 / 2 = (√2 / 2) ^ 2 by rw [hsq2]; norm_num,
        Real.sqrt_sq (by positivity)]
    rw [hdot, hsqrt_half] at htd
    linarith
  have h1_lt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨ρ, σ, hρ, hσ, hnc, hn2, hn1, by rw [hn2]; norm_num, by rw [hn2, hn1]; exact h1_lt⟩

/-- **Orthogonal pure-state Powers–Størmer equality witness**: on qubits (`Fin 2` over any
`[RCLike 𝕜]`), `ρ = |1⟩⟨1|` and `σ = |0⟩⟨0|` satisfy `ρ * σ = 0` and attain equality
`‖√ρ - √σ‖₂² = ‖ρ - σ‖₁ = 2`. -/
theorem exists_powersStormer_equality_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ * σ = 0 ∧
      schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 = 2 ∧
      schattenNorm 1 (ρ - σ) = 2 ∧
      schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 = schattenNorm 1 (ρ - σ) := by
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (a i : 𝕜)
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (b i : 𝕜)
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> simp [a]
  have hb : ∀ i, 0 ≤ b i := fun i ↦ by fin_cases i <;> simp [b]
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr
    ⟨posSemidef_diagonal_iff.mpr fun i ↦ by simp [RCLike.ofReal_nonneg, ha i],
      by simp [ρ, a, trace_diagonal]⟩
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr
    ⟨posSemidef_diagonal_iff.mpr fun i ↦ by simp [RCLike.ofReal_nonneg, hb i],
      by simp [σ, b, trace_diagonal]⟩
  have horth : ρ * σ = 0 := by
    rw [diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp [a, b]
  have hsqrt_ρ : CFC.sqrt ρ = ρ := by
    refine CFC.sqrt_unique ?_ hρ.posSemidef.nonneg
    rw [diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp [a]
  have hsqrt_σ : CFC.sqrt σ = σ := by
    refine CFC.sqrt_unique ?_ hσ.posSemidef.nonneg
    rw [diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp [b]
  have hρ2 : ρ * ρ = ρ := by
    calc ρ * ρ = CFC.sqrt ρ * CFC.sqrt ρ := by rw [hsqrt_ρ]
      _ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hσ2 : σ * σ = σ := by
    calc σ * σ = CFC.sqrt σ * CFC.sqrt σ := by rw [hsqrt_σ]
      _ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hn2 : schattenNorm 2 (CFC.sqrt ρ - CFC.sqrt σ) ^ 2 = 2 := by
    rw [hsqrt_ρ, hsqrt_σ, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      (hρ.isHermitian.sub hσ.isHermitian).eq, sub_mul, mul_sub, mul_sub, hρ2, hσ2,
      horth, trace_sub, trace_sub, trace_sub, map_sub, map_sub, map_sub, trace_mul_comm σ ρ,
      horth, trace_zero, map_zero, hρ.re_trace, hσ.re_trace]
    norm_num
  have hdiff : ρ - σ = diagonal fun i : Fin 2 ↦ ((if i = 0 then (-1 : ℝ) else 1 : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, σ, a, b]
  have hn1 : schattenNorm 1 (ρ - σ) = 2 := by
    have htd : traceDist ρ σ = 1 := by
      rw [traceDist_eq_hockeyStickDiv hρ.isHermitian hσ.isHermitian
          (hρ.trace.trans hσ.trace.symm),
        hockeyStickDiv_def, RCLike.ofReal_one, one_smul, hdiff,
        posPartTrace_diagonal (𝕜 := 𝕜) fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1,
        Fin.sum_univ_two]
      norm_num
    rw [traceDist_def] at htd
    linarith
  exact ⟨ρ, σ, hρ, hσ, horth, hn2, hn1, hn2.trans hn1.symm⟩

end Witnesses

end Matrix
