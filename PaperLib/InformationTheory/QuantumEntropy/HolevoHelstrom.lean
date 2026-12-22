module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantum Trace Distance Extensions, Holevo–Helstrom Theorem, and Pure-State Bridges

This module extends `Matrix.traceDist` (`PaperLib.InformationTheory.QuantumEntropy.Fidelity`),
`Matrix.IsEffect` / `Matrix.posPartTrace`
(`PaperLib.InformationTheory.QuantumEntropy.QuantumChannels`), and `Matrix.pureVecDensity`
(`PaperLib.InformationTheory.QuantumEntropy.Bipartite`) on `Matrix m m 𝕜` over `[RCLike 𝕜]`
(`ℝ` or `ℂ`) under standard Lean axioms:

1. **Additional properties of quantum trace distance (`Matrix.traceDist`)**: strict positivity on
   distinct matrices, conjugate-transpose invariance, unitary conjugation invariance, and affine
   mixture homogeneity `D((1 - p)ρ + pτ, (1 - p)σ + pτ) = |1 - p| D(ρ, σ)`.
2. **Additional properties of quantum effects (`Matrix.IsEffect`)**: convexity over `ℝ`,
   inclusion of orthogonal projections (`IsStarProjection`), and Born-rule expectation bounds
   `0 ≤ Re Tr(E * ρ) ≤ 1` on density matrices.
3. **Holevo–Helstrom variational trace theorem and optimal projector**: connecting
   `Matrix.posPartTrace (ρ - σ)` to `Matrix.traceDist ρ σ` for Hermitian operators of equal real
   trace, proving `|Re Tr(E * (ρ - σ))| ≤ D(ρ, σ)` via `Matrix.re_trace_mul_le_posPartTrace`,
   and showing the spectral projector `Matrix.helstromProjector ρ σ` onto the nonnegative eigenspace
   of `ρ - σ` is an orthogonal projection and effect attaining equality.
4. **Rank-one pure-state bridges (`Matrix.pureVecDensity`)**: connecting `pureVecDensity` to
   `vecMulVec` and `star v ⬝ᵥ v = 1`, Born-rule expectation identities `Tr(A * |v⟩⟨v|) = ⟨v, A v⟩`,
   pure-state overlap `Tr(|v⟩⟨v| * |w⟩⟨w|) = ‖star v ⬝ᵥ w‖ ^ 2`, and `traceDist_pureVecDensity_eq`
   via `Matrix.traceDist_vecMulVec`.
5. **Concrete `Fin 2` qubit separation witnesses**: explicit qubit pure-state trace distance,
   Helstrom projector saturation against suboptimal effects, and sharpness counterexamples showing
   neither `E.PosSemidef` nor `(1 - E).PosSemidef` alone suffices for `Matrix.IsEffect`.

## Main declarations

- `Matrix.traceDist_pos_iff_ne`, `Matrix.traceDist_conjTranspose`,
  `Matrix.traceDist_unitary_conj`, `Matrix.traceDist_smul_sub_smul`.
- `Matrix.IsEffect.convex`, `Matrix.IsEffect.of_isStarProjection`,
  `Matrix.IsEffect.re_trace_mul_nonneg`,
  `Matrix.IsEffect.re_trace_mul_le_trace_of_posSemidef`, `Matrix.IsEffect.re_trace_mul_le_one`,
  `Matrix.IsEffect.re_trace_mul_mem_Icc`.
- `Matrix.posPartTrace_eq_add_re_trace_div_two`, `Matrix.posPartTrace_sub_eq_traceDist`,
  `Matrix.IsEffect.re_trace_mul_sub_le_traceDist`,
  `Matrix.IsEffect.abs_re_trace_mul_sub_le_traceDist`,
  `Matrix.IsDensityMatrix.re_trace_mul_sub_le_traceDist`,
  `Matrix.IsDensityMatrix.abs_re_trace_mul_sub_le_traceDist`, `Matrix.helstromProjector`,
  `Matrix.helstromProjector_def`, `Matrix.isStarProjection_helstromProjector`,
  `Matrix.isEffect_helstromProjector`, `Matrix.re_trace_helstromProjector_mul_sub`,
  `Matrix.abs_re_trace_helstromProjector_mul_sub`,
  `Matrix.IsDensityMatrix.re_trace_helstromProjector_mul_sub`,
  `Matrix.IsDensityMatrix.abs_re_trace_helstromProjector_mul_sub`,
  `Matrix.exists_isEffect_re_trace_mul_sub_eq_traceDist`, `Matrix.traceDist_eq_sSup_isEffect`.
- `Matrix.pureVecDensity_eq_vecMulVec`, `Matrix.trace_pureVecDensity_eq_star_dotProduct`,
  `Matrix.star_dotProduct_self_eq_one_iff`,
  `Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct`, `Matrix.trace_mul_pureVecDensity`,
  `Matrix.trace_pureVecDensity_mul`, `Matrix.trace_pureVecDensity_mul_pureVecDensity`,
  `Matrix.re_trace_pureVecDensity_mul_pureVecDensity`, `Matrix.traceDist_pureVecDensity_eq`.
- `Matrix.traceDist_pureVecDensity_fin_two_witness`, `Matrix.exists_helstrom_saturation_fin_two`,
  `Matrix.exists_not_isEffect`.

## References

* Nana Liu, *Fundamental questions on robustness and accuracy for classical and quantum learning
  algorithms*, arXiv:2602.15079 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

/-! ### Section 1: Quantum Trace Distance Extensions -/

section TraceDist

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- Positivity of the quantum trace distance on distinct matrices. -/
theorem traceDist_pos_iff_ne {ρ σ : Matrix m m 𝕜} : 0 < traceDist ρ σ ↔ ρ ≠ σ := by
  rw [lt_iff_le_and_ne, and_iff_right (traceDist_nonneg ρ σ), ne_comm, Ne, traceDist_eq_zero_iff]

/-- Conjugate transposition preserves the quantum trace distance. -/
@[simp, grind =]
theorem traceDist_conjTranspose (ρ σ : Matrix m m 𝕜) :
    traceDist ρᴴ σᴴ = traceDist ρ σ := by
  rw [traceDist_def, traceDist_def, ← conjTranspose_sub, schattenNorm_conjTranspose zero_lt_one]

/-- Unitary conjugation invariance of the quantum trace distance:
`D(U * ρ * Uᴴ, U * σ * Uᴴ) = D(ρ, σ)`. -/
@[simp, grind =]
theorem traceDist_unitary_conj (U : unitaryGroup m 𝕜) (ρ σ : Matrix m m 𝕜) :
    traceDist ((U : Matrix m m 𝕜) * ρ * (U : Matrix m m 𝕜)ᴴ)
      ((U : Matrix m m 𝕜) * σ * (U : Matrix m m 𝕜)ᴴ) = traceDist ρ σ := by
  rw [traceDist_def, traceDist_def, ← sub_mul, ← mul_sub, ← star_eq_conjTranspose,
    ← Unitary.coe_star, schattenNorm_mul_unitary, schattenNorm_unitary_mul]

/-- Affine mixture homogeneity of the quantum trace distance:
`D((1 - p) • ρ + p • τ, (1 - p) • σ + p • τ) = |1 - p| * D(ρ, σ)`. -/
theorem traceDist_smul_sub_smul (p : ℝ) (ρ σ τ : Matrix m m 𝕜) :
    traceDist ((1 - p) • ρ + p • τ) ((1 - p) • σ + p • τ) = |1 - p| * traceDist ρ σ := by
  have hdiff : ((1 - p) • ρ + p • τ) - ((1 - p) • σ + p • τ) =
      ((1 - p : ℝ) : 𝕜) • (ρ - σ) := by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜), add_sub_add_right_eq_sub, smul_sub]
  rw [traceDist_def, traceDist_def, hdiff, schattenNorm_smul zero_lt_one, RCLike.norm_ofReal]
  ring

end TraceDist

/-! ### Section 2: Quantum Effect Convexity and Born Expectation Bounds -/

section Effects

section EffectConvex

variable {m 𝕜 : Type*} [DecidableEq m] [RCLike 𝕜]

/-- The set of `m × m` quantum effects over `𝕜` is convex over `ℝ`. -/
theorem IsEffect.convex : Convex ℝ {E : Matrix m m 𝕜 | E.IsEffect} := by
  intro E₁ hE₁ E₂ hE₂ a b ha hb hab
  refine ⟨(hE₁.posSemidef.smul ha).add (hE₂.posSemidef.smul hb), ?_⟩
  have hsub : (1 : Matrix m m 𝕜) - (a • E₁ + b • E₂) = a • (1 - E₁) + b • (1 - E₂) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [hsub]
  exact (hE₁.one_sub.posSemidef.smul ha).add (hE₂.one_sub.posSemidef.smul hb)

end EffectConvex

section EffectTrace

variable {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]

private lemma posSemidef_of_isStarProjection {P : Matrix m m 𝕜} (hP : IsStarProjection P) :
    P.PosSemidef := by
  have hsq : Pᴴ * P = P := by
    rw [isHermitian_iff_isSelfAdjoint.mpr hP.isSelfAdjoint, hP.isIdempotentElem.eq]
  rw [← hsq]
  exact posSemidef_conjTranspose_mul_self P

private lemma posSemidef_re_trace_mul_nonneg {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  open scoped MatrixOrder in
  have hS : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have htr : (A * B).trace = (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).trace := by
    calc (A * B).trace = (CFC.sqrt A * CFC.sqrt A * B).trace := by rw [hsq]
      _ = (CFC.sqrt A * B * CFC.sqrt A).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm (CFC.sqrt A)]
      _ = (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).trace := by rw [hS.isHermitian.eq]
  rw [htr, ← (hB.mul_mul_conjTranspose_same (CFC.sqrt A)).schattenNorm_one]
  exact schattenNorm_nonneg 1 _

variable [DecidableEq m]

/-- Every orthogonal projection (`IsStarProjection`) is a quantum effect. -/
theorem IsEffect.of_isStarProjection {P : Matrix m m 𝕜} (hP : IsStarProjection P) :
    P.IsEffect :=
  ⟨posSemidef_of_isStarProjection hP, posSemidef_of_isStarProjection hP.one_sub⟩

/-- Born-rule nonnegativity: for any effect `E` and positive semidefinite `ρ`,
`0 ≤ RCLike.re (E * ρ).trace`. -/
theorem IsEffect.re_trace_mul_nonneg {E ρ : Matrix m m 𝕜} (hE : E.IsEffect)
    (hρ : ρ.PosSemidef) : 0 ≤ RCLike.re (E * ρ).trace :=
  posSemidef_re_trace_mul_nonneg hE.posSemidef hρ

/-- Born-rule monotonicity: for any effect `E` and positive semidefinite `ρ`,
`RCLike.re (E * ρ).trace ≤ RCLike.re ρ.trace`. -/
theorem IsEffect.re_trace_mul_le_trace_of_posSemidef {E ρ : Matrix m m 𝕜}
    (hE : E.IsEffect) (hρ : ρ.PosSemidef) : RCLike.re (E * ρ).trace ≤ RCLike.re ρ.trace := by
  have hnn := hE.one_sub.re_trace_mul_nonneg hρ
  rw [sub_mul, one_mul, trace_sub, map_sub, sub_nonneg] at hnn
  exact hnn

/-- Born-rule probability upper bound: for any effect `E` and density matrix `ρ`,
`RCLike.re (E * ρ).trace ≤ 1`. -/
theorem IsEffect.re_trace_mul_le_one {E ρ : Matrix m m 𝕜} (hE : E.IsEffect)
    (hρ : ρ.IsDensityMatrix) : RCLike.re (E * ρ).trace ≤ 1 :=
  (hE.re_trace_mul_le_trace_of_posSemidef hρ.posSemidef).trans_eq hρ.re_trace

/-- Born-rule probability interval: for any effect `E` and density matrix `ρ`,
`RCLike.re (E * ρ).trace ∈ Set.Icc 0 1`. -/
theorem IsEffect.re_trace_mul_mem_Icc {E ρ : Matrix m m 𝕜} (hE : E.IsEffect)
    (hρ : ρ.IsDensityMatrix) : RCLike.re (E * ρ).trace ∈ Set.Icc 0 1 :=
  ⟨hE.re_trace_mul_nonneg hρ.posSemidef, hE.re_trace_mul_le_one hρ⟩

end EffectTrace

end Effects

/-! ### Section 3: Holevo–Helstrom Variational Trace Theorem and Optimal Projector -/

section HolevoHelstrom

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

private lemma schattenNorm_one_of_isHermitian {Δ : Matrix m m 𝕜} (hΔ : Δ.IsHermitian) :
    schattenNorm 1 Δ = ∑ i : m, |hΔ.eigenvalues i| := by
  open scoped MatrixOrder in
  let Δabs : Matrix m m 𝕜 := cfc (fun x : ℝ ↦ |x|) Δ
  have hΔabs_psd : Δabs.PosSemidef :=
    posSemidef_cfc_of_nonneg fun t _ ↦ abs_nonneg t
  have hsqrt : CFC.sqrt (Δᴴ * Δ) = Δabs := by
    refine CFC.sqrt_unique ?_ hΔabs_psd.nonneg
    dsimp only [Δabs]
    rw [← cfc_mul (hf := Δ.finite_real_spectrum.continuousOn _)
      (hg := Δ.finite_real_spectrum.continuousOn _)]
    calc cfc (fun x : ℝ ↦ |x| * |x|) Δ
        = cfc (fun x : ℝ ↦ x * x) Δ := cfc_congr fun x _ ↦ abs_mul_abs_self x
      _ = cfc (fun x : ℝ ↦ x) Δ * cfc (fun x : ℝ ↦ x) Δ :=
          cfc_mul (hf := Δ.finite_real_spectrum.continuousOn _)
            (hg := Δ.finite_real_spectrum.continuousOn _)
      _ = Δ * Δ := by rw [cfc_id' ℝ Δ hΔ.isSelfAdjoint]
      _ = Δᴴ * Δ := by rw [hΔ.eq]
  rw [schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt]
  rw [hΔ.trace_cfc (fun x : ℝ ↦ |x|), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

/-- For any Hermitian matrix `Δ`, its spectral positive-part trace equals
`(schattenNorm 1 Δ + RCLike.re Δ.trace) / 2`. -/
theorem posPartTrace_eq_add_re_trace_div_two {Δ : Matrix m m 𝕜} (hΔ : Δ.IsHermitian) :
    posPartTrace Δ = (schattenNorm 1 Δ + RCLike.re Δ.trace) / 2 := by
  rw [hΔ.posPartTrace_eq_sum_eigenvalues, schattenNorm_one_of_isHermitian hΔ,
    hΔ.trace_eq_sum_eigenvalues, map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_re]
  rcases le_total 0 (hΔ.eigenvalues i) with hi | hi
  · rw [max_eq_left hi, abs_of_nonneg hi]; ring
  · rw [max_eq_right hi, abs_of_nonpos hi]; ring

/-- For Hermitian matrices `ρ, σ` of equal real trace, `posPartTrace (ρ - σ) = traceDist ρ σ`. -/
theorem posPartTrace_sub_eq_traceDist {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    posPartTrace (ρ - σ) = traceDist ρ σ := by
  rw [posPartTrace_eq_add_re_trace_div_two (hρ.sub hσ), trace_sub, map_sub, htr, sub_self,
    add_zero, traceDist_def]

/-- **Holevo–Helstrom upper bound (signed)**: for Hermitian operators `ρ, σ` of equal real trace
and any quantum effect `E`, `RCLike.re (E * (ρ - σ)).trace ≤ traceDist ρ σ`. -/
theorem IsEffect.re_trace_mul_sub_le_traceDist {ρ σ E : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) (hE : E.IsEffect) :
    RCLike.re (E * (ρ - σ)).trace ≤ traceDist ρ σ :=
  (re_trace_mul_le_posPartTrace (hρ.sub hσ) hE).trans_eq (posPartTrace_sub_eq_traceDist hρ hσ htr)

/-- **Holevo–Helstrom upper bound (absolute value)**: for Hermitian operators `ρ, σ` of equal real
trace and any quantum effect `E`, `|RCLike.re (E * (ρ - σ)).trace| ≤ traceDist ρ σ`. -/
theorem IsEffect.abs_re_trace_mul_sub_le_traceDist {ρ σ E : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) (hE : E.IsEffect) :
    |RCLike.re (E * (ρ - σ)).trace| ≤ traceDist ρ σ := by
  have hpos : RCLike.re (E * (ρ - σ)).trace ≤ traceDist ρ σ :=
    hE.re_trace_mul_sub_le_traceDist hρ hσ htr
  have hneg : -RCLike.re (E * (ρ - σ)).trace ≤ traceDist ρ σ := by
    have hswap := hE.re_trace_mul_sub_le_traceDist hσ hρ htr.symm
    rw [traceDist_comm] at hswap
    simpa only [← neg_sub ρ σ, mul_neg, trace_neg, map_neg] using hswap
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- **Holevo–Helstrom inequality for density matrices (signed)**: for any two density matrices
`ρ, σ` and any quantum effect `E`, `RCLike.re (E * (ρ - σ)).trace ≤ traceDist ρ σ`. -/
theorem IsDensityMatrix.re_trace_mul_sub_le_traceDist {ρ σ E : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hE : E.IsEffect) :
    RCLike.re (E * (ρ - σ)).trace ≤ traceDist ρ σ :=
  hE.re_trace_mul_sub_le_traceDist hρ.isHermitian hσ.isHermitian
    (hρ.re_trace.trans hσ.re_trace.symm)

/-- **Holevo–Helstrom inequality for density matrices**: for any two density matrices `ρ, σ` and
any quantum effect `E`, `|RCLike.re (E * (ρ - σ)).trace| ≤ traceDist ρ σ`. -/
theorem IsDensityMatrix.abs_re_trace_mul_sub_le_traceDist {ρ σ E : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hE : E.IsEffect) :
    |RCLike.re (E * (ρ - σ)).trace| ≤ traceDist ρ σ :=
  hE.abs_re_trace_mul_sub_le_traceDist hρ.isHermitian hσ.isHermitian
    (hρ.re_trace.trans hσ.re_trace.symm)

/-- The **Helstrom optimal projector** `cfc (Set.Ici 0).indicator (1 : ℝ → ℝ) (ρ - σ)`, i.e., the
orthogonal spectral projection onto the nonnegative eigenspace of `ρ - σ`. -/
def helstromProjector (ρ σ : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  cfc ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) (ρ - σ)

/-- Definitional expansion of `Matrix.helstromProjector`. -/
theorem helstromProjector_def (ρ σ : Matrix m m 𝕜) :
    helstromProjector ρ σ = cfc ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) (ρ - σ) := by rfl

/-- The Helstrom projector is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_helstromProjector (ρ σ : Matrix m m 𝕜) :
    IsStarProjection (helstromProjector ρ σ) :=
  TauCeti.isStarProjection_cfc_indicator (ρ - σ) (Set.Ici 0)

/-- The Helstrom projector is a quantum effect (`IsEffect`). -/
theorem isEffect_helstromProjector (ρ σ : Matrix m m 𝕜) :
    (helstromProjector ρ σ).IsEffect :=
  IsEffect.of_isStarProjection (isStarProjection_helstromProjector ρ σ)

/-- **Holevo–Helstrom saturation**: for Hermitian operators `ρ, σ` of equal real trace,
`helstromProjector ρ σ` achieves
`RCLike.re (helstromProjector ρ σ * (ρ - σ)).trace = traceDist ρ σ`. -/
theorem re_trace_helstromProjector_mul_sub {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    RCLike.re (helstromProjector ρ σ * (ρ - σ)).trace = traceDist ρ σ := by
  set Δ : Matrix m m 𝕜 := ρ - σ
  have hΔ : Δ.IsHermitian := hρ.sub hσ
  have hmul : helstromProjector ρ σ * Δ = cfc (fun x : ℝ ↦ max x 0) Δ := by
    rw [helstromProjector_def, hΔ.cfc_mul]
    refine cfc_congr fun x _ ↦ ?_
    rcases le_total 0 x with hx | hx
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, max_eq_left hx]
    · rcases eq_or_lt_of_le hx with rfl | hxlt
      · simp
      · rw [Set.indicator_of_notMem (not_le_of_gt hxlt), zero_mul, max_eq_right hx]
  rw [hmul, ← posPartTrace_eq_re_trace_cfc, posPartTrace_sub_eq_traceDist hρ hσ htr]

/-- **Holevo–Helstrom saturation (absolute value)**: for Hermitian operators `ρ, σ` of equal real
trace, `|RCLike.re (helstromProjector ρ σ * (ρ - σ)).trace| = traceDist ρ σ`. -/
theorem abs_re_trace_helstromProjector_mul_sub {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    |RCLike.re (helstromProjector ρ σ * (ρ - σ)).trace| = traceDist ρ σ := by
  rw [re_trace_helstromProjector_mul_sub hρ hσ htr, abs_of_nonneg (traceDist_nonneg ρ σ)]

/-- Holevo–Helstrom saturation specialized to density matrices. -/
theorem IsDensityMatrix.re_trace_helstromProjector_mul_sub {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    RCLike.re (helstromProjector ρ σ * (ρ - σ)).trace = traceDist ρ σ :=
  Matrix.re_trace_helstromProjector_mul_sub hρ.isHermitian hσ.isHermitian
    (hρ.re_trace.trans hσ.re_trace.symm)

/-- Absolute-value Holevo–Helstrom saturation specialized to density matrices. -/
theorem IsDensityMatrix.abs_re_trace_helstromProjector_mul_sub {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    |RCLike.re (helstromProjector ρ σ * (ρ - σ)).trace| = traceDist ρ σ :=
  Matrix.abs_re_trace_helstromProjector_mul_sub hρ.isHermitian hσ.isHermitian
    (hρ.re_trace.trans hσ.re_trace.symm)

/-- Existence of an optimal quantum effect achieving `traceDist ρ σ`. -/
theorem exists_isEffect_re_trace_mul_sub_eq_traceDist {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    ∃ E : Matrix m m 𝕜, E.IsEffect ∧ RCLike.re (E * (ρ - σ)).trace = traceDist ρ σ :=
  ⟨helstromProjector ρ σ, isEffect_helstromProjector ρ σ,
    re_trace_helstromProjector_mul_sub hρ hσ htr⟩

/-- **Holevo–Helstrom variational characterization of trace distance**: for Hermitian operators
`ρ, σ` of equal real trace (in particular density matrices),
`traceDist ρ σ = sSup {r : ℝ | ∃ E : Matrix m m 𝕜, E.IsEffect ∧ RCLike.re (E * (ρ - σ)).trace = r}`.
-/
theorem traceDist_eq_sSup_isEffect {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (htr : RCLike.re ρ.trace = RCLike.re σ.trace) :
    traceDist ρ σ =
      sSup {r : ℝ | ∃ E : Matrix m m 𝕜, E.IsEffect ∧ RCLike.re (E * (ρ - σ)).trace = r} := by
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨traceDist ρ σ, ?_⟩ ⟨helstromProjector ρ σ,
      isEffect_helstromProjector ρ σ, re_trace_helstromProjector_mul_sub hρ hσ htr⟩
    rintro r ⟨E, hE, rfl⟩
    exact hE.re_trace_mul_sub_le_traceDist hρ hσ htr
  · refine csSup_le ⟨traceDist ρ σ, helstromProjector ρ σ, isEffect_helstromProjector ρ σ,
      re_trace_helstromProjector_mul_sub hρ hσ htr⟩ ?_
    rintro r ⟨E, hE, rfl⟩
    exact hE.re_trace_mul_sub_le_traceDist hρ hσ htr

end HolevoHelstrom

/-! ### Section 4: Pure-State Outer Product Bridges (`Matrix.pureVecDensity`) -/

section PureVecDensityBridges

variable {m 𝕜 : Type*} [RCLike 𝕜]

/-- Bridge identifying `Matrix.pureVecDensity v` with `Matrix.vecMulVec v (star v)`. -/
theorem pureVecDensity_eq_vecMulVec (v : m → 𝕜) :
    pureVecDensity v = Matrix.vecMulVec v (star v) := by
  ext i j
  rfl

variable [Fintype m]

/-- The trace of `pureVecDensity v` equals `star v ⬝ᵥ v`. -/
theorem trace_pureVecDensity_eq_star_dotProduct (v : m → 𝕜) :
    (pureVecDensity v).trace = star v ⬝ᵥ v := by
  rw [pureVecDensity_eq_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Equivalence between `star v ⬝ᵥ v = 1` and `∑ i, ‖v i‖ ^ 2 = 1`. -/
theorem star_dotProduct_self_eq_one_iff (v : m → 𝕜) :
    star v ⬝ᵥ v = 1 ↔ ∑ i : m, ‖v i‖ ^ 2 = 1 := by
  have h : star v ⬝ᵥ v = ((∑ i : m, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [dotProduct, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
  rw [h, ← RCLike.ofReal_one]
  exact RCLike.ofReal_injective.eq_iff

/-- Normalization via `star v ⬝ᵥ v = 1` makes `pureVecDensity v` a density matrix. -/
theorem isDensityMatrix_pureVecDensity_of_star_dotProduct {v : m → 𝕜} (hv : star v ⬝ᵥ v = 1) :
    (pureVecDensity v).IsDensityMatrix :=
  isDensityMatrix_pureVecDensity ((star_dotProduct_self_eq_one_iff v).mp hv)

/-- Expectation value of `A` in `pureVecDensity v`: `Tr(A * |v⟩⟨v|) = ⟨v, A v⟩`. -/
@[simp, grind =]
theorem trace_mul_pureVecDensity (A : Matrix m m 𝕜) (v : m → 𝕜) :
    (A * pureVecDensity v).trace = star v ⬝ᵥ A *ᵥ v := by
  rw [pureVecDensity_eq_vecMulVec, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Expectation value of `A` in `pureVecDensity v`: `Tr(|v⟩⟨v| * A) = ⟨v, A v⟩`. -/
@[simp, grind =]
theorem trace_pureVecDensity_mul (v : m → 𝕜) (A : Matrix m m 𝕜) :
    (pureVecDensity v * A).trace = star v ⬝ᵥ A *ᵥ v := by
  rw [trace_mul_comm, trace_mul_pureVecDensity]

/-- Overlap trace between two pure-state matrices:
`Tr(pureVecDensity v * pureVecDensity w) = ((‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : 𝕜)`. -/
theorem trace_pureVecDensity_mul_pureVecDensity (v w : m → 𝕜) :
    (pureVecDensity v * pureVecDensity w).trace = ((‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : 𝕜) := by
  rw [trace_mul_pureVecDensity, pureVecDensity_eq_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, smul_eq_mul, star_dotProduct w v, RCLike.star_def, RCLike.mul_conj,
    ← RCLike.ofReal_pow]

/-- Real-valued overlap trace between two pure-state matrices:
`RCLike.re (pureVecDensity v * pureVecDensity w).trace = ‖star v ⬝ᵥ w‖ ^ 2`. -/
theorem re_trace_pureVecDensity_mul_pureVecDensity (v w : m → 𝕜) :
    RCLike.re (pureVecDensity v * pureVecDensity w).trace = ‖star v ⬝ᵥ w‖ ^ 2 := by
  rw [trace_pureVecDensity_mul_pureVecDensity, RCLike.ofReal_re]

/-- **Pure-state trace distance formula on `Matrix.pureVecDensity`**: for any unit vectors
`v, w : m → 𝕜` (`∑ i, ‖v i‖ ^ 2 = 1` and `∑ i, ‖w i‖ ^ 2 = 1`),
`traceDist (pureVecDensity v) (pureVecDensity w) = Real.sqrt (1 - ‖star v ⬝ᵥ w‖ ^ 2)`. -/
theorem traceDist_pureVecDensity_eq [DecidableEq m] {v w : m → 𝕜}
    (hv : ∑ i : m, ‖v i‖ ^ 2 = 1) (hw : ∑ i : m, ‖w i‖ ^ 2 = 1) :
    traceDist (pureVecDensity v) (pureVecDensity w) = Real.sqrt (1 - ‖star v ⬝ᵥ w‖ ^ 2) := by
  rw [pureVecDensity_eq_vecMulVec, pureVecDensity_eq_vecMulVec]
  exact traceDist_vecMulVec hv hw

end PureVecDensityBridges

/-! ### Section 5: Concrete `Fin 2` Qubit Separation Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` qubit pure-state trace distance witness**: the computational basis state
`ψ = ![1, 0]` and the complex superposition `φ = ![3 / 5, (4 / 5) * I]` are normalized pure states
over `ℂ` with `0 < traceDist (pureVecDensity ψ) (pureVecDensity φ) = 4 / 5 < 1`. -/
theorem traceDist_pureVecDensity_fin_two_witness :
    let ψ : Fin 2 → ℂ := ![1, 0]
    let φ : Fin 2 → ℂ := ![⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩]
    (pureVecDensity ψ).IsDensityMatrix ∧ (pureVecDensity φ).IsDensityMatrix ∧
      pureVecDensity ψ ≠ pureVecDensity φ ∧
      0 < traceDist (pureVecDensity ψ) (pureVecDensity φ) ∧
      traceDist (pureVecDensity ψ) (pureVecDensity φ) < 1 ∧
      traceDist (pureVecDensity ψ) (pureVecDensity φ) = 4 / 5 := by
  dsimp only
  let ψ : Fin 2 → ℂ := ![1, 0]
  let φ : Fin 2 → ℂ := ![⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩]
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    simp [ψ, dotProduct, Fin.sum_univ_two]
  have hφ : star φ ⬝ᵥ φ = 1 := by
    refine Complex.ext ?_ ?_
    · simp [φ, dotProduct, Fin.sum_univ_two]
      norm_num
    · simp [φ, dotProduct, Fin.sum_univ_two]
  have hρ : (pureVecDensity ψ).IsDensityMatrix :=
    isDensityMatrix_pureVecDensity_of_star_dotProduct hψ
  have hσ : (pureVecDensity φ).IsDensityMatrix :=
    isDensityMatrix_pureVecDensity_of_star_dotProduct hφ
  have hdist : traceDist (pureVecDensity ψ) (pureVecDensity φ) = 4 / 5 := by
    rw [traceDist_pureVecDensity_eq ((star_dotProduct_self_eq_one_iff ψ).mp hψ)
      ((star_dotProduct_self_eq_one_iff φ).mp hφ)]
    have hdot : star ψ ⬝ᵥ φ = ((3 / 5 : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [ψ, φ, dotProduct, Fin.sum_univ_two]
      · simp [ψ, φ, dotProduct, Fin.sum_univ_two]
    rw [hdot, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : 0 < traceDist (pureVecDensity ψ) (pureVecDensity φ) := by rw [hdist]; norm_num
  have hlt1 : traceDist (pureVecDensity ψ) (pureVecDensity φ) < 1 := by rw [hdist]; norm_num
  have hne : pureVecDensity ψ ≠ pureVecDensity φ := traceDist_pos_iff_ne.mp hpos
  exact ⟨hρ, hσ, hne, hpos, hlt1, hdist⟩

/-- **Holevo–Helstrom saturation witness on `Fin 2` over `ℂ`**: there exist distinct qubit density
matrices `ρ, σ`, the optimal Helstrom projector `E = helstromProjector ρ σ`, and a suboptimal effect
`E₀ = (2⁻¹ : ℝ) • 1` such that `E` is an orthogonal projection and effect achieving
`RCLike.re (E * (ρ - σ)).trace = traceDist ρ σ = 4 / 5`, strictly exceeding
`RCLike.re (E₀ * (ρ - σ)).trace = 0`. -/
theorem exists_helstrom_saturation_fin_two :
    ∃ ρ σ E E₀ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ ≠ σ ∧
      IsStarProjection E ∧ E.IsEffect ∧ E₀.IsEffect ∧
      RCLike.re (E₀ * (ρ - σ)).trace < RCLike.re (E * (ρ - σ)).trace ∧
      RCLike.re (E * (ρ - σ)).trace = traceDist ρ σ := by
  let ψ : Fin 2 → ℂ := ![1, 0]
  let φ : Fin 2 → ℂ := ![⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := pureVecDensity ψ
  let σ : Matrix (Fin 2) (Fin 2) ℂ := pureVecDensity φ
  let E : Matrix (Fin 2) (Fin 2) ℂ := helstromProjector ρ σ
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨hρ, hσ, hne, hpos, -, -⟩ := traceDist_pureVecDensity_fin_two_witness
  have hEproj : IsStarProjection E := isStarProjection_helstromProjector ρ σ
  have hE : E.IsEffect := isEffect_helstromProjector ρ σ
  have hE₀ : E₀.IsEffect := by
    have hhalf : (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 - (2⁻¹ : ℝ)) • (0 : Matrix (Fin 2) (Fin 2) ℂ) +
          (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp
    rw [show E₀ = _ from hhalf]
    exact IsEffect.convex isEffect_zero isEffect_one (by norm_num) (by norm_num) (by norm_num)
  have hsat : RCLike.re (E * (ρ - σ)).trace = traceDist ρ σ :=
    hρ.re_trace_helstromProjector_mul_sub hσ
  have hsubopt : RCLike.re (E₀ * (ρ - σ)).trace = 0 := by
    have htrρ : ρ.trace = 1 := hρ.trace
    have htrσ : σ.trace = 1 := hσ.trace
    simp [E₀, trace_sub, htrρ, htrσ]
  exact ⟨ρ, σ, E, E₀, hρ, hσ, hne, hEproj, hE, hE₀, by linarith, hsat⟩

/-- **Sharpness counterexamples for `Matrix.IsEffect`**: on `Fin 2` over `ℂ`, `diagonal ![2, 0]` is
positive semidefinite yet violates `(1 - E).PosSemidef`, while `diagonal ![-1, 0]` satisfies
`(1 - E).PosSemidef` yet violates `E.PosSemidef`. -/
theorem exists_not_isEffect :
    (∃ E : Matrix (Fin 2) (Fin 2) ℂ, E.PosSemidef ∧ ¬E.IsEffect) ∧
    (∃ E : Matrix (Fin 2) (Fin 2) ℂ, (1 - E).PosSemidef ∧ ¬E.IsEffect) := by
  refine ⟨⟨diagonal ![2, 0], ?_, ?_⟩, ⟨diagonal ![-1, 0], ?_, ?_⟩⟩
  · rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · intro h
    have h1 : (1 - diagonal (![2, 0] : Fin 2 → ℂ)) = diagonal ![(-1 : ℂ), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      norm_num
    have hpsd := h.one_sub.posSemidef
    rw [h1, posSemidef_diagonal_iff] at hpsd
    have h0 := hpsd 0
    norm_num at h0
  · have h1 : (1 - diagonal (![-1, 0] : Fin 2 → ℂ)) = diagonal ![(2 : ℂ), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      norm_num
    rw [h1, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  · intro h
    have hpsd := h.posSemidef
    rw [posSemidef_diagonal_iff] at hpsd
    have h0 := hpsd 0
    norm_num at h0

end Witnesses

end Matrix
