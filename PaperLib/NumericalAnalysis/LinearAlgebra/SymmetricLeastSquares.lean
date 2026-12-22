module

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.UnitaryProcrustes
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Matrix Least Squares, Diagonal Lyapunov Formula, and Multi-Secant Conditions

Algebraic, variational, and spectral theory for symmetric-constrained Frobenius matrix least
squares, the diagonal Hadamard formula for `Matrix.lyapunovSolve`, the Yasuda–Hirai spectral
enclosure, and Schnabel's multi-secant characterizations over arbitrary finite index sets, built
on `PaperLib.Analysis.Matrix.ContinuousLyapunov` and
`PaperLib.NumericalAnalysis.LinearAlgebra.UnitaryProcrustes`:

1. **Diagonal Hadamard formula for continuous-time Lyapunov equations**:
   - Entrywise characterization `Matrix.diagonal_lyapunov_iff` and
     `Matrix.lyapunovSolve_diagonal_apply` for `Matrix.lyapunovSolve (diagonal d) F`.
2. **Symmetric-constrained Frobenius least squares**:
   - The symmetric least-squares operator `Matrix.symmFrobeniusLeastSquares`, symmetric trace
     expansion, equivalence between normal-equation symmetrized stationarity and the Gram
     Lyapunov equation, symmetric Pythagorean splitting, and unique global symmetric optimality.
3. **Yasuda–Hirai spectral enclosure and Schnabel multi-secant characterizations**:
   - Generalized Rayleigh quotient identity for symmetric Lyapunov eigenpairs, positive-definiteness
     preservation, similarity of `M⁻¹ * W` to `(CFC.sqrt M)⁻¹ * W * (CFC.sqrt M)⁻¹`, the
     Yasuda–Hirai spectral interval enclosure for ordered eigenvalues, Schnabel's necessary and
     sufficient conditions for symmetric and positive-definite multi-secant interpolation
     `Y = A * S`.

## Main declarations

- Diagonal Lyapunov formula: `Matrix.diagonal_lyapunov_iff`, `Matrix.lyapunovSolve_diagonal_apply`.
- Symmetric Frobenius least squares: `Matrix.symmFrobeniusLeastSquares`,
  `Matrix.frobenius_norm_sub_mul_sq_eq_trace`, `Matrix.symmPart_gram_mul_sub_eq_zero_iff`,
  `Matrix.frobenius_norm_sub_mul_sq_eq_add_of_lyapunov`,
  `Matrix.isStrictMin_symmFrobeniusLeastSquares`.
- Yasuda–Hirai & Schnabel theory: `Matrix.eigenpair_lyapunov_eq_div`,
  `Matrix.posDef_of_lyapunov_posDef`, `Matrix.spectrum_inv_mul_eq_range_eigenvaluesInc`,
  `Matrix.eigenvaluesInc_mem_Icc_sInf_sSup_spectrum_inv_mul`,
  `Matrix.exists_isSymm_mul_eq_iff_isSymm`, `Matrix.exists_posDef_mul_eq_iff_posDef`.

## References

* Giulia Ferrandi, Michiel E. Hochstenbach, *Limited memory gradient methods for unconstrained
  optimization*, arXiv:2308.15145 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Matrix

/-! ### 1. Internal Frobenius and Matrix Helpers -/

private lemma frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (U V : Matrix m n ℝ) : ⟪U, V⟫_ℝ = (Uᵀ * V).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul]
  congr 1

private lemma trace_transpose_mul_of_isSymm {m : Type*} [Fintype m]
    {A Δ : Matrix m m ℝ} (hΔ : Δ.IsSymm) : (Aᵀ * Δ).trace = (A * Δ).trace := by
  calc
    (Aᵀ * Δ).trace = ((Aᵀ * Δ)ᵀ).trace := (trace_transpose _).symm
    _ = (Δᵀ * A).trace := by rw [transpose_mul, transpose_transpose]
    _ = (Δ * A).trace := by rw [hΔ.eq]
    _ = (A * Δ).trace := trace_mul_comm Δ A

private lemma matrix_eq_zero_of_mul_mulVec_injective {n m k : Type*} [Fintype m]
    {S : Matrix n m ℝ} (hS : Function.Injective S.mulVec) {M : Matrix m k ℝ}
    (hSM : S * M = 0) : M = 0 := by
  ext i j
  have hcol : S *ᵥ (fun r ↦ M r j) = 0 := by
    ext r
    have hr := congr_fun (congr_fun hSM r) j
    simpa only [mulVec, dotProduct, Matrix.mul_apply, Matrix.zero_apply, Pi.zero_apply] using hr
  have hv : (fun r ↦ M r j) = 0 := hS (by rw [hcol, mulVec_zero])
  exact congr_fun hv i

/-! ### 2. Diagonal Hadamard Formula for Continuous-Time Lyapunov Equations -/

section DiagonalContinuousLyapunov

variable {m : Type*} [Fintype m]

/-- Hadamard diagonal Lyapunov equivalence: for `∀ i, 0 < d i`,
`diagonal d * B + B * diagonal d = F` holds if and only if `∀ i j, B i j = F i j / (d i + d j)`. -/
theorem diagonal_lyapunov_iff [DecidableEq m] {d : m → ℝ} (hd : ∀ i, 0 < d i)
    (B F : Matrix m m ℝ) :
    diagonal d * B + B * diagonal d = F ↔ ∀ i j, B i j = F i j / (d i + d j) := by
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    change (diagonal d * B) i j + (B * diagonal d) i j = F i j at hij
    rw [diagonal_mul, mul_diagonal] at hij
    have hpos : d i + d j ≠ 0 := (add_pos (hd i) (hd j)).ne'
    exact eq_div_of_mul_eq hpos (by linarith)
  · intro h
    ext i j
    change (diagonal d * B) i j + (B * diagonal d) i j = F i j
    rw [diagonal_mul, mul_diagonal, h i j]
    have hpos : d i + d j ≠ 0 := (add_pos (hd i) (hd j)).ne'
    calc
      d i * (F i j / (d i + d j)) + F i j / (d i + d j) * d j
          = ((d i + d j) * F i j) / (d i + d j) := by ring
      _ = F i j := by rw [mul_div_cancel_left₀ _ hpos]

/-- Entrywise formula for `lyapunovSolve (diagonal d) F` when `∀ i, 0 < d i`. -/
theorem lyapunovSolve_diagonal_apply [DecidableEq m] {d : m → ℝ} (hd : ∀ i, 0 < d i)
    (F : Matrix m m ℝ) (i j : m) :
    lyapunovSolve (diagonal d) F i j = F i j / (d i + d j) := by
  have hpd : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
  exact (diagonal_lyapunov_iff hd _ F).mp (hpd.mul_lyapunovSolve_add F) i j

end DiagonalContinuousLyapunov

/-! ### 3. Symmetric-Constrained Frobenius Least Squares -/

section SymmetricFrobeniusLS

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Symmetric-constrained Frobenius least-squares operator
`lyapunovSolve (Sᵀ * S) ((2 : ℝ) • symmPart (Sᵀ * Y))`. -/
noncomputable def symmFrobeniusLeastSquares (S Y : Matrix n m ℝ) : Matrix m m ℝ :=
  lyapunovSolve (Sᵀ * S) ((2 : ℝ) • symmPart (Sᵀ * Y))

/-- Definitional expansion of `Matrix.symmFrobeniusLeastSquares`. -/
theorem symmFrobeniusLeastSquares_def (S Y : Matrix n m ℝ) :
    symmFrobeniusLeastSquares S Y = lyapunovSolve (Sᵀ * S) ((2 : ℝ) • symmPart (Sᵀ * Y)) := by
  rfl

@[simp]
theorem symmFrobeniusLeastSquares_zero_left (Y : Matrix n m ℝ) :
    symmFrobeniusLeastSquares (0 : Matrix n m ℝ) Y = 0 := by
  simp [symmFrobeniusLeastSquares_def]

@[simp]
theorem symmFrobeniusLeastSquares_zero_right (S : Matrix n m ℝ) :
    symmFrobeniusLeastSquares S (0 : Matrix n m ℝ) = 0 := by
  simp [symmFrobeniusLeastSquares_def]

/-- Symmetric quadratic trace expansion: when `B.IsSymm`,
`‖Y - S * B‖ ^ 2 = (B * (Sᵀ * S) * B - (2 : ℝ) • symmPart (Sᵀ * Y) * B + Yᵀ * Y).trace`. -/
theorem frobenius_norm_sub_mul_sq_eq_trace (S Y : Matrix n m ℝ) {B : Matrix m m ℝ}
    (hB : B.IsSymm) :
    ‖Y - S * B‖ ^ 2 =
      (B * (Sᵀ * S) * B - (2 : ℝ) • symmPart (Sᵀ * Y) * B + Yᵀ * Y).trace := by
  have h2sym : (2 : ℝ) • symmPart (Sᵀ * Y) = Sᵀ * Y + Yᵀ * S := by
    rw [symmPart_def, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      transpose_mul, transpose_transpose]
  have hcyc : (B * (Sᵀ * Y)).trace = (Sᵀ * (Y * B)).trace := by
    calc
      (B * (Sᵀ * Y)).trace = (Sᵀ * Y * B).trace := trace_mul_comm B (Sᵀ * Y)
      _ = (Sᵀ * (Y * B)).trace := by rw [Matrix.mul_assoc]
  rw [← re_trace_conjTranspose_mul_self, RCLike.re_to_real, conjTranspose_eq_transpose_of_trivial,
    transpose_sub, transpose_mul, hB.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2sym]
  simp only [trace_add, trace_sub, Matrix.add_mul, Matrix.mul_assoc]
  rw [hcyc]
  ring

/-- Stationarity-Lyapunov equivalence: for symmetric `B`,
`symmPart ((Sᵀ * S) * B - Sᵀ * Y) = 0` holds iff
`(Sᵀ * S) * B + B * (Sᵀ * S) = (2 : ℝ) • symmPart (Sᵀ * Y)`. -/
theorem symmPart_gram_mul_sub_eq_zero_iff (S Y : Matrix n m ℝ) {B : Matrix m m ℝ}
    (hB : B.IsSymm) :
    symmPart ((Sᵀ * S) * B - Sᵀ * Y) = 0 ↔
      (Sᵀ * S) * B + B * (Sᵀ * S) = (2 : ℝ) • symmPart (Sᵀ * Y) := by
  have htwo : (2 : ℝ) • symmPart ((Sᵀ * S) * B - Sᵀ * Y) =
      ((Sᵀ * S) * B + B * (Sᵀ * S)) - (2 : ℝ) • symmPart (Sᵀ * Y) := by
    rw [symmPart_def, symmPart_def, smul_smul, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul,
      transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hB.eq]
    abel
  constructor
  · intro h
    have h0 : (2 : ℝ) • symmPart ((Sᵀ * S) * B - Sᵀ * Y) = 0 := by rw [h, smul_zero]
    rw [htwo] at h0
    exact sub_eq_zero.mp h0
  · intro h
    have h0 : (2 : ℝ) • symmPart ((Sᵀ * S) * B - Sᵀ * Y) = 0 := by rw [htwo, h, sub_self]
    have hinv := congrArg ((1 / 2 : ℝ) • ·) h0
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] using hinv

/-- Symmetric Pythagorean residual splitting: if `B₀` is symmetric and satisfies
`(Sᵀ * S) * B₀ + B₀ * (Sᵀ * S) = (2 : ℝ) • symmPart (Sᵀ * Y)`, then for every symmetric `B`,
`‖Y - S * B‖ ^ 2 = ‖Y - S * B₀‖ ^ 2 + ‖S * (B - B₀)‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_sq_eq_add_of_lyapunov (S Y : Matrix n m ℝ)
    {B₀ B : Matrix m m ℝ} (hB₀ : B₀.IsSymm)
    (hlyap : (Sᵀ * S) * B₀ + B₀ * (Sᵀ * S) = (2 : ℝ) • symmPart (Sᵀ * Y))
    (hB : B.IsSymm) :
    ‖Y - S * B‖ ^ 2 = ‖Y - S * B₀‖ ^ 2 + ‖S * (B - B₀)‖ ^ 2 := by
  set Δ := B - B₀
  have hΔ : Δ.IsSymm := hB.sub hB₀
  have hstat : symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) = 0 :=
    (symmPart_gram_mul_sub_eq_zero_iff S Y hB₀).mpr hlyap
  have horth : ⟪Y - S * B₀, S * Δ⟫_ℝ = 0 := by
    have hsymA : ((((Sᵀ * S) * B₀ - Sᵀ * Y)ᵀ) * Δ).trace =
        (symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) * Δ).trace := by
      have h1 := trace_transpose_mul_of_isSymm (A := (Sᵀ * S) * B₀ - Sᵀ * Y) hΔ
      have h2 := trace_transpose_mul_of_isSymm (A := ((Sᵀ * S) * B₀ - Sᵀ * Y)ᵀ) hΔ
      rw [transpose_transpose] at h2
      rw [symmPart_def, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, h1, h2]
      simp only [smul_eq_mul]
      ring
    calc
      ⟪Y - S * B₀, S * Δ⟫_ℝ = ((Y - S * B₀)ᵀ * (S * Δ)).trace :=
          frobenius_inner_eq_trace_transpose_mul (Y - S * B₀) (S * Δ)
      _ = ((Sᵀ * (Y - S * B₀))ᵀ * Δ).trace := by
          rw [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (-((((Sᵀ * S) * B₀ - Sᵀ * Y)ᵀ) * Δ)).trace := by
          have hmat : Sᵀ * (Y - S * B₀) = -((Sᵀ * S) * B₀ - Sᵀ * Y) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
          rw [hmat, transpose_neg, Matrix.neg_mul]
      _ = -(symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) * Δ).trace := by rw [trace_neg, hsymA]
      _ = 0 := by rw [hstat, Matrix.zero_mul, trace_zero, neg_zero]
  have hsplit : Y - S * B = (Y - S * B₀) - S * Δ := by
    simp only [Δ, Matrix.mul_sub]
    abel
  rw [hsplit, norm_sub_sq_real, horth]
  ring

/-- Unique global symmetric-constrained Frobenius least-squares optimality: when `S.mulVec` is
injective, `B₀ = symmFrobeniusLeastSquares S Y` is symmetric, satisfies the symmetrized normal
equation `symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) = 0`, and uniquely minimizes `‖Y - S * B‖` over all
symmetric `B : Matrix m m ℝ`. -/
theorem isStrictMin_symmFrobeniusLeastSquares {S : Matrix n m ℝ}
    (hS : Function.Injective S.mulVec) (Y : Matrix n m ℝ) :
    let B₀ := symmFrobeniusLeastSquares S Y
    B₀.IsSymm ∧ symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) = 0 ∧
      ∀ B : Matrix m m ℝ, B.IsSymm →
        ‖Y - S * B₀‖ ≤ ‖Y - S * B‖ ∧ (‖Y - S * B‖ = ‖Y - S * B₀‖ ↔ B = B₀) := by
  intro B₀
  have hpd : (Sᵀ * S).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self S hS
  have hF : ((2 : ℝ) • symmPart (Sᵀ * Y)).IsSymm := (isSymm_symmPart _).smul (2 : ℝ)
  have hB₀ : B₀.IsSymm := hpd.isSymm_lyapunovSolve_of_isSymm hF
  have hlyap : (Sᵀ * S) * B₀ + B₀ * (Sᵀ * S) = (2 : ℝ) • symmPart (Sᵀ * Y) :=
    hpd.mul_lyapunovSolve_add _
  have hstat : symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) = 0 :=
    (symmPart_gram_mul_sub_eq_zero_iff S Y hB₀).mpr hlyap
  refine ⟨hB₀, hstat, fun B hB ↦ ?_⟩
  have hpyth := frobenius_norm_sub_mul_sq_eq_add_of_lyapunov S Y hB₀ hlyap hB
  have hle_sq : ‖Y - S * B₀‖ ^ 2 ≤ ‖Y - S * B‖ ^ 2 := by
    rw [hpyth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hle : ‖Y - S * B₀‖ ≤ ‖Y - S * B‖ :=
    (abs_le_of_sq_le_sq' hle_sq (norm_nonneg _)).2
  refine ⟨hle, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have hsq : ‖S * (B - B₀)‖ ^ 2 = 0 := by
    have h1 : ‖Y - S * B‖ ^ 2 = ‖Y - S * B₀‖ ^ 2 := by rw [heq]
    linarith
  have hmat : S * (B - B₀) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp (matrix_eq_zero_of_mul_mulVec_injective hS hmat)

end SymmetricFrobeniusLS

/-! ### 4. Yasuda–Hirai Spectral Enclosure and Positive-Definiteness Preservation -/

section YasudaHiraiSpectral

variable {m : Type*} [Fintype m]

/-- Eigenpair generalized Rayleigh identity: if `M.PosDef`, `B.IsSymm`,
`M * B + B * M = (2 : ℝ) • W`, and `B *ᵥ u = μ • u` with `u ≠ 0`, then `0 < u ⬝ᵥ (M *ᵥ u)` and
`μ = (u ⬝ᵥ (W *ᵥ u)) / (u ⬝ᵥ (M *ᵥ u))`. -/
theorem eigenpair_lyapunov_eq_div {M W B : Matrix m m ℝ} (hM : M.PosDef) (hB : B.IsSymm)
    (hlyap : M * B + B * M = (2 : ℝ) • W) {u : m → ℝ} (hu : u ≠ 0) {μ : ℝ}
    (heig : B *ᵥ u = μ • u) :
    0 < u ⬝ᵥ (M *ᵥ u) ∧ μ = (u ⬝ᵥ (W *ᵥ u)) / (u ⬝ᵥ (M *ᵥ u)) := by
  have hpos : 0 < u ⬝ᵥ (M *ᵥ u) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu
  refine ⟨hpos, ?_⟩
  have hvec : (M * B + B * M) *ᵥ u = ((2 : ℝ) • W) *ᵥ u := congrArg (· *ᵥ u) hlyap
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, heig, mulVec_smul] at hvec
  have hdot := congrArg (u ⬝ᵥ ·) hvec
  have hBM : u ⬝ᵥ (B *ᵥ (M *ᵥ u)) = μ * (u ⬝ᵥ (M *ᵥ u)) := by
    calc
      u ⬝ᵥ (B *ᵥ (M *ᵥ u)) = (u ᵥ* B) ⬝ᵥ (M *ᵥ u) := dotProduct_mulVec u B (M *ᵥ u)
      _ = (Bᵀ *ᵥ u) ⬝ᵥ (M *ᵥ u) := by rw [← mulVec_transpose]
      _ = (B *ᵥ u) ⬝ᵥ (M *ᵥ u) := by rw [hB.eq]
      _ = (μ • u) ⬝ᵥ (M *ᵥ u) := by rw [heig]
      _ = μ * (u ⬝ᵥ (M *ᵥ u)) := smul_dotProduct _ _ _
  rw [dotProduct_add, dotProduct_smul, hBM, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

/-- Positive-definiteness preservation: if `M.PosDef`, `W.PosDef`, and
`M * B + B * M = (2 : ℝ) • W`, then `B.PosDef`. -/
theorem posDef_of_lyapunov_posDef {M W B : Matrix m m ℝ} (hM : M.PosDef) (hW : W.PosDef)
    (hlyap : M * B + B * M = (2 : ℝ) • W) :
    B.PosDef := by
  classical
  have hF : ((2 : ℝ) • W).IsSymm := by
    have hWs : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
    exact hWs.smul (2 : ℝ)
  have hBsol : B = lyapunovSolve M ((2 : ℝ) • W) := (hM.lyapunovSolve_eq_of_eq hlyap).symm
  have hBsym : B.IsSymm := hBsol ▸ hM.isSymm_lyapunovSolve_of_isSymm hF
  have hBH : B.IsHermitian := isHermitian_iff_isSymm.mpr hBsym
  refine hBH.posDef_iff_eigenvalues_pos.mpr fun j ↦ ?_
  set u : m → ℝ := ⇑(hBH.eigenvectorBasis j)
  have hu : u ≠ 0 := by
    intro h0
    have hnorm := hBH.eigenvectorBasis.orthonormal.ne_zero j
    exact hnorm (WithLp.ofLp_injective 2 (by simpa [u] using h0))
  have heig : B *ᵥ u = (hBH.eigenvalues j) • u := hBH.mulVec_eigenvectorBasis j
  have hray := (eigenpair_lyapunov_eq_div hM hBsym hlyap hu heig).2
  have huM : 0 < u ⬝ᵥ (M *ᵥ u) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu
  have huW : 0 < u ⬝ᵥ (W *ᵥ u) := by
    simpa only [star_trivial] using hW.dotProduct_mulVec_pos hu
  rw [hray]
  exact div_pos huW huM

private lemma isUnit_cfcSqrt_of_posDef [DecidableEq m] {M : Matrix m m ℝ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M) := by
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    intro h0
    have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
    have hpos : 0 < M.det := hM.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)

/-- Preconditioned similarity and real spectrum identity: for `M.PosDef` and `W.IsSymm`,
letting `W_tilde = (CFC.sqrt M)⁻¹ * W * (CFC.sqrt M)⁻¹`, `W_tilde` is symmetric (and Hermitian),
`M⁻¹ * W = (CFC.sqrt M)⁻¹ * W_tilde * CFC.sqrt M`, `spectrum ℝ (M⁻¹ * W) = spectrum ℝ W_tilde`,
and `spectrum ℝ W_tilde = Set.range hW_tilde.eigenvaluesInc`. -/
theorem spectrum_inv_mul_eq_range_eigenvaluesInc [DecidableEq m] {M W : Matrix m m ℝ}
    (hM : M.PosDef) (hW : W.IsSymm) :
    let W_tilde : Matrix m m ℝ := (CFC.sqrt M)⁻¹ * W * (CFC.sqrt M)⁻¹
    ∃ hW_tilde : W_tilde.IsHermitian,
      W_tilde.IsSymm ∧
      M⁻¹ * W = (CFC.sqrt M)⁻¹ * W_tilde * CFC.sqrt M ∧
      spectrum ℝ (M⁻¹ * W) = spectrum ℝ W_tilde ∧
      spectrum ℝ W_tilde = Set.range hW_tilde.eigenvaluesInc := by
  intro W_tilde
  have hsqrtH : (CFC.sqrt M).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
  have hsqrtT : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hsqrtH.eq
  have hunitSqrt : IsUnit (CFC.sqrt M) := isUnit_cfcSqrt_of_posDef hM
  have hdetSqrt : IsUnit (CFC.sqrt M).det := (isUnit_iff_isUnit_det _).mp hunitSqrt
  have hinvSqrtT : ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
    rw [transpose_nonsing_inv, hsqrtT]
  have hWtilde_symm : W_tilde.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hinvSqrtT, hW.eq, ← Matrix.mul_assoc]
  have hWtilde_herm : W_tilde.IsHermitian := isHermitian_iff_isSymm.mpr hWtilde_symm
  have hsqrt_sq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hinv_sq : (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
    refine (inv_eq_left_inv (A := M) ?_).symm
    calc
      ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) * M
          = (CFC.sqrt M)⁻¹ * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M * CFC.sqrt M)) := by
              rw [hsqrt_sq, Matrix.mul_assoc]
      _ = (CFC.sqrt M)⁻¹ * (((CFC.sqrt M)⁻¹ * CFC.sqrt M) * CFC.sqrt M) := by
              rw [Matrix.mul_assoc (CFC.sqrt M)⁻¹ (CFC.sqrt M) (CFC.sqrt M)]
      _ = 1 := by
              rw [nonsing_inv_mul (CFC.sqrt M) hdetSqrt, Matrix.one_mul,
                nonsing_inv_mul (CFC.sqrt M) hdetSqrt]
  have hsim : M⁻¹ * W = (CFC.sqrt M)⁻¹ * W_tilde * CFC.sqrt M := by
    calc
      M⁻¹ * W = ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) * W * ((CFC.sqrt M)⁻¹ * CFC.sqrt M) := by
          rw [hinv_sq, nonsing_inv_mul _ hdetSqrt, Matrix.mul_one]
      _ = (CFC.sqrt M)⁻¹ * ((CFC.sqrt M)⁻¹ * W * (CFC.sqrt M)⁻¹) * CFC.sqrt M := by
          simp only [Matrix.mul_assoc]
  have hunitInvSqrt : IsUnit (CFC.sqrt M)⁻¹ := isUnit_nonsing_inv_iff.mpr hunitSqrt
  have hspec_eq : spectrum ℝ (M⁻¹ * W) = spectrum ℝ W_tilde := by
    obtain ⟨u, hu⟩ := hunitInvSqrt
    have hu_inv : (u⁻¹ : (Matrix m m ℝ)ˣ).val = CFC.sqrt M := by
      have h1 : (u⁻¹ : (Matrix m m ℝ)ˣ).val * (CFC.sqrt M)⁻¹ = 1 := by
        rw [← hu]
        exact Units.inv_mul u
      calc
        (u⁻¹ : (Matrix m m ℝ)ˣ).val
            = (u⁻¹ : (Matrix m m ℝ)ˣ).val * ((CFC.sqrt M)⁻¹ * CFC.sqrt M) := by
                rw [nonsing_inv_mul _ hdetSqrt, Matrix.mul_one]
        _ = CFC.sqrt M := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    calc
      spectrum ℝ (M⁻¹ * W) = spectrum ℝ (u.val * W_tilde * (u⁻¹ : (Matrix m m ℝ)ˣ).val) := by
          rw [hsim, ← hu, ← hu_inv]
      _ = spectrum ℝ W_tilde := spectrum.units_conjugate (a := W_tilde) (u := u)
  have hrange : spectrum ℝ W_tilde = Set.range hWtilde_herm.eigenvaluesInc := by
    rw [hWtilde_herm.spectrum_real_eq_range_eigenvalues]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      set k₀ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm i
      refine ⟨k₀.rev, ?_⟩
      rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)) k.rev, ?_⟩
      rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  exact ⟨hWtilde_herm, hWtilde_symm, hsim, hspec_eq, hrange⟩

/-- Yasuda–Hirai spectral interval enclosure: for `[Nonempty m]`, `M.PosDef`, `W.IsSymm`, and
`B.IsSymm` with `hBH : B.IsHermitian` solving `M * B + B * M = (2 : ℝ) • W`, `sInf` and `sSup` of
`spectrum ℝ (M⁻¹ * W)` are its least and greatest elements, every `hBH.eigenvaluesInc k` lies in
`Set.Icc (sInf (spectrum ℝ (M⁻¹ * W))) (sSup (spectrum ℝ (M⁻¹ * W)))`, and the full spectral
interval of `B` is contained in `[sInf (spectrum ℝ (M⁻¹ * W)), sSup (spectrum ℝ (M⁻¹ * W))]`. -/
theorem eigenvaluesInc_mem_Icc_sInf_sSup_spectrum_inv_mul [DecidableEq m] [Nonempty m]
    {M W B : Matrix m m ℝ} (hM : M.PosDef) (hW : W.IsSymm) (hB : B.IsSymm)
    (hBH : B.IsHermitian) (hlyap : M * B + B * M = (2 : ℝ) • W) :
    IsLeast (spectrum ℝ (M⁻¹ * W)) (sInf (spectrum ℝ (M⁻¹ * W))) ∧
      IsGreatest (spectrum ℝ (M⁻¹ * W)) (sSup (spectrum ℝ (M⁻¹ * W))) ∧
      (∀ k : Fin (Fintype.card m),
        hBH.eigenvaluesInc k ∈
          Set.Icc (sInf (spectrum ℝ (M⁻¹ * W))) (sSup (spectrum ℝ (M⁻¹ * W)))) ∧
      Set.Icc (hBH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
          (hBH.eigenvaluesInc ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ⊆
        Set.Icc (sInf (spectrum ℝ (M⁻¹ * W))) (sSup (spectrum ℝ (M⁻¹ * W))) := by
  set W_tilde : Matrix m m ℝ := (CFC.sqrt M)⁻¹ * W * (CFC.sqrt M)⁻¹
  obtain ⟨hWtilde_herm, -, -, hspec_eq, hrange⟩ :=
    spectrum_inv_mul_eq_range_eigenvaluesInc hM hW
  have hspec_range : spectrum ℝ (M⁻¹ * W) = Set.range hWtilde_herm.eigenvaluesInc :=
    hspec_eq.trans hrange
  set i0 : Fin (Fintype.card m) := ⟨0, Fintype.card_pos⟩
  set ilast : Fin (Fintype.card m) :=
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmono : Monotone hWtilde_herm.eigenvaluesInc := hWtilde_herm.eigenvaluesInc_mono
  have hleast_val : IsLeast (spectrum ℝ (M⁻¹ * W)) (hWtilde_herm.eigenvaluesInc i0) := by
    refine ⟨hspec_range.symm ▸ Set.mem_range_self i0, fun x hx ↦ ?_⟩
    rw [hspec_range] at hx
    rcases hx with ⟨j, rfl⟩
    exact hmono (Fin.zero_le j)
  have hgreat_val : IsGreatest (spectrum ℝ (M⁻¹ * W)) (hWtilde_herm.eigenvaluesInc ilast) := by
    refine ⟨hspec_range.symm ▸ Set.mem_range_self ilast, fun x hx ↦ ?_⟩
    rw [hspec_range] at hx
    rcases hx with ⟨j, rfl⟩
    exact hmono (Nat.le_pred_of_lt j.isLt)
  have hinf_eq : sInf (spectrum ℝ (M⁻¹ * W)) = hWtilde_herm.eigenvaluesInc i0 :=
    hleast_val.csInf_eq
  have hsup_eq : sSup (spectrum ℝ (M⁻¹ * W)) = hWtilde_herm.eigenvaluesInc ilast :=
    hgreat_val.csSup_eq
  have hleast : IsLeast (spectrum ℝ (M⁻¹ * W)) (sInf (spectrum ℝ (M⁻¹ * W))) :=
    hinf_eq.symm ▸ hleast_val
  have hgreat : IsGreatest (spectrum ℝ (M⁻¹ * W)) (sSup (spectrum ℝ (M⁻¹ * W))) :=
    hsup_eq.symm ▸ hgreat_val
  have hmem : ∀ k : Fin (Fintype.card m),
      hBH.eigenvaluesInc k ∈
        Set.Icc (sInf (spectrum ℝ (M⁻¹ * W))) (sSup (spectrum ℝ (M⁻¹ * W))) := by
    intro k
    set j : m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)) k.rev
    set u : m → ℝ := ⇑(hBH.eigenvectorBasis j)
    have hu : u ≠ 0 := by
      intro h0
      have hnorm := hBH.eigenvectorBasis.orthonormal.ne_zero j
      exact hnorm (WithLp.ofLp_injective 2 (by simpa [u] using h0))
    have hlam : hBH.eigenvaluesInc k = hBH.eigenvalues j := by
      rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    have heig : B *ᵥ u = (hBH.eigenvaluesInc k) • u := by
      rw [hlam]
      exact hBH.mulVec_eigenvectorBasis j
    have hray_B : hBH.eigenvaluesInc k = (u ⬝ᵥ (W *ᵥ u)) / (u ⬝ᵥ (M *ᵥ u)) :=
      (eigenpair_lyapunov_eq_div hM hB hlyap hu heig).2
    set Sroot : Matrix m m ℝ := CFC.sqrt M
    have hsqrtH : Sroot.IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
    have hsqrtT : Srootᵀ = Sroot := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hsqrtH.eq
    have hunitSqrt : IsUnit Sroot := isUnit_cfcSqrt_of_posDef hM
    have hdetSqrt : IsUnit Sroot.det := (isUnit_iff_isUnit_det _).mp hunitSqrt
    have hsqrt_sq : Sroot * Sroot = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
    set v : m → ℝ := Sroot *ᵥ u
    have hv : v ≠ 0 := by
      intro hv0
      have huv : Sroot⁻¹ *ᵥ v = 0 := by rw [hv0, mulVec_zero]
      rw [mulVec_mulVec, nonsing_inv_mul _ hdetSqrt, one_mulVec] at huv
      exact hu huv
    have huv_inv : Sroot⁻¹ *ᵥ v = u := by
      simp only [v, mulVec_mulVec, nonsing_inv_mul _ hdetSqrt, one_mulVec]
    have hinvSqrtT : (Sroot⁻¹)ᵀ = Sroot⁻¹ := by rw [transpose_nonsing_inv, hsqrtT]
    have hMquad : u ⬝ᵥ (M *ᵥ u) = v ⬝ᵥ v := by
      calc
        u ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ ((Sroot * Sroot) *ᵥ u) := by rw [hsqrt_sq]
        _ = (u ᵥ* Sroot) ⬝ᵥ (Sroot *ᵥ u) := by
            rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = (Srootᵀ *ᵥ u) ⬝ᵥ (Sroot *ᵥ u) := by rw [← mulVec_transpose]
        _ = v ⬝ᵥ v := by rw [hsqrtT]
    have hWquad : u ⬝ᵥ (W *ᵥ u) = v ⬝ᵥ (W_tilde *ᵥ v) := by
      calc
        u ⬝ᵥ (W *ᵥ u) = (Sroot⁻¹ *ᵥ v) ⬝ᵥ (W *ᵥ (Sroot⁻¹ *ᵥ v)) := by rw [huv_inv]
        _ = (Sroot⁻¹ᵀ *ᵥ v) ⬝ᵥ (W *ᵥ (Sroot⁻¹ *ᵥ v)) := by rw [hinvSqrtT]
        _ = (v ᵥ* Sroot⁻¹) ⬝ᵥ (W *ᵥ (Sroot⁻¹ *ᵥ v)) := by rw [mulVec_transpose]
        _ = v ⬝ᵥ (Sroot⁻¹ *ᵥ (W *ᵥ (Sroot⁻¹ *ᵥ v))) :=
            (dotProduct_mulVec v Sroot⁻¹ _).symm
        _ = v ⬝ᵥ (W_tilde *ᵥ v) := by
            simp only [W_tilde, Sroot, mulVec_mulVec, Matrix.mul_assoc]
    have hray_eq : hBH.eigenvaluesInc k = rayleighQuotient W_tilde v := by
      rw [rayleighQuotient_def, hray_B, hMquad, hWquad]
    have hlo := hWtilde_herm.eigenvaluesInc_zero_le_rayleighQuotient hv
    have hhi := hWtilde_herm.rayleighQuotient_le_eigenvaluesInc_last hv
    rw [hinf_eq, hsup_eq, hray_eq]
    exact ⟨hlo, hhi⟩
  refine ⟨hleast, hgreat, hmem, fun x hx ↦ ?_⟩
  exact ⟨(hmem i0).1.trans hx.1, hx.2.trans (hmem ilast).2⟩

end YasudaHiraiSpectral

/-! ### 5. Schnabel's Multi-Secant Conditions -/

section SchnabelMultiSecant

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Schnabel's symmetric multi-secant condition: when `S.mulVec` is injective, there exists a
symmetric matrix `A : Matrix n n ℝ` with `Y = A * S` if and only if `Yᵀ * S` is symmetric. -/
theorem exists_isSymm_mul_eq_iff_isSymm {S Y : Matrix n m ℝ}
    (hS : Function.Injective S.mulVec) :
    (∃ A : Matrix n n ℝ, A.IsSymm ∧ Y = A * S) ↔ (Yᵀ * S).IsSymm := by
  classical
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [IsSymm, transpose_mul, transpose_transpose, transpose_mul, hA.eq, Matrix.mul_assoc]
  · intro hYS
    have hpdG : (Sᵀ * S).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self S hS
    have hdetG : IsUnit (Sᵀ * S).det := (isUnit_iff_isUnit_det _).mp hpdG.isUnit
    set Ginv : Matrix m m ℝ := (Sᵀ * S)⁻¹
    have hGinvT : Ginvᵀ = Ginv := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
    have hGinvG : Ginv * (Sᵀ * S) = 1 := nonsing_inv_mul _ hdetG
    have hSY : Sᵀ * Y = Yᵀ * S := by rw [← hYS.eq, transpose_mul, transpose_transpose]
    let A : Matrix n n ℝ :=
      Y * Ginv * Sᵀ + S * Ginv * Yᵀ - S * Ginv * (Sᵀ * Y) * Ginv * Sᵀ
    refine ⟨A, ?_, ?_⟩
    · rw [IsSymm]
      simp only [A, transpose_sub, transpose_add, transpose_mul, transpose_transpose, hGinvT, hSY,
        Matrix.mul_assoc]
      abel
    · symm
      calc
        A * S = (Y * (Ginv * (Sᵀ * S)) + S * Ginv * (Yᵀ * S)) -
              S * Ginv * (Sᵀ * Y) * (Ginv * (Sᵀ * S)) := by
            simp only [A, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
        _ = (Y + S * Ginv * (Yᵀ * S)) - S * Ginv * (Sᵀ * Y) := by
            rw [hGinvG, Matrix.mul_one, Matrix.mul_one]
        _ = Y := by rw [hSY, add_sub_cancel_right]

/-- Schnabel's positive-definite multi-secant condition: when `S.mulVec` is injective, there exists
a symmetric positive-definite matrix `A : Matrix n n ℝ` with `Y = A * S` if and only if
`Yᵀ * S` is symmetric positive definite. -/
theorem exists_posDef_mul_eq_iff_posDef {S Y : Matrix n m ℝ}
    (hS : Function.Injective S.mulVec) :
    (∃ A : Matrix n n ℝ, A.PosDef ∧ Y = A * S) ↔ (Yᵀ * S).PosDef := by
  classical
  constructor
  · rintro ⟨A, hA, rfl⟩
    have h1 : (A * S)ᵀ * S = Sᵀ * A * S := by
      rw [transpose_mul, (isHermitian_iff_isSymm.mp hA.isHermitian).eq, Matrix.mul_assoc]
    rw [h1]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_mul_same hA hS
  · intro hW
    set W : Matrix m m ℝ := Yᵀ * S
    have hpdG : (Sᵀ * S).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self S hS
    have hdetG : IsUnit (Sᵀ * S).det := (isUnit_iff_isUnit_det _).mp hpdG.isUnit
    have hW_unit : IsUnit W := hW.isUnit
    have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW_unit
    have hWinv_pd : W⁻¹.PosDef := hW.inv
    have hWinvT : (W⁻¹)ᵀ = W⁻¹ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hWinv_pd.isHermitian.eq
    set Ginv : Matrix m m ℝ := (Sᵀ * S)⁻¹
    have hGinvT : Ginvᵀ = Ginv := by
      rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
    set P : Matrix n n ℝ := S * Ginv * Sᵀ
    have hPT : Pᵀ = P := by
      simp only [P, transpose_mul, transpose_transpose, hGinvT, Matrix.mul_assoc]
    have hPS : P * S = S := by
      calc
        P * S = S * (Ginv * (Sᵀ * S)) := by simp only [P, Matrix.mul_assoc]
        _ = S := by rw [nonsing_inv_mul _ hdetG, Matrix.mul_one]
    have hPP : P * P = P := by
      calc
        P * P = (P * S) * Ginv * Sᵀ := by simp only [P, Matrix.mul_assoc]
        _ = P := by rw [hPS]
    set Q : Matrix n n ℝ := 1 - P
    have hQT : Qᵀ = Q := by rw [transpose_sub, transpose_one, hPT]
    have hQS : Q * S = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPS, sub_self]
    have hQQ : Qᵀ * Q = Q := by
      rw [hQT]
      calc
        Q * Q = (1 - P) * (1 - P) := rfl
        _ = (1 - P) - (1 - P) * P := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = (1 - P) - (P - P * P) := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = 1 - P := by rw [hPP, sub_self, sub_zero]
    let A : Matrix n n ℝ := Y * W⁻¹ * Yᵀ + Q
    have hASymm : A.IsSymm := by
      rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hWinvT, hQT,
        ← Matrix.mul_assoc]
    have hAHerm : A.IsHermitian := isHermitian_iff_isSymm.mpr hASymm
    refine ⟨A, PosDef.of_dotProduct_mulVec_pos hAHerm fun x hx ↦ ?_, ?_⟩
    · have hdot : star x ⬝ᵥ (A *ᵥ x) =
          (Yᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x)) + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
        calc
          star x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Y * W⁻¹ * Yᵀ) *ᵥ x + Q *ᵥ x) := by
              simp only [star_trivial, A, add_mulVec]
          _ = x ⬝ᵥ (Y *ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x))) + x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x)) := by
              have h1 : (Y * W⁻¹ * Yᵀ) *ᵥ x = Y *ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x)) := by
                simp only [Matrix.mul_assoc, ← mulVec_mulVec]
              have h2 : Q *ᵥ x = Qᵀ *ᵥ (Q *ᵥ x) := by
                rw [mulVec_mulVec, hQQ]
              rw [dotProduct_add, h1, ← h2]
          _ = (x ᵥ* Y) ⬝ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x)) + (x ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ x) := by
              rw [dotProduct_mulVec x Y _, dotProduct_mulVec x Qᵀ _]
          _ = (Yᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x)) + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
              rw [← mulVec_transpose Y x, ← mulVec_transpose Qᵀ x, transpose_transpose]
      rw [hdot]
      by_cases hYx : Yᵀ *ᵥ x = 0
      · have hQx : Q *ᵥ x ≠ 0 := by
          intro h0
          have hxP : x = S *ᵥ (Ginv *ᵥ (Sᵀ *ᵥ x)) := by
            have hsub : x - P *ᵥ x = 0 := by simpa only [Q, sub_mulVec, one_mulVec] using h0
            calc
              x = P *ᵥ x := sub_eq_zero.mp hsub
              _ = S *ᵥ (Ginv *ᵥ (Sᵀ *ᵥ x)) := by
                  simp only [P, ← mulVec_mulVec]
          set z : m → ℝ := Ginv *ᵥ (Sᵀ *ᵥ x)
          have hWz : W *ᵥ z = 0 := by
            calc
              W *ᵥ z = Yᵀ *ᵥ (S *ᵥ z) := by rw [← mulVec_mulVec]
              _ = Yᵀ *ᵥ x := by rw [← hxP]
              _ = 0 := hYx
          have hz : z = 0 := hW.mulVec_injective (by simpa only [mulVec_zero] using hWz)
          have hx0 : x = 0 := by rw [hxP, hz, mulVec_zero]
          exact hx hx0
        have h1 : (Yᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x)) = 0 := by rw [hYx, zero_dotProduct]
        have h2 : 0 < (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := dotProduct_self_star_pos_iff.mpr hQx
        linarith
      · have h1 : 0 < (Yᵀ *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (Yᵀ *ᵥ x)) := by
          simpa only [star_trivial] using hWinv_pd.dotProduct_mulVec_pos hYx
        have h2 : 0 ≤ (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := dotProduct_self_star_nonneg (Q *ᵥ x)
        linarith
    · symm
      calc
        A * S = Y * (W⁻¹ * (Yᵀ * S)) + Q * S := by
            simp only [A, Matrix.add_mul, Matrix.mul_assoc]
        _ = Y := by
            rw [show Yᵀ * S = W from rfl, nonsing_inv_mul _ hdetW, Matrix.mul_one, hQS, add_zero]

end SchnabelMultiSecant

end Matrix
