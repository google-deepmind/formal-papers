module

public import PaperLib.Analysis.Matrix.SpectralFunction

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Lieb's Power Concavity Theorem, Trace Young Inequality, and Epstein's Concavity Theorem

For finite-dimensional Hermitian and positive definite matrices over an `RCLike` scalar field `𝕜`
($\mathbb{R}$ or $\mathbb{C}$), this module establishes:

1. **Lieb's power concavity theorem**: for any fixed matrix $K$ and $s \in (0, 1)$, the trace
   functional $(X, Y) \mapsto \mathrm{Re}\,\mathrm{tr}(K^* X^s K Y^{1 - s})$ is jointly concave on
   pairs of positive definite matrices, proved via the integral representation of $a^s b^{1 - s}$
   through the Anderson–Duffin parallel sum on $n \times n$.
2. **Trace Young inequality**: for positive semidefinite matrices $Z, Y$ and $s \in (0, 1)$,
   $\mathrm{Re}\,\mathrm{tr}(Z Y^{1 - s}) \le s\,\mathrm{Re}\,\mathrm{tr}(Z^{1/s}) +
   (1 - s)\,\mathrm{Re}\,\mathrm{tr}(Y)$, with equality at $Y = Z^{1/s}$.
3. **Epstein's concavity theorem**: for any fixed matrix $K$ and $s \in (0, 1)$, the trace
   functional $X \mapsto \mathrm{Re}\,\mathrm{tr}((K^* X^s K)^{1/s})$ is concave on the positive
   definite cone, deduced from Lieb's power concavity and the trace Young inequality by a
   regularized variational argument.
4. **Degree-1 homogeneity and supporting-hyperplane directional derivative inequality**: positive
   homogeneity of $X \mapsto \mathrm{Re}\,\mathrm{tr}((K^* X^s K)^{1/s})$, its exact directional
   derivative at positive definite $X$ (when $K^* X^s K$ is positive definite) via the
   Daleckii–Krein Fréchet derivative, and the resulting tangent upper bound.
5. **Concrete `2 × 2` witnesses**: non-commuting positive witnesses for Lieb's and Epstein's
   concavity theorems, and sharpness counterexamples showing both fail at $s = 2 \notin (0, 1)$.

## Main declarations

- `Matrix.jointConcave_re_trace_rpow_mul_rpow`, `Matrix.concaveOn_re_trace_rpow_mul_rpow`.
- `Matrix.PosSemidef.re_trace_mul_rpow_le_young`, `Matrix.PosSemidef.re_trace_mul_rpow_self_eq`.
- `Matrix.concaveOn_re_trace_conj_rpow_inv`.
- `Matrix.re_trace_conj_rpow_inv_smul`, `Matrix.PosDef.hasDerivAt_re_trace_conj_rpow_rpow`,
  `Matrix.PosDef.hasDerivAt_re_trace_conj_rpow_inv`,
  `Matrix.PosDef.re_trace_conj_rpow_inv_le_deriv`.
- `Matrix.lieb_rpow_concavity_witness_fin_two`, `Matrix.epstein_concavity_witness_fin_two`,
  `Matrix.not_concaveOn_re_trace_conj_rpow_inv_two_fin_two`,
  `Matrix.not_concaveOn_re_trace_rpow_mul_rpow_two_fin_two`.

## Source correspondence

- `jointConcave_re_trace_rpow_mul_rpow`,
  `concaveOn_re_trace_rpow_mul_rpow`.
- `PosSemidef.re_trace_mul_rpow_le_young`,
  `PosSemidef.re_trace_mul_rpow_self_eq`.
- `concaveOn_re_trace_conj_rpow_inv`.
- `re_trace_conj_rpow_inv_smul`,
  `PosDef.hasDerivAt_re_trace_conj_rpow_rpow`, `PosDef.hasDerivAt_re_trace_conj_rpow_inv`,
  `PosDef.re_trace_conj_rpow_inv_le_deriv`.
- `lieb_rpow_concavity_witness_fin_two`,
  `epstein_concavity_witness_fin_two`, `not_concaveOn_re_trace_conj_rpow_inv_two_fin_two`,
  `not_concaveOn_re_trace_rpow_mul_rpow_two_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

/-! ### Internal Helpers -/

private def vecOf {n 𝕜 : Type*} (K : Matrix n n 𝕜) : n × n → 𝕜 := fun p ↦ K p.1 p.2

private lemma map_star_mul_eq_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (h : A * B = 1) : A.map star * B.map star = 1 := by
  ext i j
  have hij := congrArg star (congr_fun₂ h i j)
  rw [show star ((1 : Matrix n n 𝕜) i j) = (1 : Matrix n n 𝕜) i j by
    rw [Matrix.one_apply]; split_ifs <;> simp] at hij
  simp only [Matrix.mul_apply, map_apply, star_sum, star_mul] at hij ⊢
  rw [← hij]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma transpose_spectral {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {Y : Matrix n n 𝕜} (hY : Y.IsHermitian) :
    let V : Matrix n n 𝕜 := ↑hY.eigenvectorUnitary
    Yᵀ = V.map star * diagonal (RCLike.ofReal ∘ hY.eigenvalues) * (V.map star)ᴴ := by
  intro V; ext i j
  rw [transpose_apply, hY.apply_eq_sum_eigenvalues j i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_diagonal, map_apply, conjTranspose_apply, star_star, Function.comp_apply]; ring

private lemma re_star_dotProduct_conj_diagonal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (W : Matrix m m 𝕜) (d : m → ℝ) (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ (W * diagonal (fun p ↦ (d p : 𝕜)) * Wᴴ) *ᵥ v) =
      ∑ p, d p * ‖(Wᴴ *ᵥ v) p‖ ^ 2 := by
  have hvec : star v ᵥ* W = star (Wᴴ *ᵥ v) := by
    ext p; simp only [vecMul, dotProduct, Pi.star_apply, mulVec, conjTranspose_apply, star_sum,
      star_mul, star_star]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]

private lemma rpow_parallel_integrand_eq {s a b t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t ^ (s - 1) * (a * b / (a + t * b)) = b * Real.rpowIntegrand₀₁ s t (a / b) := by
  rw [Real.rpowIntegrand₀₁_eq_pow_div hs ht.le (div_nonneg ha.le hb.le)]
  have h1 : a + t * b ≠ 0 := by positivity
  have h2 : t + a / b ≠ 0 := by positivity
  field_simp [hb.ne', h1, h2]; ring

private lemma integrableOn_rpow_parallel {s a b : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * (a * b / (a + t * b))) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi hs (div_nonneg ha.le hb.le)).const_mul b)
    (fun _ ht ↦ (rpow_parallel_integrand_eq hs ha hb ht).symm) measurableSet_Ioi

private lemma integral_rpow_parallel {s a b : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * (a * b / (a + t * b)) =
      (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ s u 1) * (a ^ s * b ^ (1 - s)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ rpow_parallel_integrand_eq hs ha hb ht,
    integral_const_mul, Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hs (div_nonneg ha.le hb.le),
    Real.div_rpow ha.le hb.le, Real.rpow_sub hb, Real.rpow_one]
  ring

section Main

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Lieb's Power Concavity Theorem -/

private lemma re_trace_conj_cfc_mul_cfc (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (f g : ℝ → ℝ) :
    RCLike.re (Kᴴ * cfc f X * K * cfc g Y).trace =
      ∑ p : n × n, (f (hX.eigenvalues p.1) * g (hY.eigenvalues p.2)) *
        ‖((hX.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * K *
          (hY.eigenvectorUnitary : Matrix n n 𝕜)) p.1 p.2‖ ^ 2 := by
  set U : Matrix n n 𝕜 := ↑hX.eigenvectorUnitary
  set V : Matrix n n 𝕜 := ↑hY.eigenvectorUnitary
  set M : Matrix n n 𝕜 := Uᴴ * K * V
  set Df : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ f ∘ hX.eigenvalues)
  set Dg : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ g ∘ hY.eigenvalues)
  have hM : Mᴴ = Vᴴ * Kᴴ * U := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hX.cfc_eq f, hY.cfc_eq g, IsHermitian.cfc, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, star_eq_conjTranspose]
  change RCLike.re (Kᴴ * (U * Df * Uᴴ) * K * (V * Dg * Vᴴ)).trace = _
  rw [show Kᴴ * (U * Df * Uᴴ) * K * (V * Dg * Vᴴ) =
      (Kᴴ * U * Df * M * Dg) * Vᴴ by simp only [M, Matrix.mul_assoc],
    trace_mul_comm, show Vᴴ * (Kᴴ * U * Df * M * Dg) = (Mᴴ * (Df * M)) * Dg by
      rw [hM]; simp only [Matrix.mul_assoc],
    trace, map_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diag_apply, mul_diagonal, Matrix.mul_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Df, diagonal_mul, Function.comp_apply]
  rw [show Mᴴ j i * ((f (hX.eigenvalues i) : 𝕜) * M i j) * (g (hY.eigenvalues j) : 𝕜) =
      ((f (hX.eigenvalues i) * g (hY.eigenvalues j) * ‖M i j‖ ^ 2 : ℝ) : 𝕜) by
    rw [conjTranspose_apply, RCLike.star_def, RCLike.ofReal_mul, RCLike.ofReal_mul,
      RCLike.ofReal_pow, ← RCLike.conj_mul]; ring, RCLike.ofReal_re]

private lemma parallelSum_kronecker_eq_sum (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    RCLike.re (star (vecOf K) ⬝ᵥ parallelSum (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)))
        ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) *ᵥ vecOf K) =
      ∑ p : n × n, (hX.isHermitian.eigenvalues p.1 * hY.isHermitian.eigenvalues p.2 /
        (hX.isHermitian.eigenvalues p.1 + t * hY.isHermitian.eigenvalues p.2)) *
        ‖((hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * K *
          (hY.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) p.1 p.2‖ ^ 2 := by
  set a := hX.isHermitian.eigenvalues; set b := hY.isHermitian.eigenvalues
  set U : Matrix n n 𝕜 := ↑hX.isHermitian.eigenvectorUnitary
  set V : Matrix n n 𝕜 := ↑hY.isHermitian.eigenvectorUnitary
  set Vbar := V.map star; set W : Matrix (n × n) (n × n) 𝕜 := U ⊗ₖ Vbar
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hVbH : Vbarᴴ = Vᴴ.map star := by ext i j; simp [Vbar]
  have hVb1 : Vbar * Vbarᴴ = 1 := hVbH ▸ map_star_mul_eq_one (Unitary.coe_mul_star_self _)
  have hVb2 : Vbarᴴ * Vbar = 1 := hVbH ▸ map_star_mul_eq_one (Unitary.coe_star_mul_self _)
  have hWH : Wᴴ = Uᴴ ⊗ₖ Vbarᴴ := conjTranspose_kronecker U Vbar
  have hW1 : W * Wᴴ = 1 := by rw [hWH, ← mul_kronecker_mul, hU1, hVb1, one_kronecker_one]
  have hW2 : Wᴴ * W = 1 := by rw [hWH, ← mul_kronecker_mul, hU2, hVb2, one_kronecker_one]
  set da : n × n → 𝕜 := fun p ↦ ((t⁻¹ * a p.1 : ℝ) : 𝕜)
  set db : n × n → 𝕜 := fun p ↦ (b p.2 : 𝕜)
  set ds : n × n → 𝕜 := fun p ↦ ((t⁻¹ * a p.1 + b p.2 : ℝ) : 𝕜)
  set dp : n × n → ℝ := fun p ↦ a p.1 * b p.2 / (a p.1 + t * b p.2)
  have hX1 : t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) = W * diagonal da * Wᴴ := by
    have hX0 : X ⊗ₖ (1 : Matrix n n 𝕜) = W * diagonal (fun p : n × n ↦ (a p.1 : 𝕜)) * Wᴴ := by
      symm; rw [← show diagonal (RCLike.ofReal ∘ a) ⊗ₖ (1 : Matrix n n 𝕜) =
            diagonal (fun p : n × n ↦ (a p.1 : 𝕜)) by
          ext ⟨i, j⟩ ⟨k, l⟩; by_cases hik : i = k <;> by_cases hjl : j = l <;>
            simp [kroneckerMap_apply, hik, hjl],
        hWH, show W = U ⊗ₖ Vbar from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← show X = U * diagonal (RCLike.ofReal ∘ a) * Uᴴ by
          simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
            hX.isHermitian.spectral_theorem, mul_one, hVb1]
    rw [hX0, RCLike.real_smul_eq_coe_smul (K := 𝕜), ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext p q; by_cases h : p = q <;> simp [da, h]
  have hY1 : (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ = W * diagonal db * Wᴴ := by
    symm; rw [← show (1 : Matrix n n 𝕜) ⊗ₖ diagonal (RCLike.ofReal ∘ b) = diagonal db by
        ext ⟨i, j⟩ ⟨k, l⟩; by_cases hik : i = k <;> by_cases hjl : j = l <;>
          simp [db, kroneckerMap_apply, hik, hjl],
      hWH, show W = U ⊗ₖ Vbar from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← transpose_spectral hY.isHermitian, mul_one, hU1]
  have hSinv : (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ)⁻¹ =
      W * diagonal (fun p ↦ (ds p)⁻¹) * Wᴴ := by
    rw [show t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜)) + (1 : Matrix n n 𝕜) ⊗ₖ Yᵀ = W * diagonal ds * Wᴴ by
      rw [hX1, hY1, ← show diagonal da + diagonal db = diagonal ds by
        ext p q; by_cases h : p = q <;> simp [da, db, ds, h], Matrix.mul_add, Matrix.add_mul]]
    apply Matrix.inv_eq_right_inv
    have hdd : diagonal ds * diagonal (fun p ↦ (ds p)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]; ext p q; by_cases h : p = q
      · subst h; have := hX.eigenvalues_pos p.1; have := hY.eigenvalues_pos p.2
        simp only [diagonal_apply_eq, one_apply_eq]
        exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (by positivity))
      · simp [h]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal ds), hdd, Matrix.one_mul, hW1]
  rw [show parallelSum (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜))) ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) =
      W * diagonal (fun p ↦ (dp p : 𝕜)) * Wᴴ by
    rw [parallelSum_def, hSinv, hX1, hY1]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul,
      ← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, ← Matrix.mul_assoc (diagonal da),
      ← Matrix.mul_assoc (diagonal da * _)]
    congr 2; simp only [diagonal_mul_diagonal]; ext p q; by_cases h : p = q
    · subst h; simp only [diagonal_apply_eq, da, db, ds, dp]
      have ha : 0 < a p.1 := hX.eigenvalues_pos p.1
      have hb : 0 < b p.2 := hY.eigenvalues_pos p.2
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      congr 1; have hden1 : t⁻¹ * a p.1 + b p.2 ≠ 0 := by positivity
      have hden2 : a p.1 + t * b p.2 ≠ 0 := by positivity
      field_simp [ht.ne', hden1, hden2]
    · simp [diagonal_apply_ne _ h], re_star_dotProduct_conj_diagonal]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  congr 2
  rw [show (Wᴴ *ᵥ vecOf K) (i, j) = (Uᴴ * K * V) i j by
    rw [hWH]
    simp only [mulVec, dotProduct, kroneckerMap_apply, vecOf, Fintype.sum_prod_type,
      Matrix.mul_apply, conjTranspose_apply, Vbar, map_apply, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring]

private def liebIntegrand (K X Y : Matrix n n 𝕜) (s t : ℝ) : ℝ :=
  t ^ (s - 1) * RCLike.re (star (vecOf K) ⬝ᵥ
    parallelSum (t⁻¹ • (X ⊗ₖ (1 : Matrix n n 𝕜))) ((1 : Matrix n n 𝕜) ⊗ₖ Yᵀ) *ᵥ vecOf K)

private lemma liebIntegrand_eq_sum (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    liebIntegrand K X Y s t =
      ∑ p : n × n, (t ^ (s - 1) * (hX.isHermitian.eigenvalues p.1 * hY.isHermitian.eigenvalues p.2 /
        (hX.isHermitian.eigenvalues p.1 + t * hY.isHermitian.eigenvalues p.2))) *
        ‖((hX.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * K *
          (hY.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) p.1 p.2‖ ^ 2 := by
  rw [liebIntegrand, parallelSum_kronecker_eq_sum K hX hY ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrableOn_liebIntegrand (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (liebIntegrand K X Y s) (Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_finsetSum Finset.univ fun p _ ↦
      (integrableOn_rpow_parallel hs (hX.eigenvalues_pos p.1) (hY.eigenvalues_pos p.2)).mul_const _)
    (fun _ ht ↦ (liebIntegrand_eq_sum K hX hY s ht).symm) measurableSet_Ioi

private lemma integral_liebIntegrand (K : Matrix n n 𝕜) {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), liebIntegrand K X Y s t =
      (∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ s u 1) *
        RCLike.re (Kᴴ * X ^ s * K * Y ^ (1 - s)).trace := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ liebIntegrand_eq_sum K hX hY s ht,
    integral_finsetSum _ fun p _ ↦ (integrableOn_rpow_parallel hs (hX.eigenvalues_pos p.1)
      (hY.eigenvalues_pos p.2)).mul_const _,
    CFC.rpow_eq_cfc_real hX.posSemidef.nonneg, CFC.rpow_eq_cfc_real hY.posSemidef.nonneg,
    re_trace_conj_cfc_mul_cfc K hX.isHermitian hY.isHermitian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_mul_const, integral_rpow_parallel hs (hX.eigenvalues_pos p.1)
    (hY.eigenvalues_pos p.2)]; ring

private lemma liebIntegrand_concave_step (K : Matrix n n 𝕜) {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t) :
    a * liebIntegrand K X₁ Y₁ s t + b * liebIntegrand K X₂ Y₂ s t ≤
      liebIntegrand K (a • X₁ + b • X₂) (a • Y₁ + b • Y₂) s t := by
  set A₁ := t⁻¹ • (X₁ ⊗ₖ (1 : Matrix n n 𝕜)); set A₂ := t⁻¹ • (X₂ ⊗ₖ (1 : Matrix n n 𝕜))
  set B₁ := (1 : Matrix n n 𝕜) ⊗ₖ Y₁ᵀ; set B₂ := (1 : Matrix n n 𝕜) ⊗ₖ Y₂ᵀ
  have hA₁ : A₁.PosDef := (hX₁.kronecker PosDef.one).smul (inv_pos.mpr ht)
  have hA₂ : A₂.PosDef := (hX₂.kronecker PosDef.one).smul (inv_pos.mpr ht)
  have hB₁ : B₁.PosDef := PosDef.one.kronecker hY₁.transpose
  have hB₂ : B₂.PosDef := PosDef.one.kronecker hY₂.transpose
  have hAc : t⁻¹ • ((a • X₁ + b • X₂) ⊗ₖ (1 : Matrix n n 𝕜)) = a • A₁ + b • A₂ := by
    simp only [A₁, A₂, add_kronecker, smul_kronecker, smul_add, smul_smul, mul_comm t⁻¹]
  have hBc : (1 : Matrix n n 𝕜) ⊗ₖ (a • Y₁ + b • Y₂)ᵀ = a • B₁ + b • B₂ := by
    simp only [B₁, B₂, transpose_add, transpose_smul, kronecker_add, kronecker_smul]
  have hps := (concaveOn_parallelSum (𝕜 := 𝕜) (n := n × n)).2
    (show (A₁, B₁) ∈ {A : Matrix (n × n) (n × n) 𝕜 | A.PosDef} ×ˢ {B | B.PosDef} from ⟨hA₁, hB₁⟩)
    (show (A₂, B₂) ∈ {A : Matrix (n × n) (n × n) 𝕜 | A.PosDef} ×ˢ {B | B.PosDef} from ⟨hA₂, hB₂⟩)
    ha hb hab
  have hquad := (Matrix.le_iff.mp hps).re_dotProduct_nonneg (vecOf K)
  simp only [Prod.smul_mk, Prod.mk_add_mk, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, map_sub, map_add, RCLike.smul_re] at hquad
  simp only [liebIntegrand, hAc, hBc]
  have htpow : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht.le _
  nlinarith

/-- **Lieb's power concavity theorem (explicit convex combination form):** for any `K` and
`s ∈ (0, 1)`, `(X, Y) ↦ RCLike.re (Kᴴ * X ^ s * K * Y ^ (1 - s)).trace` is jointly concave on
pairs of positive definite matrices. -/
theorem jointConcave_re_trace_rpow_mul_rpow (K : Matrix n n 𝕜) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {X₁ X₂ Y₁ Y₂ : Matrix n n 𝕜} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (Kᴴ * X₁ ^ s * K * Y₁ ^ (1 - s)).trace +
        b * RCLike.re (Kᴴ * X₂ ^ s * K * Y₂ ^ (1 - s)).trace ≤
      RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ s * K * (a • Y₁ + b • Y₂) ^ (1 - s)).trace := by
  have hX : (a • X₁ + b • X₂).PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  have hY : (a • Y₁ + b • Y₂).PosDef := TauCeti.convex_setOfPred_posDef hY₁ hY₂ ha hb hab
  set c := ∫ u in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ s u 1
  have hc : 0 < c := Real.integral_rpowIntegrand₀₁_one_pos hs
  refine le_of_mul_le_mul_left ?_ hc
  calc c * (a * RCLike.re (Kᴴ * X₁ ^ s * K * Y₁ ^ (1 - s)).trace +
          b * RCLike.re (Kᴴ * X₂ ^ s * K * Y₂ ^ (1 - s)).trace)
      = a * (c * RCLike.re (Kᴴ * X₁ ^ s * K * Y₁ ^ (1 - s)).trace) +
          b * (c * RCLike.re (Kᴴ * X₂ ^ s * K * Y₂ ^ (1 - s)).trace) := by ring
    _ = ∫ t in Ioi (0 : ℝ), (a * liebIntegrand K X₁ Y₁ s t + b * liebIntegrand K X₂ Y₂ s t) := by
        rw [integral_add ((integrableOn_liebIntegrand K hX₁ hY₁ hs).const_mul a)
            ((integrableOn_liebIntegrand K hX₂ hY₂ hs).const_mul b),
          integral_const_mul, integral_const_mul,
          integral_liebIntegrand K hX₁ hY₁ hs, integral_liebIntegrand K hX₂ hY₂ hs]
    _ ≤ ∫ t in Ioi (0 : ℝ), liebIntegrand K (a • X₁ + b • X₂) (a • Y₁ + b • Y₂) s t :=
        setIntegral_mono_on
          (((integrableOn_liebIntegrand K hX₁ hY₁ hs).const_mul a).add
            ((integrableOn_liebIntegrand K hX₂ hY₂ hs).const_mul b))
          (integrableOn_liebIntegrand K hX hY hs) measurableSet_Ioi
          fun _ ht ↦ liebIntegrand_concave_step K hX₁ hX₂ hY₁ hY₂ ha hb hab ht
    _ = c * RCLike.re (Kᴴ * (a • X₁ + b • X₂) ^ s * K * (a • Y₁ + b • Y₂) ^ (1 - s)).trace :=
        integral_liebIntegrand K hX hY hs

/-- **Lieb's power concavity theorem (`ConcaveOn` form):** for fixed `K : Matrix n n 𝕜` and
`s ∈ (0, 1)`, `(X, Y) ↦ RCLike.re (Kᴴ * X ^ s * K * Y ^ (1 - s)).trace` is jointly concave on
`{X | X.PosDef} ×ˢ {Y | Y.PosDef}`. -/
theorem concaveOn_re_trace_rpow_mul_rpow (K : Matrix n n 𝕜) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {Y : Matrix n n 𝕜 | Y.PosDef})
      (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
        RCLike.re (Kᴴ * p.1 ^ s * K * p.2 ^ (1 - s)).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConcave_re_trace_rpow_mul_rpow K hs hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

/-! ### Trace Young Inequality -/

/-- **Trace Young inequality:** for positive semidefinite matrices `Z, Y` and `s ∈ (0, 1)`,
`RCLike.re (Z * Y ^ (1 - s)).trace ≤
  s * RCLike.re (Z ^ (1 / s)).trace + (1 - s) * RCLike.re Y.trace`. -/
theorem PosSemidef.re_trace_mul_rpow_le_young {Z Y : Matrix n n 𝕜}
    (hZ : Z.PosSemidef) (hY : Y.PosSemidef) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    RCLike.re (Z * Y ^ (1 - s)).trace ≤
      s * RCLike.re (Z ^ (1 / s)).trace + (1 - s) * RCLike.re Y.trace := by
  have hs0 : 0 < s := hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hpq : Real.HolderConjugate (1 / s) (1 / (1 - s)) :=
    Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hs0]; linarith [hs.2], by
      field_simp [hs0.ne', h1s.ne']; ring⟩
  rw [show Z * Y ^ (1 - s) = cfc (fun x : ℝ ↦ x) Z * cfc (fun y : ℝ ↦ y ^ (1 - s)) Y by
      rw [cfc_id' ℝ Z hZ.isHermitian.isSelfAdjoint, CFC.rpow_eq_cfc_real hY.nonneg],
    hZ.isHermitian.re_trace_cfc_mul_cfc hY.isHermitian]
  have hZtr : RCLike.re (Z ^ (1 / s)).trace =
      ∑ i, ∑ j, hZ.isHermitian.eigenvalues i ^ (1 / s) *
        ‖⟪hZ.isHermitian.eigenvectorBasis i, hY.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [CFC.rpow_eq_cfc_real hZ.nonneg, hZ.isHermitian.trace_cfc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re, ← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_left,
      hZ.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  have hYtr : RCLike.re Y.trace =
      ∑ i, ∑ j, hY.isHermitian.eigenvalues j *
        ‖⟪hZ.isHermitian.eigenvectorBasis i, hY.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [hY.isHermitian.trace_eq_sum_eigenvalues, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.ofReal_re, ← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right,
      hY.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one]
  rw [hZtr, hYtr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hy := Real.young_inequality_of_nonneg (hZ.eigenvalues_nonneg i)
    (Real.rpow_nonneg (hY.eigenvalues_nonneg j) (1 - s)) hpq
  rw [← Real.rpow_mul (hY.eigenvalues_nonneg j), mul_one_div_cancel h1s.ne', Real.rpow_one] at hy
  have hy' : hZ.isHermitian.eigenvalues i * hY.isHermitian.eigenvalues j ^ (1 - s) ≤
      s * hZ.isHermitian.eigenvalues i ^ (1 / s) + (1 - s) * hY.isHermitian.eigenvalues j := by
    refine hy.trans_eq ?_; field_simp [hs0.ne', h1s.ne']
  have hw : 0 ≤ ‖⟪hZ.isHermitian.eigenvectorBasis i, hY.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 :=
    sq_nonneg _
  nlinarith

/-- Equality case of the trace Young inequality at `Y = Z ^ (1 / s)`:
`RCLike.re (Z * (Z ^ (1 / s)) ^ (1 - s)).trace = RCLike.re (Z ^ (1 / s)).trace`. -/
theorem PosSemidef.re_trace_mul_rpow_self_eq {Z : Matrix n n 𝕜} (hZ : Z.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    RCLike.re (Z * (Z ^ (1 / s)) ^ (1 - s)).trace = RCLike.re (Z ^ (1 / s)).trace := by
  have hs0 : 0 < s := hs.1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
  rw [CFC.rpow_rpow_of_exponent_nonneg Z (1 / s) (1 - s) (by positivity) h1s hZ.nonneg,
    CFC.rpow_eq_cfc_real hZ.nonneg, CFC.rpow_eq_cfc_real hZ.nonneg, hZ.isHermitian.mul_cfc]
  congr 2
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hZ.nonneg hx
  rcases hx0.eq_or_lt with rfl | hxpos
  · rw [zero_mul, Real.zero_rpow (by positivity)]
  · nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hxpos]; congr 1; field_simp [hs0.ne']; ring

/-! ### Epstein's Concavity Theorem -/

/-- **Epstein's concavity theorem:** for fixed `K : Matrix n n 𝕜` and `s ∈ (0, 1)`, the functional
`X ↦ RCLike.re ((Kᴴ * X ^ s * K) ^ (1 / s)).trace` is concave on `{X | X.PosDef}`. -/
theorem concaveOn_re_trace_conj_rpow_inv (K : Matrix n n 𝕜) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ {X : Matrix n n 𝕜 | X.PosDef}
      (fun X ↦ RCLike.re ((Kᴴ * X ^ s * K) ^ (1 / s)).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun X₁ hX₁ X₂ hX₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hX₁ hX₂
  set X := a • X₁ + b • X₂
  have hX : X.PosDef := TauCeti.convex_setOfPred_posDef hX₁ hX₂ ha hb hab
  set Z₁ := Kᴴ * X₁ ^ s * K; set Z₂ := Kᴴ * X₂ ^ s * K; set Z := Kᴴ * X ^ s * K
  have hZ₁ : Z₁.PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).conjTranspose_mul_mul_same K
  have hZ₂ : Z₂.PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).conjTranspose_mul_mul_same K
  have hZ : Z.PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).conjTranspose_mul_mul_same K
  let Y₁ (ε : ℝ) : Matrix n n 𝕜 := Z₁ ^ (1 / s) + ε • 1
  let Y₂ (ε : ℝ) : Matrix n n 𝕜 := Z₂ ^ (1 / s) + ε • 1
  have hYpd (W : Matrix n n 𝕜) {ε : ℝ} (hε : 0 < ε) :
      (W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)).PosDef := by
    simpa only [add_comm] using
      (PosDef.one.smul hε).add_posSemidef
        (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := W) (y := 1 / s)))
  let g (W : Matrix n n 𝕜) (ε : ℝ) : ℝ :=
    RCLike.re (W * (W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)) ^ (1 - s)).trace -
      (1 - s) * RCLike.re (W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)).trace
  have hg_lim (W : Matrix n n 𝕜) (hW : W.PosSemidef) :
      Tendsto (g W) (𝓝[>] 0) (𝓝 (s * RCLike.re (W ^ (1 / s)).trace)) := by
    have hcont_cfc : ContinuousOn (cfc (fun x : ℝ ↦ x ^ (1 - s)) : Matrix n n 𝕜 → Matrix n n 𝕜)
        {A | A.IsHermitian} :=
      TauCeti.continuousOn_matrix_cfc (Real.continuous_rpow_const (sub_nonneg.mpr hs.2.le))
    have hpath_cont : Continuous (fun ε : ℝ ↦ W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)) := by fun_prop
    have hpath : Tendsto (fun ε : ℝ ↦ W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0)
        (𝓝 (W ^ (1 / s))) := by
      simpa only [zero_smul, add_zero] using (hpath_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmaps : MapsTo (fun ε : ℝ ↦ W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)) (Ioi 0)
        {A | A.IsHermitian} := fun _ hε ↦ (hYpd W hε).isHermitian
    have hrpow : Tendsto (fun ε : ℝ ↦ (W ^ (1 / s) + ε • (1 : Matrix n n 𝕜)) ^ (1 - s)) (𝓝[>] 0)
        (𝓝 ((W ^ (1 / s)) ^ (1 - s))) := by
      have h1 : Tendsto (fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x ^ (1 - s))
          (W ^ (1 / s) + ε • (1 : Matrix n n 𝕜))) (𝓝[>] 0)
          (𝓝 (cfc (fun x : ℝ ↦ x ^ (1 - s)) (W ^ (1 / s)))) :=
        (hcont_cfc.continuousWithinAt
          (Matrix.nonneg_iff_posSemidef.mp
            (CFC.rpow_nonneg (a := W) (y := 1 / s))).isHermitian).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
            (eventually_mem_nhdsWithin.mono fun _ hε ↦ hmaps hε))
      rw [← CFC.rpow_eq_cfc_real (CFC.rpow_nonneg (a := W) (y := 1 / s))] at h1
      exact h1.congr' (eventually_mem_nhdsWithin.mono fun _ hε ↦
        (CFC.rpow_eq_cfc_real (hYpd W hε).posSemidef.nonneg).symm)
    have htr : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) :=
      RCLike.reCLM.continuous.comp
        (by change Continuous fun M : Matrix n n 𝕜 ↦ ∑ i, M i i; fun_prop)
    have hlim : Tendsto (g W) (𝓝[>] 0)
        (𝓝 (RCLike.re (W * (W ^ (1 / s)) ^ (1 - s)).trace -
          (1 - s) * RCLike.re (W ^ (1 / s)).trace)) :=
      (htr.tendsto _ |>.comp ((tendsto_const_nhds (x := W)).mul hrpow)).sub
        ((htr.tendsto _ |>.comp hpath).const_mul (1 - s))
    rw [hW.re_trace_mul_rpow_self_eq hs] at hlim
    simpa only [show RCLike.re (W ^ (1 / s)).trace - (1 - s) * RCLike.re (W ^ (1 / s)).trace =
      s * RCLike.re (W ^ (1 / s)).trace by ring] using hlim
  have hle_eps : ∀ ε ∈ Ioi (0 : ℝ),
      a * g Z₁ ε + b * g Z₂ ε ≤ s * RCLike.re (Z ^ (1 / s)).trace := fun ε hε ↦ by
    have hY₁pd : (Y₁ ε).PosDef := hYpd Z₁ hε
    have hY₂pd : (Y₂ ε).PosDef := hYpd Z₂ hε
    have hYpd' : (a • Y₁ ε + b • Y₂ ε).PosDef :=
      TauCeti.convex_setOfPred_posDef hY₁pd hY₂pd ha hb hab
    have hyoung := hZ.re_trace_mul_rpow_le_young hYpd'.posSemidef hs
    have hlieb := jointConcave_re_trace_rpow_mul_rpow K hs hX₁ hX₂ hY₁pd hY₂pd ha hb hab
    have htr : RCLike.re (a • Y₁ ε + b • Y₂ ε).trace =
        a * RCLike.re (Y₁ ε).trace + b * RCLike.re (Y₂ ε).trace := by
      simp only [trace_add, trace_smul, map_add, RCLike.smul_re]
    have htr_mul : (1 - s) * RCLike.re (a • Y₁ ε + b • Y₂ ε).trace =
        a * ((1 - s) * RCLike.re (Y₁ ε).trace) + b * ((1 - s) * RCLike.re (Y₂ ε).trace) := by
      rw [htr]; ring
    rw [htr_mul] at hyoung
    dsimp only [Z, Z₁, Z₂, X, Y₁, Y₂, g] at hyoung hlieb ⊢
    linarith
  have hlim_all := ((hg_lim Z₁ hZ₁).const_mul a).add ((hg_lim Z₂ hZ₂).const_mul b)
  have hbound : a * (s * RCLike.re (Z₁ ^ (1 / s)).trace) +
      b * (s * RCLike.re (Z₂ ^ (1 / s)).trace) ≤ s * RCLike.re (Z ^ (1 / s)).trace :=
    le_of_tendsto hlim_all (eventually_mem_nhdsWithin.mono hle_eps)
  change a * RCLike.re (Z₁ ^ (1 / s)).trace + b * RCLike.re (Z₂ ^ (1 / s)).trace ≤
    RCLike.re (Z ^ (1 / s)).trace
  nlinarith [hs.1]

/-! ### Homogeneity and Supporting-Hyperplane Directional Derivative Inequality -/

private lemma rpow_smul_posSemidef {X : Matrix n n 𝕜} (hX : X.PosSemidef) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) : (c • X) ^ r = c ^ r • X ^ r := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [zero_smul, Real.zero_rpow hr.ne', zero_smul, ← CFC.rpow_eq_pow, CFC.zero_rpow hr.ne']
  · rw [CFC.rpow_eq_cfc_real (hX.smul hc).nonneg, CFC.rpow_eq_cfc_real hX.nonneg,
      ← cfc_comp_smul c (fun x : ℝ ↦ x ^ r) X ((X.finite_real_spectrum.image _).continuousOn _)
        hX.isHermitian.isSelfAdjoint,
      ← cfc_const_mul (c ^ r) (fun x : ℝ ↦ x ^ r) X (X.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x hx ↦ Real.mul_rpow hc (spectrum_nonneg_of_nonneg hX.nonneg hx)

/-- Positive degree-1 homogeneity of Epstein's trace functional:
`RCLike.re ((Kᴴ * (c • X) ^ s * K) ^ (1 / s)).trace =
  c * RCLike.re ((Kᴴ * X ^ s * K) ^ (1 / s)).trace`
for positive semidefinite `X`, `0 ≤ c`, and `0 < s`. -/
theorem re_trace_conj_rpow_inv_smul (K : Matrix n n 𝕜) {X : Matrix n n 𝕜} (hX : X.PosSemidef)
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    RCLike.re ((Kᴴ * (c • X) ^ s * K) ^ (1 / s)).trace =
      c * RCLike.re ((Kᴴ * X ^ s * K) ^ (1 / s)).trace := by
  have hZ : (Kᴴ * X ^ s * K).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).conjTranspose_mul_mul_same K
  rw [rpow_smul_posSemidef hX hc hs, Matrix.mul_smul, Matrix.smul_mul,
    rpow_smul_posSemidef hZ (Real.rpow_nonneg hc s) (by positivity),
    ← Real.rpow_mul hc, mul_one_div_cancel hs.ne', Real.rpow_one, trace_smul, RCLike.smul_re]

private lemma isHermitian_daleckiiKreinCLM (f : ℝ → ℝ) (A H : selfAdjoint (Matrix n n 𝕜)) :
    (daleckiiKreinCLM f A H).IsHermitian := by
  set hA : (A : Matrix n n 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.property
  set hH : (H : Matrix n n 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr H.property
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  rw [daleckiiKreinCLM_apply]
  change (U * ((dividedDiffMatrix f (A : Matrix n n 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙
    (Uᴴ * (H : Matrix n n 𝕜) * U)) * Uᴴ).IsHermitian
  have hmid : ((dividedDiffMatrix f (A : Matrix n n 𝕜) hA).map (algebraMap ℝ 𝕜) ⊙
      (Uᴴ * (H : Matrix n n 𝕜) * U)).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, hadamard_apply, map_apply, RCLike.algebraMap_eq_ofReal,
      star_mul, RCLike.star_def, RCLike.conj_ofReal]
    have hΓ : dividedDiffMatrix f (A : Matrix n n 𝕜) hA j i =
        dividedDiffMatrix f (A : Matrix n n 𝕜) hA i j := by
      simpa only [transpose_apply] using congr_fun₂ (dividedDiffMatrix_transpose f _ hA) i j
    have hB : (Uᴴ * (H : Matrix n n 𝕜) * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hH
    rw [hΓ, ← RCLike.star_def, ← conjTranspose_apply, hB.eq, mul_comm]
  simpa only [conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Uᴴ hmid

/-- Directional derivative of `X ↦ RCLike.re ((Kᴴ * X ^ s * K) ^ r).trace` at a positive definite
matrix `X` in any Hermitian direction `H`, for arbitrary real exponents `s, r : ℝ`, assuming
`Kᴴ * X ^ s * K` is positive definite. -/
theorem PosDef.hasDerivAt_re_trace_conj_rpow_rpow {X H : Matrix n n 𝕜} (hX : X.PosDef)
    (hH : H.IsHermitian) (K : Matrix n n 𝕜) {s r : ℝ} (hK : (Kᴴ * X ^ s * K).PosDef) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re ((Kᴴ * (X + t • H) ^ s * K) ^ r).trace)
      (r * RCLike.re (K * (Kᴴ * X ^ s * K) ^ (r - 1) * Kᴴ *
        daleckiiKreinCLM (fun x ↦ x ^ s)
          ⟨X, hX.isHermitian.isSelfAdjoint⟩ ⟨H, hH.isSelfAdjoint⟩).trace) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  set A₀ : selfAdjoint (Matrix n n 𝕜) := ⟨X, hX.isHermitian.isSelfAdjoint⟩
  set H₀ : selfAdjoint (Matrix n n 𝕜) := ⟨H, hH.isSelfAdjoint⟩
  let γ : ℝ → selfAdjoint (Matrix n n 𝕜) := fun t ↦ A₀ + t • H₀
  have hγ : HasDerivAt γ H₀ 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ ?_)
    simp [γ, slope_def_module, smul_smul, inv_mul_cancel₀ ht]
  have hγ0 : γ 0 = A₀ := by simp [γ]
  have hspecX : spectrum ℝ (A₀ : Matrix n n 𝕜) ⊆ Ioi 0 := fun x hx ↦
    (isStrictlyPositive_iff_posDef.mpr hX).spectrum_pos hx
  have hpow_s : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ s) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx
  have hfd := hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hpow_s hspecX
  rw [← hγ0] at hfd
  have hd_spec := hfd.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hd_spec
  let conjK : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    { toFun := fun M ↦ Kᴴ * M * K
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  let φ : ℝ → selfAdjoint (Matrix n n 𝕜) := fun t ↦
    ⟨Kᴴ * spectralFun (fun x : ℝ ↦ x ^ s) (γ t) * K,
      (isHermitian_conjTranspose_mul_mul K (isHermitian_spectralFun _ _)).isSelfAdjoint⟩
  set D₀ : Matrix n n 𝕜 := daleckiiKreinCLM (fun x : ℝ ↦ x ^ s) A₀ H₀
  set V₀ : selfAdjoint (Matrix n n 𝕜) :=
    ⟨Kᴴ * D₀ * K,
      (isHermitian_conjTranspose_mul_mul K (isHermitian_daleckiiKreinCLM _ _ _)).isSelfAdjoint⟩
  have hφ : HasDerivAt φ V₀ 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact hasDerivAt_iff_tendsto_slope.mp (conjK.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_spec)
  have hφ0 : (φ 0 : Matrix n n 𝕜) = Kᴴ * X ^ s * K := by
    dsimp only [φ]
    rw [spectralFun_def, hγ0]
    change Kᴴ * cfc (fun x : ℝ ↦ x ^ s) X * K = _
    rw [← CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
  have hspecZ : spectrum ℝ (φ 0 : Matrix n n 𝕜) ⊆ Ioi 0 := fun x hx ↦
    (isStrictlyPositive_iff_posDef.mpr hK).spectrum_pos (hφ0 ▸ hx)
  have hpow_r : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ r) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx
  have hd_tr := (hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hpow_r
    hspecZ).comp_hasDerivAt (0 : ℝ) hφ
  have hd_re := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_tr
  have hev_pd : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t : Matrix n n 𝕜).PosDef :=
    hγ.continuousAt (isOpen_setOfPred_posDef_selfAdjoint.mem_nhds (by simpa [γ, A₀] using hX))
  have hev_eq : (fun t : ℝ ↦ RCLike.re (traceSpectralFun (fun x : ℝ ↦ x ^ r) (φ t))) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ RCLike.re ((Kᴴ * (X + t • H) ^ s * K) ^ r).trace) := by
    filter_upwards [hev_pd] with t ht
    have hγt : (γ t : Matrix n n 𝕜) = X + t • H := rfl
    have hsp : spectralFun (fun x : ℝ ↦ x ^ s) (γ t) = (X + t • H) ^ s := by
      rw [spectralFun_def, hγt, CFC.rpow_eq_cfc_real (hγt ▸ ht).posSemidef.nonneg]
    have hZt : (Kᴴ * (X + t • H) ^ s * K).PosSemidef :=
      (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).conjTranspose_mul_mul_same K
    simp only [traceSpectralFun_def, φ, hsp, CFC.rpow_eq_cfc_real hZt.nonneg]
  have hval : RCLike.re (traceSpectralGradCLM (fun x : ℝ ↦ x ^ r) (φ 0) V₀) =
      r * RCLike.re (K * (Kᴴ * X ^ s * K) ^ (r - 1) * Kᴴ * D₀).trace := by
    rw [traceSpectralGradCLM_apply, hφ0]
    have hcfc_d : cfc (deriv (fun x : ℝ ↦ x ^ r)) (Kᴴ * X ^ s * K) =
        r • (Kᴴ * X ^ s * K) ^ (r - 1) := by
      rw [CFC.rpow_eq_cfc_real hK.posSemidef.nonneg,
        ← cfc_const_mul r (fun x : ℝ ↦ x ^ (r - 1)) _
          ((Kᴴ * X ^ s * K).finite_real_spectrum.continuousOn _)]
      refine cfc_congr fun x hx ↦ ?_
      have hx0 : 0 < x := (isStrictlyPositive_iff_posDef.mpr hK).spectrum_pos hx
      exact (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).deriv
    rw [hcfc_d, Matrix.smul_mul, trace_smul, RCLike.smul_re]
    congr 1
    change RCLike.re ((Kᴴ * X ^ s * K) ^ (r - 1) * (Kᴴ * D₀ * K)).trace = _
    rw [show (Kᴴ * X ^ s * K) ^ (r - 1) * (Kᴴ * D₀ * K) =
        ((Kᴴ * X ^ s * K) ^ (r - 1) * Kᴴ * D₀) * K by simp only [Matrix.mul_assoc],
      trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hd_final := hd_re.congr_of_eventuallyEq hev_eq.symm
  simpa only [RCLike.reCLM_apply, hval] using hd_final

/-- Directional derivative of Epstein's trace functional at a positive definite matrix `X` in any
Hermitian direction `H`, assuming `Kᴴ * X ^ s * K` is positive definite (specialization of
`PosDef.hasDerivAt_re_trace_conj_rpow_rpow` to `r = 1 / s`). -/
theorem PosDef.hasDerivAt_re_trace_conj_rpow_inv {X H : Matrix n n 𝕜} (hX : X.PosDef)
    (hH : H.IsHermitian) (K : Matrix n n 𝕜) {s : ℝ} (hK : (Kᴴ * X ^ s * K).PosDef) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re ((Kᴴ * (X + t • H) ^ s * K) ^ (1 / s)).trace)
      (s⁻¹ * RCLike.re (K * (Kᴴ * X ^ s * K) ^ (1 / s - 1) * Kᴴ *
        daleckiiKreinCLM (fun x ↦ x ^ s)
          ⟨X, hX.isHermitian.isSelfAdjoint⟩ ⟨H, hH.isSelfAdjoint⟩).trace) 0 := by
  simpa only [one_div] using hX.hasDerivAt_re_trace_conj_rpow_rpow hH K (r := 1 / s) hK

/-- **Supporting-hyperplane inequality for Epstein's trace functional:** for positive definite
`X, H`, `s ∈ (0, 1)`, and `K` with `(Kᴴ * X ^ s * K).PosDef`, the value at `H` is bounded above
by the directional derivative at `X` in direction `H`. -/
theorem PosDef.re_trace_conj_rpow_inv_le_deriv {X H : Matrix n n 𝕜} (hX : X.PosDef)
    (hH : H.PosDef) (K : Matrix n n 𝕜) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hK : (Kᴴ * X ^ s * K).PosDef) :
    RCLike.re ((Kᴴ * H ^ s * K) ^ (1 / s)).trace ≤
      s⁻¹ * RCLike.re (K * (Kᴴ * X ^ s * K) ^ (1 / s - 1) * Kᴴ *
        daleckiiKreinCLM (fun x ↦ x ^ s)
          ⟨X, hX.isHermitian.isSelfAdjoint⟩ ⟨H, hH.isHermitian.isSelfAdjoint⟩).trace := by
  let Φ (P : Matrix n n 𝕜) : ℝ := RCLike.re ((Kᴴ * P ^ s * K) ^ (1 / s)).trace
  have hderiv := hX.hasDerivAt_re_trace_conj_rpow_inv hH.isHermitian K hK
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).2
  refine ge_of_tendsto htend (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  have ht1 : 0 < 1 + t := by linarith
  have hconc := (concaveOn_re_trace_conj_rpow_inv K hs).2 hX hH
    (by positivity : (0 : ℝ) ≤ (1 + t)⁻¹) (by positivity : (0 : ℝ) ≤ t / (1 + t))
    (by field_simp [ht1.ne'])
  have hcomb : (1 + t)⁻¹ • X + (t / (1 + t)) • H = (1 + t)⁻¹ • (X + t • H) := by
    rw [smul_add, smul_smul]; congr 2; ring
  have hhom := re_trace_conj_rpow_inv_smul K (hX.add (hH.smul ht)).posSemidef
    (inv_nonneg.mpr ht1.le) hs.1
  rw [hcomb] at hconc
  change (1 + t)⁻¹ * Φ X + (t / (1 + t)) * Φ H ≤ Φ ((1 + t)⁻¹ • (X + t • H)) at hconc
  change Φ ((1 + t)⁻¹ • (X + t • H)) = (1 + t)⁻¹ * Φ (X + t • H) at hhom
  rw [hhom] at hconc
  have hmul : Φ X + t * Φ H ≤ Φ (X + t • H) := by
    have := mul_le_mul_of_nonneg_left hconc ht1.le
    rw [mul_add, mul_inv_cancel_left₀ ht1.ne', mul_inv_cancel_left₀ ht1.ne',
      ← mul_assoc, mul_div_cancel₀ _ ht1.ne'] at this
    exact this
  rw [slope_def_field, sub_zero, zero_smul, add_zero]
  exact (le_div_iff₀ ht).mpr (by linarith)

end Main

/-! ### Concrete `2 × 2` Positive and Sharpness Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_isSymm {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_posDef {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (mat2 a b b d).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr mat2_isSymm) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ mat2 a b b d *ᵥ x =
      a * (x 0 + (b / a) * x 1) ^ 2 + ((a * d - b ^ 2) / a) * (x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, mat2, Matrix.of_apply]
    field_simp [ha.ne']; ring]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [h1]; simp only [mul_zero, add_zero, sq]; exact mul_pos ha (mul_self_pos.mpr h0)
  · positivity

private lemma rpow_diagonal_real {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i) (r : ℝ) :
    (diagonal d) ^ r = diagonal (fun i ↦ d i ^ r) := by
  have hpsd : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr hd
  rw [CFC.rpow_eq_cfc_real hpsd.nonneg]
  ext i j
  have heig : toEuclideanLin (diagonal d) (EuclideanSpace.single j 1) =
      (d j : ℝ) • EuclideanSpace.single j 1 := by
    ext k; simp [toLpLin_apply]
  have hcfc := hpsd.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ r) heig
  have h' : cfc (fun x : ℝ ↦ x ^ r) (diagonal d) i j = if i = j then d j ^ r else 0 := by
    simpa [toLpLin_apply, mulVec, dotProduct] using congr_arg (fun v ↦ v.ofLp i) hcfc
  rw [h', diagonal_apply]; split_ifs with hij
  · subst hij; rfl
  · rfl

/-- Positive `2 × 2` witness for Lieb's power concavity theorem on non-commuting matrices at
`s = 1 / 2`. -/
theorem lieb_rpow_concavity_witness_fin_two :
    ∃ (K X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ Y₁.PosDef ∧ Y₂.PosDef ∧ K * X₁ ≠ X₁ * K ∧ X₁ * Y₁ ≠ Y₁ * X₁ ∧
        (1 / 2 : ℝ) * (Kᴴ * X₁ ^ (1 / 2 : ℝ) * K * Y₁ ^ (1 - 1 / 2 : ℝ)).trace +
          (1 / 2 : ℝ) * (Kᴴ * X₂ ^ (1 / 2 : ℝ) * K * Y₂ ^ (1 - 1 / 2 : ℝ)).trace ≤
          (Kᴴ * ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) ^ (1 / 2 : ℝ) * K *
            ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂) ^ (1 - 1 / 2 : ℝ)).trace := by
  let K := mat2 1 1 0 1
  let X₁ := mat2 2 1 1 2; let X₂ := mat2 2 (-1) (-1) 2
  let Y₁ := mat2 3 0 0 1; let Y₂ := mat2 1 0 0 3
  have hX₁ : X₁.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hX₂ : X₂.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hY₁ : Y₁.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hY₂ : Y₂.PosDef := mat2_posDef (by norm_num) (by norm_num)
  refine ⟨K, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := congr_fun₂ h 0 0; simp [K, X₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this
  · have := congr_fun₂ h 0 1; simp [X₁, Y₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this
  · simpa only [RCLike.re_to_real] using
      jointConcave_re_trace_rpow_mul_rpow K (s := (1 / 2 : ℝ)) (by norm_num) hX₁ hX₂ hY₁ hY₂
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Positive `2 × 2` witness for Epstein's concavity theorem on non-commuting matrices at
`s = 1 / 2`. -/
theorem epstein_concavity_witness_fin_two :
    ∃ (K X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ),
      X₁.PosDef ∧ X₂.PosDef ∧ K * X₁ ≠ X₁ * K ∧ X₁ * X₂ ≠ X₂ * X₁ ∧
        (1 / 2 : ℝ) * ((Kᴴ * X₁ ^ (1 / 2 : ℝ) * K) ^ (1 / (1 / 2 : ℝ))).trace +
          (1 / 2 : ℝ) * ((Kᴴ * X₂ ^ (1 / 2 : ℝ) * K) ^ (1 / (1 / 2 : ℝ))).trace ≤
          ((Kᴴ * ((1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂) ^ (1 / 2 : ℝ) * K) ^
            (1 / (1 / 2 : ℝ))).trace := by
  let K := mat2 1 1 0 1
  let X₁ := mat2 2 1 1 2; let X₂ := mat2 3 0 0 1
  have hX₁ : X₁.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hX₂ : X₂.PosDef := mat2_posDef (by norm_num) (by norm_num)
  refine ⟨K, X₁, X₂, hX₁, hX₂, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := congr_fun₂ h 0 0; simp [K, X₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this
  · have := congr_fun₂ h 0 1; simp [X₁, X₂, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this
  · simpa only [RCLike.re_to_real, smul_eq_mul] using
      (concaveOn_re_trace_conj_rpow_inv K (s := (1 / 2 : ℝ)) (by norm_num)).2 hX₁ hX₂
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Sharpness counterexample: Epstein's concavity theorem fails at `s = 2 ∉ (0, 1)` on `2 × 2`
real positive definite matrices. -/
theorem not_concaveOn_re_trace_conj_rpow_inv_two_fin_two :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ ConcaveOn ℝ {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef}
          (fun X ↦ RCLike.re ((Kᴴ * X ^ (2 : ℝ) * K) ^ (1 / (2 : ℝ))).trace) := by
  let K := mat2 1 0 0 0
  refine ⟨K, fun hconc ↦ ?_⟩
  let X₁ := mat2 2 1 1 2; let X₂ := mat2 2 (-1) (-1) 2
  have hX₁ : X₁.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hX₂ : X₂.PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hle := hconc.2 hX₁ hX₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [RCLike.re_to_real, smul_eq_mul] at hle
  have hmid : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ = mat2 2 0 0 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₁, X₂, mat2] <;> norm_num
  have hX₁_sq : Kᴴ * X₁ ^ (2 : ℝ) * K = diagonal ![5, 0] := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast X₁ 2 hX₁.posSemidef.nonneg,
      pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, X₁, mat2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hX₂_sq : Kᴴ * X₂ ^ (2 : ℝ) * K = diagonal ![5, 0] := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast X₂ 2 hX₂.posSemidef.nonneg,
      pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, X₂, mat2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM_pd : (mat2 2 0 0 2).PosDef := mat2_posDef (by norm_num) (by norm_num)
  have hM_sq : Kᴴ * (mat2 2 0 0 2) ^ (2 : ℝ) * K = diagonal ![4, 0] := by
    have hpow : (mat2 2 0 0 2) ^ (2 : ℝ) = mat2 2 0 0 2 * mat2 2 0 0 2 := by
      simpa only [Nat.cast_ofNat, pow_two] using
        CFC.rpow_natCast (mat2 2 0 0 2) 2 hM_pd.posSemidef.nonneg
    rw [hpow]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, mat2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hmid, hX₁_sq, hX₂_sq, hM_sq,
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num),
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num)] at hle
  simp only [trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), add_zero] at hle
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : (2 : ℝ) < (5 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Sharpness counterexample: Lieb's power concavity theorem fails at `s = 2 ∉ (0, 1)` on `2 × 2`
real positive definite matrices. -/
theorem not_concaveOn_re_trace_rpow_mul_rpow_two_fin_two :
    ¬ ConcaveOn ℝ ({X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ
        {Y : Matrix (Fin 2) (Fin 2) ℝ | Y.PosDef})
      (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
        RCLike.re ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * p.1 ^ (2 : ℝ) * 1 *
          p.2 ^ (1 - 2 : ℝ)).trace) := by
  intro hconc
  let X₁ := diagonal ![(1 : ℝ), 3]; let X₂ := diagonal ![(3 : ℝ), 1]
  have hX₁ : X₁.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hX₂ : X₂.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hle := hconc.2
    (show (X₁, (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ {Y | Y.PosDef} from ⟨hX₁, PosDef.one⟩)
    (show (X₂, (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      {X : Matrix (Fin 2) (Fin 2) ℝ | X.PosDef} ×ˢ {Y | Y.PosDef} from ⟨hX₂, PosDef.one⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, RCLike.re_to_real, smul_eq_mul, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, CFC.one_rpow] at hle
  have h1 : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • 1 = 1 := by
    rw [← add_smul]; norm_num
  have hmid : (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₂ = diagonal ![(2 : ℝ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₁, X₂] <;> norm_num
  rw [h1, hmid, CFC.one_rpow, Matrix.mul_one,
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num),
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num),
    rpow_diagonal_real (fun i ↦ by fin_cases i <;> norm_num)] at hle
  simp only [trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hle
  norm_num at hle

end Witnesses

end Matrix
