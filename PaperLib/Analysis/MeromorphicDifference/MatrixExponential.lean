module

public import PaperLib.Analysis.MeromorphicDifference.Summability
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Invariants
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Matrix Exponential Surjectivity, Meromorphic Exponentials, and Shifted Gamma Products

This module develops the (under standard Lean axioms) analytic and algebraic infrastructure
underlying unconditional
meromorphic fundamental solutions of constant-matrix and rank-one rational linear difference
equations over `TauCeti.RiemannSurface.MeromorphicFunction ℂ`:

- **Complex matrix exponential surjectivity (`Matrix.exists_exp_eq_of_isUnit_complex`)**: combines
  the nilpotent logarithm `IsNilpotent.log` (`TauCeti.RingTheory.Nilpotent.Log`,
  `TauCeti.Analysis.Normed.Algebra.NilpotentExponential`) with the Jordan–Chevalley
  spectral-projector decomposition over $\mathbb{C}$ to prove surjectivity of
  $\exp : M_\iota(\mathbb{C}) \to \mathrm{GL}_\iota(\mathbb{C})$.
- **Complex rescaling automorphisms (`TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv`)**:
  pullback along the biholomorphic dilation $z \mapsto c z$ ($c \neq 0$) via Mathlib's
  `ContinuousLinearEquiv.smulLeft` and `ContinuousLinearEquiv.toDiffeomorph`, intertwining
  arbitrary-step shifts $T_c$ with the unit shift $T_1$.
- **Scalar and matrix exponential meromorphic elements (`expConst`, `expMatrix`,
  `exists_expMatrix_shiftAlgEquiv_eq`)**: global entire lifts $z \mapsto \exp(c z)$ and
  $z \mapsto \exp(z B)$ in `MeromorphicFunction ℂ`, their additivity, invertibility, shift laws,
  Jacobi determinant formula $\det(\exp(z B)) = \exp(\mathrm{tr}(B)\, z)$ via `Matrix.det_exp`,
  and unconditional constant-matrix difference solutions for every
  $A \in \mathrm{GL}_\iota(\mathbb{C})$ and $c \neq 0$.
- **Shifted Euler Gamma products and rank-one rational difference solutions (`gammaShift`,
  `gammaShiftProd`, `exists_unit_shiftAlgEquiv_eq_ofPlaneRatFunc_mul`)**: translates
  $\Gamma(z - \zeta)$, finite products thereof with ascending Pochhammer shift formulas, and
  unconditional unit solutions of $T_c u = \iota(R)\, u$ for every nonzero step $c \neq 0$ and
  every nonzero rational function $R \in \mathbb{C}(X) \setminus \{0\}$.

## Main declarations

- `Matrix.exists_exp_eq_of_isUnit_complex`.
- `TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv`,
  `TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv_symm`,
  `TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv_planeCoordinate`,
  `TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv_shiftAlgEquiv`,
  `TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv_comp_shiftAlgEquiv`.
- `TauCeti.RiemannSurface.MeromorphicFunction.expConst`,
  `TauCeti.RiemannSurface.MeromorphicFunction.expMatrix`,
  `TauCeti.RiemannSurface.MeromorphicFunction.scaleAlgEquiv_expMatrix`,
  `TauCeti.RiemannSurface.MeromorphicFunction.det_expMatrix`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_expMatrix_shiftAlgEquiv_eq`.
- `TauCeti.RiemannSurface.MeromorphicFunction.gammaShift`,
  `TauCeti.RiemannSurface.MeromorphicFunction.gammaShiftProd`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_unit_shiftAlgEquiv_one_eq_aeval_mul`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_unit_shiftAlgEquiv_one_eq_rat_mul`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_unit_shiftAlgEquiv_one_eq_ofPlaneRatFunc_mul`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_unit_shiftAlgEquiv_eq_aeval_mul`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_unit_shiftAlgEquiv_eq_rat_mul`,
  `TauCeti.RiemannSurface.MeromorphicFunction.exists_unit_shiftAlgEquiv_eq_ofPlaneRatFunc_mul`.

## References

* Oleg Mushkarov, Nikolai Nikolov, *A Picard little theorem for entire functions of matrices*,
  arXiv:2412.08678 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function OnePoint Polynomial Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

/-! ### 1. Surjectivity of the complex matrix exponential onto `GL_ι(ℂ)` -/

namespace Matrix

section ExpSurjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_sum_smul_of_isIdempotentElem {α : Type*} (s : Finset α)
    (c : α → ℂ) (Q : α → Matrix ι ι ℂ)
    (hidem : ∀ a ∈ s, Q a * Q a = Q a)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Q a * Q b = 0)
    (hsum : ∑ a ∈ s, Q a = 1) :
    NormedSpace.exp (∑ a ∈ s, c a • Q a) = ∑ a ∈ s, Complex.exp (c a) • Q a := by
  have hpow : ∀ k : ℕ, (∑ a ∈ s, c a • Q a) ^ k = ∑ a ∈ s, (c a ^ k) • Q a := fun k ↦ by
    induction k with
    | zero => simpa using hsum.symm
    | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single a]
      · rw [smul_mul_smul_comm, hidem a ha, pow_succ]
      · intro b hb hba
        rw [smul_mul_smul_comm, horth a ha b hb hba.symm, smul_zero]
      · intro ha'; exact absurd ha ha'
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) (∑ a ∈ s, c a • Q a)]
  have hterm : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ • (∑ a ∈ s, c a • Q a) ^ k =
      ∑ a ∈ s, ((k.factorial : ℂ)⁻¹ * c a ^ k) • Q a := fun k ↦ by
    rw [hpow k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul]
  simp_rw [hterm]
  have hcsum : ∀ a : α,
      HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * c a ^ k) (Complex.exp (c a)) := fun a ↦ by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c a)
  have hsummable : ∀ a ∈ s, Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * c a ^ k) • Q a := by
    intro a _
    let φ : ℂ →L[ℂ] Matrix ι ι ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Q a)
    exact (φ.hasSum (hcsum a)).summable
  rw [Summable.tsum_finsetSum hsummable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let φ : ℂ →L[ℂ] Matrix ι ι ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Q a)
  exact (φ.hasSum (hcsum a)).tsum_eq

/-- Surjectivity of the complex matrix exponential onto $\mathrm{GL}_\iota(\mathbb{C})$: for every
finite index type $\iota$ with decidable equality and every invertible matrix
$A \in M_\iota(\mathbb{C})$, there exists $B \in M_\iota(\mathbb{C})$ such that
$\exp(B) = A$. -/
theorem exists_exp_eq_of_isUnit_complex {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    ∃ B : Matrix ι ι ℂ, NormedSpace.exp B = A := by
  let f : Module.End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv' A
  have hf_unit : IsUnit f := hA.map Matrix.toLinAlgEquiv'.toRingEquiv
  have hf : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  let S : Finset ℂ := (Module.End.finite_hasEigenvalue f).toFinset
  let P : ℂ → Module.End ℂ (ι → ℂ) := PaperLib.Module.End.spectralProj f hf
  have hμ_ne_zero : ∀ μ ∈ S, μ ≠ 0 := fun μ hμ h0 ↦ by
    subst h0
    have hev : f.HasEigenvalue 0 := (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hfv : f v = 0 := by simpa using Module.End.mem_eigenspace_iff.mp hv.1
    have hinj : Function.Injective f := (Module.End.isUnit_iff f).mp hf_unit |>.1
    exact hv.2 (hinj (hfv.trans (map_zero f).symm))
  let s : Module.End ℂ (ι → ℂ) := PaperLib.Module.End.semisimplePart f
  let n : Module.End ℂ (ι → ℂ) := PaperLib.Module.End.nilpotentPart f
  have hs_unit : IsUnit s := (PaperLib.Module.End.isUnit_semisimplePart_iff f).mpr hf_unit
  let su : (Module.End ℂ (ι → ℂ))ˣ := hs_unit.unit
  have hsu : (su : Module.End ℂ (ι → ℂ)) = s := hs_unit.unit_spec
  let N : Module.End ℂ (ι → ℂ) := (su⁻¹ : (Module.End ℂ (ι → ℂ))ˣ) * n
  have hcomm_sn : Commute s n :=
    (PaperLib.Module.End.commute_nilpotentPart_semisimplePart f).symm
  have hcomm_su_inv_n : Commute ((su⁻¹ : (Module.End ℂ (ι → ℂ))ˣ) : Module.End ℂ (ι → ℂ)) n :=
    Commute.units_inv_left (by rwa [hsu])
  have hN_nil : IsNilpotent N :=
    hcomm_su_inv_n.isNilpotent_mul_left (PaperLib.Module.End.isNilpotent_nilpotentPart f)
  obtain ⟨m, hm⟩ := hN_nil
  have hcomm_fN : Commute f N := by
    have hcomm_fsu : Commute f ((su⁻¹ : (Module.End ℂ (ι → ℂ))ˣ) : Module.End ℂ (ι → ℂ)) :=
      Commute.units_inv_right
        (by simpa [hsu] using PaperLib.Module.End.commute_self_semisimplePart f)
    exact hcomm_fsu.mul_right (PaperLib.Module.End.commute_self_nilpotentPart f)
  have hf_mul : s * (1 + N) = f := by
    rw [mul_add, mul_one, ← mul_assoc, ← hsu, Units.mul_inv, one_mul]
    exact PaperLib.Module.End.semisimplePart_add_nilpotentPart f
  let Ls : Module.End ℂ (ι → ℂ) := ∑ μ ∈ S, Complex.log μ • P μ
  let Bs : Matrix ι ι ℂ := LinearMap.toMatrixAlgEquiv' Ls
  let Q : ℂ → Matrix ι ι ℂ := fun μ ↦ LinearMap.toMatrixAlgEquiv' (P μ)
  have hBs_eq : Bs = ∑ μ ∈ S, Complex.log μ • Q μ := by
    simp only [Bs, Ls, Q, map_sum, map_smul]
  have hexp_Bs : NormedSpace.exp Bs = LinearMap.toMatrixAlgEquiv' s := by
    rw [hBs_eq, exp_sum_smul_of_isIdempotentElem S Complex.log Q]
    · have hs_spec : s = ∑ μ ∈ S, μ • P μ :=
        PaperLib.Module.End.semisimplePart_eq_sum_smul_spectralProj f hf
      rw [hs_spec, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [map_smul, Complex.exp_log (hμ_ne_zero μ hμ)]
    · intro μ _
      rw [← map_mul, PaperLib.Module.End.spectralProj_mul_self]
    · intro μ _ ν _ hne
      rw [← map_mul, PaperLib.Module.End.spectralProj_mul_spectralProj_of_ne f hf hne, map_zero]
    · rw [← map_sum, PaperLib.Module.End.sum_spectralProj, map_one]
  let U : Matrix ι ι ℂ := LinearMap.toMatrixAlgEquiv' (1 + N)
  have hU_sub : U - 1 = LinearMap.toMatrixAlgEquiv' N := by
    simp [U]
  have hU_nil : (U - 1) ^ m = 0 := by
    rw [hU_sub, ← map_pow, hm, map_zero]
  have hU_isNil : IsNilpotent (U - 1) := ⟨m, hU_nil⟩
  have hcomm_LsN : Commute Ls N :=
    Commute.sum_left _ _ _ fun μ _ ↦
      (PaperLib.Module.End.commute_spectralProj_of_commute hf hcomm_fN μ).smul_left _
  have hcomm_Bs_Usub : Commute Bs (U - 1) := by
    rw [hU_sub]
    exact hcomm_LsN.map LinearMap.toMatrixAlgEquiv'
  have hcomm_Bs_log : Commute Bs (IsNilpotent.log U) := by
    rw [IsNilpotent.log_eq_sum hU_nil]
    exact Commute.sum_right _ _ _ fun k _ ↦ (hcomm_Bs_Usub.pow_right k).smul_right _
  refine ⟨Bs + IsNilpotent.log U, ?_⟩
  rw [Matrix.exp_add_of_commute Bs (IsNilpotent.log U) hcomm_Bs_log, hexp_Bs,
    IsNilpotent.normedSpace_exp_eq_exp (IsNilpotent.isNilpotent_log hU_isNil),
    IsNilpotent.exp_log hU_isNil, ← map_mul, hf_mul]
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' A

end ExpSurjective

end Matrix

/-! ### 2. Complex rescaling automorphisms -/

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-- The complex rescaling $\mathbb{C}$-algebra automorphism of $\mathcal{M}(\mathbb{C})$ defined by
pulling back along the dilation $z \mapsto c z$ ($c \neq 0$). -/
@[expose] def scaleAlgEquiv {c : ℂ} (hc : c ≠ 0) :
    MeromorphicFunction ℂ ≃ₐ[ℂ] MeromorphicFunction ℂ :=
  comapAlgEquiv
    (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 c hc)).toDiffeomorph

/-- Definitional presentation of `scaleAlgEquiv` via `comapAlgEquiv` and
`ContinuousLinearEquiv.smulLeft`. -/
theorem scaleAlgEquiv_def {c : ℂ} (hc : c ≠ 0) :
    scaleAlgEquiv hc =
      comapAlgEquiv
        (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 c hc)).toDiffeomorph :=
  rfl

/-- Pointwise evaluation of `scaleAlgEquiv hc f` at $z \in \mathbb{C}$ equals $f(c z)$. -/
@[simp, grind =]
theorem scaleAlgEquiv_apply_apply {c : ℂ} (hc : c ≠ 0) (f : MeromorphicFunction ℂ) (z : ℂ) :
    scaleAlgEquiv hc f z = f (c * z) := by
  rw [scaleAlgEquiv_def, comapAlgEquiv_apply]
  simp

/-- The inverse of `scaleAlgEquiv hc` is `scaleAlgEquiv (inv_ne_zero hc)`:
$R_c^{-1} = R_{c^{-1}}$. -/
theorem scaleAlgEquiv_symm {c : ℂ} (hc : c ≠ 0) :
    (scaleAlgEquiv hc).symm = scaleAlgEquiv (inv_ne_zero hc) := by
  ext f z
  have h := congrFun (congrArg DFunLike.coe ((scaleAlgEquiv hc).apply_symm_apply f)) (c⁻¹ * z)
  rw [scaleAlgEquiv_apply_apply, mul_inv_cancel_left₀ hc] at h
  rw [scaleAlgEquiv_apply_apply, h]

/-- Pointwise evaluation of `(scaleAlgEquiv hc).symm f` at $z \in \mathbb{C}$ equals
$f(c^{-1} z)$. -/
@[simp, grind =]
theorem scaleAlgEquiv_symm_apply_apply {c : ℂ} (hc : c ≠ 0) (f : MeromorphicFunction ℂ) (z : ℂ) :
    (scaleAlgEquiv hc).symm f z = f (c⁻¹ * z) := by
  rw [scaleAlgEquiv_symm hc, scaleAlgEquiv_apply_apply]

/-- Scaling by $1 \in \mathbb{C}$ acts as the identity automorphism on $\mathcal{M}(\mathbb{C})$. -/
@[simp]
theorem scaleAlgEquiv_one :
    scaleAlgEquiv (one_ne_zero : (1 : ℂ) ≠ 0) = AlgEquiv.refl := by
  ext f z
  simp

/-- Action of `scaleAlgEquiv hc` on the global coordinate $z_{\mathcal{M}}$:
$R_c(z_{\mathcal{M}}) = c \cdot z_{\mathcal{M}}$. -/
@[simp, grind =]
theorem scaleAlgEquiv_planeCoordinate {c : ℂ} (hc : c ≠ 0) :
    scaleAlgEquiv hc planeCoordinate =
      algebraMap ℂ (MeromorphicFunction ℂ) c * planeCoordinate := by
  ext z
  rw [scaleAlgEquiv_apply_apply, planeCoordinate_apply,
    mul_apply_of_eq_coe (congrFun (coe_algebraMap c) z) (planeCoordinate_apply z)]

/-- Rescaling by $c \neq 0$ intertwines the $c$-step shift $T_c$ with the unit shift $T_1$:
$(S_c \circ T_c)(f) = (T_1 \circ S_c)(f)$. -/
theorem scaleAlgEquiv_shiftAlgEquiv {c : ℂ} (hc : c ≠ 0) (f : MeromorphicFunction ℂ) :
    scaleAlgEquiv hc (shiftAlgEquiv c f) = shiftAlgEquiv 1 (scaleAlgEquiv hc f) := by
  ext z
  simp [mul_add]

/-- Composition intertwining law between `scaleAlgEquiv hc` and `shiftAlgEquiv`:
`scaleAlgEquiv hc ∘ shiftAlgEquiv c = shiftAlgEquiv 1 ∘ scaleAlgEquiv hc` as $\mathbb{C}$-algebra
homomorphisms. -/
theorem scaleAlgEquiv_comp_shiftAlgEquiv {c : ℂ} (hc : c ≠ 0) :
    (scaleAlgEquiv hc : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).comp
        (shiftAlgEquiv c : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ) =
      (shiftAlgEquiv 1 : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ).comp
        (scaleAlgEquiv hc : MeromorphicFunction ℂ →ₐ[ℂ] MeromorphicFunction ℂ) :=
  AlgHom.ext fun f ↦ scaleAlgEquiv_shiftAlgEquiv hc f

/-! ### 3. Scalar and matrix exponential meromorphic elements -/

private lemma meromorphicAt_expConstAux (c z : ℂ) :
    TauCeti.RiemannSurface.MeromorphicAt (fun u : ℂ ↦ Complex.exp (c * u)) z := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_id]
  exact ((analyticAt_const.mul analyticAt_id).cexp).meromorphicAt

/-- The entire scalar exponential meromorphic element $z \mapsto \exp(c z)$ in
$\mathcal{M}(\mathbb{C})$. -/
def expConst (c : ℂ) : MeromorphicFunction ℂ :=
  ofMeromorphic (meromorphicAt_expConstAux c)

/-- Underlying sphere-valued map characterization of `expConst`. -/
theorem expConst_def (c : ℂ) :
    ⇑(expConst c) = TauCeti.RiemannSurface.sphereMap (fun z : ℂ ↦ Complex.exp (c * z)) := by
  rw [expConst, coe_ofMeromorphic]

/-- Pointwise evaluation of `expConst c` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem expConst_apply (c z : ℂ) : expConst c z = (Complex.exp (c * z) : OnePoint ℂ) := by
  rw [expConst]
  refine ofMeromorphic_apply_of_continuousAt (meromorphicAt_expConstAux c) ?_
  fun_prop

/-- Finite part of `expConst c` at $z \in \mathbb{C}$. -/
@[simp]
theorem finitePart_expConst (c z : ℂ) : (expConst c).finitePart z = Complex.exp (c * z) :=
  finitePart_of_eq_coe (expConst_apply c z)

/-- At $c = 0$, `expConst 0` is the constant unit function $1 \in \mathcal{M}(\mathbb{C})$. -/
@[simp, grind =]
theorem expConst_zero : expConst 0 = 1 := by
  ext z
  simp

/-- Additive-to-multiplicative law for `expConst`:
$\exp((c_1 + c_2) z) = \exp(c_1 z)\exp(c_2 z)$. -/
theorem expConst_add (c₁ c₂ : ℂ) : expConst (c₁ + c₂) = expConst c₁ * expConst c₂ := by
  ext z
  rw [expConst_apply, mul_apply_of_eq_coe (expConst_apply c₁ z) (expConst_apply c₂ z), add_mul,
    Complex.exp_add]

/-- Every scalar exponential element `expConst c` is a unit in $\mathcal{M}(\mathbb{C})$. -/
theorem isUnit_expConst (c : ℂ) : IsUnit (expConst c) :=
  ⟨⟨expConst c, expConst (-c),
    by rw [← expConst_add, add_neg_cancel, expConst_zero],
    by rw [← expConst_add, neg_add_cancel, expConst_zero]⟩, rfl⟩

/-- Every scalar exponential element `expConst c` is nonzero in $\mathcal{M}(\mathbb{C})$. -/
@[simp]
theorem expConst_ne_zero (c : ℂ) : expConst c ≠ 0 :=
  (isUnit_expConst c).ne_zero

/-- Shift functional equation for `expConst`:
$T_a(\exp(c z)) = \exp(c a) \cdot \exp(c z)$ in $\mathcal{M}(\mathbb{C})$. -/
@[simp, grind =]
theorem shiftAlgEquiv_expConst (a c : ℂ) :
    shiftAlgEquiv a (expConst c) =
      algebraMap ℂ (MeromorphicFunction ℂ) (Complex.exp (c * a)) * expConst c := by
  ext z
  rw [shiftAlgEquiv_apply_apply, expConst_apply,
    mul_apply_of_eq_coe (congrFun (coe_algebraMap (Complex.exp (c * a))) z) (expConst_apply c z),
    mul_add, Complex.exp_add, mul_comm (Complex.exp (c * a))]

/-- Unit-shift functional equation for `expConst`:
$T_1(\exp(c z)) = \exp(c) \cdot \exp(c z)$ in $\mathcal{M}(\mathbb{C})$. -/
theorem shiftAlgEquiv_one_expConst (c : ℂ) :
    shiftAlgEquiv 1 (expConst c) =
      algebraMap ℂ (MeromorphicFunction ℂ) (Complex.exp c) * expConst c := by
  rw [shiftAlgEquiv_expConst, mul_one]

section ExpMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma differentiable_exp_smul_entry (B : Matrix ι ι ℂ) (i j : ι) :
    Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp (z • B) i j) := by
  let proj : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }
  exact proj.differentiable.comp (differentiable_exp_smul_const ℂ B)

/-- Each entry $z \mapsto (\exp(z B))_{i, j}$ of a complex matrix exponential is meromorphic at
every point of $\mathbb{C}$. -/
theorem meromorphicAt_expMatrix (B : Matrix ι ι ℂ) (i j : ι) (z : ℂ) :
    TauCeti.RiemannSurface.MeromorphicAt (fun u : ℂ ↦ NormedSpace.exp (u • B) i j) z := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_id]
  exact ((differentiable_exp_smul_entry B i j).analyticAt z).meromorphicAt

/-- The entire matrix exponential $Y_B(z) = \exp(z B) \in M_\iota(\mathcal{M}(\mathbb{C}))$
associated to a constant complex matrix $B \in M_\iota(\mathbb{C})$. -/
def expMatrix (B : Matrix ι ι ℂ) : Matrix ι ι (MeromorphicFunction ℂ) :=
  Matrix.of fun i j ↦ ofMeromorphic (meromorphicAt_expMatrix B i j)

/-- Matrix-level definitional presentation of `expMatrix`. -/
theorem expMatrix_def (B : Matrix ι ι ℂ) :
    expMatrix B = Matrix.of fun i j ↦ ofMeromorphic (meromorphicAt_expMatrix B i j) := by
  rw [expMatrix]

/-- Entrywise sphere-map characterization of `expMatrix B i j`. -/
theorem expMatrix_apply (B : Matrix ι ι ℂ) (i j : ι) :
    ⇑(expMatrix B i j) =
      TauCeti.RiemannSurface.sphereMap (fun z : ℂ ↦ NormedSpace.exp (z • B) i j) := by
  rw [expMatrix_def, Matrix.of_apply, coe_ofMeromorphic]

/-- Pointwise evaluation of entry $(i, j)$ of `expMatrix B` at $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem expMatrix_apply_apply (B : Matrix ι ι ℂ) (i j : ι) (z : ℂ) :
    expMatrix B i j z = (NormedSpace.exp (z • B) i j : OnePoint ℂ) := by
  rw [expMatrix_def, Matrix.of_apply]
  exact ofMeromorphic_apply_of_continuousAt (meromorphicAt_expMatrix B i j)
    (differentiable_exp_smul_entry B i j).continuous.continuousAt

/-- Finite part of entry $(i, j)$ of `expMatrix B` at $z \in \mathbb{C}$. -/
@[simp]
theorem finitePart_expMatrix (B : Matrix ι ι ℂ) (i j : ι) (z : ℂ) :
    (expMatrix B i j).finitePart z = NormedSpace.exp (z • B) i j :=
  finitePart_of_eq_coe (expMatrix_apply_apply B i j z)

/-- At $B = 0$, `expMatrix 0` is the identity matrix $1 \in M_\iota(\mathcal{M}(\mathbb{C}))$. -/
@[simp, grind =]
theorem expMatrix_zero : expMatrix (0 : Matrix ι ι ℂ) = 1 := by
  ext i j z
  rw [expMatrix_apply_apply, smul_zero, NormedSpace.exp_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- For commuting complex matrices $B_1, B_2 \in M_\iota(\mathbb{C})$,
$\exp(z(B_1 + B_2)) = \exp(z B_1) \exp(z B_2)$ in $M_\iota(\mathcal{M}(\mathbb{C}))$. -/
theorem expMatrix_add_of_commute {B₁ B₂ : Matrix ι ι ℂ} (hcomm : Commute B₁ B₂) :
    expMatrix (B₁ + B₂) = expMatrix B₁ * expMatrix B₂ := by
  ext i j z
  rw [expMatrix_apply_apply, Matrix.mul_apply,
    sum_apply_of_eq_coe fun k _ ↦ mul_apply_of_eq_coe
      (expMatrix_apply_apply B₁ i k z) (expMatrix_apply_apply B₂ k j z),
    smul_add, Matrix.exp_add_of_commute (z • B₁) (z • B₂) ((hcomm.smul_left z).smul_right z),
    Matrix.mul_apply]

/-- Every matrix exponential `expMatrix B` is invertible in $M_\iota(\mathcal{M}(\mathbb{C}))$,
with inverse `expMatrix (-B)`. -/
theorem isUnit_expMatrix (B : Matrix ι ι ℂ) : IsUnit (expMatrix B) :=
  ⟨⟨expMatrix B, expMatrix (-B),
    by rw [← expMatrix_add_of_commute (Commute.refl B).neg_right, add_neg_cancel, expMatrix_zero],
    by rw [← expMatrix_add_of_commute (Commute.refl B).neg_left, neg_add_cancel, expMatrix_zero]⟩,
    rfl⟩

/-- Entrywise `Matrix.map` shift law for `expMatrix`:
$T_a(\exp(z B)) = \exp(a B) \cdot \exp(z B)$ in $M_\iota(\mathcal{M}(\mathbb{C}))$. -/
@[simp, grind =]
theorem map_shiftAlgEquiv_expMatrix (a : ℂ) (B : Matrix ι ι ℂ) :
    (expMatrix B).map (shiftAlgEquiv a) =
      (NormedSpace.exp (a • B)).map (algebraMap ℂ (MeromorphicFunction ℂ)) * expMatrix B := by
  ext i j z
  rw [Matrix.map_apply, shiftAlgEquiv_apply_apply, expMatrix_apply_apply, Matrix.mul_apply,
    sum_apply_of_eq_coe fun k _ ↦ mul_apply_of_eq_coe
      (by rw [Matrix.map_apply]; exact congrFun (coe_algebraMap _) z)
      (expMatrix_apply_apply B k j z),
    add_comm z a, add_smul,
    Matrix.exp_add_of_commute (a • B) (z • B) (((Commute.refl B).smul_left a).smul_right z),
    Matrix.mul_apply]

/-- `RingHom.mapMatrix` shift law for `expMatrix`:
$T_a(\exp(z B)) = \exp(a B) \cdot \exp(z B)$ in $M_\iota(\mathcal{M}(\mathbb{C}))$. -/
@[grind =]
theorem shiftAlgEquiv_expMatrix (a : ℂ) (B : Matrix ι ι ℂ) :
    (shiftAlgEquiv a : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix (expMatrix B) =
      (NormedSpace.exp (a • B)).map (algebraMap ℂ (MeromorphicFunction ℂ)) * expMatrix B :=
  map_shiftAlgEquiv_expMatrix a B

/-- Unit-shift functional equation for `expMatrix`:
$T_1(\exp(z B)) = \exp(B) \cdot \exp(z B)$ in $M_\iota(\mathcal{M}(\mathbb{C}))$. -/
theorem shiftAlgEquiv_one_expMatrix (B : Matrix ι ι ℂ) :
    (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix (expMatrix B) =
      (NormedSpace.exp B).map (algebraMap ℂ (MeromorphicFunction ℂ)) * expMatrix B := by
  rw [shiftAlgEquiv_expMatrix, one_smul]

/-- Entrywise `Matrix.map` rescaling law for `expMatrix`:
$R_c(\exp(z B)) = \exp(z (c B))$ for every $c \in \mathbb{C} \setminus \{0\}$. -/
@[simp, grind =]
theorem map_scaleAlgEquiv_expMatrix {c : ℂ} (hc : c ≠ 0) (B : Matrix ι ι ℂ) :
    (expMatrix B).map (scaleAlgEquiv hc) = expMatrix (c • B) := by
  ext i j z
  rw [Matrix.map_apply, scaleAlgEquiv_apply_apply, expMatrix_apply_apply, expMatrix_apply_apply,
    smul_smul, mul_comm c z]

/-- `RingHom.mapMatrix` rescaling law for `expMatrix`:
$R_c(\exp(z B)) = \exp(z (c B))$ for every $c \in \mathbb{C} \setminus \{0\}$. -/
@[grind =]
theorem scaleAlgEquiv_expMatrix {c : ℂ} (hc : c ≠ 0) (B : Matrix ι ι ℂ) :
    (scaleAlgEquiv hc : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix (expMatrix B) =
      expMatrix (c • B) :=
  map_scaleAlgEquiv_expMatrix hc B

/-- Jacobi's determinant–trace identity for meromorphic matrix exponentials:
$\det(\exp(z B)) = \exp(\mathrm{tr}(B)\, z)$ in $\mathcal{M}(\mathbb{C})$. -/
theorem det_expMatrix (B : Matrix ι ι ℂ) : (expMatrix B).det = expConst B.trace := by
  ext z
  rw [Matrix.det_apply',
    sum_apply_of_eq_coe fun σ _ ↦ mul_apply_of_eq_coe
      (by simpa [map_intCast] using congrFun (coe_algebraMap ((Equiv.Perm.sign σ : ℤ) : ℂ)) z)
      (prod_apply_of_eq_coe fun i _ ↦ expMatrix_apply_apply B (σ i) i z),
    ← Matrix.det_apply', Matrix.det_exp, ← Complex.exp_eq_exp_ℂ, Matrix.trace_smul, smul_eq_mul,
    mul_comm, expConst_apply]

/-- The determinant of `expMatrix B` is nonzero in $\mathcal{M}(\mathbb{C})$. -/
theorem det_expMatrix_ne_zero (B : Matrix ι ι ℂ) : (expMatrix B).det ≠ 0 := by
  rw [det_expMatrix]
  exact expConst_ne_zero B.trace

/-- Unconditional constant-matrix difference solution theorem: for every nonzero step
$c \in \mathbb{C} \setminus \{0\}$ and every invertible matrix
$A \in \mathrm{GL}_\iota(\mathbb{C})$, there exists $B \in M_\iota(\mathbb{C})$ such that
$Y(z) = \exp(z B)$ satisfies $T_c Y = A \cdot Y$ in $M_\iota(\mathcal{M}(\mathbb{C}))$. -/
theorem exists_expMatrix_shiftAlgEquiv_eq {c : ℂ} (hc : c ≠ 0) {A : Matrix ι ι ℂ}
    (hA : IsUnit A) :
    ∃ B : Matrix ι ι ℂ,
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix (expMatrix B) =
        A.map (algebraMap ℂ (MeromorphicFunction ℂ)) * expMatrix B := by
  obtain ⟨B₀, hB₀⟩ := Matrix.exists_exp_eq_of_isUnit_complex hA
  refine ⟨c⁻¹ • B₀, ?_⟩
  rw [shiftAlgEquiv_expMatrix, smul_smul, mul_inv_cancel₀ hc, one_smul, hB₀]

end ExpMatrix

/-! ### 4. Shifted Euler Gamma products and unconditional rational rank-1 solutions -/

/-- The shifted Euler Gamma element $\Gamma(z - \zeta) = T_{-\zeta} \Gamma_{\mathcal{M}}$ in
$\mathcal{M}(\mathbb{C})$. -/
@[expose] def gammaShift (ζ : ℂ) : MeromorphicFunction ℂ :=
  shiftAlgEquiv (-ζ) gamma

/-- Definitional presentation of `gammaShift` via `shiftAlgEquiv` and `gamma`. -/
theorem gammaShift_def (ζ : ℂ) : gammaShift ζ = shiftAlgEquiv (-ζ) gamma :=
  rfl

/-- At $\zeta = 0$, `gammaShift 0` coincides with `gamma`. -/
@[simp, grind =]
theorem gammaShift_zero : gammaShift 0 = gamma := by
  rw [gammaShift_def, neg_zero, shiftAlgEquiv_zero]; rfl

/-- Every shifted Gamma element `gammaShift ζ` is nonzero in $\mathcal{M}(\mathbb{C})$. -/
@[simp]
theorem gammaShift_ne_zero (ζ : ℂ) : gammaShift ζ ≠ 0 := by
  rw [gammaShift_def]
  exact (shiftAlgEquiv (-ζ)).map_ne_zero_iff.mpr gamma_ne_zero

/-- Every shifted Gamma element `gammaShift ζ` is a unit in $\mathcal{M}(\mathbb{C})$. -/
theorem isUnit_gammaShift (ζ : ℂ) : IsUnit (gammaShift ζ) :=
  isUnit_iff_ne_zero.mpr (gammaShift_ne_zero ζ)

/-- Unit-shift functional equation for `gammaShift`:
$T_1(\Gamma(z - \zeta)) = (z_{\mathcal{M}} - \zeta)\, \Gamma(z - \zeta)$. -/
@[simp, grind =]
theorem shiftAlgEquiv_one_gammaShift (ζ : ℂ) :
    shiftAlgEquiv 1 (gammaShift ζ) =
      (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ) * gammaShift ζ := by
  rw [gammaShift_def, shiftAlgEquiv_add_apply, add_comm 1 (-ζ), ← shiftAlgEquiv_add_apply,
    shiftAlgEquiv_one_gamma, map_mul, shiftAlgEquiv_planeCoordinate, map_neg, ← sub_eq_add_neg]

/-- Iterated ascending Pochhammer shift identity for `gammaShift`:
$T_1^n(\Gamma(z - \zeta)) = (z_{\mathcal{M}} - \zeta)_n \, \Gamma(z - \zeta)$. -/
theorem shiftAlgEquiv_one_iterate_gammaShift (ζ : ℂ) (n : ℕ) :
    ((shiftAlgEquiv 1)^[n]) (gammaShift ζ) =
      Polynomial.aeval (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ)
          (ascPochhammer ℂ n) * gammaShift ζ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, shiftAlgEquiv_one_gammaShift,
      ascPochhammer_succ_left, map_mul, Polynomial.aeval_X, Polynomial.aeval_comp]
    have hshift :
        shiftAlgEquiv 1
            (Polynomial.aeval (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ)
              (ascPochhammer ℂ n)) =
          Polynomial.aeval
            (Polynomial.aeval (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ)
              (Polynomial.X + 1 : ℂ[X]))
            (ascPochhammer ℂ n) := by
      rw [← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply]
      congr 1
      simp only [AlgEquiv.coe_toAlgHom, map_sub, shiftAlgEquiv_planeCoordinate, AlgEquiv.commutes,
        map_add, Polynomial.aeval_X, map_one, add_sub_right_comm]
    rw [hshift]
    ring

/-- Finite product $\prod_{i \in s} \Gamma(z - \zeta_i) \in \mathcal{M}(\mathbb{C})$ of shifted
Euler Gamma elements. -/
def gammaShiftProd {ι : Type*} (s : Finset ι) (ζ : ι → ℂ) : MeromorphicFunction ℂ :=
  ∏ i ∈ s, gammaShift (ζ i)

/-- Definitional product expansion of `gammaShiftProd`. -/
theorem gammaShiftProd_def {ι : Type*} (s : Finset ι) (ζ : ι → ℂ) :
    gammaShiftProd s ζ = ∏ i ∈ s, gammaShift (ζ i) := by
  rw [gammaShiftProd]

/-- Over the empty finite set, `gammaShiftProd` equals $1$. -/
@[simp, grind =]
theorem gammaShiftProd_empty {ι : Type*} (ζ : ι → ℂ) :
    gammaShiftProd (∅ : Finset ι) ζ = 1 := by
  rw [gammaShiftProd_def, Finset.prod_empty]

/-- Over a singleton finite set $\{i\}$, `gammaShiftProd` reduces to `gammaShift (ζ i)`. -/
@[simp, grind =]
theorem gammaShiftProd_singleton {ι : Type*} (i : ι) (ζ : ι → ℂ) :
    gammaShiftProd ({i} : Finset ι) ζ = gammaShift (ζ i) := by
  rw [gammaShiftProd_def, Finset.prod_singleton]

/-- Every finite product of shifted Gamma elements is nonzero in $\mathcal{M}(\mathbb{C})$. -/
theorem gammaShiftProd_ne_zero {ι : Type*} (s : Finset ι) (ζ : ι → ℂ) :
    gammaShiftProd s ζ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ gammaShift_ne_zero (ζ i)

/-- Every finite product of shifted Gamma elements is a unit in $\mathcal{M}(\mathbb{C})$. -/
theorem isUnit_gammaShiftProd {ι : Type*} (s : Finset ι) (ζ : ι → ℂ) :
    IsUnit (gammaShiftProd s ζ) :=
  isUnit_iff_ne_zero.mpr (gammaShiftProd_ne_zero s ζ)

/-- Unit-shift functional identity for `gammaShiftProd`:
$T_1\bigl(\prod_{i \in s} \Gamma(z - \zeta_i)\bigr) =
\bigl(\prod_{i \in s} (z_{\mathcal{M}} - \zeta_i)\bigr) \prod_{i \in s} \Gamma(z - \zeta_i)$. -/
@[simp, grind =]
theorem shiftAlgEquiv_one_gammaShiftProd {ι : Type*} (s : Finset ι) (ζ : ι → ℂ) :
    shiftAlgEquiv 1 (gammaShiftProd s ζ) =
      (∏ i ∈ s, (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) (ζ i))) *
        gammaShiftProd s ζ := by
  rw [gammaShiftProd_def, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ shiftAlgEquiv_one_gammaShift (ζ i)

/-- Iterated ascending Pochhammer shift identity for `gammaShiftProd`:
$T_1^n\bigl(\prod_{i \in s} \Gamma(z - \zeta_i)\bigr) =
\bigl(\prod_{i \in s} (z_{\mathcal{M}} - \zeta_i)_n\bigr) \prod_{i \in s} \Gamma(z - \zeta_i)$. -/
theorem shiftAlgEquiv_one_iterate_gammaShiftProd {ι : Type*} (s : Finset ι) (ζ : ι → ℂ) (n : ℕ) :
    ((shiftAlgEquiv 1)^[n]) (gammaShiftProd s ζ) =
      (∏ i ∈ s,
        Polynomial.aeval (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) (ζ i))
          (ascPochhammer ℂ n)) * gammaShiftProd s ζ := by
  rw [shiftAlgEquiv_iterate_apply, gammaShiftProd_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← shiftAlgEquiv_iterate_apply, shiftAlgEquiv_one_iterate_gammaShift]

private lemma multiset_gammaShift_prod_ne_zero_and_shift (M : Multiset ℂ) :
    (M.map gammaShift).prod ≠ 0 ∧
      shiftAlgEquiv 1 (M.map gammaShift).prod =
        (M.map fun ζ : ℂ ↦ planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ).prod *
          (M.map gammaShift).prod ∧
      Polynomial.aeval planeCoordinate
          (M.map fun ζ : ℂ ↦ Polynomial.X - Polynomial.C ζ).prod =
        (M.map fun ζ : ℂ ↦ planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases ih with ⟨hne, hsh, haev⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_ne_zero (gammaShift_ne_zero a) hne
    · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        map_mul, shiftAlgEquiv_one_gammaShift, hsh]
      ring
    · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        map_mul, haev, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]

/-- Unconditional rank-one polynomial difference theorem: for every nonzero complex polynomial
$P \in \mathbb{C}[X] \setminus \{0\}$, there exists a unit $u \in \mathcal{M}(\mathbb{C})^\times$
solving $T_1 u = P(z_{\mathcal{M}})\, u$. -/
theorem exists_unit_shiftAlgEquiv_one_eq_aeval_mul {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ u : (MeromorphicFunction ℂ)ˣ,
      shiftAlgEquiv 1 u.val = Polynomial.aeval planeCoordinate P * u.val := by
  have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hsplit : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun ζ : ℂ ↦ Polynomial.X - Polynomial.C ζ).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  rcases multiset_gammaShift_prod_ne_zero_and_shift P.roots with ⟨hprod_ne, hprod_sh, haev_prod⟩
  let ec : MeromorphicFunction ℂ := expConst (Complex.log P.leadingCoeff)
  let y : MeromorphicFunction ℂ := ec * (P.roots.map gammaShift).prod
  have hy_ne : y ≠ 0 := mul_ne_zero (expConst_ne_zero _) hprod_ne
  refine ⟨Units.mk0 y hy_ne, ?_⟩
  have hec_sh : shiftAlgEquiv 1 ec =
      algebraMap ℂ (MeromorphicFunction ℂ) P.leadingCoeff * ec := by
    dsimp only [ec]
    rw [shiftAlgEquiv_one_expConst, Complex.exp_log hc]
  have haev_P : Polynomial.aeval planeCoordinate P =
      algebraMap ℂ (MeromorphicFunction ℂ) P.leadingCoeff *
        (P.roots.map fun ζ : ℂ ↦
          planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) ζ).prod := by
    conv_lhs => rw [hsplit]
    rw [map_mul, Polynomial.aeval_C, haev_prod]
  change shiftAlgEquiv 1 y = Polynomial.aeval planeCoordinate P * y
  dsimp only [y]
  rw [map_mul, hec_sh, hprod_sh, haev_P]
  ring

/-- Unconditional rank-one rational difference theorem (polynomial quotient form): for any nonzero
complex polynomials $P, Q \in \mathbb{C}[X] \setminus \{0\}$, there exists a unit
$u \in \mathcal{M}(\mathbb{C})^\times$ solving
$T_1 u = \bigl(P(z_{\mathcal{M}}) / Q(z_{\mathcal{M}})\bigr)\, u$. -/
theorem exists_unit_shiftAlgEquiv_one_eq_rat_mul {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ u : (MeromorphicFunction ℂ)ˣ,
      shiftAlgEquiv 1 u.val =
        (Polynomial.aeval planeCoordinate P / Polynomial.aeval planeCoordinate Q) * u.val := by
  obtain ⟨uP, huP⟩ := exists_unit_shiftAlgEquiv_one_eq_aeval_mul hP
  obtain ⟨uQ, huQ⟩ := exists_unit_shiftAlgEquiv_one_eq_aeval_mul hQ
  refine ⟨uP * uQ⁻¹, ?_⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, huP, huQ, mul_inv,
    div_eq_mul_inv]
  ring

/-- Unconditional rank-one rational difference theorem (`RatFunc` form): for every nonzero rational
function $R \in \mathbb{C}(X) \setminus \{0\}$, there exists a unit
$u \in \mathcal{M}(\mathbb{C})^\times$ solving $T_1 u = \iota(R)\, u$. -/
theorem exists_unit_shiftAlgEquiv_one_eq_ofPlaneRatFunc_mul {R : RatFunc ℂ} (hR : R ≠ 0) :
    ∃ u : (MeromorphicFunction ℂ)ˣ,
      shiftAlgEquiv 1 u.val = ofPlaneRatFunc R * u.val := by
  induction R using RatFunc.induction_on with | f P Q hQ =>
  have hP : P ≠ 0 := fun h ↦ hR (by simp [h])
  rw [map_div₀, ofPlaneRatFunc_algebraMap, ofPlaneRatFunc_algebraMap]
  exact exists_unit_shiftAlgEquiv_one_eq_rat_mul hP hQ

private lemma scaleAlgEquiv_aeval_planeCoordinate {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    scaleAlgEquiv hc (Polynomial.aeval planeCoordinate P) =
      Polynomial.aeval planeCoordinate (P.comp (Polynomial.C c * Polynomial.X)) := by
  rw [← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp,
    map_mul, Polynomial.aeval_C, Polynomial.aeval_X, AlgEquiv.coe_toAlgHom,
    scaleAlgEquiv_planeCoordinate hc]

private lemma comp_C_mul_X_ne_zero {c : ℂ} (hc : c ≠ 0) {P : ℂ[X]} (hP : P ≠ 0) :
    P.comp (Polynomial.C c * Polynomial.X) ≠ 0 := by
  intro h0
  apply hP
  have hinv :
      (P.comp (Polynomial.C c * Polynomial.X)).comp (Polynomial.C c⁻¹ * Polynomial.X) = P := by
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, Polynomial.comp_X]
  rw [h0, Polynomial.zero_comp] at hinv
  exact hinv.symm

/-- Unconditional arbitrary-step rank-one polynomial difference theorem: for every nonzero step
$c \in \mathbb{C} \setminus \{0\}$ and nonzero polynomial $P \in \mathbb{C}[X] \setminus \{0\}$,
there exists a unit $u \in \mathcal{M}(\mathbb{C})^\times$ solving
$T_c u = P(z_{\mathcal{M}})\, u$. -/
theorem exists_unit_shiftAlgEquiv_eq_aeval_mul {c : ℂ} (hc : c ≠ 0) {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ u : (MeromorphicFunction ℂ)ˣ,
      shiftAlgEquiv c u.val = Polynomial.aeval planeCoordinate P * u.val := by
  obtain ⟨v, hv⟩ := exists_unit_shiftAlgEquiv_one_eq_aeval_mul (comp_C_mul_X_ne_zero hc hP)
  refine ⟨Units.mk0 ((scaleAlgEquiv hc).symm v.val)
    ((scaleAlgEquiv hc).symm.map_ne_zero_iff.mpr v.ne_zero), (scaleAlgEquiv hc).injective ?_⟩
  change scaleAlgEquiv hc (shiftAlgEquiv c ((scaleAlgEquiv hc).symm v.val)) =
    scaleAlgEquiv hc (Polynomial.aeval planeCoordinate P * (scaleAlgEquiv hc).symm v.val)
  rw [scaleAlgEquiv_shiftAlgEquiv hc, map_mul, AlgEquiv.apply_symm_apply,
    scaleAlgEquiv_aeval_planeCoordinate hc, hv]

/-- Unconditional arbitrary-step rank-one rational difference theorem (polynomial quotient form):
for every nonzero step $c \in \mathbb{C} \setminus \{0\}$ and nonzero polynomials
$P, Q \in \mathbb{C}[X] \setminus \{0\}$, there exists a unit
$u \in \mathcal{M}(\mathbb{C})^\times$ solving
$T_c u = \bigl(P(z_{\mathcal{M}}) / Q(z_{\mathcal{M}})\bigr)\, u$. -/
theorem exists_unit_shiftAlgEquiv_eq_rat_mul {c : ℂ} (hc : c ≠ 0) {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ u : (MeromorphicFunction ℂ)ˣ,
      shiftAlgEquiv c u.val =
        (Polynomial.aeval planeCoordinate P / Polynomial.aeval planeCoordinate Q) * u.val := by
  obtain ⟨uP, huP⟩ := exists_unit_shiftAlgEquiv_eq_aeval_mul hc hP
  obtain ⟨uQ, huQ⟩ := exists_unit_shiftAlgEquiv_eq_aeval_mul hc hQ
  refine ⟨uP * uQ⁻¹, ?_⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, huP, huQ, mul_inv,
    div_eq_mul_inv]
  ring

/-- Unconditional arbitrary-step rank-one rational difference theorem (`RatFunc` form): for every
nonzero step $c \in \mathbb{C} \setminus \{0\}$ and nonzero rational function
$R \in \mathbb{C}(X) \setminus \{0\}$, there exists a unit $u \in \mathcal{M}(\mathbb{C})^\times$
solving $T_c u = \iota(R)\, u$. -/
theorem exists_unit_shiftAlgEquiv_eq_ofPlaneRatFunc_mul {c : ℂ} (hc : c ≠ 0) {R : RatFunc ℂ}
    (hR : R ≠ 0) :
    ∃ u : (MeromorphicFunction ℂ)ˣ,
      shiftAlgEquiv c u.val = ofPlaneRatFunc R * u.val := by
  induction R using RatFunc.induction_on with | f P Q hQ =>
  have hP : P ≠ 0 := fun h ↦ hR (by simp [h])
  rw [map_div₀, ofPlaneRatFunc_algebraMap, ofPlaneRatFunc_algebraMap]
  exact exists_unit_shiftAlgEquiv_eq_rat_mul hc hP hQ

end TauCeti.RiemannSurface.MeromorphicFunction
