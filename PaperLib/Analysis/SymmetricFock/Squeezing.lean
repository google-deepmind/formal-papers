/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fock Number Basis, Hermite–Fock Correspondence, Position Dilation, and Phase Rotation

Constructs the canonical Fock number basis `SymmetricFock.fockNumberBasis` on `SymFock ℂ`,
the unitary Hermite–Fock equivalence `SymmetricFock.hermiteFockEquiv`, the position dilation
unitary `SymmetricFock.fockDilate`, and the phase rotation unitary `SymmetricFock.phaseOp`.

Establishes domain preservation on $\mathcal{D}(N^{1/2})$ and $\mathcal{D}(N)$ for both
`phaseOp` and `fockDilate`, the Bogoliubov transformations for $a$ and $a^\dagger$ under phase
rotation and position dilation, and the number-operator factorization $a^\dagger a = N$ together
with quadratic $N$-domain bounds for $a^2$ and $(a^\dagger)^2$.

## Main declarations

* `SymmetricFock.fockNumberVec`, `SymmetricFock.fockNumberBasis`,
  `SymmetricFock.hasSum_fockNumberVec`, `SymmetricFock.tsum_norm_sq_inner_fockNumberVec`,
  `SymmetricFock.eq_of_inner_fockNumberVec`
* `SymmetricFock.hermiteFockEquiv`
* `SymmetricFock.l2Dilate`, `SymmetricFock.fockDilate`,
  `SymmetricFock.phaseUnitEquiv`, `SymmetricFock.phaseOp`
* `SymmetricFock.phaseOp_mem_numberOpSqrt_domain`, `SymmetricFock.phaseOp_mem_numberOp_domain`,
  `SymmetricFock.phaseOp_symm_annihilOp_phaseOp`, `SymmetricFock.phaseOp_symm_createOp_phaseOp`
* `SymmetricFock.createOp_annihilOp_eq_numberOp`, `SymmetricFock.norm_annihilOp_annihilOp_le`,
  `SymmetricFock.norm_createOp_createOp_le`
* `SymmetricFock.fockDilate_mem_numberOpSqrt_domain`,
  `SymmetricFock.fockDilate_mem_numberOp_domain`,
  `SymmetricFock.fockDilate_symm_annihilOp_fockDilate`,
  `SymmetricFock.fockDilate_symm_createOp_fockDilate`

## References

* Nick Laskin, *Stretched Coherent States*, arXiv:2302.07563 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Submodule TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Fock Number Basis on `SymFock ℂ` -/

private theorem symSector_eq_inner_smul {n : ℕ} (ψ : SymSector ℂ n) :
    ψ = ⟪symPow n (1 : ℂ), ψ⟫_ℂ • symPow n (1 : ℂ) := by
  refine eq_of_inner_symPow_right fun c ↦ ?_
  have hc : symPow n c = (c ^ n) • symPow n (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using symPow_smul n c (1 : ℂ)
  rw [hc, inner_smul_right, inner_smul_left, inner_smul_right, inner_symPow]
  simp only [inner_self_eq_norm_sq_to_K, norm_one, one_pow, Complex.coe_algebraMap, ofReal_one,
    mul_one]
  rw [inner_conj_symm]; ring

/-- Normalized $n$-photon Fock basis vector $|n\rangle = \iota_n(1^{\otimes n})$ in `SymFock ℂ`.
-/
def fockNumberVec (n : ℕ) : SymFock ℂ := sectorIncl n (symPow n (1 : ℂ))

/-- Unfolding lemma for `fockNumberVec`. -/
theorem fockNumberVec_def (n : ℕ) : fockNumberVec n = sectorIncl n (symPow n (1 : ℂ)) := by
  rfl

@[simp] theorem fockNumberVec_zero : fockNumberVec 0 = vacuum := by
  rw [fockNumberVec_def, vacuum_def, symPow_zero_eq_const (1 : ℂ) (0 : ℂ)]

@[simp] theorem fockNumberVec_apply_same (n : ℕ) :
    fockNumberVec n n = symPow n (1 : ℂ) := by
  rw [fockNumberVec_def]; exact sectorIncl_apply_same n _

@[simp] theorem fockNumberVec_apply_of_ne {n m : ℕ} (h : m ≠ n) :
    fockNumberVec n m = 0 := by
  rw [fockNumberVec_def]; exact sectorIncl_apply_of_ne h _

@[simp] theorem inner_fockNumberVec (m n : ℕ) :
    ⟪fockNumberVec m, fockNumberVec n⟫_ℂ = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst h
    simp only [↓reduceIte]
    rw [inner_self_eq_norm_sq_to_K, fockNumberVec_def, norm_sectorIncl, norm_symPow, norm_one]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim), fockNumberVec_def, inner_sectorIncl_left,
      show fockNumberVec n m = 0 from fockNumberVec_apply_of_ne h, inner_zero_right]

@[simp] theorem norm_fockNumberVec (n : ℕ) : ‖fockNumberVec n‖ = 1 := by
  rw [fockNumberVec_def, norm_sectorIncl, norm_symPow, norm_one, one_pow]

/-- Every Fock number vector belongs to `(numberOp (H := ℂ)).domain`. -/
theorem fockNumberVec_mem_numberOp_domain (n : ℕ) :
    fockNumberVec n ∈ (numberOp (H := ℂ)).domain := by
  rw [fockNumberVec_def, numberOp_def, fockWeightOp_domain]
  exact sectorIncl_mem_fockWeightDomain _ n _

/-- Every Fock number vector belongs to `(numberOpSqrt (H := ℂ)).domain`. -/
theorem fockNumberVec_mem_numberOpSqrt_domain (n : ℕ) :
    fockNumberVec n ∈ (numberOpSqrt (H := ℂ)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (fockNumberVec_mem_numberOp_domain n)

/-- Eigenvalue equation $N |n\rangle = n |n\rangle$. -/
theorem numberOp_fockNumberVec (n : ℕ) :
    numberOp ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ =
      (n : ℂ) • fockNumberVec n := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [numberOp_apply, FunLike.coe_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | h
  · simp [fockNumberVec_apply_same]
  · simp [fockNumberVec_apply_of_ne h]

/-- Annihilation of the $0$-photon state: $a |0\rangle = 0$. -/
theorem annihilOp_fockNumberVec_zero :
    annihilOp (1 : ℂ) ⟨fockNumberVec 0, fockNumberVec_mem_numberOpSqrt_domain 0⟩ = 0 := by
  have h : (⟨fockNumberVec 0, fockNumberVec_mem_numberOpSqrt_domain 0⟩ :
      (annihilOp (1 : ℂ)).domain) = ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ :=
    Subtype.ext fockNumberVec_zero
  rw [h, annihilOp_vacuum]

/-- Annihilation ladder relation $a |n+1\rangle = \sqrt{n+1} |n\rangle$. -/
theorem annihilOp_fockNumberVec_succ (n : ℕ) :
    annihilOp (1 : ℂ) ⟨fockNumberVec (n + 1), fockNumberVec_mem_numberOpSqrt_domain (n + 1)⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockNumberVec n := by
  refine lp.ext (funext fun k ↦ ?_)
  have hk : annihilOp (1 : ℂ)
      ⟨fockNumberVec (n + 1), fockNumberVec_mem_numberOpSqrt_domain (n + 1)⟩ k =
      annihilSector k (1 : ℂ) (fockNumberVec (n + 1) (k + 1)) :=
    annihilOp_apply (1 : ℂ)
      ⟨fockNumberVec (n + 1), fockNumberVec_mem_numberOpSqrt_domain (n + 1)⟩ k
  change annihilOp (1 : ℂ)
    ⟨fockNumberVec (n + 1), fockNumberVec_mem_numberOpSqrt_domain (n + 1)⟩ k =
    (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockNumberVec n) k
  rw [hk, FunLike.coe_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | h
  · rw [fockNumberVec_apply_same, fockNumberVec_apply_same, annihilSector_symPow]
    simp
  · rw [fockNumberVec_apply_of_ne (by omega : k + 1 ≠ n + 1),
      fockNumberVec_apply_of_ne h, map_zero, smul_zero]

/-- Creation ladder relation $a^\dagger |n\rangle = \sqrt{n+1} |n+1\rangle$. -/
theorem createOp_fockNumberVec (n : ℕ) :
    createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockNumberVec (n + 1) := by
  refine lp.ext (funext fun k ↦ ?_)
  cases k with
  | zero =>
    have h0 : createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ 0 = 0 :=
      createOp_apply_zero (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩
    change createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ 0 =
      (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockNumberVec (n + 1)) 0
    rw [h0, FunLike.coe_smul, Pi.smul_apply,
      fockNumberVec_apply_of_ne (Nat.zero_ne_add_one n), smul_zero]
  | succ m =>
    have hm : createOp (1 : ℂ)
        ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ (m + 1) =
        createSector m (1 : ℂ) (fockNumberVec n m) :=
      createOp_apply_succ (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ m
    change createOp (1 : ℂ)
      ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ (m + 1) =
      (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockNumberVec (n + 1)) (m + 1)
    rw [hm, FunLike.coe_smul, Pi.smul_apply]
    rcases eq_or_ne m n with rfl | h
    · rw [fockNumberVec_apply_same, fockNumberVec_apply_same, createSector_symPow_self]
    · rw [fockNumberVec_apply_of_ne h, fockNumberVec_apply_of_ne (by omega : m + 1 ≠ n + 1),
        map_zero, smul_zero]

private theorem sectorIncl_eq_inner_fockNumberVec (n : ℕ) (Ψ : SymFock ℂ) :
    sectorIncl n (Ψ n) = ⟪fockNumberVec n, Ψ⟫_ℂ • fockNumberVec n := by
  rw [fockNumberVec_def, inner_sectorIncl_left, ← map_smul, ← symSector_eq_inner_smul]

/-- Expansion of any vector $\Psi \in \mathcal{F}_s(\mathbb{C})$ in the Fock number basis. -/
theorem hasSum_fockNumberVec (Ψ : SymFock ℂ) :
    HasSum (fun n : ℕ ↦ ⟪fockNumberVec n, Ψ⟫_ℂ • fockNumberVec n) Ψ := by
  have h := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) Ψ
  refine h.congr_fun fun n ↦ ?_
  exact (sectorIncl_eq_inner_fockNumberVec n Ψ).symm

private theorem orthonormal_fockNumberVec : Orthonormal ℂ fockNumberVec := by
  rw [orthonormal_iff_ite]
  exact inner_fockNumberVec

private theorem orthogonal_span_fockNumberVec_eq_bot :
    (Submodule.span ℂ (Set.range fockNumberVec))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro Ψ hΨ
  have hzero : ∀ n : ℕ, ⟪fockNumberVec n, Ψ⟫_ℂ = 0 := fun n ↦
    (Submodule.mem_orthogonal _ _).mp hΨ (fockNumberVec n) (Submodule.subset_span ⟨n, rfl⟩)
  have hs := (hasSum_fockNumberVec Ψ).congr_fun fun n ↦ by rw [hzero n, zero_smul]
  exact hs.unique hasSum_zero |>.symm ▸ rfl

/-- Orthonormal Hilbert basis `{|n⟩}_{n ∈ ℕ}` of `SymFock ℂ`. -/
def fockNumberBasis : HilbertBasis ℕ ℂ (SymFock ℂ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockNumberVec orthogonal_span_fockNumberVec_eq_bot

@[simp] theorem coe_fockNumberBasis : ⇑fockNumberBasis = fockNumberVec :=
  HilbertBasis.coe_mkOfOrthogonalEqBot
    orthonormal_fockNumberVec orthogonal_span_fockNumberVec_eq_bot

/-- Parseval identity $\sum_{n=0}^\infty |\langle n, \Psi \rangle|^2 = \|\Psi\|^2$ in `SymFock ℂ`.
-/
theorem tsum_norm_sq_inner_fockNumberVec (Ψ : SymFock ℂ) :
    ∑' n : ℕ, ‖⟪fockNumberVec n, Ψ⟫_ℂ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  have h := fockNumberBasis.tsum_norm_inner_sq Ψ
  simpa only [coe_fockNumberBasis] using h

/-! ### 2. Hermite–Fock Unitary Equivalence -/

/-- Canonical unitary equivalence between the single-mode Fock space `SymFock ℂ` and
$L^2(\mathbb{R}, \mathbb{C})$ identifying $|n\rangle$ with the $n$-th Hermite function $\psi_n$.
-/
def hermiteFockEquiv : SymFock ℂ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  fockNumberBasis.repr.trans (TauCeti.hermiteHilbertBasis ℂ).repr.symm

@[simp] theorem hermiteFockEquiv_fockNumberVec (n : ℕ) :
    hermiteFockEquiv (fockNumberVec n) = TauCeti.hermiteFunctionLp ℂ n := by
  have h1 : fockNumberVec n = fockNumberBasis n := by rw [coe_fockNumberBasis]
  rw [hermiteFockEquiv, LinearIsometryEquiv.trans_apply, h1, HilbertBasis.repr_self]
  change (TauCeti.hermiteHilbertBasis ℂ).repr.symm (lp.single 2 n (1 : ℂ)) = _
  rw [HilbertBasis.repr_symm_single, TauCeti.coe_hermiteHilbertBasis]

@[simp] theorem hermiteFockEquiv_symm_hermiteFunctionLp (n : ℕ) :
    hermiteFockEquiv.symm (TauCeti.hermiteFunctionLp ℂ n) = fockNumberVec n :=
  hermiteFockEquiv.symm_apply_eq.mpr (hermiteFockEquiv_fockNumberVec n).symm

/-! ### 3. Position Dilation and Phase Rotation Unitaries -/

private theorem quasiMeasurePreserving_mul_exp (r : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ Real.exp r * x) volume volume := by
  simpa only [smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (Real.exp_ne_zero r)

/-- Unitary dilation operator $(D_r f)(x) = e^{r/2} f(e^r x)$ on $L^2(\mathbb{R}, \mathbb{C})$. -/
def l2Dilate (r : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Measure.dilateLp (volume : Measure ℝ) ℂ 2 (Real.exp (-r)) (Real.exp_pos (-r))

theorem l2Dilate_apply_ae (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(l2Dilate r f) =ᵐ[volume]
      fun x : ℝ ↦ ((Real.exp (r / 2) : ℝ) : ℂ) * f (Real.exp r * x) := by
  filter_upwards [Measure.coeFn_dilateLp (𝕜 := ℂ) (Real.exp_pos (-r)) f] with x hx
  rw [l2Dilate, hx, Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, ← Real.exp_mul,
    show -r * -(1 / 2) = r / 2 by ring, Complex.real_smul, Real.exp_neg, inv_inv, smul_eq_mul]

@[simp] theorem l2Dilate_zero :
    l2Dilate 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  simp [l2Dilate]

@[simp] theorem l2Dilate_symm (r : ℝ) : (l2Dilate r).symm = l2Dilate (-r) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [l2Dilate, l2Dilate, Measure.dilateLp_symm]
  simp only [← Real.exp_neg, neg_neg]

theorem l2Dilate_comp (r₁ r₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2Dilate r₁ (l2Dilate r₂ f) = l2Dilate (r₁ + r₂) f := by
  have h := congrFun (congrArg DFunLike.coe
    (Measure.dilateLp_mul (μ := (volume : Measure ℝ)) (𝕜 := ℂ) (F := ℂ) (p := 2)
      (Real.exp_pos (-r₁)) (Real.exp_pos (-r₂)))) f
  rw [LinearIsometryEquiv.trans_apply] at h
  rw [l2Dilate, l2Dilate, l2Dilate, ← h]
  simp only [← Real.exp_add, show -r₁ + -r₂ = -(r₁ + r₂) by ring]

/-- Position dilation unitary on `SymFock ℂ` transferred via `hermiteFockEquiv`. -/
def fockDilate (r : ℝ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  (hermiteFockEquiv.trans (l2Dilate r)).trans hermiteFockEquiv.symm

theorem fockDilate_def (r : ℝ) :
    fockDilate r = (hermiteFockEquiv.trans (l2Dilate r)).trans hermiteFockEquiv.symm := by
  rfl

@[simp] theorem fockDilate_zero :
    fockDilate 0 = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [fockDilate_def]
  simp

@[simp] theorem fockDilate_symm (r : ℝ) : (fockDilate r).symm = fockDilate (-r) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [fockDilate_def, fockDilate_def]
  simp

theorem fockDilate_comp (r₁ r₂ : ℝ) (Ψ : SymFock ℂ) :
    fockDilate r₁ (fockDilate r₂ Ψ) = fockDilate (r₁ + r₂) Ψ := by
  rw [fockDilate_def, fockDilate_def, fockDilate_def]
  simp [l2Dilate_comp]

/-- Phase rotation unitary $z \mapsto e^{i \theta} z$ on the single-mode Hilbert space $\mathbb{C}$.
-/
def phaseUnitEquiv (θ : ℝ) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := Complex.exp (Complex.I * θ) * z
  map_add' _ _ := mul_add _ _ _
  map_smul' c z := by simp only [RingHom.id_apply, smul_eq_mul]; ring
  invFun z := Complex.exp (-Complex.I * θ) * z
  left_inv z := by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  norm_map' z := by
    change ‖Complex.exp (Complex.I * θ) * z‖ = ‖z‖
    rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

@[simp] theorem phaseUnitEquiv_apply (θ : ℝ) (z : ℂ) :
    phaseUnitEquiv θ z = Complex.exp (Complex.I * θ) * z := by
  rfl

@[simp] theorem phaseUnitEquiv_symm (θ : ℝ) :
    (phaseUnitEquiv θ).symm = phaseUnitEquiv (-θ) := by
  ext z
  change Complex.exp (-Complex.I * θ) * z = Complex.exp (Complex.I * (-θ : ℝ)) * z
  congr 2; push_cast; ring

@[simp] theorem phaseUnitEquiv_zero :
    phaseUnitEquiv 0 = LinearIsometryEquiv.refl ℂ ℂ := by
  ext z; simp

theorem phaseUnitEquiv_trans (θ₁ θ₂ : ℝ) :
    (phaseUnitEquiv θ₁).trans (phaseUnitEquiv θ₂) = phaseUnitEquiv (θ₁ + θ₂) := by
  ext z
  rw [LinearIsometryEquiv.trans_apply, phaseUnitEquiv_apply, phaseUnitEquiv_apply,
    phaseUnitEquiv_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Phase rotation unitary $\Gamma(e^{i \theta}) = e^{i \theta N}$ on `SymFock ℂ`. -/
def phaseOp (θ : ℝ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  secondQuantUnitary (phaseUnitEquiv θ)

theorem phaseOp_def (θ : ℝ) : phaseOp θ = secondQuantUnitary (phaseUnitEquiv θ) := by
  rfl

private theorem phaseOp_apply (θ : ℝ) (Ψ : SymFock ℂ) (n : ℕ) :
    phaseOp θ Ψ n = symEquiv n (phaseUnitEquiv θ) (Ψ n) := by
  rw [phaseOp_def]
  exact secondQuantUnitary_apply (phaseUnitEquiv θ) Ψ n

private theorem symEquiv_phaseUnitEquiv_symPow (θ : ℝ) (n : ℕ) :
    symEquiv n (phaseUnitEquiv θ) (symPow n (1 : ℂ)) =
      (Complex.exp (Complex.I * θ) ^ n) • symPow n (1 : ℂ) := by
  rw [symEquiv_symPow, phaseUnitEquiv_apply, mul_one, ← symPow_smul, smul_eq_mul, mul_one]

private theorem annihilSector_symPow_one (n : ℕ) :
    annihilSector n (1 : ℂ) (symPow (n + 1) (1 : ℂ)) =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • symPow n (1 : ℂ) := by
  rw [annihilSector_symPow]; simp

@[simp] theorem phaseOp_symm (θ : ℝ) : (phaseOp θ).symm = phaseOp (-θ) := by
  rw [phaseOp_def, phaseOp_def, secondQuantUnitary_symm, phaseUnitEquiv_symm]

@[simp] theorem phaseOp_zero : phaseOp 0 = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ lp.ext (funext fun n ↦ ?_)
  rw [phaseOp_apply, phaseUnitEquiv_zero]
  have hn : Ψ n = ⟪symPow n (1 : ℂ), Ψ n⟫_ℂ • symPow n (1 : ℂ) := symSector_eq_inner_smul _
  change symEquiv n (LinearIsometryEquiv.refl ℂ ℂ) (Ψ n) = Ψ n
  rw [hn, map_smul, symEquiv_symPow, LinearIsometryEquiv.coe_refl, id_eq]

@[simp] theorem phaseOp_fockNumberVec (θ : ℝ) (n : ℕ) :
    phaseOp θ (fockNumberVec n) = (Complex.exp (Complex.I * θ) ^ n) • fockNumberVec n := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [phaseOp_apply, FunLike.coe_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | h
  · rw [fockNumberVec_apply_same, symEquiv_phaseUnitEquiv_symPow]
  · rw [fockNumberVec_apply_of_ne h, map_zero, smul_zero]

theorem phaseOp_trans (θ₁ θ₂ : ℝ) :
    (phaseOp θ₁).trans (phaseOp θ₂) = phaseOp (θ₁ + θ₂) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ lp.ext (funext fun n ↦ ?_)
  rw [LinearIsometryEquiv.trans_apply, phaseOp_apply, phaseOp_apply, phaseOp_apply]
  have hc := symSector_eq_inner_smul (Ψ n)
  generalize Ψ n = ψ at hc
  rw [hc]
  simp only [map_smul, symEquiv_phaseUnitEquiv_symPow, smul_smul]
  congr 1
  rw [mul_assoc, ← mul_pow, ← Complex.exp_add]
  congr 3; push_cast; ring

theorem phaseOp_mem_numberOpSqrt_domain (θ : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    phaseOp θ Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [mem_numberOpSqrt_domain_iff] at hΨ ⊢
  refine hΨ.congr fun n ↦ ?_
  rw [phaseOp_apply, LinearIsometryEquiv.norm_map]

theorem phaseOp_mem_numberOp_domain (θ : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    phaseOp θ Ψ ∈ (numberOp (H := ℂ)).domain := by
  rw [mem_numberOp_domain_iff] at hΨ ⊢
  refine hΨ.congr fun n ↦ ?_
  rw [phaseOp_apply, LinearIsometryEquiv.norm_map]

theorem phaseOp_symm_annihilOp_phaseOp (θ : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (phaseOp θ).symm (annihilOp (1 : ℂ)
      ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩) =
      Complex.exp (Complex.I * θ) • annihilOp (1 : ℂ) Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [phaseOp_symm]
  have han : annihilOp (1 : ℂ) ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩ n =
      annihilSector n (1 : ℂ) ((phaseOp θ Ψ) (n + 1)) :=
    annihilOp_apply (1 : ℂ) ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩ n
  have han0 : annihilOp (1 : ℂ) Ψ n = annihilSector n (1 : ℂ) ((Ψ : SymFock ℂ) (n + 1)) :=
    annihilOp_apply (1 : ℂ) Ψ n
  change (phaseOp (-θ) (annihilOp (1 : ℂ)
    ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩)) n =
    (Complex.exp (Complex.I * θ) • annihilOp (1 : ℂ) Ψ) n
  rw [phaseOp_apply, han, FunLike.coe_smul, Pi.smul_apply, han0, phaseOp_apply,
    symSector_eq_inner_smul ((Ψ : SymFock ℂ) (n + 1))]
  simp only [map_smul, symEquiv_phaseUnitEquiv_symPow, annihilSector_symPow_one, smul_smul]
  congr 1
  have hne : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = (Complex.exp (Complex.I * θ))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [hinv, pow_succ, inv_pow]
  field_simp [hne]

theorem phaseOp_symm_createOp_phaseOp (θ : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (phaseOp θ).symm (createOp (1 : ℂ)
      ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩) =
      Complex.exp (-Complex.I * θ) • createOp (1 : ℂ) Ψ := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [phaseOp_symm]
  cases k with
  | zero =>
    have hcr : createOp (1 : ℂ) ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩ 0 = 0 :=
      createOp_apply_zero (1 : ℂ) ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩
    have hcr0 : createOp (1 : ℂ) Ψ 0 = 0 := createOp_apply_zero (1 : ℂ) Ψ
    change (phaseOp (-θ) (createOp (1 : ℂ)
      ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩)) 0 =
      (Complex.exp (-Complex.I * θ) • createOp (1 : ℂ) Ψ) 0
    rw [phaseOp_apply, hcr, map_zero, FunLike.coe_smul, Pi.smul_apply, hcr0, smul_zero]
  | succ n =>
    have hcr : createOp (1 : ℂ)
        ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩ (n + 1) =
        createSector n (1 : ℂ) ((phaseOp θ Ψ) n) :=
      createOp_apply_succ (1 : ℂ) ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩ n
    have hcr0 : createOp (1 : ℂ) Ψ (n + 1) = createSector n (1 : ℂ) ((Ψ : SymFock ℂ) n) :=
      createOp_apply_succ (1 : ℂ) Ψ n
    change (phaseOp (-θ) (createOp (1 : ℂ)
      ⟨phaseOp θ Ψ, phaseOp_mem_numberOpSqrt_domain θ Ψ.property⟩)) (n + 1) =
      (Complex.exp (-Complex.I * θ) • createOp (1 : ℂ) Ψ) (n + 1)
    rw [phaseOp_apply, hcr, FunLike.coe_smul, Pi.smul_apply, hcr0, phaseOp_apply,
      symSector_eq_inner_smul ((Ψ : SymFock ℂ) n)]
    simp only [map_smul, symEquiv_phaseUnitEquiv_symPow, createSector_symPow_self, smul_smul]
    congr 1
    have hne : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
    have hinv : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = (Complex.exp (Complex.I * θ))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have hinv2 : Complex.exp (-Complex.I * θ) = (Complex.exp (Complex.I * θ))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hinv, hinv2, pow_succ, inv_pow]
    field_simp [hne]

/-! ### 4. Schwartz–Fock Bridge, Domain Preservation, and Bogoliubov Identities -/

private def schwartzToL2 (f : SchwartzMap ℝ ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((f.memLp 2 two_ne_zero volume).ofReal (K := ℂ)).toLp _

private theorem schwartzToL2_apply_ae (f : SchwartzMap ℝ ℝ) :
    ⇑(schwartzToL2 f) =ᵐ[volume] fun x : ℝ ↦ (f x : ℂ) :=
  MemLp.coeFn_toLp ((f.memLp 2 two_ne_zero volume).ofReal (K := ℂ))

private theorem schwartzToL2_add (f g : SchwartzMap ℝ ℝ) :
    schwartzToL2 (f + g) = schwartzToL2 f + schwartzToL2 g := by
  refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (f + g), schwartzToL2_apply_ae f,
    schwartzToL2_apply_ae g, Lp.coeFn_add (schwartzToL2 f) (schwartzToL2 g)] with x hfg hf hg hs
  rw [hfg, hs, Pi.add_apply, hf, hg, add_apply, Complex.ofReal_add]

private theorem schwartzToL2_sub (f g : SchwartzMap ℝ ℝ) :
    schwartzToL2 (f - g) = schwartzToL2 f - schwartzToL2 g := by
  refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (f - g), schwartzToL2_apply_ae f,
    schwartzToL2_apply_ae g, Lp.coeFn_sub (schwartzToL2 f) (schwartzToL2 g)] with x hfg hf hg hs
  rw [hfg, hs, Pi.sub_apply, hf, hg, sub_apply, Complex.ofReal_sub]

private theorem schwartzToL2_smul (c : ℝ) (f : SchwartzMap ℝ ℝ) :
    schwartzToL2 (c • f) = (c : ℂ) • schwartzToL2 f := by
  refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (c • f), schwartzToL2_apply_ae f,
    Lp.coeFn_smul (c : ℂ) (schwartzToL2 f)] with x hcf hf hs
  rw [hcf, hs, Pi.smul_apply, hf, smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

private theorem schwartzToL2_hermiteSchwartzMap (n : ℕ) :
    schwartzToL2 (TauCeti.hermiteSchwartzMap n) = TauCeti.hermiteFunctionLp ℂ n := by
  refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (TauCeti.hermiteSchwartzMap n),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2
  rw [h1, h2, TauCeti.hermiteSchwartzMap_apply, Complex.coe_algebraMap]

private theorem integrable_schwartz_mul (f g : SchwartzMap ℝ ℝ) :
    Integrable (fun x : ℝ ↦ f x * g x) volume := by
  simpa only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm] using
    SchwartzMap.integrable_inner (𝕜 := ℝ) (μ := volume) f g

private theorem inner_schwartzToL2 (f g : SchwartzMap ℝ ℝ) :
    ⟪schwartzToL2 f, schwartzToL2 g⟫_ℂ = ((∫ x : ℝ, f x * g x : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (integrable_schwartz_mul f g)]
  refine integral_congr_ae ?_
  filter_upwards [schwartzToL2_apply_ae f, schwartzToL2_apply_ae g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofRealCLM_apply,
    ← Complex.ofReal_mul, mul_comm]

private theorem norm_sq_schwartzToL2 (f : SchwartzMap ℝ ℝ) :
    ‖schwartzToL2 f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  have h := inner_schwartzToL2 f f
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa [sq] using congrArg Complex.re h

private def schwartzToFock (f : SchwartzMap ℝ ℝ) : SymFock ℂ :=
  hermiteFockEquiv.symm (schwartzToL2 f)

private theorem schwartzToFock_add (f g : SchwartzMap ℝ ℝ) :
    schwartzToFock (f + g) = schwartzToFock f + schwartzToFock g := by
  simp only [schwartzToFock, schwartzToL2_add, map_add]

private theorem schwartzToFock_sub (f g : SchwartzMap ℝ ℝ) :
    schwartzToFock (f - g) = schwartzToFock f - schwartzToFock g := by
  simp only [schwartzToFock, schwartzToL2_sub, map_sub]

private theorem schwartzToFock_smul (c : ℝ) (f : SchwartzMap ℝ ℝ) :
    schwartzToFock (c • f) = (c : ℂ) • schwartzToFock f := by
  simp only [schwartzToFock, schwartzToL2_smul, map_smul]

private theorem schwartzToFock_hermiteSchwartzMap (n : ℕ) :
    schwartzToFock (TauCeti.hermiteSchwartzMap n) = fockNumberVec n := by
  rw [schwartzToFock, schwartzToL2_hermiteSchwartzMap, hermiteFockEquiv_symm_hermiteFunctionLp]

private theorem inner_schwartzToFock_comm (f g : SchwartzMap ℝ ℝ) :
    ⟪schwartzToFock f, schwartzToFock g⟫_ℂ = ⟪schwartzToFock g, schwartzToFock f⟫_ℂ := by
  simp only [schwartzToFock, LinearIsometryEquiv.inner_map_map, inner_schwartzToL2, mul_comm]

private theorem inner_schwartzToFock_hermiteAnnihilationCLM (g f : SchwartzMap ℝ ℝ) :
    ⟪schwartzToFock (TauCeti.hermiteAnnihilationCLM g), schwartzToFock f⟫_ℂ =
      ⟪schwartzToFock g, schwartzToFock (TauCeti.hermiteCreationCLM f)⟫_ℂ := by
  simp only [schwartzToFock, LinearIsometryEquiv.inner_map_map, inner_schwartzToL2]
  congr 1
  let X := SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x)
  let D := SchwartzMap.derivCLM ℝ ℝ
  have h1 : Integrable (fun x : ℝ ↦ (X g) x * f x) volume := integrable_schwartz_mul (X g) f
  have h2 : Integrable (fun x : ℝ ↦ deriv g x * f x) volume := integrable_schwartz_mul (D g) f
  have h3 : Integrable (fun x : ℝ ↦ g x * deriv f x) volume := integrable_schwartz_mul g (D f)
  have hl : (fun x : ℝ ↦ TauCeti.hermiteAnnihilationCLM g x * f x) =
      fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * ((X g) x * f x + deriv g x * f x) := by
    ext x
    rw [TauCeti.hermiteAnnihilationCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id', smul_eq_mul]; ring
  have hr : (fun x : ℝ ↦ g x * TauCeti.hermiteCreationCLM f x) =
      fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * ((X g) x * f x - g x * deriv f x) := by
    ext x
    rw [TauCeti.hermiteCreationCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id', smul_eq_mul]; ring
  rw [hl, hr, integral_const_mul, integral_const_mul, integral_add h1 h2, integral_sub h1 h3,
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul g f, sub_neg_eq_add]

private theorem inner_fockNumberVec_schwartzToFock_annihil (n : ℕ) (f : SchwartzMap ℝ ℝ) :
    ⟪fockNumberVec n, schwartzToFock (TauCeti.hermiteAnnihilationCLM f)⟫_ℂ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ⟪fockNumberVec (n + 1), schwartzToFock f⟫_ℂ := by
  rw [← schwartzToFock_hermiteSchwartzMap n, inner_schwartzToFock_comm,
    inner_schwartzToFock_hermiteAnnihilationCLM, inner_schwartzToFock_comm,
    TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap n, schwartzToFock_smul, inner_smul_left,
    Complex.conj_ofReal, schwartzToFock_hermiteSchwartzMap]

private theorem norm_sector_eq_norm_inner_fockNumberVec (n : ℕ) (Ψ : SymFock ℂ) :
    ‖Ψ n‖ = ‖⟪fockNumberVec n, Ψ⟫_ℂ‖ := by
  rw [← norm_sectorIncl n (Ψ n), sectorIncl_eq_inner_fockNumberVec n Ψ, norm_smul,
    norm_fockNumberVec, mul_one]

private theorem schwartzToFock_mem_numberOpSqrt_domain (f : SchwartzMap ℝ ℝ) :
    schwartzToFock f ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [mem_numberOpSqrt_domain_iff, ← summable_nat_add_iff 1]
  have hs := fockNumberBasis.summable_norm_inner_sq
    (schwartzToFock (TauCeti.hermiteAnnihilationCLM f))
  simp only [coe_fockNumberBasis] at hs
  refine hs.congr fun n ↦ ?_
  rw [inner_fockNumberVec_schwartzToFock_annihil, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity),
    norm_sector_eq_norm_inner_fockNumberVec]
  push_cast; rfl

/-- Extensionality in `SymFock ℂ` via inner products with the Fock number basis `fockNumberVec`. -/
theorem eq_of_inner_fockNumberVec {X Y : SymFock ℂ}
    (h : ∀ n : ℕ, ⟪fockNumberVec n, X⟫_ℂ = ⟪fockNumberVec n, Y⟫_ℂ) : X = Y :=
  (hasSum_fockNumberVec X).unique ((hasSum_fockNumberVec Y).congr_fun fun n ↦ by rw [h n])

private theorem annihilOp_congr {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : annihilOp (1 : ℂ) ⟨X, hX⟩ = annihilOp (1 : ℂ) ⟨Y, hY⟩ := by
  subst h; rfl

private theorem createOp_congr {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : createOp (1 : ℂ) ⟨X, hX⟩ = createOp (1 : ℂ) ⟨Y, hY⟩ := by
  subst h; rfl

private theorem annihilOp_schwartzToFock (f : SchwartzMap ℝ ℝ) :
    annihilOp (1 : ℂ) ⟨schwartzToFock f, schwartzToFock_mem_numberOpSqrt_domain f⟩ =
      schwartzToFock (TauCeti.hermiteAnnihilationCLM f) := by
  refine eq_of_inner_fockNumberVec fun n ↦ ?_
  have hadj := inner_annihilOp_eq_inner_createOp (1 : ℂ)
    ⟨schwartzToFock f, schwartzToFock_mem_numberOpSqrt_domain f⟩
    ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩
  have h1 : ⟪fockNumberVec n, annihilOp (1 : ℂ)
      ⟨schwartzToFock f, schwartzToFock_mem_numberOpSqrt_domain f⟩⟫_ℂ =
      ⟪createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩,
        schwartzToFock f⟫_ℂ := by
    rw [← inner_conj_symm]
    exact (congrArg (starRingEnd ℂ) hadj).trans (inner_conj_symm _ _)
  rw [h1, createOp_fockNumberVec, inner_smul_left, Complex.conj_ofReal,
    inner_fockNumberVec_schwartzToFock_annihil]

private theorem norm_annihilSector_one (n : ℕ) (ψ : SymSector ℂ (n + 1)) :
    ‖annihilSector n (1 : ℂ) ψ‖ = Real.sqrt (n + 1 : ℝ) * ‖ψ‖ := by
  rw [symSector_eq_inner_smul ψ, map_smul, annihilSector_symPow_one, smul_smul, norm_smul,
    norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_symPow,
    norm_symPow, norm_one, one_pow, one_pow, mul_one, mul_one, mul_comm]

private theorem mem_numberOp_domain_of_annihilOp_mem {X : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain)
    (haX : annihilOp (1 : ℂ) ⟨X, hX⟩ ∈ (numberOpSqrt (H := ℂ)).domain) :
    X ∈ (numberOp (H := ℂ)).domain := by
  rw [mem_numberOp_domain_iff, ← summable_nat_add_iff 1]
  have hs1 := (mem_numberOpSqrt_domain_iff _).mp haX
  have hs2 := (summable_nat_add_iff 1).mpr ((mem_numberOpSqrt_domain_iff _).mp hX)
  refine (hs1.add hs2).congr fun n ↦ ?_
  have han : annihilOp (1 : ℂ) ⟨X, hX⟩ n = annihilSector n (1 : ℂ) (X (n + 1)) :=
    annihilOp_apply (1 : ℂ) ⟨X, hX⟩ n
  rw [han, norm_annihilSector_one, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast; ring

private theorem schwartzToFock_mem_numberOp_domain (f : SchwartzMap ℝ ℝ) :
    schwartzToFock f ∈ (numberOp (H := ℂ)).domain := by
  refine mem_numberOp_domain_of_annihilOp_mem (schwartzToFock_mem_numberOpSqrt_domain f) ?_
  rw [annihilOp_schwartzToFock]
  exact schwartzToFock_mem_numberOpSqrt_domain _

private theorem createOp_schwartzToFock (f : SchwartzMap ℝ ℝ) :
    createOp (1 : ℂ) ⟨schwartzToFock f, schwartzToFock_mem_numberOpSqrt_domain f⟩ =
      schwartzToFock (TauCeti.hermiteCreationCLM f) := by
  refine eq_of_inner_fockNumberVec fun n ↦ ?_
  have h1 : ⟪fockNumberVec n, createOp (1 : ℂ)
      ⟨schwartzToFock f, schwartzToFock_mem_numberOpSqrt_domain f⟩⟫_ℂ =
      ⟪annihilOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩,
        schwartzToFock f⟫_ℂ :=
    (inner_annihilOp_eq_inner_createOp (1 : ℂ)
      ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩
      ⟨schwartzToFock f, schwartzToFock_mem_numberOpSqrt_domain f⟩).symm
  rw [h1, annihilOp_congr (fockNumberVec_mem_numberOpSqrt_domain n)
      (schwartzToFock_mem_numberOpSqrt_domain _) (schwartzToFock_hermiteSchwartzMap n).symm,
    annihilOp_schwartzToFock, inner_schwartzToFock_hermiteAnnihilationCLM,
    schwartzToFock_hermiteSchwartzMap]

private def dilateSchwartz (r : ℝ) : SchwartzMap ℝ ℝ →L[ℝ] SchwartzMap ℝ ℝ :=
  Real.exp (r / 2) • SchwartzMap.compSMulCLM ℝ (Units.mk0 (Real.exp r) (Real.exp_ne_zero r))

private theorem dilateSchwartz_apply (r : ℝ) (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    dilateSchwartz r f x = Real.exp (r / 2) * f (Real.exp r * x) := by
  simp [dilateSchwartz, Units.smul_def]

private theorem deriv_dilateSchwartz (r : ℝ) (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    deriv (dilateSchwartz r f) x = Real.exp (r / 2) * Real.exp r * deriv f (Real.exp r * x) := by
  have hfn : ⇑(dilateSchwartz r f) = fun y : ℝ ↦ Real.exp (r / 2) * f (Real.exp r * y) :=
    funext (dilateSchwartz_apply r f)
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp r * y) (Real.exp r) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp r)
  have hf : HasDerivAt (fun y : ℝ ↦ Real.exp (r / 2) * f (Real.exp r * y))
      (Real.exp (r / 2) * (deriv f (Real.exp r * x) * Real.exp r)) x :=
    (f.differentiableAt.hasDerivAt.comp x hd).const_mul (Real.exp (r / 2))
  rw [hfn, hf.deriv]; ring

private theorem schwartzToL2_dilateSchwartz (r : ℝ) (f : SchwartzMap ℝ ℝ) :
    schwartzToL2 (dilateSchwartz r f) = l2Dilate r (schwartzToL2 f) := by
  refine Lp.ext ?_
  have hcomp : (fun x : ℝ ↦ schwartzToL2 f (Real.exp r * x)) =ᵐ[volume]
      fun x : ℝ ↦ (f (Real.exp r * x) : ℂ) :=
    QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_mul_exp r) (schwartzToL2_apply_ae f)
  filter_upwards [schwartzToL2_apply_ae (dilateSchwartz r f), l2Dilate_apply_ae r (schwartzToL2 f),
    hcomp] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, dilateSchwartz_apply, Complex.ofReal_mul]

private theorem schwartzToFock_dilateSchwartz (r : ℝ) (f : SchwartzMap ℝ ℝ) :
    schwartzToFock (dilateSchwartz r f) = fockDilate r (schwartzToFock f) := by
  rw [schwartzToFock, schwartzToL2_dilateSchwartz, fockDilate_def]; simp [schwartzToFock]

private theorem hermiteAnnihilationCLM_dilateSchwartz (r : ℝ) (f : SchwartzMap ℝ ℝ) :
    TauCeti.hermiteAnnihilationCLM (dilateSchwartz r f) =
      Real.cosh r • dilateSchwartz r (TauCeti.hermiteAnnihilationCLM f) -
        Real.sinh r • dilateSchwartz r (TauCeti.hermiteCreationCLM f) := by
  ext x
  rw [TauCeti.hermiteAnnihilationCLM_apply_apply, dilateSchwartz_apply, deriv_dilateSchwartz,
    sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dilateSchwartz_apply,
    dilateSchwartz_apply, TauCeti.hermiteAnnihilationCLM_apply_apply,
    TauCeti.hermiteCreationCLM_apply_apply]
  have hexp : x = Real.exp (-r) * (Real.exp r * x) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  nth_rw 1 [hexp]; rw [← Real.cosh_sub_sinh r, ← Real.cosh_add_sinh r]; ring

private theorem fockDilate_fockNumberVec_mem_numberOp_domain (r : ℝ) (n : ℕ) :
    fockDilate r (fockNumberVec n) ∈ (numberOp (H := ℂ)).domain := by
  rw [← schwartzToFock_hermiteSchwartzMap n, ← schwartzToFock_dilateSchwartz]
  exact schwartzToFock_mem_numberOp_domain _

private theorem fockDilate_fockNumberVec_mem_numberOpSqrt_domain (r : ℝ) (n : ℕ) :
    fockDilate r (fockNumberVec n) ∈ (numberOpSqrt (H := ℂ)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (fockDilate_fockNumberVec_mem_numberOp_domain r n)

private theorem fockDilate_symm_annihilOp_fockNumberVec (r : ℝ) (n : ℕ) :
    (fockDilate r).symm (annihilOp (1 : ℂ) ⟨fockDilate r (fockNumberVec n),
      fockDilate_fockNumberVec_mem_numberOpSqrt_domain r n⟩) =
      (Real.cosh r : ℂ) • annihilOp (1 : ℂ)
          ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ -
        (Real.sinh r : ℂ) • createOp (1 : ℂ)
          ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ := by
  have hL : annihilOp (1 : ℂ) ⟨fockDilate r (fockNumberVec n),
      fockDilate_fockNumberVec_mem_numberOpSqrt_domain r n⟩ =
      schwartzToFock (TauCeti.hermiteAnnihilationCLM
        (dilateSchwartz r (TauCeti.hermiteSchwartzMap n))) :=
    (annihilOp_congr (fockDilate_fockNumberVec_mem_numberOpSqrt_domain r n)
      (schwartzToFock_mem_numberOpSqrt_domain _)
      (by rw [schwartzToFock_dilateSchwartz, schwartzToFock_hermiteSchwartzMap])).trans
      (annihilOp_schwartzToFock _)
  have ha0 : annihilOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ =
      schwartzToFock (TauCeti.hermiteAnnihilationCLM (TauCeti.hermiteSchwartzMap n)) :=
    (annihilOp_congr (fockNumberVec_mem_numberOpSqrt_domain n)
      (schwartzToFock_mem_numberOpSqrt_domain _)
      (schwartzToFock_hermiteSchwartzMap n).symm).trans (annihilOp_schwartzToFock _)
  have hc0 : createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ =
      schwartzToFock (TauCeti.hermiteCreationCLM (TauCeti.hermiteSchwartzMap n)) :=
    (createOp_congr (fockNumberVec_mem_numberOpSqrt_domain n)
      (schwartzToFock_mem_numberOpSqrt_domain _)
      (schwartzToFock_hermiteSchwartzMap n).symm).trans (createOp_schwartzToFock _)
  rw [hL, hermiteAnnihilationCLM_dilateSchwartz, schwartzToFock_sub, schwartzToFock_smul,
    schwartzToFock_smul, schwartzToFock_dilateSchwartz, schwartzToFock_dilateSchwartz, ← map_smul,
    ← map_smul, ← map_sub, LinearIsometryEquiv.symm_apply_apply, ha0, hc0]

private def fockTrunc (K : ℕ) (Ψ : SymFock ℂ) : SymFock ℂ :=
  ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ • fockNumberVec n

private theorem fockTrunc_mem_numberOp_domain (K : ℕ) (Ψ : SymFock ℂ) :
    fockTrunc K Ψ ∈ (numberOp (H := ℂ)).domain :=
  Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (fockNumberVec_mem_numberOp_domain n)

private theorem fockTrunc_mem_numberOpSqrt_domain (K : ℕ) (Ψ : SymFock ℂ) :
    fockTrunc K Ψ ∈ (numberOpSqrt (H := ℂ)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (fockTrunc_mem_numberOp_domain K Ψ)

private theorem fockDilate_fockTrunc_mem_numberOpSqrt_domain (r : ℝ) (K : ℕ) (Ψ : SymFock ℂ) :
    fockDilate r (fockTrunc K Ψ) ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [fockTrunc, map_sum]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (fockDilate_fockNumberVec_mem_numberOpSqrt_domain r n)

private theorem tendsto_fockTrunc (Ψ : SymFock ℂ) :
    Tendsto (fun K ↦ fockTrunc K Ψ) atTop (𝓝 Ψ) :=
  (hasSum_fockNumberVec Ψ).tendsto_sum_nat

private theorem numberOpSqrt_fockNumberVec (n : ℕ) :
    numberOpSqrt ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • fockNumberVec n := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [numberOpSqrt_apply, FunLike.coe_smul, Pi.smul_apply]
  rcases eq_or_ne k n with rfl | h
  · simp [fockNumberVec_apply_same]
  · simp [fockNumberVec_apply_of_ne h]

private theorem numberOpSqrt_fockTrunc (K : ℕ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    numberOpSqrt ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ =
      fockTrunc K (numberOpSqrt Ψ) := by
  have hsum : (⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ :
      (numberOpSqrt (H := ℂ)).domain) = ∑ n ∈ Finset.range K, ⟪fockNumberVec n, (Ψ : SymFock ℂ)⟫_ℂ •
        ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ := by ext1; simp [fockTrunc]
  change (numberOpSqrt (H := ℂ)).toFun _ = _
  rw [hsum, map_sum, fockTrunc]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul]
  change _ • numberOpSqrt ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ = _
  rw [numberOpSqrt_fockNumberVec, smul_smul, mul_comm]
  have hsym := (isSelfAdjoint_numberOpSqrt (H := ℂ)).isFormalAdjoint
    ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ Ψ
  rw [numberOpSqrt_fockNumberVec, inner_smul_left, Complex.conj_ofReal] at hsym; rw [hsym]

private theorem numberOp_fockTrunc (K : ℕ) (Ψ : (numberOp (H := ℂ)).domain) :
    numberOp ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩ = fockTrunc K (numberOp Ψ) := by
  have hsum : (⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩ :
      (numberOp (H := ℂ)).domain) = ∑ n ∈ Finset.range K, ⟪fockNumberVec n, (Ψ : SymFock ℂ)⟫_ℂ •
        ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ := by ext1; simp [fockTrunc]
  change (numberOp (H := ℂ)).toFun _ = _
  rw [hsum, map_sum, fockTrunc]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul]
  change _ • numberOp ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ = _
  rw [numberOp_fockNumberVec, smul_smul, mul_comm]
  have hsym := (isSelfAdjoint_numberOp (H := ℂ)).isFormalAdjoint
    ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ Ψ
  rw [numberOp_fockNumberVec, inner_smul_left, Complex.conj_natCast] at hsym; rw [hsym]

private theorem norm_annihilOp_eq_norm_numberOpSqrt {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    ‖annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩‖ = ‖numberOpSqrt ⟨Ψ, hΨ⟩‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_numberOpSqrt]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1]
  have hterm : ∀ n : ℕ, ‖annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ n‖ ^ 2 =
      ((n + 1 : ℕ) : ℝ) * ‖Ψ (n + 1)‖ ^ 2 := fun n ↦ by
    have han : annihilOp (1 : ℂ) ⟨Ψ, hΨ⟩ n = annihilSector n (1 : ℂ) (Ψ (n + 1)) :=
      annihilOp_apply (1 : ℂ) ⟨Ψ, hΨ⟩ n
    rw [han, norm_annihilSector_one, mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    push_cast; ring
  simp_rw [hterm]
  rw [((mem_numberOpSqrt_domain_iff _).mp hΨ).tsum_eq_zero_add]; simp

private theorem norm_annihilOp_sub_eq {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain) :
    ‖annihilOp (1 : ℂ) ⟨X, hX⟩ - annihilOp (1 : ℂ) ⟨Y, hY⟩‖ =
      ‖numberOpSqrt ⟨X, hX⟩ - numberOpSqrt ⟨Y, hY⟩‖ := by
  have hD : X - Y ∈ (numberOpSqrt (H := ℂ)).domain := Submodule.sub_mem _ hX hY
  have ha : annihilOp (1 : ℂ) ⟨X, hX⟩ - annihilOp (1 : ℂ) ⟨Y, hY⟩ =
      annihilOp (1 : ℂ) ⟨X - Y, hD⟩ := (map_sub (annihilOpLinear (1 : ℂ)) ⟨X, hX⟩ ⟨Y, hY⟩).symm
  have hn : numberOpSqrt ⟨X, hX⟩ - numberOpSqrt ⟨Y, hY⟩ = numberOpSqrt ⟨X - Y, hD⟩ :=
    (map_sub (numberOpSqrt (H := ℂ)).toFun ⟨X, hX⟩ ⟨Y, hY⟩).symm
  rw [ha, hn, norm_annihilOp_eq_norm_numberOpSqrt hD]

private theorem norm_createOp_sub_le {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain) :
    ‖createOp (1 : ℂ) ⟨X, hX⟩ - createOp (1 : ℂ) ⟨Y, hY⟩‖ ≤
      Real.sqrt (‖annihilOp (1 : ℂ) ⟨X, hX⟩ - annihilOp (1 : ℂ) ⟨Y, hY⟩‖ ^ 2 + ‖X - Y‖ ^ 2) := by
  have hD : X - Y ∈ (numberOpSqrt (H := ℂ)).domain := Submodule.sub_mem _ hX hY
  have hcr : createOp (1 : ℂ) ⟨X, hX⟩ - createOp (1 : ℂ) ⟨Y, hY⟩ = createOp (1 : ℂ) ⟨X - Y, hD⟩ :=
    (map_sub (createOpLinear (1 : ℂ)) ⟨X, hX⟩ ⟨Y, hY⟩).symm
  have han : annihilOp (1 : ℂ) ⟨X, hX⟩ - annihilOp (1 : ℂ) ⟨Y, hY⟩ =
      annihilOp (1 : ℂ) ⟨X - Y, hD⟩ := (map_sub (annihilOpLinear (1 : ℂ)) ⟨X, hX⟩ ⟨Y, hY⟩).symm
  have hsq := norm_sq_createOp (1 : ℂ) ⟨X - Y, hD⟩
  rw [norm_one, one_pow, one_mul] at hsq
  change _ = _ + ‖X - Y‖ ^ 2 at hsq
  rw [hcr, han, ← Real.sqrt_sq (norm_nonneg _)]
  exact le_of_eq (congrArg Real.sqrt hsq)

/-- Factorization of the number operator as `a† a = N` on `numberOp.domain`. -/
theorem createOp_annihilOp_eq_numberOp {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    createOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ = numberOp ⟨Ψ, hΨ⟩ := by
  refine lp.ext (funext fun k ↦ ?_)
  cases k with
  | zero =>
    have h0 : createOp (1 : ℂ) ⟨annihilOp (1 : ℂ)
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ 0 = 0 := createOp_apply_zero _ _
    have hn : numberOp ⟨Ψ, hΨ⟩ 0 = ((0 : ℕ) : ℂ) • Ψ 0 := numberOp_apply ⟨Ψ, hΨ⟩ 0
    rw [h0, hn, Nat.cast_zero, zero_smul]
  | succ n =>
    have hcr : createOp (1 : ℂ) ⟨annihilOp (1 : ℂ)
        ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ (n + 1) =
        createSector n (1 : ℂ) (annihilOp (1 : ℂ)
          ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ n) := createOp_apply_succ _ _ n
    have han : annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ n =
        annihilSector n (1 : ℂ) (Ψ (n + 1)) := annihilOp_apply _ _ n
    have hn : numberOp ⟨Ψ, hΨ⟩ (n + 1) = ((n + 1 : ℕ) : ℂ) • Ψ (n + 1) :=
      numberOp_apply ⟨Ψ, hΨ⟩ (n + 1)
    rw [hcr, han, hn, symSector_eq_inner_smul (Ψ (n + 1)), map_smul, annihilSector_symPow_one,
      map_smul, map_smul, createSector_symPow_self, smul_smul, smul_smul, mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), smul_smul]
    congr 1; push_cast; ring

private theorem norm_annihilOp_le_norm_numberOp {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    ‖annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖ ≤ ‖numberOp ⟨Ψ, hΨ⟩‖ := by
  rw [norm_annihilOp_eq_norm_numberOpSqrt, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_numberOpSqrt]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (numberOp ⟨Ψ, hΨ⟩)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1]
  have hterm : ∀ n : ℕ, (n : ℝ) * ‖Ψ n‖ ^ 2 ≤ ‖numberOp ⟨Ψ, hΨ⟩ n‖ ^ 2 := fun n ↦ by
    rw [numberOp_apply ⟨Ψ, hΨ⟩ n, norm_smul, Complex.norm_natCast, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero n) (sq_nonneg _)
  have hs2 : Summable (fun n : ℕ ↦ ‖numberOp ⟨Ψ, hΨ⟩ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (numberOp ⟨Ψ, hΨ⟩)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact Summable.tsum_le_tsum hterm
    ((mem_numberOpSqrt_domain_iff _).mp (numberOp_domain_le_numberOpSqrt_domain hΨ)) hs2

private theorem norm_createOp_le_norm_numberOp {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    ‖createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖ ≤
      ‖numberOp ⟨Ψ, hΨ⟩‖ + ‖Ψ‖ := by
  set c := ‖createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖
  set a := ‖annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖
  set b := ‖numberOp ⟨Ψ, hΨ⟩‖
  have hsq : c ^ 2 = a ^ 2 + ‖Ψ‖ ^ 2 := by
    simpa [c, a] using norm_sq_createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩
  have ha : a ≤ b := norm_annihilOp_le_norm_numberOp hΨ
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  change c ^ 2 ≤ (b + ‖Ψ‖) ^ 2
  nlinarith [show (0 : ℝ) ≤ a from norm_nonneg _, show (0 : ℝ) ≤ b from norm_nonneg _,
    norm_nonneg Ψ]

/-- Quadratic bound `‖a² Ψ‖ ≤ ‖N Ψ‖` for `Ψ ∈ numberOp.domain`. -/
theorem norm_annihilOp_annihilOp_le {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    ‖annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩‖ ≤ ‖numberOp ⟨Ψ, hΨ⟩‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  set Φ := annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (annihilOp (1 : ℂ) ⟨Φ, annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩)
  have hN := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (numberOp ⟨Ψ, hΨ⟩)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hN
  rw [h1, hN]
  have hs_n : Summable (fun n : ℕ ↦ ‖numberOp ⟨Ψ, hΨ⟩ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (numberOp ⟨Ψ, hΨ⟩)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hterm : ∀ n : ℕ, ‖annihilOp (1 : ℂ) ⟨Φ, annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ n‖ ^ 2
      ≤ ‖numberOp ⟨Ψ, hΨ⟩ (n + 2)‖ ^ 2 := fun n ↦ by
    have ha2 : annihilOp (1 : ℂ) ⟨Φ, annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ n =
        annihilSector n (1 : ℂ) (Φ (n + 1)) := annihilOp_apply _ _ n
    have ha1 : Φ (n + 1) = annihilSector (n + 1) (1 : ℂ) (Ψ (n + 2)) := annihilOp_apply _ _ (n + 1)
    have hn2 : numberOp ⟨Ψ, hΨ⟩ (n + 2) = ((n + 2 : ℕ) : ℂ) • Ψ (n + 2) :=
      numberOp_apply _ (n + 2)
    rw [ha2, norm_annihilSector_one, ha1, norm_annihilSector_one, hn2, norm_smul,
      Complex.norm_natCast, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    push_cast
    set c := ‖Ψ (n + 2)‖ ^ 2
    nlinarith [show (0 : ℝ) ≤ c from sq_nonneg _, show (0 : ℝ) ≤ n from n.cast_nonneg]
  have hs_lhs : Summable (fun n : ℕ ↦ ‖annihilOp (1 : ℂ)
      ⟨Φ, annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (annihilOp (1 : ℂ) ⟨Φ, annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩)).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  calc ∑' n : ℕ, ‖annihilOp (1 : ℂ) ⟨Φ, annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ n‖ ^ 2
    _ ≤ ∑' n : ℕ, ‖numberOp ⟨Ψ, hΨ⟩ (n + 2)‖ ^ 2 :=
        Summable.tsum_le_tsum hterm hs_lhs ((summable_nat_add_iff 2).mpr hs_n)
    _ ≤ ‖numberOp ⟨Ψ, hΨ⟩ 0‖ ^ 2 +
        (‖numberOp ⟨Ψ, hΨ⟩ 1‖ ^ 2 + ∑' n : ℕ, ‖numberOp ⟨Ψ, hΨ⟩ (n + 2)‖ ^ 2) := by
        linarith [sq_nonneg ‖numberOp ⟨Ψ, hΨ⟩ 0‖, sq_nonneg ‖numberOp ⟨Ψ, hΨ⟩ 1‖]
    _ = ∑' n : ℕ, ‖numberOp ⟨Ψ, hΨ⟩ n‖ ^ 2 := by
        rw [hs_n.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_n).tsum_eq_zero_add]

/-- Quadratic bound `‖(a†)² Ψ‖ ≤ 2 (‖N Ψ‖ + ‖Ψ‖)` for `Ψ ∈ numberOp.domain`. -/
theorem norm_createOp_createOp_le {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    ‖createOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩‖ ≤ 2 * (‖numberOp ⟨Ψ, hΨ⟩‖ + ‖Ψ‖) := by
  have hccr := annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ) hΨ
  rw [createOp_annihilOp_eq_numberOp hΨ, sub_eq_iff_eq_add] at hccr
  have heq : annihilOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩ = Ψ + numberOp ⟨Ψ, hΨ⟩ := by
    simpa using hccr
  set d := ‖createOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
    createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩‖
  set a := ‖annihilOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
    createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩‖
  set b := ‖createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩‖
  set c := ‖numberOp ⟨Ψ, hΨ⟩‖ + ‖Ψ‖
  have hsq : d ^ 2 = a ^ 2 + b ^ 2 := by
    simpa [d, a, b] using norm_sq_createOp (1 : ℂ) ⟨createOp (1 : ℂ)
      ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩, createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ⟩
  have h1 : a ≤ c := by
    simpa only [a, heq, c, add_comm ‖numberOp ⟨Ψ, hΨ⟩‖ ‖Ψ‖] using
      norm_add_le Ψ (numberOp ⟨Ψ, hΨ⟩)
  have h2 : b ≤ c := norm_createOp_le_norm_numberOp hΨ
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  change d ^ 2 ≤ (2 * c) ^ 2
  nlinarith [show (0 : ℝ) ≤ a from norm_nonneg _, show (0 : ℝ) ≤ b from norm_nonneg _]

private theorem fockDilate_symm_annihilOp_fockTrunc (r : ℝ) (K : ℕ) (Ψ : SymFock ℂ) :
    (fockDilate r).symm (annihilOp (1 : ℂ) ⟨fockDilate r (fockTrunc K Ψ),
      fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩) =
      (Real.cosh r : ℂ) • annihilOp (1 : ℂ)
          ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ -
        (Real.sinh r : ℂ) • createOp (1 : ℂ)
          ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ := by
  have hL : (⟨fockDilate r (fockTrunc K Ψ),
      fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩ : (numberOpSqrt (H := ℂ)).domain) =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ • ⟨fockDilate r (fockNumberVec n),
        fockDilate_fockNumberVec_mem_numberOpSqrt_domain r n⟩ := by ext1; simp [fockTrunc]
  have hR : (⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ :
      (numberOpSqrt (H := ℂ)).domain) =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ •
        ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ := by ext1; simp [fockTrunc]
  have h1 : annihilOp (1 : ℂ) ⟨fockDilate r (fockTrunc K Ψ),
      fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩ =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ • annihilOp (1 : ℂ)
        ⟨fockDilate r (fockNumberVec n), fockDilate_fockNumberVec_mem_numberOpSqrt_domain r n⟩ :=
    (congrArg (annihilOpLinear (1 : ℂ)) hL).trans (by simp_rw [map_sum, map_smul]; rfl)
  have h2 : annihilOp (1 : ℂ) ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ • annihilOp (1 : ℂ)
        ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ :=
    (congrArg (annihilOpLinear (1 : ℂ)) hR).trans (by simp_rw [map_sum, map_smul]; rfl)
  have h3 : createOp (1 : ℂ) ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ • createOp (1 : ℂ)
        ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩ :=
    (congrArg (createOpLinear (1 : ℂ)) hR).trans (by simp_rw [map_sum, map_smul]; rfl)
  rw [h1, h2, h3, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, fockDilate_symm_annihilOp_fockNumberVec r n, smul_sub,
    smul_comm (⟪fockNumberVec n, Ψ⟫_ℂ) (Real.cosh r : ℂ),
    smul_comm (⟪fockNumberVec n, Ψ⟫_ℂ) (Real.sinh r : ℂ)]

private theorem tendsto_annihilOp_fockTrunc (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    Tendsto (fun K ↦ annihilOp (1 : ℂ)
      ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩) atTop (𝓝 (annihilOp (1 : ℂ) Ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_fockTrunc (numberOpSqrt Ψ))).congr
    fun K ↦ ?_
  have h := norm_annihilOp_sub_eq (fockTrunc_mem_numberOpSqrt_domain K Ψ) Ψ.property
  rw [← numberOpSqrt_fockTrunc K Ψ]; exact h.symm

private theorem tendsto_createOp_fockTrunc (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    Tendsto (fun K ↦ createOp (1 : ℂ)
      ⟨fockTrunc K Ψ, fockTrunc_mem_numberOpSqrt_domain K Ψ⟩) atTop (𝓝 (createOp (1 : ℂ) Ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun K ↦ ‖annihilOp (1 : ℂ) ⟨fockTrunc K Ψ,
      fockTrunc_mem_numberOpSqrt_domain K Ψ⟩ - annihilOp (1 : ℂ) Ψ‖ ^ 2 +
      ‖fockTrunc K Ψ - (Ψ : SymFock ℂ)‖ ^ 2) atTop (𝓝 (0 ^ 2 + 0 ^ 2)) :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_annihilOp_fockTrunc Ψ)).pow 2).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_fockTrunc (Ψ : SymFock ℂ))).pow 2)
  rw [zero_pow two_ne_zero, add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h0.sqrt)
    (fun _ ↦ norm_nonneg _)
    (fun K ↦ norm_createOp_sub_le (fockTrunc_mem_numberOpSqrt_domain K Ψ) Ψ.property)

private theorem fockDilate_numberOpSqrt_limit (r : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    ∃ h : fockDilate r (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain,
      Tendsto (fun K ↦ numberOpSqrt ⟨fockDilate r (fockTrunc K Ψ),
        fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩) atTop
        (𝓝 (numberOpSqrt ⟨fockDilate r Ψ, h⟩)) := by
  have hca := ((tendsto_annihilOp_fockTrunc Ψ).const_smul (Real.cosh r : ℂ)).sub
    ((tendsto_createOp_fockTrunc Ψ).const_smul (Real.sinh r : ℂ))
  have hlim : Tendsto (fun K ↦ fockDilate r (fockTrunc K Ψ)) atTop (𝓝 (fockDilate r Ψ)) :=
    (fockDilate r).continuous.tendsto (Ψ : SymFock ℂ) |>.comp (tendsto_fockTrunc Ψ)
  have hcauchy : CauchySeq (fun K ↦ numberOpSqrt ⟨fockDilate r (fockTrunc K Ψ),
      fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hca.cauchySeq ε hε
    refine ⟨N, fun K hK M hM ↦ ?_⟩
    rw [dist_eq_norm, ← norm_annihilOp_sub_eq, ← (fockDilate r).symm.norm_map, map_sub,
      fockDilate_symm_annihilOp_fockTrunc, fockDilate_symm_annihilOp_fockTrunc, ← dist_eq_norm]
    exact hN K hK M hM
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨hdom, heq⟩ := LinearPMap.IsClosed.mem_domain_of_tendsto
    isSelfAdjoint_numberOpSqrt.isClosed
    (fun K ↦ fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ) hlim hY
  exact ⟨hdom, heq ▸ hY⟩

/-- Position dilation preserves `(numberOpSqrt (H := ℂ)).domain`. -/
theorem fockDilate_mem_numberOpSqrt_domain (r : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    fockDilate r Ψ ∈ (numberOpSqrt (H := ℂ)).domain :=
  (fockDilate_numberOpSqrt_limit r ⟨Ψ, hΨ⟩).1

private theorem tendsto_annihilOp_fockDilate_fockTrunc (r : ℝ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    Tendsto (fun K ↦ annihilOp (1 : ℂ) ⟨fockDilate r (fockTrunc K Ψ),
      fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩) atTop
      (𝓝 (annihilOp (1 : ℂ) ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩)) :=
          by
  obtain ⟨hdom, hlim⟩ := fockDilate_numberOpSqrt_limit r Ψ
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  exact hlim.congr fun K ↦ (norm_annihilOp_sub_eq
    (fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ) hdom).symm

/-- Bogoliubov identity for annihilation under position dilation:
`D(r)⁻¹ a D(r) = cosh r · a - sinh r · a†`. -/
theorem fockDilate_symm_annihilOp_fockDilate (r : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (fockDilate r).symm (annihilOp (1 : ℂ)
      ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩) =
      (Real.cosh r : ℂ) • annihilOp (1 : ℂ) Ψ - (Real.sinh r : ℂ) • createOp (1 : ℂ) Ψ := by
  have h1 := ((fockDilate r).symm.continuous.tendsto _).comp
    (tendsto_annihilOp_fockDilate_fockTrunc r Ψ)
  have h2 : Tendsto (fun K ↦ (fockDilate r).symm (annihilOp (1 : ℂ)
      ⟨fockDilate r (fockTrunc K Ψ), fockDilate_fockTrunc_mem_numberOpSqrt_domain r K Ψ⟩)) atTop
      (𝓝 ((Real.cosh r : ℂ) • annihilOp (1 : ℂ) Ψ - (Real.sinh r : ℂ) • createOp (1 : ℂ) Ψ)) := by
    simp_rw [fockDilate_symm_annihilOp_fockTrunc]
    exact ((tendsto_annihilOp_fockTrunc Ψ).const_smul (Real.cosh r : ℂ)).sub
      ((tendsto_createOp_fockTrunc Ψ).const_smul (Real.sinh r : ℂ))
  exact tendsto_nhds_unique h1 h2

/-- Bogoliubov identity for creation under position dilation:
`D(r)⁻¹ a† D(r) = cosh r · a† - sinh r · a`. -/
theorem fockDilate_symm_createOp_fockDilate (r : ℝ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (fockDilate r).symm (createOp (1 : ℂ)
      ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩) =
      (Real.cosh r : ℂ) • createOp (1 : ℂ) Ψ - (Real.sinh r : ℂ) • annihilOp (1 : ℂ) Ψ := by
  refine eq_of_inner_fockNumberVec fun n ↦ ?_
  let Φ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩
  have h1 : ⟪fockNumberVec n, (fockDilate r).symm (createOp (1 : ℂ)
      ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩)⟫_ℂ =
      ⟪fockDilate r (Φ : SymFock ℂ), createOp (1 : ℂ)
        ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩⟫_ℂ :=
    ((fockDilate r).inner_map_eq_flip (fockNumberVec n)
      (createOp (1 : ℂ) ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩)).symm
  have h2 : ⟪fockDilate r (Φ : SymFock ℂ), createOp (1 : ℂ)
      ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩⟫_ℂ =
      ⟪annihilOp (1 : ℂ) ⟨fockDilate r Φ, fockDilate_mem_numberOpSqrt_domain r Φ.property⟩,
        fockDilate r (Ψ : SymFock ℂ)⟫_ℂ :=
    (inner_annihilOp_eq_inner_createOp (1 : ℂ)
      ⟨fockDilate r Φ, fockDilate_mem_numberOpSqrt_domain r Φ.property⟩
      ⟨fockDilate r Ψ, fockDilate_mem_numberOpSqrt_domain r Ψ.property⟩).symm
  have h3 : ⟪annihilOp (1 : ℂ) ⟨fockDilate r Φ, fockDilate_mem_numberOpSqrt_domain r Φ.property⟩,
      fockDilate r (Ψ : SymFock ℂ)⟫_ℂ =
      ⟪(fockDilate r).symm (annihilOp (1 : ℂ)
        ⟨fockDilate r Φ, fockDilate_mem_numberOpSqrt_domain r Φ.property⟩), (Ψ : SymFock ℂ)⟫_ℂ := by
    rw [← (fockDilate r).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  have h4 : ⟪annihilOp (1 : ℂ) Φ, (Ψ : SymFock ℂ)⟫_ℂ =
      ⟪(Φ : SymFock ℂ), createOp (1 : ℂ) Ψ⟫_ℂ :=
    inner_annihilOp_eq_inner_createOp (1 : ℂ) Φ Ψ
  have h5 : ⟪(Φ : SymFock ℂ), annihilOp (1 : ℂ) Ψ⟫_ℂ =
      ⟪createOp (1 : ℂ) Φ, (Ψ : SymFock ℂ)⟫_ℂ := by
    simpa only [inner_conj_symm] using
      congrArg (starRingEnd ℂ) (inner_annihilOp_eq_inner_createOp (1 : ℂ) Ψ Φ)
  rw [h1, h2, h3, fockDilate_symm_annihilOp_fockDilate r Φ, inner_sub_left, inner_smul_left,
    inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, h4, ← h5,
    inner_sub_right, inner_smul_right, inner_smul_right]

/-- Position dilation preserves `(numberOp (H := ℂ)).domain`. -/
theorem fockDilate_mem_numberOp_domain (r : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    fockDilate r Ψ ∈ (numberOp (H := ℂ)).domain := by
  have hsqrt := fockDilate_mem_numberOpSqrt_domain r (numberOp_domain_le_numberOpSqrt_domain hΨ)
  refine mem_numberOp_domain_of_annihilOp_mem hsqrt ?_
  have hbog := congrArg (fockDilate r)
    (fockDilate_symm_annihilOp_fockDilate r ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩)
  rw [LinearIsometryEquiv.apply_symm_apply] at hbog
  rw [hbog]
  exact fockDilate_mem_numberOpSqrt_domain r (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ))
    (Submodule.smul_mem _ _ (createOp_mem_numberOpSqrt_domain (1 : ℂ) hΨ)))

end SymmetricFock
