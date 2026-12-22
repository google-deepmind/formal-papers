module

public import PaperLib.Geometry.SymplecticFloer.CylinderHamiltonian
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Norm

/-!
# Finite-Dimensional Fourier--Galerkin Spaces, Action Functionals, and Gradients

This module provides canonical finite-dimensional $\ell^2$-split Fourier--Galerkin coefficient
spaces, a general $C^1$ differentiation API for Galerkin integral-potential functionals, and the
complex Fourier--Galerkin loop space, symplectic quadratic form, rotated derivative, Hamiltonian
action functional, and $H^{1/2}$-weighted gradient, under standard Lean axioms.

## Main declarations

* `PaperLib.SymplecticFloer.SplitGalerkinY`, `PaperLib.SymplecticFloer.SplitGalerkinZ`,
  `PaperLib.SymplecticFloer.SplitGalerkinV`: canonical $\ell^2$-split Galerkin spaces
  $(E \times E^N) \oplus_2 E^N$ with continuous linear mode projections `splitGalerkinZeroL`,
  `splitGalerkinNegL`, `splitGalerkinPosL` and isometric equivalence `galerkinVEquivSplit`.
* `PaperLib.SymplecticFloer.hasFDerivAt_galerkinIntegral`,
  `PaperLib.SymplecticFloer.contDiff_one_galerkinIntegral`,
  `PaperLib.SymplecticFloer.fderiv_galerkinIntegral_apply`: $C^1$ differentiation under the
  integral sign for Galerkin integral-potential functionals.
* `TauCeti.GalerkinY`, `TauCeti.GalerkinZ`, `TauCeti.GalerkinV`, `TauCeti.modeCoeff`,
  `TauCeti.fromCoeffs`, `TauCeti.galerkinLoop`, `TauCeti.galerkinAction`, `TauCeti.galerkinGrad`:
  $H^{1/2}$-weighted complex Fourier--Galerkin space, action functional, and gradient.
* `PaperLib.SymplecticFloer.galerkinQuad`, `PaperLib.SymplecticFloer.galerkinRotDerivLoop`:
  canonical symplectic quadratic form and rotated loop derivative $-i \dot{x}_u$ on
  `TauCeti.GalerkinV n N`, together with Parseval, pairing, and line-derivative identities.
-/

public section

namespace PaperLib.SymplecticFloer

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace Interval

section SplitGalerkinSpace

/-- Canonical negative-and-zero Galerkin coefficient space $E \times E^N$ equipped with the
$\ell^2$ norm. -/
abbrev SplitGalerkinY (E : Type*) (N : ℕ) : Type _ :=
  WithLp 2 (E × PiLp 2 (fun _ : Fin N ↦ E))

/-- Canonical positive Galerkin coefficient space $E^N$ equipped with the $\ell^2$ norm. -/
abbrev SplitGalerkinZ (E : Type*) (N : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin N ↦ E)

/-- Canonical $\ell^2$-split finite-dimensional Galerkin space
$V_N(E) = (E \times E^N) \oplus_2 E^N$. -/
abbrev SplitGalerkinV (E : Type*) (N : ℕ) : Type _ :=
  WithLp 2 (SplitGalerkinY E N × SplitGalerkinZ E N)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear projection extracting the zero mode in `E` from `SplitGalerkinV E N`. -/
noncomputable def splitGalerkinZeroL (N : ℕ) : SplitGalerkinV E N →L[ℝ] E :=
  (WithLp.fstL 2 ℝ E (PiLp 2 fun _ : Fin N ↦ E)).comp
    (WithLp.fstL 2 ℝ (SplitGalerkinY E N) (SplitGalerkinZ E N))

/-- Continuous linear projection extracting the $k$-th negative/shifted mode ($1 \le k \le N$)
from `SplitGalerkinV E N`, returning `0` outside `[1, N]`. -/
noncomputable def splitGalerkinNegL (N k : ℕ) : SplitGalerkinV E N →L[ℝ] E :=
  if hk : 1 ≤ k ∧ k ≤ N then
    (PiLp.proj 2 (fun _ : Fin N ↦ E) ⟨k - 1, by omega⟩).comp
      ((WithLp.sndL 2 ℝ E (PiLp 2 fun _ : Fin N ↦ E)).comp
        (WithLp.fstL 2 ℝ (SplitGalerkinY E N) (SplitGalerkinZ E N)))
  else 0

/-- Continuous linear projection extracting the $k$-th positive mode ($1 \le k \le N$) from
`SplitGalerkinV E N`, returning `0` outside `[1, N]`. -/
noncomputable def splitGalerkinPosL (N k : ℕ) : SplitGalerkinV E N →L[ℝ] E :=
  if hk : 1 ≤ k ∧ k ≤ N then
    (PiLp.proj 2 (fun _ : Fin N ↦ E) ⟨k - 1, by omega⟩).comp
      (WithLp.sndL 2 ℝ (SplitGalerkinY E N) (SplitGalerkinZ E N))
  else 0

/-- Pointwise evaluation of `splitGalerkinZeroL`. -/
lemma splitGalerkinZeroL_apply (N : ℕ) (u : SplitGalerkinV E N) :
    splitGalerkinZeroL N u = WithLp.fst (WithLp.fst u) := by
  rfl

/-- Evaluation of `splitGalerkinNegL N k u` for `k ∈ [1, N]`. -/
lemma splitGalerkinNegL_of_mem {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (u : SplitGalerkinV E N) :
    splitGalerkinNegL N k u =
      (WithLp.snd (WithLp.fst u))
        ⟨k - 1, by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega⟩ := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  simp [splitGalerkinNegL, h1, hN]

/-- Vanishing of `splitGalerkinNegL N k u` outside `[1, N]`. -/
lemma splitGalerkinNegL_of_not_mem {N k : ℕ} (hk : k ∉ Finset.Icc 1 N) (u : SplitGalerkinV E N) :
    splitGalerkinNegL N k u = 0 := by
  simp only [Finset.mem_Icc] at hk
  simp [splitGalerkinNegL, hk]

/-- Evaluation of `splitGalerkinPosL N k u` for `k ∈ [1, N]`. -/
lemma splitGalerkinPosL_of_mem {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (u : SplitGalerkinV E N) :
    splitGalerkinPosL N k u =
      (WithLp.snd u) ⟨k - 1, by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega⟩ := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  simp [splitGalerkinPosL, h1, hN]

/-- Vanishing of `splitGalerkinPosL N k u` outside `[1, N]`. -/
lemma splitGalerkinPosL_of_not_mem {N k : ℕ} (hk : k ∉ Finset.Icc 1 N) (u : SplitGalerkinV E N) :
    splitGalerkinPosL N k u = 0 := by
  simp only [Finset.mem_Icc] at hk
  simp [splitGalerkinPosL, hk]

omit [NormedSpace ℝ E] in
/-- Expansion of the squared $\ell^2$ norm on `SplitGalerkinV E N`. -/
lemma norm_sq_splitGalerkinV (N : ℕ) (u : SplitGalerkinV E N) :
    ‖u‖ ^ 2 = ‖WithLp.fst (WithLp.fst u)‖ ^ 2 +
      (∑ i : Fin N, ‖(WithLp.snd (WithLp.fst u)) i‖ ^ 2) +
      ∑ i : Fin N, ‖(WithLp.snd u) i‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

/-- Finite-dimensionality of `SplitGalerkinY E N` over `ℝ`. -/
lemma finiteDimensional_splitGalerkinY [FiniteDimensional ℝ E] (N : ℕ) :
    FiniteDimensional ℝ (SplitGalerkinY E N) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (PiLp 2 fun _ : Fin N ↦ E)).symm.toLinearEquiv
    |>.finiteDimensional

/-- Finite-dimensionality of `SplitGalerkinZ E N` over `ℝ`. -/
lemma finiteDimensional_splitGalerkinZ [FiniteDimensional ℝ E] (N : ℕ) :
    FiniteDimensional ℝ (SplitGalerkinZ E N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm.toLinearEquiv.finiteDimensional

/-- Finite-dimensionality of `SplitGalerkinV E N` over `ℝ`. -/
lemma finiteDimensional_splitGalerkinV [FiniteDimensional ℝ E] (N : ℕ) :
    FiniteDimensional ℝ (SplitGalerkinV E N) := by
  have := finiteDimensional_splitGalerkinY (E := E) N
  have := finiteDimensional_splitGalerkinZ (E := E) N
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (SplitGalerkinY E N)
    (SplitGalerkinZ E N)).symm.toLinearEquiv.finiteDimensional

end SplitGalerkinSpace

section GalerkinIntegral

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma continuous_galerkinEval_uncurry {γ₀ : ℝ → W} (hγ₀ : Continuous γ₀)
    {L : ℝ → V →L[ℝ] W} (hL : Continuous L) :
    Continuous (fun p : V × ℝ ↦ γ₀ p.2 + L p.2 p.1) :=
  (hγ₀.comp continuous_snd).add ((hL.comp continuous_snd).clm_apply continuous_fst)

private lemma continuous_galerkinIntegrandFDeriv {G : W → ℝ} (hG : ContDiff ℝ 1 G)
    {γ₀ : ℝ → W} (hγ₀ : Continuous γ₀) {L : ℝ → V →L[ℝ] W} (hL : Continuous L) :
    Continuous (fun p : V × ℝ ↦ (fderiv ℝ G (γ₀ p.2 + L p.2 p.1)).comp (L p.2)) :=
  ((ContinuousLinearMap.compL ℝ V W ℝ).continuous.comp
    ((hG.continuous_fderiv one_ne_zero).comp (continuous_galerkinEval_uncurry hγ₀ hL))).clm_apply
    (hL.comp continuous_snd)

/-- Differentiation under the integral sign for a Galerkin integral-potential functional
$u \mapsto \int_0^1 G(\gamma_0(t) + L(t) u)\,dt$ with $C^1$ potential $G \colon W \to \mathbb{R}$,
continuous base path $\gamma_0 \colon \mathbb{R} \to W$, and continuous evaluation family
$L \colon \mathbb{R} \to (V \to_L W)$. -/
theorem hasFDerivAt_galerkinIntegral
    {G : W → ℝ} (hG : ContDiff ℝ 1 G)
    {γ₀ : ℝ → W} (hγ₀ : Continuous γ₀)
    {L : ℝ → V →L[ℝ] W} (hL : Continuous L) (u₀ : V) :
    HasFDerivAt (fun u : V ↦ ∫ t in (0 : ℝ)..1, G (γ₀ t + L t u))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ G (γ₀ t + L t u₀)).comp (L t)) u₀ := by
  have hcomp : ∀ (u : V) (t : ℝ),
      HasFDerivAt (fun v : V ↦ G (γ₀ t + L t v))
        ((fderiv ℝ G (γ₀ t + L t u)).comp (L t)) u := fun u t ↦
    ((hG.differentiable one_ne_zero (γ₀ t + L t u)).hasFDerivAt).comp u
      (((hasFDerivAt_const (γ₀ t) u).fun_add (L t).hasFDerivAt).congr_fderiv (zero_add _))
  have hfderiv_eq : ∀ (u : V) (t : ℝ),
      fderiv ℝ (fun v : V ↦ G (γ₀ t + L t v)) u =
        (fderiv ℝ G (γ₀ t + L t u)).comp (L t) := fun u t ↦ (hcomp u t).fderiv
  have h1 : ContinuousOn (Function.uncurry fun u t ↦ G (γ₀ t + L t u))
      (Set.univ ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (hG.continuous.comp (continuous_galerkinEval_uncurry hγ₀ hL)).continuousOn
  have h3 : ContinuousOn
      (fun p : V × ℝ ↦ fderiv ℝ (fun v : V ↦ G (γ₀ p.2 + L p.2 v)) p.1)
      (Set.univ ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have heq : (fun p : V × ℝ ↦ fderiv ℝ (fun v : V ↦ G (γ₀ p.2 + L p.2 v)) p.1) =
        fun p ↦ (fderiv ℝ G (γ₀ p.2 + L p.2 p.1)).comp (L p.2) := by
      ext p δ
      exact congrArg (fun M ↦ M δ) (hfderiv_eq p.1 p.2)
    rw [heq]
    exact (continuous_galerkinIntegrandFDeriv hG hγ₀ hL).continuousOn
  simpa [hfderiv_eq] using intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (x₀ := u₀) Filter.univ_mem h1
    (fun t _ v _ ↦ (hcomp v t).differentiableAt.differentiableWithinAt) h3

/-- $C^1$ regularity of the Galerkin integral-potential functional
$u \mapsto \int_0^1 G(\gamma_0(t) + L(t) u)\,dt$. -/
theorem contDiff_one_galerkinIntegral
    {G : W → ℝ} (hG : ContDiff ℝ 1 G)
    {γ₀ : ℝ → W} (hγ₀ : Continuous γ₀)
    {L : ℝ → V →L[ℝ] W} (hL : Continuous L) :
    ContDiff ℝ 1 (fun u : V ↦ ∫ t in (0 : ℝ)..1, G (γ₀ t + L t u)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_galerkinIntegral hG hγ₀ hL u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun u : V ↦ ∫ t in (0 : ℝ)..1, G (γ₀ t + L t u)) =
      fun u ↦ ∫ t in (0 : ℝ)..1, (fderiv ℝ G (γ₀ t + L t u)).comp (L t) from by
    ext u δ
    exact congrArg (fun M ↦ M δ) (hasFDerivAt_galerkinIntegral hG hγ₀ hL u).fderiv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_galerkinIntegrandFDeriv hG hγ₀ hL) 0 1

/-- Directional Fréchet derivative formula for the Galerkin integral-potential functional
$u \mapsto \int_0^1 G(\gamma_0(t) + L(t) u)\,dt$. -/
theorem fderiv_galerkinIntegral_apply
    {G : W → ℝ} (hG : ContDiff ℝ 1 G)
    {γ₀ : ℝ → W} (hγ₀ : Continuous γ₀)
    {L : ℝ → V →L[ℝ] W} (hL : Continuous L) (u₀ δ : V) :
    fderiv ℝ (fun u : V ↦ ∫ t in (0 : ℝ)..1, G (γ₀ t + L t u)) u₀ δ =
      ∫ t in (0 : ℝ)..1, fderiv ℝ G (γ₀ t + L t u₀) (L t δ) := by
  rw [(hasFDerivAt_galerkinIntegral hG hγ₀ hL u₀).fderiv]
  have hcont : Continuous (fun t : ℝ ↦ (fderiv ℝ G (γ₀ t + L t u₀)).comp (L t)) :=
    (continuous_galerkinIntegrandFDeriv hG hγ₀ hL).comp (continuous_const.prodMk continuous_id)
  change (ContinuousLinearMap.apply ℝ ℝ δ)
    (∫ t in (0 : ℝ)..1, (fderiv ℝ G (γ₀ t + L t u₀)).comp (L t)) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ δ).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
  rfl

end GalerkinIntegral

end PaperLib.SymplecticFloer

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace Interval

section GalerkinSpace

/-- Non-positive Fourier modes $k \in \{-N, \dots, 0\}$ in $\mathbb{C}^n$ with $H^{1/2}$
weights. -/
abbrev GalerkinY (n N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (N + 1) × Fin n × Fin 2)

/-- Positive Fourier modes $k \in \{1, \dots, N\}$ in $\mathbb{C}^n$ with $H^{1/2}$ weights. -/
abbrev GalerkinZ (n N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N × Fin n × Fin 2)

/-- The finite-dimensional Galerkin space $V_N = Y_N \oplus_2 Z_N$ endowed with the $\ell^2$
product inner product. -/
abbrev GalerkinV (n N : ℕ) : Type :=
  WithLp 2 (GalerkinY n N × GalerkinZ n N)

/-- The $H^{1/2}$ weight $w_k = 1$ for $k = 0$ and $w_k = 2\pi |k|$ for $k \neq 0$. -/
noncomputable def galerkinWeight (k : ℤ) : ℝ :=
  if k = 0 then 1 else 2 * Real.pi * |(k : ℝ)|

@[simp]
lemma galerkinWeight_zero : galerkinWeight 0 = 1 := by
  simp [galerkinWeight]

lemma galerkinWeight_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    galerkinWeight k = 2 * Real.pi * |(k : ℝ)| := by
  simp [galerkinWeight, hk]

lemma galerkinWeight_pos (k : ℤ) : 0 < galerkinWeight k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [galerkinWeight_of_ne_zero hk]
    have hka : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    positivity

lemma one_le_galerkinWeight (k : ℤ) : 1 ≤ galerkinWeight k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [galerkinWeight_of_ne_zero hk]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have hcast : ((1 : ℤ) : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using hcast
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith

lemma galerkinWeight_pos_nat (m : ℕ) :
    galerkinWeight ((m : ℤ) + 1) = 2 * Real.pi * ((m : ℝ) + 1) := by
  have hne : (m : ℤ) + 1 ≠ 0 := by omega
  rw [galerkinWeight_of_ne_zero hne]
  have hnn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hcast : (((m : ℤ) + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rw [hcast, abs_of_nonneg hnn]

private lemma icc_eq_union_neg_pos (N : ℕ) :
    Finset.Icc (-(N : ℤ)) (N : ℤ) =
      Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private lemma disjoint_icc_neg_pos (N : ℕ) :
    Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Finset.mem_Icc] at hk1 hk2
  omega

/-- Extraction of the $k$-th complex Fourier coefficient from an element of `GalerkinV n N`. -/
noncomputable def modeCoeff (n N : ℕ) (k : ℤ) :
    GalerkinV n N →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        if h1 : -(N : ℤ) ≤ k ∧ k ≤ 0 then
          let i : Fin (N + 1) := ⟨(-k).toNat, by omega⟩
          let s : ℝ := (Real.sqrt (galerkinWeight k))⁻¹
          WithLp.toLp 2 fun j : Fin n ↦
            ⟨s * WithLp.fst u (i, j, 0), s * WithLp.fst u (i, j, 1)⟩
        else if h2 : 1 ≤ k ∧ k ≤ (N : ℤ) then
          let m : Fin N := ⟨(k - 1).toNat, by omega⟩
          let s : ℝ := (Real.sqrt (galerkinWeight k))⁻¹
          WithLp.toLp 2 fun j : Fin n ↦
            ⟨s * WithLp.snd u (m, j, 0), s * WithLp.snd u (m, j, 1)⟩
        else 0
      map_add' := fun u v ↦ by
        split_ifs with h1 h2
        · ext j; exact Complex.ext (by simp [mul_add]) (by simp [mul_add])
        · ext j; exact Complex.ext (by simp [mul_add]) (by simp [mul_add])
        · simp
      map_smul' := fun a u ↦ by
        split_ifs with h1 h2
        · ext j
          exact Complex.ext (by simp [Complex.real_smul]; ring) (by simp [Complex.real_smul]; ring)
        · ext j
          exact Complex.ext (by simp [Complex.real_smul]; ring) (by simp [Complex.real_smul]; ring)
        · simp }

lemma modeCoeff_eq_zero_of_not_mem {n N : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) (u : GalerkinV n N) :
    modeCoeff n N k u = 0 := by
  simp only [Finset.mem_Icc] at hk
  have h1 : ¬(-(N : ℤ) ≤ k ∧ k ≤ 0) := by omega
  have h2 : ¬(1 ≤ k ∧ k ≤ (N : ℤ)) := by omega
  simp [modeCoeff, h1, h2]

lemma modeCoeff_neg_apply {n N : ℕ} (i : Fin (N + 1)) (u : GalerkinV n N) (j : Fin n) :
    modeCoeff n N (-(i.val : ℤ)) u j =
      ⟨(Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ * WithLp.fst u (i, j, 0),
       (Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ * WithLp.fst u (i, j, 1)⟩ := by
  have h1 : -(N : ℤ) ≤ -(i.val : ℤ) ∧ -(i.val : ℤ) ≤ 0 := ⟨by omega, by omega⟩
  simp [modeCoeff, h1]

lemma modeCoeff_pos_apply {n N : ℕ} (m : Fin N) (u : GalerkinV n N) (j : Fin n) :
    modeCoeff n N ((m.val : ℤ) + 1) u j =
      ⟨(Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 0),
       (Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 1)⟩ := by
  have h1 : ¬(-(N : ℤ) ≤ (m.val : ℤ) + 1 ∧ (m.val : ℤ) + 1 ≤ 0) := by omega
  have h2 : 1 ≤ (m.val : ℤ) + 1 ∧ (m.val : ℤ) + 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
  have hm : (⟨(((m.val : ℤ) + 1) - 1).toNat, by omega⟩ : Fin N) = m := by
    ext; simp
  rw [modeCoeff]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right h1, dite_eq_left h2, WithLp.ofLp_toLp, hm]

lemma modeCoeff_eq_zero_of_fst_zero {n N : ℕ} {k : ℤ} {u : GalerkinV n N}
    (hfst : WithLp.fst u = 0) (hk : k ≤ 0) : modeCoeff n N k u = 0 := by
  by_cases hlo : -(N : ℤ) ≤ k
  · have h1 : -(N : ℤ) ≤ k ∧ k ≤ 0 := ⟨hlo, hk⟩
    ext j
    exact Complex.ext (by simp [modeCoeff, h1, hfst]) (by simp [modeCoeff, h1, hfst])
  · exact modeCoeff_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega) u

lemma modeCoeff_eq_zero_of_snd_zero {n N : ℕ} {k : ℤ} {u : GalerkinV n N}
    (hsnd : WithLp.snd u = 0) (hk : 1 ≤ k) : modeCoeff n N k u = 0 := by
  by_cases hhi : k ≤ (N : ℤ)
  · have h1 : ¬(-(N : ℤ) ≤ k ∧ k ≤ 0) := by omega
    have h2 : 1 ≤ k ∧ k ≤ (N : ℤ) := ⟨hk, hhi⟩
    ext j
    exact Complex.ext (by simp [modeCoeff, h1, h2, hsnd]) (by simp [modeCoeff, h1, h2, hsnd])
  · exact modeCoeff_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega) u

/-- Reconstruction of an element of `GalerkinV n N` from a sequence of complex Fourier
coefficients. -/
noncomputable def fromCoeffs (n N : ℕ) (b : ℤ → EuclideanSpace ℂ (Fin n)) : GalerkinV n N :=
  WithLp.toLp 2
    (WithLp.toLp 2 fun p : Fin (N + 1) × Fin n × Fin 2 ↦
      let k : ℤ := -(p.1.val : ℤ)
      Real.sqrt (galerkinWeight k) *
        if p.2.2 = 0 then (b k p.2.1).re else (b k p.2.1).im,
     WithLp.toLp 2 fun p : Fin N × Fin n × Fin 2 ↦
      let k : ℤ := (p.1.val : ℤ) + 1
      Real.sqrt (galerkinWeight k) *
        if p.2.2 = 0 then (b k p.2.1).re else (b k p.2.1).im)

@[simp]
lemma modeCoeff_fromCoeffs {n N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (b : ℤ → EuclideanSpace ℂ (Fin n)) :
    modeCoeff n N k (fromCoeffs n N b) = b k := by
  simp only [Finset.mem_Icc] at hk
  have hw_pos : 0 < Real.sqrt (galerkinWeight k) := Real.sqrt_pos.mpr (galerkinWeight_pos k)
  by_cases hk0 : k ≤ 0
  · let i : Fin (N + 1) := ⟨(-k).toNat, by omega⟩
    have hki : -(i.val : ℤ) = k := by dsimp [i]; omega
    ext j
    rw [← hki, modeCoeff_neg_apply]
    exact Complex.ext
      (by simp [fromCoeffs, hki, inv_mul_cancel_left₀ hw_pos.ne'])
      (by simp [fromCoeffs, hki, inv_mul_cancel_left₀ hw_pos.ne'])
  · let m : Fin N := ⟨(k - 1).toNat, by omega⟩
    have hkm : (m.val : ℤ) + 1 = k := by dsimp [m]; omega
    ext j
    rw [← hkm, modeCoeff_pos_apply]
    exact Complex.ext
      (by simp [fromCoeffs, hkm, inv_mul_cancel_left₀ hw_pos.ne'])
      (by simp [fromCoeffs, hkm, inv_mul_cancel_left₀ hw_pos.ne'])

@[simp]
lemma fromCoeffs_modeCoeff {n N : ℕ} (u : GalerkinV n N) :
    fromCoeffs n N (fun k ↦ modeCoeff n N k u) = u := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext ⟨i, j, c⟩
    have hw_pos : 0 < Real.sqrt (galerkinWeight (-(i.val : ℤ))) :=
      Real.sqrt_pos.mpr (galerkinWeight_pos _)
    fin_cases c
    · simp [fromCoeffs, modeCoeff_neg_apply, mul_inv_cancel_left₀ hw_pos.ne']
    · simp [fromCoeffs, modeCoeff_neg_apply, mul_inv_cancel_left₀ hw_pos.ne']
  · ext ⟨m, j, c⟩
    have hw_pos : 0 < Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)) :=
      Real.sqrt_pos.mpr (galerkinWeight_pos _)
    fin_cases c
    · simp [fromCoeffs, modeCoeff_pos_apply, mul_inv_cancel_left₀ hw_pos.ne']
    · simp [fromCoeffs, modeCoeff_pos_apply, mul_inv_cancel_left₀ hw_pos.ne']

lemma galerkinV_ext_modeCoeff {n N : ℕ} {u v : GalerkinV n N}
    (h : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), modeCoeff n N k u = modeCoeff n N k v) :
    u = v := by
  rw [← fromCoeffs_modeCoeff u, ← fromCoeffs_modeCoeff v]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · ext ⟨i, j, c⟩
    have hmem : -(i.val : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    simp [fromCoeffs, h _ hmem]
  · ext ⟨m, j, c⟩
    have hmem : (m.val : ℤ) + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    simp [fromCoeffs, h _ hmem]

/-- Insertion of a single complex Fourier mode $k$ into `GalerkinV n N` as a continuous
$\mathbb{R}$-linear map. -/
noncomputable def modeInsert (n N : ℕ) (k : ℤ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] GalerkinV n N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ fromCoeffs n N (fun l ↦ if l = k then v else 0)
      map_add' := fun v₁ v₂ ↦ by
        apply galerkinV_ext_modeCoeff
        intro l hl
        simp only [map_add, modeCoeff_fromCoeffs hl]
        split_ifs <;> simp
      map_smul' := fun a v ↦ by
        apply galerkinV_ext_modeCoeff
        intro l hl
        simp only [RingHom.id_apply, map_smul, modeCoeff_fromCoeffs hl]
        split_ifs <;> simp }

lemma fromCoeffs_eq_sum_modeInsert {n N : ℕ} (b : ℤ → EuclideanSpace ℂ (Fin n)) :
    fromCoeffs n N b = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), modeInsert n N k (b k) := by
  apply galerkinV_ext_modeCoeff
  intro l hl
  rw [modeCoeff_fromCoeffs hl, map_sum]
  rw [Finset.sum_eq_single l]
  · simp [modeInsert, modeCoeff_fromCoeffs hl]
  · intro k _ hkl
    simp [modeInsert, modeCoeff_fromCoeffs hl, Ne.symm hkl]
  · intro hnot
    exact absurd hl hnot

lemma inner_galerkinY {n N : ℕ} (u v : GalerkinV n N) :
    ⟪WithLp.fst u, WithLp.fst v⟫_ℝ =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) 0,
        galerkinWeight k * realInnerC (modeCoeff n N k u) (modeCoeff n N k v) := by
  have hsum_fin :
      ⟪WithLp.fst u, WithLp.fst v⟫_ℝ =
        ∑ i : Fin (N + 1),
          galerkinWeight (-(i.val : ℤ)) *
            realInnerC (modeCoeff n N (-(i.val : ℤ)) u) (modeCoeff n N (-(i.val : ℤ)) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, star_trivial]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ ↦ Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [realInnerC_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, modeCoeff_neg_apply, modeCoeff_neg_apply]
    have hw_pos : 0 < galerkinWeight (-(i.val : ℤ)) := galerkinWeight_pos _
    have hsq : galerkinWeight (-(i.val : ℤ)) *
        ((Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ *
          (Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹) = 1 := by
      have hsr : Real.sqrt (galerkinWeight (-(i.val : ℤ))) *
          Real.sqrt (galerkinWeight (-(i.val : ℤ))) = galerkinWeight (-(i.val : ℤ)) :=
        Real.mul_self_sqrt hw_pos.le
      rw [← mul_inv, hsr, mul_inv_cancel₀ hw_pos.ne']
    have halg :
        galerkinWeight (-(i.val : ℤ)) *
          ((Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ * WithLp.fst u (i, j, 0) *
            ((Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ * WithLp.fst v (i, j, 0)) +
           (Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ * WithLp.fst u (i, j, 1) *
            ((Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ * WithLp.fst v (i, j, 1))) =
        (galerkinWeight (-(i.val : ℤ)) *
          ((Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹ *
            (Real.sqrt (galerkinWeight (-(i.val : ℤ))))⁻¹)) *
          (WithLp.fst v (i, j, 0) * WithLp.fst u (i, j, 0) +
           WithLp.fst v (i, j, 1) * WithLp.fst u (i, j, 1)) := by ring
    dsimp only
    rw [halg, hsq, one_mul]
  rw [hsum_fin]
  refine Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ -(i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨(-k).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro _ _; rfl

lemma inner_galerkinZ {n N : ℕ} (u v : GalerkinV n N) :
    ⟪WithLp.snd u, WithLp.snd v⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 (N : ℤ),
        galerkinWeight k * realInnerC (modeCoeff n N k u) (modeCoeff n N k v) := by
  have hsum_fin :
      ⟪WithLp.snd u, WithLp.snd v⟫_ℝ =
        ∑ m : Fin N,
          galerkinWeight ((m.val : ℤ) + 1) *
            realInnerC (modeCoeff n N ((m.val : ℤ) + 1) u) (modeCoeff n N ((m.val : ℤ) + 1) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, star_trivial]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun m _ ↦ Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [realInnerC_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, modeCoeff_pos_apply, modeCoeff_pos_apply]
    have hw_pos : 0 < galerkinWeight ((m.val : ℤ) + 1) := galerkinWeight_pos _
    have hsq : galerkinWeight ((m.val : ℤ) + 1) *
        ((Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ *
          (Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹) = 1 := by
      have hsr : Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)) *
          Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)) = galerkinWeight ((m.val : ℤ) + 1) :=
        Real.mul_self_sqrt hw_pos.le
      rw [← mul_inv, hsr, mul_inv_cancel₀ hw_pos.ne']
    have halg :
        galerkinWeight ((m.val : ℤ) + 1) *
          ((Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 0) *
            ((Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ * WithLp.snd v (m, j, 0)) +
           (Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ * WithLp.snd u (m, j, 1) *
            ((Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ * WithLp.snd v (m, j, 1))) =
        (galerkinWeight ((m.val : ℤ) + 1) *
          ((Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹ *
            (Real.sqrt (galerkinWeight ((m.val : ℤ) + 1)))⁻¹)) *
          (WithLp.snd v (m, j, 0) * WithLp.snd u (m, j, 0) +
           WithLp.snd v (m, j, 1) * WithLp.snd u (m, j, 1)) := by ring
    dsimp only
    rw [halg, hsq, one_mul]
  rw [hsum_fin]
  refine Finset.sum_bij (fun (m : Fin N) _ ↦ (m.val : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro m _; simp only [Finset.mem_Icc]; omega
  · intro m₁ _ m₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro _ _; rfl

lemma inner_galerkinV {n N : ℕ} (u v : GalerkinV n N) :
    ⟪u, v⟫_ℝ =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        galerkinWeight k * realInnerC (modeCoeff n N k u) (modeCoeff n N k v) := by
  rw [WithLp.prod_inner_apply]
  change ⟪WithLp.fst u, WithLp.fst v⟫_ℝ + ⟪WithLp.snd u, WithLp.snd v⟫_ℝ = _
  rw [inner_galerkinY, inner_galerkinZ, icc_eq_union_neg_pos,
    Finset.sum_union (disjoint_icc_neg_pos N)]

lemma norm_sq_galerkinY {n N : ℕ} (u : GalerkinV n N) :
    ‖WithLp.fst u‖ ^ 2 =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) 0, galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (WithLp.fst u)
  rw [← h, inner_galerkinY]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [realInnerC_self]

lemma norm_sq_galerkinZ {n N : ℕ} (u : GalerkinV n N) :
    ‖WithLp.snd u‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 (N : ℤ), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (WithLp.snd u)
  rw [← h, inner_galerkinZ]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [realInnerC_self]

lemma norm_sq_galerkinZ_fin {n N : ℕ} (u : GalerkinV n N) :
    ‖WithLp.snd u‖ ^ 2 =
      ∑ m : Fin N, 2 * Real.pi * ((m.val : ℝ) + 1) * ‖modeCoeff n N ((m.val : ℤ) + 1) u‖ ^ 2 := by
  rw [norm_sq_galerkinZ]
  symm
  refine Finset.sum_bij (fun (m : Fin N) _ ↦ (m.val : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro m _; simp only [Finset.mem_Icc]; omega
  · intro m₁ _ m₂ _ h; ext; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro m _
    rw [galerkinWeight_pos_nat]

lemma norm_sq_galerkinV {n N : ℕ} (u : GalerkinV n N) :
    ‖u‖ ^ 2 =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [← h, inner_galerkinV]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [realInnerC_self]

lemma norm_modeCoeff_le {n N : ℕ} (k : ℤ) (u : GalerkinV n N) :
    ‖modeCoeff n N k u‖ ≤ ‖u‖ := by
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · have hsq : ‖modeCoeff n N k u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_galerkinV]
      have h1 : ‖modeCoeff n N k u‖ ^ 2 ≤ galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
        nlinarith [one_le_galerkinWeight k, sq_nonneg ‖modeCoeff n N k u‖]
      exact h1.trans (Finset.single_le_sum
        (f := fun l : ℤ ↦ galerkinWeight l * ‖modeCoeff n N l u‖ ^ 2)
        (fun l _ ↦ mul_nonneg (galerkinWeight_pos l).le (sq_nonneg _)) hk)
    exact le_of_sq_le_sq hsq (norm_nonneg u)
  · rw [modeCoeff_eq_zero_of_not_mem hk, norm_zero]
    exact norm_nonneg u

end GalerkinSpace

section GalerkinLoop

/-- The trigonometric loop $x_u(t) = z_0 + \sum_{k = -N}^N e^{2\pi i k t} u_k$. -/
noncomputable def galerkinLoop {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) : EuclideanSpace ℂ (Fin n) :=
  z₀ + ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u

lemma galerkinLoop_def {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop z₀ u t =
      z₀ + ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u := by rfl

/-- Total Fourier coefficients of `galerkinLoop z₀ u`, shifting mode $0$ by $z_0$. -/
noncomputable def totalCoeff {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (k : ℤ) : EuclideanSpace ℂ (Fin n) :=
  if k = 0 then z₀ + modeCoeff n N 0 u else modeCoeff n N k u

@[simp]
lemma totalCoeff_zero {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    totalCoeff z₀ u 0 = z₀ + modeCoeff n N 0 u := by
  simp [totalCoeff]

@[simp]
lemma totalCoeff_of_ne_zero {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N)
    {k : ℤ} (hk : k ≠ 0) :
    totalCoeff z₀ u k = modeCoeff n N k u := by
  simp [totalCoeff, hk]

lemma totalCoeff_eq_zero_of_gt {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) {k : ℤ} (hk : (N : ℤ) < |k|) :
    totalCoeff z₀ u k = 0 := by
  have hk0 : k ≠ 0 := by
    intro h0; subst h0; simp at hk; omega
  have hnot : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    rw [lt_abs] at hk
    omega
  simp [totalCoeff, hk0, modeCoeff_eq_zero_of_not_mem hnot]

lemma galerkinLoop_eq_sum_totalCoeff {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop z₀ u t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • totalCoeff z₀ u k := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [galerkinLoop, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
  simp only [totalCoeff, ↓reduceIte, fourierExp_zero_freq, one_smul]
  rw [add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
  simp [hne]

/-- The linear evaluation map $u \mapsto \sum_{k=-N}^N e^{2\pi i k t} u_k$. -/
noncomputable def galerkinEvalCLM (n N : ℕ) (t : ℝ) :
    GalerkinV n N →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u
      map_add' := fun u v ↦ by
        simp [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        simp only [RingHom.id_apply, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_comm] }

lemma galerkinLoop_eq_add_evalCLM {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop z₀ u t = z₀ + galerkinEvalCLM n N t u := by
  simp [galerkinLoop, galerkinEvalCLM]

lemma norm_galerkinEvalCLM_le (n N : ℕ) (t : ℝ) :
    ‖galerkinEvalCLM n N t‖ ≤ (2 * N + 1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  dsimp [galerkinEvalCLM]
  calc
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierExp k t • modeCoeff n N k u‖
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖fourierExp k t • modeCoeff n N k u‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖modeCoeff n N k u‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, norm_fourierExp, one_mul]
    _ ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖u‖ :=
        Finset.sum_le_sum fun k _ ↦ norm_modeCoeff_le k u
    _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * ‖u‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * N + 1 : ℝ) * ‖u‖ := by
        congr 1
        rw [Int.card_Icc]
        have h : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by omega
        rw [h, Int.toNat_natCast]
        push_cast
        ring

lemma contDiff_fourierExp (k : ℤ) : ContDiff ℝ ∞ (fourierExp k) := by
  have heq : fourierExp k = fun t : ℝ ↦
      Complex.exp (((2 : ℂ) * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ)) := by
    ext t
    rw [fourierExp_def]
  rw [heq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma contDiff_galerkinLoop_uncurry {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) :
    ContDiff ℝ ∞ (fun p : GalerkinV n N × ℝ ↦ galerkinLoop z₀ p.1 p.2) := by
  unfold galerkinLoop
  refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
  exact ((contDiff_fourierExp k).comp contDiff_snd).smul
    ((modeCoeff n N k).contDiff.comp contDiff_fst)

lemma continuous_galerkinLoop {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    Continuous (galerkinLoop z₀ u) :=
  (contDiff_galerkinLoop_uncurry z₀).continuous.comp (continuous_const.prodMk continuous_id)

private lemma continuous_galerkinEvalCLM (n N : ℕ) : Continuous (galerkinEvalCLM n N) := by
  let smulOp : ℂ →L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ c • v
            map_add' := fun _ _ ↦ smul_add _ _ _
            map_smul' := fun a v ↦ (smul_comm a c v).symm }
        map_add' := fun c₁ c₂ ↦ by
          apply ContinuousLinearMap.ext; intro v; exact add_smul c₁ c₂ v
        map_smul' := fun a c ↦ by
          apply ContinuousLinearMap.ext; intro v; exact smul_assoc a c v }
  have heq : galerkinEvalCLM n N =
      fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (smulOp (fourierExp k t)).comp (modeCoeff n N k) := by
    ext t v
    simp [galerkinEvalCLM, smulOp]
  rw [heq]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have hmul : Continuous (fun t : ℝ ↦ smulOp (fourierExp k t)) :=
    smulOp.continuous.comp (continuous_fourierExp k)
  exact ((ContinuousLinearMap.compL ℝ (GalerkinV n N) (EuclideanSpace ℂ (Fin n))
    (EuclideanSpace ℂ (Fin n))).flip (modeCoeff n N k)).continuous.comp hmul

lemma firstProjCLM_complex_smul {n : ℕ} [NeZero n] (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    firstProjCLM n (c • v) = c • firstProjCLM n v := by
  ext j
  by_cases hj : j = 0 <;> simp [hj]

lemma restProjCLM_complex_smul {n : ℕ} [NeZero n] (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    restProjCLM n (c • v) = c • restProjCLM n v := by
  ext j
  by_cases hj : j = 0 <;> simp [hj]

lemma integral_firstSq_galerkinLoop {n N : ℕ} [NeZero n]
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, firstSq (galerkinLoop z₀ u t) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstSq (totalCoeff z₀ u k) := by
  have hpt : ∀ t : ℝ,
      firstSq (galerkinLoop z₀ u t) =
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fourierExp k t • firstProjCLM n (totalCoeff z₀ u k)‖ ^ 2 := by
    intro t
    rw [← norm_sq_firstProjCLM (n := n), galerkinLoop_eq_sum_totalCoeff, map_sum]
    have hsum :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstProjCLM n (fourierExp k t • totalCoeff z₀ u k) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            fourierExp k t • firstProjCLM n (totalCoeff z₀ u k) :=
      Finset.sum_congr rfl fun k _ ↦ firstProjCLM_complex_smul _ _
    rw [hsum]
  simp_rw [hpt]
  rw [integral_norm_sq_trigPoly]
  refine Finset.sum_congr rfl fun k _ ↦ norm_sq_firstProjCLM (n := n) _

lemma integral_restSq_galerkinLoop {n N : ℕ} [NeZero n]
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, restSq (galerkinLoop z₀ u t) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restSq (totalCoeff z₀ u k) := by
  have hpt : ∀ t : ℝ,
      restSq (galerkinLoop z₀ u t) =
        ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fourierExp k t • restProjCLM n (totalCoeff z₀ u k)‖ ^ 2 := by
    intro t
    rw [← norm_sq_restProjCLM (n := n), galerkinLoop_eq_sum_totalCoeff, map_sum]
    have hsum :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restProjCLM n (fourierExp k t • totalCoeff z₀ u k) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            fourierExp k t • restProjCLM n (totalCoeff z₀ u k) :=
      Finset.sum_congr rfl fun k _ ↦ restProjCLM_complex_smul _ _
    rw [hsum]
  simp_rw [hpt]
  rw [integral_norm_sq_trigPoly]
  refine Finset.sum_congr rfl fun k _ ↦ norm_sq_restProjCLM (n := n) _

end GalerkinLoop

section ActionAndGradient

/-- The finite-dimensional Galerkin Hamiltonian action functional
$\Phi_N(u) = \sum_{k=-N}^N \pi k \|u_k\|^2 - \int_0^1 \bar{H}(x_u(t))\,dt$. -/
noncomputable def galerkinAction {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) : ℝ :=
  (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) -
    ∫ t in (0 : ℝ)..1, Hbar (galerkinLoop z₀ u t)

lemma galerkinAction_def {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    galerkinAction Hbar z₀ u =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) -
        ∫ t in (0 : ℝ)..1, Hbar (galerkinLoop z₀ u t) := by rfl

/-- The exact $H^{1/2}$-weighted gradient $\nabla \Phi_N(u) \in V_N$. -/
noncomputable def galerkinGrad {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) : GalerkinV n N :=
  fromCoeffs n N fun k ↦
    (galerkinWeight k)⁻¹ •
      ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u -
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t))

lemma modeCoeff_galerkinGrad {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    modeCoeff n N k (galerkinGrad Hbar z₀ u) =
      (galerkinWeight k)⁻¹ •
        ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u -
          ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t)) :=
  modeCoeff_fromCoeffs hk _

lemma galerkinAction_quadratic_eq_totalCoeff {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : GalerkinV n N) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖totalCoeff z₀ u k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp [totalCoeff, hk]

lemma hasFDerivAt_galerkinAction {n N : ℕ} {Hbar : EuclideanSpace ℂ (Fin n) → ℝ}
    (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar) (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N) :
    HasFDerivAt (galerkinAction Hbar z₀) (innerSL ℝ (galerkinGrad Hbar z₀ u)) u := by
  have hHbar1 : ContDiff ℝ 1 Hbar := hHbar.of_le (by simp)
  have hquad_term : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      HasFDerivAt (fun v : GalerkinV n N ↦ Real.pi * (k : ℝ) * ‖modeCoeff n N k v‖ ^ 2)
        ((Real.pi * (k : ℝ)) •
          (realInnerCLM ((2 : ℝ) • modeCoeff n N k u)).comp (modeCoeff n N k)) u := by
    intro k _
    have hsq := (hasFDerivAt_norm_sq_complex (modeCoeff n N k u)).comp u
      (modeCoeff n N k).hasFDerivAt
    exact hsq.const_mul (Real.pi * (k : ℝ))
  have hquad := HasFDerivAt.sum hquad_term
  have hint_fderiv := PaperLib.SymplecticFloer.hasFDerivAt_galerkinIntegral hHbar1
    (γ₀ := fun _ : ℝ ↦ z₀) continuous_const (continuous_galerkinEvalCLM n N) u
  have hsub := hquad.sub hint_fderiv
  have hCLM_eq :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (Real.pi * (k : ℝ)) •
            (realInnerCLM ((2 : ℝ) • modeCoeff n N k u)).comp (modeCoeff n N k)) -
        (∫ t in (0 : ℝ)..1,
          (fderiv ℝ Hbar (z₀ + galerkinEvalCLM n N t u)).comp (galerkinEvalCLM n N t)) =
      innerSL ℝ (galerkinGrad Hbar z₀ u) := by
    ext h
    simp only [sub_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, realInnerCLM_apply, realInnerC_real_smul_left,
      smul_eq_mul, innerSL_apply_apply]
    have hgrad_cont : Continuous (fun t : ℝ ↦ gradC Hbar (galerkinLoop z₀ u t)) :=
      (contDiff_gradC (k := (1 : ℕ∞)) hHbar).continuous.comp (continuous_galerkinLoop z₀ u)
    have hcomm :
        (∫ t in (0 : ℝ)..1,
          (fderiv ℝ Hbar (z₀ + galerkinEvalCLM n N t u)).comp (galerkinEvalCLM n N t)) h =
          ∫ t in (0 : ℝ)..1, fderiv ℝ Hbar (galerkinLoop z₀ u t) (galerkinEvalCLM n N t h) := by
      have hfd := PaperLib.SymplecticFloer.fderiv_galerkinIntegral_apply hHbar1
        (γ₀ := fun _ : ℝ ↦ z₀) continuous_const (continuous_galerkinEvalCLM n N) u h
      rw [hint_fderiv.fderiv] at hfd
      simpa only [← galerkinLoop_eq_add_evalCLM] using hfd
    rw [hcomm]
    have hint_eval :
        (∫ t in (0 : ℝ)..1, fderiv ℝ Hbar (galerkinLoop z₀ u t) (galerkinEvalCLM n N t h)) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            realInnerC (∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t))
              (modeCoeff n N k h) := by
      have hpt : ∀ t : ℝ,
          fderiv ℝ Hbar (galerkinLoop z₀ u t) (galerkinEvalCLM n N t h) =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              realInnerC (fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t))
                (modeCoeff n N k h) := by
        intro t
        rw [(hasFDerivAt_gradC (hHbar.differentiable (by simp) _)).fderiv, realInnerCLM_apply]
        dsimp [galerkinEvalCLM]
        rw [realInnerC_sum_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [realInnerC_smul_unit, star_fourierExp]
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hintk : IntervalIntegrable
            (fun t ↦ fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t)) volume 0 1 :=
          ((continuous_fourierExp (-k)).smul hgrad_cont).intervalIntegrable 0 1
        have h' := (realInnerCLM (modeCoeff n N k h)).intervalIntegral_comp_comm hintk
        simpa [realInnerCLM_apply, realInnerC_comm] using h'
      · intro k _
        refine Continuous.intervalIntegrable ?_ 0 1
        exact ((realInnerCLM (modeCoeff n N k h)).continuous.comp
          ((continuous_fourierExp (-k)).smul hgrad_cont)).congr fun t ↦ by
            simp [realInnerCLM_apply, realInnerC_comm]
    rw [hint_eval, inner_galerkinV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [modeCoeff_galerkinGrad Hbar z₀ u hk, realInnerC_real_smul_left]
    have hw_ne : galerkinWeight k ≠ 0 := (galerkinWeight_pos k).ne'
    rw [mul_inv_cancel_left₀ hw_ne, realInnerC_sub_left, realInnerC_real_smul_left]
    ring
  rw [hCLM_eq] at hsub
  have hfun_eq :
      ((∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fun v ↦ Real.pi * (i : ℝ) * ‖modeCoeff n N i v‖ ^ 2) -
        fun v ↦ ∫ t in (0 : ℝ)..1, Hbar (z₀ + galerkinEvalCLM n N t v)) =
      galerkinAction Hbar z₀ := by
    ext v
    simp [galerkinAction, galerkinLoop_eq_add_evalCLM]
  rwa [hfun_eq] at hsub

lemma differentiable_galerkinGrad_and_bound {n N : ℕ} {Hbar : EuclideanSpace ℂ (Fin n) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar)
    (hHbar_hess : ∀ z, ‖fderiv ℝ (gradC Hbar) z‖ ≤ L) (z₀ : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℝ (galerkinGrad (N := N) Hbar z₀) ∧
      ∃ L_N : ℝ, 0 ≤ L_N ∧ ∀ u : GalerkinV n N,
        ‖fderiv ℝ (galerkinGrad Hbar z₀) u‖ ≤ L_N := by
  have hgradC_cd : ContDiff ℝ (1 : ℕ∞) (gradC Hbar) := contDiff_gradC (k := (1 : ℕ∞)) hHbar
  let g : ℤ → GalerkinV n N → EuclideanSpace ℂ (Fin n) :=
    fun k u ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ u t)
  have hg_hasFDeriv : ∀ k : ℤ, ∀ u : GalerkinV n N,
      HasFDerivAt (g k)
        (∫ t in (0 : ℝ)..1,
          fderiv ℝ (fun v ↦ fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ v t)) u) u := by
    intro k u
    have hcd : ContDiff ℝ (1 : ℕ∞) (fun p : GalerkinV n N × ℝ ↦
        fourierExp (-k) p.2 • gradC Hbar (galerkinLoop z₀ p.1 p.2)) :=
      (((contDiff_fourierExp (-k)).of_le (by simp)).comp contDiff_snd).smul
        (hgradC_cd.comp ((contDiff_galerkinLoop_uncurry z₀).of_le (by simp)))
    exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (x₀ := u) (u := Set.univ) Filter.univ_mem hcd.contDiffOn
  have hg_norm : ∀ k : ℤ, ∀ u : GalerkinV n N,
      ‖fderiv ℝ (g k) u‖ ≤ L * (2 * N + 1 : ℝ) := by
    intro k u
    rw [(hg_hasFDeriv k u).fderiv]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L * (2 * N + 1 : ℝ))
      fun t _ ↦ ?_).trans ?_
    · let smulCLM : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
        LinearMap.mkContinuous
          { toFun := fun v ↦ fourierExp (-k) t • v
            map_add' := fun _ _ ↦ smul_add _ _ _
            map_smul' := fun a v ↦ (smul_comm a (fourierExp (-k) t) v).symm }
          1
          fun v ↦ by
            change ‖fourierExp (-k) t • v‖ ≤ 1 * ‖v‖
            rw [norm_smul, norm_fourierExp, one_mul]
      have hsmul_norm : ‖smulCLM‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h1 : HasFDerivAt (fun v ↦ galerkinLoop z₀ v t) (galerkinEvalCLM n N t) u := by
        have heq : (fun v ↦ galerkinLoop z₀ v t) = fun v ↦ z₀ + galerkinEvalCLM n N t v :=
          funext fun v ↦ galerkinLoop_eq_add_evalCLM z₀ v t
        rw [heq]
        exact (galerkinEvalCLM n N t).hasFDerivAt.const_add z₀
      have h2 : HasFDerivAt (gradC Hbar) (fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t))
          (galerkinLoop z₀ u t) :=
        (hgradC_cd.differentiable (by simp) _).hasFDerivAt
      have h3 : HasFDerivAt (fun v ↦ fourierExp (-k) t • gradC Hbar (galerkinLoop z₀ v t))
          (smulCLM.comp ((fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)).comp
            (galerkinEvalCLM n N t))) u :=
        smulCLM.hasFDerivAt.comp u (h2.comp u h1)
      rw [h3.fderiv]
      calc
        ‖smulCLM.comp ((fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)).comp
            (galerkinEvalCLM n N t))‖
          ≤ ‖smulCLM‖ * ‖(fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)).comp
              (galerkinEvalCLM n N t)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖fderiv ℝ (gradC Hbar) (galerkinLoop z₀ u t)‖ * ‖galerkinEvalCLM n N t‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (L * (2 * N + 1 : ℝ)) := by
            gcongr
            · exact hHbar_hess _
            · exact norm_galerkinEvalCLM_le n N t
        _ = L * (2 * N + 1 : ℝ) := one_mul _
    · simp
  have hgrad_eq : galerkinGrad Hbar z₀ = fun u ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        modeInsert n N k ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u - g k u)) := by
    ext u
    rw [galerkinGrad, fromCoeffs_eq_sum_modeInsert]
  have hterm_diff : ∀ k : ℤ, ∀ u : GalerkinV n N,
      HasFDerivAt
        (fun v ↦ modeInsert n N k ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k v - g k v)))
        ((modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))) u := by
    intro k u
    have hlin : HasFDerivAt (fun v ↦ (2 * Real.pi * (k : ℝ)) • modeCoeff n N k v)
        ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k) u :=
      ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k).hasFDerivAt
    have hgk : HasFDerivAt (g k) (fderiv ℝ (g k) u) u :=
      (hg_hasFDeriv k u).differentiableAt.hasFDerivAt
    have hsub := hlin.sub hgk
    have hsc := hsub.const_smul (galerkinWeight k)⁻¹
    exact (modeInsert n N k).hasFDerivAt.comp u hsc
  have hgrad_hasFDeriv : ∀ u : GalerkinV n N,
      HasFDerivAt (galerkinGrad Hbar z₀)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
            ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))) u := by
    intro u
    have h := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↦
      hterm_diff k u
    rwa [← hgrad_eq] at h
  have hdiff : Differentiable ℝ (galerkinGrad (N := N) Hbar z₀) := fun u ↦
    (hgrad_hasFDeriv u).differentiableAt
  let L_N : ℝ := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ‖modeInsert n N k‖ * (galerkinWeight k)⁻¹ *
      (‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k‖ + L * (2 * N + 1 : ℝ))
  refine ⟨hdiff, L_N, Finset.sum_nonneg fun k _ ↦ by
      have hw : 0 ≤ (galerkinWeight k)⁻¹ := inv_nonneg.mpr (galerkinWeight_pos k).le
      positivity, fun u ↦ ?_⟩
  rw [(hgrad_hasFDeriv u).fderiv]
  calc
    ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
          ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))‖
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖(modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
            ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))‖ :=
        norm_sum_le _ _
    _ ≤ L_N := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hw : 0 ≤ (galerkinWeight k)⁻¹ := inv_nonneg.mpr (galerkinWeight_pos k).le
        calc
          ‖(modeInsert n N k).comp ((galerkinWeight k)⁻¹ •
              ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u))‖
            ≤ ‖modeInsert n N k‖ *
                ‖(galerkinWeight k)⁻¹ •
                  ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖modeInsert n N k‖ *
                ((galerkinWeight k)⁻¹ *
                  ‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k - fderiv ℝ (g k) u‖) := by
              rw [norm_smul, Real.norm_of_nonneg hw]
          _ ≤ ‖modeInsert n N k‖ *
                ((galerkinWeight k)⁻¹ *
                  (‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k‖ + ‖fderiv ℝ (g k) u‖)) := by
              gcongr
              exact norm_sub_le _ _
          _ ≤ ‖modeInsert n N k‖ * (galerkinWeight k)⁻¹ *
                (‖(2 * Real.pi * (k : ℝ)) • modeCoeff n N k‖ + L * (2 * N + 1 : ℝ)) := by
              rw [← mul_assoc]
              gcongr
              exact hg_norm k u

end ActionAndGradient

end TauCeti

namespace PaperLib.SymplecticFloer

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace Interval

section GalerkinEquiv

/-- Canonical real-linear isometric equivalence identifying the $H^{1/2}$-weighted complex
Fourier--Galerkin space `TauCeti.GalerkinV n N` with the $\ell^2$-split space
`SplitGalerkinV (EuclideanSpace ℂ (Fin n)) N`. -/
noncomputable def galerkinVEquivSplit (n N : ℕ) :
    TauCeti.GalerkinV n N ≃ₗᵢ[ℝ] SplitGalerkinV (EuclideanSpace ℂ (Fin n)) N where
  toFun u :=
    WithLp.toLp 2
      (WithLp.toLp 2
        (TauCeti.modeCoeff n N 0 u,
         WithLp.toLp 2 fun i : Fin N ↦
           Real.sqrt (TauCeti.galerkinWeight (-((i.val : ℤ) + 1))) •
             TauCeti.modeCoeff n N (-((i.val : ℤ) + 1)) u),
       WithLp.toLp 2 fun i : Fin N ↦
         Real.sqrt (TauCeti.galerkinWeight ((i.val : ℤ) + 1)) •
           TauCeti.modeCoeff n N ((i.val : ℤ) + 1) u)
  invFun v :=
    TauCeti.fromCoeffs n N fun k ↦
      if k = 0 then splitGalerkinZeroL N v
      else if 1 ≤ -k ∧ -k ≤ (N : ℤ) then
        (Real.sqrt (TauCeti.galerkinWeight k))⁻¹ • splitGalerkinNegL N (-k).toNat v
      else if 1 ≤ k ∧ k ≤ (N : ℤ) then
        (Real.sqrt (TauCeti.galerkinWeight k))⁻¹ • splitGalerkinPosL N k.toNat v
      else 0
  map_add' u₁ u₂ := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply WithLp.ofLp_injective
      apply Prod.ext
      · simp
      · apply WithLp.ofLp_injective; funext i
        change Real.sqrt _ • TauCeti.modeCoeff n N _ (u₁ + u₂) = _
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, smul_add]
    · apply WithLp.ofLp_injective; funext i
      change Real.sqrt _ • TauCeti.modeCoeff n N _ (u₁ + u₂) = _
      simp only [WithLp.ofLp_add, Prod.snd_add, Pi.add_apply, map_add, smul_add]
  map_smul' a u := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply WithLp.ofLp_injective
      apply Prod.ext
      · simp
      · apply WithLp.ofLp_injective; funext i
        change Real.sqrt _ • TauCeti.modeCoeff n N _ (a • u) = _
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
          RingHom.id_apply]
        rw [smul_comm]
    · apply WithLp.ofLp_injective; funext i
      change Real.sqrt _ • TauCeti.modeCoeff n N _ (a • u) = _
      simp only [WithLp.ofLp_smul, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]
      rw [smul_comm]
  left_inv u := by
    apply TauCeti.galerkinV_ext_modeCoeff
    intro k hk
    rw [TauCeti.modeCoeff_fromCoeffs hk]
    simp only [Finset.mem_Icc] at hk
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hw_ne : Real.sqrt (TauCeti.galerkinWeight k) ≠ 0 :=
        (Real.sqrt_pos.mpr (TauCeti.galerkinWeight_pos k)).ne'
      by_cases hneg : 1 ≤ -k ∧ -k ≤ (N : ℤ)
      · have hmem : (-k).toNat ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
        have hk_eq : -((((-k).toNat - 1 : ℕ) : ℤ) + 1) = k := by omega
        simp only [hk0, ↓reduceIte, hneg, and_self]
        rw [splitGalerkinNegL_of_mem hmem]
        change (Real.sqrt (TauCeti.galerkinWeight k))⁻¹ •
          (Real.sqrt (TauCeti.galerkinWeight (-((((-k).toNat - 1 : ℕ) : ℤ) + 1))) •
            TauCeti.modeCoeff n N (-((((-k).toNat - 1 : ℕ) : ℤ) + 1)) u) = _
        rw [hk_eq, inv_smul_smul₀ hw_ne]
      · have hpos : 1 ≤ k ∧ k ≤ (N : ℤ) := by omega
        have hmem : k.toNat ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
        have hk_eq : (((k.toNat - 1 : ℕ) : ℤ) + 1) = k := by omega
        simp only [hk0, ↓reduceIte, hneg, hpos, and_self]
        rw [splitGalerkinPosL_of_mem hmem]
        change (Real.sqrt (TauCeti.galerkinWeight k))⁻¹ •
          (Real.sqrt (TauCeti.galerkinWeight (((k.toNat - 1 : ℕ) : ℤ) + 1)) •
            TauCeti.modeCoeff n N (((k.toNat - 1 : ℕ) : ℤ) + 1) u) = _
        rw [hk_eq, inv_smul_smul₀ hw_ne]
  right_inv v := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply WithLp.ofLp_injective
      apply Prod.ext
      · have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        simp [TauCeti.modeCoeff_fromCoeffs h0, splitGalerkinZeroL_apply]
      · ext i
        have hmemZ : -((i.val : ℤ) + 1) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        have hne : -((i.val : ℤ) + 1) ≠ 0 := by omega
        have hneg : 1 ≤ -(-((i.val : ℤ) + 1)) ∧ -(-((i.val : ℤ) + 1)) ≤ (N : ℤ) := by omega
        have hnat : (-(-((i.val : ℤ) + 1))).toNat = i.val + 1 := by omega
        have hmemN : i.val + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩
        have hw_ne : Real.sqrt (TauCeti.galerkinWeight (-((i.val : ℤ) + 1))) ≠ 0 :=
          (Real.sqrt_pos.mpr (TauCeti.galerkinWeight_pos _)).ne'
        simp only [TauCeti.modeCoeff_fromCoeffs hmemZ, hne, ↓reduceIte, hneg, and_self, hnat]
        rw [splitGalerkinNegL_of_mem hmemN, smul_inv_smul₀ hw_ne]
        rfl
    · ext i
      have hmemZ : ((i.val : ℤ) + 1) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hne : ((i.val : ℤ) + 1) ≠ 0 := by omega
      have hnotneg : ¬(1 ≤ -((i.val : ℤ) + 1) ∧ -((i.val : ℤ) + 1) ≤ (N : ℤ)) := by omega
      have hpos : 1 ≤ ((i.val : ℤ) + 1) ∧ ((i.val : ℤ) + 1) ≤ (N : ℤ) := by omega
      have hnat : ((i.val : ℤ) + 1).toNat = i.val + 1 := by omega
      have hmemN : i.val + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩
      have hw_ne : Real.sqrt (TauCeti.galerkinWeight ((i.val : ℤ) + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (TauCeti.galerkinWeight_pos _)).ne'
      simp only [TauCeti.modeCoeff_fromCoeffs hmemZ, hne, ↓reduceIte, hnotneg, hpos, and_self, hnat]
      rw [splitGalerkinPosL_of_mem hmemN, smul_inv_smul₀ hw_ne]
      rfl
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_splitGalerkinV, TauCeti.norm_sq_galerkinV]
    change ‖TauCeti.modeCoeff n N 0 u‖ ^ 2 +
      (∑ i : Fin N, ‖Real.sqrt (TauCeti.galerkinWeight (-((i.val : ℤ) + 1))) •
        TauCeti.modeCoeff n N (-((i.val : ℤ) + 1)) u‖ ^ 2) +
      ∑ i : Fin N, ‖Real.sqrt (TauCeti.galerkinWeight ((i.val : ℤ) + 1)) •
        TauCeti.modeCoeff n N ((i.val : ℤ) + 1) u‖ ^ 2 = _
    have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) 0 := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union hdisj, ← Finset.add_sum_erase _ _ h0,
      TauCeti.galerkinWeight_zero, one_mul]
    have hneg_sum :
        ∑ i : Fin N, ‖Real.sqrt (TauCeti.galerkinWeight (-((i.val : ℤ) + 1))) •
            TauCeti.modeCoeff n N (-((i.val : ℤ) + 1)) u‖ ^ 2 =
          ∑ k ∈ (Finset.Icc (-(N : ℤ)) 0).erase 0,
            TauCeti.galerkinWeight k * ‖TauCeti.modeCoeff n N k u‖ ^ 2 := by
      refine Finset.sum_bij (fun (i : Fin N) _ ↦ -((i.val : ℤ) + 1)) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ h; ext; omega
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_Icc] at hk
        exact ⟨⟨(-k - 1).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (TauCeti.galerkinWeight_pos _).le]
    have hpos_sum :
        ∑ i : Fin N, ‖Real.sqrt (TauCeti.galerkinWeight ((i.val : ℤ) + 1)) •
            TauCeti.modeCoeff n N ((i.val : ℤ) + 1) u‖ ^ 2 =
          ∑ k ∈ Finset.Icc 1 (N : ℤ),
            TauCeti.galerkinWeight k * ‖TauCeti.modeCoeff n N k u‖ ^ 2 := by
      refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i.val : ℤ) + 1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ h; ext; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (TauCeti.galerkinWeight_pos _).le]
    rw [hneg_sum, hpos_sum]

/-- Zero mode of `galerkinVEquivSplit n N u`. -/
lemma galerkinVEquivSplit_zero (n N : ℕ) (u : TauCeti.GalerkinV n N) :
    splitGalerkinZeroL N (galerkinVEquivSplit n N u) = TauCeti.modeCoeff n N 0 u := by
  rfl

/-- Negative mode `k ∈ [1, N]` of `galerkinVEquivSplit n N u`. -/
lemma galerkinVEquivSplit_neg {n N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (u : TauCeti.GalerkinV n N) :
    splitGalerkinNegL N k (galerkinVEquivSplit n N u) =
      Real.sqrt (TauCeti.galerkinWeight (-(k : ℤ))) • TauCeti.modeCoeff n N (-(k : ℤ)) u := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  rw [splitGalerkinNegL_of_mem hk]
  have hk_eq : -(((k - 1 : ℕ) : ℤ) + 1) = -(k : ℤ) := by omega
  change Real.sqrt (TauCeti.galerkinWeight (-(((k - 1 : ℕ) : ℤ) + 1))) •
    TauCeti.modeCoeff n N (-(((k - 1 : ℕ) : ℤ) + 1)) u = _
  rw [hk_eq]

/-- Positive mode `k ∈ [1, N]` of `galerkinVEquivSplit n N u`. -/
lemma galerkinVEquivSplit_pos {n N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (u : TauCeti.GalerkinV n N) :
    splitGalerkinPosL N k (galerkinVEquivSplit n N u) =
      Real.sqrt (TauCeti.galerkinWeight (k : ℤ)) • TauCeti.modeCoeff n N (k : ℤ) u := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  rw [splitGalerkinPosL_of_mem hk]
  have hk_eq : (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) := by omega
  change Real.sqrt (TauCeti.galerkinWeight (((k - 1 : ℕ) : ℤ) + 1)) •
    TauCeti.modeCoeff n N (((k - 1 : ℕ) : ℤ) + 1) u = _
  rw [hk_eq]

end GalerkinEquiv

section ComplexFourierQuadAndRotDeriv

/-- The symplectic quadratic form $\mathcal{Q}_N(u) = \sum_{k=-N}^N \pi k \|u_k\|^2$ on
`TauCeti.GalerkinV n N`. -/
noncomputable def galerkinQuad {n N : ℕ} (u : TauCeti.GalerkinV n N) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖TauCeti.modeCoeff n N k u‖ ^ 2

/-- Defining formula for `galerkinQuad`. -/
lemma galerkinQuad_apply {n N : ℕ} (u : TauCeti.GalerkinV n N) :
    galerkinQuad u =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖TauCeti.modeCoeff n N k u‖ ^ 2 := by
  rfl

/-- Decomposition of `TauCeti.galerkinAction` as `galerkinQuad` minus the Hamiltonian integral. -/
lemma galerkinAction_eq_galerkinQuad_sub {n N : ℕ} (Hbar : EuclideanSpace ℂ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (u : TauCeti.GalerkinV n N) :
    TauCeti.galerkinAction Hbar z₀ u =
      galerkinQuad u - ∫ t in (0 : ℝ)..1, Hbar (TauCeti.galerkinLoop z₀ u t) := by
  rfl

/-- Quadratic homogeneity of `galerkinQuad`. -/
lemma galerkinQuad_smul {n N : ℕ} (s : ℝ) (u : TauCeti.GalerkinV n N) :
    galerkinQuad (s • u) = s ^ 2 * galerkinQuad u := by
  simp only [galerkinQuad, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuity of `galerkinQuad`. -/
lemma continuous_galerkinQuad (n N : ℕ) : Continuous (galerkinQuad (n := n) (N := N)) :=
  continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (((TauCeti.modeCoeff n N k).continuous.norm).pow 2)

/-- Directional derivative of `galerkinQuad` along a line $s \mapsto u + s v$ at $s = 0$. -/
lemma hasDerivAt_galerkinQuad_line {n N : ℕ} (u v : TauCeti.GalerkinV n N) :
    HasDerivAt (fun s : ℝ ↦ galerkinQuad (u + s • v))
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (2 * Real.pi * (k : ℝ)) *
          TauCeti.realInnerC (TauCeti.modeCoeff n N k u) (TauCeti.modeCoeff n N k v)) 0 := by
  rw [show (fun s : ℝ ↦ galerkinQuad (u + s • v)) =
      fun s ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) *
        (‖TauCeti.modeCoeff n N k u‖ ^ 2 +
          2 * s * TauCeti.realInnerC (TauCeti.modeCoeff n N k u) (TauCeti.modeCoeff n N k v) +
          s ^ 2 * ‖TauCeti.modeCoeff n N k v‖ ^ 2) from funext fun s ↦
    Finset.sum_congr rfl fun k _ ↦ by
      rw [map_add, map_smul, TauCeti.norm_sq_add_realInnerC, TauCeti.realInnerC_real_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have h1 := ((hasDerivAt_const (0 : ℝ) (‖TauCeti.modeCoeff n N k u‖ ^ 2)).fun_add
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
      (TauCeti.realInnerC (TauCeti.modeCoeff n N k u) (TauCeti.modeCoeff n N k v)))).fun_add
    ((by simpa [sq] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ)) :
      HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0).mul_const (‖TauCeti.modeCoeff n N k v‖ ^ 2))
  exact (h1.const_mul (Real.pi * (k : ℝ))).congr_deriv (by simp; ring)

/-- The rotated derivative $-i \dot{x}_u(t) = \sum_{k=-N}^N (2\pi k) e^{2\pi i k t} u_k$ of the
Fourier--Galerkin loop `TauCeti.galerkinLoop z₀ u`. -/
noncomputable def galerkinRotDerivLoop {n N : ℕ} (u : TauCeti.GalerkinV n N) (t : ℝ) :
    EuclideanSpace ℂ (Fin n) :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (2 * Real.pi * (k : ℝ)) • (TauCeti.fourierExp k t • TauCeti.modeCoeff n N k u)

/-- Defining formula for `galerkinRotDerivLoop`. -/
lemma galerkinRotDerivLoop_apply {n N : ℕ} (u : TauCeti.GalerkinV n N) (t : ℝ) :
    galerkinRotDerivLoop u t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (2 * Real.pi * (k : ℝ)) • (TauCeti.fourierExp k t • TauCeti.modeCoeff n N k u) := by
  rfl

/-- Additivity of `galerkinRotDerivLoop` in the Galerkin vector. -/
lemma galerkinRotDerivLoop_add {n N : ℕ} (u v : TauCeti.GalerkinV n N) (t : ℝ) :
    galerkinRotDerivLoop (u + v) t = galerkinRotDerivLoop u t + galerkinRotDerivLoop v t := by
  simp only [galerkinRotDerivLoop, map_add, smul_add, Finset.sum_add_distrib]

/-- Real homogeneity of `galerkinRotDerivLoop` in the Galerkin vector. -/
lemma galerkinRotDerivLoop_smul {n N : ℕ} (s : ℝ) (u : TauCeti.GalerkinV n N) (t : ℝ) :
    galerkinRotDerivLoop (s • u) t = s • galerkinRotDerivLoop u t := by
  simp only [galerkinRotDerivLoop, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_comm (TauCeti.fourierExp k t) s (TauCeti.modeCoeff n N k u),
      smul_comm (2 * Real.pi * (k : ℝ)) s]

/-- Joint continuity of `galerkinRotDerivLoop` in `(u, t)`. -/
lemma continuous_galerkinRotDerivLoop_uncurry (n N : ℕ) :
    Continuous (fun p : TauCeti.GalerkinV n N × ℝ ↦ galerkinRotDerivLoop p.1 p.2) :=
  continuous_finsetSum _ fun k _ ↦
    continuous_const.fun_smul
      (((TauCeti.continuous_fourierExp k).comp continuous_snd).fun_smul
        ((TauCeti.modeCoeff n N k).continuous.comp continuous_fst))

/-- Continuity of `galerkinRotDerivLoop u` in time. -/
lemma continuous_galerkinRotDerivLoop {n N : ℕ} (u : TauCeti.GalerkinV n N) :
    Continuous (galerkinRotDerivLoop u) :=
  (continuous_galerkinRotDerivLoop_uncurry n N).comp (continuous_const.prodMk continuous_id)

/-- $1$-periodicity of `TauCeti.galerkinLoop z₀ u`. -/
lemma galerkinLoop_periodic {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) (u : TauCeti.GalerkinV n N) :
    Function.Periodic (TauCeti.galerkinLoop z₀ u) 1 := fun t ↦ by
  simp only [TauCeti.galerkinLoop_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [TauCeti.fourierExp_add_one]

/-- Time derivative of `TauCeti.galerkinLoop z₀ u`: $\dot{x}_u(t) = i (-i \dot{x}_u(t))$. -/
lemma hasDerivAt_galerkinLoop {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : TauCeti.GalerkinV n N) (t : ℝ) :
    HasDerivAt (TauCeti.galerkinLoop z₀ u) (Complex.I • galerkinRotDerivLoop u t) t := by
  unfold TauCeti.galerkinLoop
  have hsum : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        TauCeti.fourierExp k s • TauCeti.modeCoeff n N k u)
      (Complex.I • galerkinRotDerivLoop u t) t := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      (TauCeti.hasDerivAt_fourierExp k t).smul_const (TauCeti.modeCoeff n N k u)).congr_deriv ?_
    rw [galerkinRotDerivLoop, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Complex.coe_smul (2 * Real.pi * (k : ℝ)), smul_smul, smul_smul]
      congr 1; push_cast; ring
  simpa using (hasDerivAt_const t z₀).fun_add hsum

/-- Zero-mean identity $\int_0^1 (-i \dot{x}_u(t))\,dt = 0$ for `galerkinRotDerivLoop`. -/
lemma integral_galerkinRotDerivLoop_eq_zero {n N : ℕ} (u : TauCeti.GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, galerkinRotDerivLoop u t = 0 := by
  simp only [galerkinRotDerivLoop]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (continuous_const.fun_smul ((TauCeti.continuous_fourierExp k).fun_smul
      continuous_const)).intervalIntegrable 0 1]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [intervalIntegral.integral_smul, TauCeti.integral_fourierExp_smul_const]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Pairing identity $\int_0^1 \langle x_u(t), -i \dot{x}_u(t) \rangle_{\mathbb{R}}\,dt =
2 \mathcal{Q}_N(u)$. -/
lemma integral_realInnerC_galerkinLoop_rotDerivLoop {n N : ℕ} (z₀ : EuclideanSpace ℂ (Fin n))
    (u : TauCeti.GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, TauCeti.realInnerC (TauCeti.galerkinLoop z₀ u t)
        (galerkinRotDerivLoop u t) =
      2 * galerkinQuad u := by
  have hcont_inner : ∀ (a b : EuclideanSpace ℂ (Fin n)) (m : ℤ),
      Continuous (fun t : ℝ ↦ TauCeti.realInnerC a (TauCeti.fourierExp m t • b)) := fun a b m ↦
    ((TauCeti.realInnerCLM a).continuous.comp
      ((TauCeti.continuous_fourierExp m).fun_smul continuous_const)).congr fun t ↦
      TauCeti.realInnerCLM_apply a _
  have hcont_term : ∀ k l : ℤ, Continuous (fun t : ℝ ↦ (2 * Real.pi * (l : ℝ)) *
      TauCeti.realInnerC (TauCeti.modeCoeff n N k u)
        (TauCeti.fourierExp (l - k) t • TauCeti.modeCoeff n N l u)) := fun k l ↦
    continuous_const.mul (hcont_inner _ _ _)
  have hcont_z0 : Continuous (fun t : ℝ ↦ TauCeti.realInnerC z₀ (galerkinRotDerivLoop u t)) :=
    ((TauCeti.realInnerCLM z₀).continuous.comp (continuous_galerkinRotDerivLoop u)).congr fun t ↦
      TauCeti.realInnerCLM_apply z₀ _
  have hpt : ∀ t : ℝ,
      TauCeti.realInnerC (TauCeti.galerkinLoop z₀ u t) (galerkinRotDerivLoop u t) =
        TauCeti.realInnerC z₀ (galerkinRotDerivLoop u t) +
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (2 * Real.pi * (l : ℝ)) *
              TauCeti.realInnerC (TauCeti.modeCoeff n N k u)
                (TauCeti.fourierExp (l - k) t • TauCeti.modeCoeff n N l u) := by
    intro t
    rw [TauCeti.galerkinLoop_def, TauCeti.realInnerC_add_left]
    congr 1
    rw [galerkinRotDerivLoop, TauCeti.realInnerC_comm, TauCeti.realInnerC_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.realInnerC_comm, TauCeti.realInnerC_sum_right]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [TauCeti.realInnerC_real_smul_right, TauCeti.realInnerC_comm,
      TauCeti.realInnerC_smul_unit, TauCeti.realInnerC_comm, TauCeti.star_fourierExp,
      smul_smul, TauCeti.fourierExp_mul_fourierExp, show -k + l = l - k by omega]
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add (hcont_z0.intervalIntegrable 0 1)
      ((continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
        hcont_term k l).intervalIntegrable 0 1)]
  have hz0 : ∫ t in (0 : ℝ)..1, TauCeti.realInnerC z₀ (galerkinRotDerivLoop u t) = 0 := by
    have hcomm := (TauCeti.realInnerCLM z₀).intervalIntegral_comp_comm
      ((continuous_galerkinRotDerivLoop u).intervalIntegrable (μ := volume) 0 1)
    rw [integral_galerkinRotDerivLoop_eq_zero] at hcomm
    simpa [TauCeti.realInnerCLM_apply] using hcomm
  rw [hz0, zero_add, intervalIntegral.integral_finsetSum fun k _ ↦
    (continuous_finsetSum _ fun l _ ↦ hcont_term k l).intervalIntegrable 0 1,
    galerkinQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ (hcont_term k l).intervalIntegrable 0 1,
    Finset.sum_eq_single k
      (fun l _ hlk ↦ by
        rw [intervalIntegral.integral_const_mul]
        have hcomm := (TauCeti.realInnerCLM (TauCeti.modeCoeff n N k u)).intervalIntegral_comp_comm
          (f := fun t ↦ TauCeti.fourierExp (l - k) t • TauCeti.modeCoeff n N l u)
          (((TauCeti.continuous_fourierExp (l - k)).fun_smul continuous_const).intervalIntegrable
            (μ := volume) 0 1)
        simp only [TauCeti.realInnerCLM_apply] at hcomm
        rw [hcomm, TauCeti.integral_fourierExp_smul_const,
          ite_eq_right_iff.mpr fun h ↦ absurd (sub_eq_zero.mp h) hlk,
          TauCeti.realInnerC_zero_right, mul_zero])
      (fun h ↦ absurd hk h)]
  simp only [sub_self, TauCeti.fourierExp_zero_freq, one_smul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, TauCeti.realInnerC_self]
  ring

/-- Parseval identity for the $L^2$ norm of `galerkinRotDerivLoop u`. -/
lemma integral_norm_sq_galerkinRotDerivLoop {n N : ℕ} (u : TauCeti.GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, ‖galerkinRotDerivLoop u t‖ ^ 2 =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (2 * Real.pi * (k : ℝ)) ^ 2 * ‖TauCeti.modeCoeff n N k u‖ ^ 2 := by
  have hrew : ∀ t : ℝ, galerkinRotDerivLoop u t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        TauCeti.fourierExp k t • ((2 * Real.pi * (k : ℝ)) • TauCeti.modeCoeff n N k u) := fun t ↦
    Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  simp_rw [hrew]
  rw [TauCeti.integral_norm_sq_trigPoly]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end ComplexFourierQuadAndRotDeriv

end PaperLib.SymplecticFloer
