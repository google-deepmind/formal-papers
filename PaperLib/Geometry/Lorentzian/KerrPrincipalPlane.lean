module

public import PaperLib.Geometry.Lorentzian.ConformalKerrInvariants
public import PaperLib.Geometry.Lorentzian.PetrovTypeD

import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Intrinsic Principal Timelike Two-Plane Obstruction on Lorentzian 4-Manifolds

This module defines the intrinsic principal timelike two-plane form `principalVMinusForm`, its
metric contraction `principalVMinusContraction` against a complex 1-form `α`, the principal
self-dual eigen-bivector predicate `IsPrincipalSelfDualBivectorAt`, and the annihilation
obstruction `IsAnnihilatingPrincipalVMinus`. It proves basis-independence, Lorentz-basis
evaluations, and invariance of `IsAnnihilatingPrincipalVMinus` under orientation reversal,
conformal rescaling (`conformalScaleNeZero`), local isometries (both orientation-preserving and
orientation-reversing), and restriction to open submanifolds.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

/-! ### Private Algebraic and Metric Helpers -/

section Helpers

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private lemma sum2_congr {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [AddCommMonoid α]
    {f g : ι₁ → ι₂ → α} (h : ∀ i j, f i j = g i j) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j

private def prodBilinComplex {V : Type*} [AddCommGroup V] [Module ℝ V] (f₁ f₂ : V →ₗ[ℝ] ℂ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y ↦ f₁ x * f₂ y) (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [Complex.real_smul, mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [Complex.real_smul, mul_left_comm])

private def ofRealBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (B : BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun a b ↦ (B a b : ℂ)) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [Complex.real_smul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [Complex.real_smul])

private def conjLinear {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℂ) : V →ₗ[ℝ] ℂ where
  toFun v := star (f v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [Complex.real_smul]

private def conjBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v ↦ star (Φ u v)) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [Complex.real_smul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [Complex.real_smul])

private def pullbackBilin {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (Ψ : W →ₗ[ℝ] W →ₗ[ℝ] ℂ) : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v ↦ Ψ (L u) (L v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private lemma sum_dualBasis_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ i, L (g.dualBasis hnd b₁ i) (b₁ i) = ∑ j, L (g.dualBasis hnd b₂ j) (b₂ j) := by
  let mb (f : ℂ →ₗ[ℝ] ℝ) : BilinForm ℝ V := LinearMap.mk₂ ℝ (fun u v ↦ f (L u v))
    (fun _ _ _ ↦ by simp) (fun r u v ↦ by rw [L.map_smul, LinearMap.smul_apply, f.map_smul])
    (fun _ _ _ ↦ by simp) (fun r u v ↦ by rw [(L _).map_smul, f.map_smul])
  refine Complex.ext ?_ ?_ <;> simp only [Complex.re_sum, Complex.im_sum]
  · simpa [mb] using (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.reCLM.toLinearMap) b₁).symm
      |>.trans (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.reCLM.toLinearMap) b₂)
  · simpa [mb] using (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.imCLM.toLinearMap) b₁).symm
      |>.trans (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.imCLM.toLinearMap) b₂)

private lemma sum_dualBasis₂_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ p, ∑ q, Φ (g.dualBasis hnd b₁ p) (g.dualBasis hnd b₁ q) * Ψ (b₁ p) (b₁ q) =
      ∑ p, ∑ q, Φ (g.dualBasis hnd b₂ p) (g.dualBasis hnd b₂ q) * Ψ (b₂ p) (b₂ q) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  exact (Finset.sum_congr rfl fun p _ ↦ sum_dualBasis_complex_eq g hnd
    (prodBilinComplex (Φ (d₁ p)) (Ψ (b₁ p))) b₁ b₂).trans (Finset.sum_comm.trans
    ((Finset.sum_congr rfl fun q _ ↦ sum_dualBasis_complex_eq g hnd
      (prodBilinComplex (Φ.flip (d₂ q)) (Ψ.flip (b₂ q))) b₁ b₂).trans Finset.sum_comm))

private lemma dualBasis_eq_pseudoOrthonormal {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] [DecidableEq ι] (g : BilinForm ℝ V) (hnd : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (i : ι) :
    g.dualBasis hnd b i = ε i • b i := by
  refine congrFun ((g.dualBasis_eq_iff hnd b fun k ↦ ε k • b k).2 fun k j ↦ ?_) i
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb k j]; split_ifs <;> simp_all [← sq]

private lemma dualBasis_eq_lorentzBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (e : Module.Basis (Fin 4) ℝ V)
    (he : ∀ i j : Fin 4, g (e i) (e j) = if i = j then lorentzSign4 i else 0) (i : Fin 4) :
    g.dualBasis hnd e i = lorentzSign4 i • e i :=
  dualBasis_eq_pseudoOrthonormal g hnd e lorentzSign4 lorentzSign4_sq he i

private def delta4Z (i j k l r c : Fin 4) : ℤ := if ![i, j, k, l] c = r then 1 else 0

private lemma basis_det_eq_delta {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    e.det ![e i, e j, e k, e l] = ((Matrix.of (delta4Z i j k l)).det : ℝ) := by
  rw [e.det_apply, show e.toMatrix ![e i, e j, e k, e l] =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of (delta4Z i j k l)) by
    ext r c; have hv : ![e i, e j, e k, e l] c = e (![i, j, k, l] c) := by fin_cases c <;> rfl
    simp [Module.Basis.toMatrix_apply, hv, delta4Z, Finsupp.single_apply, eq_comm],
    ← RingHom.map_det (Int.castRingHom ℝ)]; rfl

private def dualClosedC (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℂ) (c d : Fin 4) : ℂ :=
  match c, d with
  | 0, 1 => (ε 2 : ℂ) * (ε 3 : ℂ) * f 2 3 | 1, 0 => -((ε 2 : ℂ) * (ε 3 : ℂ) * f 2 3)
  | 0, 2 => -((ε 1 : ℂ) * (ε 3 : ℂ) * f 1 3) | 2, 0 => (ε 1 : ℂ) * (ε 3 : ℂ) * f 1 3
  | 0, 3 => (ε 1 : ℂ) * (ε 2 : ℂ) * f 1 2 | 3, 0 => -((ε 1 : ℂ) * (ε 2 : ℂ) * f 1 2)
  | 1, 2 => (ε 0 : ℂ) * (ε 3 : ℂ) * f 0 3 | 2, 1 => -((ε 0 : ℂ) * (ε 3 : ℂ) * f 0 3)
  | 1, 3 => -((ε 0 : ℂ) * (ε 2 : ℂ) * f 0 2) | 3, 1 => (ε 0 : ℂ) * (ε 2 : ℂ) * f 0 2
  | 2, 3 => (ε 0 : ℂ) * (ε 1 : ℂ) * f 0 1 | 3, 2 => -((ε 0 : ℂ) * (ε 1 : ℂ) * f 0 1)
  | _, _ => 0

private lemma dualSumC_eq_dualClosedC (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℂ)
    (hf : ∀ p q, f p q = -f q p) (c d : Fin 4) :
    (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (ε p : ℂ) * (ε q : ℂ) *
        ((Matrix.of (delta4Z c d p q)).det : ℂ) * f p q = dualClosedC ε f c d := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Fin.isValue, dualClosedC, Matrix.det_fin_four, Matrix.of_apply,
      delta4Z, hf 3 2, hf 3 1, hf 2 1, hf 3 0, hf 2 0, hf 1 0] <;> norm_num <;> ring

private lemma dualClosedC_selfDual_hermitian_real {ε : Fin 4 → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    {f : Fin 4 → Fin 4 → ℂ} (hf0 : ∀ p, f p p = 0) (hf : ∀ p q, f p q = -f q p)
    (hsd : ∀ c d, dualClosedC ε f c d = Complex.I * f c d) (a b : Fin 4) :
    star (∑ j : Fin 4, (ε j : ℂ) * f a j * star (f j b)) =
      ∑ j : Fin 4, (ε j : ℂ) * f a j * star (f j b) := by
  have hεC (i : Fin 4) : (ε i : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_pow, hε i]; simp
  let H : Fin 4 → Fin 4 → ℂ := fun p q ↦ ∑ j : Fin 4, (ε j : ℂ) * f p j * star (f j q)
  have hHerm (p q : Fin 4) : star (H p q) = H q p := by
    simp only [H, Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf p j, hf j q, map_neg]; ring
  change star (H a b) = H a b; rw [hHerm a b]
  rcases sq_eq_one_iff.mp (show (ε 0 * ε 1 * ε 2 * ε 3) ^ 2 = 1 by
    calc (ε 0 * ε 1 * ε 2 * ε 3) ^ 2 = ε 0 ^ 2 * ε 1 ^ 2 * ε 2 ^ 2 * ε 3 ^ 2 := by ring
      _ = 1 := by simp [hε]) with hp | hp
  · have hpC : (ε 0 : ℂ) * (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) = 1 := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_one] using congrArg ((↑) : ℝ → ℂ) hp
    have hzero (c d : Fin 4) : f c d = 0 := by
      have h2 : dualClosedC ε (dualClosedC ε f) c d =
          ((ε 0 : ℂ) * (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ)) * f c d := by
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
          simp only [dualClosedC, hf0, hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, hf 3 2] <;> ring
      have h3 : dualClosedC ε (dualClosedC ε f) c d = -f c d := by
        have hs' : dualClosedC ε (fun p q ↦ Complex.I * f p q) c d =
            Complex.I * dualClosedC ε f c d := by
          rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
            rcases fin4_cases d with rfl | rfl | rfl | rfl <;> simp only [dualClosedC] <;> ring
        rw [show dualClosedC ε f = fun p q ↦ Complex.I * f p q from funext fun p ↦ funext (hsd p),
          hs', hsd c d, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [hpC, one_mul] at h2; linear_combination (h3 - h2) / 2
    simp [H, hzero]
  · have hpC : (ε 0 : ℂ) * (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) = -1 := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one] using
        congrArg ((↑) : ℝ → ℂ) hp
    have h23 : f 2 3 = Complex.I * (ε 2 : ℂ) * (ε 3 : ℂ) * f 0 1 := by
      have h := congrArg (((ε 2 : ℂ) * (ε 3 : ℂ)) * ·) (hsd 0 1); simp only [dualClosedC] at h
      linear_combination h - (ε 3 : ℂ) ^ 2 * f 2 3 * hεC 2 - f 2 3 * hεC 3
    have h13 : f 1 3 = -(Complex.I * (ε 1 : ℂ) * (ε 3 : ℂ) * f 0 2) := by
      have h := congrArg (((ε 1 : ℂ) * (ε 3 : ℂ)) * ·) (hsd 0 2); simp only [dualClosedC] at h
      linear_combination -h - (ε 3 : ℂ) ^ 2 * f 1 3 * hεC 1 - f 1 3 * hεC 3
    have h12 : f 1 2 = Complex.I * (ε 1 : ℂ) * (ε 2 : ℂ) * f 0 3 := by
      have h := congrArg (((ε 1 : ℂ) * (ε 2 : ℂ)) * ·) (hsd 0 3); simp only [dualClosedC] at h
      linear_combination h - (ε 2 : ℂ) ^ 2 * f 1 2 * hεC 1 - f 1 2 * hεC 2
    have h123 : (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) = -(ε 0 : ℂ) := by
      linear_combination (ε 0 : ℂ) * hpC - (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) * hεC 0
    have h01 : H 1 0 = H 0 1 := by
      simp only [H, Fin.sum_univ_four, Fin.isValue, hf0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, h12, h13,
        Complex.star_def, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I]
      linear_combination Complex.I * (ε 1 : ℂ) *
        (f 0 2 * (starRingEnd ℂ) (f 0 3) + f 0 3 * (starRingEnd ℂ) (f 0 2)) * (hεC 3 - hεC 2)
    have h02 : H 2 0 = H 0 2 := by
      simp only [H, Fin.sum_univ_four, Fin.isValue, hf0, hf 1 0, hf 3 0, hf 2 1, hf 3 2, h12, h23,
        Complex.star_def, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I]
      linear_combination Complex.I * (ε 2 : ℂ) *
        (f 0 1 * (starRingEnd ℂ) (f 0 3) + f 0 3 * (starRingEnd ℂ) (f 0 1)) * (hεC 1 - hεC 3)
    have h03 : H 3 0 = H 0 3 := by
      simp only [H, Fin.sum_univ_four, Fin.isValue, hf0, hf 1 0, hf 2 0, hf 3 1, hf 3 2, h13, h23,
        Complex.star_def, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I]
      linear_combination Complex.I * (ε 3 : ℂ) *
        (f 0 1 * (starRingEnd ℂ) (f 0 2) + f 0 2 * (starRingEnd ℂ) (f 0 1)) * (hεC 2 - hεC 1)
    have h12' : H 2 1 = H 1 2 := by
      simp only [H, Fin.sum_univ_four, Fin.isValue, hf0, hf 1 0, hf 2 0, hf 3 1, hf 3 2, h13, h23,
        Complex.star_def, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (f 0 1 * (starRingEnd ℂ) (f 0 2) - f 0 2 * (starRingEnd ℂ) (f 0 1)) *
        (h123 + (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) * hεC 3 -
          (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) ^ 3 * Complex.I_sq)
    have h13' : H 3 1 = H 1 3 := by
      simp only [H, Fin.sum_univ_four, Fin.isValue, hf0, hf 1 0, hf 3 0, hf 2 1, hf 3 2, h12, h23,
        Complex.star_def, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (f 0 1 * (starRingEnd ℂ) (f 0 3) - f 0 3 * (starRingEnd ℂ) (f 0 1)) *
        (h123 + (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) * hεC 2 -
          (ε 1 : ℂ) * (ε 2 : ℂ) ^ 3 * (ε 3 : ℂ) * Complex.I_sq)
    have h23' : H 3 2 = H 2 3 := by
      simp only [H, Fin.sum_univ_four, Fin.isValue, hf0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, h12, h13,
        Complex.star_def, map_mul, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (f 0 2 * (starRingEnd ℂ) (f 0 3) - f 0 3 * (starRingEnd ℂ) (f 0 2)) *
        (h123 + (ε 1 : ℂ) * (ε 2 : ℂ) * (ε 3 : ℂ) * hεC 1 -
          (ε 1 : ℂ) ^ 3 * (ε 2 : ℂ) * (ε 3 : ℂ) * Complex.I_sq)
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
      simp only [h01, h02, h03, h12', h13', h23']

section ManifoldHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma dualBasis_conformalScaleNeZero {ι : Type*} [Finite ι] [DecidableEq ι]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    (g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b i =
      (Θ x ^ 2) • ((g₀.conformalScaleNeZero Θ hΘ hΘ_ne x).toBilinForm.dualBasis
        ((g₀.conformalScaleNeZero Θ hΘ hΘ_ne).nondegenerate x) b i) := by
  let _ := Fintype.ofFinite ι; let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
  refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff (g₀.nondegenerate x) b
    (fun k ↦ (Θ x ^ 2) • ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k))).2 fun k j ↦ ?_) i
  have hsc := g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x
    ((g x).toBilinForm.dualBasis (g.nondegenerate x) b k) (b j)
  have hdual := (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b k j
  simp only [ContinuousLinearMap.toBilinForm_apply] at hdual ⊢
  rw [map_smul, _root_.smul_apply, smul_eq_mul, ← hsc, hdual]

private lemma dualBasis_isLocalIsometry {F H' N ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [Finite ι] [DecidableEq ι]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) (e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x))
    (he : (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) = mfderiv I J f x)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    mfderiv I J f x (((g x).toBilinForm.dualBasis (g.nondegenerate x) b) i) =
      ((g' (f x)).toBilinForm.dualBasis (g'.nondegenerate (f x)) (b.map e.toLinearEquiv)) i := by
  let _ := Fintype.ofFinite ι
  refine congrFun (((LinearMap.BilinForm.dualBasis_eq_iff (g'.nondegenerate (f x))
    (b.map e.toLinearEquiv)
    (fun j ↦ mfderiv I J f x (((g x).toBilinForm.dualBasis (g.nondegenerate x) b) j))).2
    fun j k ↦ ?_).symm) i
  rw [ContinuousLinearMap.toBilinForm_apply,
    show (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) by simp [← he], hf.apply_mfderiv]
  exact (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b j k

private lemma signature_scale_pointwise {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {c : ℝ} (hc : c ≠ 0) (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v) :
    g.signature x = g₀.signature x := by
  have hQ : (g x).toBilinForm.toQuadraticMap = (c ^ 2) • (g₀ x).toBilinForm.toQuadraticMap :=
    QuadraticMap.ext fun v ↦ hscale v v
  exact Prod.ext
    (by rw [g.signature_fst, g₀.signature_fst, hQ,
      QuadraticForm.sigPos_smul_of_pos _ (sq_pos_of_ne_zero hc)])
    (by rw [g.signature_snd, g₀.signature_snd, hQ,
      QuadraticForm.sigNeg_smul_of_pos _ (sq_pos_of_ne_zero hc)])

private lemma signature_isLocalIsometry {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) : g.signature x = g'.signature (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have heq : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap
      (g' (f x)).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' := fun v ↦ by
         have hv : e.toLinearEquiv v = mfderiv I J f x v := by
           change (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) v = mfderiv I J f x v; rw [he]
         change g' (f x) (e.toLinearEquiv v) (e.toLinearEquiv v) = g x v v
         rw [hv, hf.apply_mfderiv] }⟩
  exact Prod.ext (by rw [g.signature_fst, g'.signature_fst]; exact heq.sigPos_eq)
    (by rw [g.signature_snd, g'.signature_snd]; exact heq.sigNeg_eq)

private lemma exists_oriented_pseudoOrthonormalBasis [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (ε : Fin 4 → ℝ),
      e.orientation = o.orientationAt x ∧ (∀ i, ε i ^ 2 = 1) ∧
        ∀ i j, g x (e i) (e j) = if i = j then ε i else 0 := by
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormal_basis (g.symm x) (g.nondegenerate x)
  let eqv := finCongr (by simpa using o.finrank_tangentSpace_eq x :
    Module.finrank ℝ (TangentSpace I x) = 4)
  let b₁ := b₀.reindex eqv; let ε : Fin 4 → ℝ := fun i ↦ ε₀ (eqv.symm i)
  have hb₁ (i j : Fin 4) : g x (b₁ i) (b₁ j) = if i = j then ε i else 0 := by
    simpa [b₁, ε, Equiv.apply_eq_iff_eq] using hb₀ (eqv.symm i) (eqv.symm j)
  let e := b₁.adjustToOrientation (o.orientationAt x)
  refine ⟨e, ε, b₁.orientation_adjustToOrientation (o.orientationAt x), fun i ↦ hε₀ _, fun i j ↦ ?_⟩
  have hadj (k) := b₁.adjustToOrientation_apply_eq_or_eq_neg (o.orientationAt x) k
  by_cases hij : i = j
  · subst hij; rcases hadj i with h | h <;> simp [e, h, hb₁]
  · rcases hadj i with hi | hi <;> rcases hadj j with hj | hj <;> simp [e, hi, hj, hb₁, hij]

private lemma lorentzianVolumeForm_eq_det_of_pseudoOrthonormal [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (ε : Fin 4 → ℝ)
    (hori : e.orientation = o.orientationAt x) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (e i) (e j) = if i = j then ε i else 0) :
    lorentzianVolumeForm g o x = e.det := by
  rw [lorentzianVolumeForm_eq_of_orientation g o x e hori]
  have hdet : ((g x).toBilinForm.toMatrix e).det ^ 2 = 1 := by
    rw [show (g x).toBilinForm.toMatrix e = Matrix.diagonal ε by
      ext i j; simp [LinearMap.BilinForm.toMatrix_apply, hb i j, Matrix.diagonal],
      Matrix.det_diagonal, Fin.prod_univ_four, mul_pow, mul_pow, mul_pow, hε 0, hε 1, hε 2, hε 3]
    norm_num
  rcases sq_eq_one_iff.mp hdet with h | h <;> simp [h]
end ManifoldHelpers
end Helpers

/-! ### 1. Principal Timelike Two-Plane Forms and Contractions -/

section PrincipalVMinus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The complex bivector norm modulus `‖Φ_{ij} Φ^{ij}‖` at `x : M`. -/
def principalBivectorNormSq (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) : ℝ :=
  ‖let b := Module.finBasis ℝ (TangentSpace I x)
   let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
   ∑ i, ∑ j, Φ (d i) (d j) * Φ (b i) (b j)‖

theorem principalBivectorNormSq_def (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) :
    principalBivectorNormSq g x Φ = ‖let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, Φ (d i) (d j) * Φ (b i) (b j)‖ := by rfl

/-- Basis-independent dual-basis evaluation of `principalBivectorNormSq`. -/
theorem principalBivectorNormSq_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) :
    principalBivectorNormSq g x Φ = ‖let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, ∑ j, Φ (d i) (d j) * Φ (b i) (b j)‖ :=
  congrArg norm (sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x) Φ Φ
    (Module.finBasis ℝ (TangentSpace I x)) b)

/-- Evaluation of `principalBivectorNormSq` in any Lorentzian orthonormal basis `e`. -/
theorem principalBivectorNormSq_eq_sum_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) :
    principalBivectorNormSq g x Φ = ‖∑ i : Fin 4, ∑ j : Fin 4,
      (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) * Φ (e i) (e j) ^ 2‖ := by
  rw [principalBivectorNormSq_eq_sum_dualBasis g x e Φ]
  refine congrArg norm (sum2_congr fun i j ↦ ?_)
  rw [dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he i,
    dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he j]
  simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring

/-- The Hermitian bivector contraction `Φ_{uc} \overline{Φ^c{}_v}` at `x : M`. -/
def principalBivectorHermitian (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) : ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  ∑ j, Φ u (d j) * star (Φ (b j) v)

theorem principalBivectorHermitian_def (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) :
    principalBivectorHermitian g x Φ u v = let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ j, Φ u (d j) * star (Φ (b j) v) := by rfl

/-- Basis-independent dual-basis evaluation of `principalBivectorHermitian`. -/
theorem principalBivectorHermitian_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) :
    principalBivectorHermitian g x Φ u v =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ j, Φ u (d j) * star (Φ (b j) v) :=
  sum_dualBasis_complex_eq (g x).toBilinForm (g.nondegenerate x)
    (prodBilinComplex (Φ u) (conjLinear (Φ.flip v))) (Module.finBasis ℝ (TangentSpace I x)) b

/-- Evaluation of `principalBivectorHermitian` in any Lorentzian orthonormal basis `e`. -/
theorem principalBivectorHermitian_eq_sum_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) :
    principalBivectorHermitian g x Φ u v =
      ∑ j : Fin 4, (lorentzSign4 j : ℂ) * Φ u (e j) * star (Φ (e j) v) := by
  rw [principalBivectorHermitian_eq_sum_dualBasis g x e Φ u v]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he j, map_smul,
      Complex.real_smul]

private def principalBivectorHermitianBilin (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  ∑ j, prodBilinComplex (Φ.flip ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j))
    (conjLinear (Φ (b j)))

private lemma principalBivectorHermitianBilin_apply (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) :
    principalBivectorHermitianBilin g x Φ u v = principalBivectorHermitian g x Φ u v := by
  simp [principalBivectorHermitianBilin, principalBivectorHermitian_def, prodBilinComplex,
    conjLinear]

/-- The principal timelike two-plane form `‖Φ_{ij} Φ^{ij}‖ g_{uv} + 4 Φ_{uc} \overline{Φ^c{}_v}`.
-/
def principalVMinusForm (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (u v : TangentSpace I x) : ℂ :=
  (principalBivectorNormSq g x Φ : ℂ) * (g x u v : ℂ) + 4 * principalBivectorHermitian g x Φ u v

theorem principalVMinusForm_def (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (u v : TangentSpace I x) : principalVMinusForm g x Φ u v =
      (principalBivectorNormSq g x Φ : ℂ) * (g x u v : ℂ) +
        4 * principalBivectorHermitian g x Φ u v := by rfl

@[simp, grind =] theorem principalVMinusForm_apply (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) :
    principalVMinusForm g x Φ u v = (principalBivectorNormSq g x Φ : ℂ) * (g x u v : ℂ) +
      4 * principalBivectorHermitian g x Φ u v := by rfl

private def principalVMinusFormBilin (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
  (principalBivectorNormSq g x Φ : ℂ) • ofRealBilin (g x).toBilinForm +
    (4 : ℂ) • principalBivectorHermitianBilin g x Φ

private lemma principalVMinusFormBilin_apply (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u v : TangentSpace I x) :
    principalVMinusFormBilin g x Φ u v = principalVMinusForm g x Φ u v := by
  simp [principalVMinusFormBilin, ofRealBilin, principalBivectorHermitianBilin_apply]

/-- If `principalVMinusForm g x Φ (b i) v = 0` on a basis `b`, it vanishes for every vector `u`. -/
theorem principalVMinusForm_eq_zero_of_basis {ι : Type*} (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (v : TangentSpace I x) (h : ∀ i, principalVMinusForm g x Φ (b i) v = 0)
    (u : TangentSpace I x) : principalVMinusForm g x Φ u v = 0 := by
  have hL : (principalVMinusFormBilin g x Φ).flip v = 0 :=
    b.ext fun i ↦ by simpa [principalVMinusFormBilin_apply] using h i
  simpa [principalVMinusFormBilin_apply] using congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℂ ↦ L u) hL

/-- The principal timelike two-plane contraction of a complex 1-form `α` against `Φ`. -/
def principalVMinusContraction (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u : TangentSpace I x) : ℂ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  ∑ i, principalVMinusForm g x Φ u (d i) * α (b i)

theorem principalVMinusContraction_def (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u : TangentSpace I x) :
    principalVMinusContraction g x Φ α u = let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, principalVMinusForm g x Φ u (d i) * α (b i) := by rfl

/-- Basis-independent dual-basis evaluation of `principalVMinusContraction`. -/
theorem principalVMinusContraction_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u : TangentSpace I x) :
    principalVMinusContraction g x Φ α u =
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      ∑ i, principalVMinusForm g x Φ u (d i) * α (b i) := by
  rw [principalVMinusContraction_def]
  simpa only [principalVMinusFormBilin_apply, prodBilinComplex, LinearMap.mk₂_apply,
    ContinuousLinearMap.coe_coe] using
    sum_dualBasis_complex_eq (g x).toBilinForm (g.nondegenerate x)
      (prodBilinComplex (principalVMinusFormBilin g x Φ u) α.toLinearMap)
      (Module.finBasis ℝ (TangentSpace I x)) b

/-- Evaluation of `principalVMinusContraction` in any Lorentzian orthonormal basis `e`. -/
theorem principalVMinusContraction_eq_sum_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u : TangentSpace I x) :
    principalVMinusContraction g x Φ α u =
      ∑ i : Fin 4, (lorentzSign4 i : ℂ) * principalVMinusForm g x Φ u (e i) * α (e i) := by
  rw [principalVMinusContraction_eq_sum_dualBasis g x e Φ α u]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dualBasis_eq_lorentzBasis (g x).toBilinForm (g.nondegenerate x) e he i,
      ← principalVMinusFormBilin_apply, map_smul, Complex.real_smul, principalVMinusFormBilin_apply]

/-- Right `ℂ`-scalar linearity of `principalVMinusContraction`. -/
@[simp] theorem principalVMinusContraction_smul_right (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (c : ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u : TangentSpace I x) :
    principalVMinusContraction g x Φ (c • α) u = c * principalVMinusContraction g x Φ α u := by
  simp only [principalVMinusContraction_def, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `ℝ`-linearity of `principalVMinusContraction` in the tangent vector `u`. -/
theorem principalVMinusContraction_add_vec (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u₁ u₂ : TangentSpace I x) :
    principalVMinusContraction g x Φ α (u₁ + u₂) =
      principalVMinusContraction g x Φ α u₁ + principalVMinusContraction g x Φ α u₂ := by
  simp only [principalVMinusContraction_def, ← principalVMinusFormBilin_apply, map_add,
    LinearMap.add_apply, add_mul, Finset.sum_add_distrib]

/-- `ℝ`-scalar homogeneity of `principalVMinusContraction` in the tangent vector `u`. -/
theorem principalVMinusContraction_smul_vec (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (r : ℝ) (u : TangentSpace I x) :
    principalVMinusContraction g x Φ α (r • u) =
      (r : ℂ) * principalVMinusContraction g x Φ α u := by
  simp only [principalVMinusContraction_def, ← principalVMinusFormBilin_apply, map_smul,
    LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- The self-dual metric `selfDualMetricG` acts as the identity contraction on any self-dual
bivector `Φ ∈ SelfDualBivector g o x` in any Lorentzian orthonormal basis `e`. -/
theorem selfDualMetricG_contract_mem_selfDual
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : SelfDualBivector g o x) (a b : Fin 4) :
    (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        selfDualMetricG g o x (e a) (e b) (e p) (e q) * Φ.val (e p) (e q) = Φ.val (e a) (e b) := by
  obtain ⟨hΦ0, hΦs⟩ := (mem_selfDualBivector_iff g o x Φ.val).mp Φ.property
  have hanti (p q : Fin 4) : Φ.val (e p) (e q) = -Φ.val (e q) (e p) :=
    eq_neg_of_add_eq_zero_left (by simpa [hΦ0] using hΦ0 (e p + e q))
  have hstar := congrArg (fun Ψ : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ Ψ (e a) (e b)) hΦs
  rw [bivectorHodgeStar_eq_sum_lorentzBasis g o x e he] at hstar
  simp only [LinearMap.smul_apply, smul_eq_mul] at hstar
  have hε2 (i : Fin 4) : (lorentzSign4 i : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, lorentzSign4_sq, Complex.ofReal_one]
  have hG : ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
      (bivectorMetricG g x (e a) (e b) (e p) (e q) : ℂ) * Φ.val (e p) (e q) =
        2 * Φ.val (e a) (e b) := by
    simp only [bivectorMetricG_apply, he, Complex.ofReal_sub, Complex.ofReal_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero]
    rw [show ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
          ((if a = p then (lorentzSign4 a : ℂ) else 0) *
            (if b = q then (lorentzSign4 b : ℂ) else 0)) * Φ.val (e p) (e q) = Φ.val (e a) (e b) by
          simp
          linear_combination (lorentzSign4 b : ℂ) ^ 2 * Φ.val (e a) (e b) * hε2 a +
            Φ.val (e a) (e b) * hε2 b,
      show ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
          ((if a = q then (lorentzSign4 a : ℂ) else 0) *
            (if b = p then (lorentzSign4 b : ℂ) else 0)) * Φ.val (e p) (e q) = -Φ.val (e a) (e b) by
          simp [hanti b a]
          linear_combination (lorentzSign4 b : ℂ) ^ 2 * Φ.val (e a) (e b) * hε2 a +
            Φ.val (e a) (e b) * hε2 b]; ring
  rw [show (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        selfDualMetricG g o x (e a) (e b) (e p) (e q) * Φ.val (e p) (e q) =
      (-Complex.I / 2) * ((1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4,
        (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        (lorentzianVolumeForm g o x ![e a, e b, e p, e q] : ℂ) * Φ.val (e p) (e q)) +
      (1 / 4 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        (bivectorMetricG g x (e a) (e b) (e p) (e q) : ℂ) * Φ.val (e p) (e q) by
    simp only [selfDualMetricG_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum2_congr fun _ _ ↦ by ring, hstar, hG]
  linear_combination -Φ.val (e a) (e b) * Complex.I_sq / 2

/-- Closed-form Lorentz-basis evaluation of `selfDualMetricG g o x (e 0) (e 1)` on `(e p, e q)`. -/
theorem selfDualMetricG_lorentz01_eval
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) (p q : Fin 4) :
    selfDualMetricG g o x (e 0) (e 1) (e p) (e q) =
      if p = 0 ∧ q = 1 then -(1 / 2 : ℂ)
      else if p = 1 ∧ q = 0 then (1 / 2 : ℂ)
      else if p = 2 ∧ q = 3 then -(Complex.I / 2)
      else if p = 3 ∧ q = 2 then Complex.I / 2 else 0 := by
  rw [selfDualMetricG_apply, lorentzianVolumeForm_eq_det_of_lorentzBasis g o x e hori he,
    basis_det_eq_delta e, bivectorMetricG_apply]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    simp [he, Matrix.det_fin_four, delta4Z, lorentzSign4_zero, lorentzSign4_one] <;> ring

/-- Evaluation of `principalVMinusContraction` against `selfDualMetricG g o x (e 0) (e 1)` on an
oriented Lorentzian orthonormal basis `e`. -/
theorem principalVMinusContraction_selfDualMetricG_lorentz01
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (α : TangentSpace I x →L[ℝ] ℂ) (a : Fin 4) :
    principalVMinusContraction g x (selfDualMetricG g o x (e 0) (e 1)) α (e a) =
      if a = 0 then 2 * α (e 0) else if a = 1 then 2 * α (e 1) else 0 := by
  have hG01 := selfDualMetricG_lorentz01_eval g o x e hori he
  have hnorm : principalBivectorNormSq g x (selfDualMetricG g o x (e 0) (e 1)) = 1 := by
    rw [principalBivectorNormSq_eq_sum_lorentzBasis g x e he,
      show (∑ i : Fin 4, ∑ j : Fin 4, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
        selfDualMetricG g o x (e 0) (e 1) (e i) (e j) ^ 2) = -1 by
        simp only [Fin.sum_univ_four, Fin.isValue, hG01, lorentzSign4_zero,
          lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
        norm_num; ring_nf; simp only [Complex.I_sq]; ring, norm_neg, norm_one]
  have hform (p q : Fin 4) :
      principalVMinusForm g x (selfDualMetricG g o x (e 0) (e 1)) (e p) (e q) =
        if p = 0 ∧ q = 0 then -2 else if p = 1 ∧ q = 1 then 2 else 0 := by
    rw [principalVMinusForm_def, hnorm, principalBivectorHermitian_eq_sum_lorentzBasis g x e he]
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_four, Fin.isValue, hG01, he, lorentzSign4_zero, lorentzSign4_one,
        lorentzSign4_two, lorentzSign4_three, Fin.reduceEq, and_self, and_false, false_and,
        ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, Complex.star_def,
        map_div₀, map_neg, map_zero, map_one, map_ofNat, Complex.conj_I, mul_zero, zero_mul,
        add_zero, zero_add, neg_mul, mul_neg, neg_neg, one_mul, div_mul_div_comm,
        Complex.I_mul_I] <;> ring
  rw [principalVMinusContraction_eq_sum_lorentzBasis g x e he]
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Fin.isValue, hform, lorentzSign4_zero, lorentzSign4_one,
      lorentzSign4_two, lorentzSign4_three, Fin.reduceEq, and_self, and_false, false_and,
        ↓reduceIte,
      Complex.ofReal_neg, Complex.ofReal_one, mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- Predicate characterizing principal self-dual eigen-bivectors of `selfDualWeylEndo g o x` for
eigenvalue `-2 w(x)`. -/
def IsPrincipalSelfDualBivectorAt [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (Φ : SelfDualBivector g o x) : Prop :=
  Φ ∈ LinearMap.ker (selfDualWeylEndo g o x +
    (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x)))

theorem isPrincipalSelfDualBivectorAt_def [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (Φ : SelfDualBivector g o x) :
    IsPrincipalSelfDualBivectorAt g o x Φ ↔
      Φ ∈ LinearMap.ker (selfDualWeylEndo g o x +
        (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x))) := Iff.rfl

/-- Intrinsic principal timelike two-plane annihilation obstruction on `α` at `x : M`. -/
def IsAnnihilatingPrincipalVMinus [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (α : TangentSpace I x →L[ℝ] ℂ) : Prop :=
  ∀ Φ : SelfDualBivector g o x, IsPrincipalSelfDualBivectorAt g o x Φ →
    ∀ u : TangentSpace I x, principalVMinusContraction g x Φ.val α u = 0

theorem isAnnihilatingPrincipalVMinus_def [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) (α : TangentSpace I x →L[ℝ] ℂ) :
    IsAnnihilatingPrincipalVMinus g o x α ↔
      ∀ Φ ∈ LinearMap.ker (selfDualWeylEndo g o x +
          (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x))),
        ∀ u : TangentSpace I x, principalVMinusContraction g x Φ.val α u = 0 := Iff.rfl

/-- Nonzero complex scaling of `α` preserves `IsAnnihilatingPrincipalVMinus`. -/
theorem isAnnihilatingPrincipalVMinus_smul_iff [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) {c : ℂ} (hc : c ≠ 0)
    (α : TangentSpace I x →L[ℝ] ℂ) :
    IsAnnihilatingPrincipalVMinus g o x (c • α) ↔ IsAnnihilatingPrincipalVMinus g o x α := by
  simp only [isAnnihilatingPrincipalVMinus_def, principalVMinusContraction_smul_right,
    mul_eq_zero, hc, false_or]

/-! ### 2. Orientation-Reversal Invariance -/

section OrientationInvariance
private lemma principalBivectorNormSq_conjBilin (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) :
    principalBivectorNormSq g x (conjBilin Φ) = principalBivectorNormSq g x Φ := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [principalBivectorNormSq_def, principalBivectorNormSq_def]
  change ‖∑ i, ∑ j, star (Φ (d i) (d j)) * star (Φ (b i) (b j))‖ =
    ‖∑ i, ∑ j, Φ (d i) (d j) * Φ (b i) (b j)‖
  rw [show (∑ i, ∑ j, star (Φ (d i) (d j)) * star (Φ (b i) (b j))) =
      star (∑ i, ∑ j, Φ (d i) (d j) * Φ (b i) (b j)) by
    simp only [Complex.star_def, map_sum, map_mul], norm_star]
variable [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin 4))
omit [T2Space M] in
private lemma conjBilin_mem_selfDualBivector_neg {x : M}
    {Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ}
    (hΦ : Φ ∈ SelfDualBivector g o x) : conjBilin Φ ∈ SelfDualBivector g (-o) x := by
  obtain ⟨hΦ0, hΦs⟩ := (mem_selfDualBivector_iff g o x Φ).mp hΦ
  rw [mem_selfDualBivector_iff]; refine ⟨fun u ↦ by simp [conjBilin, hΦ0 u], ?_⟩
  ext c d
  have h1 := congrArg (fun Ψ : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ star (Ψ c d)) hΦs
  simp only [bivectorHodgeStar_def, lorentzianVolumeForm_neg, neg_apply, Complex.ofReal_neg,
    conjBilin, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
    map_sum, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_mul,
    Finset.sum_neg_distrib] at h1 ⊢
  linear_combination -h1

private lemma conjBilin_mem_ker_neg {x : M} {Φ : SelfDualBivector g o x}
    (hΦ : Φ ∈ LinearMap.ker (selfDualWeylEndo g o x +
      (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x)))) :
    (⟨conjBilin Φ.val, conjBilin_mem_selfDualBivector_neg g o Φ.property⟩ : SelfDualBivector g
        (-o) x) ∈
      LinearMap.ker (selfDualWeylEndo g (-o) x +
        (2 * weylScalarW g (-o) x) • (1 : Module.End ℂ (SelfDualBivector g (-o) x))) := by
  have hendo : (selfDualWeylEndo g (-o) x
      ⟨conjBilin Φ.val, conjBilin_mem_selfDualBivector_neg g o Φ.property⟩).val =
      conjBilin (selfDualWeylEndo g o x Φ).val := by
    by_cases hgx : g.signature x = (3, 1)
    · ext a u
      simp only [conjBilin, LinearMap.mk₂_apply]
      rw [selfDualWeylEndo_apply g (-o) hgx, selfDualWeylEndo_apply g o hgx]
      simp only [LinearMap.mk₂_apply, selfDualWeyl_neg_apply, Complex.star_def, map_mul,
        map_sum, map_div₀, map_one, map_ofNat]
    · ext a u; simp [selfDualWeylEndo_eq_zero_of_signature_ne g (-o) hgx,
        selfDualWeylEndo_eq_zero_of_signature_ne g o hgx, conjBilin]
  rw [LinearMap.mem_ker] at hΦ ⊢; refine Subtype.ext ?_
  change (selfDualWeylEndo g (-o) x _).val + (2 * weylScalarW g (-o) x) • conjBilin Φ.val = 0
  rw [hendo, weylScalarW_neg]; ext a b
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, SetLike.val_smul,
    one_apply_eq_self, Submodule.coe_zero, LinearMap.zero_apply, conjBilin, LinearMap.mk₂_apply,
    smul_eq_mul, Complex.star_def, map_add, map_mul, map_ofNat, map_zero] using
    congrArg (fun Ψ : SelfDualBivector g o x ↦ star (Ψ.val a b)) hΦ

omit [T2Space M] in
private lemma principalBivectorHermitian_real_of_mem_selfDualBivector (x : M)
    {Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ}
    (hΦ : Φ ∈ SelfDualBivector g o x) (u v : TangentSpace I x) :
    star (principalBivectorHermitian g x Φ u v) = principalBivectorHermitian g x Φ u v := by
  obtain ⟨hΦ0, hΦs⟩ := (mem_selfDualBivector_iff g o x Φ).mp hΦ
  obtain ⟨e, ε, hori, hε, he⟩ := exists_oriented_pseudoOrthonormalBasis g o x
  have hanti (p q : TangentSpace I x) : Φ p q = -Φ q p :=
    eq_neg_of_add_eq_zero_left (by simpa [hΦ0] using hΦ0 (p + q))
  have hsd (c d : Fin 4) :
      dualClosedC ε (fun p q ↦ Φ (e p) (e q)) c d = Complex.I * Φ (e c) (e d) := by
    have h1 := congrArg (fun Ψ : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ Ψ (e c) (e d)) hΦs
    rw [bivectorHodgeStar_eq_sum_dualBasis g o x e,
      lorentzianVolumeForm_eq_det_of_pseudoOrthonormal g o x e ε hori hε he] at h1
    simp only [LinearMap.smul_apply, smul_eq_mul] at h1
    rw [← h1, ← dualSumC_eq_dualClosedC ε (fun p q ↦ Φ (e p) (e q)) (fun p q ↦ hanti (e p) (e q))]
    congr 1; refine sum2_congr fun p q ↦ ?_
    rw [dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e ε hε he p,
      dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e ε hε he q,
      basis_det_eq_delta e, Complex.ofReal_intCast]
    simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring
  have hH : conjBilin (principalBivectorHermitianBilin g x Φ) =
      principalBivectorHermitianBilin g x Φ := e.ext fun a ↦ e.ext fun b ↦ by
    simp only [conjBilin, LinearMap.mk₂_apply, principalBivectorHermitianBilin_apply,
      principalBivectorHermitian_eq_sum_dualBasis g x e]
    rw [show (∑ j : Fin 4, Φ (e a) ((g x).toBilinForm.dualBasis (g.nondegenerate x) e j) *
          star (Φ (e j) (e b))) = ∑ j : Fin 4, (ε j : ℂ) * Φ (e a) (e j) * star (Φ (e j) (e b)) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e ε hε he j,
          map_smul, Complex.real_smul]]
    exact dualClosedC_selfDual_hermitian_real hε (fun p ↦ hΦ0 (e p))
      (fun p q ↦ hanti (e p) (e q)) hsd a b
  simpa only [conjBilin, LinearMap.mk₂_apply, principalBivectorHermitianBilin_apply] using
    congrArg (fun L : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ L u v) hH

/-- Orientation-reversal invariance of `IsAnnihilatingPrincipalVMinus` for any 1-form `α`. -/
@[simp] theorem isAnnihilatingPrincipalVMinus_neg_iff (x : M) (α : TangentSpace I x →L[ℝ] ℂ) :
    IsAnnihilatingPrincipalVMinus g (-o) x α ↔ IsAnnihilatingPrincipalVMinus g o x α := by
  have himp (o₁ : TauCeti.Manifold.Orientation I M (Fin 4)) :
      IsAnnihilatingPrincipalVMinus g (-o₁) x α → IsAnnihilatingPrincipalVMinus g o₁ x α := by
    intro h Φ hΦ u
    have hu := h ⟨conjBilin Φ.val, conjBilin_mem_selfDualBivector_neg g o₁ Φ.property⟩
      (conjBilin_mem_ker_neg g o₁ hΦ) u
    have hherm (a b : TangentSpace I x) :
        principalBivectorHermitian g x (conjBilin Φ.val) a b =
          principalBivectorHermitian g x Φ.val a b := by
      have hr := principalBivectorHermitian_real_of_mem_selfDualBivector g o₁ x Φ.property a b
      simp only [principalBivectorHermitian_def, conjBilin, LinearMap.mk₂_apply] at hr ⊢
      simpa only [Complex.star_def, map_sum, map_mul, starRingEnd_self_apply] using hr
    simpa only [principalVMinusContraction_def, principalVMinusForm_def,
      principalBivectorNormSq_conjBilin, hherm] using hu
  exact ⟨himp o, fun h ↦ himp (-o) (by simpa only [neg_neg] using h)⟩

/-- Orientation-reversal invariance of `IsAnnihilatingPrincipalVMinus` on `conformalWeylOneForm`. -/
theorem isAnnihilatingPrincipalVMinus_conformalWeylOneForm_neg_iff (x : M) :
    IsAnnihilatingPrincipalVMinus g (-o) x (conformalWeylOneForm g (-o) x) ↔
      IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) := by
  have himp (o₁ : TauCeti.Manifold.Orientation I M (Fin 4)) :
      IsAnnihilatingPrincipalVMinus g (-o₁) x (conformalWeylOneForm g (-o₁) x) →
        IsAnnihilatingPrincipalVMinus g o₁ x (conformalWeylOneForm g o₁ x) := by
    intro h Φ hΦ u
    have hu := h ⟨conjBilin Φ.val, conjBilin_mem_selfDualBivector_neg g o₁ Φ.property⟩
      (conjBilin_mem_ker_neg g o₁ hΦ) u
    have hst : principalVMinusContraction g x (conjBilin Φ.val) (conformalWeylOneForm g (-o₁) x) u =
        star (principalVMinusContraction g x Φ.val (conformalWeylOneForm g o₁ x) u) := by
      rw [principalVMinusContraction_def, principalVMinusContraction_def]
      simp only [principalVMinusForm_def, principalBivectorNormSq_conjBilin]
      simp only [principalBivectorHermitian_def, conjBilin, LinearMap.mk₂_apply,
        conformalWeylOneForm_neg_apply, Complex.star_def, map_sum, map_add, map_mul, map_ofNat,
        Complex.conj_ofReal, starRingEnd_self_apply]
    rwa [hst, star_eq_zero] at hu
  exact ⟨himp o, fun h ↦ himp (-o) (by simpa only [neg_neg] using h)⟩
end OrientationInvariance

/-! ### 3. Conformal-Rescaling Invariance -/

section ConformalInvariance
variable (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)

/-- Four-dimensional conformal invariance of `bivectorHodgeStar` under `conformalScaleNeZero`. -/
theorem bivectorHodgeStar_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    bivectorHodgeStar (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x = bivectorHodgeStar g o x := by
  ext Φ c d; rw [bivectorHodgeStar_def, bivectorHodgeStar_def]; dsimp only
  congr 1; refine sum2_congr fun p q ↦ ?_
  rw [lorentzianVolumeForm_conformalScaleNeZero g Θ hΘ hΘ_ne o x,
    dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x _ p,
    dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x _ q]
  simp only [smul_apply, smul_eq_mul, map_smul, LinearMap.smul_apply,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.real_smul]; ring

/-- Four-dimensional conformal invariance of `SelfDualBivector` under `conformalScaleNeZero`. -/
theorem selfDualBivector_conformalScaleNeZero
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    SelfDualBivector (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x = SelfDualBivector g o x := by
  ext Φ; simp only [mem_selfDualBivector_iff, bivectorHodgeStar_conformalScaleNeZero]

/-- Conformal rescaling law of `principalVMinusContraction`: factor `(Θ x : ℂ) ^ 4`. -/
theorem principalVMinusContraction_conformalScaleNeZero (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (α : TangentSpace I x →L[ℝ] ℂ) (u : TangentSpace I x) :
    principalVMinusContraction g x Φ α u =
      (Θ x : ℂ) ^ 4 * principalVMinusContraction (g.conformalScaleNeZero Θ hΘ hΘ_ne) x Φ α u := by
  let g₁ := g.conformalScaleNeZero Θ hΘ hΘ_ne; let b := Module.finBasis ℝ (TangentSpace I x)
  have hnorm : principalBivectorNormSq g x Φ = Θ x ^ 4 * principalBivectorNormSq g₁ x Φ := by
    rw [principalBivectorNormSq_def, principalBivectorNormSq_def]
    have hsum : (∑ i, ∑ j, Φ ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) * Φ (b i) (b j)) =
        (Θ x : ℂ) ^ 4 * ∑ i, ∑ j, Φ ((g₁ x).toBilinForm.dualBasis (g₁.nondegenerate x) b i)
          ((g₁ x).toBilinForm.dualBasis (g₁.nondegenerate x) b j) * Φ (b i) (b j) := by
      simp only [Finset.mul_sum]; refine sum2_congr fun i j ↦ ?_
      rw [dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x b i,
        dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x b j]
      simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, Complex.ofReal_pow]; ring
    change ‖∑ i, ∑ j, Φ ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) * Φ (b i) (b j)‖ = _
    rw [hsum, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show |Θ x| ^ 4 = (|Θ x| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hherm (a c : TangentSpace I x) : principalBivectorHermitian g x Φ a c =
      (Θ x : ℂ) ^ 2 * principalBivectorHermitian g₁ x Φ a c := by
    simp only [principalBivectorHermitian_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x _ j]
      simp only [map_smul, Complex.real_smul, Complex.ofReal_pow]; ring
  have hform (a c : TangentSpace I x) :
      principalVMinusForm g x Φ a c = (Θ x : ℂ) ^ 2 * principalVMinusForm g₁ x Φ a c := by
    have hscC : (g₁ x a c : ℂ) = (Θ x : ℂ) ^ 2 * (g x a c : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
        congrArg ((↑) : ℝ → ℂ) (g.conformalScaleNeZero_apply Θ hΘ hΘ_ne x a c)
    rw [principalVMinusForm_def, principalVMinusForm_def, hnorm, hherm, Complex.ofReal_mul,
      Complex.ofReal_pow, hscC]; ring
  simp only [principalVMinusContraction_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hform, dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x _ i, ← principalVMinusFormBilin_apply,
      map_smul, Complex.real_smul, Complex.ofReal_pow, principalVMinusFormBilin_apply]; ring
variable [T2Space M] (o : TauCeti.Manifold.Orientation I M (Fin 4))
/-- Conformal invariance of `IsAnnihilatingPrincipalVMinus` for any fixed 1-form `α`. -/
theorem isAnnihilatingPrincipalVMinus_conformalScaleNeZero_iff (x : M)
    (α : TangentSpace I x →L[ℝ] ℂ) :
    IsAnnihilatingPrincipalVMinus g o x α ↔
      IsAnnihilatingPrincipalVMinus (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x α := by
  let g₁ := g.conformalScaleNeZero Θ hΘ hΘ_ne
  have hΘC : (Θ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΘ_ne x)
  have hSD : SelfDualBivector g₁ o x = SelfDualBivector g o x :=
    selfDualBivector_conformalScaleNeZero g Θ hΘ hΘ_ne o x
  have hsig : g₁.signature x = g.signature x :=
    signature_scale_pointwise (hΘ_ne x) (g.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
  have hendo (Φ : SelfDualBivector g o x) : (selfDualWeylEndo g o x Φ).val =
      (Θ x : ℂ) ^ 2 • (selfDualWeylEndo g₁ o x ⟨Φ.val, hSD.symm ▸ Φ.property⟩).val := by
    by_cases hgx : g.signature x = (3, 1)
    · ext a u
      rw [selfDualWeylEndo_apply g o hgx, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        selfDualWeylEndo_apply g₁ o (hsig.trans hgx)]
      dsimp only; rw [← mul_assoc, mul_comm ((Θ x : ℂ) ^ 2), mul_assoc]; congr 1
      simp only [Finset.mul_sum]; refine sum2_congr fun p q ↦ ?_
      rw [selfDualWeyl_conformalScaleNeZero g Θ hΘ hΘ_ne o x,
        dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x _ p,
        dualBasis_conformalScaleNeZero g Θ hΘ hΘ_ne x _ q]
      simp only [LinearMap.smul_apply, map_smul, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
      field_simp; ring
    · simp [selfDualWeylEndo_eq_zero_of_signature_ne g o hgx,
        selfDualWeylEndo_eq_zero_of_signature_ne g₁ o (by rwa [hsig])]
  have hker (Φ : SelfDualBivector g o x) :
      Φ ∈ LinearMap.ker (selfDualWeylEndo g o x +
          (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x))) ↔
        (⟨Φ.val, hSD.symm ▸ Φ.property⟩ : SelfDualBivector g₁ o x) ∈
          LinearMap.ker (selfDualWeylEndo g₁ o x +
            (2 * weylScalarW g₁ o x) • (1 : Module.End ℂ (SelfDualBivector g₁ o x))) := by
    simp only [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, SetLike.val_smul, one_apply_eq_self, Submodule.coe_zero]
    rw [hendo Φ, weylScalarW_conformalScaleNeZero g Θ hΘ hΘ_ne o x,
      show (2 * ((Θ x : ℂ) ^ 2 * weylScalarW g₁ o x)) • Φ.val =
        (Θ x : ℂ) ^ 2 • ((2 * weylScalarW g₁ o x) • Φ.val) by rw [smul_smul]; congr 1; ring,
      ← smul_add, smul_eq_zero, or_iff_right (pow_ne_zero 2 hΘC)]
  refine ⟨fun h Φ₁ hΦ₁ u ↦ ?_, fun h Φ hΦ u ↦ ?_⟩
  · have hu := h ⟨Φ₁.val, hSD ▸ Φ₁.property⟩ ((hker ⟨Φ₁.val, hSD ▸ Φ₁.property⟩).mpr hΦ₁) u
    rw [principalVMinusContraction_conformalScaleNeZero g Θ hΘ hΘ_ne x Φ₁.val α u,
      mul_eq_zero] at hu
    exact hu.resolve_left (pow_ne_zero 4 hΘC)
  · rw [principalVMinusContraction_conformalScaleNeZero g Θ hΘ hΘ_ne x Φ.val α u,
      h ⟨Φ.val, hSD.symm ▸ Φ.property⟩ ((hker Φ).mp hΦ) u, mul_zero]

/-- Conformal invariance of `IsAnnihilatingPrincipalVMinus` on `conformalWeylOneForm`. -/
theorem isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_iff {x : M}
    (hW : g.weylScalar x ≠ 0)
    (ha : weylScalarA (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x ≠ 0) :
    IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) ↔
      IsAnnihilatingPrincipalVMinus (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x
        (conformalWeylOneForm (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x) := by
  rw [conformalWeylOneForm_conformalScaleNeZero g Θ hΘ hΘ_ne o hW ha,
    isAnnihilatingPrincipalVMinus_smul_iff g o x
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hΘ_ne x))),
    isAnnihilatingPrincipalVMinus_conformalScaleNeZero_iff g Θ hΘ hΘ_ne o x]

/-- Lorentzian specialization of conformal invariance of `IsAnnihilatingPrincipalVMinus`. -/
theorem
    isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_of_isLorentzianMetric
    (hg : IsLorentzianMetric 3 g) {x : M} (hW : g.weylScalar x ≠ 0) :
    IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) ↔
      IsAnnihilatingPrincipalVMinus (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x
        (conformalWeylOneForm (g.conformalScaleNeZero Θ hΘ hΘ_ne) o x) :=
  isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_iff g Θ hΘ hΘ_ne o hW
    fun h0 ↦ weylScalarA_ne_zero_of_isLorentzianMetric g o hg hW
      (by rw [weylScalarA_conformalScaleNeZero g Θ hΘ hΘ_ne o x, h0, mul_zero])
end ConformalInvariance

/-! ### 4. Local-Isometry and Open-Restriction Invariance -/

section LocalIsometryInvariance
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}

private lemma principalVMinusContraction_isLocalIsometry (hf : g.IsLocalIsometry g' f) {x : M}
    (Ψ : TangentSpace J (f x) →ₗ[ℝ] TangentSpace J (f x) →ₗ[ℝ] ℂ)
    {α : TangentSpace I x →L[ℝ] ℂ} {α' : TangentSpace J (f x) →L[ℝ] ℂ}
    (hα : ∀ v, α v = α' (mfderiv I J f x v)) (u : TangentSpace I x) :
    principalVMinusContraction g x (pullbackBilin (mfderiv I J f x).toLinearMap Ψ) α u =
      principalVMinusContraction g' (f x) Ψ α' (mfderiv I J f x u) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  have hbm (k) : (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) := by simp [← he]
  have hnorm : principalBivectorNormSq g x (pullbackBilin (mfderiv I J f x).toLinearMap Ψ) =
      principalBivectorNormSq g' (f x) Ψ := by
    rw [principalBivectorNormSq_eq_sum_dualBasis g x b,
      principalBivectorNormSq_eq_sum_dualBasis g' (f x) (b.map e.toLinearEquiv)]
    exact congrArg norm (sum2_congr fun p q ↦ by
      simp only [pullbackBilin, LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe,
        dualBasis_isLocalIsometry hf x e he b, hbm])
  have hherm (a c : TangentSpace I x) :
      principalBivectorHermitian g x (pullbackBilin (mfderiv I J f x).toLinearMap Ψ) a c =
        principalBivectorHermitian g' (f x) Ψ (mfderiv I J f x a) (mfderiv I J f x c) := by
    rw [principalBivectorHermitian_eq_sum_dualBasis g x b,
      principalBivectorHermitian_eq_sum_dualBasis g' (f x) (b.map e.toLinearEquiv)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [pullbackBilin, LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe,
        dualBasis_isLocalIsometry hf x e he b, hbm]
  rw [principalVMinusContraction_eq_sum_dualBasis g x b,
    principalVMinusContraction_eq_sum_dualBasis g' (f x) (b.map e.toLinearEquiv)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [principalVMinusForm_def, principalVMinusForm_def, hnorm, hherm, ← hf.apply_mfderiv,
      dualBasis_isLocalIsometry hf x e he b i, hα, hbm]

private lemma pullbackBilin_mem_selfDualBivector_iff
    (hf : g.IsLocalIsometry g' f) (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) {x : M}
    (ho : IsOrientationPreservingAt o o' f x)
    (Ψ : TangentSpace J (f x) →ₗ[ℝ] TangentSpace J (f x) →ₗ[ℝ] ℂ) :
    pullbackBilin (mfderiv I J f x).toLinearMap Ψ ∈ SelfDualBivector g o x ↔
      Ψ ∈ SelfDualBivector g' o' (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  have hbm (k) : (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) := by simp [← he]
  have hstar_eq (c d : TangentSpace I x) :
      bivectorHodgeStar g o x (pullbackBilin (mfderiv I J f x).toLinearMap Ψ) c d =
        bivectorHodgeStar g' o' (f x) Ψ (mfderiv I J f x c) (mfderiv I J f x d) := by
    rw [bivectorHodgeStar_eq_sum_dualBasis g o x b,
      bivectorHodgeStar_eq_sum_dualBasis g' o' (f x) (b.map e.toLinearEquiv)]
    congr 1; exact sum2_congr fun p q ↦ by
      simp only [pullbackBilin, LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe,
        lorentzianVolumeForm_isLocalIsometry hf o o' ho ![c, d, b p, b q],
        show (fun i : Fin 4 ↦ mfderiv I J f x (![c, d, b p, b q] i)) =
            ![mfderiv I J f x c, mfderiv I J f x d, mfderiv I J f x (b p), mfderiv I J f x (b q)] by
          ext i; fin_cases i <;> rfl, dualBasis_isLocalIsometry hf x e he b, hbm]
  simp only [mem_selfDualBivector_iff]
  refine ⟨fun ⟨h0, hs⟩ ↦ ⟨fun u' ↦ ?_, ?_⟩, fun ⟨h0, hs⟩ ↦ ⟨fun u ↦ h0 _, ?_⟩⟩
  · simpa only [pullbackBilin, LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe, ← he,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h0 (e.symm u')
  · ext c' d'
    have h1 := congrArg (fun T : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ T (e.symm c') (e.symm d')) hs
    rw [hstar_eq] at h1
    simpa only [LinearMap.smul_apply, smul_eq_mul, pullbackBilin, LinearMap.mk₂_apply,
      ContinuousLinearMap.coe_coe, ← he, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using h1
  · ext c d; rw [hstar_eq, hs]; rfl

private lemma isAnnihilatingPrincipalVMinus_isLocalIsometry_of_orientationPreserving
    [T2Space M] [T2Space N] (hf : g.IsLocalIsometry g' f)
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) {x : M}
    (ho : IsOrientationPreservingAt o o' f x)
    {α : TangentSpace I x →L[ℝ] ℂ} {α' : TangentSpace J (f x) →L[ℝ] ℂ}
    (hα : ∀ v, α v = α' (mfderiv I J f x v)) :
    IsAnnihilatingPrincipalVMinus g o x α ↔ IsAnnihilatingPrincipalVMinus g' o' (f x) α' := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x; let b := Module.finBasis ℝ (TangentSpace I x)
  have hbm (k) : (b.map e.toLinearEquiv) k = mfderiv I J f x (b k) := by simp [← he]
  have hsig : g.signature x = g'.signature (f x) := signature_isLocalIsometry hf x
  have hmem (Ψ : SelfDualBivector g' o' (f x)) :=
    (pullbackBilin_mem_selfDualBivector_iff hf o o' ho Ψ.val).mpr Ψ.property
  have hendo (Ψ : SelfDualBivector g' o' (f x)) :
      (selfDualWeylEndo g o x ⟨pullbackBilin (mfderiv I J f x).toLinearMap Ψ.val, hmem Ψ⟩).val =
        pullbackBilin (mfderiv I J f x).toLinearMap (selfDualWeylEndo g' o' (f x) Ψ).val := by
    by_cases hgx : g.signature x = (3, 1)
    · ext a u
      simp only [pullbackBilin, LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe]
      rw [selfDualWeylEndo_eq_sum_dualBasis g o hgx b,
        selfDualWeylEndo_eq_sum_dualBasis g' o' (hsig.symm.trans hgx) (b.map e.toLinearEquiv)]
      congr 1; exact sum2_congr fun p q ↦ by
        simp only [LinearMap.mk₂_apply, selfDualWeyl_isLocalIsometry hf o o' ho,
          dualBasis_isLocalIsometry hf x e he b, hbm]
    · ext a u; simp [selfDualWeylEndo_eq_zero_of_signature_ne g o hgx,
        selfDualWeylEndo_eq_zero_of_signature_ne g' o' (by rwa [← hsig]), pullbackBilin]
  have hker (Ψ : SelfDualBivector g' o' (f x)) :
      (⟨pullbackBilin (mfderiv I J f x).toLinearMap Ψ.val, hmem Ψ⟩ : SelfDualBivector g o x) ∈
        LinearMap.ker (selfDualWeylEndo g o x +
          (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x))) ↔
        Ψ ∈ LinearMap.ker (selfDualWeylEndo g' o' (f x) +
          (2 * weylScalarW g' o' (f x)) • (1 : Module.End ℂ (SelfDualBivector g' o' (f x)))) := by
    simp only [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, SetLike.val_smul, one_apply_eq_self, Submodule.coe_zero]
    rw [hendo Ψ, weylScalarW_isLocalIsometry hf o o' ho]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · ext a' b'
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, pullbackBilin,
        LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe, ← he, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using
        congrArg (fun T : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ T (e.symm a') (e.symm b')) h0
    · ext a u
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, pullbackBilin,
        LinearMap.mk₂_apply, ContinuousLinearMap.coe_coe] using
        congrArg (fun T : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ T (mfderiv I J f x a) (mfderiv I J f x u)) h0
  refine ⟨fun h Ψ hΨ u' ↦ ?_, fun h Φ hΦ u ↦ ?_⟩
  · have hu := h ⟨pullbackBilin (mfderiv I J f x).toLinearMap Ψ.val, hmem Ψ⟩ ((hker Ψ).mpr hΨ)
      (e.symm u')
    rwa [principalVMinusContraction_isLocalIsometry hf Ψ.val hα (e.symm u'),
      show mfderiv I J f x (e.symm u') = u' by rw [← he]; simp] at hu
  · let Ψ₀ := pullbackBilin e.symm.toLinearEquiv.toLinearMap Φ.val
    have hpb : Φ.val = pullbackBilin (mfderiv I J f x).toLinearMap Ψ₀ := by
      ext a c; change Φ.val a c = Φ.val (e.symm (mfderiv I J f x a)) (e.symm (mfderiv I J f x c))
      rw [← he]; simp
    let Ψ : SelfDualBivector g' o' (f x) :=
      ⟨Ψ₀, (pullbackBilin_mem_selfDualBivector_iff hf o o' ho Ψ₀).mp (hpb ▸ Φ.property)⟩
    have hΦeq : Φ = ⟨pullbackBilin (mfderiv I J f x).toLinearMap Ψ.val, hmem Ψ⟩ := Subtype.ext hpb
    rw [hΦeq] at hΦ ⊢; rw [principalVMinusContraction_isLocalIsometry hf Ψ.val hα u]
    exact h Ψ ((hker Ψ).mp hΦ) (mfderiv I J f x u)

/-- Local-isometry invariance of `IsAnnihilatingPrincipalVMinus` (both orientations). -/
theorem isAnnihilatingPrincipalVMinus_isLocalIsometry_iff [T2Space M] [T2Space N]
    (hf : g.IsLocalIsometry g' f) (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) {x : M}
    {α : TangentSpace I x →L[ℝ] ℂ} {α' : TangentSpace J (f x) →L[ℝ] ℂ}
    (hα : ∀ v, α v = α' (mfderiv I J f x v)) :
    IsAnnihilatingPrincipalVMinus g o x α ↔ IsAnnihilatingPrincipalVMinus g' o' (f x) α' := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  rcases TauCeti.Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
      o o' f x e he with ho | ho_rev
  · exact isAnnihilatingPrincipalVMinus_isLocalIsometry_of_orientationPreserving hf o o' ho hα
  · have ho' := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right o o' f x).mpr
      ho_rev
    exact (isAnnihilatingPrincipalVMinus_isLocalIsometry_of_orientationPreserving
      hf o (-o') ho' hα).trans (isAnnihilatingPrincipalVMinus_neg_iff g' o' (f x) α')

/-- Local-isometry invariance of `IsAnnihilatingPrincipalVMinus` on `conformalWeylOneForm`. -/
theorem isAnnihilatingPrincipalVMinus_conformalWeylOneForm_isLocalIsometry_iff [T2Space M]
    [T2Space N] (hf : g.IsLocalIsometry g' f) (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) {x : M} (ha : weylScalarA g o x ≠ 0) :
    IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) ↔
      IsAnnihilatingPrincipalVMinus g' o' (f x) (conformalWeylOneForm g' o' (f x)) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  rcases TauCeti.Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
      o o' f x e he with ho | ho_rev
  · exact isAnnihilatingPrincipalVMinus_isLocalIsometry_of_orientationPreserving hf o o' ho
      (conformalWeylOneForm_isLocalIsometry o o' hf ho ha)
  · have ho' := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right o o' f x).mpr
      ho_rev
    exact (isAnnihilatingPrincipalVMinus_isLocalIsometry_of_orientationPreserving hf o (-o') ho'
      (conformalWeylOneForm_isLocalIsometry o (-o') hf ho' ha)).trans
      (isAnnihilatingPrincipalVMinus_conformalWeylOneForm_neg_iff g' o' (f x))

/-- Open-submanifold restriction invariance of `IsAnnihilatingPrincipalVMinus`. -/
theorem isAnnihilatingPrincipalVMinus_restrictOpenTangentSpace_iff [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : Opens M) (x : U)
    (α : TangentSpace I (x : M) →L[ℝ] ℂ) :
    IsAnnihilatingPrincipalVMinus (g.restrictOpenTangentSpace U) (o.restrict U) x
        (α.comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) ↔
      IsAnnihilatingPrincipalVMinus g o x α :=
  isAnnihilatingPrincipalVMinus_isLocalIsometry_iff (g.isLocalIsometry_subtype_val U)
    (o.restrict U) o fun v ↦ by simp [mfderiv_subtype_val]

/-- Open-submanifold restriction invariance of `IsAnnihilatingPrincipalVMinus` on
`conformalWeylOneForm`. -/
@[simp] theorem isAnnihilatingPrincipalVMinus_conformalWeylOneForm_restrictOpenTangentSpace_iff
    [T2Space M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : Opens M) (x : U) :
    IsAnnihilatingPrincipalVMinus (g.restrictOpenTangentSpace U) (o.restrict U) x
        (conformalWeylOneForm (g.restrictOpenTangentSpace U) (o.restrict U) x) ↔
      IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) :=
  isAnnihilatingPrincipalVMinus_isLocalIsometry_of_orientationPreserving
    (g.isLocalIsometry_subtype_val U) (o.restrict U) o (o.isOrientationPreservingAt_restrict U x)
    fun v ↦ by simpa [mfderiv_subtype_val] using
      conformalWeylOneForm_restrictOpenTangentSpace g o U x v
end LocalIsometryInvariance
end PrincipalVMinus

end Lorentzian

end
