module

public import PaperLib.Geometry.Lorentzian.WeylHodge
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Manifold.Orientation.Euclidean

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# Petrov Type D Characterization and Conformal Invariance in Lorentzian Signature

Complex self-dual bivector space `SelfDualBivector`, self-dual Weyl endomorphism
`selfDualWeylEndo`, Ferrando--Sáez Petrov type D characterization (`a ≠ 0 ∧ D = 0`), conformal
and local-isometry invariance, local conformal type D characterization, and `AdS₂ × ℍ²` / flat
Minkowski witnesses.

## Formalization notes

None.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold TauCeti.Manifold TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff Manifold Matrix Topology
noncomputable section

namespace Lorentzian

/-! ### 1. Algebraic Contraction, Hodge Table, and Frame Helpers -/

section AlgHelpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide
private lemma upd2 {V : Type*} (x a b c d : V) :
    Function.update ![a, b, x, d] 2 c = ![a, b, c, d] := by ext i; fin_cases i <;> rfl
private lemma upd3 {V : Type*} (x a b c d : V) :
    Function.update ![a, b, c, x] 3 d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl
private lemma sum2_congr {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [AddCommMonoid α]
    {f g : ι₁ → ι₂ → α} (h : ∀ i j, f i j = g i j) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
private lemma sum3_congr {ι₁ ι₂ ι₃ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [AddCommMonoid α] {f g : ι₁ → ι₂ → ι₃ → α} (h : ∀ i j k, f i j k = g i j k) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ j, ∑ k, g i j k :=
  Finset.sum_congr rfl fun i _ ↦ sum2_congr (h i)
private lemma sum4_congr {ι₁ ι₂ ι₃ ι₄ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [AddCommMonoid α] {f g : ι₁ → ι₂ → ι₃ → ι₄ → α}
    (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l :=
  Finset.sum_congr rfl fun i _ ↦ sum3_congr (h i)
private lemma alt4_swap_pairs {V : Type*} [AddCommGroup V] [Module ℝ V]
    (η : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : η ![a, b, c, d] = η ![c, d, a, b] := by
  have h1 : ![a, b, c, d] ∘ Equiv.swap (0 : Fin 4) 2 = ![c, b, a, d] := by
    ext i; fin_cases i <;> rfl
  have h2 : ![c, b, a, d] ∘ Equiv.swap (1 : Fin 4) 3 = ![c, d, a, b] := by
    ext i; fin_cases i <;> rfl
  rw [← h2, η.map_swap _ (by decide), ← h1, η.map_swap _ (by decide), neg_neg]
private def ofRealBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (B : BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun a b ↦ (B a b : ℂ)) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [Complex.real_smul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [Complex.real_smul])
private def altBilin23 {V : Type*} [AddCommGroup V] [Module ℝ V] (η : V [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (c d : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  ofRealBilin <| LinearMap.mk₂ ℝ (fun p q ↦ η ![c, d, p, q])
    (fun p₁ p₂ q ↦ by rw [← upd2 0 c d (p₁ + p₂), η.map_update_add, upd2, upd2])
    (fun r p q ↦ by rw [← upd2 0 c d (r • p), η.map_update_smul, upd2])
    (fun p q₁ q₂ ↦ by rw [← upd3 0 c d p (q₁ + q₂), η.map_update_add, upd3, upd3])
    (fun r p q ↦ by rw [← upd3 0 c d p (r • q), η.map_update_smul, upd3])
private def prodBilinComplex {V : Type*} [AddCommGroup V] [Module ℝ V] (f₁ f₂ : V →ₗ[ℝ] ℂ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun x y ↦ f₁ x * f₂ y) (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [Complex.real_smul, mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [Complex.real_smul, mul_left_comm])
private lemma sum_dualBasis_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ i, L (g.dualBasis hnd b₁ i) (b₁ i) = ∑ j, L (g.dualBasis hnd b₂ j) (b₂ j) := by
  let mb (f : ℂ →ₗ[ℝ] ℝ) : BilinForm ℝ V := LinearMap.mk₂ ℝ (fun u v ↦ f (L u v))
    (fun _ _ _ ↦ by simp) (fun r u v ↦ by rw [L.map_smul, LinearMap.smul_apply, f.map_smul])
    (fun _ _ _ ↦ by simp) (fun r u v ↦ by rw [(L _).map_smul, f.map_smul])
  refine Complex.ext ?_ ?_ <;> simp only [Complex.re_sum, Complex.im_sum]
  · simpa [mb] using
      (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.reCLM.toLinearMap) b₁).symm.trans
        (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.reCLM.toLinearMap) b₂)
  · simpa [mb] using
      (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.imCLM.toLinearMap) b₁).symm.trans
        (g.metricTrace_eq_sum_dualBasis hnd (mb Complex.imCLM.toLinearMap) b₂)
private lemma sum_dualBasis₂_complex_eq {V ι₁ ι₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ)
    (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ p, ∑ q, Φ (g.dualBasis hnd b₁ p) (g.dualBasis hnd b₁ q) * Ψ (b₁ p) (b₁ q) =
      ∑ p, ∑ q, Φ (g.dualBasis hnd b₂ p) (g.dualBasis hnd b₂ q) * Ψ (b₂ p) (b₂ q) := by
  let d₁ := g.dualBasis hnd b₁; let d₂ := g.dualBasis hnd b₂
  have hq (u₁ u₂) := sum_dualBasis_complex_eq g hnd (prodBilinComplex (Φ u₁) (Ψ u₂)) b₁ b₂
  have hp (v₁ v₂) :=
    sum_dualBasis_complex_eq g hnd (prodBilinComplex (Φ.flip v₁) (Ψ.flip v₂)) b₁ b₂
  exact (Finset.sum_congr rfl fun p _ ↦ hq (d₁ p) (b₁ p)).trans (Finset.sum_comm.trans
    ((Finset.sum_congr rfl fun q _ ↦ hp (d₂ q) (b₂ q)).trans Finset.sum_comm))
private lemma dualBasis_eq_pseudoOrthonormal {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Finite ι] [DecidableEq ι] (g : BilinForm ℝ V) (hnd : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (i : ι) :
    g.dualBasis hnd b i = ε i • b i := by
  refine congrFun ((g.dualBasis_eq_iff hnd b fun k ↦ ε k • b k).2 fun k j ↦ ?_) i
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb k j]; split_ifs <;> simp_all [← sq]
private lemma sum_lorentzBasis_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : BilinForm ℝ V) (hnd : g.Nondegenerate) (e : Module.Basis (Fin 4) ℝ V)
    (he : ∀ i j : Fin 4, g (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ Ψ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    ∑ p : Fin 4, ∑ q : Fin 4, Φ (e p) (e q) * Ψ (g.dualBasis hnd e p) (g.dualBasis hnd e q) =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) * Φ (e p) (e q) * Ψ (e p) (e q) :=
  sum2_congr fun p q ↦ by
    rw [dualBasis_eq_pseudoOrthonormal g hnd e lorentzSign4 lorentzSign4_sq he p,
      dualBasis_eq_pseudoOrthonormal g hnd e lorentzSign4 lorentzSign4_sq he q]
    simp only [map_smul, LinearMap.smul_apply, Complex.real_smul]; ring
private lemma sum_dualBasis_smul_eq_self {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] {g : BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (u : V) : ∑ p, g u (g.dualBasis hnd b p) • b p = u := by
  conv_rhs => rw [← b.sum_repr u]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (· • b p) ?_
  rw [show g u (g.dualBasis hnd b p) = g (∑ i, b.repr u i • b i) (g.dualBasis hnd b p) by
    rw [b.sum_repr u]]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hg.eq (b _) (g.dualBasis hnd b p)]; simp [LinearMap.BilinForm.apply_dualBasis_left]
private lemma bilin_complex_antisymm_of_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Φ : V →ₗ[ℝ] V →ₗ[ℝ] ℂ} (hΦ : ∀ u, Φ u u = 0) (u v : V) : Φ u v = -Φ v u := by
  have h := hΦ (u + v); simp only [map_add, LinearMap.add_apply, hΦ, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h
private def delta4Z (i j k l r c : Fin 4) : ℤ := if ![i, j, k, l] c = r then 1 else 0
private lemma basis_det_eq_delta {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    e.det ![e i, e j, e k, e l] = ((Matrix.of (delta4Z i j k l)).det : ℝ) := by
  rw [e.det_apply, show e.toMatrix ![e i, e j, e k, e l] =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of (delta4Z i j k l)) by
    ext r c; have hv : ![e i, e j, e k, e l] c = e (![i, j, k, l] c) := by fin_cases c <;> rfl
    simp [Module.Basis.toMatrix_apply, hv, delta4Z, Finsupp.single_apply, eq_comm],
    ← RingHom.map_det (Int.castRingHom ℝ)]; rfl
private def dualClosedL (f : Fin 4 → Fin 4 → ℂ) (c d : Fin 4) : ℂ :=
  match c, d with
  | 0, 1 => f 2 3 | 1, 0 => -f 2 3 | 0, 2 => -f 1 3 | 2, 0 => f 1 3
  | 0, 3 => f 1 2 | 3, 0 => -f 1 2 | 1, 2 => -f 0 3 | 2, 1 => f 0 3
  | 1, 3 => f 0 2 | 3, 1 => -f 0 2 | 2, 3 => -f 0 1 | 3, 2 => f 0 1 | _, _ => 0
private lemma dualSumL_eq_dualClosedL (f : Fin 4 → Fin 4 → ℂ) (hf : ∀ p q, f p q = -f q p)
    (c d : Fin 4) :
    (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        ((Matrix.of (delta4Z c d p q)).det : ℂ) * f p q = dualClosedL f c d := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Fin.isValue, dualClosedL, Matrix.det_fin_four, Matrix.of_apply,
      delta4Z, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three,
      hf 3 2, hf 3 1, hf 2 1, hf 3 0, hf 2 0, hf 1 0] <;> norm_num <;> ring
private lemma dualClosedL_dualClosedL (f : Fin 4 → Fin 4 → ℂ) (hf : ∀ p q, f p q = -f q p)
    (hf0 : ∀ p, f p p = 0) (c d : Fin 4) : dualClosedL (dualClosedL f) c d = -f c d := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [dualClosedL, hf0, hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, hf 3 2] <;> ring
private lemma trace_conj_fin3 {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : V ≃ₗ[ℂ] (Fin 3 → ℂ)) (f : Module.End ℂ V) :
    LinearMap.trace ℂ V f = Matrix.trace (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3))
      (Pi.basisFun ℂ (Fin 3)) (B.conj f)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin 3)).map B.symm)]; rfl
private lemma conj_pow_endo {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V ≃ₗ[ℂ] W) (f : Module.End ℂ V) (n : ℕ) :
    B.conj (f ^ n) = (B.conj f) ^ n := by
  induction n with
  | zero => ext; simp [LinearEquiv.conj_apply]
  | succ n ih =>
      rw [pow_succ', pow_succ', ← ih]; ext; simp [mul_apply_eq_comp, LinearEquiv.conj_apply]
private lemma finrank_ker_conj {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V ≃ₗ[ℂ] W) (f : Module.End ℂ V) :
    Module.finrank ℂ (LinearMap.ker (B.conj f)) = Module.finrank ℂ (LinearMap.ker f) :=
  LinearEquiv.finrank_eq
    ({ toFun := fun v ↦ ⟨B.symm v.val, LinearMap.mem_ker.mpr (B.injective <| by
        simpa [LinearEquiv.conj_apply] using LinearMap.mem_ker.mp v.property)⟩
       map_add' := fun _ _ ↦ by ext; simp
       map_smul' := fun _ _ ↦ by ext; simp
       invFun := fun v ↦ ⟨B v.val, by simp [LinearEquiv.conj_apply, LinearMap.mem_ker.mp
           v.property]⟩
       left_inv := fun _ ↦ by ext; simp
       right_inv := fun _ ↦ by ext; simp } : LinearMap.ker (B.conj f) ≃ₗ[ℂ] LinearMap.ker f)
private lemma conj_poly {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (B : V ≃ₗ[ℂ] W) (f : Module.End ℂ V) (c₁ c₂ : ℂ) :
    B.conj (f ^ 2 + c₁ • 1 + c₂ • f) = (B.conj f) ^ 2 + c₁ • 1 + c₂ • (B.conj f) := by
  ext; simp [sq, LinearEquiv.conj_apply]
private lemma pow_apply_mem_ker {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Module.End ℂ V} {r : ℂ} {v : V} (hv : v ∈ LinearMap.ker (S - r • 1)) :
    ∀ p : ℕ, (S ^ p) v = (r ^ p) • v := by
  have hSv : S v = r • v := by simpa [LinearMap.mem_ker, sub_eq_zero] using hv
  intro p; induction p with
  | zero => simp
  | succ p ih =>
      rw [show (S ^ (p + 1)) v = (S ^ p) (S v) by rw [pow_succ]; rfl, hSv, map_smul, ih,
        smul_smul, mul_comm, ← pow_succ]
private lemma ker_sub_smul_disjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Module.End ℂ V) {r₁ r₂ : ℂ} (hr : r₁ ≠ r₂) :
    LinearMap.ker (S - r₁ • 1) ⊓ LinearMap.ker (S - r₂ • 1) = ⊥ := by
  rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
  have h1 := pow_apply_mem_ker hv1 1; have h2 := pow_apply_mem_ker hv2 1
  simp only [pow_one] at h1 h2
  exact (smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self] : (r₁ - r₂) • v = 0)).resolve_left
    (sub_ne_zero.mpr hr)
private lemma trace_pow_of_isCompl_ker {S : Module.End ℂ (Fin 3 → ℂ)} {r₁ r₂ : ℂ} (hr : r₁ ≠ r₂)
    (hsup : LinearMap.ker (S - r₁ • 1) ⊔ LinearMap.ker (S - r₂ • 1) = ⊤) (p : ℕ) :
    LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ p) =
      (Module.finrank ℂ (LinearMap.ker (S - r₁ • 1)) : ℂ) * r₁ ^ p +
        (Module.finrank ℂ (LinearMap.ker (S - r₂ • 1)) : ℂ) * r₂ ^ p := by
  let K₁ := LinearMap.ker (S - r₁ • 1); let K₂ := LinearMap.ker (S - r₂ • 1)
  have hi₁ : ∀ v ∈ K₁, (S ^ p) v ∈ K₁ := fun v hv ↦ by
    rw [pow_apply_mem_ker hv]; exact K₁.smul_mem _ hv
  have hi₂ : ∀ v ∈ K₂, (S ^ p) v ∈ K₂ := fun v hv ↦ by
    rw [pow_apply_mem_ker hv]; exact K₂.smul_mem _ hv
  rw [LinearMap.trace_eq_trace_restrict_add_trace_restrict
      ⟨disjoint_iff.mpr (ker_sub_smul_disjoint S hr), codisjoint_iff.mpr hsup⟩ (S ^ p) hi₁ hi₂,
    show (S ^ p).restrict hi₁ = (r₁ ^ p) • 1 from
      LinearMap.ext fun v ↦ Subtype.ext (pow_apply_mem_ker v.property p),
    show (S ^ p).restrict hi₂ = (r₂ ^ p) • 1 from
      LinearMap.ext fun v ↦ Subtype.ext (pow_apply_mem_ker v.property p)]; simp [mul_comm]
private lemma petrovTypeD_fin3_alg {S : Module.End ℂ (Fin 3 → ℂ)}
    (htr : LinearMap.trace ℂ (Fin 3 → ℂ) S = 0) :
    (∃ w : ℂ, w ≠ 0 ∧ Module.finrank ℂ (LinearMap.ker (S - w • 1)) = 2 ∧
        Module.finrank ℂ (LinearMap.ker (S + (2 * w) • 1)) = 1) ↔
      4 * LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ 2) ≠ 0 ∧
        S ^ 2 - ((4 * LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ 2)) / 12) • 1 -
          ((8 * LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ 3)) /
            (2 * (4 * LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ 2)))) • S = 0 := by
  let a := 4 * LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ 2)
  let b := 8 * LinearMap.trace ℂ (Fin 3 → ℂ) (S ^ 3); constructor
  · rintro ⟨w, hw, hk1, hk2⟩
    let K₁ := LinearMap.ker (S - w • 1); let K₂ := LinearMap.ker (S - (-(2 * w)) • 1)
    have hk2' : Module.finrank ℂ K₂ = 1 :=
      (congrArg (fun T : Module.End ℂ _ ↦ Module.finrank ℂ (LinearMap.ker T))
        (LinearMap.ext fun _ ↦ by simp [sub_eq_add_neg])).trans hk2
    have hne : w ≠ -(2 * w) := fun h ↦ hw (by linear_combination h / 3)
    have hsup : K₁ ⊔ K₂ = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
      rw [ker_sub_smul_disjoint S hne, finrank_bot, add_zero, hk1, hk2'] at hs
      simpa [Module.finrank_fin_fun] using hs
    have htrp (p) := trace_pow_of_isCompl_ker hne hsup p; rw [hk1, hk2'] at htrp
    have ha : a = 24 * w ^ 2 := by dsimp [a]; rw [htrp 2]; norm_num; ring
    have hb : b = -48 * w ^ 3 := by dsimp [b]; rw [htrp 3]; norm_num; ring
    refine ⟨by change a ≠ 0; rw [ha]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hw), ?_⟩
    change S ^ 2 - (a / 12) • 1 - (b / (2 * a)) • S = 0
    rw [show a / 12 = 2 * w ^ 2 by rw [ha]; ring,
      show b / (2 * a) = -w by rw [ha, hb]; field_simp; ring]
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (by rw [hsup]; trivial : v ∈ K₁ ⊔ K₂)
    have h11 := pow_apply_mem_ker hv₁ 1; have h12 := pow_apply_mem_ker hv₁ 2
    have h21 := pow_apply_mem_ker hv₂ 1; have h22 := pow_apply_mem_ker hv₂ 2; simp at h11 h21
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
      h12, h22, h11, h21, LinearMap.zero_apply]; module
  · rintro ⟨ha_ne, hpoly⟩; let u := b / (2 * a); let v := a / 12
    obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (u ^ 2 + 4 * v)
    let r₁ := (u + δ) / 2; let r₂ := (u - δ) / 2
    have hsum_r : r₁ + r₂ = u := by dsimp [r₁, r₂]; ring
    have hmul_r : r₁ * r₂ = -v := by
      dsimp [r₁, r₂]
      rw [show ((u + δ) / 2) * ((u - δ) / 2) = (u ^ 2 - δ * δ) / 4 by ring, ← hδ]; ring
    have hfac (x y : ℂ) (hs : x + y = u) (hm : x * y = -v) : (S - x • 1) * (S - y • 1) = 0 := by
      rw [show (S - x • 1) * (S - y • 1) = S ^ 2 - (x + y) • S + (x * y) • 1 from
        LinearMap.ext fun _ ↦ by simp [sq, mul_apply_eq_comp, smul_sub, add_smul]; module,
        hs, hm, show S ^ 2 - u • S + (-v) • 1 = S ^ 2 - v • 1 - u • S from
        LinearMap.ext fun _ ↦ by simp; module]; exact hpoly
    have hfac1 := hfac r₁ r₂ hsum_r hmul_r
    have hfac2 := hfac r₂ r₁ (add_comm r₁ r₂ ▸ hsum_r) (mul_comm r₁ r₂ ▸ hmul_r)
    by_cases hr : r₁ = r₂
    · have hnil : (S - r₁ • 1) ^ 2 = 0 := by rw [sq]; nth_rw 2 [hr]; exact hfac1
      have htr0 := (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, hnil⟩).eq_zero
      rw [map_sub, htr, map_smul, LinearMap.trace_one, Module.finrank_fin_fun] at htr0
      have hr0 : r₁ = 0 := (mul_eq_zero.mp (by linear_combination -htr0 :
        (3 : ℂ) * r₁ = 0)).resolve_left (by norm_num)
      exact absurd (by change a = 0; simp [a, show S ^ 2 = 0 by simpa [hr0, ← sq] using hnil]) ha_ne
    · let K₁ := LinearMap.ker (S - r₁ • 1); let K₂ := LinearMap.ker (S - r₂ • 1)
      have hsup : K₁ ⊔ K₂ = ⊤ := by
        rw [eq_top_iff]; intro x _; let d := r₁ - r₂; have hd : d ≠ 0 := sub_ne_zero.mpr hr
        refine Submodule.mem_sup.mpr ⟨d⁻¹ • (S x - r₂ • x), ?_, d⁻¹ • (r₁ • x - S x), ?_, ?_⟩
        · rw [LinearMap.mem_ker, map_smul]
          simpa [mul_apply_eq_comp] using congrArg (fun T : Module.End ℂ _ ↦ d⁻¹ • T x) hfac1
        · rw [LinearMap.mem_ker, map_smul, show (S - r₂ • 1) (r₁ • x - S x) =
              -((S - r₂ • 1) * (S - r₁ • 1)) x by simp [mul_apply_eq_comp]; module, hfac2]; simp
        · rw [← smul_add, show S x - r₂ • x + (r₁ • x - S x) = d • x by dsimp [d]; module,
            smul_smul, inv_mul_cancel₀ hd, one_smul]
      have htrS : (Module.finrank ℂ K₁ : ℂ) * r₁ + (Module.finrank ℂ K₂ : ℂ) * r₂ = 0 := by
        simpa [htr] using (trace_pow_of_isCompl_ker hr hsup 1).symm
      have hdims : Module.finrank ℂ K₁ + Module.finrank ℂ K₂ = 3 := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
        rw [hsup, ker_sub_smul_disjoint S hr, finrank_top, finrank_bot, add_zero,
          Module.finrank_fin_fun] at hs; exact hs.symm
      have hn {r' : ℂ} (h3 : Module.finrank ℂ (LinearMap.ker (S - r' • 1)) = 3)
          (htr' : (3 : ℂ) * r' = 0) : False := by
        have hr' : r' = 0 := (mul_eq_zero.mp htr').resolve_left (by norm_num)
        have htop : LinearMap.ker (S - r' • 1) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h3)
        exact ha_ne (by change a = 0; simp [a, show S = 0 from LinearMap.ext fun z ↦ by
          simpa [hr'] using pow_apply_mem_ker (htop ▸ Submodule.mem_top :
            z ∈ LinearMap.ker (S - r' • 1)) 1])
      have hpair {x y : ℂ} (hxy : x ≠ y) (hx : Module.finrank ℂ (LinearMap.ker (S - x • 1)) = 2)
          (hy : Module.finrank ℂ (LinearMap.ker (S - y • 1)) = 1)
          (htr' : (2 : ℂ) * x + (1 : ℂ) * y = 0) :
          ∃ w : ℂ, w ≠ 0 ∧ Module.finrank ℂ (LinearMap.ker (S - w • 1)) = 2 ∧
            Module.finrank ℂ (LinearMap.ker (S + (2 * w) • 1)) = 1 := by
        have hyx : y = -(2 * x) := by linear_combination htr'
        exact ⟨x, fun h0 ↦ hxy (by linear_combination -hyx + 3 * h0), hx,
          (congrArg (fun T : Module.End ℂ _ ↦ Module.finrank ℂ (LinearMap.ker T))
            (LinearMap.ext fun _ ↦ by simp [hyx, sub_eq_add_neg])).trans hy⟩
      rcases (by omega : Module.finrank ℂ K₁ = 0 ∨ Module.finrank ℂ K₁ = 3 ∨
          (Module.finrank ℂ K₁ = 2 ∧ Module.finrank ℂ K₂ = 1) ∨
          (Module.finrank ℂ K₁ = 1 ∧ Module.finrank ℂ K₂ = 2)) with h0 | h3 | ⟨h2, h1⟩ | ⟨h1, h2⟩
      · exact (hn (by omega : Module.finrank ℂ K₂ = 3)
          (by rw [h0, show Module.finrank ℂ K₂ = 3 by omega] at htrS; simpa using htrS)).elim
      · exact (hn h3
          (by rw [h3, show Module.finrank ℂ K₂ = 0 by omega] at htrS; simpa using htrS)).elim
      · exact hpair hr h2 h1 (by simpa [h2, h1] using htrS)
      · exact hpair (Ne.symm hr) h2 h1 (by simpa [h1, h2, add_comm] using htrS)
private lemma finrank_ne_two_of_orientation4
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) : Module.finrank ℝ E ≠ 2 := by
  have h := o.card_eq; simp at h; omega
private lemma exists_oriented_lorentzBasis_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} (hgx : g.signature x = (3, 1)) :
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I x), e.orientation = o.orientationAt x ∧
      ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0 := by
  classical
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormal_basis (g.symm x) (g.nondegenerate x)
  let eqv := finCongr (by simpa using o.finrank_tangentSpace_eq x :
    Module.finrank ℝ (TangentSpace I x) = 4)
  let b₁ := b₀.reindex eqv; let ε₁ : Fin 4 → ℝ := fun i ↦ ε₀ (eqv.symm i)
  have hε₁ (i : Fin 4) : ε₁ i = 1 ∨ ε₁ i = -1 := sq_eq_one_iff.mp (hε₀ (eqv.symm i))
  have hb₁ (i j : Fin 4) : g x (b₁ i) (b₁ j) = if i = j then ε₁ i else 0 := by
    simpa [b₁, ε₁, Equiv.apply_eq_iff_eq] using hb₀ (eqv.symm i) (eqv.symm j)
  let Sn := Finset.univ.filter (fun i : Fin 4 ↦ ε₁ i < 0)
  let Sp := Finset.univ.filter (fun i : Fin 4 ↦ 0 < ε₁ i)
  have ho (S : Finset (Fin 4)) : (g x).toBilinForm.iIsOrtho (fun i : S ↦ b₁ i.val) :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun i j h ↦ by
      simpa [Subtype.coe_ne_coe.mpr h] using hb₁ i.val j.val
  have hcP : Sp.card ≤ 3 := by
    simpa [← g.signature_fst x, hgx] using
      (g x).toBilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho (ho Sp) fun i ↦ by
        simpa [hb₁] using (Finset.mem_filter.mp i.property).2
  have hcpl : Sp = Snᶜ := by ext i; rcases hε₁ i with h | h <;> simp [Sn, Sp, h]; norm_num
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by
    have hcN : Sn.card ≤ 1 := by
      simpa [← g.signature_snd x, hgx] using
        (g x).toBilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho (ho Sn) fun i ↦ by
          simpa [hb₁] using (Finset.mem_filter.mp i.property).2
    rw [hcpl, Finset.card_compl, Fintype.card_fin] at hcP; omega : Sn.card = 1)
  have hi₀ : ε₁ i₀ = -1 := (hε₁ i₀).resolve_left fun h ↦ by
    linarith [(Finset.mem_filter.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2]
  have hoth {i : Fin 4} (hi : i ≠ i₀) : ε₁ i = 1 := (hε₁ i).resolve_right fun h ↦ hi
    (Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩))
  let b₂ := b₁.reindex (Equiv.swap 0 i₀)
  have hb₂ (i j : Fin 4) : g x (b₂ i) (b₂ j) = if i = j then lorentzSign4 i else 0 := by
    simp only [b₂, Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_swap, hb₁,
      Equiv.apply_eq_iff_eq]
    split_ifs with hij
    · subst hij; by_cases hi0 : i = 0
      · subst hi0; simp [hi₀]
      · rw [hoth fun h ↦ hi0 ((Equiv.swap 0 i₀).injective (h.trans (by simp)))]
        fin_cases i <;> simp_all
    · rfl
  let e := b₂.adjustToOrientation (o.orientationAt x)
  refine ⟨e, b₂.orientation_adjustToOrientation (o.orientationAt x), fun i j ↦ ?_⟩
  have hadj (k) := b₂.adjustToOrientation_apply_eq_or_eq_neg (o.orientationAt x) k
  rcases hadj i with hi | hi <;> rcases hadj j with hj | hj <;>
    by_cases hij : i = j <;> simp [e, hi, hj, hb₂, hij]

end AlgHelpers

/-! ### 2. Complex Self-Dual Bivector Space (`SelfDualBivector`) -/

section SelfDualBivectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- The **bivector Hodge star operator** on complex bilinear forms at `x : M`. -/
def bivectorHodgeStar (x : M) :
    (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) →ₗ[ℂ]
      (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) where
  toFun Φ := let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    (1 / 2 : ℂ) • ∑ p, ∑ q, Φ (d p) (d q) • altBilin23 (lorentzianVolumeForm g o x) (b p) (b q)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' z Φ := by
    ext c d; simp only [altBilin23, ofRealBilin, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.mk₂_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum2_congr fun _ _ ↦ by ring
theorem bivectorHodgeStar_def (x : M) (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ)
    (c d : TangentSpace I x) : bivectorHodgeStar g o x Φ c d =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let ed := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      (1 / 2 : ℂ) * ∑ p, ∑ q, (lorentzianVolumeForm g o x ![c, d, b p, b q] : ℂ) *
        Φ (ed p) (ed q) := by
  simp only [bivectorHodgeStar, altBilin23, ofRealBilin, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.mk₂_apply, smul_eq_mul]
  exact congrArg ((1 / 2 : ℂ) * ·) (sum2_congr fun _ _ ↦ by rw [alt4_swap_pairs, mul_comm])

/-- Basis-independent dual-basis evaluation of `bivectorHodgeStar`. -/
theorem bivectorHodgeStar_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (c d : TangentSpace I x) :
    bivectorHodgeStar g o x Φ c d =
      (1 / 2 : ℂ) * ∑ p, ∑ q, (lorentzianVolumeForm g o x ![c, d, b p, b q] : ℂ) *
        Φ ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) := by
  rw [bivectorHodgeStar_def]; dsimp only; congr 1
  exact (sum2_congr fun _ _ ↦ mul_comm _ _).trans ((sum_dualBasis₂_complex_eq (g x).toBilinForm
    (g.nondegenerate x) Φ (altBilin23 (lorentzianVolumeForm g o x) c d)
    (Module.finBasis ℝ (TangentSpace I x)) b).trans (sum2_congr fun _ _ ↦ mul_comm _ _))

/-- Evaluation of `bivectorHodgeStar` in any Lorentzian orthonormal basis `e`. -/
theorem bivectorHodgeStar_eq_sum_lorentzBasis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (c d : TangentSpace I x) :
    bivectorHodgeStar g o x Φ c d = (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4,
      (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        (lorentzianVolumeForm g o x ![c, d, e p, e q] : ℂ) * Φ (e p) (e q) := by
  rw [bivectorHodgeStar_eq_sum_dualBasis g o x e]; exact congrArg ((1 / 2 : ℂ) * ·) <|
    (sum_lorentzBasis_dual (g x).toBilinForm (g.nondegenerate x) e he
      (altBilin23 (lorentzianVolumeForm g o x) c d) Φ).trans <|
      sum2_congr fun _ _ ↦ by simp [altBilin23, ofRealBilin]

/-- Reversing orientation negates `bivectorHodgeStar`. -/
@[simp] theorem bivectorHodgeStar_neg (x : M) :
    bivectorHodgeStar g (-o) x = -bivectorHodgeStar g o x := by
  ext; simp [bivectorHodgeStar_def, lorentzianVolumeForm_neg, Finset.sum_neg_distrib]

private lemma bivectorHodgeStar_lorentzBasis {x : M}
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    {Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ} (hΦ : ∀ u, Φ u u = 0)
    (c d : Fin 4) :
    bivectorHodgeStar g o x Φ (e c) (e d) = dualClosedL (fun p q ↦ Φ (e p) (e q)) c d := by
  rw [bivectorHodgeStar_eq_sum_lorentzBasis g o x e he,
    lorentzianVolumeForm_eq_det_of_lorentzBasis g o x e hori he]
  refine (congrArg ((1 / 2 : ℂ) * ·) <|
    sum2_congr fun _ _ ↦ by rw [basis_det_eq_delta e, Complex.ofReal_intCast]).trans ?_
  exact dualSumL_eq_dualClosedL (fun p q ↦ Φ (e p) (e q))
    (fun p q ↦ bilin_complex_antisymm_of_self hΦ (e p) (e q)) c d
private lemma bivectorHodgeStar_self_eq_zero (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) (u : TangentSpace I x) :
    bivectorHodgeStar g o x Φ u u = 0 := by
  rw [bivectorHodgeStar_def]
  have h0 (p q : Fin (Module.finrank ℝ (TangentSpace I x))) :
      lorentzianVolumeForm g o x ![u, u, Module.finBasis ℝ (TangentSpace I x) p,
        Module.finBasis ℝ (TangentSpace I x) q] = 0 :=
    (lorentzianVolumeForm g o x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  simp [h0]

/-- On skew-symmetric complex `2`-forms at signature `(3, 1)`, `*² = -id`. -/
theorem bivectorHodgeStar_bivectorHodgeStar {x : M} (hgx : g.signature x = (3, 1))
    {Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ} (hΦ : ∀ u, Φ u u = 0) :
    bivectorHodgeStar g o x (bivectorHodgeStar g o x Φ) = -Φ := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  refine e.ext fun c ↦ e.ext fun d ↦ ?_
  rw [bivectorHodgeStar_lorentzBasis g o e hori he (bivectorHodgeStar_self_eq_zero g o x Φ) c d,
    congrArg (fun f ↦ dualClosedL f c d) <|
      funext fun p ↦ funext fun q ↦ bivectorHodgeStar_lorentzBasis g o e hori he hΦ p q]
  exact dualClosedL_dualClosedL (fun p q ↦ Φ (e p) (e q))
    (fun p q ↦ bilin_complex_antisymm_of_self hΦ (e p) (e q)) (fun p ↦ hΦ (e p)) c d

/-- The complex `Submodule ℂ` of **self-dual bivectors** at `x : M`. -/
def SelfDualBivector (x : M) :
    Submodule ℂ (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) where
  carrier := { Φ | (∀ u, Φ u u = 0) ∧ bivectorHodgeStar g o x Φ = Complex.I • Φ }
  zero_mem' := ⟨fun _ ↦ rfl, by simp⟩
  add_mem' ha hb := ⟨fun u ↦ by simp [ha.1 u, hb.1 u], by simp [ha.2, hb.2, smul_add]⟩
  smul_mem' c _ ha := ⟨fun u ↦ by simp [ha.1 u], by simp [ha.2, smul_comm c Complex.I]⟩
@[simp, grind =] theorem mem_selfDualBivector_iff (x : M)
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) : Φ ∈ SelfDualBivector g o x ↔
      (∀ u, Φ u u = 0) ∧ bivectorHodgeStar g o x Φ = Complex.I • Φ := Iff.rfl

private def fin3ToSelfDualMat (z : Fin 3 → ℂ) (i j : Fin 4) : ℂ := match i, j with
  | 0, 1 => z 0 | 1, 0 => -z 0 | 0, 2 => z 1 | 2, 0 => -z 1 | 0, 3 => z 2 | 3, 0 => -z 2
  | 2, 3 => Complex.I * z 0 | 3, 2 => -(Complex.I * z 0)
  | 1, 3 => -(Complex.I * z 1) | 3, 1 => Complex.I * z 1
  | 1, 2 => Complex.I * z 2 | 2, 1 => -(Complex.I * z 2) | _, _ => 0
private def fin3ToSelfDualBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (z : Fin 3 → ℂ) : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ i, ∑ j, (e.repr u i : ℂ) * (e.repr v j : ℂ) *
      fin3ToSelfDualMat z i j)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.real_smul, Finset.mul_sum]; exact sum2_congr fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.real_smul, Finset.mul_sum]; exact sum2_congr fun _ _ ↦ by ring)
private lemma fin3ToSelfDualBilin_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (z : Fin 3 → ℂ) (a b : Fin 4) :
    fin3ToSelfDualBilin e z (e a) (e b) = fin3ToSelfDualMat z a b := by
  simp [fin3ToSelfDualBilin, Finsupp.single_apply, apply_ite ((↑) : ℝ → ℂ)]
private lemma fin3ToSelfDualBilin_mem (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (z : Fin 3 → ℂ) : fin3ToSelfDualBilin e z ∈ SelfDualBivector g o x := by
  have hself (u : TangentSpace I x) : fin3ToSelfDualBilin e z u u = 0 := by
    simp only [fin3ToSelfDualBilin, LinearMap.mk₂_apply, Fin.sum_univ_four, Fin.isValue,
      fin3ToSelfDualMat]; ring
  refine ⟨hself, e.ext fun c ↦ e.ext fun d ↦ ?_⟩
  rw [bivectorHodgeStar_lorentzBasis g o e hori he hself c d]
  simp only [fin3ToSelfDualBilin_basis, LinearMap.smul_apply, smul_eq_mul]
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [dualClosedL, fin3ToSelfDualMat] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Canonical `ℂ`-linear isomorphism `SelfDualBivector g o x ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
def selfDualBivectorEquivFin3 (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) :
    SelfDualBivector g o x ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun Φ k := Φ.val (e 0) (e k.succ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun z := ⟨fin3ToSelfDualBilin e z, fin3ToSelfDualBilin_mem g o x e hori he z⟩
  left_inv Φ := by
    refine Subtype.ext (e.ext fun a ↦ e.ext fun b ↦ ?_)
    have hstar (c d : Fin 4) :
        dualClosedL (fun p q ↦ Φ.val (e p) (e q)) c d = Complex.I * Φ.val (e c) (e d) := by
      rw [← bivectorHodgeStar_lorentzBasis g o e hori he Φ.property.1 c d, Φ.property.2]; simp
    have h23 := hstar 0 1; have h13 := hstar 0 2; have h12 := hstar 0 3
    simp only [dualClosedL] at h23 h13 h12
    have h13' : Φ.val (e 1) (e 3) = -(Complex.I * Φ.val (e 0) (e 2)) := by linear_combination -h13
    have hanti (p q : Fin 4) := bilin_complex_antisymm_of_self Φ.property.1 (e p) (e q)
    change fin3ToSelfDualBilin e (fun k ↦ Φ.val (e 0) (e k.succ)) (e a) (e b) = Φ.val (e a) (e b)
    rw [fin3ToSelfDualBilin_basis]
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
      simp only [fin3ToSelfDualMat, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 by rfl, Φ.property.1, hanti 1 0, hanti 2 0, hanti 3 0,
        hanti 2 1, hanti 3 1, hanti 3 2, h23, h13', h12]; ring
  right_inv z := by
    ext k; rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [fin3ToSelfDualBilin_basis, fin3ToSelfDualMat]
@[simp, grind =] theorem selfDualBivectorEquivFin3_apply (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : SelfDualBivector g o x) (k : Fin 3) :
    selfDualBivectorEquivFin3 g o x e hori he Φ k = Φ.val (e 0) (e k.succ) := by rfl
@[simp, grind =] theorem selfDualBivectorEquivFin3_symm_apply_basis (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (z : Fin 3 → ℂ) (k : Fin 3) :
    ((selfDualBivectorEquivFin3 g o x e hori he).symm z).val (e 0) (e k.succ) = z k := by
  rcases fin3_cases k with rfl | rfl | rfl <;>
    simp [selfDualBivectorEquivFin3, fin3ToSelfDualBilin_basis, fin3ToSelfDualMat]

/-- Under Lorentzian signature `(3, 1)`, `SelfDualBivector g o x` has complex dimension `3`. -/
theorem finrank_selfDualBivector {x : M} (hgx : g.signature x = (3, 1)) :
    Module.finrank ℂ (SelfDualBivector g o x) = 3 := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  rw [(selfDualBivectorEquivFin3 g o x e hori he).finrank_eq, Module.finrank_fin_fun]

private lemma bivectorHodgeStar_bivectorMetricG (x : M) (a u : TangentSpace I x) :
    bivectorHodgeStar g o x (ofRealBilin (bivectorMetricG g x a u)) =
      altBilin23 (lorentzianVolumeForm g o x) a u := by
  ext c d; rw [bivectorHodgeStar_def]; dsimp only
  let b := Module.finBasis ℝ (TangentSpace I x)
  let ed := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let L := altBilin23 (lorentzianVolumeForm g o x) c d
  have hterm (r s : TangentSpace I x) :
      ∑ p, ∑ q, L (b p) (b q) * ((g x r (ed p) : ℂ) * (g x s (ed q) : ℂ)) = L r s := by
    have h1 (p) : ∑ q, L (b p) (b q) * (g x s (ed q) : ℂ) = L (b p) s := by
      calc _ = ∑ q, L (b p) (g x s (ed q) • b q) := Finset.sum_congr rfl fun q _ ↦ by
              rw [map_smul, Complex.real_smul]; ring
        _ = L (b p) (∑ q, (g x).toBilinForm s (ed q) • b q) := by rw [map_sum]; rfl
        _ = L (b p) s := congrArg (L (b p))
              (sum_dualBasis_smul_eq_self (g.symm x) (g.nondegenerate x) b s)
    calc _ = ∑ p, (g x r (ed p) : ℂ) * ∑ q, L (b p) (b q) * (g x s (ed q) : ℂ) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ p, L (g x r (ed p) • b p) s := Finset.sum_congr rfl fun p _ ↦ by
          rw [h1 p, map_smul, LinearMap.smul_apply, Complex.real_smul]
      _ = L (∑ p, (g x).toBilinForm r (ed p) • b p) s := by
          rw [← LinearMap.sum_apply, ← map_sum L]; rfl
      _ = L r s := congrArg (L · s)
            (sum_dualBasis_smul_eq_self (g.symm x) (g.nondegenerate x) b r)
  have hLu : L u a = -L a u := by
    have hsw : ![c, d, u, a] ∘ Equiv.swap (2 : Fin 4) 3 = ![c, d, a, u] := by
      ext i; fin_cases i <;> rfl
    simp [L, altBilin23, ofRealBilin, ← hsw,
      (lorentzianVolumeForm g o x).map_swap _ (by decide : (2 : Fin 4) ≠ 3)]
  have hsub : ∑ p, ∑ q, (lorentzianVolumeForm g o x ![c, d, b p, b q] : ℂ) *
      ofRealBilin (bivectorMetricG g x a u) (ed p) (ed q) = 2 * L a u := by
    simp only [ofRealBilin, LinearMap.mk₂_apply, bivectorMetricG_apply, Complex.ofReal_sub,
      Complex.ofReal_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 := hterm a u; have h2 := hterm u a
    simp only [L, altBilin23, ofRealBilin, LinearMap.mk₂_apply] at h1 h2
    rw [show ∑ p, ∑ q, (lorentzianVolumeForm g o x ![c, d, b p, b q] : ℂ) *
        ((g x a (ed p) : ℂ) * (g x u (ed q) : ℂ)) = L a u from h1,
      show ∑ p, ∑ q, (lorentzianVolumeForm g o x ![c, d, b p, b q] : ℂ) *
        ((g x a (ed q) : ℂ) * (g x u (ed p) : ℂ)) = L u a from
        (sum2_congr fun _ _ ↦ by dsimp only [ed]; ring).trans h2, hLu]; ring
  rw [hsub]; simp only [L, altBilin23, ofRealBilin, LinearMap.mk₂_apply, alt4_swap_pairs]; ring

/-- At signature `(3, 1)`, `selfDualMetricG g o x a b` belongs to `SelfDualBivector g o x`. -/
theorem selfDualMetricG_mem_selfDualBivector {x : M} (hgx : g.signature x = (3, 1))
    (a b : TangentSpace I x) : selfDualMetricG g o x a b ∈ SelfDualBivector g o x := by
  refine ⟨fun u ↦ by
    have hη := (lorentzianVolumeForm g o x).map_eq_zero_of_eq ![a, b, u, u] (i := 2) (j := 3)
      rfl (by decide)
    simp [selfDualMetricG_apply, hη, bivectorMetricG_apply], ?_⟩
  let η := altBilin23 (lorentzianVolumeForm g o x) a b
  let G := ofRealBilin (bivectorMetricG g x a b)
  have hsd : selfDualMetricG g o x a b = (1 / 2 : ℂ) • ((-Complex.I) • η + G) := by
    ext; simp [selfDualMetricG_apply, η, G, altBilin23, ofRealBilin]; ring
  have hstarG := bivectorHodgeStar_bivectorMetricG g o x a b
  have hstarη : bivectorHodgeStar g o x η = -G := by
    dsimp only [η]; rw [← hstarG]
    exact bivectorHodgeStar_bivectorHodgeStar g o hgx fun u ↦ by simp [ofRealBilin]
  rw [hsd, map_smul, map_add, map_smul, hstarη, hstarG]
  ext; simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Canonical `ℂ`-linear projection onto `SelfDualBivector g o x`. -/
def selfDualProj (x : M) :
    (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ) →ₗ[ℂ] SelfDualBivector g o x where
  toFun Φ := if hgx : g.signature x = (3, 1) then
      ⟨(1 / 4 : ℂ) • ((Φ - Φ.flip) - Complex.I • bivectorHodgeStar g o x (Φ - Φ.flip)),
        ⟨fun u ↦ by simp [bivectorHodgeStar_self_eq_zero], by
          have hs : ∀ u, (Φ - Φ.flip) u u = 0 := fun u ↦ by simp
          rw [map_smul, map_sub, map_smul, bivectorHodgeStar_bivectorHodgeStar g o hgx hs]
          ext; simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
            smul_eq_mul]; ring_nf; simp only [Complex.I_sq]; ring⟩⟩
    else 0
  map_add' Φ Ψ := by
    by_cases hgx : g.signature x = (3, 1)
    · have hf : (Φ + Ψ).flip = Φ.flip + Ψ.flip := by ext; rfl
      simp only [hgx, ↓reduceDIte, Subtype.ext_iff, Submodule.coe_add, hf]; ext; simp; ring
    · simp [hgx]
  map_smul' c Φ := by
    by_cases hgx : g.signature x = (3, 1)
    · have hf : (c • Φ).flip = c • Φ.flip := by ext; rfl
      simp only [hgx, ↓reduceDIte, Subtype.ext_iff, SetLike.val_smul, hf, RingHom.id_apply]
      ext; simp; ring
    · simp [hgx]
/-- Evaluation of `selfDualProj` on a skew bilinear form at signature `(3, 1)`. -/
theorem selfDualProj_apply_of_skew {x : M} (hgx : g.signature x = (3, 1))
    {Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ} (hΦ : ∀ u, Φ u u = 0) :
    (selfDualProj g o x Φ).val = (1 / 2 : ℂ) • (Φ - Complex.I • bivectorHodgeStar g o x Φ) := by
  have hfl : Φ - Φ.flip = (2 : ℂ) • Φ := by
    ext u v; simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.smul_apply,
      smul_eq_mul, bilin_complex_antisymm_of_self hΦ v u]; ring
  simp only [selfDualProj, LinearMap.coe_mk, AddHom.coe_mk, hgx, ↓reduceDIte, hfl, map_smul]
  ext; simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; ring

/-- `selfDualProj` acts as the identity on `SelfDualBivector` at signature `(3, 1)`. -/
theorem selfDualProj_apply_of_mem {x : M} (hgx : g.signature x = (3, 1))
    (Φ : SelfDualBivector g o x) : selfDualProj g o x Φ.val = Φ := by
  refine Subtype.ext ?_; rw [selfDualProj_apply_of_skew g o hgx Φ.property.1, Φ.property.2]
  ext; simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Away from signature `(3, 1)`, `selfDualProj` vanishes identically. -/
theorem selfDualProj_eq_zero_of_signature_ne {x : M} (hgx : g.signature x ≠ (3, 1)) :
    selfDualProj g o x = 0 := by ext; simp [selfDualProj, hgx]

end SelfDualBivectorSpace

/-! ### 3. Self-Dual Weyl Endomorphism and Trace Identities -/

section SelfDualWeylEndo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

private lemma selfDualWeyl_antisymm_last (x : M) (a b c d : TangentSpace I x) :
    selfDualWeyl g o x a b c d = -selfDualWeyl g o x a b d c := by
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  simp only [selfDualWeyl_apply, ha.antisymm_last a b c d,
    weylRightDual_antisymm_last g o x a b c d]; push_cast; ring
private lemma selfDualWeyl_swap_pairs (x : M) (a b c d : TangentSpace I x) :
    selfDualWeyl g o x a b c d = selfDualWeyl g o x c d a b := by
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  simp only [selfDualWeyl_apply, ha.swap_pairs a b c d, weylRightDual_swap_pairs g o x a b c d]

/-- At signature `(3, 1)`, `selfDualWeyl g o x a b` belongs to `SelfDualBivector g o x`. -/
theorem selfDualWeyl_mem_selfDualBivector {x : M} (hgx : g.signature x = (3, 1))
    (a b : TangentSpace I x) : selfDualWeyl g o x a b ∈ SelfDualBivector g o x := by
  refine ⟨fun u ↦ by linear_combination (selfDualWeyl_antisymm_last g o x a b u u) / 2, ?_⟩
  ext c d
  rw [bivectorHodgeStar_def, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]; dsimp only
  let eb := Module.finBasis ℝ (TangentSpace I x)
  let ed := (g x).toBilinForm.dualBasis (g.nondegenerate x) eb
  have hsum : (1 / 2 : ℂ) * ∑ p, ∑ q, (lorentzianVolumeForm g o x ![c, d, eb p, eb q] : ℂ) *
      selfDualWeyl g o x a b (ed p) (ed q) =
      (1 / 2 : ℂ) * (weylRightDual g o x a b c d : ℂ) -
        (1 / 2 : ℂ) * Complex.I * (((1 / 2 : ℝ) * ∑ p, ∑ q,
          lorentzianVolumeForm g o x ![c, d, eb p, eb q] *
            weylRightDual g o x a b (ed p) (ed q) : ℝ) : ℂ) := by
    rw [weylRightDual_def g o x a b c d]
    simp only [selfDualWeyl_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum2_congr fun _ _ ↦ by dsimp only [eb, ed]; ring
  rw [hsum, weylRightDual_weylRightDual g o hgx eb a b c d, selfDualWeyl_apply]
  simp only [Complex.ofReal_neg]; ring_nf; simp only [Complex.I_sq]; ring

/-- The **self-dual Weyl endomorphism** `S : Module.End ℂ (SelfDualBivector g o x)`. -/
def selfDualWeylEndo (x : M) : Module.End ℂ (SelfDualBivector g o x) where
  toFun Φ := let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    selfDualProj g o x ((1 / 2 : ℂ) • ∑ p, ∑ q, Φ.val (b p) (b q) • selfDualWeyl g o x (d p) (d q))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' z Φ := by
    rw [← map_smul]; refine congrArg (selfDualProj g o x) ?_; ext a u
    simp only [SetLike.val_smul, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]; exact sum2_congr fun _ _ ↦ by ring
/-- Away from signature `(3, 1)`, `selfDualWeylEndo` vanishes identically. -/
theorem selfDualWeylEndo_eq_zero_of_signature_ne {x : M} (hgx : g.signature x ≠ (3, 1)) :
    selfDualWeylEndo g o x = 0 := by
  ext; simp [selfDualWeylEndo, selfDualProj_eq_zero_of_signature_ne g o hgx]
/-- Pointwise evaluation of `selfDualWeylEndo` at signature `(3, 1)`. -/
theorem selfDualWeylEndo_apply {x : M} (hgx : g.signature x = (3, 1))
    (Φ : SelfDualBivector g o x) (a u : TangentSpace I x) : (selfDualWeylEndo g o x Φ).val a u =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      (1 / 2 : ℂ) * ∑ p, ∑ q, selfDualWeyl g o x a u (d p) (d q) * Φ.val (b p) (b q) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let Ψ := (1 / 2 : ℂ) • ∑ p, ∑ q, Φ.val (b p) (b q) • selfDualWeyl g o x (d p) (d q)
  have hmem : Ψ ∈ SelfDualBivector g o x :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
      Submodule.smul_mem _ _ (selfDualWeyl_mem_selfDualBivector g o hgx _ _))
  change (selfDualProj g o x Ψ).val a u = _; rw [selfDualProj_apply_of_mem g o hgx ⟨Ψ, hmem⟩]
  simp only [Ψ, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  exact congrArg ((1 / 2 : ℂ) * ·) (sum2_congr fun _ _ ↦ by rw [selfDualWeyl_swap_pairs, mul_comm])

/-- Arbitrary-basis expansion of `selfDualWeylEndo` at signature `(3, 1)`. -/
theorem selfDualWeylEndo_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (hgx : g.signature x = (3, 1)) (b : Module.Basis ι ℝ (TangentSpace I x))
    (Φ : SelfDualBivector g o x) (a u : TangentSpace I x) : (selfDualWeylEndo g o x Φ).val a u =
      (1 / 2 : ℂ) * ∑ p, ∑ q, selfDualWeyl g o x a u ((g x).toBilinForm.dualBasis
        (g.nondegenerate x) b p) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b q) *
          Φ.val (b p) (b q) := by
  rw [selfDualWeylEndo_apply g o hgx]; dsimp only; congr 1
  exact sum_dualBasis₂_complex_eq (g x).toBilinForm (g.nondegenerate x)
    (selfDualWeyl g o x a u) Φ.val (Module.finBasis ℝ (TangentSpace I x)) b

/-- Lorentzian orthonormal-basis expansion of `selfDualWeylEndo` at signature `(3, 1)`. -/
theorem selfDualWeylEndo_eq_sum_lorentzBasis {x : M} (hgx : g.signature x = (3, 1))
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : SelfDualBivector g o x) (a u : TangentSpace I x) : (selfDualWeylEndo g o x Φ).val a u =
      (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        selfDualWeyl g o x a u (e p) (e q) * Φ.val (e p) (e q) := by
  rw [selfDualWeylEndo_eq_sum_dualBasis g o hgx e]; congr 1
  simpa only [mul_comm (selfDualWeyl g o x a u _ _) (Φ.val _ _), mul_assoc] using
    (sum2_congr fun _ _ ↦ mul_comm _ _).trans <|
      (sum_lorentzBasis_dual (g x).toBilinForm (g.nondegenerate x) e he Φ.val
        (selfDualWeyl g o x a u)).trans <| sum2_congr fun _ _ ↦ by ring

omit [T2Space M] in
private lemma selfDual_lorentz_pairing {x : M}
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    {Ψ Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ}
    (hΨ : Ψ ∈ SelfDualBivector g o x) (hΦ : Φ ∈ SelfDualBivector g o x) :
    ∑ p : Fin 4, ∑ q : Fin 4,
        (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) * Ψ (e p) (e q) * Φ (e p) (e q) =
      -4 * ∑ k : Fin 3, Ψ (e 0) (e k.succ) * Φ (e 0) (e k.succ) := by
  let B := selfDualBivectorEquivFin3 g o x e hori he
  let u : Fin 3 → ℂ := fun k ↦ Ψ (e 0) (e k.succ)
  let v : Fin 3 → ℂ := fun k ↦ Φ (e 0) (e k.succ)
  have hB (X : SelfDualBivector g o x) (p q : Fin 4) :
      X.val (e p) (e q) = fin3ToSelfDualMat (fun k ↦ X.val (e 0) (e k.succ)) p q := by
    simpa [B, selfDualBivectorEquivFin3, fin3ToSelfDualBilin_basis] using
      (congrArg (fun Y : SelfDualBivector g o x ↦ Y.val (e p) (e q)) (B.left_inv X)).symm
  have hΨ' (p q) : Ψ (e p) (e q) = fin3ToSelfDualMat u p q := hB ⟨Ψ, hΨ⟩ p q
  have hΦ' (p q) : Φ (e p) (e q) = fin3ToSelfDualMat v p q := hB ⟨Φ, hΦ⟩ p q
  change _ = -4 * ∑ k : Fin 3, u k * v k
  simp only [hΨ', hΦ', Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, fin3ToSelfDualMat,
    lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring
private lemma selfDualWeyl_lorentz_pairing {x : M} (hgx : g.signature x = (3, 1))
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (a b c d : TangentSpace I x) :
    ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        selfDualWeyl g o x a b (e p) (e q) * selfDualWeyl g o x c d (e p) (e q) =
      -4 * ∑ r : Fin 3, selfDualWeyl g o x a b (e 0) (e r.succ) *
        selfDualWeyl g o x c d (e 0) (e r.succ) :=
  selfDual_lorentz_pairing g o e hori he (selfDualWeyl_mem_selfDualBivector g o hgx a b)
    (selfDualWeyl_mem_selfDualBivector g o hgx c d)
private lemma selfDualWeylEndo_toMatrix {x : M} (hgx : g.signature x = (3, 1))
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0) (j k : Fin 3) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3))
        ((selfDualBivectorEquivFin3 g o x e hori he).conj (selfDualWeylEndo g o x)) j k =
      -2 * selfDualWeyl g o x (e 0) (e j.succ) (e 0) (e k.succ) := by
  let B := selfDualBivectorEquivFin3 g o x e hori he
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.conj_apply]
  change (selfDualWeylEndo g o x (B.symm (Pi.single k 1))).val (e 0) (e j.succ) = _
  rw [selfDualWeylEndo_eq_sum_lorentzBasis g o hgx e he,
    selfDual_lorentz_pairing g o e hori he (selfDualWeyl_mem_selfDualBivector g o hgx _ _)
      (B.symm (Pi.single k 1)).property]
  simp only [B, selfDualBivectorEquivFin3_symm_apply_basis, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- In Lorentzian signature `(3, 1)`, `selfDualWeylEndo g o x` is trace-free. -/
theorem trace_selfDualWeylEndo_eq_zero {x : M} (hgx : g.signature x = (3, 1)) :
    LinearMap.trace ℂ (SelfDualBivector g o x) (selfDualWeylEndo g o x) = 0 := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  rw [trace_conj_fin3 (selfDualBivectorEquivFin3 g o x e hori he), Matrix.trace]
  simp only [Matrix.diag_apply, selfDualWeylEndo_toMatrix g o hgx e hori he, ← Finset.mul_sum]
  have ha := isAlgebraicWeyl_penroseWeylTensor g (finrank_ne_two_of_orientation4 o) x
  have htr_re : ∑ j : Fin 3, penroseWeylTensor g x (e 0) (e j.succ) (e 0) (e j.succ) = 0 := by
    have hsum := LinearMap.BilinForm.sum_pseudoOrthonormal_eq_zero_of_isAlgebraicWeyl ha e
      lorentzSign4 lorentzSign4_sq he (e 0) (e 0)
    simp only [Fin.sum_univ_four, Fin.isValue, lorentzSign4_zero, lorentzSign4_one,
      lorentzSign4_two, lorentzSign4_three, ha.self_first] at hsum
    rw [ha.antisymm_first (e 1) (e 0), ha.antisymm_first (e 2) (e 0),
      ha.antisymm_first (e 3) (e 0)] at hsum
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 by rfl]; linarith
  have hstar (j : Fin 3) :
      weylRightDual g o x (e 0) (e j.succ) (e 0) (e j.succ) = match j with
        | 0 => penroseWeylTensor g x (e 0) (e 1) (e 2) (e 3)
        | 1 => -penroseWeylTensor g x (e 0) (e 2) (e 1) (e 3)
        | 2 => penroseWeylTensor g x (e 0) (e 3) (e 1) (e 2) := by
    rw [weylRightDual_eq_sum_lorentzBasis g o x e he,
      lorentzianVolumeForm_eq_det_of_lorentzBasis g o x e hori he]
    simp_rw [basis_det_eq_delta e]
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_four, Matrix.of_apply, delta4Z,
        lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 by rfl]
    · rw [ha.antisymm_last (e 0) (e 1) (e 3) (e 2)]; norm_num; ring
    · rw [ha.antisymm_last (e 0) (e 2) (e 3) (e 1)]; norm_num; ring
    · rw [ha.antisymm_last (e 0) (e 3) (e 2) (e 1)]; norm_num; ring
  have htr_im : ∑ j : Fin 3, weylRightDual g o x (e 0) (e j.succ) (e 0) (e j.succ) = 0 := by
    simp only [Fin.sum_univ_three, hstar]
    have hcyc := penroseWeylTensor_cyclic_eq_zero g x (e 1) (e 2) (e 3) (e 0)
    rw [ha.swap_pairs (e 0) (e 1) (e 2) (e 3), ha.antisymm_last (e 2) (e 3) (e 0) (e 1),
      ha.swap_pairs (e 0) (e 2) (e 1) (e 3), ha.antisymm_first (e 1) (e 3) (e 0) (e 2),
      ha.antisymm_last (e 3) (e 1) (e 0) (e 2), ha.swap_pairs (e 0) (e 3) (e 1) (e 2),
      ha.antisymm_last (e 1) (e 2) (e 0) (e 3)]; linarith
  simp only [selfDualWeyl_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Complex.ofReal_sum,
    htr_re, htr_im, Complex.ofReal_zero, mul_zero, sub_self]

private lemma selfDualWeylCompose_mem_selfDualBivector {x : M} (hgx : g.signature x = (3, 1))
    (a b : TangentSpace I x) : selfDualWeylCompose g o x a b ∈ SelfDualBivector g o x := by
  let eb := Module.finBasis ℝ (TangentSpace I x)
  let ed := (g x).toBilinForm.dualBasis (g.nondegenerate x) eb
  rw [show selfDualWeylCompose g o x a b =
      ∑ p, ∑ q, selfDualWeyl g o x a b (ed p) (ed q) • selfDualWeyl g o x (eb p) (eb q) by
    ext; simp [selfDualWeylCompose_def, eb, ed]]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (selfDualWeyl_mem_selfDualBivector g o hgx _ _)

/-- Quadratic Weyl invariant trace identity: `weylScalarA g o x = 4 * trace(S²)`. -/
theorem weylScalarA_eq_four_mul_trace_sq {x : M} (hgx : g.signature x = (3, 1)) :
    weylScalarA g o x =
      4 * LinearMap.trace ℂ (SelfDualBivector g o x) (selfDualWeylEndo g o x ^ 2) := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  let B := selfDualBivectorEquivFin3 g o x e hori he
  have hMtr : Matrix.trace (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3))
      (B.conj (selfDualWeylEndo g o x)) ^ 2) = 4 * ∑ j : Fin 3, ∑ k : Fin 3,
      selfDualWeyl g o x (e 0) (e j.succ) (e 0) (e k.succ) ^ 2 := by
    rw [sq, Matrix.trace]; dsimp only [B]
    simp only [Matrix.diag_apply, Matrix.mul_apply, selfDualWeylEndo_toMatrix g o hgx e hori he,
      Finset.mul_sum]
    exact sum2_congr fun j k ↦ by
      rw [selfDualWeyl_swap_pairs g o x (e 0) (e k.succ) (e 0) (e j.succ)]; ring
  rw [trace_conj_fin3 B, conj_pow_endo, ← LinearMap.toMatrix_pow, hMtr,
    weylScalarA_eq_sum_lorentzBasis g o x e he]
  have hp (a b : TangentSpace I x) :
      ∑ k : Fin 4, ∑ l : Fin 4, (lorentzSign4 k : ℂ) * (lorentzSign4 l : ℂ) *
          selfDualWeyl g o x a b (e k) (e l) ^ 2 =
        -4 * ∑ r : Fin 3, selfDualWeyl g o x a b (e 0) (e r.succ) ^ 2 := by
    simpa only [sq, mul_assoc] using selfDualWeyl_lorentz_pairing g o hgx e hori he a b a b
  calc ∑ i, ∑ j, ∑ k, ∑ l, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
          (lorentzSign4 k : ℂ) * (lorentzSign4 l : ℂ) *
            selfDualWeyl g o x (e i) (e j) (e k) (e l) ^ 2
      = ∑ i, ∑ j, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) * (-4 * ∑ r : Fin 3,
          selfDualWeyl g o x (e i) (e j) (e 0) (e r.succ) ^ 2) :=
        sum2_congr fun i j ↦ by
          rw [← hp (e i) (e j)]; simp only [Finset.mul_sum]; exact sum2_congr fun _ _ ↦ by ring
    _ = -4 * ∑ r : Fin 3, ∑ i, ∑ j, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
          selfDualWeyl g o x (e 0) (e r.succ) (e i) (e j) ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact sum3_congr fun _ _ _ ↦ by rw [selfDualWeyl_swap_pairs]; ring
    _ = _ := by simp_rw [hp, ← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc]; norm_num

/-- Cubic Weyl invariant trace identity: `weylScalarB g o x = 8 * trace(S³)`. -/
theorem weylScalarB_eq_eight_mul_trace_cube {x : M} (hgx : g.signature x = (3, 1)) :
    weylScalarB g o x =
      8 * LinearMap.trace ℂ (SelfDualBivector g o x) (selfDualWeylEndo g o x ^ 3) := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  let B := selfDualBivectorEquivFin3 g o x e hori he
  have hM3 : Matrix.trace (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3))
      (B.conj (selfDualWeylEndo g o x)) ^ 3) = -8 * ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
      selfDualWeyl g o x (e 0) (e j.succ) (e 0) (e k.succ) *
        selfDualWeyl g o x (e 0) (e k.succ) (e 0) (e m.succ) *
        selfDualWeyl g o x (e 0) (e m.succ) (e 0) (e j.succ) := by
    rw [pow_succ, Matrix.trace]; dsimp only [B]
    simp only [Matrix.diag_apply, Matrix.mul_apply, sq, selfDualWeylEndo_toMatrix g o hgx e hori he,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; exact sum3_congr fun _ _ _ ↦ by ring
  rw [trace_conj_fin3 B, conj_pow_endo, ← LinearMap.toMatrix_pow, hM3,
    weylScalarB_eq_sum_compose_dualBasis g o x e]
  have hcomp (a u h w : TangentSpace I x) : selfDualWeylCompose g o x a u h w =
      -4 * ∑ k : Fin 3, selfDualWeyl g o x (e 0) (e k.succ) a u *
        selfDualWeyl g o x (e 0) (e k.succ) h w := by
    rw [selfDualWeylCompose_eq_sum_lorentzBasis g o x e he]
    simpa only [selfDualWeyl_swap_pairs g o x a u, selfDualWeyl_swap_pairs g o x _ _ h w] using
      selfDualWeyl_lorentz_pairing g o hgx e hori he a u h w
  have hpair₁ (i j : Fin 4) := selfDual_lorentz_pairing g o e hori he
    (selfDualWeylCompose_mem_selfDualBivector g o hgx (e i) (e j))
    (selfDualWeyl_mem_selfDualBivector g o hgx (e i) (e j))
  calc _ = ∑ i : Fin 4, ∑ j : Fin 4, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
          ∑ m : Fin 4, ∑ n : Fin 4, (lorentzSign4 m : ℂ) * (lorentzSign4 n : ℂ) *
            selfDualWeylCompose g o x (e i) (e j) (e m) (e n) *
            selfDualWeyl g o x (e i) (e j) (e m) (e n) := by
        simp_rw [dualBasis_eq_pseudoOrthonormal (g x).toBilinForm (g.nondegenerate x) e lorentzSign4
          lorentzSign4_sq he, map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
        exact sum4_congr fun i j m n ↦ by
          rw [selfDualWeyl_swap_pairs g o x (e m) (e n) (e i) (e j)]; ring
    _ = ∑ s : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, -4 * ((lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
          selfDualWeylCompose g o x (e i) (e j) (e 0) (e s.succ) *
          selfDualWeyl g o x (e i) (e j) (e 0) (e s.succ)) :=
        (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ by
          rw [hpair₁ i j]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            ring).trans Finset.sum_comm).trans Finset.sum_comm
    _ = 16 * ∑ s : Fin 3, ∑ k : Fin 3, selfDualWeyl g o x (e 0) (e k.succ) (e 0) (e s.succ) *
          ∑ i : Fin 4, ∑ j : Fin 4, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
            selfDualWeyl g o x (e 0) (e k.succ) (e i) (e j) *
            selfDualWeyl g o x (e 0) (e s.succ) (e i) (e j) := by
        simp only [hcomp, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm).trans Finset.sum_comm]
        exact sum4_congr fun s k i j ↦ by
          rw [selfDualWeyl_swap_pairs g o x (e i) (e j) (e 0) (e s.succ)]; ring
    _ = 8 * (-8 * ∑ s : Fin 3, ∑ k : Fin 3, ∑ r : Fin 3,
          selfDualWeyl g o x (e 0) (e k.succ) (e 0) (e s.succ) *
            selfDualWeyl g o x (e 0) (e k.succ) (e 0) (e r.succ) *
            selfDualWeyl g o x (e 0) (e s.succ) (e 0) (e r.succ)) := by
        simp only [selfDualWeyl_lorentz_pairing g o hgx e hori he, Finset.mul_sum]
        exact sum3_congr fun _ _ _ ↦ by ring
    _ = _ := by
        refine congrArg (8 * ·) (congrArg (-8 * ·) ?_)
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        exact sum3_congr fun j k m ↦ by
          rw [selfDualWeyl_swap_pairs g o x (e 0) (e m.succ) (e 0) (e k.succ)]; ring

omit [T2Space M] in
private lemma selfDualMetricG_contract_eq_self {x : M} (hgx : g.signature x = (3, 1))
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (hori : e.orientation = o.orientationAt x)
    (he : ∀ i j : Fin 4, g x (e i) (e j) = if i = j then lorentzSign4 i else 0)
    (Φ : SelfDualBivector g o x) (a b : TangentSpace I x) :
    (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4,
        (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
          selfDualMetricG g o x a b (e p) (e q) * Φ.val (e p) (e q) = Φ.val a b := by
  have hg_sym (p q : TangentSpace I x) : g x p q = g x q p := (g.symm x).eq p q
  have hsw (u v c d : TangentSpace I x) :
      selfDualMetricG g o x u v c d = selfDualMetricG g o x c d u v := by
    simp only [selfDualMetricG_apply, alt4_swap_pairs, bivectorMetricG_apply]
    rw [hg_sym u c, hg_sym v d, hg_sym u d, hg_sym v c]; ring
  let B := selfDualBivectorEquivFin3 g o x e hori he
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℂ :=
    (1 / 2 : ℂ) • ∑ p : Fin 4, ∑ q : Fin 4,
      ((lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) * Φ.val (e p) (e q)) •
        selfDualMetricG g o x (e p) (e q)
  have hL (u v : TangentSpace I x) : L u v = (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4,
      (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        selfDualMetricG g o x u v (e p) (e q) * Φ.val (e p) (e q) := by
    simp only [L, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    exact congrArg ((1 / 2 : ℂ) * ·) (sum2_congr fun _ _ ↦ by rw [hsw]; ring)
  rw [← hL a b]
  refine DFunLike.congr_fun (DFunLike.congr_fun (e.ext fun c ↦ e.ext fun d ↦ ?_) a) b
  rw [hL, selfDual_lorentz_pairing g o e hori he
    (selfDualMetricG_mem_selfDualBivector g o hgx (e c) (e d)) Φ.property,
    (congrArg (fun Y : SelfDualBivector g o x ↦ Y.val (e c) (e d)) (B.left_inv Φ)).symm]
  simp only [B, selfDualBivectorEquivFin3, fin3ToSelfDualBilin_basis,
    selfDualMetricG_apply, lorentzianVolumeForm_eq_det_of_lorentzBasis g o x e hori he,
    basis_det_eq_delta e, Complex.ofReal_intCast, bivectorMetricG_apply, he, Fin.sum_univ_three]
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp [fin3ToSelfDualMat, Matrix.det_fin_four, delta4Z, lorentzSign4_zero, lorentzSign4_one,
      lorentzSign4_two, lorentzSign4_three] <;> ring

private lemma petrovTensorD_mem_selfDualBivector {x : M} (hgx : g.signature x = (3, 1))
    (a b : TangentSpace I x) : petrovTensorD g o x a b ∈ SelfDualBivector g o x := by
  rw [show petrovTensorD g o x a b = selfDualWeylCompose g o x a b -
      (weylScalarA g o x / 6) • selfDualMetricG g o x a b -
      (weylScalarB g o x / weylScalarA g o x) • selfDualWeyl g o x a b by ext; simp]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (selfDualWeylCompose_mem_selfDualBivector g o hgx a b)
      (Submodule.smul_mem _ _ (selfDualMetricG_mem_selfDualBivector g o hgx a b)))
    (Submodule.smul_mem _ _ (selfDualWeyl_mem_selfDualBivector g o hgx a b))

/-- Vanishing of `petrovTensorD g o x` is equivalent to `S² - (a / 12) • 1 - (b / (2a)) • S = 0`. -/
theorem petrovTensorD_eq_zero_iff_selfDualWeylEndo {x : M} (hgx : g.signature x = (3, 1)) :
    petrovTensorD g o x = 0 ↔
      selfDualWeylEndo g o x ^ 2 +
        (-(weylScalarA g o x / 12)) • (1 : Module.End ℂ (SelfDualBivector g o x)) +
        (-(weylScalarB g o x / (2 * weylScalarA g o x))) • selfDualWeylEndo g o x = 0 := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  let S := selfDualWeylEndo g o x; let B := selfDualBivectorEquivFin3 g o x e hori he
  have hsq (Φ : SelfDualBivector g o x) (h e₀ : TangentSpace I x) :
      ((S ^ 2) Φ).val h e₀ = (1 / 4 : ℂ) * ∑ r : Fin 4, ∑ s : Fin 4,
        (lorentzSign4 r : ℂ) * (lorentzSign4 s : ℂ) *
          selfDualWeylCompose g o x h e₀ (e r) (e s) * Φ.val (e r) (e s) := by
    rw [sq, mul_apply_eq_comp]; dsimp only [S]
    simp_rw [selfDualWeylEndo_eq_sum_lorentzBasis g o hgx e he,
      selfDualWeylCompose_eq_sum_lorentzBasis g o x e he, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine sum2_congr fun _ _ ↦ ?_; simp_rw [Finset.mul_sum]; exact sum2_congr fun _ _ ↦ by ring
  have hpoly (Φ : SelfDualBivector g o x) (h e₀ : TangentSpace I x) :
      ((S ^ 2 + (-(weylScalarA g o x / 12)) • (1 : Module.End ℂ (SelfDualBivector g o x)) +
          (-(weylScalarB g o x / (2 * weylScalarA g o x))) • S) Φ).val h e₀ =
        -∑ k : Fin 3, petrovTensorD g o x h e₀ (e 0) (e k.succ) * Φ.val (e 0) (e k.succ) := by
    have hD : -∑ k : Fin 3, petrovTensorD g o x h e₀ (e 0) (e k.succ) * Φ.val (e 0) (e k.succ) =
        (1 / 4 : ℂ) * ∑ r : Fin 4, ∑ s : Fin 4, (lorentzSign4 r : ℂ) * (lorentzSign4 s : ℂ) *
          petrovTensorD g o x h e₀ (e r) (e s) * Φ.val (e r) (e s) := by
      rw [selfDual_lorentz_pairing g o e hori he
        (petrovTensorD_mem_selfDualBivector g o hgx h e₀) Φ.property]; ring
    rw [hD]; change ((S ^ 2) Φ).val h e₀ + -(weylScalarA g o x / 12) * Φ.val h e₀ +
      -(weylScalarB g o x / (2 * weylScalarA g o x)) * (S Φ).val h e₀ = _
    rw [hsq Φ h e₀, ← selfDualMetricG_contract_eq_self g o hgx e hori he Φ h e₀]
    dsimp only [S]; rw [selfDualWeylEndo_eq_sum_lorentzBasis g o hgx e he]
    simp only [petrovTensorD_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum2_congr fun _ _ ↦ by ring
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · ext Φ h e₀; have hp := hpoly Φ h e₀; rw [h0] at hp; simpa using hp
  · ext h e₀ u v
    have hB0 : B ⟨petrovTensorD g o x h e₀,
        petrovTensorD_mem_selfDualBivector g o hgx h e₀⟩ = 0 := by
      ext k; have hp := hpoly (B.symm (Pi.single k 1)) h e₀
      rw [h0, LinearMap.zero_apply, Submodule.coe_zero, LinearMap.zero_apply] at hp
      simpa [B, selfDualBivectorEquivFin3_symm_apply_basis, Pi.single_apply] using
        neg_eq_zero.mp hp.symm
    have hD0 : petrovTensorD g o x h e₀ = 0 := congrArg Subtype.val ((B.map_eq_zero_iff).mp hB0)
    rw [hD0]; simp

end SelfDualWeylEndo

/-! ### 4. Ferrando--Sáez Petrov Type D Characterization and Invariance -/

section PetrovTypeDCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section PointwiseGlobal
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- Pointwise **Petrov type D** property of `(g, o)` at `x : M`. -/
def IsPetrovTypeDAt (x : M) : Prop :=
  ∃ w : ℂ, w ≠ 0 ∧
    Module.finrank ℂ (LinearMap.ker (selfDualWeylEndo g o x +
      (-w) • (1 : Module.End ℂ (SelfDualBivector g o x)))) = 2 ∧
    Module.finrank ℂ (LinearMap.ker (selfDualWeylEndo g o x +
      (2 * w) • (1 : Module.End ℂ (SelfDualBivector g o x)))) = 1
theorem isPetrovTypeDAt_def (x : M) :
    IsPetrovTypeDAt g o x ↔ ∃ w : ℂ, w ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (selfDualWeylEndo g o x +
        (-w) • (1 : Module.End ℂ (SelfDualBivector g o x)))) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (selfDualWeylEndo g o x +
        (2 * w) • (1 : Module.End ℂ (SelfDualBivector g o x)))) = 1 := Iff.rfl

/-- Global **Petrov type D** property of `(g, o)` on `M`. -/
def IsPetrovTypeD : Prop := ∀ x : M, IsPetrovTypeDAt g o x
theorem isPetrovTypeD_def : IsPetrovTypeD g o ↔ ∀ x : M, IsPetrovTypeDAt g o x := Iff.rfl

/-- **Ferrando--Sáez Petrov type D characterization (pointwise)**. -/
theorem isPetrovTypeDAt_iff {x : M} (hgx : g.signature x = (3, 1)) :
    IsPetrovTypeDAt g o x ↔ weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 := by
  obtain ⟨e, hori, he⟩ := exists_oriented_lorentzBasis_at g o hgx
  let B := selfDualBivectorEquivFin3 g o x e hori he; let S := selfDualWeylEndo g o x
  have htr : LinearMap.trace ℂ (Fin 3 → ℂ) (B.conj S) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)), ← trace_conj_fin3 B S,
      trace_selfDualWeylEndo_eq_zero g o hgx]
  have htrp (p : ℕ) : LinearMap.trace ℂ (Fin 3 → ℂ) ((B.conj S) ^ p) =
      LinearMap.trace ℂ (SelfDualBivector g o x) (S ^ p) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)), ← conj_pow_endo,
      ← trace_conj_fin3 B (S ^ p)]
  rw [petrovTensorD_eq_zero_iff_selfDualWeylEndo g o hgx, isPetrovTypeDAt_def,
    weylScalarA_eq_four_mul_trace_sq g o hgx, weylScalarB_eq_eight_mul_trace_cube g o hgx,
    ← htrp 2, ← htrp 3]
  have heq : (∃ w : ℂ, w ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (S + (-w) • (1 : Module.End ℂ _))) = 2 ∧
      Module.finrank ℂ (LinearMap.ker (S + (2 * w) • (1 : Module.End ℂ _))) = 1) ↔
      ∃ w : ℂ, w ≠ 0 ∧ Module.finrank ℂ (LinearMap.ker (B.conj S - w • 1)) = 2 ∧
        Module.finrank ℂ (LinearMap.ker (B.conj S + (2 * w) • 1)) = 1 :=
    exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr
      (by rw [← finrank_ker_conj B, show B.conj (S + (-w) • 1) = B.conj S - w • 1 by
        ext; simp [LinearEquiv.conj_apply, sub_eq_add_neg]])
      (by rw [← finrank_ker_conj B, show B.conj (S + (2 * w) • 1) = B.conj S + (2 * w) • 1 by
        ext; simp [LinearEquiv.conj_apply]])
  rw [heq, petrovTypeD_fin3_alg htr]
  have hc_sub (c₁ c₂ : ℂ) :
      B.conj (S ^ 2 + (-c₁) • 1 + (-c₂) • S) = (B.conj S) ^ 2 - c₁ • 1 - c₂ • (B.conj S) := by
    rw [conj_poly]; exact LinearMap.ext fun _ ↦ by simp [sub_eq_add_neg]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ B.conj.injective ?_, fun h ↦ ?_⟩
  · rw [hc_sub, LinearEquiv.map_zero]; exact h
  · have hc := congrArg B.conj h; rw [hc_sub, LinearEquiv.map_zero] at hc; exact hc

/-- **Ferrando--Sáez Petrov type D characterization (pointwise, global Lorentzian metric)**. -/
theorem isPetrovTypeDAt_iff_of_isLorentzianMetric (hg : IsLorentzianMetric 3 g) (x : M) :
    IsPetrovTypeDAt g o x ↔ weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 :=
  isPetrovTypeDAt_iff g o ((isLorentzianMetric_iff 3 g).mp hg x)

/-- **Ferrando--Sáez Petrov type D characterization (global)**. -/
theorem isPetrovTypeD_iff (hg : IsLorentzianMetric 3 g) :
    IsPetrovTypeD g o ↔ ∀ x : M, weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 :=
  forall_congr' fun x ↦ isPetrovTypeDAt_iff_of_isLorentzianMetric g o hg x

private lemma not_isPetrovTypeDAt_of_signature_ne {x : M} (hgx : g.signature x ≠ (3, 1)) :
    ¬ IsPetrovTypeDAt g o x := by
  rintro ⟨w, hw, h2, _⟩; rw [selfDualWeylEndo_eq_zero_of_signature_ne g o hgx] at h2
  have hbot : LinearMap.ker ((0 : Module.End ℂ (SelfDualBivector g o x)) +
      (-w) • (1 : Module.End ℂ _)) = ⊥ := eq_bot_iff.mpr fun v hv ↦
    (smul_eq_zero.mp (by simpa [LinearMap.mem_ker] using hv : (-w) • v = 0)).resolve_left
      (neg_ne_zero.mpr hw)
  rw [hbot, finrank_bot] at h2; exact absurd h2 (by decide)

end PointwiseGlobal

private lemma isPetrovTypeDAt_iff_of_sig_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}
    {o : TauCeti.Manifold.Orientation I M (Fin 4)}
    {o' : TauCeti.Manifold.Orientation J N (Fin 4)} {x : M} {y : N}
    (hsig : g.signature x = g'.signature y)
    (h : g.signature x = (3, 1) → ((weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ↔
      (weylScalarA g' o' y ≠ 0 ∧ petrovTensorD g' o' y = 0))) :
    IsPetrovTypeDAt g o x ↔ IsPetrovTypeDAt g' o' y := by
  by_cases hgx : g.signature x = (3, 1)
  · rw [isPetrovTypeDAt_iff g o hgx, isPetrovTypeDAt_iff g' o' (hsig.symm.trans hgx)]; exact h hgx
  · exact iff_of_false (not_isPetrovTypeDAt_of_signature_ne g o hgx)
      (not_isPetrovTypeDAt_of_signature_ne g' o' (by rwa [← hsig]))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma signature_scale_pointwise {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {x : M} {c : ℝ} (hc : c ≠ 0) (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v) :
    g.signature x = g₀.signature x := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hQ : (g x).toBilinForm.toQuadraticMap = (c ^ 2) • (g₀ x).toBilinForm.toQuadraticMap :=
    QuadraticMap.ext fun v ↦ hscale v v
  exact Prod.ext
    (by rw [g.signature_fst, g₀.signature_fst, hQ, QuadraticForm.sigPos_smul_of_pos _ hc2])
    (by rw [g.signature_snd, g₀.signature_snd, hQ, QuadraticForm.sigNeg_smul_of_pos _ hc2])

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma signature_isLocalIsometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')} {f : M → M'}
    (hf : g.IsLocalIsometry g' f) (x : M) : g.signature x = g'.signature (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have heq : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap
      (g' (f x)).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' := fun v ↦ by
         have hv : e.toLinearEquiv v = mfderiv I I' f x v := by
           change (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) v = mfderiv I I' f x v; rw [he]
         change g' (f x) (e.toLinearEquiv v) (e.toLinearEquiv v) = g x v v
         rw [hv, hf.apply_mfderiv] }⟩
  exact Prod.ext (by rw [g.signature_fst, g'.signature_fst]; exact heq.sigPos_eq)
    (by rw [g.signature_snd, g'.signature_snd]; exact heq.sigNeg_eq)

/-- Pointwise Petrov type D is independent of manifold orientation. -/
@[simp] theorem isPetrovTypeDAt_neg_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    IsPetrovTypeDAt g (-o) x ↔ IsPetrovTypeDAt g o x :=
  isPetrovTypeDAt_iff_of_sig_eq rfl fun _ ↦ by
    simp [weylScalarA_neg, petrovTensorD_neg_eq_zero_iff]

private lemma isPetrovTypeDAt_scale_pointwise
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M} {c : ℝ}
    (hc : c ≠ 0) (hscale : ∀ u v, g x u v = c ^ 2 * g₀ x u v)
    (hA : weylScalarA g₀ o x = (c : ℂ) ^ 4 * weylScalarA g o x)
    (hD : petrovTensorD g₀ o x = petrovTensorD g o x) :
    IsPetrovTypeDAt g o x ↔ IsPetrovTypeDAt g₀ o x :=
  isPetrovTypeDAt_iff_of_sig_eq (signature_scale_pointwise hc hscale) fun _ ↦ by
    have hc4 : (c : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hc)
    rw [← hD]; exact and_congr_left fun _ ↦
      ⟨fun h h0 ↦ h (by rw [h0] at hA; exact (mul_eq_zero.mp hA.symm).resolve_left hc4),
       fun h h0 ↦ h (by rw [h0, mul_zero] at hA; exact hA)⟩

/-- Pointwise Petrov type D is conformally invariant under positive conformal factors. -/
theorem isPetrovTypeDAt_conformalScale_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    IsPetrovTypeDAt (g₀.conformalScale Θ hΘ hΘ_pos) o x ↔ IsPetrovTypeDAt g₀ o x :=
  isPetrovTypeDAt_scale_pointwise o (hΘ_pos x).ne' (g₀.conformalScale_apply Θ hΘ hΘ_pos x)
    (weylScalarA_conformalScale g₀ Θ hΘ hΘ_pos o x)
    (petrovTensorD_conformalScale g₀ Θ hΘ hΘ_pos o x)

/-- Pointwise Petrov type D is conformally invariant under nowhere-vanishing conformal factors. -/
theorem isPetrovTypeDAt_conformalScaleNeZero_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    IsPetrovTypeDAt (g₀.conformalScaleNeZero Θ hΘ hΘ_ne) o x ↔ IsPetrovTypeDAt g₀ o x :=
  isPetrovTypeDAt_scale_pointwise o (hΘ_ne x) (g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x)
    (weylScalarA_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x)
    (petrovTensorD_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x)

/-- Pointwise Petrov type D is preserved under restriction to any open submanifold `U`. -/
@[simp] theorem isPetrovTypeDAt_restrictOpenTangentSpace_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (U : Opens M) (x : U) :
    IsPetrovTypeDAt (g.restrictOpenTangentSpace U) (o.restrict U) x ↔
      IsPetrovTypeDAt g o x :=
  isPetrovTypeDAt_iff_of_sig_eq (signature_isLocalIsometry (g.isLocalIsometry_subtype_val U) x)
    fun _ ↦ by
      rw [weylScalarA_restrictOpenTangentSpace, petrovTensorD_restrictOpenTangentSpace_eq_zero_iff]

/-- Pointwise Petrov type D is preserved by any local isometry regardless of orientation. -/
theorem isPetrovTypeDAt_isLocalIsometry_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (o' : TauCeti.Manifold.Orientation J N (Fin 4)) (x : M) :
    IsPetrovTypeDAt g o x ↔ IsPetrovTypeDAt g' o' (f x) :=
  isPetrovTypeDAt_iff_of_sig_eq (signature_isLocalIsometry hf x) fun _ ↦ by
    simp only [ne_eq, weylScalarA_eq_zero_iff_of_isLocalIsometry hf o o' x,
      petrovTensorD_eq_zero_iff_of_isLocalIsometry hf o o' x]

section LocalConformal
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

/-- A smooth metric `g` **is locally conformal to Petrov type D at `x : M`**. -/
def IsLocallyConformalToPetrovTypeDAt (x : M) : Prop :=
  ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U))
    (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0),
    IsPetrovTypeD g₀ (o.restrict U) ∧
      g.restrictOpenTangentSpace U = g₀.conformalScaleNeZero Θ hΘ hΘ_ne
theorem isLocallyConformalToPetrovTypeDAt_def (x : M) :
    IsLocallyConformalToPetrovTypeDAt g o x ↔
      ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U))
        (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0),
        IsPetrovTypeD g₀ (o.restrict U) ∧
          g.restrictOpenTangentSpace U = g₀.conformalScaleNeZero Θ hΘ hΘ_ne := Iff.rfl

/-- A smooth metric `g` **is locally conformal to Petrov type D** on `M`. -/
def IsLocallyConformalToPetrovTypeD : Prop := ∀ x : M, IsLocallyConformalToPetrovTypeDAt g o x
theorem isLocallyConformalToPetrovTypeD_def :
    IsLocallyConformalToPetrovTypeD g o ↔ ∀ x : M, IsLocallyConformalToPetrovTypeDAt g o x :=
  Iff.rfl

/-- **Local conformal Petrov type D characterization**. -/
theorem isLocallyConformalToPetrovTypeDAt_iff (hg : IsLorentzianMetric 3 g) (x : M) :
    IsLocallyConformalToPetrovTypeDAt g o x ↔
      ∀ᶠ y in 𝓝 x, weylScalarA g o y ≠ 0 ∧ petrovTensorD g o y = 0 := by
  constructor
  · rintro ⟨U, hxU, g₀, Θ, hΘ, hΘ_ne, hD, hgU⟩
    refine eventually_of_mem (U.isOpen.mem_nhds hxU) fun y hyU ↦ ?_
    have h1 := (isPetrovTypeDAt_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne (o.restrict U)
      ⟨y, hyU⟩).mpr (hD ⟨y, hyU⟩)
    rw [← hgU, isPetrovTypeDAt_restrictOpenTangentSpace_iff] at h1
    exact (isPetrovTypeDAt_iff_of_isLorentzianMetric g o hg y).mp h1
  · intro hev; obtain ⟨s, hs, hs_open, hxs⟩ := eventually_nhds_iff.mp hev
    let U : Opens M := ⟨s, hs_open⟩
    refine ⟨U, hxs, g.restrictOpenTangentSpace U, fun _ ↦ 1, contMDiff_const,
      fun _ ↦ one_ne_zero, fun y ↦ ?_, (g.restrictOpenTangentSpace U).conformalScaleNeZero_one.symm⟩
    rw [isPetrovTypeDAt_restrictOpenTangentSpace_iff,
      isPetrovTypeDAt_iff_of_isLorentzianMetric g o hg y.val]
    exact hs y.val y.property

/-- **Global conformal Petrov type D characterization**. -/
theorem isLocallyConformalToPetrovTypeD_iff (hg : IsLorentzianMetric 3 g) :
    IsLocallyConformalToPetrovTypeD g o ↔
      ∀ x : M, weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 :=
  ⟨fun h x ↦ ((isLocallyConformalToPetrovTypeDAt_iff g o hg x).mp (h x)).self_of_nhds,
    fun h x ↦ (isLocallyConformalToPetrovTypeDAt_iff g o hg x).mpr (Eventually.of_forall h)⟩

end LocalConformal

end PetrovTypeDCharacterization

/-! ### 5. `AdS₂ × ℍ²` Petrov Type D and Flat Minkowski Witnesses -/

section Ads2H2Witnesses

private lemma ads2H2Basis_orientation (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Basis a b x).orientation =
      (TauCeti.Manifold.Orientation.euclideanSpace 4).orientationAt x := by
  let b₀ : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [TauCeti.Manifold.Orientation.orientationAt_euclideanSpace]
  change (ads2H2Basis a b x).orientation = b₀.orientation
  rw [eq_comm, b₀.orientation_eq_iff_det_pos, b₀.det_apply]
  let c : Fin 4 → ℝ := ![Real.exp (a * x 1), 1, Real.exp (b * x 3), 1]
  have hvec (j : Fin 4) : ads2H2Basis a b x j = c j • b₀ j := by
    rw [ads2H2Basis_apply, show b₀ j = EuclideanSpace.single j 1 from
      (PiLp.basisFun_apply 2 ℝ (Fin 4) j).trans rfl]
    fin_cases j <;>
      simp only [c, ads2H2Frame_zero, ads2H2Frame_one, ads2H2Frame_two, ads2H2Frame_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      first | rfl | exact (one_smul ℝ _).symm
  have hmat : b₀.toMatrix (ads2H2Basis a b x) = Matrix.diagonal c := by
    ext i j; rw [Module.Basis.toMatrix_apply, hvec j, map_smul, smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; positivity
private lemma ads2H2_signature (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).signature x = (3, 1) :=
  (isLorentzianMetric_iff 3 (ads2H2Metric a b)).mp (isLorentzianMetric_ads2H2Metric a b) x
private lemma ads2H2_penrose_zero_succ (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (j k : Fin 3) :
    penroseWeylTensor (ads2H2Metric a b) x (ads2H2Basis a b x 0)
        (ads2H2Basis a b x j.succ) (ads2H2Basis a b x 0) (ads2H2Basis a b x k.succ) =
      Matrix.diagonal ![(a ^ 2 + b ^ 2) / 3, -(a ^ 2 + b ^ 2) / 6,
        -(a ^ 2 + b ^ 2) / 6] j k := by
  simp only [penroseWeylTensor_apply, ads2H2Basis_apply, weylTensor_ads2H2Frame]
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp [ads2H2RiemannFrame_def, ads2H2SchoutenDiag_def, Matrix.diagonal] <;> ring
private lemma ads2H2_rightDual_zero_succ (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (j k : Fin 3) :
    weylRightDual (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x
        (ads2H2Basis a b x 0) (ads2H2Basis a b x j.succ) (ads2H2Basis a b x 0)
        (ads2H2Basis a b x k.succ) = 0 := by
  set e := ads2H2Basis a b x
  rw [weylRightDual_eq_sum_lorentzBasis _ _ _ e (ads2H2Metric_basis a b x),
    lorentzianVolumeForm_eq_det_of_lorentzBasis _ _ _ e (ads2H2Basis_orientation a b x)
      (ads2H2Metric_basis a b x)]
  simp_rw [basis_det_eq_delta e]
  simp only [e, penroseWeylTensor_apply, ads2H2Basis_apply, weylTensor_ads2H2Frame]
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_four, Matrix.det_fin_four, delta4Z, ads2H2RiemannFrame_def,
      ads2H2SchoutenDiag_def, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two,
      lorentzSign4_three]
private lemma ads2H2_selfDualWeylEndo_toMatrix (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3))
        ((selfDualBivectorEquivFin3 (ads2H2Metric a b)
          (TauCeti.Manifold.Orientation.euclideanSpace 4) x
          (ads2H2Basis a b x) (ads2H2Basis_orientation a b x)
          (ads2H2Metric_basis a b x)).conj
          (selfDualWeylEndo (ads2H2Metric a b)
            (TauCeti.Manifold.Orientation.euclideanSpace 4) x)) =
      Matrix.diagonal ![-2 * (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6),
        ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6, ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6] := by
  ext j k
  rw [selfDualWeylEndo_toMatrix _ _ (ads2H2_signature a b x) (ads2H2Basis a b x)
    (ads2H2Basis_orientation a b x) (ads2H2Metric_basis a b x), selfDualWeyl_apply,
    ads2H2_penrose_zero_succ, ads2H2_rightDual_zero_succ]
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp [Matrix.diagonal] <;> ring
private lemma ads2H2_trace_pow (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (p : ℕ) :
    LinearMap.trace ℂ
        (SelfDualBivector (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x)
        (selfDualWeylEndo (ads2H2Metric a b)
          (TauCeti.Manifold.Orientation.euclideanSpace 4) x ^ p) =
      (-2 * (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6)) ^ p +
        2 * ((((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6) ^ p) := by
  rw [trace_conj_fin3 (selfDualBivectorEquivFin3 (ads2H2Metric a b)
      (TauCeti.Manifold.Orientation.euclideanSpace 4) x
      (ads2H2Basis a b x) (ads2H2Basis_orientation a b x) (ads2H2Metric_basis a b x)),
    conj_pow_endo, ← LinearMap.toMatrix_pow, ads2H2_selfDualWeylEndo_toMatrix]
  simp [Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_three]; ring

/-- Exact quadratic complex Weyl scalar of `ads2H2Metric a b`. -/
theorem weylScalarA_ads2H2Metric (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    weylScalarA (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x =
      (2 / 3 : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2 := by
  rw [weylScalarA_eq_four_mul_trace_sq _ _ (ads2H2_signature a b x), ads2H2_trace_pow]; ring

/-- Exact cubic complex Weyl scalar of `ads2H2Metric a b`. -/
theorem weylScalarB_ads2H2Metric (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    weylScalarB (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x =
      -(2 / 9 : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 3 := by
  rw [weylScalarB_eq_eight_mul_trace_cube _ _ (ads2H2_signature a b x), ads2H2_trace_pow]; ring

/-- Exact complex Weyl scalar `weylScalarW = (a² + b²) / 6` on non-flat `ads2H2Metric`. -/
theorem weylScalarW_ads2H2Metric {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) :
    weylScalarW (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6 := by
  have hr : (0 : ℝ) < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have hsum : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    simpa [Complex.ofReal_add, Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr hr.ne'
  rw [weylScalarW_def, weylScalarA_ads2H2Metric, weylScalarB_ads2H2Metric]; field_simp; ring

private lemma fin3_diag_poly_eq_zero (c : ℂ) {S : Module.End ℂ (Fin 3 → ℂ)}
    (hS : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 3)) (Pi.basisFun ℂ (Fin 3)) S =
      Matrix.diagonal ![-2 * c, c, c]) : S ^ 2 + (-(2 * c ^ 2)) • 1 + c • S = 0 := by
  have hcol (j : Fin 3) : S (Pi.single j 1) = (![-2 * c, c, c] j) • Pi.single j 1 := by
    ext i; have hij := congrFun (congrFun hS i) j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.diagonal_apply] at hij
    simp only [hij, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs with h <;> simp [h]
  refine (Pi.basisFun ℂ (Fin 3)).ext fun j ↦ ?_; rw [Pi.basisFun_apply]
  have hsq : (S ^ 2) (Pi.single j 1) = (![-2 * c, c, c] j ^ 2) • Pi.single j 1 := by
    rw [sq, mul_apply_eq_comp, hcol j, map_smul, hcol j, smul_smul, ← sq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
    hsq, hcol j, smul_smul, ← add_smul]
  rw [show ![-2 * c, c, c] j ^ 2 + -(2 * c ^ 2) + c * ![-2 * c, c, c] j = 0 by
    rcases fin3_cases j with rfl | rfl | rfl <;> simp <;> ring, zero_smul]

/-- The Ferrando--Sáez tensor `petrovTensorD` vanishes identically on `ads2H2Metric a b`. -/
theorem petrovTensorD_ads2H2Metric_eq_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    petrovTensorD (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x = 0 := by
  rw [petrovTensorD_eq_zero_iff_selfDualWeylEndo _ _ (ads2H2_signature a b x)]
  set c : ℂ := ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 6
  have ha : -(weylScalarA (ads2H2Metric a b)
      (TauCeti.Manifold.Orientation.euclideanSpace 4) x / 12) = -(2 * c ^ 2) := by
    rw [weylScalarA_ads2H2Metric]; dsimp only [c]; ring
  have hb : -(weylScalarB (ads2H2Metric a b)
      (TauCeti.Manifold.Orientation.euclideanSpace 4) x /
      (2 * weylScalarA (ads2H2Metric a b)
        (TauCeti.Manifold.Orientation.euclideanSpace 4) x)) = c := by
    rw [weylScalarA_ads2H2Metric, weylScalarB_ads2H2Metric]; dsimp only [c]
    by_cases h : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 0 <;> [simp [h]; (field_simp; ring)]
  rw [ha, hb]
  let B := selfDualBivectorEquivFin3 (ads2H2Metric a b)
    (TauCeti.Manifold.Orientation.euclideanSpace 4) x
    (ads2H2Basis a b x) (ads2H2Basis_orientation a b x) (ads2H2Metric_basis a b x)
  have hconj := fin3_diag_poly_eq_zero c (ads2H2_selfDualWeylEndo_toMatrix a b x)
  rw [← conj_poly B (selfDualWeylEndo (ads2H2Metric a b)
    (TauCeti.Manifold.Orientation.euclideanSpace 4) x) (-(2 * c ^ 2)) c] at hconj
  exact B.conj.injective (hconj.trans (LinearEquiv.map_zero B.conj).symm)

/-- Exact Petrov type D characterization of `ads2H2Metric a b`. -/
theorem isPetrovTypeDAt_ads2H2Metric_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    IsPetrovTypeDAt (ads2H2Metric a b) (TauCeti.Manifold.Orientation.euclideanSpace 4) x ↔
      a ≠ 0 ∨ b ≠ 0 := by
  rw [isPetrovTypeDAt_iff _ _ (ads2H2_signature a b x),
    and_iff_left (petrovTensorD_ads2H2Metric_eq_zero a b x), weylScalarA_ads2H2Metric,
    show (2 / 3 : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2 =
      (((2 / 3 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_ne_zero]
  refine ⟨fun h ↦ by_contra fun hab ↦ ?_, fun h h0 ↦ ?_⟩
  · rcases not_or.mp hab with ⟨ha, hb⟩; rw [not_not.mp ha, not_not.mp hb] at h; norm_num at h
  · rcases h with ha | hb <;>
      [have hp := sq_pos_of_ne_zero ha; have hp := sq_pos_of_ne_zero hb] <;>
      nlinarith [sq_nonneg a, sq_nonneg b]

/-- **Curved Petrov type D witness**: `ads2H2Metric 1 1` is globally of Petrov type D. -/
theorem isPetrovTypeD_ads2H2Metric_one_one :
    IsPetrovTypeD (ads2H2Metric 1 1) (TauCeti.Manifold.Orientation.euclideanSpace 4) := fun x ↦
  (isPetrovTypeDAt_ads2H2Metric_iff 1 1 x).mpr (Or.inl one_ne_zero)

/-- **Flat non-type-D witness**: Minkowski space `ads2H2Metric 0 0` is not of Petrov type D. -/
theorem not_isPetrovTypeDAt_ads2H2Metric_zero_zero (x : EuclideanSpace ℝ (Fin 4)) :
    ¬ IsPetrovTypeDAt (ads2H2Metric 0 0) (TauCeti.Manifold.Orientation.euclideanSpace 4) x := by
  rw [isPetrovTypeDAt_ads2H2Metric_iff]; simp

end Ads2H2Witnesses

end Lorentzian

end
