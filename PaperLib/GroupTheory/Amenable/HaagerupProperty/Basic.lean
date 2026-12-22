module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import TauCeti.GroupTheory.HaagerupProperty.Basic

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Foundations of the Haagerup Property and Conditionally Negative-Definite Kernels

This module develops the kernel-theoretic and group-theoretic foundations of the Haagerup property
(`TauCeti.HasHaagerupProperty`) for discrete groups, formalized under standard Lean axioms:

1. **Complex Hermitian conditionally negative-definite kernels
   (`PaperLib.HaagerupProperty.IsComplexConditionallyNegDef`) and complex Schoenberg theorem**:
   conjugate-symmetric kernels $K : X \times X \to \mathbb{C}$ whose zero-sum Hermitian forms are
   real and nonpositive, equivalence with `TauCeti.IsConditionallyNegDef` for real-valued kernels,
   and Schoenberg's characterization $K$ complex conditionally negative definite iff
   $(x, y) \mapsto \exp(-t K(x, y))$ is positive semidefinite for all $t > 0$ (equivalently
   $t \ge 0$).
2. **Single-scale ($t = 1$) converse sharpness
   (`PaperLib.HaagerupProperty.schoenbergIntKernel`)**: an explicit symmetric, nonnegative,
   zero-diagonal, left-invariant kernel on `Multiplicative ℤ` lifted from $\mathbb{Z}/4\mathbb{Z}$
   with values $(0, 1, 3, 1)$ for which $(g, h) \mapsto \exp(-K(g, h))$ is positive semidefinite
   at $t = 1$, yet $K$ fails conditional negative definiteness.
3. **Kolmogorov–Delorme–Guichardet Hilbert squared-distance realization**: a real kernel $K$ on $X$
   is conditionally negative definite with vanishing diagonal iff $K(x, y) = \|R(x) - R(y)\|^2$ for
   a map $R : X \to \mathcal{H}$ into a real Hilbert space (with $R(x_0) = 0$ at any chosen
   basepoint $x_0 \in X$).
4. **Subgroup zero-extension, local-to-global permanence, and finite direct products**:
   `PaperLib.Subgroup.extendZero` preserves positive definiteness of left-invariant kernels and
   cofinite decay, yielding
   `TauCeti.HasHaagerupProperty G ↔ ∀ K : Subgroup G, K.FG → TauCeti.HasHaagerupProperty K`
   as well as stability under binary and finite indexed direct products.

## Main definitions

* `PaperLib.HaagerupProperty.IsComplexConditionallyNegDef`: complex Hermitian conditionally
  negative-definite kernels $X \times X \to \mathbb{C}$.
* `PaperLib.HaagerupProperty.schoenbergModFourFun`: profile $(0, 1, 3, 1)$ on
  $\mathbb{Z}/4\mathbb{Z}$.
* `PaperLib.HaagerupProperty.schoenbergIntKernel`: left-invariant kernel on `Multiplicative ℤ`
  lifted from `PaperLib.HaagerupProperty.schoenbergModFourFun`.
* `PaperLib.Subgroup.extendZero`: zero-extension of a function $H \to \alpha$ on a subgroup
  $H \le G$ to the ambient group $G$.

## Main results

* `PaperLib.HaagerupProperty.isComplexConditionallyNegDef_ofReal_iff`: equivalence between
  `PaperLib.HaagerupProperty.IsComplexConditionallyNegDef` for real-valued kernels and
  `TauCeti.IsConditionallyNegDef`.
* `PaperLib.HaagerupProperty.schoenberg_complex_exp_kernel_tfae`,
  `PaperLib.HaagerupProperty.isComplexConditionallyNegDef_iff_posSemidef_exp_pos`,
  `PaperLib.HaagerupProperty.isComplexConditionallyNegDef_iff_posSemidef_exp_nonneg`:
  Schoenberg's exponential theorem for complex Hermitian kernels.
* `PaperLib.HaagerupProperty.posSemidef_cexp_neg_schoenbergIntKernel`,
  `PaperLib.HaagerupProperty.not_isConditionallyNegDef_schoenbergIntKernel`,
  `PaperLib.HaagerupProperty.not_isComplexConditionallyNegDef_schoenbergIntKernel`:
  sharpness of all-scale quantification in Schoenberg's converse at $t = 1$.
* `PaperLib.HaagerupProperty.exists_hilbert_norm_sub_sq_pointed`,
  `PaperLib.HaagerupProperty.exists_hilbert_norm_sub_sq_iff`:
  Kolmogorov–Delorme–Guichardet real Hilbert squared-distance realization.
* `PaperLib.Subgroup.tendsto_extendZero_cofinite`, `PaperLib.Subgroup.posSemidef_extendZero`:
  cofinite decay and positive-definite zero-extension from a subgroup.
* `PaperLib.HaagerupProperty.hasHaagerupProperty_iff_forall_fg_subgroup`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_prod`,
  `PaperLib.HaagerupProperty.hasHaagerupProperty_pi`:
  local-to-global reduction to finitely generated subgroups and closure under finite products.

## References

* I. J. Schoenberg, *Metric spaces and positive definite functions*, Transactions of the American
  Mathematical Society (1938), doi:10.1090/s0002-9947-1938-1501980-0.
* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg, and A. Valette, *Groups with the Haagerup
  Property: Gromov's a-T-menability*, Progress in Mathematics, Birkhäuser, Basel (2001),
  doi:10.1007/978-3-0348-8237-8.
* Shubhabrata Das, Partha Sarathi Ghosh, *Stability of Haagerup property under graph product*,
  arXiv:2602.03568 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TauCeti Topology
open scoped ComplexConjugate ComplexOrder Matrix RealInnerProductSpace

namespace PaperLib.HaagerupProperty

/-! ### Complex Hermitian conditionally negative-definite kernels -/

section ComplexKernelHelpers
private lemma complex_nonpos_iff {z : ℂ} : z ≤ 0 ↔ z.re ≤ 0 ∧ z.im = 0 := by
  rw [← sub_nonneg, zero_sub, Complex.nonneg_iff, Complex.neg_re, Complex.neg_im,
    Left.nonneg_neg_iff, eq_comm, neg_eq_zero]

private lemma posSemidef_complex_iff_fin {X : Type*} {M : X → X → ℂ} :
    Matrix.PosSemidef M ↔ (∀ x y, star (M x y) = M y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
        0 ≤ ∑ i, ∑ j, star (c i) * M (x i) (x j) * c j := by
  rw [posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun ⟨hsymm, hpos⟩ ↦ ⟨hsymm, fun _ x c ↦ hpos x c⟩, fun ⟨hsymm, hpos⟩ ↦ ⟨hsymm, ?_⟩⟩
  intro ι _ v c; classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine (hpos (Fintype.card ι) (fun i ↦ v (e i)) (fun i ↦ c (e i))).trans_eq ?_
  exact Fintype.sum_equiv e _ (fun i ↦ ∑ j, star (c i) * M (v i) (v j) * c j) fun i ↦
    Fintype.sum_equiv e _ (fun j ↦ star (c (e i)) * M (v (e i)) (v j) * c j) fun _ ↦ rfl

private lemma posSemidef_of_isEmpty_complex {X : Type*} [IsEmpty X] (M : X → X → ℂ) :
    Matrix.PosSemidef M := by
  refine posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a ↦ isEmptyElim a, fun {ι : Type} _ v _ ↦ ?_⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι; exact isEmptyElim (v i₀)
  · have : IsEmpty ι := not_nonempty_iff.mp hι; simp
end ComplexKernelHelpers

section ComplexConditionallyNegDef
variable {X : Type*}

/-- A complex-valued kernel `K : X → X → ℂ` is **complex Hermitian conditionally negative definite**
if it is conjugate-symmetric (`star (K x y) = K y x`) and every zero-sum finite Hermitian form
satisfies `∑ i, ∑ j, star (c i) * K (x i) (x j) * c j ≤ 0` in the `ComplexOrder` partial order
(meaning its imaginary part vanishes and its real part is nonpositive). -/
def IsComplexConditionallyNegDef (K : X → X → ℂ) : Prop :=
  (∀ x y, star (K x y) = K y x) ∧ ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
    ∑ i, c i = 0 → ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j ≤ 0

/-- Definitional unfolding of `PaperLib.HaagerupProperty.IsComplexConditionallyNegDef`. -/
theorem isComplexConditionallyNegDef_def (K : X → X → ℂ) :
    IsComplexConditionallyNegDef K = ((∀ x y, star (K x y) = K y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
        ∑ i, c i = 0 → ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j ≤ 0) := by rfl

/-- Characterization of `PaperLib.HaagerupProperty.IsComplexConditionallyNegDef` by conjugate
symmetry and zero-sum Hermitian nonpositivity. -/
@[grind =]
theorem isComplexConditionallyNegDef_iff {K : X → X → ℂ} :
    IsComplexConditionallyNegDef K ↔ (∀ x y, star (K x y) = K y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
        ∑ i, c i = 0 → ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j ≤ 0 := by rfl

/-- Every complex conditionally negative-definite kernel is conjugate-symmetric. -/
theorem IsComplexConditionallyNegDef.symm {K : X → X → ℂ} (hK : IsComplexConditionallyNegDef K)
    (x y : X) : star (K x y) = K y x := hK.1 x y

/-- Every diagonal entry `K x x` of a complex conditionally negative-definite kernel is real, so
`(K x x).im = 0`. -/
theorem IsComplexConditionallyNegDef.diag_im {K : X → X → ℂ} (hK : IsComplexConditionallyNegDef K)
    (x : X) : (K x x).im = 0 := by
  have h := congrArg Complex.im (hK.symm x x)
  simp only [RCLike.star_def, Complex.conj_im] at h; linarith

/-- Zero-sum Hermitian nonpositivity of a complex conditionally negative-definite kernel over
`Fin n`. -/
theorem IsComplexConditionallyNegDef.fin_sum_nonpos {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) {n : ℕ} (x : Fin n → X) {c : Fin n → ℂ}
    (hc : ∑ i, c i = 0) : ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j ≤ 0 := hK.2 n x c hc

/-- Zero-sum Hermitian nonpositivity of a complex conditionally negative-definite kernel over any
finite index type `[Fintype ι]`. -/
theorem IsComplexConditionallyNegDef.sum_nonpos {ι : Type*} [Fintype ι] {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) (x : ι → X) {c : ι → ℂ} (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j ≤ 0 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hc' : ∑ i : Fin (Fintype.card ι), c (e i) = 0 := by
    rw [Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl, hc]
  have heq : (∑ i, ∑ j, star (c (e i)) * K (x (e i)) (x (e j)) * c (e j)) =
      ∑ i : ι, ∑ j : ι, star (c i) * K (x i) (x j) * c j :=
    Fintype.sum_equiv e _ (fun i ↦ ∑ j, star (c i) * K (x i) (x j) * c j) fun i ↦
      Fintype.sum_equiv e _ (fun j ↦ star (c (e i)) * K (x (e i)) (x j) * c j) fun _ ↦ rfl
  exact heq.symm.trans_le (hK.fin_sum_nonpos (fun i ↦ x (e i)) hc')

/-- Pointwise congruence for `PaperLib.HaagerupProperty.IsComplexConditionallyNegDef`. -/
theorem IsComplexConditionallyNegDef.congr {K L : X → X → ℂ} (hK : IsComplexConditionallyNegDef K)
    (h : ∀ x y, K x y = L x y) : IsComplexConditionallyNegDef L := by
  refine ⟨fun x y ↦ by rw [← h, ← h, hK.symm x y], fun n x c hc ↦ ?_⟩
  simp_rw [← h]; exact hK.fin_sum_nonpos x hc

/-- Pullback of a complex conditionally negative-definite kernel along an arbitrary map
`g : Y → X`. -/
theorem IsComplexConditionallyNegDef.comp {Y : Type*} {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) (g : Y → X) :
    IsComplexConditionallyNegDef (fun x y : Y ↦ K (g x) (g y)) :=
  ⟨fun x y ↦ hK.symm (g x) (g y), fun _ x _ hc ↦ hK.fin_sum_nonpos (fun i ↦ g (x i)) hc⟩

/-- Complex conditionally negative-definite kernels are closed under pointwise addition. -/
theorem IsComplexConditionallyNegDef.add {K L : X → X → ℂ} (hK : IsComplexConditionallyNegDef K)
    (hL : IsComplexConditionallyNegDef L) :
    IsComplexConditionallyNegDef (fun x y ↦ K x y + L x y) := by
  refine ⟨fun x y ↦ by dsimp only; rw [star_add, hK.symm x y, hL.symm x y], fun n x c hc ↦ ?_⟩
  have heq : (∑ i, ∑ j, star (c i) * (K (x i) (x j) + L (x i) (x j)) * c j) =
      (∑ i, ∑ j, star (c i) * K (x i) (x j) * c j) +
        ∑ i, ∑ j, star (c i) * L (x i) (x j) * c j := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  rw [heq]; exact add_nonpos (hK.fin_sum_nonpos x hc) (hL.fin_sum_nonpos x hc)

/-- Complex conditionally negative-definite kernels are closed under nonnegative real scalar
multiplication. -/
theorem IsComplexConditionallyNegDef.smul {K : X → X → ℂ} (hK : IsComplexConditionallyNegDef K)
    {r : ℝ} (hr : 0 ≤ r) : IsComplexConditionallyNegDef (fun x y ↦ (r : ℂ) * K x y) := by
  have hr_star : star (r : ℂ) = (r : ℂ) := by simp
  refine ⟨fun x y ↦ by dsimp only; rw [star_mul', hK.symm x y, hr_star, mul_comm],
    fun n x c hc ↦ ?_⟩
  have heq : (∑ i, ∑ j, star (c i) * ((r : ℂ) * K (x i) (x j)) * c j) =
      (r : ℂ) * ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  obtain ⟨hre, him⟩ := complex_nonpos_iff.mp (hK.fin_sum_nonpos x hc)
  refine complex_nonpos_iff.mpr ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hr hre
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him,
      mul_zero]

/-- Every real constant kernel `(x, y) ↦ (c : ℂ)` (`c : ℝ`) is complex conditionally negative
definite. -/
theorem isComplexConditionallyNegDef_const_real (c : ℝ) :
    IsComplexConditionallyNegDef (fun _ _ : X ↦ (c : ℂ)) := by
  refine ⟨fun _ _ ↦ by simp, fun n _ w hw ↦ ?_⟩
  have heq : (∑ i, ∑ j, star (w i) * (c : ℂ) * w j) =
      (c : ℂ) * (∑ i, star (w i)) * ∑ j, w j := by
    have hinner (i : Fin n) :
        (∑ j, star (w i) * (c : ℂ) * w j) = ((c : ℂ) * star (w i)) * ∑ j, w j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [heq, hw, mul_zero]

/-- The zero kernel `0 : X → X → ℂ` is complex conditionally negative definite. -/
theorem isComplexConditionallyNegDef_zero : IsComplexConditionallyNegDef (0 : X → X → ℂ) :=
  (isComplexConditionallyNegDef_const_real (X := X) 0).congr fun _ _ ↦ Complex.ofReal_zero

/-- For any positive-semidefinite complex kernel `P : X → X → ℂ` and `c : ℝ`, the shifted kernel
`(x, y) ↦ (c : ℂ) - P x y` is complex conditionally negative definite. -/
theorem isComplexConditionallyNegDef_const_sub_of_posSemidef {P : X → X → ℂ}
    (hP : Matrix.PosSemidef P) (c : ℝ) :
    IsComplexConditionallyNegDef (fun x y : X ↦ (c : ℂ) - P x y) := by
  obtain ⟨hsymm, hpos⟩ := posSemidef_complex_iff_fin.mp hP
  have hneg : IsComplexConditionallyNegDef (fun x y : X ↦ -P x y) := by
    refine ⟨fun x y ↦ by dsimp only; rw [star_neg, hsymm x y], fun n x w _ ↦ ?_⟩
    have heq : (∑ i, ∑ j, star (w i) * -P (x i) (x j) * w j) =
        -∑ i, ∑ j, star (w i) * P (x i) (x j) * w j := by
      simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [heq]; exact neg_nonpos.mpr (hpos n x w)
  exact ((isComplexConditionallyNegDef_const_real c).add hneg).congr fun _ _ ↦
    (sub_eq_add_neg _ _).symm

/-- A real-valued kernel `K : X → X → ℝ`, viewed as a complex kernel via coercion, is complex
Hermitian conditionally negative definite if and only if `K` is conditionally negative definite. -/
theorem isComplexConditionallyNegDef_ofReal_iff {K : X → X → ℝ} :
    IsComplexConditionallyNegDef (fun x y ↦ (K x y : ℂ)) ↔ IsConditionallyNegDef K := by
  rw [isComplexConditionallyNegDef_iff, isConditionallyNegDef_iff]
  refine ⟨fun ⟨hsymm, hnonpos⟩ ↦ ⟨fun x y ↦ ?_, fun n x c hc ↦ ?_⟩,
    fun ⟨hsymm, hnonpos⟩ ↦ ⟨fun x y ↦ ?_, fun n x c hc ↦ ?_⟩⟩
  · simpa only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_inj] using hsymm x y
  · have hcC : ∑ i : Fin n, (c i : ℂ) = 0 := by rw [← Complex.ofReal_sum, hc, Complex.ofReal_zero]
    have hle := (complex_nonpos_iff.mp (hnonpos n x (fun i ↦ (c i : ℂ)) hcC)).1
    have hre : (∑ i, ∑ j, star (c i : ℂ) * (K (x i) (x j) : ℂ) * (c j : ℂ)).re =
        ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
      simp only [Complex.re_sum, RCLike.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rwa [hre] at hle
  · simp only [RCLike.star_def, Complex.conj_ofReal, hsymm x y]
  · let a : Fin n → ℝ := fun i ↦ (c i).re
    let b : Fin n → ℝ := fun i ↦ (c i).im
    have ha : ∑ i, a i = 0 := by
      simpa only [a, ← Complex.re_sum, Complex.zero_re] using congrArg Complex.re hc
    have hb : ∑ i, b i = 0 := by
      simpa only [b, ← Complex.im_sum, Complex.zero_im] using congrArg Complex.im hc
    refine complex_nonpos_iff.mpr ⟨?_, ?_⟩
    · have hre : (∑ i, ∑ j, star (c i) * (K (x i) (x j) : ℂ) * c j).re =
          (∑ i, ∑ j, a i * a j * K (x i) (x j)) + ∑ i, ∑ j, b i * b j * K (x i) (x j) := by
        rw [Complex.re_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.re_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, a, b]; ring
      rw [hre]; exact add_nonpos (hnonpos n x a ha) (hnonpos n x b hb)
    · have hcross : (∑ i, ∑ j, a i * b j * K (x i) (x j)) =
          ∑ i, ∑ j, b i * a j * K (x i) (x j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [hsymm (x i) (x j)]; ring
      have him : (∑ i, ∑ j, star (c i) * (K (x i) (x j) : ℂ) * c j).im =
          (∑ i, ∑ j, a i * b j * K (x i) (x j)) - ∑ i, ∑ j, b i * a j * K (x i) (x j) := by
        rw [Complex.im_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.im_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, a, b]; ring
      rw [him, hcross, sub_self]
end ComplexConditionallyNegDef

/-! ### Complex Schoenberg exponential theorem -/

section ComplexSchoenberg
variable {X : Type*}

private lemma posSemidef_gromov_of_isComplexConditionallyNegDef {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) (x₀ : X) :
    Matrix.PosSemidef (fun x y : X ↦ -(1 / 2 : ℂ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)) := by
  rw [posSemidef_complex_iff_fin]
  refine ⟨fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · simp only [star_mul', star_add, star_sub, star_neg, star_div₀, star_one, star_ofNat,
      hK.symm x y, hK.symm x x₀, hK.symm x₀ y, hK.symm x₀ x₀]; ring
  · let S : ℂ := ∑ i, c i
    let x' : Fin (n + 1) → X := Fin.cons x₀ x
    let c' : Fin (n + 1) → ℂ := Fin.cons (-S) c
    have hc' : ∑ p : Fin (n + 1), c' p = 0 := by
      simp only [Fin.sum_univ_succ, c', Fin.cons_zero, Fin.cons_succ, S, neg_add_cancel]
    have hnonpos := hK.fin_sum_nonpos x' hc'
    have hS_star : ∑ i, star (c i) = star S := (star_sum Finset.univ c).symm
    have hlhs : (∑ p, ∑ q, star (c' p) * K (x' p) (x' q) * c' q) =
        star S * K x₀ x₀ * S - star S * (∑ j, K x₀ (x j) * c j) -
          (∑ i, star (c i) * K (x i) x₀) * S +
          ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j := by
      simp only [Fin.sum_univ_succ, x', c', Fin.cons_zero, Fin.cons_succ, star_neg,
        Finset.sum_add_distrib]
      have h1 : (∑ j, -star S * K x₀ (x j) * c j) = -star S * ∑ j, K x₀ (x j) * c j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ i, star (c i) * K (x i) x₀ * -S) = -(∑ i, star (c i) * K (x i) x₀) * S := by
        rw [neg_mul, Finset.sum_mul]; simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [h1, h2]; ring
    have hrhs : (∑ i, ∑ j, star (c i) *
          (-(1 / 2 : ℂ) * (K (x i) (x j) - K (x i) x₀ - K x₀ (x j) + K x₀ x₀)) * c j) =
        -(1 / 2 : ℂ) * (∑ p, ∑ q, star (c' p) * K (x' p) (x' q) * c' q) := by
      rw [hlhs]
      have hterm (i j : Fin n) : star (c i) *
            (-(1 / 2 : ℂ) * (K (x i) (x j) - K (x i) x₀ - K x₀ (x j) + K x₀ x₀)) * c j =
          -(1 / 2 : ℂ) * (star (c i) * K (x i) (x j) * c j - (star (c i) * K (x i) x₀) * c j -
            star (c i) * (K x₀ (x j) * c j) + (star (c i) * K x₀ x₀) * c j) := by ring
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_star]; dsimp only [S]; ring
    rw [hrhs]
    obtain ⟨hre, him⟩ := complex_nonpos_iff.mp hnonpos
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]; linarith
    · symm
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, him]; ring

/-- **Forward direction of the complex Schoenberg exponential theorem (`t ≥ 0`).** For every complex
Hermitian conditionally negative-definite kernel `K : X → X → ℂ` and `t ≥ 0`, the kernel
`(x, y) ↦ Complex.exp (-(t : ℂ) * K x y)` is positive semidefinite. -/
theorem IsComplexConditionallyNegDef.posSemidef_exp_of_nonneg {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y)) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let B : X → X → ℂ := fun x y ↦ -(1 / 2 : ℂ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)
    have hB : Matrix.PosSemidef (fun x y : X ↦ (2 * t : ℂ) * B x y) := by
      have hsmul := (posSemidef_gromov_of_isComplexConditionallyNegDef hK x₀).smul
        (mul_nonneg zero_le_two ht)
      have heq : (2 * t) • Matrix.of B = fun x y : X ↦ (2 * t : ℂ) * B x y := by
        ext x y; simp [Matrix.smul_apply, Complex.real_smul]
      exact heq ▸ hsmul
    let g : X → ℂ := fun x ↦ star (Complex.exp ((t / 2 : ℂ) * K x₀ x₀ - (t : ℂ) * K x x₀))
    have hhad := (Matrix.posSemidef_vecMulVec_star_self g).hadamard hB.complex_exp
    have heq : Matrix.vecMulVec (star g) g ⊙
          Matrix.of (fun x y : X ↦ Complex.exp ((2 * t : ℂ) * B x y)) =
        fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y) := by
      have ht_star : star (t : ℂ) = (t : ℂ) := by simp
      have hexp_star (w : ℂ) : star (Complex.exp w) = Complex.exp (star w) := by
        simpa only [RCLike.star_def] using (Complex.exp_conj w).symm
      ext x y; simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
        Pi.star_apply, g, star_star]
      have hgy : star (Complex.exp ((t / 2 : ℂ) * K x₀ x₀ - (t : ℂ) * K y x₀)) =
          Complex.exp ((t / 2 : ℂ) * K x₀ x₀ - (t : ℂ) * K x₀ y) := by
        rw [hexp_star]; congr 1
        rw [star_sub, star_mul', star_mul', star_div₀, star_ofNat, ht_star, hK.symm x₀ x₀,
          hK.symm y x₀]
      rw [hgy, ← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [B]; ring
    exact heq ▸ hhad
  · have : IsEmpty X := not_nonempty_iff.mp hX; exact posSemidef_of_isEmpty_complex _

/-- **Forward direction of the complex Schoenberg exponential theorem (`t > 0`).** -/
theorem IsComplexConditionallyNegDef.posSemidef_exp_of_pos {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y)) :=
  hK.posSemidef_exp_of_nonneg ht.le

/-- Single-scale specialization (`t = 1`) of the complex Schoenberg theorem: if `K : X → X → ℂ` is
complex Hermitian conditionally negative definite, then `(x, y) ↦ Complex.exp (-K x y)` is positive
semidefinite. -/
theorem IsComplexConditionallyNegDef.posSemidef_exp_neg {K : X → X → ℂ}
    (hK : IsComplexConditionallyNegDef K) :
    Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-K x y)) := by
  simpa only [Complex.ofReal_one, neg_one_mul] using hK.posSemidef_exp_of_nonneg zero_le_one

private lemma tendsto_cexp_slope_zero_right (z : ℂ) :
    Tendsto (fun t : ℝ ↦ (Complex.exp (-(t : ℂ) * z) - 1) / (t : ℂ)) (𝓝[>] 0) (𝓝 (-z)) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * z) (-z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (-z)) ((1 : ℂ) * (-z)) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (-z)
    rw [one_mul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp only; ring)
  let w₀ : ℂ := -((0 : ℝ) : ℂ) * z
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * z)) (-z) 0 := by
    have hcomp := (Complex.hasDerivAt_exp w₀).scomp (0 : ℝ) hlin
    have hw₀ : (-z) • Complex.exp w₀ = -z := by simp [w₀]
    rwa [hw₀] at hcomp
  refine hd.tendsto_slope_zero_right.congr fun t ↦ ?_
  simp only [zero_add, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- **Converse of the complex Schoenberg exponential theorem.** If
`(x, y) ↦ Complex.exp (-(t : ℂ) * K x y)` is positive semidefinite for every `t > 0`, then `K` is
complex Hermitian conditionally negative definite. -/
theorem isComplexConditionallyNegDef_of_posSemidef_exp {K : X → X → ℂ}
    (hexp : ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y))) :
    IsComplexConditionallyNegDef K := by
  have hsymm (x y : X) : star (K x y) = K y x := by
    have hev : (fun t : ℝ ↦ star ((Complex.exp (-(t : ℂ) * K x y) - 1) / (t : ℂ))) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ (Complex.exp (-(t : ℂ) * K y x) - 1) / (t : ℂ) := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht_symm := (posSemidef_complex_iff_fin.mp (hexp t (mem_Ioi.mp ht))).1 x y
      have ht_star : star (t : ℂ) = (t : ℂ) := by simp
      rw [star_div₀, star_sub, star_one, ht_star, ht_symm]
    have hlim₁ : Tendsto (fun t : ℝ ↦ star ((Complex.exp (-(t : ℂ) * K x y) - 1) / (t : ℂ)))
        (𝓝[>] 0) (𝓝 (-star (K x y))) := by
      rw [← star_neg]
      exact (continuous_star.tendsto (-K x y)).comp (tendsto_cexp_slope_zero_right (K x y))
    exact neg_inj.mp
      (tendsto_nhds_unique (hlim₁.congr' hev) (tendsto_cexp_slope_zero_right (K y x)))
  refine ⟨hsymm, fun n x c hc ↦ ?_⟩
  have hzero_sum : ∑ i, ∑ j, star (c i) * c j = 0 := by
    have hfac : (∑ i, ∑ j, star (c i) * c j) = star (∑ i, c i) * ∑ j, c j := by
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfac, hc, mul_zero]
  let Q : ℝ → ℂ := fun t ↦ ∑ i, ∑ j,
    star (c i) * ((Complex.exp (-(t : ℂ) * K (x i) (x j)) - 1) / (t : ℂ)) * c j
  have hQ_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (Q t).re ∧ 0 = (Q t).im := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hpsd := (posSemidef_complex_iff_fin.mp (hexp t ht_pos)).2 n x c
    have heq : Q t = ((t⁻¹ : ℝ) : ℂ) *
        ∑ i, ∑ j, star (c i) * Complex.exp (-(t : ℂ) * K (x i) (x j)) * c j := by
      dsimp only [Q]
      have hsub : (∑ i, ∑ j, star (c i) *
            ((Complex.exp (-(t : ℂ) * K (x i) (x j)) - 1) / (t : ℂ)) * c j) =
          ((t⁻¹ : ℝ) : ℂ) * ((∑ i, ∑ j, star (c i) * Complex.exp (-(t : ℂ) * K (x i) (x j)) * c j) -
            ∑ i, ∑ j, star (c i) * c j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.ofReal_inv, div_eq_mul_inv]; ring
      rw [hsub, hzero_sum, sub_zero]
    rw [heq]; obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hpsd
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hre
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← him]; ring
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 (∑ i, ∑ j, star (c i) * (-K (x i) (x j)) * c j)) :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((tendsto_const_nhds.mul (tendsto_cexp_slope_zero_right (K (x i) (x j)))).mul
        tendsto_const_nhds)
  have hlim_nonneg : 0 ≤ ∑ i, ∑ j, star (c i) * (-K (x i) (x j)) * c j :=
    Complex.nonneg_iff.mpr
      ⟨ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hQ_lim)
        (hQ_nonneg.mono fun _ h ↦ h.1),
       tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ)))
        ((Complex.continuous_im.tendsto _ |>.comp hQ_lim).congr'
          (hQ_nonneg.mono fun _ h ↦ h.2.symm))⟩
  have hneg : (∑ i, ∑ j, star (c i) * (-K (x i) (x j)) * c j) =
      -∑ i, ∑ j, star (c i) * K (x i) (x j) * c j := by
    simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
  rwa [hneg, neg_nonneg] at hlim_nonneg

/-- **Complex Schoenberg exponential theorem (`List.TFAE`).** For any kernel `K : X → X → ℂ`,
complex conditional negative definiteness is equivalent to positive semidefiniteness of
`(x, y) ↦ Complex.exp (-(t : ℂ) * K x y)` for all `t > 0`, and to positive semidefiniteness for all
`t ≥ 0`. -/
theorem schoenberg_complex_exp_kernel_tfae (K : X → X → ℂ) :
    [IsComplexConditionallyNegDef K,
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y)),
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y))].TFAE := by
  tfae_have 1 → 3 := fun hK _ ht ↦ hK.posSemidef_exp_of_nonneg ht
  tfae_have 3 → 2 := fun h t ht ↦ h t ht.le
  tfae_have 2 → 1 := isComplexConditionallyNegDef_of_posSemidef_exp
  tfae_finish

/-- **Complex Schoenberg exponential theorem (`t > 0`).** -/
theorem isComplexConditionallyNegDef_iff_posSemidef_exp_pos {K : X → X → ℂ} :
    IsComplexConditionallyNegDef K ↔
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y)) :=
  (schoenberg_complex_exp_kernel_tfae K).out 1 2

/-- **Complex Schoenberg exponential theorem (`t ≥ 0`).** -/
theorem isComplexConditionallyNegDef_iff_posSemidef_exp_nonneg {K : X → X → ℂ} :
    IsComplexConditionallyNegDef K ↔
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ Complex.exp (-(t : ℂ) * K x y)) :=
  (schoenberg_complex_exp_kernel_tfae K).out 1 3
end ComplexSchoenberg

/-! ### Single-scale ($t = 1$) converse sharpness counterexample -/

section SingleScaleSharpness
/-- Profile function on `ZMod 4` taking values `(0, 1, 3, 1)` at `(0, 1, 2, 3)`. -/
def schoenbergModFourFun (a : ZMod 4) : ℝ :=
  if a = 0 then 0 else if a = 2 then 3 else 1

/-- Definitional unfolding of `PaperLib.HaagerupProperty.schoenbergModFourFun`. -/
theorem schoenbergModFourFun_def (a : ZMod 4) :
    schoenbergModFourFun a = if a = 0 then 0 else if a = 2 then 3 else 1 := by rfl

@[simp] theorem schoenbergModFourFun_zero : schoenbergModFourFun 0 = 0 := by rfl

@[simp] theorem schoenbergModFourFun_one : schoenbergModFourFun 1 = 1 := by
  rw [schoenbergModFourFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]

@[simp] theorem schoenbergModFourFun_two : schoenbergModFourFun 2 = 3 := by
  rw [schoenbergModFourFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp] theorem schoenbergModFourFun_three : schoenbergModFourFun 3 = 1 := by
  rw [schoenbergModFourFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]

/-- `schoenbergModFourFun` is invariant under negation on `ZMod 4`. -/
@[simp] theorem schoenbergModFourFun_neg (a : ZMod 4) :
    schoenbergModFourFun (-a) = schoenbergModFourFun a := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases ha with rfl | rfl | rfl | rfl
  · rw [neg_zero]
  · rw [show -(1 : ZMod 4) = 3 by decide, schoenbergModFourFun_three, schoenbergModFourFun_one]
  · rw [show -(2 : ZMod 4) = 2 by decide]
  · rw [show -(3 : ZMod 4) = 1 by decide, schoenbergModFourFun_one, schoenbergModFourFun_three]

/-- `schoenbergModFourFun` is nonnegative at every residue class mod `4`. -/
theorem schoenbergModFourFun_nonneg (a : ZMod 4) : 0 ≤ schoenbergModFourFun a := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases ha with rfl | rfl | rfl | rfl <;>
    norm_num [schoenbergModFourFun_zero, schoenbergModFourFun_one, schoenbergModFourFun_two,
      schoenbergModFourFun_three]

/-- Left-invariant kernel on `Multiplicative ℤ` obtained by pulling back `schoenbergModFourFun`
along `(g, h) ↦ (Multiplicative.toAdd (h⁻¹ * g) : ZMod 4)`. Its single-scale exponential
`exp (-K)` is positive semidefinite even though `K` is not conditionally negative definite. -/
def schoenbergIntKernel (g h : Multiplicative ℤ) : ℝ :=
  schoenbergModFourFun ((Multiplicative.toAdd (h⁻¹ * g) : ℤ) : ZMod 4)

/-- Definitional unfolding of `PaperLib.HaagerupProperty.schoenbergIntKernel`. -/
theorem schoenbergIntKernel_def (g h : Multiplicative ℤ) :
    schoenbergIntKernel g h =
      schoenbergModFourFun ((Multiplicative.toAdd (h⁻¹ * g) : ℤ) : ZMod 4) := by rfl

/-- Symmetry of `PaperLib.HaagerupProperty.schoenbergIntKernel`. -/
theorem schoenbergIntKernel_symm (g h : Multiplicative ℤ) :
    schoenbergIntKernel g h = schoenbergIntKernel h g := by
  have hinv : h⁻¹ * g = (g⁻¹ * h)⁻¹ := by group
  rw [schoenbergIntKernel_def, schoenbergIntKernel_def, hinv, toAdd_inv, Int.cast_neg,
    schoenbergModFourFun_neg]

/-- Nonnegativity of `PaperLib.HaagerupProperty.schoenbergIntKernel`. -/
theorem schoenbergIntKernel_nonneg (g h : Multiplicative ℤ) : 0 ≤ schoenbergIntKernel g h :=
  schoenbergModFourFun_nonneg _

/-- `PaperLib.HaagerupProperty.schoenbergIntKernel` vanishes on the diagonal. -/
@[simp, grind =]
theorem schoenbergIntKernel_self (g : Multiplicative ℤ) : schoenbergIntKernel g g = 0 := by
  simp [schoenbergIntKernel_def]

/-- Left-translation invariance of `PaperLib.HaagerupProperty.schoenbergIntKernel` on
`Multiplicative ℤ`. -/
@[simp]
theorem schoenbergIntKernel_mul_left (k g h : Multiplicative ℤ) :
    schoenbergIntKernel (k * g) (k * h) = schoenbergIntKernel g h := by
  have hmul : (k * h)⁻¹ * (k * g) = h⁻¹ * g := by group
  rw [schoenbergIntKernel_def, schoenbergIntKernel_def, hmul]

private lemma sum_zmod_four (f : ZMod 4 → ℝ) :
    ∑ a : ZMod 4, f a = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma posSemidef_real_exp_neg_schoenbergModFourFun :
    (Matrix.of fun a b : ZMod 4 ↦ Real.exp (-schoenbergModFourFun (a - b))).PosSemidef := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have he1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hmul : (3 / 2 : ℝ) * (3 / 2) ≤ Real.exp (1 / 2) * Real.exp (1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (by positivity)
    rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; exact hmul
  have hem1 : Real.exp (-1) ≤ 4 / 9 := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 4) he1
    norm_num at hinv; exact hinv
  have hem3 : Real.exp (-3) ≤ 64 / 729 := by
    have heq : Real.exp (-3) = Real.exp (-1) ^ 3 := by
      have h3 : (-3 : ℝ) = -1 * (3 : ℕ) := by norm_num
      rw [h3, mul_comm, Real.exp_natCast_mul]
    rw [heq]
    have hpow : Real.exp (-1) ^ 3 ≤ (4 / 9 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hem1 3
    norm_num at hpow ⊢; exact hpow
  have hcoef : 0 ≤ 1 - 2 * Real.exp (-1) - Real.exp (-3) := by linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← neg_sub b a, schoenbergModFourFun_neg]
  · have hexpand : star z ⬝ᵥ (Matrix.of fun a b : ZMod 4 ↦
          Real.exp (-schoenbergModFourFun (a - b))) *ᵥ z =
        (1 - 2 * Real.exp (-1) - Real.exp (-3)) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) +
          Real.exp (-1) * ((z 0 + z 1) ^ 2 + (z 1 + z 2) ^ 2 + (z 2 + z 3) ^ 2 + (z 3 + z 0) ^ 2) +
          Real.exp (-3) * ((z 0 + z 2) ^ 2 + (z 1 + z 3) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        sum_zmod_four, sub_self, show (0 : ZMod 4) - 1 = 3 by decide,
        show (0 : ZMod 4) - 2 = 2 by decide, show (0 : ZMod 4) - 3 = 1 by decide,
        show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 2 = 3 by decide,
        show (1 : ZMod 4) - 3 = 2 by decide, show (2 : ZMod 4) - 0 = 2 by decide,
        show (2 : ZMod 4) - 1 = 1 by decide, show (2 : ZMod 4) - 3 = 3 by decide,
        show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
        show (3 : ZMod 4) - 2 = 1 by decide, schoenbergModFourFun_zero, schoenbergModFourFun_one,
        schoenbergModFourFun_two, schoenbergModFourFun_three, neg_zero, Real.exp_zero]
      ring
    rw [hexpand]; positivity

/-- Real-matrix positive semidefiniteness of the single-scale ($t = 1$) exponential
`(g, h) ↦ Real.exp (-schoenbergIntKernel g h)`. -/
theorem posSemidef_real_exp_neg_schoenbergIntKernel :
    (Matrix.of fun g h : Multiplicative ℤ ↦ Real.exp (-schoenbergIntKernel g h)).PosSemidef := by
  let f : Multiplicative ℤ → ZMod 4 := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ZMod 4)
  convert posSemidef_real_exp_neg_schoenbergModFourFun.submatrix f using 1
  ext g h
  simp only [Matrix.of_apply, Matrix.submatrix_apply, schoenbergIntKernel_def, f, toAdd_mul,
    toAdd_inv, Int.cast_add, Int.cast_neg]
  rw [sub_eq_add_neg, add_comm]

/-- Complex-matrix positive semidefiniteness of the single-scale ($t = 1$) real exponential
`(g, h) ↦ (Real.exp (-schoenbergIntKernel g h) : ℂ)`. -/
theorem posSemidef_exp_neg_schoenbergIntKernel :
    (Matrix.of fun g h : Multiplicative ℤ ↦
      (Real.exp (-schoenbergIntKernel g h) : ℂ)).PosSemidef :=
  Matrix.posSemidef_ofReal_iff.mpr posSemidef_real_exp_neg_schoenbergIntKernel

/-- Complex-matrix positive semidefiniteness of the single-scale ($t = 1$) complex exponential
`(g, h) ↦ Complex.exp (-(schoenbergIntKernel g h : ℂ))`. -/
theorem posSemidef_cexp_neg_schoenbergIntKernel :
    (Matrix.of fun g h : Multiplicative ℤ ↦
      Complex.exp (-(schoenbergIntKernel g h : ℂ))).PosSemidef := by
  convert posSemidef_exp_neg_schoenbergIntKernel using 1
  ext g h; simp only [Matrix.of_apply, Complex.ofReal_exp, Complex.ofReal_neg]

/-- **Sharpness of all-scale quantification in Schoenberg's converse (real form).** Although
`(g, h) ↦ Real.exp (-schoenbergIntKernel g h)` is positive semidefinite at `t = 1`, the kernel
`schoenbergIntKernel` is not conditionally negative definite: for `x = (0, 1, 2, 3)` and
`c = (1, -1, 1, -1)`, the zero-sum quadratic form equals `4 > 0`. -/
theorem not_isConditionallyNegDef_schoenbergIntKernel :
    ¬ IsConditionallyNegDef schoenbergIntKernel := by
  intro hK
  let x : Fin 4 → Multiplicative ℤ := fun i ↦ Multiplicative.ofAdd (i : ℤ)
  let c : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hc : ∑ i : Fin 4, c i = 0 := by simp [Fin.sum_univ_four, c]
  have hle := hK.fin_sum_nonpos x hc
  have hval : (∑ i : Fin 4, ∑ j : Fin 4, c i * c j * schoenbergIntKernel (x i) (x j)) = 4 := by
    simp only [Fin.sum_univ_four, c, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, schoenbergIntKernel_def, ← ofAdd_neg,
      ← ofAdd_add, toAdd_ofAdd]
    norm_num [show ((-1 : ℤ) : ZMod 4) = 3 by decide, show ((-2 : ℤ) : ZMod 4) = 2 by decide,
      show ((-3 : ℤ) : ZMod 4) = 1 by decide]
  linarith

/-- **Sharpness of all-scale quantification in Schoenberg's converse (complex form).** The
coerced kernel `(g, h) ↦ (schoenbergIntKernel g h : ℂ)` has positive-semidefinite single-scale
exponential `exp (-K)` at `t = 1` yet fails
`PaperLib.HaagerupProperty.IsComplexConditionallyNegDef`. -/
theorem not_isComplexConditionallyNegDef_schoenbergIntKernel :
    ¬ IsComplexConditionallyNegDef (fun g h ↦ (schoenbergIntKernel g h : ℂ)) :=
  mt isComplexConditionallyNegDef_ofReal_iff.mp not_isConditionallyNegDef_schoenbergIntKernel
end SingleScaleSharpness

/-! ### Kolmogorov–Delorme–Guichardet real Hilbert squared-distance realization -/

section KolmogorovDelorme
universe v

private lemma posSemidef_gromov_real {X : Type v} {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (x₀ : X) :
    Matrix.PosSemidef (fun x y : X ↦ -(1 / 2 : ℝ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)) := by
  refine (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mp ?_
  have heq : (fun x y : X ↦ (((-(1 / 2 : ℝ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)) : ℝ) : ℂ)) =
      fun x y : X ↦ -(1 / 2 : ℂ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀) := by
    ext x y; push_cast; ring
  exact heq.symm ▸ posSemidef_gromov_of_isComplexConditionallyNegDef
    (isComplexConditionallyNegDef_ofReal_iff.mpr hK) x₀

/-- **Pointed Kolmogorov–Delorme–Guichardet Hilbert realization.** Every real conditionally
negative-definite kernel `K : X → X → ℝ` with vanishing diagonal (`∀ x, K x x = 0`) and chosen
basepoint `x₀ : X` is realized as `K x y = ‖R x - R y‖ ^ 2` for a map `R : X → H` into a real
Hilbert space `H` in the same universe satisfying `R x₀ = 0`. -/
theorem exists_hilbert_norm_sub_sq_pointed {X : Type v} {K : X → X → ℝ} (x₀ : X)
    (hK : IsConditionallyNegDef K) (hdiag : ∀ x, K x x = 0) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (R : X → H), R x₀ = 0 ∧ ∀ x y, K x y = ‖R x - R y‖ ^ 2 := by
  let B : X → X → ℝ := fun x y ↦ -(1 / 2 : ℝ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)
  have hB : Matrix.PosSemidef B := posSemidef_gromov_real hK x₀
  refine ⟨hB.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hB.kolmogorovFeature, ?_, fun x y ↦ ?_⟩
  · have hnorm_sq : ‖hB.kolmogorovFeature x₀‖ ^ 2 = 0 := by
      rw [hB.norm_kolmogorovFeature_sq]; simp [B, hdiag x₀]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  · rw [hB.norm_kolmogorovFeature_sub_sq]
    simp only [RCLike.re_to_real, B, hdiag x, hdiag y, hdiag x₀]
    rw [hK.symm x₀ x, hK.symm y x₀]; ring

/-- **Kolmogorov–Delorme–Guichardet squared-distance characterization.** A real kernel
`K : X → X → ℝ` is conditionally negative definite with vanishing diagonal if and only if there
exist a real Hilbert space `H` (in the same universe as `X`) and a map `R : X → H` such that
`K x y = ‖R x - R y‖ ^ 2` for all `x, y : X`. -/
theorem exists_hilbert_norm_sub_sq_iff {X : Type v} {K : X → X → ℝ} :
    (IsConditionallyNegDef K ∧ ∀ x, K x x = 0) ↔
      ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (R : X → H), ∀ x y, K x y = ‖R x - R y‖ ^ 2 := by
  refine ⟨fun ⟨hK, hdiag⟩ ↦ ?_, fun ⟨H, _, _, _, R, hR⟩ ↦ ?_⟩
  · by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨H, inst₁, inst₂, inst₃, R, _, hR⟩ := exists_hilbert_norm_sub_sq_pointed x₀ hK hdiag
      exact ⟨H, inst₁, inst₂, inst₃, R, hR⟩
    · have : IsEmpty X := not_nonempty_iff.mp hX
      let h0 : Matrix.PosSemidef (fun _ _ : PUnit.{v + 1} ↦ (0 : ℝ)) :=
        posSemidef_const_of_nonneg le_rfl
      exact ⟨h0.KolmogorovSpace, inferInstance, inferInstance, inferInstance, isEmptyElim,
        fun x ↦ isEmptyElim x⟩
  · refine ⟨(isConditionallyNegDef_norm_sub_sq.comp R).congr fun x y ↦ (hR x y).symm, fun x ↦ ?_⟩
    rw [hR x x, sub_self, norm_zero, sq, mul_zero]
end KolmogorovDelorme

end PaperLib.HaagerupProperty

/-! ### Subgroup zero-extension of functions and positive-definite kernels -/

namespace PaperLib.Subgroup

section ZeroExtension
variable {G α : Type*} [Group G] [Zero α]

/-- Zero-extension of a function `φ : H → α` on a subgroup `H : Subgroup G` to the ambient group
`G`, equal to `φ ⟨g, hg⟩` when `hg : g ∈ H` and `0` when `g ∉ H`. -/
noncomputable def extendZero (H : Subgroup G) (φ : H → α) (g : G) : α := by
  classical exact if hg : g ∈ H then φ ⟨g, hg⟩ else 0

/-- Piecewise characterization of `PaperLib.Subgroup.extendZero`. -/
theorem extendZero_def (H : Subgroup G) (φ : H → α) (g : G) [Decidable (g ∈ H)] :
    extendZero H φ g = if hg : g ∈ H then φ ⟨g, hg⟩ else 0 := by
  unfold extendZero; split_ifs <;> rfl

/-- Evaluating `PaperLib.Subgroup.extendZero H φ` at the coercion of `x : H` recovers `φ x`. -/
@[simp, grind =]
theorem extendZero_coe (H : Subgroup G) (φ : H → α) (x : H) :
    extendZero H φ (x : G) = φ x := by
  unfold extendZero; simp only [x.property, ↓reduceDIte]

/-- Evaluating `PaperLib.Subgroup.extendZero H φ` at `g : G` with `hg : g ∈ H` yields
`φ ⟨g, hg⟩`. -/
theorem extendZero_of_mem (H : Subgroup G) (φ : H → α) {g : G} (hg : g ∈ H) :
    extendZero H φ g = φ ⟨g, hg⟩ := extendZero_coe H φ ⟨g, hg⟩

/-- Evaluating `PaperLib.Subgroup.extendZero H φ` outside `H` yields `0`. -/
@[simp, grind =]
theorem extendZero_of_notMem (H : Subgroup G) (φ : H → α) {g : G} (hg : g ∉ H) :
    extendZero H φ g = 0 := by
  unfold extendZero; simp only [hg, ↓reduceDIte]

/-- Evaluating `PaperLib.Subgroup.extendZero H φ` at `1 : G` yields `φ 1`. -/
@[simp]
theorem extendZero_one (H : Subgroup G) (φ : H → α) : extendZero H φ 1 = φ 1 :=
  extendZero_coe H φ 1

/-- Zero-extension from a subgroup `H ≤ G` preserves convergence to `0` along the cofinite
filter. -/
theorem tendsto_extendZero_cofinite [TopologicalSpace α] (H : Subgroup G) {φ : H → α}
    (hφ : Tendsto φ cofinite (𝓝 0)) : Tendsto (extendZero H φ) cofinite (𝓝 0) := by
  refine tendsto_def.mpr fun U hU ↦ mem_cofinite.mpr ?_
  have h0 : (0 : α) ∈ U := mem_of_mem_nhds hU
  refine ((eventually_cofinite.mp (hφ hU)).image Subtype.val).subset fun g hg ↦ ?_
  simp only [mem_compl_iff, mem_preimage] at hg
  by_cases hmem : g ∈ H
  · refine ⟨⟨g, hmem⟩, ?_, rfl⟩
    simpa only [Set.mem_ofPred_eq, extendZero_of_mem H φ hmem] using hg
  · exact False.elim (hg (by rwa [extendZero_of_notMem H φ hmem]))
end ZeroExtension

/-- **Positive-definite zero-extension from a subgroup.** If `φ : H → ℂ` is positive definite on a
subgroup `H ≤ G` (meaning `(x, y) ↦ φ (x⁻¹ * y)` is positive semidefinite on `H`), then its
zero-extension `PaperLib.Subgroup.extendZero H φ : G → ℂ` is positive definite on `G`:
partitioning any finite family in `G` into left `H`-cosets decomposes the ambient Toeplitz kernel
into a block-diagonal direct sum of submatrices of the `H`-kernel. -/
theorem posSemidef_extendZero {G : Type*} [Group G] (H : Subgroup G) {φ : H → ℂ}
    (hφ : (Matrix.of fun x y : H ↦ φ (x⁻¹ * y)).PosSemidef) :
    (Matrix.of fun g k : G ↦ extendZero H φ (g⁻¹ * k)).PosSemidef := by
  have hφ' : Matrix.PosSemidef (fun x y : H ↦ φ (x⁻¹ * y)) := hφ
  obtain ⟨hsymm, hpos⟩ := TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hφ'
  change Matrix.PosSemidef (fun g k : G ↦ extendZero H φ (g⁻¹ * k))
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
    ⟨fun g k ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · by_cases hgk : g⁻¹ * k ∈ H
    · have hkg : k⁻¹ * g ∈ H := by convert H.inv_mem hgk using 1; group
      let y : H := ⟨g⁻¹ * k, hgk⟩
      have hy : (y⁻¹ * 1 : H) = ⟨k⁻¹ * g, hkg⟩ := by
        ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv, OneMemClass.coe_one, y]; group
      rw [extendZero_of_mem H φ hgk, extendZero_of_mem H φ hkg]
      simpa only [inv_one, one_mul, mul_one, hy] using hsymm 1 y
    · have hkg : k⁻¹ * g ∉ H := fun h ↦ hgk (by convert H.inv_mem h using 1; group)
      rw [extendZero_of_notMem H φ hgk, extendZero_of_notMem H φ hkg, star_zero]
  · classical
    let π : G → G ⧸ H := QuotientGroup.mk
    let Q : Finset (G ⧸ H) := Finset.univ.image fun i : ι ↦ π (v i)
    have hrow (i : ι) : (∑ j : ι, star (c i) * extendZero H φ ((v i)⁻¹ * v j) * c j) =
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π (v j) = π (v i)),
          star (c i) * extendZero H φ ((v i)⁻¹ * v j) * c j := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hnotMem : (v i)⁻¹ * v j ∉ H := fun hmem ↦
        hj (QuotientGroup.eq.mpr (by convert H.inv_mem hmem using 1; group))
      rw [extendZero_of_notMem H φ hnotMem, mul_zero, zero_mul]
    simp_rw [hrow]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun i : ι ↦ π (v i)) (t := Q) (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_nonneg fun q _ ↦ ?_
    let Fq : Finset ι := Finset.univ.filter fun i : ι ↦ π (v i) = q
    have hcongr : (∑ i ∈ Fq, ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π (v j) = π (v i)),
          star (c i) * extendZero H φ ((v i)⁻¹ * v j) * c j) =
        ∑ i ∈ Fq, ∑ j ∈ Fq, star (c i) * extendZero H φ ((v i)⁻¹ * v j) * c j :=
      Finset.sum_congr rfl fun i hi ↦
        Finset.sum_congr (by ext j; simp [Fq, (Finset.mem_filter.mp hi).2]) fun _ _ ↦ rfl
    rw [hcongr]
    by_cases hFq : Fq.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hFq
      have hi₀q : π (v i₀) = q := (Finset.mem_filter.mp hi₀).2
      have hmemH (i : Fq) : (v i₀)⁻¹ * v i.val ∈ H :=
        QuotientGroup.eq.mp (hi₀q.trans (Finset.mem_filter.mp i.property).2.symm)
      let w : Fq → H := fun i ↦ ⟨(v i₀)⁻¹ * v i.val, hmemH i⟩
      have hw_mul (i j : Fq) :
          extendZero H φ ((v i.val)⁻¹ * v j.val) = φ ((w i)⁻¹ * w j) := by
        have hval : (((w i)⁻¹ * w j : H) : G) = (v i.val)⁻¹ * v j.val := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, w]; group
        rw [← hval, extendZero_coe]
      have hattach : (∑ i ∈ Fq, ∑ j ∈ Fq, star (c i) * extendZero H φ ((v i)⁻¹ * v j) * c j) =
          ∑ i : Fq, ∑ j : Fq, star (c i.val) * φ ((w i)⁻¹ * w j) * c j.val := by
        rw [← Finset.sum_coe_sort Fq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort Fq]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_mul i j]
      rw [hattach]; exact hpos w (fun i : Fq ↦ c i.val)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFq, Finset.sum_empty]

end PaperLib.Subgroup

/-! ### Local-to-global permanence and finite direct products for the Haagerup property -/

namespace PaperLib.HaagerupProperty

section Permanence
/-- **Local-to-global characterization of the Haagerup property.** A discrete group `G` has the
Haagerup property if and only if every finitely generated subgroup `K ≤ G` has the Haagerup
property. -/
theorem hasHaagerupProperty_iff_forall_fg_subgroup {G : Type*} [Group G] :
    HasHaagerupProperty G ↔ ∀ K : Subgroup G, K.FG → HasHaagerupProperty K := by
  refine ⟨fun hG K _ ↦ hG.subgroup K, fun hfg ↦ hasHaagerupProperty_iff.mpr fun F ε hε ↦ ?_⟩
  classical
  let K : Subgroup G := Subgroup.closure (F : Set G)
  have hK_fg : K.FG := (Subgroup.fg_iff K).mpr ⟨F, rfl, F.finite_toSet⟩
  obtain ⟨φ, hpd, h1, hlim, hF'⟩ :=
    hasHaagerupProperty_iff.mp (hfg K hK_fg) (F.subtype (· ∈ K)) ε hε
  refine ⟨Subgroup.extendZero K φ, Subgroup.posSemidef_extendZero K hpd,
    by rw [Subgroup.extendZero_one, h1], Subgroup.tendsto_extendZero_cofinite K hlim,
    fun g hg ↦ ?_⟩
  have hgK : g ∈ K := Subgroup.subset_closure hg
  rw [Subgroup.extendZero_of_mem K φ hgK]; exact hF' ⟨g, hgK⟩ (Finset.mem_subtype.mpr hg)

private lemma exists_one_le_norm_bound_of_tendsto_cofinite {X : Type*} {φ : X → ℂ}
    (hφ : Tendsto φ cofinite (𝓝 0)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : X, ‖φ x‖ ≤ M := by
  classical
  have hfin : {x : X | φ x ∉ Metric.ball (0 : ℂ) 1}.Finite :=
    eventually_cofinite.mp (hφ (Metric.ball_mem_nhds 0 one_pos))
  refine ⟨1 + ∑ x ∈ hfin.toFinset, ‖φ x‖,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun x ↦ ?_⟩
  by_cases hx : x ∈ hfin.toFinset
  · linarith [Finset.single_le_sum (f := fun y ↦ ‖φ y‖) (fun _ _ ↦ norm_nonneg _) hx]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, Metric.mem_ball,
      dist_zero_right] at hx
    linarith [Finset.sum_nonneg (s := hfin.toFinset) fun y _ ↦ norm_nonneg (φ y)]

private lemma tendsto_mul_prod_cofinite {X₁ X₂ : Type*} {φ₁ : X₁ → ℂ} {φ₂ : X₂ → ℂ}
    (h₁ : Tendsto φ₁ cofinite (𝓝 0)) (h₂ : Tendsto φ₂ cofinite (𝓝 0)) :
    Tendsto (fun p : X₁ × X₂ ↦ φ₁ p.1 * φ₂ p.2) cofinite (𝓝 0) := by
  obtain ⟨M₁, hM₁_one, hM₁⟩ := exists_one_le_norm_bound_of_tendsto_cofinite h₁
  obtain ⟨M₂, hM₂_one, hM₂⟩ := exists_one_le_norm_bound_of_tendsto_cofinite h₂
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_one
  have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂_one
  rw [Metric.tendsto_nhds]; intro r hr; rw [eventually_cofinite]
  have hA₁ : {x₁ : X₁ | φ₁ x₁ ∉ Metric.ball (0 : ℂ) (r / M₂)}.Finite :=
    eventually_cofinite.mp (h₁ (Metric.ball_mem_nhds 0 (div_pos hr hM₂_pos)))
  have hA₂ : {x₂ : X₂ | φ₂ x₂ ∉ Metric.ball (0 : ℂ) (r / M₁)}.Finite :=
    eventually_cofinite.mp (h₂ (Metric.ball_mem_nhds 0 (div_pos hr hM₁_pos)))
  refine (hA₁.prod hA₂).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, not_lt, norm_mul] at hp ⊢
  refine ⟨?_, ?_⟩
  · by_contra hlt₁; replace hlt₁ := not_le.mp hlt₁
    have hmul : ‖φ₁ p.1‖ * ‖φ₂ p.2‖ < r := calc
      ‖φ₁ p.1‖ * ‖φ₂ p.2‖ ≤ ‖φ₁ p.1‖ * M₂ := mul_le_mul_of_nonneg_left (hM₂ p.2) (norm_nonneg _)
      _ < (r / M₂) * M₂ := mul_lt_mul_of_pos_right hlt₁ hM₂_pos
      _ = r := div_mul_cancel₀ r hM₂_pos.ne'
    linarith
  · by_contra hlt₂; replace hlt₂ := not_le.mp hlt₂
    have hmul : ‖φ₁ p.1‖ * ‖φ₂ p.2‖ < r := calc
      ‖φ₁ p.1‖ * ‖φ₂ p.2‖ ≤ M₁ * ‖φ₂ p.2‖ := mul_le_mul_of_nonneg_right (hM₁ p.1) (norm_nonneg _)
      _ < M₁ * (r / M₁) := mul_lt_mul_of_pos_left hlt₂ hM₁_pos
      _ = r := mul_div_cancel₀ r hM₁_pos.ne'
    linarith

/-- **Binary direct product permanence of the Haagerup property.** If `G₁` and `G₂` have the
Haagerup property, then `G₁ × G₂` has the Haagerup property. -/
theorem hasHaagerupProperty_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : HasHaagerupProperty G₁) (h₂ : HasHaagerupProperty G₂) :
    HasHaagerupProperty (G₁ × G₂) := by
  classical
  refine hasHaagerupProperty_iff.mpr fun F ε hε ↦ ?_
  let δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_eps : 3 * δ ≤ ε := by linarith [min_le_left (ε / 3) 1]
  obtain ⟨φ₁, hpd₁, h1₁, hlim₁, hF₁⟩ := hasHaagerupProperty_iff.mp h₁ (F.image Prod.fst) δ hδ_pos
  obtain ⟨φ₂, hpd₂, h1₂, hlim₂, hF₂⟩ := hasHaagerupProperty_iff.mp h₂ (F.image Prod.snd) δ hδ_pos
  refine ⟨fun p ↦ φ₁ p.1 * φ₂ p.2, ?_, by simp [h1₁, h1₂], tendsto_mul_prod_cofinite hlim₁ hlim₂,
    fun p hp ↦ ?_⟩
  · convert (hpd₁.submatrix Prod.fst).hadamard (hpd₂.submatrix Prod.snd) using 1
    ext p q; simp [Matrix.hadamard_apply]
  · have hp₁ : ‖φ₁ p.1 - 1‖ < δ := hF₁ p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hp₂ : ‖φ₂ p.2 - 1‖ < δ := hF₂ p.2 (Finset.mem_image_of_mem Prod.snd hp)
    have hnorm₁ : ‖φ₁ p.1‖ ≤ 2 := by
      have htri : ‖φ₁ p.1‖ ≤ ‖φ₁ p.1 - 1‖ + ‖(1 : ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (φ₁ p.1 - 1) (1 : ℂ)
      rw [norm_one] at htri; linarith
    have hsplit : φ₁ p.1 * φ₂ p.2 - 1 = φ₁ p.1 * (φ₂ p.2 - 1) + (φ₁ p.1 - 1) := by ring
    calc
      ‖φ₁ p.1 * φ₂ p.2 - 1‖ = ‖φ₁ p.1 * (φ₂ p.2 - 1) + (φ₁ p.1 - 1)‖ := by rw [hsplit]
      _ ≤ ‖φ₁ p.1 * (φ₂ p.2 - 1)‖ + ‖φ₁ p.1 - 1‖ := norm_add_le _ _
      _ = ‖φ₁ p.1‖ * ‖φ₂ p.2 - 1‖ + ‖φ₁ p.1 - 1‖ := by rw [norm_mul]
      _ ≤ 2 * δ + ‖φ₁ p.1 - 1‖ := by
        linarith [mul_le_mul hnorm₁ hp₂.le (norm_nonneg _) zero_le_two]
      _ < 2 * δ + δ := by linarith
      _ = 3 * δ := by ring
      _ ≤ ε := hδ_le_eps

private lemma hasHaagerupProperty_pi_fin :
    ∀ (n : ℕ) {G : Fin n → Type*} [∀ k, Group (G k)],
      (∀ k, HasHaagerupProperty (G k)) → HasHaagerupProperty (∀ k, G k)
  | 0, _, _, _ => hasHaagerupProperty_of_finite
  | n + 1, G, _, hG => by
      let f : (∀ k : Fin (n + 1), G k) →* G 0 × (∀ k : Fin n, G k.succ) :=
        { toFun := fun x ↦ (x 0, fun k ↦ x k.succ), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      have hf : Function.Injective f := fun x y hxy ↦ by
        ext i
        exact Fin.cases (congrArg Prod.fst hxy) (fun k ↦ congrFun (congrArg Prod.snd hxy) k) i
      exact (hasHaagerupProperty_prod (hG 0)
        (hasHaagerupProperty_pi_fin n fun k ↦ hG k.succ)).of_injective f hf

/-- **Finite indexed direct product permanence of the Haagerup property.** If `ι` is finite and
every factor `G i` (`i : ι`) has the Haagerup property, then `∀ i, G i` has the Haagerup
property. -/
theorem hasHaagerupProperty_pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, HasHaagerupProperty (G i)) : HasHaagerupProperty (∀ i, G i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : (∀ i : ι, G i) →* ∀ k : Fin n, G (e.symm k) :=
    { toFun := fun x k ↦ x (e.symm k), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun x y hxy ↦ by
    ext i; obtain ⟨k, rfl⟩ := e.symm.surjective i; exact congrFun hxy k
  exact (hasHaagerupProperty_pi_fin n fun k ↦ hG (e.symm k)).of_injective f hf
end Permanence

end PaperLib.HaagerupProperty
