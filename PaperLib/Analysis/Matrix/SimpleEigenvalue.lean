module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic

/-!
# Smooth Perturbation of Simple Eigenvalues and the Hellmann–Feynman Formula

This module develops local smooth perturbation theory for simple eigenvalues and eigenvectors of
smooth complex matrix curves, together with the Hellmann–Feynman first-order eigenvalue derivative
formula for normal matrices and a determinant-derivative criterion for simplicity of eigenvalues
along differentiable curves passing through a normal matrix.

The matrix norm used for differentiability and smoothness hypotheses is the `L^∞` operator norm
(`Matrix.Norms.Operator`), matching `TauCeti.Analysis.Calculus.FDeriv.Det.Basic`. Because all
norms on finite-dimensional spaces over `ℝ` and `ℂ` are equivalent, the resulting notions of
differentiability and smoothness are independent of the choice of matrix norm.

## Main declarations

- `Matrix.trace_adjugate_sub_eq_eval_derivative_charpoly`: Jacobi's adjugate-trace identity
  $\mathrm{tr}(\mathrm{adj}(z I - A)) = \chi_A'(z)$ for $A \in M_n(\mathbb{C})$ and
  $z \in \mathbb{C}$.
- `Matrix.exists_contDiffAt_isRoot_charpoly`: local smooth persistence and isolation in a metric
  ball for a simple characteristic root of a $C^\infty$ real-parameter curve of complex matrices.
- `Matrix.exists_contDiffAt_simple_eigenpair`: existence of a local $C^\infty$ simple eigenvalue
  branch together with a local $C^\infty$ unit eigenvector branch in `EuclideanSpace ℂ n`.
- `Matrix.hasDerivAt_eigenvalue_of_isStarNormal`,
  `Matrix.hasDerivAt_eigenvalue_deriv_of_isStarNormal`,
  `Matrix.deriv_eigenvalue_of_isStarNormal`: the Hellmann–Feynman formula
  $\mu'(t_0) = \langle v(t_0), A'(t_0) v(t_0) \rangle$ at a normal point $A(t_0)$ along any
  differentiable eigenpair branch normalized at $t_0$.
- `Matrix.inner_toEuclideanLin_eq_of_finrank_ker_eq_one`: independence of the Rayleigh quotient
  $\langle w, B w \rangle$ from the choice of unit vector in a one-dimensional eigenspace.
- `Matrix.isSimpleRoot_charpoly_of_deriv_det_sub_smul_ne_zero`,
  `Matrix.finrank_ker_eq_one_of_deriv_det_sub_smul_ne_zero`,
  `Matrix.inner_deriv_ne_zero_of_deriv_det_sub_smul_ne_zero`: when $A(t_0)$ is normal,
  $\det(A(t_0) - \mu_0 I) = 0$, and $\frac{d}{dt}|_{t_0} \det(A(t) - \mu_0 I) \neq 0$, then
  $\mu_0$ is a simple root of $\chi_{A(t_0)}$, the eigenspace $\ker(A(t_0) - \mu_0 I)$ is
  one-dimensional, and $\langle w, A'(t_0) w \rangle \neq 0$ for every unit eigenvector $w$.
- `Matrix.simpleEigenvalue_fin_two_witness`, `Matrix.repeatedEigenvalue_fin_two_counterexample`:
  concrete `2 × 2` complex matrix curves witnessing the criterion, the Hellmann–Feynman derivative,
  and the necessity of simplicity for a nonvanishing determinant derivative.

## References

- P. D. Lax, *Linear Algebra and Its Applications*, 2nd ed., Wiley-Interscience (2007), Ch. 9.
- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer (1976), Ch. II.
* Tianhong Zhao, *A finite dimensional trace formula*, arXiv:2505.14947 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Polynomial Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Operator

namespace Matrix

/-! ### Adjugate Trace and Derivative of the Characteristic Polynomial -/

section AdjugateTrace

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma diagonal_const_eq_smul_one (z : ℂ) :
    Matrix.diagonal (fun _ : n ↦ z) = z • (1 : Matrix n n ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma eval_charpoly_eq_det_smul_one_sub (A : Matrix n n ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix n n ℂ) - A).det := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, diagonal_const_eq_smul_one]

/-- Jacobi's adjugate-trace identity for the characteristic polynomial:
`((z • 1 - A).adjugate).trace = (Polynomial.derivative A.charpoly).eval z`. -/
theorem trace_adjugate_sub_eq_eval_derivative_charpoly (A : Matrix n n ℂ) (z : ℂ) :
    ((z • (1 : Matrix n n ℂ) - A).adjugate).trace =
      (Polynomial.derivative A.charpoly).eval z := by
  have hpoly : HasDerivAt (fun w : ℂ ↦ A.charpoly.eval w)
      ((Polynomial.derivative A.charpoly).eval z) z := A.charpoly.hasDerivAt z
  have haff : HasDerivAt (fun w : ℂ ↦ w • (1 : Matrix n n ℂ) - A) (1 : Matrix n n ℂ) z :=
    (((hasDerivAt_id z).smul_const (1 : Matrix n n ℂ)).congr_deriv
      (one_smul ℂ (1 : Matrix n n ℂ))).sub_const A
  have hdet : HasDerivAt (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A).det)
      ((z • (1 : Matrix n n ℂ) - A).adjugate).trace z := by
    have hcomp :=
      (Matrix.differentiable_det (z • (1 : Matrix n n ℂ) - A)).hasFDerivAt.comp_hasDerivAt z haff
    have hval : fderiv ℂ (Matrix.det : Matrix n n ℂ → ℂ) (z • (1 : Matrix n n ℂ) - A) 1 =
        ((z • (1 : Matrix n n ℂ) - A).adjugate).trace := by
      rw [Matrix.fderiv_det_apply_adjugate, Matrix.mul_one]
    exact hcomp.congr_deriv hval
  have hfun : (fun w : ℂ ↦ (w • (1 : Matrix n n ℂ) - A).det) = fun w : ℂ ↦ A.charpoly.eval w :=
    funext fun w ↦ (eval_charpoly_eq_det_smul_one_sub A w).symm
  exact (hfun ▸ hdet).unique hpoly

end AdjugateTrace

/-! ### Smooth Local Simple Eigenvalue and Unit Eigenvector Branches -/

section SmoothSimpleBranch

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma contDiffAt_charpoly_coeff {A : ℝ → Matrix n n ℂ} {t₀ : ℝ}
    (hA : ContDiffAt ℝ ∞ A t₀) (k : Fin (Fintype.card n)) :
    ContDiffAt ℝ ∞ (fun t ↦ (A t).charpoly.coeff (k : ℕ)) t₀ := by
  set m : ℕ := Fintype.card n - (k : ℕ)
  have hm : m ≤ Fintype.card n := Nat.sub_le _ _
  have hkm : Fintype.card n - m = (k : ℕ) := Nat.sub_sub_self k.isLt.le
  have hfun : (fun t ↦ (A t).charpoly.coeff (k : ℕ)) =
      fun t ↦ (-1 : ℂ) ^ m * ∑ s ∈ Finset.univ.powersetCard m,
        ((A t).submatrix (Subtype.val : s → n) Subtype.val).det := by
    funext t; simpa only [hkm] using Matrix.charpoly_coeff_eq_sum_minors (A t) m hm
  rw [hfun]
  refine contDiffAt_const.mul (ContDiffAt.sum fun s _ ↦ ?_)
  have hdet : ContDiff ℝ ∞ (Matrix.det : Matrix s s ℂ → ℂ) :=
    (Matrix.contDiff_det (n := s) (𝕜 := ℂ) (r := ∞)).restrict_scalars ℝ
  let subCLM : Matrix n n ℂ →L[ℝ] Matrix s s ℂ :=
    { toFun := fun M ↦ M.submatrix (Subtype.val : s → n) Subtype.val, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_matrix fun a b ↦ continuous_id.matrix_elem a.val b.val }
  exact hdet.contDiffAt.comp t₀ (subCLM.contDiff.contDiffAt.comp t₀ hA)

private lemma eval_sub_eval_eq_mul_sum (p : ℂ[X]) (z w : ℂ) :
    p.eval z - p.eval w = (z - w) * ∑ k ∈ Finset.range p.natDegree,
      p.coeff (k + 1) * ∑ j ∈ Finset.range (k + 1), z ^ j * w ^ (k - j) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', pow_zero, pow_zero, sub_self, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, ← mul_assoc, mul_comm (z - w), mul_assoc]; congr 1
  have hgeom := (geom_sum₂_mul z w (k + 1)).symm
  rwa [mul_comm, Nat.add_sub_cancel] at hgeom

private lemma eval_derivative_eq_sum_range (p : ℂ[X]) (z : ℂ) :
    (Polynomial.derivative p).eval z = ∑ k ∈ Finset.range p.natDegree,
      p.coeff (k + 1) * ∑ j ∈ Finset.range (k + 1), z ^ j * z ^ (k - j) := by
  have hdeg := Polynomial.natDegree_derivative_le p
  cases hd : p.natDegree with
  | zero =>
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hd |> Polynomial.eq_C_of_degree_le_zero]
    simp
  | succ m =>
    rw [Polynomial.eval_eq_sum_range' (n := m + 1) (by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative]
    have hpow : ∑ j ∈ Finset.range (k + 1), z ^ j * z ^ (k - j) = ((k + 1 : ℕ) : ℂ) * z ^ k := by
      have hterm : ∀ j ∈ Finset.range (k + 1), z ^ j * z ^ (k - j) = z ^ k := fun j hj ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hpow, Nat.cast_add, Nat.cast_one]; ring

private lemma continuousAt_sum_finset {X ι α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α} {x₀ : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Local smooth persistence and isolation of a simple eigenvalue.**
Given a $C^\infty$ matrix curve `A : ℝ → Matrix n n ℂ` and a simple root `μ₀` of
`(A t₀).charpoly`, there exists a local $C^\infty$ root curve `μ : ℝ → ℂ` through `(t₀, μ₀)` that
is the unique root of `(A t).charpoly` in some open ball `Metric.ball μ₀ r` for all `t` near
`t₀`. -/
theorem exists_contDiffAt_isRoot_charpoly {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ}
    (hA : ContDiffAt ℝ ∞ A t₀) (hroot : (A t₀).charpoly.IsRoot μ₀)
    (hsimple : (Polynomial.derivative (A t₀).charpoly).eval μ₀ ≠ 0) :
    ∃ μ : ℝ → ℂ, μ t₀ = μ₀ ∧ ContDiffAt ℝ ∞ μ t₀ ∧
      (∀ᶠ t in 𝓝 t₀, (A t).charpoly.IsRoot (μ t)) ∧
      ∃ r > 0, ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Metric.ball μ₀ r, (A t).charpoly.IsRoot z → z = μ t := by
  let c : ℝ → Fin (Fintype.card n) → ℂ := fun t k ↦ (A t).charpoly.coeff (k : ℕ)
  have hc_poly : ∀ t, TauCeti.Polynomial.monicOfCoeff (c t) = (A t).charpoly := fun t ↦
    TauCeti.Polynomial.monicOfCoeff_coeff (A t).charpoly_monic (A t).charpoly_natDegree_eq_dim
  obtain ⟨ψ, hψ₀, hψa, hψr⟩ := TauCeti.Polynomial.exists_analyticAt_isRoot_monicOfCoeff
    ((hc_poly t₀).symm ▸ hroot) ((hc_poly t₀).symm ▸ hsimple)
  have hc_smooth : ContDiffAt ℝ ∞ c t₀ := contDiffAt_pi.mpr fun k ↦ contDiffAt_charpoly_coeff hA k
  let μ : ℝ → ℂ := fun t ↦ ψ (c t)
  have hμ_smooth : ContDiffAt ℝ ∞ μ t₀ :=
    ((hψa.contDiffAt (n := ∞)).restrict_scalars ℝ).comp t₀ hc_smooth
  have hμ_root : ∀ᶠ t in 𝓝 t₀, (A t).charpoly.IsRoot (μ t) := by
    filter_upwards [hc_smooth.continuousAt.eventually hψr] with t ht
    simpa only [hc_poly t] using ht
  let Q : ℝ × ℂ → ℂ := fun p ↦ ∑ k ∈ Finset.range (Fintype.card n),
    (A p.1).charpoly.coeff (k + 1) * ∑ j ∈ Finset.range (k + 1), p.2 ^ j * (μ p.1) ^ (k - j)
  have hQ_eq : ∀ t z, (A t).charpoly.eval z - (A t).charpoly.eval (μ t) = (z - μ t) * Q (t, z) :=
    fun t z ↦ by simpa only [(A t).charpoly_natDegree_eq_dim] using
      eval_sub_eval_eq_mul_sum (A t).charpoly z (μ t)
  have hQ₀ : Q (t₀, μ₀) ≠ 0 := by
    have h := eval_derivative_eq_sum_range (A t₀).charpoly μ₀
    rw [(A t₀).charpoly_natDegree_eq_dim] at h
    exact (show Q (t₀, μ₀) = (Polynomial.derivative (A t₀).charpoly).eval μ₀ by
      simp only [Q, show μ t₀ = μ₀ from hψ₀, h]) ▸ hsimple
  have hQ_cont : ContinuousAt Q (t₀, μ₀) := by
    refine continuousAt_sum_finset (Finset.range (Fintype.card n)) fun k hk ↦ ?_
    have hk_lt : k < Fintype.card n := Finset.mem_range.mp hk
    have hcoeff_cont : ContinuousAt (fun p : ℝ × ℂ ↦ (A p.1).charpoly.coeff (k + 1)) (t₀, μ₀) := by
      by_cases htop : k + 1 = Fintype.card n
      · rw [show (fun p : ℝ × ℂ ↦ (A p.1).charpoly.coeff (k + 1)) = fun _ ↦ (1 : ℂ) from funext
          fun p ↦ by rw [htop, ← (A p.1).charpoly_natDegree_eq_dim]
                     exact (A p.1).charpoly_monic.leadingCoeff]
        exact continuousAt_const
      · exact ContinuousAt.comp_of_eq
          (contDiffAt_charpoly_coeff hA ⟨k + 1, by omega⟩).continuousAt continuousAt_fst rfl
    refine hcoeff_cont.mul (continuousAt_sum_finset (Finset.range (k + 1)) fun j _ ↦ ?_)
    have hμ_fst : ContinuousAt (fun p : ℝ × ℂ ↦ μ p.1) (t₀, μ₀) :=
      hμ_smooth.continuousAt.tendsto.comp continuousAt_fst.tendsto
    exact (continuousAt_snd.pow j).mul (hμ_fst.pow (k - j))
  have hQ_ne : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, μ₀), Q p ≠ 0 := hQ_cont.eventually_ne hQ₀
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hQ_ne
  obtain ⟨P₁, hP₁, P₂, hP₂, hPQ⟩ := hQ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hP₂
  refine ⟨μ, hψ₀, hμ_smooth, hμ_root, r, hr_pos, ?_⟩
  filter_upwards [hP₁, hμ_root] with t ht₁ ht_root z hz_ball hz_root
  have hmul_zero : (z - μ t) * Q (t, z) = 0 := by
    rw [← hQ_eq t z, hz_root.eq_zero, ht_root.eq_zero, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_right (hPQ ht₁ (hr_sub hz_ball)))

private lemma contDiffAt_adjugate_entry {B : ℝ → Matrix n n ℂ} {t₀ : ℝ}
    (hB : ContDiffAt ℝ ∞ B t₀) (i j : n) : ContDiffAt ℝ ∞ (fun t ↦ (B t).adjugate i j) t₀ := by
  rw [show (fun t ↦ (B t).adjugate i j) = fun t ↦ ((B t).updateRow j (Pi.single i (1 : ℂ))).det
    from funext fun t ↦ Matrix.adjugate_apply (B t) i j]
  have hdet : ContDiff ℝ ∞ (Matrix.det : Matrix n n ℂ → ℂ) :=
    (Matrix.contDiff_det (n := n) (𝕜 := ℂ) (r := ∞)).restrict_scalars ℝ
  let updL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := fun M ↦ M.updateRow j 0
      map_add' := fun M N ↦ by ext r s; by_cases hr : r = j <;> simp [Matrix.updateRow_apply, hr]
      map_smul' := fun c M ↦ by ext r s; by_cases hr : r = j <;> simp [Matrix.updateRow_apply, hr]
      cont := continuous_matrix fun r s ↦ by
        by_cases hr : r = j
        · simp only [Matrix.updateRow_apply, hr, ↓reduceIte, Pi.zero_apply]; exact continuous_const
        · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact continuous_id.matrix_elem r s }
  have hsplit : (fun t ↦ ((B t).updateRow j (Pi.single i (1 : ℂ))).det) =
      fun t ↦ (updL (B t) + Matrix.single j i (1 : ℂ)).det := by
    funext t; congr 1; ext r s
    by_cases hr : r = j
    · subst hr; by_cases hs : s = i
      · subst hs; simp [updL, Matrix.updateRow_apply]
      · simp [updL, Matrix.updateRow_apply, hs, Ne.symm hs]
    · simp [updL, Matrix.updateRow_apply, hr, Ne.symm hr]
  rw [hsplit]
  exact hdet.contDiffAt.comp t₀ ((updL.contDiff.contDiffAt.comp t₀ hB).add contDiffAt_const)

/-- **Smooth local simple eigenpair branch.**
Given a $C^\infty$ matrix curve `A : ℝ → Matrix n n ℂ` and a simple root `μ₀` of
`(A t₀).charpoly`, there exist local $C^\infty$ functions `μ : ℝ → ℂ` and
`v : ℝ → EuclideanSpace ℂ n` such that `μ t₀ = μ₀`, `v t` is a unit eigenvector of `A t` for
eigenvalue `μ t` for all `t` near `t₀`, and `μ t` is locally the unique root of `(A t).charpoly`
in a ball around `μ₀`. -/
theorem exists_contDiffAt_simple_eigenpair {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ}
    (hA : ContDiffAt ℝ ∞ A t₀) (hroot : (A t₀).charpoly.IsRoot μ₀)
    (hsimple : (Polynomial.derivative (A t₀).charpoly).eval μ₀ ≠ 0) :
    ∃ (μ : ℝ → ℂ) (v : ℝ → EuclideanSpace ℂ n),
      μ t₀ = μ₀ ∧ ContDiffAt ℝ ∞ μ t₀ ∧ ContDiffAt ℝ ∞ v t₀ ∧
      (∀ᶠ t in 𝓝 t₀, ‖v t‖ = 1 ∧ (A t).toEuclideanLin (v t) = μ t • v t) ∧
      (∃ r > 0, ∀ᶠ t in 𝓝 t₀, ∀ z ∈ Metric.ball μ₀ r, (A t).charpoly.IsRoot z → z = μ t) := by
  obtain ⟨μ, hμ₀, hμ_smooth, hμ_root, r, hr_pos, hμ_uniq⟩ :=
    exists_contDiffAt_isRoot_charpoly hA hroot hsimple
  have htr_ne : ((μ₀ • (1 : Matrix n n ℂ) - A t₀).adjugate).trace ≠ 0 :=
    (trace_adjugate_sub_eq_eval_derivative_charpoly (A t₀) μ₀).symm ▸ hsimple
  have hex_col : ∃ j₀ : n, (μ₀ • (1 : Matrix n n ℂ) - A t₀).adjugate j₀ j₀ ≠ 0 := by
    by_contra h; push Not at h
    exact htr_ne (Finset.sum_eq_zero fun j _ ↦ h j)
  obtain ⟨j₀, hj₀⟩ := hex_col
  let B : ℝ → Matrix n n ℂ := fun t ↦ μ t • (1 : Matrix n n ℂ) - A t
  have hB_smooth : ContDiffAt ℝ ∞ B t₀ := (hμ_smooth.smul_const (1 : Matrix n n ℂ)).sub hA
  let w : ℝ → EuclideanSpace ℂ n := fun t ↦ WithLp.toLp 2 (fun i ↦ (B t).adjugate i j₀)
  have hw_smooth : ContDiffAt ℝ ∞ w t₀ :=
    (EuclideanSpace.equiv n ℂ).symm.toContinuousLinearMap.contDiff.restrict_scalars ℝ
      |>.contDiffAt.comp t₀ (contDiffAt_pi.mpr fun i ↦ contDiffAt_adjugate_entry hB_smooth i j₀)
  have hw_ne₀ : w t₀ ≠ 0 := fun h0 ↦ hj₀ <| by
    have hcoord := congrArg (fun x : EuclideanSpace ℂ n ↦ x j₀) h0
    simpa only [w, B, hμ₀, PiLp.zero_apply] using hcoord
  let v : ℝ → EuclideanSpace ℂ n := fun t ↦ (‖w t‖ : ℂ)⁻¹ • w t
  have hinv_smooth : ContDiffAt ℝ ∞ (fun t ↦ (‖w t‖ : ℂ)⁻¹) t₀ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t₀ (hw_smooth.norm ℝ hw_ne₀)).inv
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne₀))
  refine ⟨μ, v, hμ₀, hμ_smooth, hinv_smooth.smul hw_smooth, ?_, r, hr_pos, hμ_uniq⟩
  filter_upwards [hw_smooth.continuousAt.eventually_ne hw_ne₀, hμ_root] with t hwt ht_root
  refine ⟨?_, ?_⟩
  · simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (w t))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwt)
  · have hBw : (B t).toEuclideanLin (w t) = 0 := by
      have hdet0 : (B t).det = 0 :=
        by simpa only [B, eval_charpoly_eq_det_smul_one_sub] using ht_root.eq_zero
      ext i
      have hmul := congrFun (congrFun (Matrix.mul_adjugate (B t)) i) j₀
      simp only [hdet0, zero_smul, Matrix.zero_apply, Matrix.mul_apply] at hmul
      rwa [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, PiLp.zero_apply]
    have hAw : (A t).toEuclideanLin (w t) = μ t • w t := by
      have hsub : (B t).toEuclideanLin (w t) = μ t • w t - (A t).toEuclideanLin (w t) := by
        simp only [B, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply]
      exact (sub_eq_zero.mp (hsub.symm.trans hBw)).symm
    rw [show v t = (‖w t‖ : ℂ)⁻¹ • w t from rfl, map_smul, hAw, smul_comm]

end SmoothSimpleBranch

/-! ### Hellmann–Feynman Formula for Normal Matrices -/

section HellmannFeynman

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_conjTranspose_eigenvector_of_isStarNormal
    {M : Matrix n n ℂ} (hM : IsStarNormal M) {μ : ℂ} {x : EuclideanSpace ℂ n}
    (hx : M.toEuclideanLin x = μ • x) : Mᴴ.toEuclideanLin x = star μ • x := by
  have hnorm : IsStarNormal (M - μ • (1 : Matrix n n ℂ)) := by
    rw [isStarNormal_iff, commute_iff_eq] at hM ⊢
    rw [show star (M - μ • (1 : Matrix n n ℂ)) = star M - star μ • (1 : Matrix n n ℂ) by
      simp [star_sub, star_smul]]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, mul_comm (star μ) μ, hM]; abel
  have hker : ‖(M - μ • (1 : Matrix n n ℂ)).toEuclideanLin x‖ = 0 := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, hx, sub_self, norm_zero]
  have hadj0 : (M - μ • (1 : Matrix n n ℂ))ᴴ.toEuclideanLin x = 0 := norm_eq_zero.mp <| by
    rw [← (Matrix.isStarNormal_iff_forall_norm_toEuclideanLin_eq _).mp hnorm x, hker]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply] at hadj0
  exact sub_eq_zero.mp hadj0

/-- **Hellmann–Feynman derivative formula at a normal matrix.**
Along a differentiable complex matrix curve `A : ℝ → Matrix n n ℂ` with a differentiable eigenpair
branch `(μ, v)` satisfying `(A t).toEuclideanLin (v t) = μ t • v t` near `t₀`, if `A t₀` is normal
and `‖v t₀‖ = 1`, then `μ' = ⟪v t₀, A'.toEuclideanLin (v t₀)⟫_ℂ`. -/
theorem hasDerivAt_eigenvalue_of_isStarNormal
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {μ : ℝ → ℂ} {μ' : ℂ}
    {v : ℝ → EuclideanSpace ℂ n} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hμ : HasDerivAt μ μ' t₀)
    (hv : DifferentiableAt ℝ v t₀) (hnorm : IsStarNormal (A t₀))
    (hunit : ‖v t₀‖ = 1) (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (v t) = μ t • v t) :
    μ' = ⟪v t₀, A'.toEuclideanLin (v t₀)⟫_ℂ := by
  have hv' : HasDerivAt v (deriv v t₀) t₀ := hv.hasDerivAt
  let L : Matrix n n ℂ →ₗ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) M, map_add' := fun M N ↦ map_add _ M N,
      map_smul' := fun r M ↦ by
        change Matrix.toEuclideanCLM (𝕜 := ℂ) ((r : ℂ) • M) = r • Matrix.toEuclideanCLM (𝕜 := ℂ) M
        rw [map_smul]; rfl }
  let Φ : Matrix n n ℂ →L[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    ⟨L, L.continuous_of_finiteDimensional⟩
  have hclm : HasDerivAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A t))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A') t₀ := Φ.hasFDerivAt.comp_hasDerivAt t₀ hA
  let R := ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n) ℝ ℝ
  have hAv_clm : HasDerivAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) (v t))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A' (v t₀) +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (A t₀) (deriv v t₀)) t₀ :=
    (R.hasFDerivAt.comp_hasDerivAt t₀ hclm).clm_apply hv'
  have heig_clm : (μ • v) =ᶠ[𝓝 t₀] fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) (v t) := by
    filter_upwards [heig] with t ht
    change μ t • v t = Matrix.toEuclideanCLM (𝕜 := ℂ) (A t) (v t)
    rw [Matrix.toEuclideanCLM_apply, ht]
  have hderiv_eq : A'.toEuclideanLin (v t₀) + (A t₀).toEuclideanLin (deriv v t₀) =
      μ t₀ • deriv v t₀ + μ' • v t₀ := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      (hAv_clm.congr_of_eventuallyEq heig_clm).unique (hμ.smul hv')
  have hinner := congrArg (fun u : EuclideanSpace ℂ n ↦ ⟪v t₀, u⟫_ℂ) hderiv_eq
  have hadj_eig : (A t₀)ᴴ.toEuclideanLin (v t₀) = star (μ t₀) • v t₀ :=
    toEuclideanLin_conjTranspose_eigenvector_of_isStarNormal hnorm heig.self_of_nhds
  have hcancel : ⟪v t₀, (A t₀).toEuclideanLin (deriv v t₀)⟫_ℂ = μ t₀ * ⟪v t₀, deriv v t₀⟫_ℂ := by
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left,
      Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply, hadj_eig, inner_smul_left,
      starRingEnd_apply, star_star]
  have hvv : ⟪v t₀, v t₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hunit]; norm_num
  simp only [inner_add_right, inner_smul_right, hcancel, hvv, mul_one] at hinner
  exact (add_right_cancel (hinner.trans (add_comm _ _))).symm

/-- `HasDerivAt` formulation of the Hellmann–Feynman formula using `deriv A t₀`. -/
theorem hasDerivAt_eigenvalue_deriv_of_isStarNormal
    {A : ℝ → Matrix n n ℂ} {μ : ℝ → ℂ} {v : ℝ → EuclideanSpace ℂ n} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) (hμ : DifferentiableAt ℝ μ t₀)
    (hv : DifferentiableAt ℝ v t₀) (hnorm : IsStarNormal (A t₀))
    (hunit : ‖v t₀‖ = 1) (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (v t) = μ t • v t) :
    HasDerivAt μ ⟪v t₀, (deriv A t₀).toEuclideanLin (v t₀)⟫_ℂ t₀ :=
  hasDerivAt_eigenvalue_of_isStarNormal hA.hasDerivAt hμ.hasDerivAt hv hnorm hunit heig ▸
    hμ.hasDerivAt

/-- Explicit `deriv` form of the Hellmann–Feynman formula at a normal matrix. -/
theorem deriv_eigenvalue_of_isStarNormal
    {A : ℝ → Matrix n n ℂ} {μ : ℝ → ℂ} {v : ℝ → EuclideanSpace ℂ n} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) (hμ : DifferentiableAt ℝ μ t₀)
    (hv : DifferentiableAt ℝ v t₀) (hnorm : IsStarNormal (A t₀))
    (hunit : ‖v t₀‖ = 1) (heig : ∀ᶠ t in 𝓝 t₀, (A t).toEuclideanLin (v t) = μ t • v t) :
    deriv μ t₀ = ⟪v t₀, (deriv A t₀).toEuclideanLin (v t₀)⟫_ℂ :=
  (hasDerivAt_eigenvalue_deriv_of_isStarNormal hA hμ hv hnorm hunit heig).deriv

end HellmannFeynman

/-! ### Normal Simple-Eigenvalue Determinant Criterion -/

section NormalDetCriterion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a one-dimensional kernel `LinearMap.ker ((M - μ₀ • 1).toEuclideanLin)`, the Rayleigh
expectation `⟪w, B.toEuclideanLin w⟫_ℂ` is independent of the choice of unit eigenvector `w`. -/
theorem inner_toEuclideanLin_eq_of_finrank_ker_eq_one {M B : Matrix n n ℂ} {μ₀ : ℂ}
    (hfin : Module.finrank ℂ (LinearMap.ker ((M - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin)) = 1)
    {w₁ w₂ : EuclideanSpace ℂ n}
    (hw₁_mem : w₁ ∈ LinearMap.ker ((M - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin))
    (hw₂_mem : w₂ ∈ LinearMap.ker ((M - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin))
    (hw₁_norm : ‖w₁‖ = 1) (hw₂_norm : ‖w₂‖ = 1) :
    ⟪w₁, B.toEuclideanLin w₁⟫_ℂ = ⟪w₂, B.toEuclideanLin w₂⟫_ℂ := by
  let x₁ : LinearMap.ker ((M - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin) := ⟨w₁, hw₁_mem⟩
  let x₂ : LinearMap.ker ((M - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin) := ⟨w₂, hw₂_mem⟩
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
    have hw0 : w₁ = 0 := congrArg Subtype.val h0
    simp [hw0] at hw₁_norm
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin hx₁_ne x₂
  have hw₂_eq : w₂ = c • w₁ := (congrArg Subtype.val hc).symm
  have hc_norm : ‖c‖ = 1 := by
    have h := congrArg norm hw₂_eq; rwa [hw₂_norm, norm_smul, hw₁_norm, mul_one, eq_comm] at h
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc_norm]
    norm_num
  rw [hw₂_eq, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, starRingEnd_apply, hcc,
    one_mul]

private lemma deriv_det_sub_smul_eq_trace_adjugate_mul
    {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ} (hA : DifferentiableAt ℝ A t₀) :
    deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ =
      ((A t₀ - μ₀ • (1 : Matrix n n ℂ)).adjugate * deriv A t₀).trace := by
  let A₀ : Matrix n n ℂ := A t₀ - μ₀ • (1 : Matrix n n ℂ)
  have hsub : HasDerivAt (fun t ↦ A t - μ₀ • (1 : Matrix n n ℂ)) (deriv A t₀) t₀ :=
    hA.hasDerivAt.sub_const (μ₀ • (1 : Matrix n n ℂ))
  have hdet := ((Matrix.differentiable_det A₀).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t₀ hsub
  exact (hdet.congr_deriv (Matrix.fderiv_det_apply_adjugate A₀ (deriv A t₀))).deriv

private lemma adjugate_mul_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (D : Matrix n n ℂ) : (U * D * star U).adjugate = U * D.adjugate * star U := by
  have hU_left : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hdet_mul : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hU_right, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib (U * D) (star U), Matrix.adjugate_mul_distrib,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one hU_right,
    Matrix.adjugate_eq_det_smul_of_mul_eq_one hU_left]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [hdet_mul, one_smul]

private lemma unitary_conj_diagonal_sub_smul_one {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (d : n → ℂ) (μ₀ : ℂ) :
    U * Matrix.diagonal d * star U - μ₀ • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun i ↦ d i - μ₀) * star U := by
  have h1 : μ₀ • (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun _ : n ↦ μ₀) * star U := by
    rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mem_unitaryGroup_iff.mp hU]
  rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private lemma smul_one_sub_unitary_conj_diagonal {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (d : n → ℂ) (μ₀ : ℂ) :
    μ₀ • (1 : Matrix n n ℂ) - U * Matrix.diagonal d * star U =
      U * Matrix.diagonal (fun i ↦ μ₀ - d i) * star U := by
  have h1 : μ₀ • (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun _ : n ↦ μ₀) * star U := by
    rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mem_unitaryGroup_iff.mp hU]
  rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private lemma toEuclideanLin_diagonal_apply (d : n → ℂ) (x : EuclideanSpace ℂ n) (j : n) :
    (Matrix.diagonal d).toEuclideanLin x j = d j * x j := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.diagonal_apply]

private lemma unitary_col_mem_ker {U M : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    {d : n → ℂ} {i₀ : n} {μ₀ : ℂ} (hM : M = U * Matrix.diagonal d * star U) (hdi₀ : d i₀ = μ₀) :
    U.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℂ)) ∈
      LinearMap.ker ((M - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin) := by
  rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
  have hmul : M.toEuclideanLin (U.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℂ))) =
      (U * Matrix.diagonal d * (star U * U)).toEuclideanLin (EuclideanSpace.single i₀ (1 : ℂ)) := by
    simp only [hM, Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
  rw [hmul, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mul_one, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]
  have hdiag : (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single i₀ (1 : ℂ)) =
      μ₀ • EuclideanSpace.single i₀ (1 : ℂ) := by
    ext j; rw [toEuclideanLin_diagonal_apply]
    by_cases hj : j = i₀ <;> simp [hj, hdi₀]
  rw [hdiag, map_smul]

private lemma normal_det_deriv_decomposition
    {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ}
    (hA : DifferentiableAt ℝ A t₀) (hnorm : IsStarNormal (A t₀))
    (hdet : (A t₀ - μ₀ • (1 : Matrix n n ℂ)).det = 0)
    (hderiv : deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ ≠ 0) :
    ∃ (U : Matrix n n ℂ) (_ : U ∈ unitaryGroup n ℂ) (d : n → ℂ) (i₀ : n),
      A t₀ = U * Matrix.diagonal d * star U ∧ d i₀ = μ₀ ∧ (∀ j : n, j ≠ i₀ → d j ≠ μ₀) ∧
      deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ =
        (∏ j ∈ Finset.univ.erase i₀, (d j - μ₀)) * (star U * deriv A t₀ * U) i₀ i₀ := by
  obtain ⟨U, hU, d, hAd⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star (A t₀)).mp hnorm
  have hsub_diag : A t₀ - μ₀ • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun i ↦ d i - μ₀) * star U :=
    hAd ▸ unitary_conj_diagonal_sub_smul_one hU d μ₀
  have hdet_prod : (∏ i : n, (d i - μ₀)) = 0 := by
    have hdetU : U.det * (star U).det = 1 := by
      rw [← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.det_one]
    have h := hdet; rw [hsub_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
    have hmul : (U.det * (star U).det) * ∏ i : n, (d i - μ₀) = 0 := by linear_combination h
    rwa [hdetU, one_mul] at hmul
  obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hdet_prod
  have hdi₀ : d i₀ = μ₀ := sub_eq_zero.mp hi₀
  have htr : deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ =
      ∑ i : n, (∏ j ∈ Finset.univ.erase i, (d j - μ₀)) * (star U * deriv A t₀ * U) i i := by
    rw [deriv_det_sub_smul_eq_trace_adjugate_mul hA, hsub_diag, adjugate_mul_unitary_conj hU,
      Matrix.adjugate_diagonal]
    have hcyc : (U * Matrix.diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (d j - μ₀)) * star U *
        deriv A t₀).trace = (Matrix.diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (d j - μ₀)) *
        (star U * deriv A t₀ * U)).trace := by
      calc (U * Matrix.diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (d j - μ₀)) * star U *
              deriv A t₀).trace
          = (U * (Matrix.diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (d j - μ₀)) *
              (star U * deriv A t₀))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (d j - μ₀)) *
              (star U * deriv A t₀) * U).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have huniq : ∀ j : n, j ≠ i₀ → d j ≠ μ₀ := fun j hji hdj ↦ hderiv <| by
    rw [htr]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hprod0 : ∏ l ∈ Finset.univ.erase k, (d l - μ₀) = 0 := by
      by_cases hk : k = i₀
      · subst hk; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          (sub_eq_zero.mpr hdj)
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ i₀⟩)
          (sub_eq_zero.mpr hdi₀)
    rw [hprod0, zero_mul]
  refine ⟨U, hU, d, i₀, hAd, hdi₀, huniq, ?_⟩
  rw [htr]; refine Finset.sum_eq_single i₀ (fun k _ hki ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i₀⟩)
    (sub_eq_zero.mpr hdi₀), zero_mul]

/-- **Determinant-derivative simplicity criterion at a normal matrix.**
If `A : ℝ → Matrix n n ℂ` is differentiable at `t₀`, `A t₀` is normal,
`(A t₀ - μ₀ • 1).det = 0`, and `deriv (fun t ↦ (A t - μ₀ • 1).det) t₀ ≠ 0`, then `μ₀` is a simple
root of `(A t₀).charpoly`. -/
theorem isSimpleRoot_charpoly_of_deriv_det_sub_smul_ne_zero
    {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ}
    (hA : DifferentiableAt ℝ A t₀) (hnorm : IsStarNormal (A t₀))
    (hdet : (A t₀ - μ₀ • (1 : Matrix n n ℂ)).det = 0)
    (hderiv : deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ ≠ 0) :
    (A t₀).charpoly.IsRoot μ₀ ∧ (Polynomial.derivative (A t₀).charpoly).eval μ₀ ≠ 0 := by
  obtain ⟨U, hU, d, i₀, hAd, hdi₀, huniq, -⟩ :=
    normal_det_deriv_decomposition hA hnorm hdet hderiv
  have hsub_diag : μ₀ • (1 : Matrix n n ℂ) - A t₀ =
      U * Matrix.diagonal (fun i ↦ μ₀ - d i) * star U :=
    hAd ▸ smul_one_sub_unitary_conj_diagonal hU d μ₀
  refine ⟨?_, ?_⟩
  · rw [Polynomial.IsRoot, eval_charpoly_eq_det_smul_one_sub, hsub_diag, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i₀) (sub_eq_zero.mpr hdi₀.symm), mul_zero, zero_mul]
  · rw [← trace_adjugate_sub_eq_eval_derivative_charpoly, hsub_diag,
      adjugate_mul_unitary_conj hU, Matrix.adjugate_diagonal, Matrix.trace_mul_cycle,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [Finset.sum_eq_single i₀ (fun k _ hki ↦ Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i₀⟩) (sub_eq_zero.mpr hdi₀.symm))
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (huniq j (Finset.mem_erase.mp hj).1).symm

/-- **One-dimensional eigenspace under the determinant-derivative criterion.**
Under the hypotheses of `Matrix.isSimpleRoot_charpoly_of_deriv_det_sub_smul_ne_zero`, the
eigenspace `LinearMap.ker ((A t₀ - μ₀ • 1).toEuclideanLin)` has complex dimension `1`. -/
theorem finrank_ker_eq_one_of_deriv_det_sub_smul_ne_zero
    {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ}
    (hA : DifferentiableAt ℝ A t₀) (hnorm : IsStarNormal (A t₀))
    (hdet : (A t₀ - μ₀ • (1 : Matrix n n ℂ)).det = 0)
    (hderiv : deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ ≠ 0) :
    Module.finrank ℂ (LinearMap.ker ((A t₀ - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin)) = 1 := by
  obtain ⟨U, hU, d, i₀, hAd, hdi₀, huniq, -⟩ :=
    normal_det_deriv_decomposition hA hnorm hdet hderiv
  have hU_left : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let u₀ : EuclideanSpace ℂ n := U.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℂ))
  have hu₀_mem := unitary_col_mem_ker hU hAd hdi₀
  have hu₀_ne :
      (⟨u₀, hu₀_mem⟩ : LinearMap.ker ((A t₀ - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin)) ≠ 0 := by
    intro h0
    have hu₀_zero : u₀ = 0 := congrArg Subtype.val h0
    have hstar : (star U).toEuclideanLin u₀ = EuclideanSpace.single i₀ (1 : ℂ) := by
      simp only [u₀, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU_left, Matrix.toLpLin_one,
        LinearMap.id_apply]
    rw [hu₀_zero, map_zero] at hstar
    simpa using congrArg (fun x : EuclideanSpace ℂ n ↦ x i₀) hstar
  refine finrank_eq_one ⟨u₀, hu₀_mem⟩ hu₀_ne fun ⟨w, hw⟩ ↦ ?_
  let y : EuclideanSpace ℂ n := (star U).toEuclideanLin w
  have hw_eq : w = U.toEuclideanLin y := by
    simp only [y, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU_right, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hAw : (A t₀).toEuclideanLin w = μ₀ • w := by
    rwa [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero] at hw
  have hdiag_y : (Matrix.diagonal d).toEuclideanLin y = μ₀ • y := by
    calc (Matrix.diagonal d).toEuclideanLin y
        = (star U * U * Matrix.diagonal d * star U).toEuclideanLin w := by
            simp only [y, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hU_left, Matrix.one_mul]
      _ = (star U).toEuclideanLin ((A t₀).toEuclideanLin w) := by
            simp only [hAd, Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
      _ = μ₀ • y := by rw [hAw, map_smul]
  have hy_single : y = y i₀ • EuclideanSpace.single i₀ (1 : ℂ) := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp
    · have hcoord := congrArg (fun x : EuclideanSpace ℂ n ↦ x j) hdiag_y
      rw [toEuclideanLin_diagonal_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
      have hyj : y j = 0 := (mul_eq_zero.mp (show (d j - μ₀) * y j = 0 by
        linear_combination hcoord)).resolve_left (sub_ne_zero.mpr (huniq j hj))
      simp [hyj, hj]
  exact ⟨y i₀, Subtype.ext <| ((map_smul U.toEuclideanLin (y i₀) _).symm.trans
    (congrArg U.toEuclideanLin hy_single.symm)).trans hw_eq.symm⟩

/-- **Nonvanishing Rayleigh expectation of `deriv A t₀` under the determinant-derivative
criterion.**
Under the hypotheses of `Matrix.isSimpleRoot_charpoly_of_deriv_det_sub_smul_ne_zero`, every unit
eigenvector `w` of `A t₀` with eigenvalue `μ₀` satisfies
`⟪w, (deriv A t₀).toEuclideanLin w⟫_ℂ ≠ 0`. -/
theorem inner_deriv_ne_zero_of_deriv_det_sub_smul_ne_zero
    {A : ℝ → Matrix n n ℂ} {t₀ : ℝ} {μ₀ : ℂ}
    (hA : DifferentiableAt ℝ A t₀) (hnorm : IsStarNormal (A t₀))
    (hdet : (A t₀ - μ₀ • (1 : Matrix n n ℂ)).det = 0)
    (hderiv : deriv (fun t ↦ (A t - μ₀ • (1 : Matrix n n ℂ)).det) t₀ ≠ 0)
    {w : EuclideanSpace ℂ n} (hw_eig : (A t₀).toEuclideanLin w = μ₀ • w) (hw_norm : ‖w‖ = 1) :
    ⟪w, (deriv A t₀).toEuclideanLin w⟫_ℂ ≠ 0 := by
  obtain ⟨U, hU, d, i₀, hAd, hdi₀, _, htr⟩ :=
    normal_det_deriv_decomposition hA hnorm hdet hderiv
  let u₀ : EuclideanSpace ℂ n := U.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℂ))
  have hu₀_mem := unitary_col_mem_ker hU hAd hdi₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hisom := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := U)).mp hU
      (EuclideanSpace.single i₀ (1 : ℂ)) (EuclideanSpace.single i₀ (1 : ℂ))
    rw [Matrix.toEuclideanCLM_apply] at hisom
    have h1 : (‖u₀‖ : ℂ) ^ 2 = 1 := by
      have hself : ⟪u₀, u₀⟫_ℂ = (‖u₀‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K u₀
      rw [← hself, hisom]; simp
    have hsq : ‖u₀‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg u₀]
  have hw_mem : w ∈ LinearMap.ker ((A t₀ - μ₀ • (1 : Matrix n n ℂ)).toEuclideanLin) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, hw_eig, sub_self]
  have hfin := finrank_ker_eq_one_of_deriv_det_sub_smul_ne_zero hA hnorm hdet hderiv
  rw [inner_toEuclideanLin_eq_of_finrank_ker_eq_one hfin hw_mem hu₀_mem hw_norm hu₀_norm]
  have hu₀_rayleigh : ⟪u₀, (deriv A t₀).toEuclideanLin u₀⟫_ℂ = (star U * deriv A t₀ * U) i₀ i₀ := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin U (deriv A t₀), EuclideanSpace.inner_single_left,
      map_one, one_mul, Matrix.star_eq_conjTranspose, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_apply]
    simp [PiLp.single_apply]
  rw [hu₀_rayleigh]
  exact fun h0 ↦ hderiv (by rw [htr, h0, mul_zero])

end NormalDetCriterion

/-! ### Concrete `2 × 2` Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

private lemma hasDerivAt_exp_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t :=
    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).congr_deriv (by simp)
  simpa only [mul_comm] using hlin.cexp

private lemma hasDerivAt_diagonal_exp_neg_one (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.diagonal ![Complex.exp (Complex.I * (s : ℂ)), (-1 : ℂ)])
      (Matrix.diagonal ![Complex.I * Complex.exp (Complex.I * (t : ℂ)), (0 : ℂ)]) t := by
  let L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun z ↦ Matrix.single (0 : Fin 2) 0 z
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
      cont := continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const }
  have hcomp := (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_I_mul t)).add_const
    (Matrix.single (1 : Fin 2) 1 (-1 : ℂ))
  have hfun : (fun s : ℝ ↦ Matrix.diagonal ![Complex.exp (Complex.I * (s : ℂ)), (-1 : ℂ)]) =
      fun s : ℝ ↦ L (Complex.exp (Complex.I * (s : ℂ))) + Matrix.single (1 : Fin 2) 1 (-1 : ℂ) := by
    funext s; ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hder : L (Complex.I * Complex.exp (Complex.I * (t : ℂ))) =
      Matrix.diagonal ![Complex.I * Complex.exp (Complex.I * (t : ℂ)), (0 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  exact (hcomp.congr_deriv hder).congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hfun))

/-- **Positive `2 × 2` witness** for the simple-eigenvalue determinant criterion and the
Hellmann–Feynman formula: along `A t = diagonal ![exp (I * t), -1]`, the matrix `A 0` is normal,
`(A 0 - 1).det = 0`, `deriv (fun t ↦ (A t - 1).det) 0 = -2 * I ≠ 0`, `1` is a simple root of
`(A 0).charpoly`, and the Hellmann–Feynman eigenvalue velocity at `t = 0` is `Complex.I`. -/
theorem simpleEigenvalue_fin_two_witness :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ Matrix.diagonal ![Complex.exp (Complex.I * (t : ℂ)), (-1 : ℂ)]
    let μ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
    let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    IsStarNormal (A 0) ∧
    (A 0 - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
    deriv (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det) 0 ≠ 0 ∧
    (A 0).charpoly.IsRoot 1 ∧ (Polynomial.derivative (A 0).charpoly).eval 1 ≠ 0 ∧
    deriv μ 0 = Complex.I ∧ ⟪v 0, (deriv A 0).toEuclideanLin (v 0)⟫_ℂ = Complex.I := by
  intro A μ v
  have hA0 : A 0 = Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnorm : IsStarNormal (A 0) :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star (A 0)).mpr
      ⟨1, Matrix.mem_unitaryGroup_iff.mpr (by simp), ![(1 : ℂ), (-1 : ℂ)], by simpa using hA0⟩
  have hdet_eq : ∀ t : ℝ, (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (Complex.exp (Complex.I * (t : ℂ)) - 1) * (-2 : ℂ) := fun t ↦ by
    have hsub : A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (Complex.I * (t : ℂ)) - 1, (-2 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  have hdet0 : (A 0 - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by rw [hdet_eq 0]; simp
  have hμ_deriv : HasDerivAt μ Complex.I 0 := by simpa [μ] using hasDerivAt_exp_I_mul 0
  have hdet_deriv :
      deriv (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det) 0 ≠ 0 := by
    have hd : HasDerivAt (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det)
        (Complex.I * (-2 : ℂ)) 0 :=
      (funext hdet_eq : (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det) =
        fun t ↦ (μ t - 1) * (-2 : ℂ)) ▸ (hμ_deriv.sub_const 1).mul_const (-2 : ℂ)
    rw [hd.deriv]; exact mul_ne_zero Complex.I_ne_zero (by norm_num)
  have hA_diff : DifferentiableAt ℝ A 0 := (hasDerivAt_diagonal_exp_neg_one 0).differentiableAt
  have hsimple := isSimpleRoot_charpoly_of_deriv_det_sub_smul_ne_zero hA_diff hnorm hdet0 hdet_deriv
  have hv_unit : ‖v 0‖ = 1 := by simp [v, PiLp.norm_single]
  have heig : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).toEuclideanLin (v t) = μ t • v t :=
    Filter.Eventually.of_forall fun t ↦ by
      ext i; rw [toEuclideanLin_diagonal_apply]; fin_cases i <;> simp [μ, v]
  have hhf := deriv_eigenvalue_of_isStarNormal hA_diff hμ_deriv.differentiableAt
    (differentiableAt_const (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) hnorm hv_unit heig
  exact ⟨hnorm, hdet0, hdet_deriv, hsimple.1, hsimple.2, hμ_deriv.deriv, hhf ▸ hμ_deriv.deriv⟩

/-- **Sharpness counterexample on `2 × 2` matrices:** for the scalar unitary curve
`A t = exp (I * t) • 1`, `A 0 = 1` is normal and `(A 0 - 1).det = 0`, while `1` is a root of
multiplicity `2` of `(A 0).charpoly` (`(derivative (A 0).charpoly).eval 1 = 0`) and
`deriv (fun t ↦ (A t - 1).det) 0 = 0`, showing that simplicity cannot be dropped from the
determinant-derivative criterion. -/
theorem repeatedEigenvalue_fin_two_counterexample :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ Complex.exp (Complex.I * (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    IsStarNormal (A 0) ∧
    (A 0 - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
    (A 0).charpoly.IsRoot 1 ∧ (Polynomial.derivative (A 0).charpoly).eval 1 = 0 ∧
    deriv (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det) 0 = 0 := by
  intro A
  have hA0 : A 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [A]
  have hnorm : IsStarNormal (A 0) := by rw [hA0]; infer_instance
  have hchar : (A 0).charpoly = (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 := by
    rw [hA0, ← Matrix.diagonal_one, Matrix.charpoly_diagonal, Fin.prod_univ_two, pow_two]
  have hdet_eq : ∀ t : ℝ, (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (Complex.exp (Complex.I * (t : ℂ)) - 1) ^ 2 := fun t ↦ by
    rw [show A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (Complex.exp (Complex.I * (t : ℂ)) - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by rw [sub_smul],
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdet_deriv :
      deriv (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det) 0 = 0 := by
    rw [show (fun t ↦ (A t - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det) =
      (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - 1) ^ 2 from funext hdet_eq]
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - 1) Complex.I 0 := by
      simpa using (hasDerivAt_exp_I_mul 0).sub_const 1
    rw [(hexp.pow 2).deriv]; simp
  exact ⟨hnorm, by simp [hA0], by simp [Polynomial.IsRoot, hchar],
    by rw [hchar, Polynomial.derivative_pow]; simp, hdet_deriv⟩

end FinTwoWitnesses

end Matrix
