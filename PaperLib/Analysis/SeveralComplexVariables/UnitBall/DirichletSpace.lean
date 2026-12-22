/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.UnitBall.RieszCapacity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Dirichlet-Type Spaces on the Euclidean Unit Ball

Formalization of the weighted Dirichlet-type spaces $D_\alpha(\mathbb{B}_n)$ on the Euclidean unit
ball $\mathbb{B}_n \subseteq \mathbb{C}^n$, coordinate shift and polynomial multiplier operators,
cyclicity, and reproducing-kernel / boundary-measure non-cyclicity criteria under standard Lean
axioms:

* **Dirichlet weights**: `Complex.ballDirichletWeight`, `Complex.ballDirichletWeight_def`,
  `Complex.ballDirichletWeight_pos`, `Complex.ballDirichletWeight_mono_alpha`,
  `Complex.ballDirichletWeight_add_single_le`.
* **Hilbert space & polynomial embedding**: `Complex.BallDirichletSpace` (`NormedAddCommGroup`,
  `Inner ℂ`, `InnerProductSpace ℂ`, `CompleteSpace`), `Complex.BallDirichletSpace.toLp_add`,
  `toLp_zero`, `toLp_neg`, `toLp_sub`, `toLp_smul`, `toLpAddEquiv`, `norm_toLp`, `inner_toLp`,
  `isometry_toLp`, `norm_sq_eq_tsum_toLp`, `coeff`, `norm_sq_eq_tsum`, `polySeq`,
  `polySeq_memℓp`, `ofMvPolynomial`, `toLp_ofMvPolynomial`, `coeff_ofMvPolynomial`,
  `ofMvPolynomial_injective`, `denseRange_ofMvPolynomial`.
* **Coordinate shifts, multipliers & cyclicity**: `Complex.BallDirichletSpace.shiftFun`,
  `shiftFun_norm_sq_le`, `shiftFun_sum_le`, `shiftFun_memℓp`, `shift`, `shift_ofMvPolynomial`,
  `mulMvPolynomial`, `mulMvPolynomial_ofMvPolynomial`, `closedInvariantSubspace`, `IsCyclic`,
  `isCyclic_def`, `isCyclic_iff`, `isCyclic_one`, `IsCyclic.of_le_alpha`.
* **Non-cyclicity criteria**: `Complex.BallDirichletSpace.not_isCyclic_of_eval_eq_zero_ball` and
  `Complex.BallDirichletSpace.not_isCyclic_of_exists_measure_finite_energy`.

Structured outline in
Following K. Zhu, *Spaces of Holomorphic
Functions in the Unit Ball*, Graduate Texts in Mathematics 226, Springer, 2005, §2.1–2.2,
W. S. Cohn and I. E. Verbitsky (1995), and D. Vavitsas, *Canad. Math. Bull.* 66(3):886–902, 2023.

## References

* Dimitrios Vavitsas, Konstantinos Zarvalis, *Non-cyclicity and polynomials in Dirichlet-type
  spaces of the unit ball*, arXiv:2405.03020 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Complex

/-! ### Dirichlet Weights on Multi-Indices -/

/-- The multi-index weight $w_\alpha(k) = (n + \lvert k \rvert)^\alpha \frac{(n - 1)!\, k!}
{(n - 1 + \lvert k \rvert)!}$ on $\mathbb{B}_n$. -/
noncomputable def ballDirichletWeight (n : ℕ) (α : ℝ) (k : Fin n → ℕ) : ℝ :=
  ((n + ∑ i, k i : ℝ) ^ α) * (((n - 1).factorial * ∏ i, (k i).factorial : ℕ) : ℝ) /
    (((n - 1 + ∑ i, k i).factorial : ℕ) : ℝ)

/-- Definitional unfolding of `Complex.ballDirichletWeight`. -/
theorem ballDirichletWeight_def (n : ℕ) (α : ℝ) (k : Fin n → ℕ) :
    ballDirichletWeight n α k =
      ((n + ∑ i, k i : ℝ) ^ α) * (((n - 1).factorial * ∏ i, (k i).factorial : ℕ) : ℝ) /
        (((n - 1 + ∑ i, k i).factorial : ℕ) : ℝ) := rfl

/-- Positivity of `Complex.ballDirichletWeight` for `1 ≤ n`. -/
theorem ballDirichletWeight_pos {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : Fin n → ℕ) :
    0 < ballDirichletWeight n α k := by
  rw [ballDirichletWeight_def]; have hbase : (0 : ℝ) < (n + ∑ i, k i : ℝ) := by
    exact_mod_cast (by omega : 0 < n + ∑ i, k i)
  have hnum : (0 : ℝ) < (((n - 1).factorial * ∏ i, (k i).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hbase α) hnum)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Monotonicity of `Complex.ballDirichletWeight` in the weight parameter `α` for `1 ≤ n`. -/
theorem ballDirichletWeight_mono_alpha {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (k : Fin n → ℕ) : ballDirichletWeight n α₁ k ≤ ballDirichletWeight n α₂ k := by
  rw [ballDirichletWeight_def, ballDirichletWeight_def]
  have hbase : (1 : ℝ) ≤ (n + ∑ i, k i : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + ∑ i, k i)
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase hα) (by positivity)

/-- Single-coordinate shift ratio bound for `Complex.ballDirichletWeight` when `1 ≤ n`. -/
theorem ballDirichletWeight_add_single_le {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : Fin n → ℕ)
    (i : Fin n) : ballDirichletWeight n α (k + Pi.single i 1) ≤
      (2 : ℝ) ^ (|α| + 1) * ballDirichletWeight n α k := by
  set S : ℕ := ∑ j, k j; set e : Fin n → ℕ := Pi.single i 1
  have hS_add : ∑ j, (k + e) j = S + 1 := by simp [S, e, Finset.sum_add_distrib]
  have hprod : ∏ j, ((k + e) j).factorial = (k i + 1) * ∏ j, (k j).factorial := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((k + e) j).factorial) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (k j).factorial) (Finset.mem_univ i)]
    dsimp only [Pi.add_apply, e]; rw [Pi.single_eq_same, Nat.factorial_succ, mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  have hden_nat : (n - 1 + (S + 1)).factorial = (n + S) * (n - 1 + S).factorial := by
    rw [show n - 1 + (S + 1) = (n - 1 + S) + 1 by omega, Nat.factorial_succ,
      show n - 1 + S + 1 = n + S by omega]
  have hnS_pos : (0 : ℝ) < (n + S : ℝ) := by exact_mod_cast (by omega : 0 < n + S)
  set F : ℝ :=
    (((n - 1).factorial * ∏ j, (k j).factorial : ℕ) : ℝ) / (((n - 1 + S).factorial : ℕ) : ℝ)
  have hfac_ratio : (((n - 1).factorial * ∏ j, ((k + e) j).factorial : ℕ) : ℝ) /
      (((n - 1 + ∑ j, (k + e) j).factorial : ℕ) : ℝ) ≤ F := by
    dsimp only [F]; rw [hS_add, hprod, hden_nat]; push_cast
    have hle : k i ≤ S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hki : (k i + 1 : ℝ) ≤ (n + S : ℝ) := by exact_mod_cast (by omega : k i + 1 ≤ n + S)
    have hden_pos : (0 : ℝ) < ((n - 1 + S).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_div_iff₀ (mul_pos hnS_pos hden_pos) hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hki
      (by positivity : 0 ≤ ((n - 1).factorial : ℝ) * ∏ j, ((k j).factorial : ℝ))
    nlinarith [hden_pos]
  have hratio_ge : (1 : ℝ) ≤ ((n + S : ℝ) + 1) / (n + S : ℝ) := by
    rw [le_div_iff₀ hnS_pos]; linarith
  have hratio_le : ((n + S : ℝ) + 1) / (n + S : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hnS_pos]
    have : (1 : ℝ) ≤ (n + S : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + S)
    linarith
  have hpow_le : ((n + S : ℝ) + 1) ^ α ≤ (2 : ℝ) ^ (|α| + 1) * (n + S : ℝ) ^ α := by
    rw [(div_mul_cancel₀ ((n + S : ℝ) + 1) hnS_pos.ne').symm,
      Real.mul_rpow (by positivity) hnS_pos.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hratio_ge (le_abs_self α)).trans
        ((Real.rpow_le_rpow (by positivity) hratio_le (abs_nonneg α)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by linarith : |α| ≤ |α| + 1)))) (Real.rpow_nonneg hnS_pos.le α)
  rw [ballDirichletWeight_def, ballDirichletWeight_def,
    show (n + ∑ j, (k + e) j : ℝ) = (n + S : ℝ) + 1 by rw [hS_add]; push_cast; ring, mul_div_assoc]
  have h1 := mul_le_mul_of_nonneg_left hfac_ratio
    (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (n + S : ℝ) + 1) α)
  have h2 := mul_le_mul_of_nonneg_right hpow_le (by dsimp [F]; positivity : 0 ≤ F)
  linarith [show (2 : ℝ) ^ (|α| + 1) * (n + S : ℝ) ^ α * F =
    (2 : ℝ) ^ (|α| + 1) * (((n + ∑ j, k j : ℝ) ^ α) *
      (((n - 1).factorial * ∏ j, (k j).factorial : ℕ) : ℝ) /
      (((n - 1 + ∑ j, k j).factorial : ℕ) : ℝ)) by dsimp [F, S]; ring]

/-! ### Hilbert Space `Complex.BallDirichletSpace` and Polynomial Embedding -/

/-- The weighted Dirichlet-type Hilbert space $D_\alpha(\mathbb{B}_n)$ of holomorphic functions on
the Euclidean unit ball $\mathbb{B}_n \subseteq \mathbb{C}^n$, represented via square-summable
weighted Taylor sequences in `lp (fun _ : Fin n → ℕ ↦ ℂ) 2`. -/
@[ext] structure BallDirichletSpace (n : ℕ) (α : ℝ) where
  /-- The underlying $\ell^2$ sequence $k \mapsto \sqrt{w_\alpha(k)}\, \hat{f}(k)$. -/
  toLp : lp (fun _ : Fin n → ℕ ↦ ℂ) 2

namespace BallDirichletSpace

section Hilbert

variable {n : ℕ} {α : ℝ}

noncomputable instance : AddCommGroup (BallDirichletSpace n α) where
  add f g := ⟨f.toLp + g.toLp⟩; zero := ⟨0⟩; neg f := ⟨-f.toLp⟩
  nsmul m f := ⟨m • f.toLp⟩; zsmul m f := ⟨m • f.toLp⟩
  add_assoc _ _ _ := BallDirichletSpace.ext (add_assoc _ _ _)
  zero_add _ := BallDirichletSpace.ext (zero_add _)
  add_zero _ := BallDirichletSpace.ext (add_zero _)
  nsmul_zero _ := BallDirichletSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := BallDirichletSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := BallDirichletSpace.ext (zero_zsmul _)
  zsmul_succ' _ _ := BallDirichletSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := BallDirichletSpace.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := BallDirichletSpace.ext (neg_add_cancel _)
  add_comm _ _ := BallDirichletSpace.ext (add_comm _ _)

noncomputable instance : SMul ℂ (BallDirichletSpace n α) where smul c f := ⟨c • f.toLp⟩

noncomputable instance : Module ℂ (BallDirichletSpace n α) where
  one_smul _ := BallDirichletSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := BallDirichletSpace.ext (mul_smul _ _ _)
  smul_zero _ := BallDirichletSpace.ext (smul_zero _)
  smul_add _ _ _ := BallDirichletSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := BallDirichletSpace.ext (add_smul _ _ _)
  zero_smul _ := BallDirichletSpace.ext (zero_smul ℂ _)

@[simp] theorem toLp_add (f g : BallDirichletSpace n α) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_zero : (0 : BallDirichletSpace n α).toLp = 0 := rfl
@[simp] theorem toLp_neg (f : BallDirichletSpace n α) : (-f).toLp = -f.toLp := rfl
@[simp] theorem toLp_sub (f g : BallDirichletSpace n α) : (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul (c : ℂ) (f : BallDirichletSpace n α) : (c • f).toLp = c • f.toLp := rfl

/-- Bundled additive equivalence between `BallDirichletSpace n α` and the underlying `lp` space. -/
noncomputable def toLpAddEquiv (n : ℕ) (α : ℝ) :
    BallDirichletSpace n α ≃+ lp (fun _ : Fin n → ℕ ↦ ℂ) 2 where
  toFun := BallDirichletSpace.toLp; invFun x := ⟨x⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

noncomputable instance : NormedAddCommGroup (BallDirichletSpace n α) :=
  NormedAddCommGroup.induced _ _ (toLpAddEquiv n α) (AddEquiv.injective _)
@[simp] theorem norm_toLp (f : BallDirichletSpace n α) : ‖f.toLp‖ = ‖f‖ := rfl
noncomputable instance : Inner ℂ (BallDirichletSpace n α) where inner f g := inner ℂ f.toLp g.toLp
noncomputable instance : InnerProductSpace ℂ (BallDirichletSpace n α) where
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner f.toLp
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) f.toLp g.toLp
  add_left f₁ f₂ g := inner_add_left f₁.toLp f₂.toLp g.toLp
  smul_left f g c := inner_smul_left f.toLp g.toLp c; norm_smul_le c f := norm_smul_le c f.toLp
noncomputable instance : NormedSpace ℂ (BallDirichletSpace n α) := InnerProductSpace.toNormedSpace
@[simp] theorem inner_toLp (f g : BallDirichletSpace n α) :
    inner ℂ f.toLp g.toLp = inner ℂ f g := rfl
theorem isometry_toLp : Isometry (BallDirichletSpace.toLp (n := n) (α := α)) := fun _ _ ↦ rfl
instance : CompleteSpace (BallDirichletSpace n α) :=
  (completeSpace_congr (e := (toLpAddEquiv n α).toEquiv)
    isometry_toLp.isUniformEmbedding).mpr inferInstance
private lemma summable_norm_sq_of_memℓp {g : (Fin n → ℕ) → ℂ} (hg : Memℓp g 2) :
    Summable fun k ↦ ‖g k‖ ^ 2 := by simpa using hg.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
private lemma ofReal_sqrt_weight_ne_zero (hn : 1 ≤ n) (α : ℝ) (k : Fin n → ℕ) :
    (((Real.sqrt (ballDirichletWeight n α k) : ℝ) : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ballDirichletWeight_pos hn α k)).ne'
private lemma sqrt_div_mul_sqrt_complex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (((Real.sqrt (a / b) : ℝ) : ℂ)) * (((Real.sqrt b : ℝ) : ℂ)) = (((Real.sqrt a : ℝ) : ℂ)) := by
  exact_mod_cast (by rw [← Real.sqrt_mul (div_nonneg ha hb.le), div_mul_cancel₀ _ hb.ne'] :
    Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a)
theorem norm_sq_eq_tsum_toLp (f : BallDirichletSpace n α) : ‖f‖ ^ 2 = ∑' k, ‖f.toLp k‖ ^ 2 := by
  simpa [norm_toLp] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f.toLp

/-- The $k$-th Taylor coefficient $\hat{f}(k) = f_{\ell^2}(k) / \sqrt{w_\alpha(k)}$ of
`f : BallDirichletSpace n α`. -/
noncomputable def coeff (f : BallDirichletSpace n α) (k : Fin n → ℕ) : ℂ :=
  f.toLp k / ((Real.sqrt (ballDirichletWeight n α k) : ℝ) : ℂ)

/-- Parseval identity expressing `‖f‖ ^ 2` as the weighted $\ell^2$ sum of Taylor coefficients
for `1 ≤ n`. -/
theorem norm_sq_eq_tsum (hn : 1 ≤ n) (f : BallDirichletSpace n α) :
    ‖f‖ ^ 2 = ∑' k, ballDirichletWeight n α k * ‖f.coeff k‖ ^ 2 := by
  rw [norm_sq_eq_tsum_toLp]; refine tsum_congr fun k ↦ ?_
  have hw : 0 < ballDirichletWeight n α k := ballDirichletWeight_pos hn α k
  simp only [coeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hw.le]; field_simp [hw.ne']

end Hilbert

/-! ### Multivariate Polynomial Embedding -/

private lemma coeff_symm_eq_zero_of_notMem_image {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    {k : Fin n → ℕ} (hk : k ∉ p.support.image Finsupp.equivFunOnFinite) :
    p.coeff (Finsupp.equivFunOnFinite.symm k) = 0 :=
  MvPolynomial.notMem_support_iff.mp fun hmem ↦
    hk (Finset.mem_image.mpr ⟨_, hmem, Equiv.apply_symm_apply _ _⟩)

/-- Weighted Taylor coefficient sequence associated to a multivariate polynomial. -/
noncomputable def polySeq (n : ℕ) (α : ℝ) (p : MvPolynomial (Fin n) ℂ) (k : Fin n → ℕ) : ℂ :=
  ((Real.sqrt (ballDirichletWeight n α k) : ℝ) : ℂ) * p.coeff (Finsupp.equivFunOnFinite.symm k)

theorem polySeq_memℓp (n : ℕ) (α : ℝ) (p : MvPolynomial (Fin n) ℂ) : Memℓp (polySeq n α p) 2 :=
  memℓp_gen (summable_of_ne_finset_zero (s := p.support.image Finsupp.equivFunOnFinite)
    fun k hk ↦ by simp [polySeq, coeff_symm_eq_zero_of_notMem_image p hk])

/-- Canonical linear embedding of `MvPolynomial (Fin n) ℂ` into `BallDirichletSpace n α`. -/
noncomputable def ofMvPolynomial (n : ℕ) (α : ℝ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] BallDirichletSpace n α where
  toFun p := ⟨⟨polySeq n α p, polySeq_memℓp n α p⟩⟩
  map_add' p q := BallDirichletSpace.ext (lp.ext (funext fun k ↦ by
    have hc : (p + q).coeff = p.coeff + q.coeff := AddMonoidAlgebra.coeff_add p q
    simp only [toLp_add, add_apply, lp.coe_mk, polySeq, hc]; ring))
  map_smul' c p := BallDirichletSpace.ext (lp.ext (funext fun k ↦ by
    have hc : (c • p).coeff = c • p.coeff := AddMonoidAlgebra.coeff_smul c p
    simp only [RingHom.id_apply, toLp_smul, smul_apply, lp.coe_mk, polySeq, hc, smul_eq_mul]
    ring))

@[simp] theorem toLp_ofMvPolynomial (n : ℕ) (α : ℝ) (p : MvPolynomial (Fin n) ℂ)
    (k : Fin n → ℕ) : (ofMvPolynomial n α p).toLp k = polySeq n α p k := rfl

/-- Taylor coefficients of an embedded multivariate polynomial for `1 ≤ n`. -/
theorem coeff_ofMvPolynomial {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (p : MvPolynomial (Fin n) ℂ)
    (k : Fin n → ℕ) :
    (ofMvPolynomial n α p).coeff k = p.coeff (Finsupp.equivFunOnFinite.symm k) := by
  simp [coeff, toLp_ofMvPolynomial, polySeq,
    mul_div_cancel_left₀ _ (ofReal_sqrt_weight_ne_zero hn α k)]

/-- Injectivity of `BallDirichletSpace.ofMvPolynomial` for `1 ≤ n`. -/
theorem ofMvPolynomial_injective {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    Function.Injective (ofMvPolynomial n α) := fun p q hpq ↦ MvPolynomial.ext p q fun d ↦ by
  simpa [coeff_ofMvPolynomial hn] using congr_arg (fun f ↦ f.coeff (Finsupp.equivFunOnFinite d)) hpq

/-- Density of multivariate polynomials in `BallDirichletSpace n α` for `1 ≤ n`. -/
theorem denseRange_ofMvPolynomial {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    DenseRange (ofMvPolynomial n α) := by
  rw [Metric.denseRange_iff]; intro f ε hε
  have hsum : Summable fun k ↦ ‖f.toLp k‖ ^ 2 := summable_norm_sq_of_memℓp (lp.memℓp f.toLp)
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_nhds.mp hsum.hasSum (ε ^ 2) (sq_pos_of_pos hε)).exists
  dsimp only at hs₀
  let p : MvPolynomial (Fin n) ℂ :=
    ∑ k ∈ s₀, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) (f.coeff k)
  refine ⟨p, ?_⟩; rw [dist_eq_norm]
  have hdiff_sq : ‖ofMvPolynomial n α p - f‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum_toLp]
    simp_rw [(fun k ↦ by
      have hp_k : (ofMvPolynomial n α p).toLp k = if k ∈ s₀ then f.toLp k else 0 := by
        simp only [toLp_ofMvPolynomial, polySeq, p, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_monomial, Finset.sum_ite_eq, (Equiv.injective _).eq_iff]
        split_ifs with hk
        · simp [coeff, mul_div_cancel₀ _ (ofReal_sqrt_weight_ne_zero hn α k)]
        · simp
      simp only [toLp_sub, sub_apply, hp_k]; split_ifs <;> simp :
      ∀ k, ‖(ofMvPolynomial n α p - f).toLp k‖ ^ 2 = if k ∈ s₀ then 0 else ‖f.toLp k‖ ^ 2)]
    have hcompl : (∑' k, if k ∈ s₀ then (0 : ℝ) else ‖f.toLp k‖ ^ 2) =
        (∑' k, ‖f.toLp k‖ ^ 2) - ∑ k ∈ s₀, ‖f.toLp k‖ ^ 2 := by
      rw [← hsum.sum_add_tsum_compl (s := s₀)]
      have htsum_compl : (∑' k : ↑(s₀ : Set (Fin n → ℕ))ᶜ, ‖f.toLp k.val‖ ^ 2) =
          ∑' k, if k ∈ s₀ then (0 : ℝ) else ‖f.toLp k‖ ^ 2 := by
        simpa [Set.indicator] using tsum_subtype (s₀ : Set (Fin n → ℕ))ᶜ (fun k ↦ ‖f.toLp k‖ ^ 2)
      linarith
    have hdist : dist (∑ k ∈ s₀, ‖f.toLp k‖ ^ 2) (∑' k, ‖f.toLp k‖ ^ 2) =
        (∑' k, ‖f.toLp k‖ ^ 2) - ∑ k ∈ s₀, ‖f.toLp k‖ ^ 2 := by
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum s₀ fun _ _ ↦ sq_nonneg _))]
    linarith
  rw [norm_sub_rev]; nlinarith [norm_nonneg (ofMvPolynomial n α p - f)]

/-! ### Coordinate Shifts, Polynomial Multipliers, and Cyclicity -/

/-- Underlying shifted weighted sequence for multiplication by the $i$-th coordinate $z_i$. -/
noncomputable def shiftFun (n : ℕ) (α : ℝ) (i : Fin n) (f : BallDirichletSpace n α)
    (k : Fin n → ℕ) : ℂ :=
  if k i = 0 then 0 else
    ((Real.sqrt (ballDirichletWeight n α k /
      ballDirichletWeight n α (Function.update k i (k i - 1))) : ℝ) : ℂ) *
      f.toLp (Function.update k i (k i - 1))

theorem shiftFun_norm_sq_le {n : ℕ} (α : ℝ) (i : Fin n) (f : BallDirichletSpace n α)
    (m : Fin n → ℕ) :
    ‖shiftFun n α i f (m + Pi.single i 1)‖ ^ 2 ≤ (2 : ℝ) ^ (|α| + 1) * ‖f.toLp m‖ ^ 2 := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i); set e : Fin n → ℕ := Pi.single i 1
  have hupd : Function.update (m + e) i ((m + e) i - 1) = m := by
    ext j; by_cases hji : j = i; · subst hji; simp [e]
    · simp [e, hji]
  simp only [shiftFun, show (m + e) i ≠ 0 by simp [e], ↓reduceIte, hupd, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  have hw0 : 0 < ballDirichletWeight n α m := ballDirichletWeight_pos hn α m
  rw [Real.sq_sqrt (div_nonneg (ballDirichletWeight_pos hn α _).le hw0.le)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hw0).mpr (ballDirichletWeight_add_single_le hn α m i)) (sq_nonneg _)

theorem shiftFun_sum_le (n : ℕ) (α : ℝ) (i : Fin n) (f : BallDirichletSpace n α)
    (s : Finset (Fin n → ℕ)) :
    ∑ k ∈ s, ‖shiftFun n α i f k‖ ^ 2 ≤ (2 : ℝ) ^ (|α| + 1) * ‖f‖ ^ 2 := by
  have hsum_f : Summable fun m ↦ ‖f.toLp m‖ ^ 2 := summable_norm_sq_of_memℓp (lp.memℓp f.toLp)
  let t : Finset (Fin n → ℕ) :=
    (s.filter (fun k ↦ k i ≠ 0)).image (fun k ↦ Function.update k i (k i - 1))
  calc ∑ k ∈ s, ‖shiftFun n α i f k‖ ^ 2
      ≤ ∑ m ∈ t, (2 : ℝ) ^ (|α| + 1) * ‖f.toLp m‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun k ↦ k i ≠ 0), add_comm,
          Finset.sum_eq_zero (fun k hk ↦ by
            simp [shiftFun, Classical.not_not.mp (Finset.mem_filter.mp hk).2]),
          zero_add, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            have h1 : k₁ i ≠ 0 := (Finset.mem_filter.mp hk₁).2
            have h2 : k₂ i ≠ 0 := (Finset.mem_filter.mp hk₂).2
            ext j; by_cases hji : j = i
            · subst hji; have hval := congr_fun heq j; simp only [Function.update_self] at hval
              omega
            · simpa [Function.update_of_ne hji] using congr_fun heq j)]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hki : k i ≠ 0 := (Finset.mem_filter.mp hk).2
        have hk_eq : Function.update k i (k i - 1) + Pi.single i 1 = k := by
          ext j; by_cases hji : j = i
          · subst hji; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
          · simp [hji]
        exact (congr_arg (fun u ↦ ‖shiftFun n α i f u‖ ^ 2) hk_eq.symm).trans_le
          (shiftFun_norm_sq_le α i f _)
    _ = (2 : ℝ) ^ (|α| + 1) * ∑ m ∈ t, ‖f.toLp m‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (|α| + 1) * ∑' m, ‖f.toLp m‖ ^ 2 := by
        gcongr; exact hsum_f.sum_le_tsum t fun _ _ ↦ sq_nonneg _
    _ = (2 : ℝ) ^ (|α| + 1) * ‖f‖ ^ 2 := by rw [norm_sq_eq_tsum_toLp]

theorem shiftFun_memℓp (n : ℕ) (α : ℝ) (i : Fin n) (f : BallDirichletSpace n α) :
    Memℓp (shiftFun n α i f) 2 :=
  memℓp_gen' (C := (2 : ℝ) ^ (|α| + 1) * ‖f‖ ^ 2) fun s ↦ by simpa using shiftFun_sum_le n α i f s

/-- The bounded coordinate shift operator $f \mapsto z_i f$ on `BallDirichletSpace n α`. -/
noncomputable def shift (n : ℕ) (α : ℝ) (i : Fin n) :
    BallDirichletSpace n α →L[ℂ] BallDirichletSpace n α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨⟨shiftFun n α i f, shiftFun_memℓp n α i f⟩⟩
      map_add' := fun f g ↦ BallDirichletSpace.ext (lp.ext (funext fun k ↦ by
        simp only [toLp_add, add_apply, lp.coe_mk, shiftFun]
        by_cases hki : k i = 0 <;> simp [hki, mul_add]))
      map_smul' := fun c f ↦ BallDirichletSpace.ext (lp.ext (funext fun k ↦ by
        simp only [RingHom.id_apply, toLp_smul, smul_apply, lp.coe_mk, shiftFun]
        by_cases hki : k i = 0 <;> simp [hki, smul_eq_mul]; ring)) }
    (Real.sqrt ((2 : ℝ) ^ (|α| + 1))) (fun f ↦ by
      let Sf : BallDirichletSpace n α := ⟨⟨shiftFun n α i f, shiftFun_memℓp n α i f⟩⟩
      have htsum := (summable_norm_sq_of_memℓp (shiftFun_memℓp n α i f)).tsum_le_of_sum_le
        (shiftFun_sum_le n α i f)
      have hsq : ‖Sf‖ ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ (|α| + 1)) * ‖f‖) ^ 2 := by
        rw [norm_sq_eq_tsum_toLp, mul_pow, Real.sq_sqrt (by positivity)]; exact htsum
      change ‖Sf‖ ≤ Real.sqrt ((2 : ℝ) ^ (|α| + 1)) * ‖f‖
      nlinarith [norm_nonneg Sf,
        mul_nonneg (Real.sqrt_nonneg ((2 : ℝ) ^ (|α| + 1))) (norm_nonneg f)])

/-- Intertwining of `BallDirichletSpace.shift` with multiplication by `MvPolynomial.X i`
for `1 ≤ n`. -/
theorem shift_ofMvPolynomial {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (i : Fin n)
    (p : MvPolynomial (Fin n) ℂ) :
    shift n α i (ofMvPolynomial n α p) = ofMvPolynomial n α (MvPolynomial.X i * p) := by
  apply BallDirichletSpace.ext; ext k
  simp only [shift, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, lp.coe_mk,
    shiftFun, toLp_ofMvPolynomial, polySeq, MvPolynomial.coeff_X_mul']
  by_cases hki : k i = 0; · simp [hki]
  · have hmem : i ∈ (Finsupp.equivFunOnFinite.symm k).support := by simp [hki]
    have hsub : Finsupp.equivFunOnFinite.symm k - Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm (Function.update k i (k i - 1)) := by
      ext j; by_cases hji : j = i; · subst hji; simp
      · simp [hji]
    simp only [hki, ↓reduceIte, hmem, hsub]
    linear_combination p.coeff (Finsupp.equivFunOnFinite.symm (Function.update k i (k i - 1))) *
      sqrt_div_mul_sqrt_complex (ballDirichletWeight_pos hn α k).le
        (ballDirichletWeight_pos hn α (Function.update k i (k i - 1)))

/-- Continuous linear multiplier operator on `BallDirichletSpace n α` induced by a multivariate
polynomial `q : MvPolynomial (Fin n) ℂ`. -/
noncomputable def mulMvPolynomial {n : ℕ} {α : ℝ} (q : MvPolynomial (Fin n) ℂ) :
    BallDirichletSpace n α →L[ℂ] BallDirichletSpace n α :=
  ∑ d ∈ q.support, q.coeff d • ((List.finRange n).map fun i ↦ shift n α i ^ d i).prod

private lemma shift_pow_ofMvPolynomial {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (i : Fin n) (m : ℕ)
    (p : MvPolynomial (Fin n) ℂ) :
    (shift n α i ^ m) (ofMvPolynomial n α p) = ofMvPolynomial n α (MvPolynomial.X i ^ m * p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shift_ofMvPolynomial hn, pow_succ', mul_assoc]

private lemma list_prod_shift_ofMvPolynomial {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (l : List (Fin n))
    (d : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℂ) :
    ((l.map fun i ↦ shift n α i ^ d i).prod) (ofMvPolynomial n α p) =
      ofMvPolynomial n α (((l.map fun i ↦ MvPolynomial.X i ^ d i).prod) * p) := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, shift_pow_ofMvPolynomial hn,
      mul_assoc]

/-- Intertwining of `BallDirichletSpace.mulMvPolynomial` with polynomial multiplication
for `1 ≤ n`. -/
theorem mulMvPolynomial_ofMvPolynomial {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (q p : MvPolynomial (Fin n) ℂ) :
    mulMvPolynomial q (ofMvPolynomial n α p) = ofMvPolynomial n α (q * p) := by
  unfold mulMvPolynomial; simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun d _ ↦ ?_, ← map_sum (ofMvPolynomial n α),
    ← Finset.sum_mul, ← MvPolynomial.as_sum]
  rw [list_prod_shift_ofMvPolynomial hn, ← Fin.prod_univ_def, ← map_smul,
    MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.monomial_eq, Finsupp.prod,
    ← Finset.prod_subset (s₁ := d.support) (s₂ := Finset.univ) (Finset.subset_univ _)
      fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]]

/-- Closed polynomial-invariant subspace generated by `f : BallDirichletSpace n α`. -/
noncomputable def closedInvariantSubspace {n : ℕ} {α : ℝ} (f : BallDirichletSpace n α) :
    Submodule ℂ (BallDirichletSpace n α) :=
  (Submodule.span ℂ {g | ∃ q : MvPolynomial (Fin n) ℂ, g = mulMvPolynomial q f}).topologicalClosure

/-- Cyclicity predicate asserting that polynomial multiples of `f` are dense in
`BallDirichletSpace n α`. -/
def IsCyclic {n : ℕ} {α : ℝ} (f : BallDirichletSpace n α) : Prop := closedInvariantSubspace f = ⊤

/-- Definitional unfolding of `BallDirichletSpace.IsCyclic`. -/
theorem isCyclic_def {n : ℕ} {α : ℝ} (f : BallDirichletSpace n α) :
    IsCyclic f = (closedInvariantSubspace f = ⊤) := rfl

/-- Characterization of `BallDirichletSpace.IsCyclic`. -/
@[simp] theorem isCyclic_iff {n : ℕ} {α : ℝ} {f : BallDirichletSpace n α} :
    IsCyclic f ↔ closedInvariantSubspace f = ⊤ := Iff.rfl

/-- The constant function `1` is cyclic in `BallDirichletSpace n α` for `1 ≤ n`. -/
theorem isCyclic_one {n : ℕ} (hn : 1 ≤ n) (α : ℝ) : IsCyclic (ofMvPolynomial n α 1) := by
  rw [isCyclic_iff, eq_top_iff]; intro f _
  rw [closedInvariantSubspace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine closure_mono ?_ (denseRange_ofMvPolynomial hn α f); rintro _ ⟨q, rfl⟩
  refine Submodule.subset_span ⟨q, ?_⟩; rw [mulMvPolynomial_ofMvPolynomial hn, mul_one]

/-- Cyclicity of a polynomial persists when decreasing the weight parameter from `α₂` to `α₁ ≤ α₂`
for `1 ≤ n`. -/
theorem IsCyclic.of_le_alpha {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    {p : MvPolynomial (Fin n) ℂ} (hcyc : IsCyclic (ofMvPolynomial n α₂ p)) :
    IsCyclic (ofMvPolynomial n α₁ p) := by
  let ιFun : BallDirichletSpace n α₂ → (Fin n → ℕ) → ℂ := fun f k ↦
    ((Real.sqrt (ballDirichletWeight n α₁ k / ballDirichletWeight n α₂ k) : ℝ) : ℂ) * f.toLp k
  have hι_sum : ∀ (f : BallDirichletSpace n α₂) (s : Finset (Fin n → ℕ)),
      ∑ k ∈ s, ‖ιFun f k‖ ^ 2 ≤ ‖f‖ ^ 2 := fun f s ↦ by
    have hle : ∑ k ∈ s, ‖ιFun f k‖ ^ 2 ≤ ∑ k ∈ s, ‖f.toLp k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
      have hw1 : 0 ≤ ballDirichletWeight n α₁ k := (ballDirichletWeight_pos hn α₁ k).le
      have hw2 : 0 < ballDirichletWeight n α₂ k := ballDirichletWeight_pos hn α₂ k
      have hrat := (div_le_one hw2).mpr (ballDirichletWeight_mono_alpha hn hα k)
      simp only [ιFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (div_nonneg hw1 hw2.le)]; nlinarith [sq_nonneg ‖f.toLp k‖]
    exact hle.trans (((summable_norm_sq_of_memℓp (lp.memℓp f.toLp)).sum_le_tsum s
      fun _ _ ↦ sq_nonneg _).trans_eq (norm_sq_eq_tsum_toLp f).symm)
  have hι_mem : ∀ f : BallDirichletSpace n α₂, Memℓp (ιFun f) 2 := fun f ↦
    memℓp_gen' (C := ‖f‖ ^ 2) fun s ↦ by simpa using hι_sum f s
  let ι : BallDirichletSpace n α₂ →L[ℂ] BallDirichletSpace n α₁ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨⟨ιFun f, hι_mem f⟩⟩
        map_add' := fun f g ↦ BallDirichletSpace.ext (lp.ext (funext fun k ↦ by
          simp only [toLp_add, add_apply, lp.coe_mk, ιFun]; ring))
        map_smul' := fun c f ↦ BallDirichletSpace.ext (lp.ext (funext fun k ↦ by
          simp only [toLp_smul, smul_apply, lp.coe_mk, ιFun, RingHom.id_apply, smul_eq_mul]
          ring)) } 1 (fun f ↦ by
        let ιf : BallDirichletSpace n α₁ := ⟨⟨ιFun f, hι_mem f⟩⟩
        have htsum := (summable_norm_sq_of_memℓp (hι_mem f)).tsum_le_of_sum_le (hι_sum f)
        have hsq : ‖ιf‖ ^ 2 ≤ (1 * ‖f‖) ^ 2 := by rw [norm_sq_eq_tsum_toLp, one_mul]; exact htsum
        change ‖ιf‖ ≤ 1 * ‖f‖; nlinarith [norm_nonneg ιf, norm_nonneg f])
  have hι_poly : ∀ r : MvPolynomial (Fin n) ℂ,
      ι (ofMvPolynomial n α₂ r) = ofMvPolynomial n α₁ r := by
    intro r; apply BallDirichletSpace.ext; ext k
    simp only [ι, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, lp.coe_mk, ιFun,
      toLp_ofMvPolynomial, polySeq]
    linear_combination r.coeff (Finsupp.equivFunOnFinite.symm k) *
      sqrt_div_mul_sqrt_complex (ballDirichletWeight_pos hn α₁ k).le
        (ballDirichletWeight_pos hn α₂ k)
  rw [isCyclic_iff, eq_top_iff] at hcyc ⊢; intro f _
  let S2 : Submodule ℂ (BallDirichletSpace n α₂) :=
    Submodule.span ℂ
      {g | ∃ q : MvPolynomial (Fin n) ℂ, g = mulMvPolynomial q (ofMvPolynomial n α₂ p)}
  let T1 : Submodule ℂ (BallDirichletSpace n α₁) :=
    (Submodule.span ℂ {g | ∃ q : MvPolynomial (Fin n) ℂ,
      g = mulMvPolynomial q (ofMvPolynomial n α₁ p)}).topologicalClosure
  have hmap : Submodule.map ι.toLinearMap S2.topologicalClosure ≤ T1 :=
    Submodule.map_le_iff_le_comap.mpr (Submodule.topologicalClosure_minimal (s := S2)
      (Submodule.span_le.mpr fun _ hg ↦ by
        rcases hg with ⟨q, rfl⟩; change ι (mulMvPolynomial q (ofMvPolynomial n α₂ p)) ∈ T1
        rw [mulMvPolynomial_ofMvPolynomial hn, hι_poly, ← mulMvPolynomial_ofMvPolynomial hn]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨q, rfl⟩))
      (isClosed_closure.preimage ι.continuous))
  have hrange_le : Set.range (ofMvPolynomial n α₁) ⊆ (T1 : Set (BallDirichletSpace n α₁)) := by
    rintro _ ⟨r, rfl⟩; rw [← hι_poly r]; exact hmap (Submodule.mem_map_of_mem (hcyc trivial))
  change f ∈ T1; rw [← SetLike.mem_coe]
  have hcl : IsClosed (T1 : Set (BallDirichletSpace n α₁)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← hcl.closure_eq]
  exact closure_mono hrange_le (denseRange_ofMvPolynomial hn α₁ f)

/-! ### Reproducing Kernels and Non-Cyclicity Criteria -/

private lemma inv_ballDirichletWeight_eq {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : Fin n → ℕ) :
    (ballDirichletWeight n α k)⁻¹ =
      ((n + ∑ i, k i : ℝ) ^ (-α)) * (Nat.choose (n - 1 + ∑ i, k i) (∑ i, k i) : ℝ) *
        (Nat.multinomial Finset.univ k : ℝ) := by
  set m : ℕ := ∑ i, k i; set P : ℝ := ∏ i, ((k i).factorial : ℝ)
  have hbase : (0 : ℝ) < (n + m : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
  have hfac_n : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_k : (0 : ℝ) < P := Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hchoose : (Nat.choose (n - 1 + m) m : ℝ) * (m.factorial : ℝ) * ((n - 1).factorial : ℝ) =
      ((n - 1 + m).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m (n - 1))
    rw [show n - 1 + m - m = n - 1 by omega] at hnat; exact_mod_cast hnat
  have hmult : (Nat.multinomial Finset.univ k : ℝ) * P = (m.factorial : ℝ) := by
    dsimp [P]; exact_mod_cast (by rw [mul_comm]; exact Nat.multinomial_spec Finset.univ k :
      Nat.multinomial Finset.univ k * ∏ i, (k i).factorial = m.factorial)
  rw [ballDirichletWeight_def]
  change (((n + m : ℝ) ^ α) * (((n - 1).factorial * ∏ i, (k i).factorial : ℕ) : ℝ) /
      (((n - 1 + m).factorial : ℕ) : ℝ))⁻¹ = _
  rw [Nat.cast_mul, Nat.cast_prod]
  change (((n + m : ℝ) ^ α) * (((n - 1).factorial : ℝ) * P) / ((n - 1 + m).factorial : ℝ))⁻¹ = _
  rw [inv_div, div_eq_iff (mul_ne_zero (Real.rpow_pos_of_pos hbase α).ne'
    (mul_ne_zero hfac_n.ne' hfac_k.ne')), ← hchoose, ← hmult,
    show (n + m : ℝ) ^ (-α) = ((n + m : ℝ) ^ α)⁻¹ by rw [Real.rpow_neg hbase.le]]
  field_simp [(Real.rpow_pos_of_pos hbase α).ne']

private lemma sum_piAntidiag_inv_weight_mul_prod_complex {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (a : Fin n → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.piAntidiag Finset.univ m,
        (((ballDirichletWeight n α k)⁻¹ : ℝ) : ℂ) * ∏ i, a i ^ k i =
      ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) * (∑ i, a i) ^ m := by
  have hsum : ∑ k ∈ Finset.piAntidiag Finset.univ m,
      (((ballDirichletWeight n α k)⁻¹ : ℝ) : ℂ) * ∏ i, a i ^ k i =
      ∑ k ∈ Finset.piAntidiag Finset.univ m,
        ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) *
          ((Nat.multinomial Finset.univ k : ℂ) * ∏ i, a i ^ k i) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [inv_ballDirichletWeight_eq hn α k, (Finset.mem_piAntidiag.mp hk).1]; push_cast; ring
  rw [hsum, ← Finset.mul_sum, Finset.sum_pow_eq_sum_piAntidiag]

private lemma sum_piAntidiag_inv_weight_mul_prod_real {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (a : Fin n → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.piAntidiag Finset.univ m, (ballDirichletWeight n α k)⁻¹ * ∏ i, a i ^ k i =
      ((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * (∑ i, a i) ^ m := by
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_sum] using
    congr_arg Complex.re (sum_piAntidiag_inv_weight_mul_prod_complex hn α (fun i ↦ (a i : ℂ)) m)

private lemma summable_choose_rpow_mul_pow {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable fun m : ℕ ↦ ((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * ρ ^ m := by
  by_cases hρ_eq : ρ = 0
  · subst hρ_eq; exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hm)]
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ₀ (Ne.symm hρ_eq)
  set r₁ : ℝ := (ρ + 1) / 2; have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  let b : ℕ → ℝ := fun m ↦ ((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * ρ ^ m
  have hb_pos : ∀ m : ℕ, 0 < b m := fun m ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n + m)) _)
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left m (n - 1))))) (pow_pos hρ_pos m)
  have hratio_eq : ∀ m : ℕ, b (m + 1) / b m =
      (((n + (m + 1 : ℕ) : ℝ) / (n + m : ℝ)) ^ (-α)) * ((n + m : ℝ) / (m + 1 : ℝ)) * ρ := by
    intro m; have h1 : (0 : ℝ) < (n + m : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    have h2 : (0 : ℝ) < (n + (m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + (m + 1))
    have h3 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hch_nat : (m + 1) * Nat.choose (n - 1 + (m + 1)) (m + 1) =
        (n + m) * Nat.choose (n - 1 + m) m := by
      have hidx : n - 1 + (m + 1) = n + m := by omega
      have hidx2 : n + m = (n - 1 + m) + 1 := by omega
      have hf1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m + 1) (n - 1))
      have hf2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m (n - 1))
      have hfac1 : (n - 1 + (m + 1)).factorial = (n + m) * (n - 1 + m).factorial := by
        rw [hidx, hidx2, Nat.factorial_succ]
      rw [Nat.add_sub_cancel_right, Nat.factorial_succ m, hfac1] at hf1
      rw [Nat.add_sub_cancel_right] at hf2
      refine Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (n - 1))) ?_
      nlinarith [hf1, hf2]
    have hch : (Nat.choose (n - 1 + (m + 1)) (m + 1) : ℝ) =
        ((n + m : ℝ) / (m + 1 : ℝ)) * (Nat.choose (n - 1 + m) m : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff h3.ne', mul_comm _ ((m : ℝ) + 1)]; exact_mod_cast hch_nat
    have hch_ne : (Nat.choose (n - 1 + m) m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m (n - 1))).ne'
    dsimp only [b]; rw [pow_succ, hch, Real.div_rpow h2.le h1.le (-α)]
    field_simp [(hb_pos m).ne', h1.ne', h3.ne', hch_ne]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
  have htendsto : Tendsto (fun m : ℕ ↦ b (m + 1) / b m) atTop (nhds ρ) := by
    simp_rw [hratio_eq]
    have hlim1 : Tendsto (fun m : ℕ ↦ (n + (m + 1 : ℕ) : ℝ) / (n + m : ℝ)) atTop (nhds 1) := by
      simp_rw [fun m : ℕ ↦ show (n + (m + 1 : ℕ) : ℝ) / (n + m : ℝ) = 1 + 1 / (n + (m : ℝ)) by
        have hne : (n + (m : ℝ)) ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
        push_cast; field_simp [hne]; ring]
      have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + (n - 1) : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat (n - 1))
      have hsub' : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (n + (m : ℝ))) atTop (nhds 0) :=
        hsub.congr fun m ↦ by rw [Nat.cast_add, hn1]; ring_nf
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsub'
    have hlim1_pow := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hlim1
    simp only [Function.comp_def, Real.one_rpow] at hlim1_pow
    have hlim2 : Tendsto (fun m : ℕ ↦ (n + m : ℝ) / (m + 1 : ℝ)) atTop (nhds 1) := by
      simp_rw [fun m : ℕ ↦ show (n + m : ℝ) / (m + 1 : ℝ) = 1 + ((n - 1 : ℕ) : ℝ) / ((m : ℝ) + 1) by
        rw [hn1]; field_simp [(by positivity : ((m : ℝ) + 1) ≠ 0)]; ring]
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((n - 1 : ℕ) : ℝ))
    simpa using (hlim1_pow.mul hlim2).mul tendsto_const_nhds
  refine summable_of_ratio_norm_eventually_le hr₁_lt ?_
  filter_upwards [htendsto.eventually (Iio_mem_nhds (by dsimp [r₁]; linarith : ρ < r₁))] with m hm
  rw [Real.norm_of_nonneg (hb_pos (m + 1)).le, Real.norm_of_nonneg (hb_pos m).le,
    ← div_le_iff₀ (hb_pos m)]; exact hm.le

private def piAntidiagSigmaEquiv (n : ℕ) :
    (Σ m : ℕ, {k : Fin n → ℕ // k ∈ Finset.piAntidiag Finset.univ m}) ≃ (Fin n → ℕ) where
  toFun p := p.2.val; right_inv _ := rfl
  invFun k := ⟨∑ i, k i, ⟨k, Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩⟩
  left_inv p := by rcases p with ⟨_, ⟨_, hk⟩⟩; obtain ⟨rfl, _⟩ := Finset.mem_piAntidiag.mp hk; rfl

private lemma summable_of_piAntidiag_nonneg {n : ℕ} {f : (Fin n → ℕ) → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsum : Summable fun m : ℕ ↦ ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m, f k) :
    Summable f := by
  rw [← (piAntidiagSigmaEquiv n).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ hf _)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  refine hsum.congr fun m ↦ ?_
  rw [tsum_fintype]; exact (Finset.sum_attach (Finset.piAntidiag Finset.univ m) f).symm

private lemma tsum_of_piAntidiag_norm_bounded {n : ℕ} {g : (Fin n → ℕ) → ℂ}
    {f : (Fin n → ℕ) → ℝ} (hdom : ∀ k, ‖g k‖ ≤ f k)
    (hsum : Summable fun m : ℕ ↦ ∑ k ∈ Finset.piAntidiag Finset.univ m, f k) :
    Summable g ∧ ∑' k, g k = ∑' m : ℕ, ∑ k ∈ Finset.piAntidiag Finset.univ m, g k := by
  have hg_sum : Summable g := Summable.of_norm_bounded
    (summable_of_piAntidiag_nonneg (fun k ↦ (norm_nonneg (g k)).trans (hdom k)) hsum) hdom
  refine ⟨hg_sum, ?_⟩; rw [← (piAntidiagSigmaEquiv n).tsum_eq]
  refine ((piAntidiagSigmaEquiv n).summable_iff.mpr hg_sum).tsum_sigma.trans (tsum_congr fun m ↦ ?_)
  rw [tsum_fintype]; exact Finset.sum_attach (Finset.piAntidiag Finset.univ m) g

private lemma mem_closedInvariantSubspace_iff {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (p : MvPolynomial (Fin n) ℂ) (f : BallDirichletSpace n α) :
    f ∈ closedInvariantSubspace (ofMvPolynomial n α p) ↔
      ∀ ε : ℝ, 0 < ε → ∃ q : MvPolynomial (Fin n) ℂ,
        ‖f - mulMvPolynomial q (ofMvPolynomial n α p)‖ < ε := by
  have hspan : (Submodule.span ℂ
      {g | ∃ q : MvPolynomial (Fin n) ℂ, g = mulMvPolynomial q (ofMvPolynomial n α p)} :
        Set (BallDirichletSpace n α)) =
      {g | ∃ q : MvPolynomial (Fin n) ℂ, g = mulMvPolynomial q (ofMvPolynomial n α p)} := by
    ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ Submodule.subset_span hg⟩
    induction hg using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, by rw [mulMvPolynomial_ofMvPolynomial hn, zero_mul, map_zero]⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨qx, rfl⟩ := ihx; obtain ⟨qy, rfl⟩ := ihy
      exact ⟨qx + qy, by simp only [mulMvPolynomial_ofMvPolynomial hn, add_mul, map_add]⟩
    | smul c _ _ ihx =>
      obtain ⟨qx, rfl⟩ := ihx
      exact ⟨c • qx, by simp only [mulMvPolynomial_ofMvPolynomial hn, smul_mul_assoc, map_smul]⟩
  rw [closedInvariantSubspace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]; simp only [hspan, Set.mem_ofPred_eq, dist_eq_norm]
  exact ⟨fun h ε hε ↦ let ⟨_, ⟨q, rfl⟩, hd⟩ := h ε hε; ⟨q, hd⟩,
    fun h ε hε ↦ let ⟨q, hd⟩ := h ε hε; ⟨_, ⟨q, rfl⟩, hd⟩⟩

/-- Reproducing kernel sequence at `z₀ ∈ ℂ^n`. -/
private noncomputable def reproducingKernelSeq (n : ℕ) (α : ℝ)
    (z₀ : EuclideanSpace ℂ (Fin n)) (k : Fin n → ℕ) : ℂ :=
  (∏ i, (star (z₀.ofLp i)) ^ k i) / ((Real.sqrt (ballDirichletWeight n α k) : ℝ) : ℂ)

private lemma reproducingKernelSeq_memℓp {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Memℓp (reproducingKernelSeq n α z₀) 2 := by
  have hnorm_lt : ‖z₀‖ < 1 := by simpa using hz₀
  have hsum_coord : ∑ i : Fin n, ‖z₀.ofLp i‖ ^ 2 = ‖z₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine memℓp_gen ?_; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  simp_rw [(fun k : Fin n → ℕ ↦ by
    dsimp only [reproducingKernelSeq]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (ballDirichletWeight_pos hn α k).le, div_eq_inv_mul, norm_prod,
      ← Finset.prod_pow]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_pow, norm_star, ← pow_mul, mul_comm (k i) 2, pow_mul] :
    ∀ k : Fin n → ℕ, ‖reproducingKernelSeq n α z₀ k‖ ^ 2 =
      (ballDirichletWeight n α k)⁻¹ * ∏ i, (‖z₀.ofLp i‖ ^ 2) ^ k i)]
  refine summable_of_piAntidiag_nonneg (fun k ↦ mul_nonneg
    (inv_nonneg.mpr (ballDirichletWeight_pos hn α k).le)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (sq_nonneg _) _)) ?_
  simp_rw [sum_piAntidiag_inv_weight_mul_prod_real hn α (fun i ↦ ‖z₀.ofLp i‖ ^ 2), hsum_coord]
  exact summable_choose_rpow_mul_pow hn α (sq_nonneg ‖z₀‖) (by nlinarith [norm_nonneg z₀])

/-- Non-cyclicity of any polynomial vanishing at a point in the open unit ball (`1 ≤ n`). -/
theorem not_isCyclic_of_eval_eq_zero_ball {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {p : MvPolynomial (Fin n) ℂ} (hp : MvPolynomial.eval z₀.ofLp p = 0) :
    ¬ IsCyclic (ofMvPolynomial n α p) := by
  let rk : BallDirichletSpace n α :=
    ⟨⟨reproducingKernelSeq n α z₀, reproducingKernelSeq_memℓp hn α hz₀⟩⟩
  let Λ : BallDirichletSpace n α →L[ℂ] ℂ := innerSL ℂ rk
  have hΛ_poly : ∀ r : MvPolynomial (Fin n) ℂ,
      Λ (ofMvPolynomial n α r) = MvPolynomial.eval z₀.ofLp r := fun r ↦ by
    change inner ℂ rk (ofMvPolynomial n α r) = MvPolynomial.eval z₀.ofLp r
    rw [← inner_toLp, lp.inner_eq_tsum]; let s := r.support.image Finsupp.equivFunOnFinite
    have hsum : ∑ k ∈ s, inner ℂ (rk.toLp k) ((ofMvPolynomial n α r).toLp k) =
        ∑ k ∈ s, r.coeff (Finsupp.equivFunOnFinite.symm k) * ∏ i, z₀.ofLp i ^ k i :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [rk, lp.coe_mk, reproducingKernelSeq, toLp_ofMvPolynomial, polySeq]
        rw [RCLike.inner_apply, map_div₀, map_prod, Complex.conj_ofReal,
          mul_comm (((Real.sqrt (ballDirichletWeight n α k) : ℝ) : ℂ)), mul_assoc,
          mul_div_cancel₀ _ (ofReal_sqrt_weight_ne_zero hn α k)]
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
          rw [map_pow]; exact congr_arg (· ^ k i) (starRingEnd_self_apply (z₀.ofLp i))
    rw [tsum_eq_sum (s := s) (fun k hk ↦ by
      simp [toLp_ofMvPolynomial, polySeq, coeff_symm_eq_zero_of_notMem_image r hk]),
      hsum, Finset.sum_image Finsupp.equivFunOnFinite.injective.injOn, MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun d _ ↦ by simp
  intro hcyc
  have hker_closed : IsClosed (LinearMap.ker Λ.toLinearMap : Set (BallDirichletSpace n α)) :=
    isClosed_singleton.preimage Λ.continuous
  have hker_le : closedInvariantSubspace (ofMvPolynomial n α p) ≤ LinearMap.ker Λ.toLinearMap :=
    Submodule.topologicalClosure_minimal (s := _) (Submodule.span_le.mpr fun _ hg ↦ by
      rcases hg with ⟨q, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        mulMvPolynomial_ofMvPolynomial hn, hΛ_poly, map_mul, hp, mul_zero]) hker_closed
  have hzero : Λ (ofMvPolynomial n α 1) = 0 :=
    hker_le (by rw [isCyclic_iff] at hcyc; rw [hcyc]; trivial)
  rw [hΛ_poly, map_one] at hzero; exact one_ne_zero hzero

private lemma sum_range_succ_choose_add (d m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), Nat.choose (d + j) j) = Nat.choose (d + 1 + m) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, show d + 1 + (m + 1) = d + 1 + m + 1 by omega,
      show d + (m + 1) = d + 1 + m by omega, Nat.choose_succ_succ]
private def sigmaRangeEquivProd : (Σ m : ℕ, Finset.range (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val); invFun q :=
      ⟨q.1 + q.2, ⟨q.1, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv p := by rcases p with ⟨_, ⟨_, h⟩⟩; have := Finset.mem_range.mp h; ext <;> dsimp; omega
  right_inv q := by rcases q with ⟨_, _⟩; ext <;> dsimp; omega
private lemma tsum_choose_mul_pow_eq {d : ℕ} (hd : 1 ≤ d) {w : ℂ} (hw : ‖w‖ < 1) :
    ∑' m : ℕ, (Nat.choose (d - 1 + m) m : ℂ) * w ^ m = ((1 : ℂ) - w)⁻¹ ^ d := by
  induction d, hd using Nat.le_induction with
  | base => simp [tsum_geometric_of_norm_lt_one hw]
  | succ d hd ih =>
    let f : ℕ → ℂ := fun j ↦ (Nat.choose (d - 1 + j) j : ℂ) * w ^ j; let g : ℕ → ℂ := fun k ↦ w ^ k
    have hf_norm : Summable fun j ↦ ‖f j‖ :=
      (summable_choose_rpow_mul_pow hd 0 (norm_nonneg w) hw).congr fun j ↦ by simp [f, norm_pow]
    have hg_norm : Summable fun k ↦ ‖g k‖ := (summable_geometric_of_norm_lt_one hw).norm
    have hprod := tsum_mul_tsum_of_summable_norm hf_norm hg_norm
    have hsig : Summable fun p : Σ m : ℕ, Finset.range (m + 1) ↦
        f (sigmaRangeEquivProd p).1 * g (sigmaRangeEquivProd p).2 := by
      change Summable ((fun q : ℕ × ℕ ↦ f q.1 * g q.2) ∘ sigmaRangeEquivProd)
      rw [sigmaRangeEquivProd.summable_iff]; exact summable_mul_of_summable_norm hf_norm hg_norm
    have hreidx : ∑' p : ℕ × ℕ, f p.1 * g p.2 = ∑' m : ℕ, (Nat.choose (d + m) m : ℂ) * w ^ m := by
      rw [← sigmaRangeEquivProd.tsum_eq]; refine hsig.tsum_sigma.trans (tsum_congr fun m ↦ ?_)
      rw [tsum_fintype]
      have hfib : ∑ j : Finset.range (m + 1),
          f (sigmaRangeEquivProd ⟨m, j⟩).1 * g (sigmaRangeEquivProd ⟨m, j⟩).2 =
          ∑ j : Finset.range (m + 1), (Nat.choose (d - 1 + j.val) j.val : ℂ) * w ^ m :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [sigmaRangeEquivProd, f, g]; rw [mul_assoc, ← pow_add,
            Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.property))]
      rw [hfib, Finset.sum_coe_sort (Finset.range (m + 1))
        (fun j ↦ (Nat.choose (d - 1 + j) j : ℂ) * w ^ m), ← Finset.sum_mul]
      congr 1; have hch := sum_range_succ_choose_add (d - 1) m
      rw [Nat.sub_add_cancel hd] at hch; exact_mod_cast hch
    rw [ih, tsum_geometric_of_norm_lt_one hw, hreidx] at hprod; simpa [pow_succ] using hprod.symm
private lemma norm_one_sub_mul_ge {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 / 3 : ℝ) * ((1 - s) + ‖(1 : ℂ) - z‖) ≤ ‖(1 : ℂ) - (s : ℂ) * z‖ := by
  have h1 : 1 - s ≤ ‖(1 : ℂ) - (s : ℂ) * z‖ := by
    have hsn : ‖(s : ℂ) * z‖ ≤ s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀]; exact mul_le_of_le_one_right hs₀ hz
    have hsub := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * z); rw [norm_one] at hsub; linarith
  have htri := norm_sub_le ((1 : ℂ) - (s : ℂ) * z) (((1 - s : ℝ) : ℂ) * z)
  rw [← (by push_cast; ring : (1 : ℂ) - z = ((1 : ℂ) - (s : ℂ) * z) - (((1 - s : ℝ) : ℂ) * z)),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
  nlinarith [norm_nonneg z]
private lemma one_sub_exp_neg_ge_half {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have h1t : 0 < 1 + t := by linarith
  have ht2 : 0 < 1 - t / 2 := by linarith
  rw [Real.exp_neg]
  have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ h1t (by linarith [Real.add_one_le_exp t])
  have h2 : (1 - t / 2)⁻¹ ≤ 1 + t := by rw [inv_eq_one_div, div_le_iff₀ ht2]; nlinarith
  have hrat : (1 + t)⁻¹ ≤ 1 - t / 2 := by simpa [inv_inv] using inv_anti₀ (inv_pos.mpr ht2) h2
  linarith
private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h1 := (integrableOn_Ioi_comp_mul_left_iff (f := fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) 0
    hr).mpr (by simpa using Real.GammaIntegral_convergent ha)
  refine (h1.const_mul (r ^ (a - 1))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.mul_rpow hr.le ht.le]; field_simp [(Real.rpow_pos_of_pos hr (a - 1)).ne']
private lemma one_le_ker_const_mul_rieszSphereKernel {n : ℕ} {α δ : ℝ} (hαn : α ≤ (n : ℝ))
    (hδ₀ : 0 < δ) (hδ₂ : δ < 2) :
    1 ≤ ((2 : ℝ) ^ ((n : ℝ) - α) + (Real.log (Real.exp 1 / 2))⁻¹) *
      (rieszSphereKernel n α δ).toReal := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  set L₀ : ℝ := Real.log (Real.exp 1 / 2)
  have hL₀ : 0 < L₀ := Real.log_pos ((one_lt_div (by norm_num)).mpr hexp2)
  by_cases hαlt : α < (n : ℝ)
  · rw [rieszSphereKernel_of_lt hδ₀ hαlt, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ₀.le _)]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ₀ hδ₂.le (by linarith : α - (n : ℝ) ≤ 0))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) - α))
    rw [← Real.rpow_add (by norm_num), sub_add_sub_cancel', sub_self, Real.rpow_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right
      (by linarith [inv_pos.mpr hL₀] : (2 : ℝ) ^ ((n : ℝ) - α) ≤ (2 : ℝ) ^ ((n : ℝ) - α) + L₀⁻¹)
      (Real.rpow_nonneg hδ₀.le (α - (n : ℝ)))
    linarith
  · have hαeq : α = (n : ℝ) := le_antisymm hαn (not_lt.mp hαlt)
    rw [hαeq, rieszSphereKernel_of_eq hδ₀, sub_self, Real.rpow_zero,
      ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith)))]
    have hlog_ge : L₀ ≤ Real.log (Real.exp 1 / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ₀ hδ₂.le)
    have h1 : 1 ≤ L₀⁻¹ * Real.log (Real.exp 1 / δ) := by
      rw [inv_mul_eq_div, le_div_iff₀ hL₀]; linarith
    nlinarith [Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith : δ ≤ Real.exp 1))]
private lemma norm_tsum_choose_rpow_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : ℂ}, ‖z‖ < 1 →
      ‖∑' m : ℕ, ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) * z ^ m‖ ≤
        C * (rieszSphereKernel n α ‖(1 : ℂ) - z‖).toReal := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  let Cker1 : ℝ := (2 : ℝ) ^ ((n : ℝ) - α) + (Real.log (Real.exp 1 / 2))⁻¹
  have hL₀ : 0 < Real.log (Real.exp 1 / 2) := Real.log_pos ((one_lt_div (by norm_num)).mpr hexp2)
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C1 : ℝ := (3 / (1 - Real.exp (-1))) ^ n * (n : ℝ) ^ (-α) * Real.Gamma α
  let C2 : ℝ := (6 : ℝ) ^ n * α⁻¹ * Cker1
  let C3 : ℝ := if α < (n : ℝ) then ((n : ℝ) - α)⁻¹ * (2 : ℝ) ^ ((n : ℝ) - α) else 1
  let Ctot : ℝ := ((C1 * Cker1 + C2 + (6 : ℝ) ^ n * C3) / Real.Gamma α) + 1
  refine ⟨Ctot, by positivity, fun {z} hz ↦ ?_⟩
  have hz_ne : (1 : ℂ) - z ≠ 0 := fun h ↦ by
    rw [(sub_eq_zero.mp h).symm, norm_one] at hz; exact lt_irrefl 1 hz
  set δ : ℝ := ‖(1 : ℂ) - z‖; have hδ₀ : 0 < δ := norm_pos_iff.mpr hz_ne
  have hδ₂ : δ < 2 := by have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; linarith
  have hker_one : 1 ≤ Cker1 * (rieszSphereKernel n α δ).toReal :=
    one_le_ker_const_mul_rieszSphereKernel hαn hδ₀ hδ₂
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℕ → ℝ → ℂ := fun m t ↦ (((Nat.choose (n - 1 + m) m : ℝ) *
    (t ^ (α - 1) * Real.exp (-((n + m : ℝ) * t))) : ℝ) : ℂ) * z ^ m
  have hg_int : ∀ m : ℕ, Integrable (g m) μ₀ := fun m ↦
    (((integrableOn_rpow_mul_exp_neg_mul_Ioi hα₀ (by exact_mod_cast (by omega : 0 < n + m) :
      (0 : ℝ) < (n + m : ℝ))).const_mul _).ofReal).mul_const _
  have hγ_int : ∀ m : ℕ, ∫ t in Ioi 0, t ^ (α - 1) * Real.exp (-((n + m : ℝ) * t)) =
      ((n + m : ℝ) ^ (-α)) * Real.Gamma α := fun m ↦ by
    have hnm : (0 : ℝ) < (n + m : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα₀ hnm, one_div, Real.inv_rpow hnm.le,
      ← Real.rpow_neg hnm.le]
  have hg_lint : ∀ m : ℕ, ∫⁻ t, ‖g m t‖ₑ ∂μ₀ = ENNReal.ofReal (Real.Gamma α *
      (((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * ‖z‖ ^ m)) := fun m ↦ by
    have hnm : (0 : ℝ) < (n + m : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    rw [setLIntegral_congr_fun measurableSet_Ioi (f := fun t ↦ ‖g m t‖ₑ)
      (g := fun t ↦ ENNReal.ofReal ((Nat.choose (n - 1 + m) m : ℝ) *
        (t ^ (α - 1) * Real.exp (-((n + m : ℝ) * t))) * ‖z‖ ^ m)) (fun t ht ↦ by
        have ht0 : 0 ≤ t := ht.le; dsimp only [g]; rw [← ofReal_norm, norm_mul, Complex.norm_real,
          norm_pow, Real.norm_of_nonneg (by positivity)]),
      ← ofReal_integral_eq_lintegral_ofReal
        (((integrableOn_rpow_mul_exp_neg_mul_Ioi hα₀ hnm).const_mul _).mul_const _)
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
            have : 0 < t := ht; positivity),
      integral_mul_const, integral_const_mul, hγ_int m]; congr 1; ring
  have hlint_top : (∑' m : ℕ, ∫⁻ t, ‖g m t‖ₑ ∂μ₀) < ⊤ := by
    simp_rw [hg_lint]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_choose_rpow_mul_pow hn α (norm_nonneg z) hz).mul_left (Real.Gamma α))]
    exact ENNReal.ofReal_lt_top
  have htsum_eq : ∫ t, ∑' m : ℕ, g m t ∂μ₀ = ((Real.Gamma α : ℝ) : ℂ) * ∑' m : ℕ,
      ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) * z ^ m := by
    rw [integral_tsum (fun m ↦ (hg_int m).aestronglyMeasurable) hlint_top.ne, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hnm : (0 : ℝ) < (n + m : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
    dsimp only [g]; simp_rw [← Complex.ofRealCLM_apply]
    rw [integral_mul_const, Complex.ofRealCLM.integral_comp_comm
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi hα₀ hnm).const_mul _),
      integral_const_mul, hγ_int m]; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  let Φ : ℝ → ℂ := fun t ↦ (((t ^ (α - 1) * Real.exp (-((n : ℝ) * t)) : ℝ) : ℂ)) *
    ((1 : ℂ) - ((Real.exp (-t) : ℝ) : ℂ) * z)⁻¹ ^ n
  have hae_Φ : (fun t ↦ ∑' m : ℕ, g m t) =ᵐ[μ₀] Φ := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hw_lt : ‖((Real.exp (-t) : ℝ) : ℂ) * z‖ < 1 := by
      have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-t), norm_nonneg z]
    simp_rw [(fun m : ℕ ↦ by
      dsimp only [g]; rw [show Real.exp (-((n + m : ℝ) * t)) =
        Real.exp (-((n : ℝ) * t)) * Real.exp (-t) ^ m by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring, mul_pow]; push_cast; ring :
      ∀ m : ℕ, g m t = (((t ^ (α - 1) * Real.exp (-((n : ℝ) * t)) : ℝ) : ℂ)) *
        ((Nat.choose (n - 1 + m) m : ℂ) * (((Real.exp (-t) : ℝ) : ℂ) * z) ^ m)),
      tsum_mul_left, tsum_choose_mul_pow_eq hn hw_lt]; rfl
  have hΦ_int : Integrable Φ μ₀ :=
    Integrable.congr ⟨AEStronglyMeasurable.tsum fun m ↦ (hg_int m).aestronglyMeasurable,
      lt_of_le_of_lt ((lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
        (lintegral_tsum fun m ↦ (hg_int m).aestronglyMeasurable.eNorm)) hlint_top⟩ hae_Φ
  have hnorm_id : Real.Gamma α *
      ‖∑' m : ℕ, ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) * z ^ m‖ =
      ‖∫ t, Φ t ∂μ₀‖ := by
    have h1 := congr_arg norm (htsum_eq.symm.trans (integral_congr_ae hae_Φ))
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΓ.le] at h1
  have hbound_Ioi1 : ‖∫ t in Ioi 1, Φ t‖ ≤ C1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hint_g := (integrableOn_rpow_mul_exp_neg_mul_Ioi hα₀ hn_pos).const_mul
      ((3 / (1 - Real.exp (-1))) ^ n)
    calc ‖∫ t in Ioi 1, Φ t‖ ≤ ∫ t in Ioi 1, ‖Φ t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi 1, (3 / (1 - Real.exp (-1))) ^ n * (t ^ (α - 1) * Real.exp (-((n : ℝ) * t))) :=
          setIntegral_mono_on (IntegrableOn.mono_set hΦ_int (Ioi_subset_Ioi zero_le_one)).norm
            (IntegrableOn.mono_set hint_g (Ioi_subset_Ioi zero_le_one))
            measurableSet_Ioi fun t ht ↦ by
          have ht₀ : 0 < t := lt_trans zero_lt_one ht
          have hden : (1 - Real.exp (-1)) / 3 ≤ ‖(1 : ℂ) - ((Real.exp (-t) : ℝ) : ℂ) * z‖ := by
            have := norm_one_sub_mul_ge (Real.exp_pos (-t)).le
              (Real.exp_le_one_iff.mpr (by linarith)) hz.le
            have := Real.exp_le_exp.mpr (by linarith [show (1 : ℝ) < t from ht] : -t ≤ -1); linarith
          have hinv : ‖((1 : ℂ) - ((Real.exp (-t) : ℝ) : ℂ) * z)⁻¹‖ ≤ 3 / (1 - Real.exp (-1)) := by
            rw [norm_inv, inv_le_comm₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
            have : (3 / (1 - Real.exp (-1)))⁻¹ = (1 - Real.exp (-1)) / 3 := by field_simp
            linarith
          dsimp only [Φ]; rw [norm_mul, Complex.norm_real, norm_pow, mul_comm,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht₀.le _) (Real.exp_pos _).le)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hinv n) (by positivity)
      _ ≤ ∫ t in Ioi 0,
            (3 / (1 - Real.exp (-1))) ^ n * (t ^ (α - 1) * Real.exp (-((n : ℝ) * t))) :=
          setIntegral_mono_set hint_g (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
            have : 0 < t := ht; positivity) (Ioi_subset_Ioi zero_le_one).eventuallySubset
      _ = C1 := by rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα₀ hn_pos,
            one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]; dsimp [C1]; ring
  set δ₀ : ℝ := min δ 1; have hδ₀_pos : 0 < δ₀ := lt_min hδ₀ zero_lt_one
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
  have hsplit01 : Ioc (0 : ℝ) 1 =ᵐ[volume] Ioc 0 δ₀ ∪ Ioc δ₀ 1 :=
    by rw [Ioc_union_Ioc_eq_Ioc hδ₀_pos.le hδ₀_le1]
  have hint_l0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ₀) (r := α - 1)
    (by linarith)).mul_const (δ⁻¹ ^ n)
  have hint_left : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * (t + δ)⁻¹ ^ n) (Ioc 0 δ₀) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_pos.le).mp hint_l0).mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht₀ : 0 < t := ht.1; rw [Real.norm_of_nonneg (by positivity)]
      have := inv_anti₀ hδ₀ (by linarith : δ ≤ t + δ); gcongr)
  have hrpow_sub : ∀ {t : ℝ}, 0 < t → t ^ (α - 1) * t⁻¹ ^ n = t ^ (α - (n : ℝ) - 1) :=
    fun {t} ht ↦ by
      rw [← Real.rpow_natCast t⁻¹ n, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
      congr 1; ring
  have hint_r0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - (n : ℝ) - 1)) volume δ₀ 1 :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hδ₀_le1] at ht
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hint_right : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * (t + δ)⁻¹ ^ n) (Ioc δ₀ 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_le1).mp hint_r0).mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht₀ : 0 < t := lt_trans hδ₀_pos ht.1
      rw [Real.norm_of_nonneg (by positivity), ← hrpow_sub ht₀]
      have := inv_anti₀ ht₀ (by linarith : t ≤ t + δ); gcongr)
  have hbound_left : ∫ t in Ioc 0 δ₀, t ^ (α - 1) * (t + δ)⁻¹ ^ n ≤ α⁻¹ * δ ^ (α - (n : ℝ)) := by
    have hδ₀_leδ : δ₀ ≤ δ := min_le_left _ _
    calc ∫ t in Ioc 0 δ₀, t ^ (α - 1) * (t + δ)⁻¹ ^ n
        ≤ ∫ t in Ioc 0 δ₀, t ^ (α - 1) * δ⁻¹ ^ n := setIntegral_mono_on hint_left
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_pos.le).mp hint_l0)
          measurableSet_Ioc fun t ht ↦ by
            have ht₀ : 0 < t := ht.1; have := inv_anti₀ hδ₀ (by linarith : δ ≤ t + δ); gcongr
      _ = (δ₀ ^ α / α) * δ⁻¹ ^ n := by
          rw [← intervalIntegral.integral_of_le hδ₀_pos.le, intervalIntegral.integral_mul_const,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα₀.ne', sub_zero]
      _ ≤ (δ ^ α / α) * δ⁻¹ ^ n := by gcongr
      _ = α⁻¹ * δ ^ (α - (n : ℝ)) := by
          rw [← Real.rpow_natCast δ⁻¹ n, Real.inv_rpow hδ₀.le, ← Real.rpow_neg hδ₀.le,
            div_eq_mul_inv, mul_comm (δ ^ α), mul_assoc, ← Real.rpow_add hδ₀]; congr 2
  have hbound_right : (6 : ℝ) ^ n * ∫ t in Ioc δ₀ 1, t ^ (α - 1) * (t + δ)⁻¹ ^ n ≤
      (6 : ℝ) ^ n * C3 * (rieszSphereKernel n α δ).toReal := by
    have hmono : ∫ t in Ioc δ₀ 1, t ^ (α - 1) * (t + δ)⁻¹ ^ n ≤
        ∫ t in δ₀..1, t ^ (α - (n : ℝ) - 1) := by
      rw [intervalIntegral.integral_of_le hδ₀_le1]; refine setIntegral_mono_on hint_right
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_le1).mp hint_r0)
        measurableSet_Ioc fun t ht ↦ ?_
      have ht₀ : 0 < t := lt_trans hδ₀_pos ht.1; rw [← hrpow_sub ht₀]
      have := inv_anti₀ ht₀ (by linarith : t ≤ t + δ); gcongr
    have h6_nn : (0 : ℝ) ≤ (6 : ℝ) ^ n := by positivity
    by_cases hαlt : α < (n : ℝ)
    · have hint_val : ∫ t in δ₀..1, t ^ (α - (n : ℝ) - 1) =
          (1 - δ₀ ^ (α - (n : ℝ))) / (α - (n : ℝ)) := by
        rw [integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
          rw [Set.uIcc_of_le hδ₀_le1] at hmem; linarith [hmem.1]⟩), sub_add_cancel, Real.one_rpow]
      have hpow_le : δ₀ ^ (α - (n : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) - α) * δ ^ (α - (n : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (x := δ / 2) (by linarith) (le_min (by linarith) (by linarith))
          (by linarith)).trans_eq (by rw [Real.div_rpow hδ₀.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num), neg_sub, mul_comm])
      have hpos : 0 < (n : ℝ) - α := by linarith
      have hfrac_le : (1 - δ₀ ^ (α - (n : ℝ))) / (α - (n : ℝ)) ≤
          ((n : ℝ) - α)⁻¹ * (2 : ℝ) ^ ((n : ℝ) - α) * δ ^ (α - (n : ℝ)) := by
        rw [show (1 - δ₀ ^ (α - (n : ℝ))) / (α - (n : ℝ)) =
            (δ₀ ^ (α - (n : ℝ)) - 1) / ((n : ℝ) - α) by
          rw [show α - (n : ℝ) = -((n : ℝ) - α) by ring, div_neg, ← neg_div, neg_sub],
          div_le_iff₀ hpos]
        have : ((n : ℝ) - α)⁻¹ * (2 : ℝ) ^ ((n : ℝ) - α) * δ ^ (α - (n : ℝ)) * ((n : ℝ) - α) =
            (2 : ℝ) ^ ((n : ℝ) - α) * δ ^ (α - (n : ℝ)) := by field_simp [hpos.ne']
        linarith
      dsimp only [C3]
      rw [rieszSphereKernel_of_lt hδ₀ hαlt, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ₀.le _),
        ite_eq_left_iff.mpr fun h ↦ absurd hαlt h]; nlinarith [hint_val]
    · have hαeq : α = (n : ℝ) := le_antisymm hαn (not_lt.mp hαlt)
      have hint_val : ∫ t in δ₀..1, t ^ (α - (n : ℝ) - 1) = -Real.log δ₀ := by
        simp_rw [show ∀ t : ℝ, t ^ (α - (n : ℝ) - 1) = t⁻¹ from
          fun t ↦ by rw [hαeq]; simp [Real.rpow_neg_one]]
        rw [integral_inv_of_pos hδ₀_pos zero_lt_one, one_div, Real.log_inv]
      have hlog_le : -Real.log δ₀ ≤ Real.log (Real.exp 1 / δ) := by
        have h1 := Real.log_le_log (by positivity : 0 < δ / Real.exp 1) (le_min
          (div_le_self hδ₀.le (by linarith)) ((div_le_one (Real.exp_pos 1)).mpr (by linarith)))
        rw [Real.log_div hδ₀.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        rw [Real.log_div (Real.exp_pos 1).ne' hδ₀.ne', Real.log_exp]; linarith
      dsimp only [C3]; rw [hαeq, rieszSphereKernel_of_eq hδ₀,
        ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))),
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), ← hαeq]
      exact (mul_le_mul_of_nonneg_left (hmono.trans_eq hint_val) h6_nn).trans
        ((mul_le_mul_of_nonneg_left hlog_le h6_nn).trans_eq (by ring))
  have hbound_Ioc01 :
      ‖∫ t in Ioc 0 1, Φ t‖ ≤ (C2 + (6 : ℝ) ^ n * C3) * (rieszSphereKernel n α δ).toReal := by
    have h6_nn : (0 : ℝ) ≤ (6 : ℝ) ^ n := by positivity
    have hbound_a : α⁻¹ * δ ^ (α - (n : ℝ)) ≤ α⁻¹ * Cker1 * (rieszSphereKernel n α δ).toReal := by
      by_cases hαlt : α < (n : ℝ)
      · rw [rieszSphereKernel_of_lt hδ₀ hαlt, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ₀.le _)]
        have : (1 : ℝ) ≤ Cker1 := by
          have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 0 ≤ (n : ℝ) - α)
          dsimp [Cker1]; linarith [inv_pos.mpr hL₀]
        calc α⁻¹ * δ ^ (α - (n : ℝ)) = α⁻¹ * 1 * δ ^ (α - (n : ℝ)) := by ring
          _ ≤ α⁻¹ * Cker1 * δ ^ (α - (n : ℝ)) := by gcongr
      · have hαeq : α = (n : ℝ) := le_antisymm hαn (not_lt.mp hαlt)
        rw [hαeq] at hker_one; rw [hαeq, sub_self, Real.rpow_zero, mul_one]
        have := mul_le_mul_of_nonneg_left hker_one (inv_nonneg.mpr (Nat.cast_nonneg n)); linarith
    calc ‖∫ t in Ioc 0 1, Φ t‖ ≤ ∫ t in Ioc 0 1, ‖Φ t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 1, (6 : ℝ) ^ n * (t ^ (α - 1) * (t + δ)⁻¹ ^ n) :=
          setIntegral_mono_on (IntegrableOn.mono_set hΦ_int Ioc_subset_Ioi_self).norm
            (((integrableOn_congr_set_ae hsplit01).mpr (hint_left.union hint_right)).const_mul _)
            measurableSet_Ioc fun t ht ↦ by
            have ht₀ : 0 < t := ht.1
            have hden : (1 / 6 : ℝ) * (t + δ) ≤ ‖(1 : ℂ) - ((Real.exp (-t) : ℝ) : ℂ) * z‖ := by
              have := norm_one_sub_mul_ge (Real.exp_pos (-t)).le
                (Real.exp_le_one_iff.mpr (by linarith)) hz.le
              have := one_sub_exp_neg_ge_half ht₀.le ht.2; linarith
            have hinv : ‖((1 : ℂ) - ((Real.exp (-t) : ℝ) : ℂ) * z)⁻¹‖ ≤ 6 * (t + δ)⁻¹ := by
              rw [norm_inv, inv_le_comm₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
              have : (6 * (t + δ)⁻¹)⁻¹ = (1 / 6 : ℝ) * (t + δ) := by field_simp
              linarith
            dsimp only [Φ]; rw [norm_mul, Complex.norm_real, norm_pow, mul_comm,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht₀.le _) (Real.exp_pos _).le)]
            have hexp_le : Real.exp (-((n : ℝ) * t)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) ht₀.le))
            exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv n)
                (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg ht₀.le (α - 1)))
              (by positivity) (by positivity)).trans_eq (by rw [mul_one, mul_pow]; ac_rfl)
      _ = (6 : ℝ) ^ n * ((∫ t in Ioc 0 δ₀, t ^ (α - 1) * (t + δ)⁻¹ ^ n) +
            ∫ t in Ioc δ₀ 1, t ^ (α - 1) * (t + δ)⁻¹ ^ n) := by
          rw [integral_const_mul, setIntegral_congr_set hsplit01, setIntegral_union
            (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_left hint_right]
      _ ≤ (C2 + (6 : ℝ) ^ n * C3) * (rieszSphereKernel n α δ).toReal := by
          have := (mul_le_mul_of_nonneg_left (hbound_left.trans hbound_a) h6_nn).trans_eq
            (by dsimp [C2])
          rw [mul_add]; linarith
  have hΦ_split : ∫ t, Φ t ∂μ₀ = (∫ t in Ioc 0 1, Φ t) + ∫ t in Ioi 1, Φ t := by
    change ∫ t in Ioi 0, Φ t = _
    rw [setIntegral_congr_set (by rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (IntegrableOn.mono_set hΦ_int Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set hΦ_int (Ioi_subset_Ioi zero_le_one))]
  have htri := hnorm_id.trans_le (hΦ_split ▸ norm_add_le _ _)
  have hC1_le : C1 ≤ C1 * Cker1 * (rieszSphereKernel n α δ).toReal :=
    ((mul_one C1).symm.trans_le
      (mul_le_mul_of_nonneg_left hker_one (by positivity : 0 ≤ C1))).trans_eq (by ring)
  have hdiv := div_le_div_of_nonneg_right (by
    linarith [htri, hbound_Ioc01, hbound_Ioi1, hC1_le] : Real.Gamma α *
      ‖∑' m : ℕ, ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) * z ^ m‖ ≤
      (C1 * Cker1 + C2 + (6 : ℝ) ^ n * C3) * (rieszSphereKernel n α δ).toReal) hΓ.le
  rw [mul_div_cancel_left₀ _ hΓ.ne', ← div_mul_eq_mul_div] at hdiv
  dsimp [Ctot]; nlinarith [ENNReal.toReal_nonneg (a := rieszSphereKernel n α δ)]

private lemma card_piAntidiag_univ_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((Finset.piAntidiag (Finset.univ : Finset (Fin n)) m).card : ℝ) ≤ (n + m : ℝ) ^ (n : ℝ) := by
  have hsub : Finset.piAntidiag (Finset.univ : Finset (Fin n)) m ⊆
      Fintype.piFinset (fun _ : Fin n ↦ Finset.range (m + 1)) := fun k hk ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.mem_piAntidiag.mp hk).1 ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
  have h1 : (((Finset.piAntidiag (Finset.univ : Finset (Fin n)) m).card : ℕ) : ℝ) ≤
      (((m + 1) ^ n : ℕ) : ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)
  push_cast at h1; rw [Real.rpow_natCast]
  exact h1.trans (pow_le_pow_left₀ (by positivity)
    (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith) n)
private lemma sum_sq_norm_ofLp_eq_one {n : ℕ} {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ‖ζ‖ = 1) :
    ∑ i : Fin n, ‖ζ.ofLp i‖ ^ 2 = 1 := by
  have h1 := congr_arg (· ^ 2) hζ
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h1
  simpa [Real.norm_eq_abs, sq_abs] using h1
private lemma prod_norm_pow_le_inv_sqrt_multinomial {n : ℕ}
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ‖ζ‖ = 1) (k : Fin n → ℕ) :
    ∏ i : Fin n, ‖ζ.ofLp i‖ ^ k i ≤ Real.sqrt ((Nat.multinomial Finset.univ k : ℝ)⁻¹) := by
  have hsingle := Finset.single_le_sum (a := k)
    (f := fun j : Fin n → ℕ ↦
      (Nat.multinomial Finset.univ j : ℝ) * ∏ i : Fin n, (‖ζ.ofLp i‖ ^ 2) ^ j i)
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    (Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩)
  rw [← Finset.sum_pow_eq_sum_piAntidiag, sum_sq_norm_ofLp_eq_one hζ, one_pow] at hsingle
  have hmult_pos : (0 : ℝ) < (Nat.multinomial Finset.univ k : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  have hsq_le : (∏ i : Fin n, ‖ζ.ofLp i‖ ^ k i) ^ 2 ≤ (Nat.multinomial Finset.univ k : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hmult_pos, mul_comm, ← Finset.prod_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_congr rfl fun i _ ↦ by ring).le
      (Nat.cast_nonneg _)).trans hsingle
  exact (Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt hsq_le)
private lemma inv_weight_mul_rpow_inv_multinomial {n : ℕ} (hn : 1 ≤ n) (α ρ : ℝ) (k : Fin n → ℕ) :
    (ballDirichletWeight n α k)⁻¹ * (ρ ^ (∑ i, k i) * (Nat.multinomial Finset.univ k : ℝ)⁻¹) =
      ((n + ∑ i, k i : ℝ) ^ (-α)) * (Nat.choose (n - 1 + ∑ i, k i) (∑ i, k i) : ℝ) *
        ρ ^ (∑ i, k i) := by
  rw [inv_ballDirichletWeight_eq hn α k]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne' :
    (Nat.multinomial Finset.univ k : ℝ) ≠ 0)]
/-- Radial reproducing-kernel potential sequence associated to a Borel measure `μ` on `ℂ^n`. -/
private noncomputable def radialKernelSeq (n : ℕ) (α r : ℝ)
    [MeasurableSpace (EuclideanSpace ℂ (Fin n))] (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (k : Fin n → ℕ) : ℂ :=
  (((Real.sqrt (ballDirichletWeight n α k))⁻¹ : ℝ) : ℂ) *
    ∫ ζ : EuclideanSpace ℂ (Fin n), ∏ i : Fin n, (((r : ℂ) * star (ζ.ofLp i)) ^ k i) ∂μ
private lemma prod_norm_radial_monomial_eq {n : ℕ} {r : ℝ} (hr₀ : 0 ≤ r)
    (ζ : EuclideanSpace ℂ (Fin n)) (k : Fin n → ℕ) :
    ∏ i : Fin n, ‖((r : ℂ) * star (ζ.ofLp i)) ^ k i‖ =
      r ^ (∑ i, k i) * ∏ i : Fin n, ‖ζ.ofLp i‖ ^ k i := by
  simp_rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀, norm_star, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
private lemma integral_conj_radial_monomial {n : ℕ} (r : ℝ) (k : Fin n → ℕ)
    [MeasurableSpace (EuclideanSpace ℂ (Fin n))] {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hint : Integrable
      (fun ζ : EuclideanSpace ℂ (Fin n) ↦ ∏ i, (((r : ℂ) * star (ζ.ofLp i)) ^ k i)) μ) :
    starRingEnd ℂ (∫ ζ, ∏ i, (((r : ℂ) * star (ζ.ofLp i)) ^ k i) ∂μ) =
      ∫ ζ, ∏ i, (((r : ℂ) * ζ.ofLp i) ^ k i) ∂μ := by
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ ζ, ∏ i, (((r : ℂ) * star (ζ.ofLp i)) ^ k i) ∂μ) = _
  rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [map_prod, map_pow, map_mul])
private lemma sum_mul_norm_ofLp_le_one {n : ℕ} {ζ η : EuclideanSpace ℂ (Fin n)}
    (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) : ∑ i : Fin n, ‖ζ.ofLp i‖ * ‖η.ofLp i‖ ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖ζ.ofLp i‖) (fun i ↦ ‖η.ofLp i‖)
  rw [sum_sq_norm_ofLp_eq_one hζ, sum_sq_norm_ofLp_eq_one hη, mul_one] at hcs
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    mul_nonneg (norm_nonneg (ζ.ofLp i)) (norm_nonneg (η.ofLp i))]
private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs0 := Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith [hf0 a (Finset.mem_insert_self a s), hf1 a (Finset.mem_insert_self a s)]

/-- Non-cyclicity of any polynomial vanishing on a compact subset of the unit sphere carrying a
probability measure of finite anisotropic Riesz `α`-energy (`1 ≤ n`, `0 < α ≤ n`). -/
theorem not_isCyclic_of_exists_measure_finite_energy {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα₀ : 0 < α) (hαn : α ≤ (n : ℝ)) {K : Set (EuclideanSpace ℂ (Fin n))}
    (hK : IsCompact K) (hKS : K ⊆ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    [MeasurableSpace (EuclideanSpace ℂ (Fin n))] [BorelSpace (EuclideanSpace ℂ (Fin n))]
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsProbabilityMeasure μ]
    (hμK : μ K = 1) (hE : Complex.rieszSphereEnergy n α μ < ⊤)
    {p : MvPolynomial (Fin n) ℂ} (hpK : ∀ ζ ∈ K, MvPolynomial.eval ζ.ofLp p = 0) :
    ¬ IsCyclic (ofMvPolynomial n α p) := by
  let E := EuclideanSpace ℂ (Fin n)
  let dom : (Fin n → ℕ) → ℝ → ℝ := fun k ρ ↦
    ((n + ∑ i, k i : ℝ) ^ (-α)) * (Nat.choose (n - 1 + ∑ i, k i) (∑ i, k i) : ℝ) * ρ ^ (∑ i, k i)
  have hae_K : ∀ᵐ ζ ∂μ, ζ ∈ K := by
    simpa using compl_mem_ae_iff.mpr ((prob_compl_eq_zero_iff hK.isClosed.measurableSet).mpr hμK)
  have hae_norm : ∀ᵐ ζ ∂μ, ‖ζ‖ = 1 := hae_K.mono fun _ hζ ↦ by simpa using hKS hζ
  have hcoord_le : ∀ {ζ : E}, ‖ζ‖ = 1 → ∀ i : Fin n, ‖ζ.ofLp i‖ ≤ 1 :=
    fun {ζ} hζ i ↦ by linarith [PiLp.norm_apply_le ζ i]
  have hint_mon : ∀ {r : ℝ}, 0 ≤ r → ∀ k : Fin n → ℕ,
      Integrable (fun ζ : E ↦ ∏ i : Fin n, (((r : ℂ) * star (ζ.ofLp i)) ^ k i)) μ :=
    fun {r} hr₀ k ↦ Integrable.of_bound (Finset.measurable_prod Finset.univ fun i _ ↦
      ((continuous_const.mul (continuous_star.comp ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℂ))))).pow _).measurable).aestronglyMeasurable
      (r ^ (∑ i, k i)) <| by
      filter_upwards [hae_norm] with ζ hζ; rw [norm_prod, prod_norm_radial_monomial_eq hr₀]
      exact mul_le_of_le_one_right (pow_nonneg hr₀ _) (finset_prod_le_one Finset.univ
        (fun i _ ↦ by positivity) fun i _ ↦ pow_le_one₀ (norm_nonneg _) (hcoord_le hζ i))
  have hsum_dom : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable fun k : Fin n → ℕ ↦ dom k (r ^ 2) :=
    fun {r} hr₀ hr₁ ↦ summable_of_piAntidiag_nonneg (fun _ ↦ by dsimp [dom]; positivity) <|
      Summable.of_nonneg_of_le (fun m ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [dom]; positivity)
        (fun m ↦ by
          have hfib : ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m, dom k (r ^ 2) =
              (((Finset.univ : Finset (Fin n)).piAntidiag m).card : ℝ) *
                (((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * (r ^ 2) ^ m) := by
            calc ∑ k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m, dom k (r ^ 2)
                = ∑ _k ∈ (Finset.univ : Finset (Fin n)).piAntidiag m,
                    (((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * (r ^ 2) ^ m) :=
                  Finset.sum_congr rfl fun k hk ↦ by
                    dsimp only [dom]; rw [(Finset.mem_piAntidiag.mp hk).1]
              _ = (((Finset.univ : Finset (Fin n)).piAntidiag m).card : ℝ) *
                    (((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) * (r ^ 2) ^ m) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : (0 : ℝ) < (n + m : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
          have hcard := mul_le_mul_of_nonneg_right (card_piAntidiag_univ_le hn m)
            (by positivity : 0 ≤ ((n + m : ℝ) ^ (-α)) *
              (Nat.choose (n - 1 + m) m : ℝ) * (r ^ 2) ^ m)
          rw [hfib, show ((n + m : ℝ) ^ (-(α - (n : ℝ)))) =
              (n + m : ℝ) ^ (n : ℝ) * (n + m : ℝ) ^ (-α) by
            rw [← Real.rpow_add hpos]; congr 1; ring]
          exact hcard.trans_eq (by ring))
        (summable_choose_rpow_mul_pow hn (α - (n : ℝ)) (sq_nonneg r) (by nlinarith))
  have hmem_r : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Memℓp (radialKernelSeq n α r μ) 2 := fun {r} hr₀ hr₁ ↦
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat] using Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
        have hw : 0 < ballDirichletWeight n α k := ballDirichletWeight_pos hn α k
        dsimp only [radialKernelSeq, dom]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt hw.le]
        have hint_norm : ‖∫ ζ, ∏ i, (((r : ℂ) * star (ζ.ofLp i)) ^ k i) ∂μ‖ ≤
            r ^ (∑ i, k i) * Real.sqrt ((Nat.multinomial Finset.univ k : ℝ)⁻¹) :=
          (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint_mon hr₀ k).norm
            (integrable_const _) (by
              filter_upwards [hae_norm] with ζ hζ; rw [norm_prod, prod_norm_radial_monomial_eq hr₀]
              exact mul_le_mul_of_nonneg_left (prod_norm_pow_le_inv_sqrt_multinomial hζ k)
                (pow_nonneg hr₀ _))).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
        exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hint_norm 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)),
            ← pow_mul, mul_comm (∑ i, k i) 2, pow_mul])) (inv_nonneg.mpr hw.le)).trans_eq
          (inv_weight_mul_rpow_inv_multinomial hn α (r ^ 2) k)) (hsum_dom hr₀ hr₁))
  let kernelVec : ∀ {r : ℝ}, 0 ≤ r → r < 1 → BallDirichletSpace n α :=
    fun {r} hr₀ hr₁ ↦ ⟨⟨radialKernelSeq n α r μ, hmem_r hr₀ hr₁⟩⟩
  have hinner_poly : ∀ {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (q : MvPolynomial (Fin n) ℂ),
      inner ℂ (kernelVec hr₀ hr₁) (ofMvPolynomial n α q) =
        ∫ ζ, MvPolynomial.eval ((r : ℂ) • ζ.ofLp) q ∂μ := fun {r} hr₀ hr₁ q ↦ by
    rw [← inner_toLp, lp.inner_eq_tsum]; let s := q.support.image Finsupp.equivFunOnFinite
    let term : (Fin n → ℕ) → E → ℂ := fun k ζ ↦
      q.coeff (Finsupp.equivFunOnFinite.symm k) * ∏ i : Fin n, ((r : ℂ) * ζ.ofLp i) ^ k i
    have hterm_int : ∀ k : Fin n → ℕ, Integrable (term k) μ := fun k ↦
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint_mon hr₀ k)).congr
        (Filter.Eventually.of_forall fun ζ ↦ by simp [map_prod, map_pow, map_mul])).const_mul _
    have hsum_int : ∀ t : Finset (Fin n → ℕ),
        Integrable (fun ζ ↦ ∑ k ∈ t, term k ζ) μ ∧
          (∑ k ∈ t, ∫ ζ, term k ζ ∂μ) = ∫ ζ, ∑ k ∈ t, term k ζ ∂μ := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hterm_int a).add ih.1, by rw [ih.2, integral_add (hterm_int a) ih.1]⟩
    have hterm_eq : ∀ k ∈ s, inner ℂ ((kernelVec hr₀ hr₁).toLp k) ((ofMvPolynomial n α q).toLp k) =
        ∫ ζ, term k ζ ∂μ := fun k _ ↦ by
      simp only [kernelVec, lp.coe_mk, radialKernelSeq, toLp_ofMvPolynomial, polySeq,
        RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      rw [integral_conj_radial_monomial r k (hint_mon hr₀ k),
        ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      have hsc : (((Real.sqrt (ballDirichletWeight n α k) : ℝ) : ℂ) *
            q.coeff (Finsupp.equivFunOnFinite.symm k)) *
            (((Real.sqrt (ballDirichletWeight n α k))⁻¹ : ℝ) : ℂ) =
          q.coeff (Finsupp.equivFunOnFinite.symm k) := by
        push_cast; field_simp [ofReal_sqrt_weight_ne_zero hn α k]
      dsimp only [term]; linear_combination (∏ i : Fin n, ((r : ℂ) * ζ.ofLp i) ^ k i) * hsc
    rw [tsum_eq_sum (s := s) (fun k hk ↦ by
      simp [toLp_ofMvPolynomial, polySeq, coeff_symm_eq_zero_of_notMem_image q hk]),
      Finset.sum_congr rfl hterm_eq, (hsum_int s).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_); dsimp only [s, term]
    rw [Finset.sum_image Finsupp.equivFunOnFinite.injective.injOn, MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun d _ ↦ by simp
  obtain ⟨Cker, hCker, hCker_le⟩ := norm_tsum_choose_rpow_mul_pow_le hn hα₀ hαn
  obtain ⟨Cscale, hCscale, hCscale_le⟩ :=
    Complex.rieszSphereKernel_mul_le (n := n) hα₀ hαn (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  let K_ker : E × E → ℝ≥0∞ := fun p ↦ Complex.rieszSphereKernel n α ‖(1 : ℂ) - inner ℂ p.1 p.2‖
  have hmeas_k : AEMeasurable K_ker (μ.prod μ) := ((Complex.measurable_rieszSphereKernel n α).comp
    (continuous_const.sub continuous_inner).norm.measurable).aemeasurable
  have hae_fin : ∀ᵐ p ∂(μ.prod μ), K_ker p ≠ ⊤ := (ae_lt_top' hmeas_k hE.ne).mono fun _ h ↦ h.ne
  let M_sq : ℝ := Cker * Cscale * (Complex.rieszSphereEnergy n α μ).toReal
  have hkernel_norm_sq : ∀ {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1), ‖kernelVec hr₀ hr₁‖ ^ 2 ≤ M_sq := by
    intro r hr₀ hr₁; rw [norm_sq_eq_tsum_toLp]
    let F_k : (Fin n → ℕ) → E × E → ℂ := fun k p ↦
      (((ballDirichletWeight n α k)⁻¹ : ℝ) : ℂ) *
        ∏ i : Fin n, (((r ^ 2 : ℝ) : ℂ) * star (p.1.ofLp i) * p.2.ofLp i) ^ k i
    have hK_prod : ∀ᵐ p : E × E ∂(μ.prod μ), ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 :=
      (MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hae_norm).and
        (MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hae_norm)
    have hFk_int : ∀ k : Fin n → ℕ, Integrable (F_k k) (μ.prod μ) := fun k ↦
      (((hint_mon hr₀ k).mul_prod (by simpa [map_prod, map_pow, map_mul] using
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint_mon hr₀ k))).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← mul_pow]; push_cast; ring_nf)).const_mul _
    have hFk_bound : ∀ k : Fin n → ℕ, ∀ᵐ p ∂(μ.prod μ), ‖F_k k p‖ ≤ dom k (r ^ 2) := fun k ↦ by
      filter_upwards [hK_prod] with p ⟨hp1, hp2⟩
      have hw : 0 < ballDirichletWeight n α k := ballDirichletWeight_pos hn α k
      simp only [F_k, dom, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
        Real.norm_of_nonneg (sq_nonneg r), norm_prod, norm_pow, norm_star]
      have hprod_p : ∏ i : Fin n, ((r ^ 2) * ‖p.1.ofLp i‖ * ‖p.2.ofLp i‖) ^ k i ≤
          (r ^ 2) ^ (∑ i, k i) * (Nat.multinomial Finset.univ k : ℝ)⁻¹ := by
        simp_rw [(fun i : Fin n ↦ by rw [mul_pow, mul_pow]; ring :
          ∀ i : Fin n, ((r ^ 2) * ‖p.1.ofLp i‖ * ‖p.2.ofLp i‖) ^ k i =
            (r ^ 2) ^ k i * (‖p.1.ofLp i‖ ^ k i * ‖p.2.ofLp i‖ ^ k i)),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (prod_norm_pow_le_inv_sqrt_multinomial hp1 k)
          (prod_norm_pow_le_inv_sqrt_multinomial hp2 k)
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.sqrt_nonneg _))
          (pow_nonneg (sq_nonneg r) _)).trans_eq
          (by rw [Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))])
      exact (mul_le_mul_of_nonneg_left hprod_p (inv_nonneg.mpr hw.le)).trans_eq
        (inv_weight_mul_rpow_inv_multinomial hn α (r ^ 2) k)
    have hterm_re : ∀ k : Fin n → ℕ,
        ‖(kernelVec hr₀ hr₁).toLp k‖ ^ 2 = (∫ p, F_k k p ∂(μ.prod μ)).re := fun k ↦ by
      have hw : 0 < ballDirichletWeight n α k := ballDirichletWeight_pos hn α k
      let I1 : ℂ := ∫ ζ : E, ∏ i, (((r : ℂ) * star (ζ.ofLp i)) ^ k i) ∂μ
      have hmul_int : I1 * star I1 = ∫ p : E × E,
          ∏ i : Fin n, (((r ^ 2 : ℝ) : ℂ) * star (p.1.ofLp i) * p.2.ofLp i) ^ k i ∂(μ.prod μ) := by
        dsimp only [I1]; rw [RCLike.star_def, integral_conj_radial_monomial r k (hint_mon hr₀ k),
          (MeasureTheory.integral_prod_mul (fun ζ : E ↦ ∏ i, (((r : ℂ) * star (ζ.ofLp i)) ^ k i))
            (fun η : E ↦ ∏ i, (((r : ℂ) * η.ofLp i) ^ k i))).symm]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
          dsimp only; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← mul_pow]; push_cast; ring_nf)
      change ‖radialKernelSeq n α r μ k‖ ^ 2 = _; dsimp only [radialKernelSeq]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt hw.le, show ‖I1‖ ^ 2 = (I1 * star I1).re by
          simpa [Complex.sq_norm, mul_comm] using
            congr_arg Complex.re (Complex.normSq_eq_conj_mul_self (z := I1)),
        hmul_int]; dsimp only [F_k]; rw [integral_const_mul, Complex.re_ofReal_mul]
    have hlint_fk : (∑' k : Fin n → ℕ, ∫⁻ p, ‖F_k k p‖ₑ ∂(μ.prod μ)) < ⊤ :=
      lt_of_le_of_lt ((tsum_le_tsum fun k ↦ (lintegral_mono_ae ((hFk_bound k).mono fun _ hp ↦
        (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hp))).trans_eq
          ((lintegral_const (ENNReal.ofReal (dom k (r ^ 2)))).trans
            (by rw [measure_univ, mul_one]))).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [dom]; positivity)
          (hsum_dom hr₀ hr₁)).symm) ENNReal.ofReal_lt_top
    have hsum_int_fk : Summable fun k : Fin n → ℕ ↦ ∫ p, F_k k p ∂(μ.prod μ) :=
      Summable.of_norm_bounded (hsum_dom hr₀ hr₁) fun k ↦ (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae (hFk_int k).norm (integrable_const _) (hFk_bound k)).trans_eq
          (by rw [integral_const, probReal_univ, one_smul]))
    have htsum_int_fk : Integrable (fun p : E × E ↦ ∑' k : Fin n → ℕ, F_k k p) (μ.prod μ) :=
      ⟨AEStronglyMeasurable.tsum fun k ↦ (hFk_int k).aestronglyMeasurable, lt_of_le_of_lt
        ((lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
          (lintegral_tsum fun k ↦ (hFk_int k).aestronglyMeasurable.eNorm)) hlint_fk⟩
    simp_rw [hterm_re]
    rw [show (∑' k : Fin n → ℕ, (∫ p, F_k k p ∂(μ.prod μ)).re) =
        Complex.reCLM (∫ p : E × E, ∑' k : Fin n → ℕ, F_k k p ∂(μ.prod μ)) by
      change ∑' k, Complex.reCLM (∫ p, F_k k p ∂(μ.prod μ)) = _
      rw [← Complex.reCLM.map_tsum hsum_int_fk,
        ← MeasureTheory.integral_tsum (fun k ↦ (hFk_int k).aestronglyMeasurable) hlint_fk.ne],
      (Complex.reCLM.integral_comp_comm htsum_int_fk).symm]
    refine (integral_mono_ae (Complex.reCLM.integrable_comp htsum_int_fk)
      (Integrable.const_mul ⟨hmeas_k.ennreal_toReal.aestronglyMeasurable,
        MeasureTheory.hasFiniteIntegral_toReal_of_lintegral_ne_top hE.ne⟩ (Cker * Cscale))
      ?_).trans_eq (by rw [integral_const_mul, integral_toReal hmeas_k (ae_lt_top' hmeas_k hE.ne),
        ← Complex.rieszSphereEnergy_def])
    filter_upwards [hK_prod, hae_fin] with p ⟨hp1, hp2⟩ hfin
    have hseries : ∑' k : Fin n → ℕ, F_k k p =
        ∑' m : ℕ, ((((n + m : ℝ) ^ (-α)) * (Nat.choose (n - 1 + m) m : ℝ) : ℝ) : ℂ) *
          (((r ^ 2 : ℝ) : ℂ) * inner ℂ p.1 p.2) ^ m := by
      rw [(tsum_of_piAntidiag_norm_bounded (fun k ↦ by
        have hw : 0 < ballDirichletWeight n α k := ballDirichletWeight_pos hn α k
        simp only [F_k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
          Real.norm_of_nonneg (sq_nonneg r), norm_prod, norm_pow, norm_star]; exact le_rfl) (by
        simp_rw [sum_piAntidiag_inv_weight_mul_prod_real hn α
          (fun i ↦ (r ^ 2) * ‖p.1.ofLp i‖ * ‖p.2.ofLp i‖)]
        have hs_lt : ∑ i, (r ^ 2) * ‖p.1.ofLp i‖ * ‖p.2.ofLp i‖ < 1 := by
          rw [show ∑ i : Fin n, (r ^ 2) * ‖p.1.ofLp i‖ * ‖p.2.ofLp i‖ =
              r ^ 2 * ∑ i : Fin n, ‖p.1.ofLp i‖ * ‖p.2.ofLp i‖ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          nlinarith [sq_nonneg r, sum_mul_norm_ofLp_le_one hp1 hp2, Finset.sum_nonneg
            (s := Finset.univ) fun i _ ↦
              mul_nonneg (norm_nonneg (p.1.ofLp i)) (norm_nonneg (p.2.ofLp i))]
        exact summable_choose_rpow_mul_pow hn α
          (Finset.sum_nonneg fun _ _ ↦ by positivity) hs_lt)).2]
      refine tsum_congr fun m ↦ ?_
      rw [sum_piAntidiag_inv_weight_mul_prod_complex hn,
        show (∑ i : Fin n, ((r ^ 2 : ℝ) : ℂ) * star (p.1.ofLp i) * p.2.ofLp i) =
          ((r ^ 2 : ℝ) : ℂ) * inner ℂ p.1 p.2 by
          rw [PiLp.inner_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]; ring]
    have hw_norm : ‖inner ℂ p.1 p.2‖ ≤ 1 := by simpa [hp1, hp2] using norm_inner_le_norm p.1 p.2
    have hrz_norm : ‖((r ^ 2 : ℝ) : ℂ) * inner ℂ p.1 p.2‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
      nlinarith [sq_nonneg r, norm_nonneg (inner ℂ p.1 p.2)]
    have ht_pos : 0 < ‖(1 : ℂ) - inner ℂ p.1 p.2‖ := by
      by_contra hle; push Not at hle; exact hfin (Complex.rieszSphereKernel_of_nonpos hle)
    have hthird_le : (1 / 3 : ℝ) * ‖(1 : ℂ) - inner ℂ p.1 p.2‖ ≤
        ‖(1 : ℂ) - ((r ^ 2 : ℝ) : ℂ) * inner ℂ p.1 p.2‖ := by
      have := norm_one_sub_mul_ge (sq_nonneg r) (by nlinarith) hw_norm; nlinarith
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      ((Complex.rieszSphereKernel_antitone_on_Ioi hαn (mul_pos (by norm_num) ht_pos)
        (lt_of_lt_of_le (mul_pos (by norm_num) ht_pos) hthird_le) hthird_le).trans
        (hCscale_le _ ⟨ht_pos, Complex.norm_one_sub_inner_le_two hp1 hp2⟩))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCscale.le] at hm
    exact ((Complex.re_le_norm _).trans (hseries ▸ hCker_le hrz_norm)).trans
      ((mul_le_mul_of_nonneg_left hm hCker.le).trans_eq (by ring))
  let rSeq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hrSeq_nonneg : ∀ m : ℕ, 0 ≤ rSeq m := fun m ↦
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hrSeq_lt : ∀ m : ℕ, rSeq m < 1 := fun m ↦ sub_lt_self 1 (by positivity)
  have hrSeq_lim : Tendsto rSeq atTop (nhds 1) := by
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hsub' : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (nhds 0) :=
      hsub.congr fun m ↦ by push_cast; ring_nf
    simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub'
  let M : ℝ := Real.sqrt M_sq
  have hdist_ge : ∀ q : MvPolynomial (Fin n) ℂ,
      1 ≤ M * ‖ofMvPolynomial n α 1 - mulMvPolynomial q (ofMvPolynomial n α p)‖ := fun q ↦ by
    let qp : MvPolynomial (Fin n) ℂ := q * p; let B : ℝ := ∑ d ∈ qp.support, ‖qp.coeff d‖
    have heval_cont : Continuous fun x : Fin n → ℂ ↦ MvPolynomial.eval x qp := by
      simp_rw [MvPolynomial.eval_eq']; fun_prop
    have hlim_int : Tendsto (fun m : ℕ ↦ ∫ ζ, MvPolynomial.eval ((rSeq m : ℂ) • ζ.ofLp) qp ∂μ)
        atTop (nhds (∫ ζ, (0 : ℂ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun m ↦ (heval_cont.comp (by fun_prop)).aestronglyMeasurable) (integrable_const B)
        (fun m ↦ ?_) ?_
      · filter_upwards [hae_norm] with ζ hζ; rw [MvPolynomial.eval_eq']
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
        rw [norm_mul, norm_prod]; simp_rw [norm_pow]
        refine mul_le_of_le_one_right (norm_nonneg _) (finset_prod_le_one Finset.univ
          (fun i _ ↦ by positivity) fun i _ ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hrSeq_nonneg m)]
        exact pow_le_one₀ (mul_nonneg (hrSeq_nonneg m) (norm_nonneg _))
          ((mul_le_of_le_one_left (norm_nonneg _) (hrSeq_lt m).le).trans (hcoord_le hζ i))
      · filter_upwards [hae_K] with ζ hζ
        have hpt := ((heval_cont.comp (by fun_prop) : Continuous fun r : ℝ ↦
          MvPolynomial.eval ((r : ℂ) • ζ.ofLp) qp).tendsto 1).comp hrSeq_lim
        have h0 : ((fun x : Fin n → ℂ ↦ MvPolynomial.eval x qp) ∘ fun r : ℝ ↦ (r : ℂ) • ζ.ofLp) 1 =
            0 := by simp only [Function.comp_def, qp, Complex.ofReal_one, one_smul, map_mul,
              hpK ζ hζ, mul_zero]
        rwa [h0] at hpt
    refine le_of_tendsto' (by simpa only [integral_zero, sub_zero, norm_one] using
      (tendsto_const_nhds (x := (1 : ℂ)) |>.sub hlim_int).norm) fun m ↦ ?_
    have hsub : (1 : ℂ) - ∫ ζ, MvPolynomial.eval ((rSeq m : ℂ) • ζ.ofLp) qp ∂μ =
        inner ℂ (kernelVec (hrSeq_nonneg m) (hrSeq_lt m))
          (ofMvPolynomial n α 1 - mulMvPolynomial q (ofMvPolynomial n α p)) := by
      rw [inner_sub_right, hinner_poly (hrSeq_nonneg m) (hrSeq_lt m),
        mulMvPolynomial_ofMvPolynomial hn, hinner_poly (hrSeq_nonneg m) (hrSeq_lt m)]
      dsimp only [qp]; simp only [map_one, integral_const, probReal_univ, one_smul, map_mul]
    rw [hsub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (hkernel_norm_sq (hrSeq_nonneg m) (hrSeq_lt m))) (norm_nonneg _))
  intro hcyc
  have hM : 0 ≤ M := Real.sqrt_nonneg M_sq
  obtain ⟨q, hq_dist⟩ := (mem_closedInvariantSubspace_iff hn α p (ofMvPolynomial n α 1)).mp
    (by rw [isCyclic_iff] at hcyc; rw [hcyc]; trivial) _ (by positivity : 0 < 1 / (2 * (M + 1)))
  have h1 := hdist_ge q; have h2 := mul_le_mul_of_nonneg_left hq_dist.le hM
  change M * _ ≤ M * (1 / (2 * (M + 1))) at h2
  have h3 : M * (1 / (2 * (M + 1))) < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith
end BallDirichletSpace
end Complex
