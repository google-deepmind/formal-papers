module

public import PaperLib.Probability.Distributions.SignedDistribution.Simplex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Data.Nat.Choose.Vandermonde

/-!
# The `L²(Δ^ι)` Inner-Product Space of Homogeneous Polynomials and Factorial-Sum Gram Matrix

Develops the genuine `L²(Δ^ι)` real inner-product space `MvPolynomial.SimplexHomogPoly ι K` on
homogeneous polynomials `MvPolynomial.homogeneousSubmodule ι ℝ K` of degree `K` over a finite
nonempty index type `ι`, together with the monomial and multinomial bases
`MvPolynomial.monomialPoly` and `MvPolynomial.multinomialPoly`, and the symmetric positive definite
factorial-sum matrix `MvPolynomial.factSumMatrix ι K`.

## Main declarations

* `MvPolynomial.monomialPoly`, `MvPolynomial.multinomialCoeff`, `MvPolynomial.multinomialPoly`,
  `MvPolynomial.sum_multinomialPoly_eq_sum_X_pow`, `MvPolynomial.sum_multinomialPoly_eval_eq_one`.
* `MvPolynomial.SimplexHomogPoly`, `MvPolynomial.SimplexHomogPoly.instNormedAddCommGroup`,
  `MvPolynomial.SimplexHomogPoly.instInnerProductSpace`,
  `MvPolynomial.SimplexHomogPoly.inner_def`, `MvPolynomial.SimplexHomogPoly.ofMonomial`,
  `MvPolynomial.SimplexHomogPoly.ofMultinomial`.
* `MvPolynomial.PiAntidiagIdx`, `MvPolynomial.factSumMatrix`,
  `MvPolynomial.factSumMatrix_posDef`, `MvPolynomial.isUnit_factSumMatrix_det`,
  `MvPolynomial.inner_ofMonomial`, `MvPolynomial.inner_ofMultinomial`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped BigOperators Nat RealInnerProductSpace InnerProductSpace Matrix

namespace MvPolynomial

section MonomialAndMultinomial

variable {ι : Type*} [Fintype ι]

/-- Exponent vector `(k : ι → ℕ)` viewed as `ι →₀ ℕ` for `MvPolynomial` operations. -/
def expFinsupp (k : ι → ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k

@[simp]
theorem expFinsupp_apply (k : ι → ℕ) (i : ι) : expFinsupp k i = k i :=
  Finsupp.equivFunOnFinite_symm_apply_apply k i

@[simp]
theorem expFinsupp_degree (k : ι → ℕ) : (expFinsupp k).degree = ∑ i, k i := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

variable (ι) in
/-- Multivariate monomial `∏ i, X_i^{k(i)} : MvPolynomial ι ℝ`. -/
def monomialPoly (k : ι → ℕ) : MvPolynomial ι ℝ :=
  monomial (expFinsupp k) 1

theorem monomialPoly_def (k : ι → ℕ) :
    monomialPoly ι k = monomial (expFinsupp k) 1 := (rfl)

@[simp]
theorem eval_monomialPoly (k : ι → ℕ) (r : ι → ℝ) :
    eval r (monomialPoly ι k) = ∏ i, r i ^ k i := by
  rw [monomialPoly_def, eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ by simp)]
  simp

theorem isHomogeneous_monomialPoly (k : ι → ℕ) :
    (monomialPoly ι k).IsHomogeneous (∑ i, k i) := by
  rw [monomialPoly_def]
  exact isHomogeneous_monomial 1 (expFinsupp_degree k)

theorem continuous_eval_mvPolynomial {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous (fun r : EuclideanSpace ℝ σ ↦ eval (fun i ↦ r i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using continuous_const
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval_mul, eval_X]
    exact hp.mul (EuclideanSpace.proj i).continuous

variable (ι) in
/-- Multinomial coefficient `(∑ i, k i)! / ∏ i, (k i)!`. -/
def multinomialCoeff (k : ι → ℕ) : ℝ :=
  ((∑ i, k i)! : ℝ) / ∏ i, ((k i)! : ℝ)

theorem multinomialCoeff_def (k : ι → ℕ) :
    multinomialCoeff ι k = ((∑ i, k i)! : ℝ) / ∏ i, ((k i)! : ℝ) := (rfl)

theorem multinomialCoeff_eq_natMultinomial (k : ι → ℕ) :
    multinomialCoeff ι k = (Nat.multinomial Finset.univ k : ℝ) := by
  rw [multinomialCoeff_def, div_eq_iff (by positivity)]
  exact_mod_cast (Nat.multinomial_spec Finset.univ k).symm.trans (mul_comm _ _)

theorem multinomialCoeff_pos (k : ι → ℕ) : 0 < multinomialCoeff ι k := by
  rw [multinomialCoeff_def]
  positivity

theorem multinomialCoeff_ne_zero (k : ι → ℕ) : multinomialCoeff ι k ≠ 0 :=
  (multinomialCoeff_pos k).ne'

variable (ι) in
/-- Multinomial polynomial `multinomialCoeff ι k • monomialPoly ι k : MvPolynomial ι ℝ`. -/
def multinomialPoly (k : ι → ℕ) : MvPolynomial ι ℝ :=
  C (multinomialCoeff ι k) * monomialPoly ι k

theorem multinomialPoly_def (k : ι → ℕ) :
    multinomialPoly ι k = C (multinomialCoeff ι k) * monomialPoly ι k := (rfl)

@[simp]
theorem eval_multinomialPoly (k : ι → ℕ) (r : ι → ℝ) :
    eval r (multinomialPoly ι k) = multinomialCoeff ι k * ∏ i, r i ^ k i := by
  simp [multinomialPoly_def]

theorem isHomogeneous_multinomialPoly (k : ι → ℕ) :
    (multinomialPoly ι k).IsHomogeneous (∑ i, k i) := by
  rw [multinomialPoly_def]
  simpa only [zero_add] using (isHomogeneous_C ι _).mul (isHomogeneous_monomialPoly k)

theorem sum_multinomialPoly_eq_sum_X_pow [DecidableEq ι] (K : ℕ) :
    ∑ k ∈ (Finset.univ : Finset ι).piAntidiag K, multinomialPoly ι k =
      (∑ i : ι, X i) ^ K := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multinomialPoly_def, multinomialCoeff_eq_natMultinomial, ← C_eq_natCast, monomialPoly_def,
    monomial_eq, map_natCast, C_1, one_mul,
    Finsupp.prod_of_support_subset (expFinsupp k) (Finset.subset_univ _)
      (fun i m ↦ (X i : MvPolynomial ι ℝ) ^ m) (fun _ _ ↦ pow_zero _)]
  simp [expFinsupp_apply]

theorem sum_multinomialPoly_eval_eq_one [DecidableEq ι] (K : ℕ) {r : ι → ℝ} (hr : ∑ i, r i = 1) :
    ∑ k ∈ (Finset.univ : Finset ι).piAntidiag K, eval r (multinomialPoly ι k) = 1 := by
  rw [← eval_sum, sum_multinomialPoly_eq_sum_X_pow, map_pow, eval_sum]
  simp only [eval_X]
  rw [hr, one_pow]

theorem sum_piAntidiag_eval_eq_eval [DecidableEq ι] {K : ℕ}
    (P : homogeneousSubmodule ι ℝ K) (r : ι → ℝ) :
    eval r P.val = ∑ k ∈ (Finset.univ : Finset ι).piAntidiag K,
      P.val.coeff (expFinsupp k) * eval r (monomialPoly ι k) := by
  classical
  have hhom : P.val.IsHomogeneous K := (mem_homogeneousSubmodule K P.val).mp P.property
  rw [eval_eq']
  have hsub : P.val.support ⊆
      ((Finset.univ : Finset ι).piAntidiag K).image expFinsupp := by
    intro d hd
    refine Finset.mem_image.mpr
      ⟨fun i ↦ d i, Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩, ?_⟩
    · have hwt := hhom (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hwt
      simpa using hwt
    · ext i
      exact expFinsupp_apply (fun j ↦ d j) i
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [eval_monomialPoly]
    · intro k _ l _ h
      ext i
      simpa using Finsupp.ext_iff.mp h i
  · intro d _ hd_not
    have hcoeff0 : P.val.coeff d = 0 := not_not.mp (mem_support_iff.not.mp hd_not)
    rw [hcoeff0, zero_mul]

theorem sum_piAntidiag_monomialPoly_eq [DecidableEq ι] {K : ℕ}
    (P : homogeneousSubmodule ι ℝ K) :
    P.val = ∑ k ∈ (Finset.univ : Finset ι).piAntidiag K,
      C (P.val.coeff (expFinsupp k)) * monomialPoly ι k := by
  refine MvPolynomial.funext fun r ↦ ?_
  rw [eval_sum, sum_piAntidiag_eval_eq_eval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

end MonomialAndMultinomial


section SimplexHilbert

/-- Wrapper type equipping `MvPolynomial.homogeneousSubmodule ι ℝ K` with the `L²(Δ^ι)` inner
product `∫_{Δ^ι} P(r) Q(r) dr`. -/
structure SimplexHomogPoly (ι : Type*) (K : ℕ) where
  /-- The underlying homogeneous polynomial of degree `K`. -/
  toSubmodule : homogeneousSubmodule ι ℝ K

attribute [ext] SimplexHomogPoly

namespace SimplexHomogPoly

section Algebraic

variable {ι : Type*} {K : ℕ}

instance : AddCommGroup (SimplexHomogPoly ι K) where
  add P Q := ⟨P.toSubmodule + Q.toSubmodule⟩
  zero := ⟨0⟩
  neg P := ⟨-P.toSubmodule⟩
  sub P Q := ⟨P.toSubmodule - Q.toSubmodule⟩
  nsmul n P := ⟨n • P.toSubmodule⟩
  zsmul n P := ⟨n • P.toSubmodule⟩
  add_assoc P Q R := by ext1; apply Subtype.ext; exact add_assoc _ _ _
  zero_add P := by ext1; apply Subtype.ext; exact zero_add _
  add_zero P := by ext1; apply Subtype.ext; exact add_zero _
  neg_add_cancel P := by ext1; apply Subtype.ext; exact neg_add_cancel _
  add_comm P Q := by ext1; apply Subtype.ext; exact add_comm _ _
  sub_eq_add_neg P Q := by ext1; apply Subtype.ext; exact sub_eq_add_neg _ _
  nsmul_zero P := by ext1; apply Subtype.ext; exact zero_nsmul _
  nsmul_succ n P := by ext1; apply Subtype.ext; exact succ_nsmul _ _
  zsmul_zero' P := by ext1; apply Subtype.ext; exact zero_zsmul _
  zsmul_succ' n P := by ext1; apply Subtype.ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n P := by ext1; apply Subtype.ext; exact SubNegMonoid.zsmul_neg' n _

@[simp]
theorem toSubmodule_add (P Q : SimplexHomogPoly ι K) :
    (P + Q).toSubmodule = P.toSubmodule + Q.toSubmodule := (rfl)

@[simp]
theorem toSubmodule_zero : (0 : SimplexHomogPoly ι K).toSubmodule = 0 := (rfl)

@[simp]
theorem toSubmodule_neg (P : SimplexHomogPoly ι K) :
    (-P).toSubmodule = -P.toSubmodule := (rfl)

@[simp]
theorem toSubmodule_sub (P Q : SimplexHomogPoly ι K) :
    (P - Q).toSubmodule = P.toSubmodule - Q.toSubmodule := (rfl)

instance : Module ℝ (SimplexHomogPoly ι K) where
  smul a P := ⟨a • P.toSubmodule⟩
  one_smul P := by ext1; apply Subtype.ext; exact one_smul _ _
  mul_smul a b P := by ext1; apply Subtype.ext; exact mul_smul a b _
  smul_zero a := by ext1; apply Subtype.ext; exact smul_zero a
  smul_add a P Q := by ext1; apply Subtype.ext; exact smul_add a _ _
  add_smul a b P := by ext1; apply Subtype.ext; exact add_smul a b _
  zero_smul P := by ext1; apply Subtype.ext; exact zero_smul ℝ _

@[simp]
theorem toSubmodule_smul (a : ℝ) (P : SimplexHomogPoly ι K) :
    (a • P).toSubmodule = a • P.toSubmodule := (rfl)

/-- The canonical linear equivalence between `SimplexHomogPoly ι K` and
`homogeneousSubmodule ι ℝ K`. -/
def equivSubmodule (ι : Type*) (K : ℕ) :
    SimplexHomogPoly ι K ≃ₗ[ℝ] homogeneousSubmodule ι ℝ K where
  toFun := toSubmodule
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun P := ⟨P⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toSubmodule_finsetSum {α : Type*} (s : Finset α) (f : α → SimplexHomogPoly ι K) :
    (∑ a ∈ s, f a).toSubmodule.val = ∑ a ∈ s, (f a).toSubmodule.val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toSubmodule_add, Submodule.coe_add, ih]

end Algebraic

variable {ι : Type*} [Fintype ι] [Nonempty ι] {K : ℕ}

/-- Evaluation of any multivariate polynomial is integrable against `simplexRefMeasure ι`. -/
theorem integrable_eval_simplexRefMeasure (P : MvPolynomial ι ℝ) :
    Integrable (fun p : EuclideanSpace ℝ ι ↦ eval (fun i ↦ p i) P) (simplexRefMeasure ι) := by
  classical
  refine Integrable.of_bound (continuous_eval_mvPolynomial P).aestronglyMeasurable
    (∑ d ∈ P.support, |P.coeff d|) ?_
  filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨hp0, hp1⟩
  have hle : ∀ i, p i ≤ 1 := fun i ↦ by
    have hsi : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ ↦ (hp0 j).le) (Finset.mem_univ i)
    linarith
  rw [Real.norm_eq_abs, eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul, abs_prod]
  refine mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_)
  rw [abs_pow, abs_of_pos (hp0 i)]
  exact pow_le_one₀ (hp0 i).le (hle i)

private lemma eq_zero_of_simplexIntegral_sq_eq_zero {P : homogeneousSubmodule ι ℝ K}
    (h : simplexIntegral ι (fun r ↦ (eval r P.val) ^ 2) = 0) : P = 0 := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hcont_chart : Continuous fun x : {i // i ≠ i₀} → ℝ ↦
      (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 := by
    have h1 : Continuous fun x : {i // i ≠ i₀} → ℝ ↦
        eval (fun i ↦ (dirichletChart i₀ x) i) P.val :=
      (continuous_eval_mvPolynomial P.val).comp continuous_dirichletChart
    exact h1.pow 2
  have hmeas_chart :
      ∫ x in dirichletChartRegion i₀,
        (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 = 0 := by
    rw [simplexIntegral_def, simplexRefMeasure_eq_map i₀] at h
    have hint_map := integral_map
      (μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).restrict (dirichletChartRegion i₀))
      measurable_dirichletChart.aemeasurable
      ((continuous_eval_mvPolynomial P.val).pow 2).aestronglyMeasurable
    exact hint_map.symm.trans h
  have hzero_on : ∀ x ∈ dirichletChartRegion i₀,
      (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨x₀, hx₀_reg, hx₀_ne⟩ := hne
    have hpos_at : 0 < (eval (fun i ↦ dirichletChart i₀ x₀ i) P.val) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) hx₀_ne.symm
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont_chart.continuousAt
      ((eval (fun i ↦ dirichletChart i₀ x₀ i) P.val) ^ 2 / 2) (half_pos hpos_at)
    obtain ⟨δ, hδ, hδ_reg⟩ :=
      Metric.isOpen_iff.mp (isOpen_dirichletChartRegion i₀) x₀ hx₀_reg
    set ρ : ℝ := min ε δ
    have hρ : 0 < ρ := lt_min hε hδ
    let U : Set ({i // i ≠ i₀} → ℝ) := Metric.ball x₀ ρ
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_sub_reg : U ⊆ dirichletChartRegion i₀ :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hδ_reg
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, Metric.mem_ball_self hρ⟩
    have hU_ne_top : volume U ≠ ⊤ := measure_ball_ne_top
    let c : ℝ := (eval (fun i ↦ dirichletChart i₀ x₀ i) P.val) ^ 2 / 2
    have hc_pos : 0 < c := half_pos hpos_at
    have hU_ge : ∀ x ∈ U, c ≤ (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 := by
      intro x hx
      have hdist : dist ((eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2)
          ((eval (fun i ↦ dirichletChart i₀ x₀ i) P.val) ^ 2) < c :=
        hball (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
      have hsub : (eval (fun i ↦ dirichletChart i₀ x₀ i) P.val) ^ 2 -
          (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 < c := by
        rw [Real.dist_eq, abs_sub_comm] at hdist
        exact (abs_lt.mp hdist).2
      dsimp only [c] at hsub ⊢
      linarith
    have hint_reg : IntegrableOn (fun x : {i // i ≠ i₀} → ℝ ↦
        (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2) (dirichletChartRegion i₀) volume := by
      have hint_s : Integrable (fun p : EuclideanSpace ℝ ι ↦ (eval (fun i ↦ p i) P.val) ^ 2)
          (simplexRefMeasure ι) := by
        simpa [eval_mul, sq] using integrable_eval_simplexRefMeasure (P.val * P.val)
      rw [simplexRefMeasure_eq_map i₀] at hint_s
      exact (integrable_map_measure
        ((continuous_eval_mvPolynomial P.val).pow 2).aestronglyMeasurable
        measurable_dirichletChart.aemeasurable).mp hint_s
    have hle_int : c * volume.real U ≤
        ∫ x in dirichletChartRegion i₀, (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 := by
      calc
        c * volume.real U
            = ∫ _ in U, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in U, (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 :=
            setIntegral_mono_on (integrableOn_const hU_ne_top) (hint_reg.mono_set hU_sub_reg)
              measurableSet_ball hU_ge
        _ ≤ ∫ x in dirichletChartRegion i₀, (eval (fun i ↦ dirichletChart i₀ x i) P.val) ^ 2 :=
            setIntegral_mono_set hint_reg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall hU_sub_reg)
    have hvol_pos : 0 < volume.real U := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
    linarith [mul_pos hc_pos hvol_pos]
  have heval_pos_orthant : ∀ r : ι → ℝ, (∀ i, 0 < r i) → eval r P.val = 0 := by
    intro r hr
    have hsum_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    let s : ℝ := ∑ i, r i
    let x : {i // i ≠ i₀} → ℝ := fun j ↦ r j.val / s
    have hx_reg : x ∈ dirichletChartRegion i₀ := by
      rw [mem_dirichletChartRegion_iff]
      refine ⟨fun j ↦ div_pos (hr j.val) hsum_pos, ?_⟩
      rw [← Finset.sum_div, div_lt_one hsum_pos]
      have hsplit : s = r i₀ + ∑ j : {i // i ≠ i₀}, r j.val :=
        Fintype.sum_eq_add_sum_subtype_ne r i₀
      linarith [hr i₀]
    have hchart_val : (fun k ↦ dirichletChart i₀ x k) = fun k ↦ r k / s := by
      ext k
      by_cases hk : k = i₀
      · subst hk
        rw [dirichletChart_apply_self]
        have hsplit : s = r i₀ + ∑ j : {j // j ≠ i₀}, r j.val :=
          Fintype.sum_eq_add_sum_subtype_ne r i₀
        have hs0 : s ≠ 0 := hsum_pos.ne'
        simp only [x, ← Finset.sum_div]
        rw [eq_sub_of_add_eq' hsplit.symm, sub_div, div_self hs0]
        ring
      · rw [dirichletChart_apply_of_ne i₀ x hk]
    have hq0 : eval (fun k ↦ r k / s) P.val = 0 := by
      have := hzero_on x hx_reg
      rw [hchart_val] at this
      exact sq_eq_zero_iff.mp this
    have hhom : P.val.IsHomogeneous K := (mem_homogeneousSubmodule K P.val).mp P.property
    have hscale : eval r P.val = s ^ K * eval (fun k ↦ s⁻¹ * r k) P.val := by
      have h1 : (r : ι → ℝ) = fun k ↦ s * (s⁻¹ * r k) := by
        ext k
        exact (mul_inv_cancel_left₀ hsum_pos.ne' (r k)).symm
      nth_rw 1 [h1]
      rw [eval_eq', eval_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_deg : ∑ k, d k = K := by
        have hwt := hhom (mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hwt
        simpa using hwt
      have hprod : (∏ k, (s * (s⁻¹ * r k)) ^ d k) = s ^ K * ∏ k, (s⁻¹ * r k) ^ d k := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd_deg]
      rw [hprod]
      ring
    have hinv_eq : (fun k ↦ s⁻¹ * r k) = fun k ↦ r k / s := by
      ext k
      exact (div_eq_inv_mul (r k) s).symm
    rw [hscale, hinv_eq, hq0, mul_zero]
  have hP0 : P.val = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.Ioi (0 : ℝ))
      (fun _ ↦ Set.Ioi_infinite 0) fun r hr ↦ ?_
    rw [map_zero]
    exact heval_pos_orthant r fun i ↦ hr i (Set.mem_univ i)
  exact Subtype.ext hP0

variable (ι) in
/-- The `L²(Δ^ι)` inner-product core on `SimplexHomogPoly ι K`. -/
@[instance_reducible]
def simplexCore (K : ℕ) :
    InnerProductSpace.Core ℝ (SimplexHomogPoly ι K) where
  inner P Q := simplexIntegral ι (fun r ↦ eval r P.toSubmodule.val * eval r Q.toSubmodule.val)
  conj_inner_symm P Q := by
    simp only [starRingEnd_apply, star_trivial, simplexIntegral_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  re_inner_nonneg P := by
    simp only [RCLike.re_to_real, simplexIntegral_def]
    exact integral_nonneg fun p ↦ mul_self_nonneg _
  add_left P Q R := by
    have hint1 : Integrable (fun p : EuclideanSpace ℝ ι ↦
        eval (fun i ↦ p i) P.toSubmodule.val * eval (fun i ↦ p i) R.toSubmodule.val)
        (simplexRefMeasure ι) :=
      (integrable_eval_simplexRefMeasure (P.toSubmodule.val * R.toSubmodule.val)).congr
        (Filter.Eventually.of_forall fun p ↦ by simp)
    have hint2 : Integrable (fun p : EuclideanSpace ℝ ι ↦
        eval (fun i ↦ p i) Q.toSubmodule.val * eval (fun i ↦ p i) R.toSubmodule.val)
        (simplexRefMeasure ι) :=
      (integrable_eval_simplexRefMeasure (Q.toSubmodule.val * R.toSubmodule.val)).congr
        (Filter.Eventually.of_forall fun p ↦ by simp)
    simp only [simplexIntegral_def, toSubmodule_add, Submodule.coe_add, eval_add, add_mul]
    exact integral_add hint1 hint2
  smul_left P Q a := by
    simp only [simplexIntegral_def, toSubmodule_smul, SetLike.val_smul, smul_eval,
      mul_assoc, starRingEnd_apply, star_trivial]
    exact integral_const_mul _ _
  definite P h := by
    have hint0 : simplexIntegral ι (fun r ↦ (eval r P.toSubmodule.val) ^ 2) = 0 := by
      simpa [sq] using h
    exact SimplexHomogPoly.ext (eq_zero_of_simplexIntegral_sq_eq_zero hint0)

/-- The `L²(Δ^ι)` norm structure on `SimplexHomogPoly ι K`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SimplexHomogPoly ι K) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SimplexHomogPoly ι K) _ _ _ (simplexCore ι K)

/-- The `L²(Δ^ι)` real inner-product space structure on `SimplexHomogPoly ι K`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (SimplexHomogPoly ι K) :=
  InnerProductSpace.ofCore (simplexCore ι K).toCore

theorem inner_def (P Q : SimplexHomogPoly ι K) :
    ⟪P, Q⟫_ℝ = simplexIntegral ι (fun r ↦ eval r P.toSubmodule.val * eval r Q.toSubmodule.val) :=
        (rfl)

end SimplexHomogPoly

end SimplexHilbert

section SimplexEmbeddings

variable {ι : Type*} [Fintype ι] {K : ℕ}

variable (ι) in
/-- Embed a monomial `monomialPoly ι k` of degree `K` into `SimplexHomogPoly ι K`. -/
def SimplexHomogPoly.ofMonomial (k : ι → ℕ) (hk : ∑ i, k i = K) : SimplexHomogPoly ι K :=
  ⟨⟨monomialPoly ι k, hk ▸ isHomogeneous_monomialPoly k⟩⟩

@[simp]
theorem SimplexHomogPoly.toSubmodule_ofMonomial (k : ι → ℕ) (hk : ∑ i, k i = K) :
    (SimplexHomogPoly.ofMonomial ι k hk).toSubmodule.val = monomialPoly ι k := (rfl)

variable (ι) in
/-- Embed a multinomial `multinomialPoly ι k` of degree `K` into `SimplexHomogPoly ι K`. -/
def SimplexHomogPoly.ofMultinomial (k : ι → ℕ) (hk : ∑ i, k i = K) : SimplexHomogPoly ι K :=
  ⟨⟨multinomialPoly ι k, hk ▸ isHomogeneous_multinomialPoly k⟩⟩

@[simp]
theorem SimplexHomogPoly.toSubmodule_ofMultinomial (k : ι → ℕ) (hk : ∑ i, k i = K) :
    (SimplexHomogPoly.ofMultinomial ι k hk).toSubmodule.val = multinomialPoly ι k := (rfl)

end SimplexEmbeddings

/-! ### Index type and Factorial-Sum Matrix `FS` -/

/-- Index type of `ι`-tuples summing to `K`: `Mlt[K](ι)`. -/
@[ext]
structure PiAntidiagIdx (ι : Type*) [Fintype ι] (K : ℕ) : Type _ where
  /-- Multi-index coordinate counts. -/
  toFun : ι → ℕ
  /-- Sum of coordinates equals total degree `K`. -/
  sum_eq : ∑ i, toFun i = K

section IndexOps

variable (ι : Type*) [Fintype ι]

instance instDecidableEqPiAntidiagIdx (K : ℕ) : DecidableEq (PiAntidiagIdx ι K) :=
  fun k l ↦ decidable_of_iff (k.toFun = l.toFun)
    ⟨fun h ↦ by cases k; cases l; subst h; rfl, fun h ↦ congrArg PiAntidiagIdx.toFun h⟩

instance instFintypePiAntidiagIdx (K : ℕ) : Fintype (PiAntidiagIdx ι K) := by
  classical
  exact Fintype.ofEquiv ↥((Finset.univ : Finset ι).piAntidiag K)
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_piAntidiag.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.toFun, Finset.mem_piAntidiag.mpr ⟨k.sum_eq, fun i _ ↦ Finset.mem_univ i⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem piAntidiagIdx_card_pos [Nonempty ι] (K : ℕ) : Nonempty (PiAntidiagIdx ι K) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨⟨fun i ↦ if i = i₀ then K else 0, ?_⟩⟩
  simp

/-- The factorial-of-sums Gram-like matrix `FS_{k, l} = ∏ i, (k(i) + l(i))!` indexed by
`PiAntidiagIdx ι K`. -/
def factSumMatrix (K : ℕ) : Matrix (PiAntidiagIdx ι K) (PiAntidiagIdx ι K) ℝ :=
  Matrix.of fun k l ↦ ∏ i, (((k.toFun i + l.toFun i)! : ℕ) : ℝ)

@[simp]
theorem factSumMatrix_apply (K : ℕ) (k l : PiAntidiagIdx ι K) :
    factSumMatrix ι K k l = ∏ i, (((k.toFun i + l.toFun i)! : ℕ) : ℝ) := (rfl)

theorem factSumMatrix_isSymm (K : ℕ) : (factSumMatrix ι K).IsSymm := by
  ext k l
  simp [add_comm]

end IndexOps

section SimplexInnerOps

variable (ι : Type*) [Fintype ι] [Nonempty ι]

theorem inner_ofMonomial (K : ℕ) (k l : PiAntidiagIdx ι K) :
    ⟪SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq,
        SimplexHomogPoly.ofMonomial ι l.toFun l.sum_eq⟫_ℝ =
      factSumMatrix ι K k l / (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) := by
  rw [SimplexHomogPoly.inner_def]
  simp only [SimplexHomogPoly.toSubmodule_ofMonomial]
  have hpow : (fun r : ι → ℝ ↦
      eval r (monomialPoly ι k.toFun) * eval r (monomialPoly ι l.toFun)) =
      fun r ↦ ∏ i, r i ^ (k.toFun i + l.toFun i) := by
    ext r
    simp only [eval_monomialPoly, ← Finset.prod_mul_distrib, ← pow_add]
  rw [hpow, simplexIntegral_pow]
  have hsum : ∑ i, (k.toFun i + l.toFun i) = 2 * K := by
    rw [Finset.sum_add_distrib, k.sum_eq, l.sum_eq, two_mul]
  rw [hsum, factSumMatrix_apply]

theorem inner_ofMultinomial (K : ℕ) (k l : PiAntidiagIdx ι K) :
    ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq,
        SimplexHomogPoly.ofMultinomial ι l.toFun l.sum_eq⟫_ℝ =
      multinomialCoeff ι k.toFun * multinomialCoeff ι l.toFun * factSumMatrix ι K k l /
        (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) := by
  rw [SimplexHomogPoly.inner_def]
  simp only [SimplexHomogPoly.toSubmodule_ofMultinomial]
  have hpow : (fun r : ι → ℝ ↦
      eval r (multinomialPoly ι k.toFun) * eval r (multinomialPoly ι l.toFun)) =
      fun r ↦ (multinomialCoeff ι k.toFun * multinomialCoeff ι l.toFun) *
        ∏ i, r i ^ (k.toFun i + l.toFun i) := by
    ext r
    simp only [eval_multinomialPoly, mul_assoc]
    rw [mul_left_comm (∏ i, r i ^ k.toFun i) (multinomialCoeff ι l.toFun)
        (∏ i, r i ^ l.toFun i), ← Finset.prod_mul_distrib]
    simp_rw [← pow_add]
  rw [hpow, simplexIntegral_def, integral_const_mul,
    ← simplexIntegral_def (f := fun r ↦ ∏ i, r i ^ (k.toFun i + l.toFun i)), simplexIntegral_pow]
  have hsum : ∑ i, (k.toFun i + l.toFun i) = 2 * K := by
    rw [Finset.sum_add_distrib, k.sum_eq, l.sum_eq, two_mul]
  rw [hsum, factSumMatrix_apply]
  ring

/-- `factSumMatrix ι K` is symmetric positive definite. -/
theorem factSumMatrix_posDef (K : ℕ) : (factSumMatrix ι K).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨factSumMatrix_isSymm ι K, fun v hv ↦ ?_⟩
  let P : SimplexHomogPoly ι K :=
    ∑ k : PiAntidiagIdx ι K, v k • SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq
  have hP_ne0 : P ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, v k₀ ≠ 0 := Function.ne_iff.mp hv
    intro hP
    have hcoeff : P.toSubmodule.val.coeff (expFinsupp k₀.toFun) = v k₀ := by
      have hP1 : P.toSubmodule.val =
          ∑ k : PiAntidiagIdx ι K, C (v k) * monomialPoly ι k.toFun := by
        rw [SimplexHomogPoly.toSubmodule_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [SetLike.val_smul, smul_eq_C_mul]
      rw [hP1, coeff_sum]
      simp_rw [monomialPoly_def, C_mul_monomial, mul_one]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hne
        have hexp : expFinsupp k.toFun ≠ expFinsupp k₀.toFun := fun heq ↦ hne <| by
          ext i
          simpa using Finsupp.ext_iff.mp heq i
        simp [coeff_monomial, hexp.symm]
      · simp
    rw [hP] at hcoeff
    simp only [SimplexHomogPoly.toSubmodule_zero, ZeroMemClass.coe_zero,
      AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hk₀ hcoeff.symm
  have hnorm_pos : 0 < ⟪P, P⟫_ℝ := real_inner_self_pos.mpr hP_ne0
  have hquad : ⟪P, P⟫_ℝ =
      (star v ⬝ᵥ (factSumMatrix ι K).mulVec v) /
        (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) := by
    dsimp only [P]
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_ofMonomial]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hquad] at hnorm_pos
  have hden_pos : (0 : ℝ) < (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) := by positivity
  exact (div_pos_iff_of_pos_right hden_pos).mp hnorm_pos

theorem isUnit_factSumMatrix_det (K : ℕ) : IsUnit (factSumMatrix ι K).det :=
  (factSumMatrix_posDef ι K).det_pos.ne'.isUnit

end SimplexInnerOps


end MvPolynomial
