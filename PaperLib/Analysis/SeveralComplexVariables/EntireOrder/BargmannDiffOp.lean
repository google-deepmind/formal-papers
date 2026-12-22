module

public import PaperLib.Analysis.FockSpace.MultiPartialDeriv
public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Analysis.SeveralComplexVariables.EntireOrder.Basic

import PaperLib.Analysis.FockSpace.ProductFock
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Algebra.Order.Antidiag.Moments
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Bargmann--Fischer Spherical Domination and Polynomial Differential Operators on `ℂᵈ`

This module continues `PaperLib.Analysis.SeveralComplexVariables.EntireOrder.Basic` with:
1. **Bargmann--Fischer spherical domination and Stirling bounds**:
   the dimensional constant `Complex.bargmannSphereConst` ($C_d = 1 / \sqrt{(d - 1)!}$),
   the sharp Fischer--spherical estimate
   `Complex.fischerNorm_le_bargmannSphereConst_mul_sqrt_factorial`
   ($\|f_m\|_F \le C_d \sqrt{(m + d - 1)!} \sup_{\theta \in \mathbb{S}^{2d-1}} |f_m(\theta)|$),
   and the eventual and uniform-constant Stirling-type Fischer norm decay estimates for entire
   functions of order $\le \rho$.
2. **Constant-coefficient polynomial differential operators on entire functions**:
   `Complex.polyDiffOp` ($Q(D) f = \sum_\alpha c_\alpha \partial^\alpha f$), linearity,
   differentiability, action on homogeneous Taylor polynomials
   (`Complex.homogTaylorMvPoly_polyDiffOp`), and convolution formula for homogeneous components
   of products (`Complex.homogTaylorMvPoly_mul_eval`).

## Main declarations

* `Complex.bargmannSphereConst`, `Complex.bargmannSphereConst_def`,
  `Complex.bargmannSphereConst_pos`,
  `Complex.fischerNorm_le_bargmannSphereConst_mul_sqrt_factorial`,
  `Complex.fischerNorm_homogTaylorMvPoly_le_sqrt_factorial`,
  `Complex.fischerNorm_homogTaylorMvPoly_eventually_le_stirling`,
  `Complex.exists_pos_fischerNorm_homogTaylorMvPoly_le_stirling`.
* `Complex.polyDiffOp`, `Complex.polyDiffOp_def`, `Complex.polyDiffOp_zero_fun`,
  `Complex.polyDiffOp_zero`, `Complex.differentiable_polyDiffOp`, `Complex.polyDiffOp_add`,
  `Complex.polyDiffOp_const_smul`, `Complex.polyDiffOp_neg`, `Complex.polyDiffOp_sub`,
  `Complex.holomorphicTaylorCoeff_multiPartialDeriv`, `Complex.holomorphicTaylorCoeff_finsetSum`,
  `Complex.holomorphicTaylorCoeff_const_smul`, `Complex.homogTaylorMvPoly_polyDiffOp`,
  `Complex.homogTaylorMvPoly_mul_eval`.

## References

* J. M. Aldaz, H. Render, *Fischer decompositions for entire functions of sufficiently low
  order*, arXiv:2403.10419 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### 1. Bargmann--Fischer Spherical Domination and Stirling Bounds -/

section BargmannFischer

private lemma continuous_eval_mvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) =
      fun z ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin d, z j ^ α j := by
    ext z; exact MvPolynomial.eval_eq' z P
  rw [heq]
  fun_prop

private lemma differentiable_finset_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin d → ℂ) → ℂ} (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : Differentiable ℂ (fun z ↦ ∏ i ∈ s, F i z) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hmul : Differentiable ℂ (fun z ↦ F a z * ∏ i ∈ s, F i z) := h1.fun_mul h2
    simpa only [Finset.prod_insert ha] using hmul

private lemma differentiable_eval_mvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) =
      fun z ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin d, z j ^ α j := by
    ext z; exact MvPolynomial.eval_eq' z P
  rw [heq]
  exact Differentiable.fun_sum fun α _ ↦
    (differentiable_finset_prod Finset.univ fun j _ ↦ (differentiable_apply j).pow _).const_mul _

private lemma weight_one_eq_degree {d : ℕ} (α : Fin d →₀ ℕ) :
    Finsupp.weight 1 α = α.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_eq_sum]
  simp [Finsupp.sum_fintype]

private lemma integrable_finset_sum_aux {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_aux {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The sharp dimensional constant `C_d = 1 / √((d - 1)!)` relating the Fischer norm of a
homogeneous polynomial to its spherical supremum on `ℂᵈ`. -/
noncomputable def bargmannSphereConst (d : ℕ) : ℝ :=
  (Real.sqrt ((d - 1).factorial : ℝ))⁻¹

/-- Definitional unfolding of `Complex.bargmannSphereConst`. -/
theorem bargmannSphereConst_def (d : ℕ) :
    bargmannSphereConst d = (Real.sqrt ((d - 1).factorial : ℝ))⁻¹ := by
  rw [bargmannSphereConst]

/-- `bargmannSphereConst d` is strictly positive for all `d : ℕ`. -/
theorem bargmannSphereConst_pos (d : ℕ) : 0 < bargmannSphereConst d := by
  rw [bargmannSphereConst_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))

private lemma integral_norm_eval_sq_gaussianPiMeasure {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    (∫ z : Fin d → ℂ, ‖MvPolynomial.eval z P‖ ^ 2 ∂gaussianPiMeasure 1 d) =
      MvPolynomial.fischerNorm P ^ 2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hre : (∫ z : Fin d → ℂ, conj (MvPolynomial.eval z P) * MvPolynomial.eval z P
      ∂gaussianPiMeasure 1 d) = ((MvPolynomial.fischerNorm P ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ z : Fin d → ℂ, conj (MvPolynomial.eval z P) * MvPolynomial.eval z P =
        ∑ α ∈ P.support, ∑ β ∈ P.support,
          (conj (P.coeff α) * P.coeff β) *
            ((∏ j : Fin d, conj (z j) ^ α j) * (∏ j : Fin d, z j ^ β j)) := by
      intro z
      rw [MvPolynomial.eval_eq', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [map_mul, map_prod, map_pow]
      ring
    simp_rw [hterm]
    have hint_pair : ∀ α β : Fin d →₀ ℕ,
        Integrable (fun z : Fin d → ℂ ↦
          (conj (P.coeff α) * P.coeff β) *
            ((∏ j : Fin d, conj (z j) ^ α j) * (∏ j : Fin d, z j ^ β j)))
          (gaussianPiMeasure 1 d) := by
      intro α β
      have h1 : MemLp (fun z : Fin d → ℂ ↦ ∏ j : Fin d, conj (z j) ^ α j) 2
          (gaussianPiMeasure 1 d) := by
        have h := memLp_monomial_gaussianPiMeasure (d := d) zero_lt_one (fun j ↦ α j)
        have hnorm : ∀ z : Fin d → ℂ,
            ‖∏ j : Fin d, conj (z j) ^ α j‖ = ‖∏ j : Fin d, z j ^ α j‖ := fun z ↦ by
          simp only [norm_prod, norm_pow, RCLike.norm_conj]
        have hmeas : AEStronglyMeasurable (fun z : Fin d → ℂ ↦ ∏ j : Fin d, conj (z j) ^ α j)
            (gaussianPiMeasure 1 d) := (by fun_prop : Continuous _).aestronglyMeasurable
        exact h.of_le_mul (c := 1) hmeas (ae_of_all _ fun z ↦ by rw [one_mul, hnorm z])
      have h2 := memLp_monomial_gaussianPiMeasure (d := d) zero_lt_one (fun j ↦ β j)
      exact (h1.integrable_mul h2).const_mul _
    rw [integral_finset_sum_aux _ fun α _ ↦ integrable_finset_sum_aux _ fun β _ ↦ hint_pair α β]
    have hinner : ∀ α ∈ P.support,
        (∫ z : Fin d → ℂ, ∑ β ∈ P.support, (conj (P.coeff α) * P.coeff β) *
          ((∏ j : Fin d, conj (z j) ^ α j) * (∏ j : Fin d, z j ^ β j))
          ∂gaussianPiMeasure 1 d) =
          (MvPolynomial.multiFactorial α : ℂ) * conj (P.coeff α) * P.coeff α := by
      intro α hα
      rw [integral_finset_sum_aux _ fun β _ ↦ hint_pair α β]
      have heval : ∀ β ∈ P.support,
          (∫ z : Fin d → ℂ, (conj (P.coeff α) * P.coeff β) *
            ((∏ j : Fin d, conj (z j) ^ α j) * (∏ j : Fin d, z j ^ β j))
            ∂gaussianPiMeasure 1 d) =
            if β = α then (MvPolynomial.multiFactorial α : ℂ) * conj (P.coeff α) * P.coeff α
            else 0 := by
        intro β _
        rw [integral_const_mul,
          integral_conj_monomial_mul_monomial_gaussianPiMeasure zero_lt_one
            (fun j ↦ α j) (fun j ↦ β j)]
        have heq_iff : (fun j : Fin d ↦ α j) = (fun j : Fin d ↦ β j) ↔ β = α := by
          constructor
          · intro h; ext j; exact (congr_fun h j).symm
          · intro h; subst h; rfl
        simp only [heq_iff, Complex.ofReal_one, one_pow, div_one]
        split_ifs with hβα
        · subst hβα
          have hmf : (∏ j : Fin d, (β j).factorial : ℂ) =
              (MvPolynomial.multiFactorial β : ℂ) := by
            rw [MvPolynomial.multiFactorial_def,
              Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero)]
            norm_cast
          rw [hmf]; ring
        · rw [mul_zero]
      rw [Finset.sum_congr rfl heval, Finset.sum_ite_eq' P.support α, ite_eq_left hα]
    rw [Finset.sum_congr rfl hinner]
    have hfi := MvPolynomial.fischerInner_self_eq_fischerNorm_sq P
    rw [MvPolynomial.fischerInner_def] at hfi
    convert hfi using 1
    simp [RCLike.star_def]
  have hcast : ((∫ z : Fin d → ℂ, ‖MvPolynomial.eval z P‖ ^ 2 ∂gaussianPiMeasure 1 d : ℝ) : ℂ) =
      ((MvPolynomial.fischerNorm P ^ 2 : ℝ) : ℂ) := by
    rw [← hre, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
  exact Complex.ofReal_injective hcast

private lemma integral_euclideanNormSq_pow_gaussianPiMeasure {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (∫ z : Fin d → ℂ, euclideanNormSq z ^ m ∂gaussianPiMeasure 1 d) =
      (((m + d - 1).factorial : ℝ) / ((d - 1).factorial : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hexpand : ∀ z : Fin d → ℂ, euclideanNormSq z ^ m =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
        (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j := by
    intro z
    rw [euclideanNormSq_def, Finset.sum_pow_eq_sum_piAntidiag]
  simp_rw [hexpand]
  have hint : ∀ α : Fin d → ℕ,
      Integrable (fun z : Fin d → ℂ ↦
        (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j)
        (gaussianPiMeasure 1 d) := by
    intro α
    have h1 := memLp_monomial_gaussianPiMeasure (d := d) zero_lt_one α
    have h2 : Integrable (fun z : Fin d → ℂ ↦ ‖∏ j : Fin d, z j ^ α j‖ ^ 2)
        (gaussianPiMeasure 1 d) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous _).aestronglyMeasurable).mp h1
    have heq : (fun z : Fin d → ℂ ↦
        (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j) =
        fun z : Fin d → ℂ ↦ (Nat.multinomial Finset.univ α : ℝ) * ‖∏ j : Fin d, z j ^ α j‖ ^ 2 := by
      ext z
      congr 1
      simp only [norm_prod, norm_pow, ← Finset.prod_pow, ← pow_mul, mul_comm 2 (α _)]
    rw [heq]
    exact h2.const_mul _
  rw [integral_finset_sum_aux _ fun α _ ↦ hint α]
  have hterm : ∀ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
      (∫ z : Fin d → ℂ, (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j
        ∂gaussianPiMeasure 1 d) = (m.factorial : ℝ) := by
    intro α hα
    rw [integral_const_mul]
    have hprod_int : (∫ z : Fin d → ℂ, ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j ∂gaussianPiMeasure 1 d) =
        (∏ j : Fin d, (α j).factorial : ℝ) := by
      have hc := integral_conj_monomial_mul_monomial_gaussianPiMeasure (d := d) zero_lt_one α α
      simp only [↓reduceIte, Complex.ofReal_one, one_pow, div_one] at hc
      have hcast :
          ((∫ z : Fin d → ℂ, ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j ∂gaussianPiMeasure 1 d : ℝ) : ℂ) =
          ((∏ j : Fin d, (α j).factorial : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        have heq_f : (fun z : Fin d → ℂ ↦ ((∏ j : Fin d, (‖z j‖ ^ 2) ^ α j : ℝ) : ℂ)) =
            fun z : Fin d → ℂ ↦ (∏ j : Fin d, conj (z j) ^ α j) * (∏ j : Fin d, z j ^ α j) := by
          ext z
          rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Complex.ofReal_pow, ← mul_pow, Complex.conj_mul', Complex.ofReal_pow]
        rw [heq_f, hc]
        norm_cast
      exact Complex.ofReal_injective hcast
    rw [hprod_int, ← Nat.cast_prod, ← Nat.cast_mul, mul_comm, Nat.multinomial_spec Finset.univ α,
      (Finset.mem_piAntidiag.mp hα).1]
  have hcard : ((Finset.univ : Finset (Fin d)).piAntidiag m).card = (m + d - 1).choose (d - 1) := by
    have hsum := Finset.sum_piAntidiag_choose (s := (Finset.univ : Finset (Fin d)))
      (i := ⟨0, hd⟩) (Finset.mem_univ _) m 0
    simpa only [Nat.choose_zero_right, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin, zero_add] using hsum
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  have hchoose : (m + d - 1).choose (d - 1) * m.factorial * (d - 1).factorial =
      (m + d - 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ m + d - 1 by omega)
    rw [show m + d - 1 - (d - 1) = m by omega] at h1
    linarith
  have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hfac_ne]
  exact_mod_cast hchoose

/-- **Bargmann--Fischer spherical domination**:
for `1 ≤ d` and every homogeneous polynomial `P : MvPolynomial (Fin d) ℂ` of degree `m`,
`‖P‖_F ≤ bargmannSphereConst d * √((m + d - 1)!) * sphereSupMod (eval · P) 1`. -/
theorem fischerNorm_le_bargmannSphereConst_mul_sqrt_factorial {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} {m : ℕ} (hP : P.IsHomogeneous m) :
    MvPolynomial.fischerNorm P ≤
      bargmannSphereConst d * Real.sqrt ((m + d - 1).factorial : ℝ) *
        sphereSupMod (fun z ↦ MvPolynomial.eval z P) 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let M : ℝ := sphereSupMod (fun z ↦ MvPolynomial.eval z P) 1
  have hM_nn : 0 ≤ M := sphereSupMod_nonneg _ _
  have hpt : ∀ z : Fin d → ℂ, ‖MvPolynomial.eval z P‖ ^ 2 ≤ M ^ 2 * euclideanNormSq z ^ m := by
    intro z
    by_cases hz : z = 0
    · subst hz
      by_cases hm : m = 0
      · subst hm
        have hconst : MvPolynomial.eval 0 P = MvPolynomial.eval (Pi.single ⟨0, hd⟩ (1 : ℂ)) P := by
          have h0 := hP.eval_smul 0 (Pi.single ⟨0, hd⟩ (1 : ℂ))
          simpa using h0
        have hmem : Pi.single ⟨0, hd⟩ (1 : ℂ) ∈ euclideanSphere d 1 := by
          rw [mem_euclideanSphere_iff, euclideanNorm_def, euclideanNormSq_def]
          have hsum : ∑ j : Fin d, ‖(Pi.single ⟨0, hd⟩ (1 : ℂ) : Fin d → ℂ) j‖ ^ 2 = 1 := by
            rw [Finset.sum_eq_single ⟨0, hd⟩]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [hsum, Real.sqrt_one]
        rw [hconst, pow_zero, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_sphereSupMod (continuous_eval_mvPoly P) hmem) 2
      · have h0 := hP.eval_smul 0 (0 : Fin d → ℂ)
        rw [smul_zero, zero_pow hm, zero_mul] at h0
        rw [h0, norm_zero, zero_pow (by norm_num)]
        exact mul_nonneg (sq_nonneg M) (pow_nonneg (euclideanNormSq_nonneg _) m)
    · have hr_pos : 0 < euclideanNorm z :=
        lt_of_le_of_ne (euclideanNorm_nonneg z) (Ne.symm (mt euclideanNorm_eq_zero_iff.mp hz))
      let θ : Fin d → ℂ := (((euclideanNorm z)⁻¹ : ℝ) : ℂ) • z
      have hθ : θ ∈ euclideanSphere d 1 := by
        rw [mem_euclideanSphere_iff, euclideanNorm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have hz_eq : z = ((euclideanNorm z : ℝ) : ℂ) • θ := by
        ext j
        simp only [θ, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_mul]
      conv_lhs => rw [hz_eq]
      rw [hP.eval_smul _ θ, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, euclideanNorm_sq]
      rw [mul_comm (euclideanNormSq z ^ m)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_sphereSupMod (continuous_eval_mvPoly P) hθ) 2)
        (pow_nonneg (euclideanNormSq_nonneg z) m)
  have hint_lhs : Integrable (fun z : Fin d → ℂ ↦ ‖MvPolynomial.eval z P‖ ^ 2)
      (gaussianPiMeasure 1 d) := by
    have hmem : MemLp (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) 2 (gaussianPiMeasure 1 d) := by
      have heval : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) =
          fun z ↦ ∑ α ∈ P.support, P.coeff α * ∏ j : Fin d, z j ^ α j := by
        ext z; exact MvPolynomial.eval_eq' z P
      rw [heval]
      exact memLp_finset_sum_aux P.support fun α _ ↦
        (memLp_monomial_gaussianPiMeasure (d := d) zero_lt_one (fun j ↦ α j)).const_mul (P.coeff α)
    exact (memLp_two_iff_integrable_sq_norm
      (continuous_eval_mvPoly P).aestronglyMeasurable).mp hmem
  have hint_rhs : Integrable (fun z : Fin d → ℂ ↦ M ^ 2 * euclideanNormSq z ^ m)
      (gaussianPiMeasure 1 d) := by
    have hexp : (fun z : Fin d → ℂ ↦ M ^ 2 * euclideanNormSq z ^ m) =
        fun z ↦ M ^ 2 * ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag m,
          (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j := by
      ext z
      rw [euclideanNormSq_def, Finset.sum_pow_eq_sum_piAntidiag]
    rw [hexp]
    refine (integrable_finset_sum_aux _ fun α _ ↦ ?_).const_mul (M ^ 2)
    have h1 := memLp_monomial_gaussianPiMeasure (d := d) zero_lt_one α
    have h2 := (memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous _).aestronglyMeasurable).mp h1
    have heq : (fun z : Fin d → ℂ ↦
        (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin d, (‖z j‖ ^ 2) ^ α j) =
        fun z : Fin d → ℂ ↦ (Nat.multinomial Finset.univ α : ℝ) * ‖∏ j : Fin d, z j ^ α j‖ ^ 2 := by
      ext z; congr 1
      simp only [norm_prod, norm_pow, ← Finset.prod_pow, ← pow_mul, mul_comm 2 (α _)]
    rw [heq]
    exact h2.const_mul _
  have hint_le : (∫ z : Fin d → ℂ, ‖MvPolynomial.eval z P‖ ^ 2 ∂gaussianPiMeasure 1 d) ≤
      ∫ z : Fin d → ℂ, M ^ 2 * euclideanNormSq z ^ m ∂gaussianPiMeasure 1 d :=
    integral_mono hint_lhs hint_rhs hpt
  rw [integral_norm_eval_sq_gaussianPiMeasure, integral_const_mul,
    integral_euclideanNormSq_pow_gaussianPiMeasure hd m] at hint_le
  have hrhs_sq :
      (bargmannSphereConst d * Real.sqrt ((m + d - 1).factorial : ℝ) * M) ^ 2 =
        M ^ 2 * (((m + d - 1).factorial : ℝ) / ((d - 1).factorial : ℝ)) := by
    rw [bargmannSphereConst_def, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  exact le_of_sq_le_sq (hrhs_sq.symm ▸ hint_le)
    (mul_nonneg (mul_nonneg (bargmannSphereConst_pos d).le (Real.sqrt_nonneg _)) hM_nn)

/-- Corollary of `fischerNorm_le_bargmannSphereConst_mul_sqrt_factorial` specialized to
`homogTaylorMvPoly f m`. -/
theorem fischerNorm_homogTaylorMvPoly_le_sqrt_factorial {d : ℕ} (hd : 1 ≤ d)
    (f : (Fin d → ℂ) → ℂ) (m : ℕ) :
    MvPolynomial.fischerNorm (homogTaylorMvPoly f m) ≤
      bargmannSphereConst d * Real.sqrt ((m + d - 1).factorial : ℝ) *
        sphereSupMod (fun z ↦ MvPolynomial.eval z (homogTaylorMvPoly f m)) 1 :=
  fischerNorm_le_bargmannSphereConst_mul_sqrt_factorial hd (isHomogeneous_homogTaylorMvPoly f m)

private lemma factorial_add_sub_one_le {d m : ℕ} (hd : 1 ≤ d) :
    ((m + d - 1).factorial : ℝ) ≤ (m.factorial : ℝ) * ((m + d - 1 : ℕ) : ℝ) ^ (d - 1) := by
  have hnat : (m + d - 1).factorial ≤ m.factorial * (m + d - 1) ^ (d - 1) := by
    have hsplit : m + d - 1 = m + (d - 1) := by omega
    rw [hsplit]
    clear hsplit hd
    induction (d - 1) with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      calc (m + k + 1) * (m + k).factorial
          ≤ (m + k + 1) * (m.factorial * (m + k) ^ k) := Nat.mul_le_mul_left _ ih
        _ ≤ (m + k + 1) * (m.factorial * (m + k + 1) ^ k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
        _ = m.factorial * ((m + k + 1) ^ k * (m + k + 1)) := by ring
  exact_mod_cast hnat

private lemma sqrt_factorial_add_sub_one_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Real.sqrt ((m + d - 1).factorial : ℝ) ≤
      2 * Real.sqrt Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmd_pos : (0 : ℝ) < ((m + d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_md : (m : ℝ) ≤ ((m + d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ m + d - 1 by omega)
  have hstirl := Real.factorial_lt_stirling_robbins hm
  have hexp_lt : Real.exp (1 / (12 * (m : ℝ))) < Real.sqrt 2 := by
    have h1 : 1 / (12 * (m : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h2 : Real.exp (1 / (12 * (m : ℝ))) ≤ Real.exp (1 / 12) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (1 / 12 : ℝ) < Real.sqrt 2 := by
      have hpow : Real.exp (1 / 12 : ℝ) ^ 12 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      have hsqrt_pow : Real.sqrt 2 ^ 12 = 64 := by
        rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
      have hexp1 : Real.exp 1 < 64 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlt : Real.exp (1 / 12 : ℝ) ^ 12 < Real.sqrt 2 ^ 12 := by linarith
      exact lt_of_pow_lt_pow_left₀ 12 (Real.sqrt_nonneg 2) hlt
    exact h2.trans_lt h3
  have hfac_lt : (m.factorial : ℝ) ≤
      2 * Real.sqrt (Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    have hmul : Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.exp (1 / (12 * (m : ℝ))) ≤
        2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      rw [show 2 * Real.pi * (m : ℝ) = 2 * (Real.pi * (m : ℝ)) by ring,
        Real.sqrt_mul (by norm_num)]
      have hsq2 : Real.sqrt 2 * Real.exp (1 / (12 * (m : ℝ))) ≤ 2 := by
        calc Real.sqrt 2 * Real.exp (1 / (12 * (m : ℝ)))
            ≤ Real.sqrt 2 * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left hexp_lt.le (Real.sqrt_nonneg 2)
          _ = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.sqrt (Real.pi * (m : ℝ)) * Real.exp (1 / (12 * (m : ℝ)))
          = (Real.sqrt 2 * Real.exp (1 / (12 * (m : ℝ)))) *
              Real.sqrt (Real.pi * (m : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt (Real.pi * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
    calc (m.factorial : ℝ)
        ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
            Real.exp (1 / (12 * (m : ℝ))) := hstirl.le
      _ = (Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.exp (1 / (12 * (m : ℝ)))) *
            ((m : ℝ) / Real.exp 1) ^ m := by ring
      _ ≤ 2 * Real.sqrt (Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
  have hsq_le : ((m + d - 1).factorial : ℝ) ≤
      (2 * Real.sqrt Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2)) ^ 2 := by
    have hfac_comb : ((m + d - 1).factorial : ℝ) ≤
        2 * Real.sqrt (Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
          ((m + d - 1 : ℕ) : ℝ) ^ (d - 1) :=
      (factorial_add_sub_one_le hd).trans (mul_le_mul_of_nonneg_right hfac_lt (by positivity))
    have h2_le_4 : (2 : ℝ) * Real.sqrt (Real.pi * (m : ℝ)) ≤
        4 * Real.pi * ((m + d - 1 : ℕ) : ℝ) := by
      have hsq_pm : Real.sqrt (Real.pi * (m : ℝ)) ≤ Real.pi * (m : ℝ) := by
        have h1 : 1 ≤ Real.pi * (m : ℝ) := by
          have hpi : 2 ≤ Real.pi := Real.two_le_pi
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith
        have hle : Real.pi * (m : ℝ) ≤ (Real.pi * (m : ℝ)) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq (by linarith)])
      nlinarith [Real.pi_pos]
    have hrhs_expand :
        (2 * Real.sqrt Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2)) ^ 2 =
        4 * Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ d * ((m : ℝ) / Real.exp 1) ^ m := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
        ← Real.rpow_natCast (((m + d - 1 : ℕ) : ℝ) ^ _) 2,
        ← Real.rpow_mul hmd_pos.le,
        ← Real.rpow_natCast (((m : ℝ) / Real.exp 1) ^ _) 2,
        ← Real.rpow_mul (by positivity)]
      have hd2 : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
      have hm2 : ((m : ℝ) / 2) * ((2 : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
      rw [hd2, hm2, Real.rpow_natCast, Real.rpow_natCast]
      ring
    rw [hrhs_expand]
    have hpow_split : ((m + d - 1 : ℕ) : ℝ) ^ d =
        ((m + d - 1 : ℕ) : ℝ) * ((m + d - 1 : ℕ) : ℝ) ^ (d - 1) := by
      generalize ((m + d - 1 : ℕ) : ℝ) = N
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    rw [hpow_split]
    calc ((m + d - 1).factorial : ℝ)
        ≤ 2 * Real.sqrt (Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
            ((m + d - 1 : ℕ) : ℝ) ^ (d - 1) := hfac_comb
      _ = (2 * Real.sqrt (Real.pi * (m : ℝ))) *
            (((m + d - 1 : ℕ) : ℝ) ^ (d - 1) * ((m : ℝ) / Real.exp 1) ^ m) := by ring
      _ ≤ (4 * Real.pi * ((m + d - 1 : ℕ) : ℝ)) *
            (((m + d - 1 : ℕ) : ℝ) ^ (d - 1) * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_right h2_le_4 (by positivity)
      _ = 4 * Real.pi * (((m + d - 1 : ℕ) : ℝ) * ((m + d - 1 : ℕ) : ℝ) ^ (d - 1)) *
            ((m : ℝ) / Real.exp 1) ^ m := by ring
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

/-- **Eventual Stirling-type Fischer norm bound**: for `1 ≤ d`, an entire function
`f : (Fin d → ℂ) → ℂ` of order `≤ ρ` (`0 ≤ ρ`), and every `ε > 0`, there exists `m₀ ≥ 1` such
that for all `m ≥ m₀`,
`‖f_m‖_F ≤ 2 √π C_d e^{-m/2} (m + d - 1)^{d/2} m^{m (1/2 - 1/(ρ + ε))}`. -/
theorem fischerNorm_homogTaylorMvPoly_eventually_le_stirling {d : ℕ} (hd : 1 ≤ d)
    {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : mvEntireOrder f ≤ (ρ : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ ≥ 1, ∀ m ≥ m₀,
      MvPolynomial.fischerNorm (homogTaylorMvPoly f m) ≤
        2 * Real.sqrt Real.pi * bargmannSphereConst d * Real.exp (-(m : ℝ) / 2) *
          ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) := by
  obtain ⟨m₀, hm₀⟩ := (mvEntireOrder_le_iff_forall_taylor_bound hf hρ).mp hord ε hε
  refine ⟨max m₀ 1, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right m₀ 1).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h1 := fischerNorm_homogTaylorMvPoly_le_sqrt_factorial hd f m
  have h2 := hm₀ m ((le_max_left m₀ 1).trans hm)
  have h3 := sqrt_factorial_add_sub_one_le hd hm1
  have hfac_nn : 0 ≤ bargmannSphereConst d *
      (2 * Real.sqrt Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2)) :=
    mul_nonneg (bargmannSphereConst_pos d).le (by positivity)
  have hcomb : MvPolynomial.fischerNorm (homogTaylorMvPoly f m) ≤
      bargmannSphereConst d *
        (2 * Real.sqrt Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2)) *
        ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ :=
    h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 (bargmannSphereConst_pos d).le)
      h2 (sphereSupMod_nonneg _ _) hfac_nn)
  refine hcomb.trans_eq ?_
  have hexp_rpow : ((m : ℝ) / Real.exp 1) ^ ((m : ℝ) / 2) =
      (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-(m : ℝ) / 2) := by
    rw [Real.div_rpow hm_pos.le (Real.exp_pos 1).le, div_eq_mul_inv,
      ← Real.exp_mul, one_mul, ← Real.exp_neg]
    congr 2; ring
  have hm_rpow : (m : ℝ) ^ ((m : ℝ) / 2) * ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹ =
      (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) := by
    rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]
    congr 1; ring
  rw [hexp_rpow]
  calc bargmannSphereConst d *
        (2 * Real.sqrt Real.pi * ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          ((m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-(m : ℝ) / 2))) *
        ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹
      = 2 * Real.sqrt Real.pi * bargmannSphereConst d * Real.exp (-(m : ℝ) / 2) *
          ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          ((m : ℝ) ^ ((m : ℝ) / 2) * ((m : ℝ) ^ ((m : ℝ) / (ρ + ε)))⁻¹) := by ring
    _ = 2 * Real.sqrt Real.pi * bargmannSphereConst d * Real.exp (-(m : ℝ) / 2) *
          ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) := by rw [hm_rpow]

/-- **All-`m ≥ 1` Stirling-type Fischer norm bound with an `f`-dependent constant `A₀ > 0`**:
for `1 ≤ d`, entire `f` of order `≤ ρ` (`0 ≤ ρ`), and every `ε > 0`, there exists `A₀ > 0` such
that for all `m ≥ 1`,
`‖f_m‖_F ≤ A₀ * ((m + d - 1)^{d/2} / (√e)^m) * m^{m (1/2 - 1/(ρ + ε))}`. -/
theorem exists_pos_fischerNorm_homogTaylorMvPoly_le_stirling {d : ℕ} (hd : 1 ≤ d)
    {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hord : mvEntireOrder f ≤ (ρ : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ > 0, ∀ m ≥ 1,
      MvPolynomial.fischerNorm (homogTaylorMvPoly f m) ≤
        A₀ * (((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / Real.exp (1 / 2) ^ m) *
          (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) := by
  obtain ⟨m₀, hm₀1, hm₀⟩ := fischerNorm_homogTaylorMvPoly_eventually_le_stirling hd hf hρ hord hε
  let base : ℝ := 2 * Real.sqrt Real.pi * bargmannSphereConst d
  let w : ℕ → ℝ := fun m ↦
    (((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / Real.exp (1 / 2) ^ m) *
      (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε)))
  have hw_pos : ∀ m ≥ 1, 0 < w m := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmd_pos : (0 : ℝ) < ((m + d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [w]
    positivity
  let A₀ : ℝ :=
    base + ∑ m ∈ Finset.Ico 1 m₀, MvPolynomial.fischerNorm (homogTaylorMvPoly f m) / w m
  have hbase_pos : 0 < base := by
    dsimp only [base]
    exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) (bargmannSphereConst_pos d)
  have hsum_nn :
      0 ≤ ∑ m ∈ Finset.Ico 1 m₀, MvPolynomial.fischerNorm (homogTaylorMvPoly f m) / w m :=
    Finset.sum_nonneg fun m hm ↦
      div_nonneg (MvPolynomial.fischerNorm_nonneg _) (hw_pos m (Finset.mem_Ico.mp hm).1).le
  refine ⟨A₀, by linarith, fun m hm ↦ ?_⟩
  have hexp_eq : Real.exp (-(m : ℝ) / 2) = (Real.exp (1 / 2) ^ m)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1; ring
  by_cases hlt : m < m₀
  · have hmem : m ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨hm, hlt⟩
    have hle_sum : MvPolynomial.fischerNorm (homogTaylorMvPoly f m) / w m ≤ A₀ := by
      have hsingle := Finset.single_le_sum
        (f := fun n ↦ MvPolynomial.fischerNorm (homogTaylorMvPoly f n) / w n)
        (fun n hn ↦ div_nonneg (MvPolynomial.fischerNorm_nonneg _)
          (hw_pos n (Finset.mem_Ico.mp hn).1).le) hmem
      linarith
    have h1 := (div_le_iff₀ (hw_pos m hm)).mp hle_sum
    simpa only [w, mul_assoc] using h1
  · push Not at hlt
    have h1 := hm₀ m hlt
    have hbase_le : base ≤ A₀ := by linarith
    have heq : 2 * Real.sqrt Real.pi * bargmannSphereConst d * Real.exp (-(m : ℝ) / 2) *
        ((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
        (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) = base * w m := by
      dsimp only [base, w]
      rw [hexp_eq]
      ring
    rw [heq] at h1
    calc MvPolynomial.fischerNorm (homogTaylorMvPoly f m)
        ≤ base * w m := h1
      _ ≤ A₀ * w m := mul_le_mul_of_nonneg_right hbase_le (hw_pos m hm).le
      _ = A₀ * (((m + d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) / Real.exp (1 / 2) ^ m) *
            (m : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / (ρ + ε))) := by dsimp only [w]; ring

end BargmannFischer

/-! ### 2. Constant-Coefficient Polynomial Differential Operators on Entire Functions -/

section PolyDiffOp

/-- Constant-coefficient polynomial differential operator `Q(D) f = ∑_{α ∈ Q.support} c_α ∂^α f`
acting on functions `f : (Fin d → ℂ) → ℂ`, where `∂^α` is `Complex.multiPartialDeriv`. -/
noncomputable def polyDiffOp {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ) :
    (Fin d → ℂ) → ℂ :=
  ∑ α ∈ Q.support, Q.coeff α • multiPartialDeriv (fun j ↦ α j) f

/-- Definitional unfolding of `Complex.polyDiffOp`. -/
theorem polyDiffOp_def {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ) :
    polyDiffOp Q f = ∑ α ∈ Q.support, Q.coeff α • multiPartialDeriv (fun j ↦ α j) f := by
  rw [polyDiffOp]

/-- `polyDiffOp Q` applied to the zero function is `0`. -/
@[simp, grind =]
theorem polyDiffOp_zero_fun {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    polyDiffOp Q (0 : (Fin d → ℂ) → ℂ) = 0 := by
  simp [polyDiffOp]

/-- `polyDiffOp 0` is the zero operator. -/
@[simp, grind =]
theorem polyDiffOp_zero {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    polyDiffOp (0 : MvPolynomial (Fin d) ℂ) f = 0 := by
  simp [polyDiffOp]

/-- `polyDiffOp Q` preserves entire functions. -/
theorem differentiable_polyDiffOp {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (polyDiffOp Q f) := by
  rw [polyDiffOp_def]
  exact Differentiable.sum fun α _ ↦ (differentiable_multiPartialDeriv _ hf).const_smul _

/-- `polyDiffOp Q` is additive on entire functions. -/
theorem polyDiffOp_add {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) {f g : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    polyDiffOp Q (f + g) = polyDiffOp Q f + polyDiffOp Q g := by
  rw [polyDiffOp_def, polyDiffOp_def, polyDiffOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [multiPartialDeriv_add _ hf hg, smul_add]

/-- `polyDiffOp Q` commutes with scalar multiplication. -/
@[simp]
theorem polyDiffOp_const_smul {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (c : ℂ)
    (f : (Fin d → ℂ) → ℂ) :
    polyDiffOp Q (c • f) = c • polyDiffOp Q f := by
  rw [polyDiffOp_def, polyDiffOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [multiPartialDeriv_const_smul, smul_comm]

/-- `polyDiffOp Q` preserves negation. -/
@[simp]
theorem polyDiffOp_neg {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ) :
    polyDiffOp Q (-f) = -polyDiffOp Q f := by
  have h1 : -f = (-1 : ℂ) • f := by ext z; simp
  have h2 : -polyDiffOp Q f = (-1 : ℂ) • polyDiffOp Q f := by ext z; simp
  rw [h1, h2, polyDiffOp_const_smul]

/-- `polyDiffOp Q` preserves subtraction of entire functions. -/
theorem polyDiffOp_sub {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) {f g : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    polyDiffOp Q (f - g) = polyDiffOp Q f - polyDiffOp Q g := by
  rw [sub_eq_add_neg, polyDiffOp_add Q hf hg.neg, polyDiffOp_neg, ← sub_eq_add_neg]

/-- `holomorphicTaylorCoeff` of `multiPartialDeriv α f` at `0`:
`c_β(∂^α f) = ((α + β)! / β!) * c_{α + β}(f)`. -/
theorem holomorphicTaylorCoeff_multiPartialDeriv {d : ℕ} (α β : Fin d → ℕ)
    {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    holomorphicTaylorCoeff (multiPartialDeriv α f) 0 β =
      ((∏ j, (α j + β j).factorial : ℂ) / (∏ j, (β j).factorial : ℂ)) *
        holomorphicTaylorCoeff f 0 (α + β) := by
  have h1 := multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff
    (differentiable_multiPartialDeriv α hf) β
  rw [← multiPartialDeriv_add_index β α hf, add_comm β α,
    multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hf (α + β)] at h1
  have hfac_ne : (∏ j : Fin d, (β j).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j))
  rw [div_mul_eq_mul_div, eq_div_iff hfac_ne, mul_comm]
  simpa [Pi.add_apply] using h1.symm

/-- `holomorphicTaylorCoeff` of a finite sum of entire functions. -/
theorem holomorphicTaylorCoeff_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin d → ℂ) → ℂ} (hF : ∀ i ∈ s, Differentiable ℂ (F i)) (β : Fin d → ℕ) :
    holomorphicTaylorCoeff (∑ i ∈ s, F i) 0 β =
      ∑ i ∈ s, holomorphicTaylorCoeff (F i) 0 β := by
  have hfac_ne : (∏ j : Fin d, (β j).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j))
  apply mul_left_cancel₀ hfac_ne
  rw [← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff
      (Differentiable.sum hF) β,
    multiPartialDeriv_finsetSum s β hF, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff (hF i hi) β

/-- `holomorphicTaylorCoeff` of a scalar multiple of an entire function. -/
theorem holomorphicTaylorCoeff_const_smul {d : ℕ} (c : ℂ) {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (β : Fin d → ℕ) :
    holomorphicTaylorCoeff (c • f) 0 β = c * holomorphicTaylorCoeff f 0 β := by
  have hfac_ne : (∏ j : Fin d, (β j).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j))
  apply mul_left_cancel₀ hfac_ne
  rw [← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff (hf.const_smul c) β,
    multiPartialDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hf β]
  ring

/-- **Action of a homogeneous differential operator on homogeneous Taylor components**:
if `Q` is homogeneous of degree `k` and `u : (Fin d → ℂ) → ℂ` is entire, then for every `m : ℕ`,
`homogTaylorMvPoly (polyDiffOp Q u) m = MvPolynomial.diffOp Q (homogTaylorMvPoly u (m + k))`. -/
theorem homogTaylorMvPoly_polyDiffOp {d : ℕ} {Q : MvPolynomial (Fin d) ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) {u : (Fin d → ℂ) → ℂ} (hu : Differentiable ℂ u) (m : ℕ) :
    homogTaylorMvPoly (polyDiffOp Q u) m =
      MvPolynomial.diffOp Q (homogTaylorMvPoly u (m + k)) := by
  ext β
  rw [coeff_homogTaylorMvPoly]
  have hdiff_coeff : (MvPolynomial.diffOp Q (homogTaylorMvPoly u (m + k))).coeff β =
      ∑ α ∈ Q.support, Q.coeff α * (MvPolynomial.multiFactorial α : ℂ) *
        ((α.prod fun j r ↦ (r + β j).choose r : ℕ) : ℂ) *
        (homogTaylorMvPoly u (m + k)).coeff (α + β) := by
    conv_lhs => rw [Q.as_sum, map_sum, LinearMap.sum_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, nsmul_eq_mul, MvPolynomial.hasseDeriv_coeff, add_comm β α]
    have hprod_eq : (α.prod fun j k ↦ (β j + k).choose k) =
        (α.prod fun j r ↦ (r + β j).choose r) :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp only; rw [add_comm]
    rw [hprod_eq]
    ring
  rw [hdiff_coeff]
  by_cases hβ : β.degree = m
  · rw [ite_eq_left hβ, polyDiffOp_def,
      holomorphicTaylorCoeff_finsetSum Q.support
        (fun α _ ↦ (differentiable_multiPartialDeriv _ hu).const_smul _)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [holomorphicTaylorCoeff_const_smul _ (differentiable_multiPartialDeriv _ hu),
      holomorphicTaylorCoeff_multiPartialDeriv _ _ hu]
    have hα_deg : α.degree = k := by
      rw [← weight_one_eq_degree]; exact hQ (MvPolynomial.mem_support_iff.mp hα)
    have hadd_deg : (α + β).degree = m + k := by
      rw [map_add, hα_deg, hβ, add_comm]
    rw [coeff_homogTaylorMvPoly, ite_eq_left hadd_deg]
    have hcoeff_eq : holomorphicTaylorCoeff u 0 (fun j ↦ (α + β) j) =
        holomorphicTaylorCoeff u 0 ((fun j ↦ α j) + (fun j ↦ β j)) := rfl
    rw [← hcoeff_eq]
    have hcomb_nat :
        MvPolynomial.multiFactorial α * (α.prod fun j r ↦ (r + β j).choose r) *
          ∏ j : Fin d, (β j).factorial = ∏ j : Fin d, (α j + β j).factorial := by
      have hp1 : (α.prod fun j r ↦ (r + β j).choose r) =
          ∏ j : Fin d, (α j + β j).choose (α j) :=
        Finsupp.prod_fintype α (fun j r ↦ (r + β j).choose r) (fun j ↦ by simp)
      rw [MvPolynomial.multiFactorial_def,
        Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero), hp1,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hc := Nat.add_choose_mul_factorial_mul_factorial (β j) (α j)
      rw [add_comm (β j) (α j)] at hc
      linarith
    have hfac_ne : (∏ j : Fin d, (β j).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j))
    have hcomb_c :
        (MvPolynomial.multiFactorial α : ℂ) * ((α.prod fun j r ↦ (r + β j).choose r : ℕ) : ℂ) =
          (∏ j : Fin d, (α j + β j).factorial : ℂ) / (∏ j : Fin d, (β j).factorial : ℂ) := by
      rw [eq_div_iff hfac_ne]
      exact_mod_cast hcomb_nat
    calc Q.coeff α * (((∏ j : Fin d, (α j + β j).factorial : ℂ) /
            (∏ j : Fin d, (β j).factorial : ℂ)) *
            holomorphicTaylorCoeff u 0 (fun j ↦ (α + β) j))
        = Q.coeff α * ((MvPolynomial.multiFactorial α : ℂ) *
            ((α.prod fun j r ↦ (r + β j).choose r : ℕ) : ℂ)) *
            holomorphicTaylorCoeff u 0 (fun j ↦ (α + β) j) := by rw [← hcomb_c]; ring
      _ = Q.coeff α * (MvPolynomial.multiFactorial α : ℂ) *
            ((α.prod fun j r ↦ (r + β j).choose r : ℕ) : ℂ) *
            holomorphicTaylorCoeff u 0 (fun j ↦ (α + β) j) := by ring
  · rw [ite_eq_right hβ]
    symm
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_deg : α.degree = k := by
      rw [← weight_one_eq_degree]; exact hQ (MvPolynomial.mem_support_iff.mp hα)
    have hadd_ne : (α + β).degree ≠ m + k := by
      rw [map_add, hα_deg]; omega
    rw [coeff_homogTaylorMvPoly, ite_eq_right hadd_ne, mul_zero]

private lemma holomorphicTaylorCoeff_eval_mvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (γ : Fin d → ℕ) :
    holomorphicTaylorCoeff (fun z ↦ MvPolynomial.eval z P) 0 γ =
      P.coeff (Finsupp.equivFunOnFinite.symm γ) := by
  have hP_diff : Differentiable ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) :=
    differentiable_eval_mvPoly P
  have hfac_ne : (∏ j : Fin d, (γ j).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (γ j))
  apply mul_left_cancel₀ hfac_ne
  rw [← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hP_diff γ]
  let F : (Fin d →₀ ℕ) → (Fin d → ℂ) → ℂ := fun α ↦ P.coeff α • fun z ↦ ∏ j : Fin d, z j ^ α j
  have heq : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) = ∑ α ∈ P.support, F α := by
    ext z; rw [MvPolynomial.eval_eq', Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hF_diff : ∀ α ∈ P.support, Differentiable ℂ (F α) := fun α _ ↦
    (differentiable_finset_prod Finset.univ fun j _ ↦
      (differentiable_apply j).pow _).const_smul _
  rw [heq, multiPartialDeriv_finsetSum P.support γ hF_diff, Finset.sum_apply]
  simp_rw [F, multiPartialDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    multiPartialDeriv_monomial_zero]
  have hcond : ∀ α : Fin d →₀ ℕ,
      (γ = fun j ↦ α j) ↔ α = Finsupp.equivFunOnFinite.symm γ := by
    intro α; constructor
    · intro h; ext j; exact (congr_fun h j).symm
    · intro h; subst h; rfl
  simp_rw [hcond]
  by_cases hmem : Finsupp.equivFunOnFinite.symm γ ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm γ)]
    · simp [mul_comm]
    · intro α _ hne; simp [hne]
    · intro h; exact False.elim (h hmem)
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ Finsupp.equivFunOnFinite.symm γ := fun h ↦ hmem (h ▸ hα)
    simp [hne]

/-- The `m`-th homogeneous Taylor polynomial of a polynomial `P : MvPolynomial (Fin d) ℂ` is its
`m`-th homogeneous component `MvPolynomial.homogeneousComponent m P`. -/
theorem homogTaylorMvPoly_eval_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (m : ℕ) :
    homogTaylorMvPoly (fun z ↦ MvPolynomial.eval z P) m =
      MvPolynomial.homogeneousComponent m P := by
  ext α
  rw [coeff_homogTaylorMvPoly, MvPolynomial.coeff_homogeneousComponent,
    holomorphicTaylorCoeff_eval_mvPoly]
  have hsymm : Finsupp.equivFunOnFinite.symm (fun j : Fin d ↦ α j) = α := by
    ext j; rfl
  rw [hsymm]

/-- **Convolution formula for homogeneous Taylor polynomials of `P · φ`**:
for a polynomial `P : MvPolynomial (Fin d) ℂ`, an entire function `φ : (Fin d → ℂ) → ℂ`,
and every `n : ℕ`,
`homogTaylorMvPoly (fun z ↦ MvPolynomial.eval z P * φ z) n =
  ∑ j ∈ Finset.range (n + 1),
    MvPolynomial.homogeneousComponent j P * homogTaylorMvPoly φ (n - j)`. -/
theorem homogTaylorMvPoly_mul_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) {φ : (Fin d → ℂ) → ℂ}
    (hφ : Differentiable ℂ φ) (n : ℕ) :
    homogTaylorMvPoly (fun z ↦ MvPolynomial.eval z P * φ z) n =
      ∑ j ∈ Finset.range (n + 1),
        MvPolynomial.homogeneousComponent j P * homogTaylorMvPoly φ (n - j) := by
  have hP_diff : Differentiable ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) :=
    differentiable_eval_mvPoly P
  have hmul_coeff : ∀ ν : Fin d → ℕ,
      holomorphicTaylorCoeff (fun z ↦ MvPolynomial.eval z P * φ z) 0 ν =
        ∑ β ∈ multiIndexIic ν,
          P.coeff (Finsupp.equivFunOnFinite.symm β) * holomorphicTaylorCoeff φ 0 (ν - β) := by
    intro ν
    have hfac_ne : (∏ j : Fin d, (ν j).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (ν j))
    apply mul_left_cancel₀ hfac_ne
    have hprod_fun : (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P * φ z) =
        (fun z ↦ MvPolynomial.eval z P) * φ := rfl
    rw [hprod_fun, ← multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff
        (hP_diff.mul hφ) ν,
      multiPartialDeriv_mul ν hP_diff hφ, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβ_le : ∀ j, β j ≤ ν j := fun j ↦ (mem_multiIndexIic.mp hβ) j
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hP_diff β,
      multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hφ (ν - β),
      holomorphicTaylorCoeff_eval_mvPoly P β]
    have hcomb_nat : (∏ j : Fin d, (ν j).choose (β j)) *
        (∏ j : Fin d, (β j).factorial) * (∏ j : Fin d, ((ν - β) j).factorial) =
        ∏ j : Fin d, (ν j).factorial := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ Nat.choose_mul_factorial_mul_factorial (hβ_le j)
    have hcomb_c : ((∏ j : Fin d, (ν j).choose (β j) : ℕ) : ℂ) *
        (∏ j : Fin d, (β j).factorial : ℂ) * (∏ j : Fin d, ((ν - β) j).factorial : ℂ) =
        (∏ j : Fin d, (ν j).factorial : ℂ) := by
      exact_mod_cast hcomb_nat
    calc ((∏ j : Fin d, (ν j).choose (β j) : ℕ) : ℂ) *
          (((∏ j : Fin d, (β j).factorial : ℂ) * P.coeff (Finsupp.equivFunOnFinite.symm β)) *
            ((∏ j : Fin d, ((ν - β) j).factorial : ℂ) * holomorphicTaylorCoeff φ 0 (ν - β)))
        = (((∏ j : Fin d, (ν j).choose (β j) : ℕ) : ℂ) *
            (∏ j : Fin d, (β j).factorial : ℂ) * (∏ j : Fin d, ((ν - β) j).factorial : ℂ)) *
            (P.coeff (Finsupp.equivFunOnFinite.symm β) * holomorphicTaylorCoeff φ 0 (ν - β)) := by
          ring
      _ = (∏ j : Fin d, (ν j).factorial : ℂ) *
            (P.coeff (Finsupp.equivFunOnFinite.symm β) * holomorphicTaylorCoeff φ 0 (ν - β)) := by
          rw [hcomb_c]
  ext ν
  rw [coeff_homogTaylorMvPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent, coeff_homogTaylorMvPoly]
  by_cases hν : ν.degree = n
  · rw [ite_eq_left hν, hmul_coeff (fun j ↦ ν j), Finset.sum_comm]
    have hrhs_inner : ∀ x ∈ Finset.antidiagonal ν,
        (∑ j ∈ Finset.range (n + 1),
          (if x.1.degree = j then P.coeff x.1 else 0) *
            if x.2.degree = n - j then holomorphicTaylorCoeff φ 0 x.2 else 0) =
          P.coeff x.1 * holomorphicTaylorCoeff φ 0 x.2 := by
      intro x hx
      have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
      have hdeg_sum : x.1.degree + x.2.degree = n := by rw [← map_add, hadd, hν]
      have hmem_range : x.1.degree ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single x.1.degree]
      · have hx2_deg : x.2.degree = n - x.1.degree := by omega
        rw [ite_eq_left rfl, ite_eq_left hx2_deg]
      · intro j _ hj
        rw [ite_eq_right (Ne.symm hj), zero_mul]
      · intro hnot; exact False.elim (hnot hmem_range)
    rw [Finset.sum_congr rfl hrhs_inner]
    refine Finset.sum_bij (fun β _ ↦ (Finsupp.equivFunOnFinite.symm β,
        Finsupp.equivFunOnFinite.symm ((fun j ↦ ν j) - β))) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_antidiagonal]
      ext j
      have hle : β j ≤ ν j := (mem_multiIndexIic.mp hβ) j
      simp only [add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.sub_apply]
      omega
    · intro β₁ _ β₂ _ heq
      have h1 := congrArg Prod.fst heq
      simpa using congrArg Finsupp.equivFunOnFinite h1
    · rintro ⟨α₁, α₂⟩ hx
      have hadd : α₁ + α₂ = ν := Finset.mem_antidiagonal.mp hx
      refine ⟨fun j ↦ α₁ j, mem_multiIndexIic.mpr fun j ↦ ?_, ?_⟩
      · have hj : α₁ j + α₂ j = ν j := by
          simpa only [add_apply] using DFunLike.congr_fun hadd j
        dsimp only
        omega
      · refine Prod.ext (by ext j; rfl) (by
          ext j
          have hj : α₁ j + α₂ j = ν j := by
            simpa only [add_apply] using DFunLike.congr_fun hadd j
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Pi.sub_apply]
          omega)
    · intro β _
      rfl
  · rw [ite_eq_right hν]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
    split_ifs with h1 h2
    · exfalso
      apply hν
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← hadd, map_add, h1, h2]
      omega
    · simp
    · simp
    · simp

end PolyDiffOp

end Complex
