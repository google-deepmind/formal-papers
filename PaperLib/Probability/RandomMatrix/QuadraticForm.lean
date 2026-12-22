module

public import TauCeti.Analysis.Matrix.EntrywiseOpNorm

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Random Sesquilinear Forms and Resolvent Quadratic Concentration

For `B : Matrix ι ι 𝕜`, `star x ⬝ᵥ (B *ᵥ x)` splits into diagonal and off-diagonal sums, giving
unbiased trace expectation `(s : ℂ) * B.trace` under `L²(P)` pairwise orthogonality. For mutually
independent centered `L⁴(P)` entries, orthogonal `L²(P)` cancellation between diagonal and
off-diagonal fluctuations yields complex `L²` Hanson–Wright bounds, the exact real symmetric
fourth-moment variance formula, and—via the Ward Frobenius bound and Tonelli–Fubini
disintegration—moment-free resolvent quadratic concentration off the real axis.

## Main declarations

* `Matrix.star_dotProduct_mulVec_eq_diag_add_offDiag`: deterministic diagonal/off-diagonal split.
* `ProbabilityTheory.integrable_star_dotProduct_mulVec`,
  `ProbabilityTheory.integral_star_dotProduct_mulVec_of_ortho`,
  `ProbabilityTheory.integral_star_dotProduct_mulVec_eq_mul_trace`,
  `ProbabilityTheory.integral_star_dotProduct_mulVec_of_indepFun`: unbiased trace expectation.
* `ProbabilityTheory.memLp_two_star_dotProduct_mulVec_sub_trace`,
  `ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_sq_le`,
  `ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_frobenius`,
  `ProbabilityTheory.variance_dotProduct_mulVec_eq`,
  `ProbabilityTheory.exists_rademacher_variance_dotProduct_mulVec_fin_two`: complex `L²`
  Hanson–Wright bounds, exact real fourth-moment variance identity, and `Fin 2` Rademacher witness.
* `Matrix.IsHermitian.frobenius_norm_inv_sub_smul_one_sq_eq`,
  `Matrix.IsHermitian.frobenius_norm_inv_sub_smul_one_sq_le`: Ward Frobenius identity and bound.
* `ProbabilityTheory.memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun`,
  `ProbabilityTheory.integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun`,
  `ProbabilityTheory.integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun`,
  `ProbabilityTheory.memLp_two_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace`,
  `ProbabilityTheory.integral_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace_sq_le`:
  independent Frobenius-bounded random matrix and Hermitian resolvent quadratic concentration.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

/-! ### Deterministic sesquilinear decomposition and operator-norm bound -/

namespace Matrix

section DeterministicQuadForm

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Every sesquilinear form `star x ⬝ᵥ (B *ᵥ x)` over `ℝ` or `ℂ` splits into its diagonal sum
`∑ i, B i i * ((‖x i‖ ^ 2 : ℝ) : 𝕜)` and its off-diagonal sum over `j ≠ i`. -/
theorem star_dotProduct_mulVec_eq_diag_add_offDiag (B : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    star x ⬝ᵥ (B *ᵥ x) = (∑ i, B i i * ((‖x i‖ ^ 2 : ℝ) : 𝕜)) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, star (x i) * B i j * x j := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact congrArg₂ (· + ·) (by rw [show star (x i) * (B i i * x i) = B i i * (star (x i) * x i)
    by ring, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow])
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

end DeterministicQuadForm

end Matrix

/-! ### Unbiased trace expectation under pairwise orthogonality -/

namespace ProbabilityTheory

section Expectation

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- If every coordinate `X i` lies in `L²(P)`, then the random sesquilinear form
`ω ↦ star (X · ω) ⬝ᵥ (B *ᵥ (X · ω))` is Bochner integrable for any deterministic matrix `B`. -/
theorem integrable_star_dotProduct_mulVec {X : ι → Ω → ℂ} (hX : ∀ i, MemLp (X i) 2 P)
    (B : Matrix ι ι ℂ) :
    Integrable (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω)) P := by
  rw [show (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω)) =
      fun ω ↦ ∑ i, ∑ j, B i j * (star (X i ω) * X j ω) from funext fun ω ↦ by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hX i).star.integrable_mul (hX j)).const_mul (B i j)

/-- For square-integrable coordinates satisfying `∫ ω, star (X i ω) * X j ω ∂P = 0` for `i ≠ j`,
the expectation of `star X ⬝ᵥ (B *ᵥ X)` equals `∑ i, B i i * ∫ ω, ‖X i ω‖ ^ 2 ∂P`. -/
theorem integral_star_dotProduct_mulVec_of_ortho {X : ι → Ω → ℂ} (hX : ∀ i, MemLp (X i) 2 P)
    (hortho : Pairwise fun i j ↦ ∫ ω, star (X i ω) * X j ω ∂P = 0) (B : Matrix ι ι ℂ) :
    ∫ ω, star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) ∂P =
      ∑ i, B i i * ((∫ ω, ‖X i ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
  classical
  have hint (i j : ι) : Integrable (fun ω ↦ B i j * (star (X i ω) * X j ω)) P :=
    ((hX i).star.integrable_mul (hX j)).const_mul (B i j)
  simp_rw [show ∀ ω, star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) =
      ∑ i, ∑ j, B i j * (star (X i ω) * X j ω) from fun ω ↦ by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.sum_eq_single i]
  · rw [integral_const_mul, ← integral_complex_ofReal]
    exact congrArg (B i i * ·) (integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [RCLike.star_def, RCLike.conj_mul]; exact (Complex.ofReal_pow ‖X i ω‖ 2).symm))
  · intro j _ hji; rw [integral_const_mul, hortho hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- When `X` has pairwise orthogonal `L²(P)` coordinates of common second moment `s`, the
expectation of `star X ⬝ᵥ (B *ᵥ X)` equals `(s : ℂ) * B.trace`. -/
theorem integral_star_dotProduct_mulVec_eq_mul_trace {X : ι → Ω → ℂ} {s : ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hortho : Pairwise fun i j ↦ ∫ ω, star (X i ω) * X j ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (B : Matrix ι ι ℂ) :
    ∫ ω, star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) ∂P = (s : ℂ) * B.trace := by
  rw [integral_star_dotProduct_mulVec_of_ortho hX hortho B]
  simp_rw [hvar, mul_comm _ (s : ℂ), ← Finset.mul_sum]; rfl

/-- Centered pairwise independent `L²(P)` coordinates satisfy
`∫ ω, star (X · ω) ⬝ᵥ (B *ᵥ (X · ω)) ∂P = ∑ i, B i i * ∫ ω, ‖X i ω‖ ^ 2 ∂P`. -/
theorem integral_star_dotProduct_mulVec_of_indepFun {X : ι → Ω → ℂ}
    (hX : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (B : Matrix ι ι ℂ) :
    ∫ ω, star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) ∂P =
      ∑ i, B i i * ((∫ ω, ‖X i ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
  refine integral_star_dotProduct_mulVec_of_ortho hX (fun i j hij ↦ ?_) B
  have hind : IndepFun (fun ω ↦ star (X i ω)) (X j) P :=
    (hindep hij).comp continuous_star.measurable measurable_id
  dsimp only
  rw [hind.integral_fun_mul_eq_mul_integral (hX i).star.aestronglyMeasurable
    (hX j).aestronglyMeasurable, hmean j, mul_zero]

end Expectation

/-! ### Exact fourth-moment variance calculus and complex Hanson–Wright inequality -/

section FourthMomentHelpers

private lemma memLp_two_mul_of_memLp_four {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {P : Measure Ω} {f g : Ω → 𝕜} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma memLp_two_sq_norm_of_memLp_four {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P := by
  simpa only [sq] using memLp_two_mul_of_memLp_four hf.norm hf.norm

private lemma integrable_norm_pow_four_of_memLp_four {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 4) P := by
  have hsq := memLp_two_sq_norm_of_memLp_four hf
  exact ((memLp_two_iff_integrable_sq_norm hsq.aestronglyMeasurable).1 hsq).congr
    (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)

private lemma integral_mul_eq_zero_of_not_mem {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℂ} (hindep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (S : Finset ι) {t : ι} (ht : t ∉ S) (g : (S → ℂ) → ℂ) (hg : Measurable g)
    (f : ℂ → ℂ) (hf_meas : Measurable f) (hf_zero : ∫ ω, f (X t ω) ∂P = 0) :
    ∫ ω, g (fun k : S ↦ X k.val ω) * f (X t ω) ∂P = 0 := by
  classical
  have hf_proj : Measurable (fun u : ({t} : Finset ι) → ℂ ↦
      f (u ⟨t, Finset.mem_singleton_self t⟩)) := hf_meas.comp (measurable_pi_apply _)
  have hind : IndepFun (fun ω ↦ g (fun k : S ↦ X k.val ω)) (fun ω ↦ f (X t ω)) P :=
    (hindep.indepFun_finset₀ S {t} (Finset.disjoint_singleton_right.mpr ht) hX_meas).comp hg hf_proj
  rw [hind.integral_fun_mul_eq_mul_integral
    (hg.aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ hX_meas k.val))
    (hf_meas.aestronglyMeasurable.comp_aemeasurable (hX_meas t)), hf_zero, mul_zero]

private lemma ortho_diag_monom {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℝ} {X : ι → Ω → ℂ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (B : Matrix ι ι ℂ) (i a b : ι) (hab : a ≠ b) :
    ∫ ω, star (B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)) * (star (X a ω) * B a b * X b ω) ∂P = 0 := by
  classical
  by_cases hai : a = i
  · let g : (({i} : Finset ι) → ℂ) → ℂ := fun u ↦
      star (B i i * ((‖u ⟨i, by simp⟩‖ ^ 2 - s : ℝ) : ℂ)) * (star (u ⟨i, by simp⟩) * B i b)
    rw [show (fun ω ↦ star (B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)) *
        (star (X a ω) * B a b * X b ω)) =
      fun ω ↦ g (fun k : ({i} : Finset ι) ↦ X k.val ω) * id (X b ω)
      by funext ω; subst hai; dsimp [g]; ring]
    exact integral_mul_eq_zero_of_not_mem hindep hX_meas {i}
      (by simp [show b ≠ i from fun h ↦ hab (hai.trans h.symm)]) g (by dsimp only [g]; fun_prop)
      id measurable_id (hmean b)
  · let g : (({i, b} : Finset ι) → ℂ) → ℂ := fun u ↦
      star (B i i * ((‖u ⟨i, by simp⟩‖ ^ 2 - s : ℝ) : ℂ)) * (B a b * u ⟨b, by simp⟩)
    rw [show (fun ω ↦ star (B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)) *
        (star (X a ω) * B a b * X b ω)) =
      fun ω ↦ g (fun k : ({i, b} : Finset ι) ↦ X k.val ω) * star (X a ω)
      by funext ω; dsimp only [g]; ring]
    exact integral_mul_eq_zero_of_not_mem hindep hX_meas {i, b} (by simp [hai, hab]) g
      (by dsimp only [g]; fun_prop) star continuous_star.measurable
      (by rw [RCLike.star_def, integral_conj, hmean a, map_zero])

private lemma ortho_monom_right {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℂ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (a b c e : ι)
    (hce : c ≠ e) (hnot : e ∉ ({a, b} : Finset ι) ∨ c ∉ ({a, b} : Finset ι)) (c1 c2 : ℂ) :
    ∫ ω, star (star (X a ω) * c1 * X b ω) * (star (X c ω) * c2 * X e ω) ∂P = 0 := by
  rcases hnot with he_ab | hc_ab
  · let g : (({a, b, c} : Finset ι) → ℂ) → ℂ := fun u ↦
      star (star (u ⟨a, by simp⟩) * c1 * u ⟨b, by simp⟩) * (star (u ⟨c, by simp⟩) * c2)
    rw [show (fun ω ↦ star (star (X a ω) * c1 * X b ω) * (star (X c ω) * c2 * X e ω)) =
      fun ω ↦ g (fun k : ({a, b, c} : Finset ι) ↦ X k.val ω) * id (X e ω)
      by funext ω; dsimp only [g, id_eq]; ring]
    exact integral_mul_eq_zero_of_not_mem hindep hX_meas {a, b, c}
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_ab ⊢
          exact ⟨he_ab.1, he_ab.2, hce.symm⟩)
      g (by dsimp only [g]; fun_prop) id measurable_id (hmean e)
  · let g : (({a, b, e} : Finset ι) → ℂ) → ℂ := fun u ↦
      star (star (u ⟨a, by simp⟩) * c1 * u ⟨b, by simp⟩) * (c2 * u ⟨e, by simp⟩)
    rw [show (fun ω ↦ star (star (X a ω) * c1 * X b ω) * (star (X c ω) * c2 * X e ω)) =
      fun ω ↦ g (fun k : ({a, b, e} : Finset ι) ↦ X k.val ω) * star (X c ω)
      by funext ω; dsimp only [g]; ring]
    exact integral_mul_eq_zero_of_not_mem hindep hX_meas {a, b, e}
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_ab ⊢
          exact ⟨hc_ab.1, hc_ab.2, hce⟩)
      g (by dsimp only [g]; fun_prop) star continuous_star.measurable
      (by rw [RCLike.star_def, integral_conj, hmean c, map_zero])

private lemma sum_offDiag_eq_sum_erase {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι × ι → M) :
    ∑ p ∈ Finset.univ.offDiag, f p = ∑ i, ∑ j ∈ Finset.univ.erase i, f (i, j) := by
  have heq : (Finset.univ : Finset ι).offDiag = Finset.univ.biUnion fun i ↦
      (Finset.univ.erase i).image (Prod.mk i) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    exact ⟨fun hab ↦ ⟨a, b, ⟨hab.symm, trivial⟩, rfl, rfl⟩,
      fun ⟨_, _, hji, rfl, rfl⟩ ↦ hji.1.symm⟩
  rw [heq, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
      exact hij (Prod.mk.inj h2).1.symm

private lemma integral_norm_add_sq_of_ortho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℂ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (hortho : ∫ ω, star (U ω) * V ω ∂P = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hconj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [RCLike.star_def, RCLike.conj_mul]; exact Complex.ofReal_pow ‖z‖ 2
  apply Complex.ofReal_injective
  have hint1 : Integrable (fun ω ↦ ((‖U ω‖ ^ 2 : ℝ) : ℂ)) P :=
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU).ofReal
  have hint2 : Integrable (fun ω ↦ ((‖V ω‖ ^ 2 : ℝ) : ℂ)) P :=
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).1 hV).ofReal
  have hint12 : Integrable (fun ω ↦ star (U ω) * V ω) P := hU.star.integrable_mul hV
  have hint21 : Integrable (fun ω ↦ star (V ω) * U ω) P := hV.star.integrable_mul hU
  have hortho' : ∫ ω, star (V ω) * U ω ∂P = 0 := by
    simp_rw [show ∀ ω, star (V ω) * U ω = (starRingEnd ℂ) (star (U ω) * V ω) from
      fun ω ↦ by rw [← RCLike.star_def, star_mul, star_star, mul_comm]]
    rw [integral_conj, hortho, map_zero]
  rw [← integral_complex_ofReal, show (∫ ω, ((‖U ω + V ω‖ ^ 2 : ℝ) : ℂ) ∂P) =
      ∫ ω, (((‖U ω‖ ^ 2 : ℝ) : ℂ) + ((‖V ω‖ ^ 2 : ℝ) : ℂ)) +
        (star (U ω) * V ω + star (V ω) * U ω) ∂P from
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [hconj, hconj, hconj, star_add]; ring),
    integral_add (f := fun ω ↦ ((‖U ω‖ ^ 2 : ℝ) : ℂ) + ((‖V ω‖ ^ 2 : ℝ) : ℂ))
      (g := fun ω ↦ star (U ω) * V ω + star (V ω) * U ω) (hint1.add hint2) (hint12.add hint21),
    integral_add hint1 hint2, integral_add hint12 hint21, hortho, hortho',
    integral_complex_ofReal, integral_complex_ofReal]
  simp

private lemma integral_norm_finsetSum_sq_complex {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (Z : α → Ω → ℂ) (hZ : ∀ a ∈ s, MemLp (Z a) 2 P) :
    ((∫ ω, ‖∑ a ∈ s, Z a ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, ∫ ω, star (Z a ω) * Z b ω ∂P := by
  have hint (a b : α) (ha : a ∈ s) (hb : b ∈ s) :
      Integrable (fun ω ↦ star (Z a ω) * Z b ω) P := (hZ a ha).star.integrable_mul (hZ b hb)
  rw [← integral_complex_ofReal, show (∫ ω, ((‖∑ a ∈ s, Z a ω‖ ^ 2 : ℝ) : ℂ) ∂P) =
      ∫ ω, ∑ a ∈ s, ∑ b ∈ s, star (Z a ω) * Z b ω ∂P from
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [show ((‖∑ a ∈ s, Z a ω‖ ^ 2 : ℝ) : ℂ) = star (∑ a ∈ s, Z a ω) * ∑ a ∈ s, Z a ω by
          rw [RCLike.star_def, RCLike.conj_mul]; exact Complex.ofReal_pow _ 2,
          star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _),
    integral_finsetSum _ fun a ha ↦ integrable_finsetSum _ fun b hb ↦ hint a b ha hb]
  exact Finset.sum_congr rfl fun a ha ↦ integral_finsetSum _ fun b hb ↦ hint a b ha hb

private lemma integral_norm_quadform_sub_trace_sq_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {s : ℝ}
    {X : ι → Ω → ℂ} (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (B : Matrix ι ι ℂ) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 2 ∂P =
      (∑ i, ‖B i i‖ ^ 2 * ((∫ ω, ‖X i ω‖ ^ 4 ∂P) - s ^ 2)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          (s ^ 2 * ‖B i j‖ ^ 2 +
            (star (B i j) * B j i * (∫ ω, X i ω ^ 2 ∂P) * star (∫ ω, X j ω ^ 2 ∂P)).re) := by
  have hX_meas (i : ι) : AEMeasurable (X i) P := (hmem i).aestronglyMeasurable.aemeasurable
  have hconj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [RCLike.star_def, RCLike.conj_mul]; exact Complex.ofReal_pow ‖z‖ 2
  let D : ι → Ω → ℂ := fun i ω ↦ B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)
  let M : ι × ι → Ω → ℂ := fun p ω ↦ star (X p.1 ω) * B p.1 p.2 * X p.2 ω
  have hD_mem (i : ι) : MemLp (D i) 2 P :=
    (((memLp_two_sq_norm_of_memLp_four (hmem i)).sub (memLp_const s)).ofReal).const_mul _
  have hM_mem (p : ι × ι) : MemLp (M p) 2 P :=
    ((memLp_two_mul_of_memLp_four (hmem p.1).star (hmem p.2)).const_mul (B p.1 p.2)).ae_eq
      (.of_forall fun ω ↦ by simp only [M, Pi.star_apply]; ring)
  let Dsum : Ω → ℂ := fun ω ↦ ∑ i, D i ω
  let Osum : Ω → ℂ := fun ω ↦ ∑ p ∈ Finset.univ.offDiag, M p ω
  have hDsum_mem : MemLp Dsum 2 P := (memLp_finsetSum' Finset.univ fun i _ ↦ hD_mem i).ae_eq
    (.of_forall fun ω ↦ by simp [Dsum, Finset.sum_apply])
  have hOsum_mem : MemLp Osum 2 P :=
    (memLp_finsetSum' Finset.univ.offDiag fun p _ ↦ hM_mem p).ae_eq
      (.of_forall fun ω ↦ by simp [Osum, Finset.sum_apply])
  have hDO_eq (ω : Ω) :
      star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace = Dsum ω + Osum ω := by
    rw [Matrix.star_dotProduct_mulVec_eq_diag_add_offDiag, add_sub_right_comm,
      show Dsum ω = ∑ i, B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ) from rfl,
      show Osum ω = ∑ i, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω from
        sum_offDiag_eq_sum_erase _, trace, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [diag_apply, Complex.ofReal_sub, mul_sub, mul_comm (s : ℂ)]; rfl
  have hortho_DO : ∫ ω, star (Dsum ω) * Osum ω ∂P = 0 := by
    simp_rw [show ∀ ω, star (Dsum ω) * Osum ω =
        ∑ i, ∑ p ∈ Finset.univ.offDiag, star (D i ω) * M p ω from fun ω ↦ by
      dsimp only [Dsum, Osum]; rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun p _ ↦
      show Integrable (fun ω ↦ star (D i ω) * M p ω) P from
        (hD_mem i).star.integrable_mul (hM_mem p)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun p _ ↦
      show Integrable (fun ω ↦ star (D i ω) * M p ω) P from
        (hD_mem i).star.integrable_mul (hM_mem p)]
    exact Finset.sum_eq_zero fun p hp ↦
      ortho_diag_monom hindep hX_meas hmean B i p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  simp_rw [hDO_eq]; rw [integral_norm_add_sq_of_ortho hDsum_mem hOsum_mem hortho_DO]
  congr 1
  · have hD_eq : ∫ ω, ‖Dsum ω‖ ^ 2 ∂P = ∑ i, ∫ ω, ‖D i ω‖ ^ 2 ∂P := by
      apply Complex.ofReal_injective
      rw [integral_norm_finsetSum_sq_complex Finset.univ D fun i _ ↦ hD_mem i, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [← integral_complex_ofReal]
        exact integral_congr_ae (.of_forall fun ω ↦ (hconj (D i ω)).symm)
      · intro j _ hji
        have hind : IndepFun (fun ω ↦ star (D i ω)) (D j) P := (hindep.indepFun hji.symm).comp
          (by fun_prop : Measurable fun z : ℂ ↦ star (B i i * ((‖z‖ ^ 2 - s : ℝ) : ℂ)))
          (by fun_prop : Measurable fun z : ℂ ↦ B j j * ((‖z‖ ^ 2 - s : ℝ) : ℂ))
        have hsq_int : Integrable (fun ω ↦ ‖X j ω‖ ^ 2) P :=
          (memLp_two_iff_integrable_sq_norm (hmem j).aestronglyMeasurable).1
            ((hmem j).mono_exponent (by norm_num))
        have hmean_D : ∫ ω, D j ω ∂P = 0 := by
          dsimp only [D]
          rw [integral_const_mul, integral_complex_ofReal, integral_sub hsq_int
            (integrable_const s), hvar j, integral_const, probReal_univ, one_smul, sub_self,
            Complex.ofReal_zero, mul_zero]
        rw [hind.integral_fun_mul_eq_mul_integral (hD_mem i).star.aestronglyMeasurable
          (hD_mem j).aestronglyMeasurable, hmean_D, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hD_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [D]
    simp_rw [show ∀ ω, ‖B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)‖ ^ 2 =
        ‖B i i‖ ^ 2 * ((‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2) + s ^ 2) from fun ω ↦ by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring, integral_const_mul]
    congr 1
    have h4_int := integrable_norm_pow_four_of_memLp_four (hmem i)
    have h2_int : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hmem i).aestronglyMeasurable).1
        ((hmem i).mono_exponent (by norm_num))
    rw [integral_add (f := fun ω ↦ ‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2)
      (h4_int.sub (h2_int.const_mul (2 * s))) (integrable_const (s ^ 2)),
      integral_sub h4_int (h2_int.const_mul (2 * s)), integral_const_mul, hvar i,
      integral_const, probReal_univ, one_smul]; ring
  · have hO_complex : ((∫ ω, ‖Osum ω‖ ^ 2 ∂P : ℝ) : ℂ) = ∑ p ∈ Finset.univ.offDiag,
        ((∫ ω, star (M p ω) * M p ω ∂P) + ∫ ω, star (M p ω) * M p.swap ω ∂P) := by
      rw [integral_norm_finsetSum_sq_complex Finset.univ.offDiag M fun p _ ↦ hM_mem p]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hsub : ({p, p.swap} : Finset (ι × ι)) ⊆ Finset.univ.offDiag := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hp
        · rw [Finset.mem_singleton.mp hq']; simp [Finset.mem_offDiag, hp_ne.symm]
      rw [← Finset.sum_subset hsub, Finset.sum_pair (fun h ↦ hp_ne (congrArg Prod.fst h))]
      intro q hq hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
      refine ortho_monom_right hindep hX_meas hmean p.1 p.2 q.1 q.2 hq_ne ?_ _ _
      by_contra h; push Not at h; obtain ⟨hq2, hq1⟩ := h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
      · exact hq_ne (h1.trans h2.symm)
      · exact hnot.1 (Prod.ext h1 h2)
      · exact hnot.2 (Prod.ext h1 h2)
      · exact hq_ne (h1.trans h2.symm)
    have hre := congrArg Complex.re hO_complex
    rw [Complex.ofReal_re, Complex.re_sum] at hre; rw [hre, sum_offDiag_eq_sum_erase]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Complex.add_re]; congr 1
    · have h1 : ∫ ω, star (M (i, j) ω) * M (i, j) ω ∂P = ((s ^ 2 * ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [show ∀ ω, star (M (i, j) ω) * M (i, j) ω =
            ((‖B i j‖ ^ 2 * (‖X i ω‖ ^ 2 * ‖X j ω‖ ^ 2) : ℝ) : ℂ) from fun ω ↦ by
          rw [← hconj, show ‖M (i, j) ω‖ ^ 2 = ‖B i j‖ ^ 2 * (‖X i ω‖ ^ 2 * ‖X j ω‖ ^ 2) by
            dsimp only [M]; rw [norm_mul, norm_mul, norm_star]; ring]]
        rw [integral_complex_ofReal, integral_const_mul]
        have hsq : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.measurable.pow_const 2
        have hind_ij : IndepFun (fun ω ↦ ‖X i ω‖ ^ 2) (fun ω ↦ ‖X j ω‖ ^ 2) P :=
          (hindep.indepFun hij).comp hsq hsq
        rw [hind_ij.integral_fun_mul_eq_mul_integral
          (memLp_two_sq_norm_of_memLp_four (hmem i)).aestronglyMeasurable
          (memLp_two_sq_norm_of_memLp_four (hmem j)).aestronglyMeasurable, hvar i, hvar j]
        push_cast; ring
      rw [h1, Complex.ofReal_re]
    · congr 1
      rw [show ∫ ω, star (M (i, j) ω) * M (i, j).swap ω ∂P =
          ∫ ω, (star (B i j) * B j i) * (X i ω ^ 2 * star (X j ω ^ 2)) ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only [M, Prod.swap_prod_mk]
          rw [star_mul, star_mul, star_star, sq, sq, star_mul]; ring), integral_const_mul]
      have hsq_c : Measurable (fun z : ℂ ↦ z ^ 2) := measurable_id.pow_const 2
      have hind_ij : IndepFun (fun ω ↦ X i ω ^ 2) (fun ω ↦ star (X j ω ^ 2)) P :=
        (hindep.indepFun hij).comp hsq_c (continuous_star.measurable.comp hsq_c)
      have hm_i : MemLp (fun ω ↦ X i ω ^ 2) 2 P :=
        (memLp_two_mul_of_memLp_four (hmem i) (hmem i)).ae_eq (.of_forall fun _ ↦ (sq _).symm)
      have hm_j : MemLp (fun ω ↦ star (X j ω ^ 2)) 2 P :=
        (memLp_two_mul_of_memLp_four (hmem j) (hmem j)).star.ae_eq
          (.of_forall fun _ ↦ congrArg star (sq _).symm)
      rw [hind_ij.integral_fun_mul_eq_mul_integral
        hm_i.aestronglyMeasurable hm_j.aestronglyMeasurable,
        show ∫ ω, star (X j ω ^ 2) ∂P = star (∫ ω, X j ω ^ 2 ∂P) by
          simp_rw [RCLike.star_def]; exact integral_conj]
      ring

end FourthMomentHelpers

section MemLpTwoQuadForm

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]

/-- If every coordinate `X i` lies in `L⁴(P)`, then the centered sesquilinear form
`ω ↦ star (X · ω) ⬝ᵥ (B *ᵥ (X · ω)) - (s : ℂ) * B.trace` lies in `L²(P)`. -/
theorem memLp_two_star_dotProduct_mulVec_sub_trace {X : ι → Ω → ℂ} {s : ℝ}
    (hmem : ∀ i, MemLp (X i) 4 P) (B : Matrix ι ι ℂ) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace) 2 P := by
  refine ((memLp_finsetSum' (Finset.univ : Finset (ι × ι)) fun p _ ↦
    (memLp_two_mul_of_memLp_four (hmem p.1).star (hmem p.2)).const_mul (B p.1 p.2)).ae_eq
      (.of_forall fun ω ↦ ?_)).sub (memLp_const _)
  simp only [Finset.sum_apply, Fintype.sum_prod_type, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end MemLpTwoQuadForm

section FourthMomentVariance

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι]

/-- **Complex `L²` Hanson–Wright inequality (diagonal/off-diagonal split).** For mutually
independent centered coordinates `X i ∈ L⁴(P)` with second moment `s` and fourth moment at most
`M4`, the mean-square deviation of `star X ⬝ᵥ (B *ᵥ X)` around `(s : ℂ) * B.trace` is at most
`(M4 - s ^ 2) * ∑ i, ‖B i i‖ ^ 2 + 2 * s ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2`. -/
theorem integral_norm_star_dotProduct_mulVec_sub_trace_sq_le {X : ι → Ω → ℂ} {s M4 : ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (B : Matrix ι ι ℂ) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 2 ∂P ≤
      (M4 - s ^ 2) * (∑ i, ‖B i i‖ ^ 2) +
        2 * s ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 := by
  rw [integral_norm_quadform_sub_trace_sq_eq hindep hmem hmean hvar B]
  refine add_le_add
    ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right (hm4 i) _)
      (sq_nonneg _)).trans_eq (by simp_rw [mul_comm _ (M4 - s ^ 2), ← Finset.mul_sum])) ?_
  have hcs (k : ι) : ‖∫ ω, X k ω ^ 2 ∂P‖ ≤ |s| :=
    ((norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_pow]; exact hvar k)).trans
      (le_abs_self s)
  have hcross_le (i j : ι) :
      (star (B i j) * B j i * (∫ ω, X i ω ^ 2 ∂P) * star (∫ ω, X j ω ^ 2 ∂P)).re ≤
        2⁻¹ * s ^ 2 * (‖B i j‖ ^ 2 + ‖B j i‖ ^ 2) :=
    (Complex.re_le_norm _).trans <| by
      simp only [norm_mul, norm_star]
      have h1 : ‖B i j‖ * ‖B j i‖ * ‖∫ ω, X i ω ^ 2 ∂P‖ * ‖∫ ω, X j ω ^ 2 ∂P‖ ≤
          (‖B i j‖ * ‖B j i‖) * (|s| * |s|) := by
        rw [mul_assoc (‖B i j‖ * ‖B j i‖)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hcs i) (hcs j) (norm_nonneg _) (abs_nonneg _)) (by positivity)
      rw [← sq, sq_abs] at h1
      exact h1.trans (by nlinarith [sq_nonneg (‖B i j‖ - ‖B j i‖), sq_nonneg s])
  have hsum_swap : (∑ i, ∑ j ∈ Finset.univ.erase i, ‖B j i‖ ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 := by
    rw [← sum_offDiag_eq_sum_erase (fun p ↦ ‖B p.2 p.1‖ ^ 2),
      ← sum_offDiag_eq_sum_erase (fun p ↦ ‖B p.1 p.2‖ ^ 2)]
    exact Finset.sum_nbij' Prod.swap Prod.swap
      (fun p hp ↦ by simp [Finset.mem_offDiag, (Finset.mem_offDiag.mp hp).2.2.symm])
      (fun p hp ↦ by simp [Finset.mem_offDiag, (Finset.mem_offDiag.mp hp).2.2.symm])
      (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ rfl)
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    add_le_add_right (hcross_le i j) _).trans_eq ?_
  simp_rw [mul_add, ← add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_swap]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Complex `L²` Hanson–Wright inequality (Frobenius form).** Under the hypotheses of
`integral_norm_star_dotProduct_mulVec_sub_trace_sq_le` and `0 ≤ M4`,
`∫ ω, ‖star X ⬝ᵥ (B *ᵥ X) - (s : ℂ) * B.trace‖ ^ 2 ∂P ≤ 2 * M4 * ‖B‖ ^ 2`. -/
theorem integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_frobenius {X : ι → Ω → ℂ} {s M4 : ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (B : Matrix ι ι ℂ) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace‖ ^ 2 ∂P ≤
      2 * M4 * ‖B‖ ^ 2 := by
  have hsplit := integral_norm_star_dotProduct_mulVec_sub_trace_sq_le hindep hmem hmean hvar hm4 B
  have hfrob : ‖B‖ ^ 2 = (∑ i, ‖B i i‖ ^ 2) + ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Complex.normSq_eq_norm_sq]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact hsplit.trans (by simp [hfrob])
  · have hvar_nonneg := variance_nonneg (fun ω ↦ ‖X i₀ ω‖ ^ 2) P
    rw [variance_eq_sub (memLp_two_sq_norm_of_memLp_four (hmem i₀))] at hvar_nonneg
    have hs2_le : s ^ 2 ≤ M4 := by
      have h1 : (∫ ω, ‖X i₀ ω‖ ^ 2 ∂P) ^ 2 ≤ ∫ ω, (‖X i₀ ω‖ ^ 2) ^ 2 ∂P := by
        simpa only [Pi.pow_apply, sub_nonneg] using hvar_nonneg
      rw [hvar i₀, show (∫ ω, (‖X i₀ ω‖ ^ 2) ^ 2 ∂P) = ∫ ω, ‖X i₀ ω‖ ^ 4 ∂P from
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)] at h1
      exact h1.trans (hm4 i₀)
    have hd_nonneg : 0 ≤ ∑ i, ‖B i i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ho_nonneg : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine hsplit.trans ?_; rw [hfrob]; nlinarith [hM4]

/-- **Exact fourth-moment variance identity for real symmetric quadratic forms.** For mutually
independent centered real random variables `Y i ∈ L⁴(P)` with second moment `s` and fourth moment
`m4`, and any symmetric matrix `B : Matrix ι ι ℝ`,
`Var[Y ⬝ᵥ (B *ᵥ Y); P] = (m4 - s ^ 2) * ∑ i, B i i ^ 2 + 2 * s ^ 2 * ∑_{i ≠ j} B i j ^ 2`. -/
theorem variance_dotProduct_mulVec_eq {Y : ι → Ω → ℝ} {s m4 : ℝ}
    (hindep : iIndepFun Y P) (hmem : ∀ i, MemLp (Y i) 4 P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, Y i ω ^ 4 ∂P = m4)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    Var[fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω); P] =
      (m4 - s ^ 2) * (∑ i, B i i ^ 2) +
        2 * s ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, B i j ^ 2 := by
  let Xc : ι → Ω → ℂ := fun i ω ↦ (Y i ω : ℂ)
  let Bc : Matrix ι ι ℂ := B.map Complex.ofReal
  have hindep_c : iIndepFun Xc P :=
    hindep.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.measurable_ofReal)
  have hXc_mem4 (i : ι) : MemLp (Xc i) 4 P := (hmem i).ofReal
  have hXc_mem2 (i : ι) : MemLp (Xc i) 2 P := ((hmem i).mono_exponent (by norm_num)).ofReal
  have hXc_mean (i : ι) : ∫ ω, Xc i ω ∂P = 0 := by
    dsimp only [Xc]; rw [integral_complex_ofReal, hmean i, Complex.ofReal_zero]
  have hXc_var (i : ι) : ∫ ω, ‖Xc i ω‖ ^ 2 ∂P = s := by
    dsimp only [Xc]; simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact hvar i
  have hXc_sq (i : ι) : ∫ ω, Xc i ω ^ 2 ∂P = (s : ℂ) := by
    dsimp only [Xc]; simp_rw [← Complex.ofReal_pow, integral_complex_ofReal, hvar i]
  let Q : Ω → ℝ := fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω)
  have hQ_cast (ω : Ω) : (Q ω : ℂ) = star (fun i ↦ Xc i ω) ⬝ᵥ (Bc *ᵥ fun i ↦ Xc i ω) := by
    simp only [Q, Xc, Bc, dotProduct, mulVec, Pi.star_apply, map_apply, RCLike.star_def,
      Complex.conj_ofReal]; push_cast; rfl
  have hQ_mem2 : MemLp Q 2 P :=
    (memLp_finsetSum' (Finset.univ : Finset (ι × ι)) fun p _ ↦
      (memLp_two_mul_of_memLp_four (hmem p.1) (hmem p.2)).const_mul (B p.1 p.2)).ae_eq
      (.of_forall fun ω ↦ by
        simp only [Q, Finset.sum_apply, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hQ_mean : ∫ ω, Q ω ∂P = s * B.trace := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, show (∫ ω, (Q ω : ℂ) ∂P) =
        ∫ ω, star (fun i ↦ Xc i ω) ⬝ᵥ (Bc *ᵥ fun i ↦ Xc i ω) ∂P from
      integral_congr_ae (.of_forall hQ_cast),
      integral_star_dotProduct_mulVec_of_indepFun hXc_mem2 hXc_mean
        (fun _ _ hij ↦ hindep_c.indepFun hij) Bc]
    simp only [Bc, map_apply, hXc_var, trace, diag_apply]
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [variance_eq_integral hQ_mem2.aemeasurable, hQ_mean]
  simp_rw [show ∀ ω, (Q ω - s * B.trace) ^ 2 =
      ‖star (fun i ↦ Xc i ω) ⬝ᵥ (Bc *ᵥ fun i ↦ Xc i ω) - (s : ℂ) * Bc.trace‖ ^ 2 from fun ω ↦ by
    rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
      Complex.ofReal_mul, hQ_cast,
      show ((B.trace : ℝ) : ℂ) = Bc.trace by simp [Bc, trace, diag_apply, Complex.ofReal_sum]]]
  rw [integral_norm_quadform_sub_trace_sq_eq hindep_c hXc_mem4 hXc_mean hXc_var Bc]
  congr 1
  · have hm4' (i : ι) : ∫ ω, ‖Xc i ω‖ ^ 4 ∂P = m4 := by
      dsimp only [Xc]
      simp_rw [show ∀ ω, ‖(Y i ω : ℂ)‖ ^ 4 = Y i ω ^ 4 from fun ω ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs,
          show |Y i ω| ^ 4 = (|Y i ω| ^ 2) ^ 2 by ring, sq_abs]; ring]
      exact hm4 i
    simp_rw [hm4', Bc, map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_comm _ (m4 - s ^ 2), ← Finset.mul_sum]
  · simp_rw [hXc_sq]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Bc, map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.star_def,
      Complex.conj_ofReal, hB.apply j i]
    norm_cast; ring

end FourthMomentVariance

end ProbabilityTheory

/-! ### Ward Frobenius control and independent resolvent quadratic concentration -/

namespace Matrix.IsHermitian

section WardFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_inv_sub_smul_one_apply_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i j : ι) : ‖(A - z • 1)⁻¹ i j‖ ≤ |z.im|⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [RCLike.im_to_complex] using
    (Matrix.norm_apply_le_l2_opNorm _ i j).trans (hA.l2_opNorm_inv_sub_smul_one_le hz)

open scoped Matrix.Norms.Frobenius in
/-- **Ward Frobenius identity.** For a Hermitian matrix `A : Matrix ι ι ℂ` and `z : ℂ` with
`z.im ≠ 0`, the squared Frobenius norm of the resolvent `(A - z • 1)⁻¹` equals
`(∑ i, ((A - z • 1)⁻¹ i i).im) / z.im`. -/
theorem frobenius_norm_inv_sub_smul_one_sq_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖(A - z • 1)⁻¹‖ ^ 2 = (∑ i, ((A - z • 1)⁻¹ i i).im) / z.im := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.normSq_eq_norm_sq, hA.sum_norm_inv_sub_smul_one_apply_sq (by simpa using hz),
    RCLike.im_to_complex, ← Finset.sum_div]

open scoped Matrix.Norms.Frobenius in
/-- **Ward Frobenius bound.** For a Hermitian matrix `A : Matrix ι ι ℂ` and `z : ℂ` with
`z.im ≠ 0`, the squared Frobenius norm of `(A - z • 1)⁻¹` is at most
`(Fintype.card ι : ℝ) / z.im ^ 2`. -/
theorem frobenius_norm_inv_sub_smul_one_sq_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) : ‖(A - z • 1)⁻¹‖ ^ 2 ≤ (Fintype.card ι : ℝ) / z.im ^ 2 := by
  rw [hA.frobenius_norm_inv_sub_smul_one_sq_eq hz, Finset.sum_div]
  refine (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans <| (abs_div _ _).trans_le <|
    (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)).trans <|
      (div_le_div_of_nonneg_right (norm_inv_sub_smul_one_apply_le hA hz i i)
        (abs_nonneg _)).trans_eq (by rw [inv_eq_one_div, div_div, ← sq, sq_abs])).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv])

end WardFrobenius

end Matrix.IsHermitian

namespace ProbabilityTheory

section IndepRandomMatrix

open scoped Matrix.Norms.Frobenius

private lemma measurable_quadform_sub_trace {ι : Type*} [Fintype ι] (s : ℝ) :
    Measurable (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦
      star p.2 ⬝ᵥ (p.1 *ᵥ p.2) - (s : ℂ) * p.1.trace) := by
  simp only [dotProduct, mulVec, trace, diag_apply, Pi.star_apply]
  refine Measurable.sub (Finset.measurable_sum _ fun i _ ↦ ?_)
    (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ measurable_fst.eval_matrix))
  have hi : Measurable (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine (continuous_star.measurable.comp hi).mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hj : Measurable (fun p : Matrix ι ι ℂ × (ι → ℂ) ↦ p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurable_fst.eval_matrix).mul hj

private lemma quadform_sub_trace_norm_sq_le {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℂ) (x : ι → ℂ) (s : ℝ) :
    ‖star x ⬝ᵥ (B *ᵥ x) - (s : ℂ) * B.trace‖ ^ 2 ≤
      2 * ‖B‖ ^ 2 * ((∑ i, ‖x i‖ ^ 2) ^ 2 + s ^ 2 * Fintype.card ι) := by
  have hfrob_eq : ‖B‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖star x ⬝ᵥ (B *ᵥ x)‖ ^ 2 ≤ ‖B‖ ^ 2 * (∑ i, ‖x i‖ ^ 2) ^ 2 := by
    have hcs1 : ‖star x ⬝ᵥ (B *ᵥ x)‖ ≤ ∑ i, ∑ j, ‖B i j‖ * (‖x i‖ * ‖x j‖) :=
      (by simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum] :
        ‖star x ⬝ᵥ (B *ᵥ x)‖ = ‖∑ i, ∑ j, star (x i) * (B i j * x j)‖).trans_le <|
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [norm_mul, norm_mul, norm_star]; ring)
    have hcs2 : (∑ i, ∑ j, ‖B i j‖ * (‖x i‖ * ‖x j‖)) ^ 2 ≤
        (∑ i, ∑ j, ‖B i j‖ ^ 2) * ∑ i, ∑ j, (‖x i‖ * ‖x j‖) ^ 2 := by
      simp_rw [← Fintype.sum_prod_type' (fun i j ↦ ‖B i j‖ * (‖x i‖ * ‖x j‖)),
        ← Fintype.sum_prod_type' (fun i j ↦ ‖B i j‖ ^ 2),
        ← Fintype.sum_prod_type' (fun i j ↦ (‖x i‖ * ‖x j‖) ^ 2)]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun q : ι × ι ↦ ‖B q.1 q.2‖) (fun q : ι × ι ↦ ‖x q.1‖ * ‖x q.2‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) hcs1 2).trans (hcs2.trans_eq <| by
      simp_rw [← hfrob_eq, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq])
  have h2 : ‖(s : ℂ) * B.trace‖ ^ 2 ≤ s ^ 2 * (Fintype.card ι * ‖B‖ ^ 2) := by
    have htr : ‖B.trace‖ ^ 2 ≤ Fintype.card ι * ‖B‖ ^ 2 :=
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2 :
        ‖B.trace‖ ^ 2 ≤ (∑ i, (1 : ℝ) * ‖B i i‖) ^ 2).trans <|
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans <| by
          rw [hfrob_eq]; simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖B i j‖) (Finset.mem_univ i))
            (Nat.cast_nonneg _)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left htr (sq_nonneg s)
  have hsub : ‖star x ⬝ᵥ (B *ᵥ x) - (s : ℂ) * B.trace‖ ^ 2 ≤
      2 * ‖star x ⬝ᵥ (B *ᵥ x)‖ ^ 2 + 2 * ‖(s : ℂ) * B.trace‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖star x ⬝ᵥ (B *ᵥ x)‖ - ‖(s : ℂ) * B.trace‖)])
  nlinarith

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {M : Ω → Matrix ι ι ℂ} {s M4 C : ℝ}

private lemma memLp_and_integral_norm_quadform_sub_trace_sq_le_of_indepFun
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (hC : 0 ≤ C) (hM_frob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace) 2 P ∧
      ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace‖ ^ 2 ∂P ≤
        2 * M4 * C := by
  let S : Set (Matrix ι ι ℂ) := {B | ‖B‖ ^ 2 ≤ C}
  have hS : MeasurableSet S := measurableSet_le (by
    simp_rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq]
    exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      (Matrix.measurable_apply.norm).pow_const 2) measurable_const
  let trunc : Matrix ι ι ℂ → Matrix ι ι ℂ := S.indicator id
  have htrunc_meas : Measurable trunc := measurable_id.indicator hS
  have htrunc_frob (B : Matrix ι ι ℂ) : ‖trunc B‖ ^ 2 ≤ C := by
    dsimp only [trunc]
    by_cases hB : B ∈ S
    · rw [Set.indicator_of_mem hB, id_eq]; exact hB
    · rw [Set.indicator_of_notMem hB]; simpa using hC
  let M' : Ω → Matrix ι ι ℂ := fun ω ↦ trunc (M ω)
  have hM'_eq : M' =ᵐ[P] M := hM_frob.mono fun _ hω ↦ Set.indicator_of_mem hω id
  have hM'_meas : AEMeasurable M' P := htrunc_meas.comp_aemeasurable hM_meas
  let Xvec : Ω → ι → ℂ := fun ω i ↦ X i ω
  have hXvec_meas : AEMeasurable Xvec P :=
    aemeasurable_pi_iff.2 fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  let psi : Matrix ι ι ℂ × (ι → ℂ) → ℂ := fun p ↦ star p.2 ⬝ᵥ (p.1 *ᵥ p.2) - (s : ℂ) * p.1.trace
  have hpsi_meas : Measurable psi := measurable_quadform_sub_trace s
  let phi : Matrix ι ι ℂ × (ι → ℂ) → ℝ := fun p ↦ ‖psi (trunc p.1, p.2)‖ ^ 2
  have hphi_meas : Measurable phi :=
    ((hpsi_meas.comp ((htrunc_meas.comp measurable_fst).prodMk measurable_snd)).norm).pow_const 2
  let maj : (ι → ℂ) → ℝ := fun x ↦ 2 * C * ((∑ i, ‖x i‖ ^ 2) ^ 2 + s ^ 2 * Fintype.card ι)
  have hmaj_meas : Measurable maj := measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).norm).pow_const 2).pow_const 2 |>.add measurable_const)
  have hmaj_int_P : Integrable (fun ω ↦ maj (Xvec ω)) P := by
    have hsum_mem : MemLp (fun ω ↦ ∑ i, ‖X i ω‖ ^ 2) 2 P :=
      (memLp_finsetSum' Finset.univ fun i _ ↦ memLp_two_sq_norm_of_memLp_four (hmem i)).ae_eq
        (.of_forall fun ω ↦ by simp [Finset.sum_apply])
    have hsq_int : Integrable (fun ω ↦ (∑ i, ‖X i ω‖ ^ 2) ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).1 hsum_mem
    exact (hsq_int.add (integrable_const _)).const_mul (2 * C)
  have hphi_int_prod : Integrable phi ((P.map M').prod (P.map Xvec)) :=
    (((integrable_map_measure hmaj_meas.aestronglyMeasurable hXvec_meas).2 hmaj_int_P).comp_snd
      (P.map M')).mono' hphi_meas.aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (quadform_sub_trace_norm_sq_le (trunc p.1) p.2 s).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htrunc_frob p.1) zero_le_two)
            (by positivity)))
  have hphi_comp (ω : Ω) : phi (M' ω, Xvec ω) = ‖psi (M' ω, Xvec ω)‖ ^ 2 := by
    dsimp only [phi, M']
    have h0 : (0 : Matrix ι ι ℂ) ∈ S := by dsimp only [S]; rw [Set.mem_ofPred_eq]; simpa using hC
    by_cases hB : M ω ∈ S <;> simp [trunc, hB, Set.indicator_of_mem h0]
  have hpsi_ae_eq : (fun ω ↦ psi (M' ω, Xvec ω)) =ᵐ[P]
      (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace) :=
    hM'_eq.mono fun ω hω ↦ by dsimp only [psi, Xvec]; rw [hω]
  have hmap_prod : P.map (fun ω ↦ (M' ω, Xvec ω)) = (P.map M').prod (P.map Xvec) :=
    (hMX.comp htrunc_meas measurable_id).map_prod_eq_prod_map_map hM'_meas hXvec_meas
  have hmemLp_M' : MemLp (fun ω ↦ psi (M' ω, Xvec ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      (hpsi_meas.aestronglyMeasurable.comp_aemeasurable (hM'_meas.prodMk hXvec_meas))).2 <|
      ((integrable_map_measure hphi_meas.aestronglyMeasurable
        (hM'_meas.prodMk hXvec_meas)).1 (by rwa [hmap_prod])).congr (.of_forall hphi_comp)
  refine ⟨hmemLp_M'.ae_eq hpsi_ae_eq, ?_⟩
  have hint_ae : (fun ω ↦ ‖psi (M' ω, Xvec ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace‖ ^ 2 :=
    hpsi_ae_eq.mono fun _ hω ↦ congrArg (‖·‖ ^ 2) hω
  rw [← integral_congr_ae hint_ae, show (fun ω ↦ ‖psi (M' ω, Xvec ω)‖ ^ 2) =
      fun ω ↦ phi (M' ω, Xvec ω) from funext fun ω ↦ (hphi_comp ω).symm,
    ← integral_map (hM'_meas.prodMk hXvec_meas) hphi_meas.aestronglyMeasurable,
    hmap_prod, integral_prod phi hphi_int_prod]
  refine (integral_mono_ae hphi_int_prod.integral_prod_left (integrable_const (2 * M4 * C))
    (.of_forall fun B ↦ ?_)).trans_eq (by simp)
  dsimp only
  have hmeas_B : Measurable (fun x : ι → ℂ ↦ phi (B, x)) :=
    hphi_meas.comp (measurable_const.prodMk measurable_id)
  exact (integral_map hXvec_meas hmeas_B.aestronglyMeasurable).trans_le
    ((integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_frobenius
      hindep hmem hmean hvar hm4 hM4 (trunc B)).trans
      (mul_le_mul_of_nonneg_left (htrunc_frob B) (by positivity)))

/-- For a.e.-measurable `M` independent of `X` with `‖M ω‖ ^ 2 ≤ C` a.e. in Frobenius norm,
the centered quadratic form `star X ⬝ᵥ (M *ᵥ X) - (s : ℂ) * M.trace` lies in `L²(P)`. -/
theorem memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (hC : 0 ≤ C) (hM_frob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace) 2 P :=
  (memLp_and_integral_norm_quadform_sub_trace_sq_le_of_indepFun
    hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hM_frob).1

/-- Integrability of `‖star X ⬝ᵥ (M *ᵥ X) - (s : ℂ) * M.trace‖ ^ 2` for an a.e. Frobenius-bounded
random matrix `M` independent of `X`. -/
theorem integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (hC : 0 ≤ C) (hM_frob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C) :
    Integrable
      (fun ω ↦ ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace‖ ^ 2) P := by
  have hL2 := memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun
    hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hM_frob
  exact (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2

/-- **Quadratic concentration for an independent Frobenius-bounded random matrix.** If `M` is
independent of `X = (X i)` and satisfies `‖M ω‖ ^ 2 ≤ C` almost surely under the Frobenius norm,
then `∫ ω, ‖star X ⬝ᵥ (M *ᵥ X) - (s : ℂ) * M.trace‖ ^ 2 ∂P ≤ 2 * M4 * C`. -/
theorem integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun
    (hM_meas : AEMeasurable M P) (hMX : IndepFun M (fun ω i ↦ X i ω) P)
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4)
    (hM4 : 0 ≤ M4) (hC : 0 ≤ C) (hM_frob : ∀ᵐ ω ∂P, ‖M ω‖ ^ 2 ≤ C) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ (M ω *ᵥ fun i ↦ X i ω) - (s : ℂ) * (M ω).trace‖ ^ 2 ∂P ≤
      2 * M4 * C :=
  (memLp_and_integral_norm_quadform_sub_trace_sq_le_of_indepFun
    hM_meas hMX hindep hmem hmean hvar hm4 hM4 hC hM_frob).2

end IndepRandomMatrix

section ResolventConcentration

private lemma measurable_resolvent_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    Measurable (fun B : Matrix ι ι ℂ ↦ (B - z • 1)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp <| Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.sub_apply]; exact Matrix.measurable_apply.sub measurable_const

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {z : ℂ} {s M4 : ℝ}

/-- For an a.e.-measurable Hermitian `A` independent of `X` and `z.im ≠ 0`,
`star X ⬝ᵥ ((A ω - z • 1)⁻¹ *ᵥ X) - (s : ℂ) * (A ω - z • 1)⁻¹.trace` lies in `L²(P)`. -/
theorem memLp_two_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace
    (hA_meas : AEMeasurable A P) (hA_herm : ∀ ω, (A ω).IsHermitian)
    (hAX : IndepFun A (fun ω i ↦ X i ω) P) (hz : z.im ≠ 0) (hindep : iIndepFun X P)
    (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4) (hM4 : 0 ≤ M4) :
    MemLp (fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ ((A ω - z • 1)⁻¹ *ᵥ fun i ↦ X i ω) -
      (s : ℂ) * (A ω - z • 1)⁻¹.trace) 2 P := by
  open scoped Matrix.Norms.Frobenius in
  exact memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun
    (C := (Fintype.card ι : ℝ) / z.im ^ 2)
    ((measurable_resolvent_shift z).comp_aemeasurable hA_meas)
    (hAX.comp (measurable_resolvent_shift z) measurable_id) hindep hmem hmean hvar hm4 hM4
    (by positivity) (.of_forall fun ω ↦ (hA_herm ω).frobenius_norm_inv_sub_smul_one_sq_le hz)

/-- **Resolvent quadratic concentration.** For an a.e.-measurable Hermitian random matrix `A`
independent of `X = (X i)` and any `z : ℂ` with `z.im ≠ 0`, without any moment or norm assumption
on `A`, `∫ ω, ‖star X ⬝ᵥ ((A ω - z • 1)⁻¹ *ᵥ X) - (s : ℂ) * (A ω - z • 1)⁻¹.trace‖ ^ 2 ∂P ≤
2 * M4 * Fintype.card ι / z.im ^ 2`. -/
theorem integral_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace_sq_le
    (hA_meas : AEMeasurable A P) (hA_herm : ∀ ω, (A ω).IsHermitian)
    (hAX : IndepFun A (fun ω i ↦ X i ω) P) (hz : z.im ≠ 0) (hindep : iIndepFun X P)
    (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4) (hM4 : 0 ≤ M4) :
    ∫ ω, ‖star (fun i ↦ X i ω) ⬝ᵥ ((A ω - z • 1)⁻¹ *ᵥ fun i ↦ X i ω) -
        (s : ℂ) * (A ω - z • 1)⁻¹.trace‖ ^ 2 ∂P ≤
      2 * M4 * Fintype.card ι / z.im ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  exact (integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun
    (M := fun ω ↦ (A ω - z • 1)⁻¹) (C := (Fintype.card ι : ℝ) / z.im ^ 2)
    ((measurable_resolvent_shift z).comp_aemeasurable hA_meas)
    (hAX.comp (measurable_resolvent_shift z) measurable_id) hindep hmem hmean hvar hm4 hM4
    (by positivity)
    (.of_forall fun ω ↦ (hA_herm ω).frobenius_norm_inv_sub_smul_one_sq_le hz)).trans_eq (by ring)

end ResolventConcentration

/-! ### Concrete `Fin 2` Rademacher non-vacuity witness -/

/-- Concrete `Fin 2` non-vacuity witness on `Fin 2 → Bool` equipped with the uniform product
measure: independent Rademacher variables `Y i ω ∈ {-1, 1}` and the all-ones symmetric matrix
`B : Matrix (Fin 2) (Fin 2) ℝ` satisfy `Var[Y ⬝ᵥ (B *ᵥ Y); P] = 4 ≠ 0`, showing that the diagonal
fourth-moment term `(m4 - s ^ 2) = 0` can vanish while off-diagonal variance is positive. -/
theorem exists_rademacher_variance_dotProduct_mulVec_fin_two :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (Y : Fin 2 → (Fin 2 → Bool) → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
      iIndepFun Y P ∧ (∀ i, MemLp (Y i) 4 P) ∧ (∀ i, ∫ ω, Y i ω ∂P = 0) ∧
      (∀ i, ∫ ω, Y i ω ^ 2 ∂P = 1) ∧ (∀ i, ∫ ω, Y i ω ^ 4 ∂P = 1) ∧ B.IsSymm ∧
      Var[fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω); P] = 4 ∧
      Var[fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω); P] ≠ 0 := by
  let μ0 : Measure Bool := uniformOn Set.univ
  let _ : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ μ0
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Y : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ rad (ω i)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hrad_meas : Measurable rad := measurable_of_finite rad
  have hindep : iIndepFun Y P := iIndepFun_pi fun _ ↦ hrad_meas.aemeasurable
  have hmem : ∀ i, MemLp (Y i) 4 P := fun _ ↦ MemLp.of_discrete
  have heval (i : Fin 2) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ ω, g (Y i ω) ∂P = (2 : ℝ)⁻¹ * (g 1 + g (-1)) := by
    have h1 := integral_map (μ := P) (φ := fun ω : Fin 2 → Bool ↦ ω i)
      (f := fun b : Bool ↦ g (rad b))
      (measurable_pi_apply i).aemeasurable (hg.comp hrad_meas).aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ ↦ μ0) i).map_eq] at h1
    rw [← h1, TauCeti.Probability.integral_uniformOn_univ]
    simp only [Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
    rw [show (∑ b : Bool, g (rad b)) = g (-1) + g 1 by simp [rad]; ring]; ring
  have hmean (i) : ∫ ω, Y i ω ∂P = 0 := by
    simpa using (heval i id measurable_id).trans (by norm_num)
  have hvar (i) : ∫ ω, Y i ω ^ 2 ∂P = 1 :=
    (heval i (· ^ 2) (measurable_id.pow_const 2)).trans (by norm_num)
  have hm4 (i) : ∫ ω, Y i ω ^ 4 ∂P = 1 :=
    (heval i (· ^ 4) (measurable_id.pow_const 4)).trans (by norm_num)
  have hB : B.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hvar_eq : Var[fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω); P] = 4 := by
    rw [variance_dotProduct_mulVec_eq hindep hmem hmean hvar hm4 hB]
    simp only [B, of_apply, one_pow, show (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, (1 : ℝ)) = 2
      by rw [Fin.sum_univ_two]; norm_num]; norm_num
  exact ⟨P, inferInstance, Y, B, hindep, hmem, hmean, hvar, hm4, hB, hvar_eq, by linarith⟩

end ProbabilityTheory
