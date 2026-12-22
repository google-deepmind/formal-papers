module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import PaperLib.NumberTheory.GaussSum.HigherDedekindSum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.ModulusOne
public import TauCeti.NumberTheory.LFunctions.Hecke.Orthogonality
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.ClassGroup

import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Partial Dedekind Zeta Functions, Quadratic Ideal-Basis Matrices, and Weight-$4$ Dedekind Sums

This module develops Hecke-character orthogonality and ring-automorphism invariance for the
meromorphic partial Dedekind zeta function `TauCeti.LFunctions.partialZeta` at trivial modulus
`TauCeti.GlobalNumberFields.Modulus.one K` of an arbitrary number field $K$, intrinsic quadratic
conjugation and Lang's trace formulas for the multiplication matrix $M_\varepsilon(r_1, r_2)$ on a
$\mathbb{Z}$-basis of an ideal in a quadratic number field, and closed-form rational evaluations of
the weight-$4$ Apostol–Carlitz generalized Dedekind sums $s_{1,3}(\pm 1, m)$ and
$s_{2,2}(\pm 1, m)$ under standard Lean axioms.

## Main declarations

- `NumberField.rayClassCoeff_one_apply`, `NumberField.partialZeta_one_eq_sum_heckeLFunctionC`,
  `NumberField.partialZeta_one_of_subsingleton`, `NumberField.partialZeta_one_map_ringEquiv`,
  `NumberField.partialZeta_one_inv_of_finrank_eq_two`: class-group indicator formula, Hecke
  character decomposition, class-number-one collapse, ring-automorphism invariance, and
  quadratic class-inversion symmetry $\zeta_K(s, A^{-1}) = \zeta_K(s, A)$ for
  `TauCeti.LFunctions.partialZeta`.
- `NumberField.quadraticTraceConj`, `NumberField.quadraticTraceConj_eq_quadraticConj`,
  `NumberField.quadraticBasisDelta`, `NumberField.quadraticTraceConj_quadraticBasisDelta`,
  `NumberField.trace_quadraticBasisDelta`, `NumberField.quadraticBasisDelta_ne_zero`,
  `NumberField.map_quadraticBasisDelta_ne_zero`, `NumberField.unitBasisMatrix`,
  `NumberField.unitBasisMatrix_zero_zero_eq_trace`, `NumberField.unitBasisMatrix_zero_one_eq_trace`,
  `NumberField.unitBasisMatrix_one_zero_eq_trace`, `NumberField.unitBasisMatrix_one_one_eq_trace`,
  `NumberField.det_unitBasisMatrix_eq_norm`, `NumberField.trace_unitBasisMatrix_eq_trace`,
  `NumberField.mul_offDiag_unitBasisMatrix_ne_zero`: presentation-free trace conjugation,
  skew-conjugate determinant $\delta(r_1, r_2)$, multiplication matrix $M_\varepsilon(r_1, r_2)$,
  Lang's trace formulas, norm/trace identities, and off-diagonal nonvanishing.
- `GaussSum.apostolCarlitzDedekindSum_one_three_one`,
  `GaussSum.apostolCarlitzDedekindSum_one_three_neg_one`,
  `GaussSum.apostolCarlitzDedekindSum_two_two_one`,
  `GaussSum.apostolCarlitzDedekindSum_two_two_neg_one`,
  `GaussSum.apostolDedekindSum_three_one`, `GaussSum.apostolDedekindSum_three_neg_one`:
  closed-form evaluations of $s_{1,3}(\pm 1, m)$, $s_{2,2}(\pm 1, m)$, and $s_3(\pm 1, m)$.

## References

* Kalyan Chakraborty, Azizul Hoque, *Fields with small class group in the family
  $\mathbb{Q}(\sqrt{9m^2+2m})$*, arXiv:2504.02319 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors NumberField Topology

namespace NumberField

attribute [local instance] Classical.propDecidable

/-! ### 1. Partial Dedekind Zeta Function Identities -/

section PartialDedekindZeta

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- At the trivial modulus `Modulus.one K`, the ray class indicator attached to
`oneEquivClassGroup.symm A` is the indicator of nonzero integral ideals in class $A$. -/
theorem rayClassCoeff_one_apply (A : ClassGroup (𝓞 K)) (I : (Ideal (𝓞 K))⁰) :
    rayClassCoeff (Modulus.one K) (oneEquivClassGroup.symm A) I =
      if ClassGroup.mk0 I = A then 1 else 0 := by
  have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hcop : (Modulus.one K).IsCoprimeTo (I : Ideal (𝓞 K)) :=
    Modulus.isCoprimeTo_iff.mpr ⟨hI_ne, fun v hv ↦ by simp at hv⟩
  rw [rayClassCoeff_apply_of_isCoprimeTo _ hcop]; refine if_congr ?_ rfl rfl
  rw [MulEquiv.eq_symm_apply, idealClass_apply, oneEquivClassGroup_rayClassMk]
  have hunit : ((NumberFieldArithmetic.integralIdealsAwayHom K (Modulus.one K).support
      ⟨(I : Ideal (𝓞 K)), Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ :
        idealsPrimeTo (Modulus.one K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      FractionalIdeal.mk0 K I :=
    Units.ext (by rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0])
  rw [hunit, ClassGroup.mk_mk0]

private theorem heckeLFunctionC_one_eq_dedekindZetaC :
    heckeLFunctionC (1 : RayClassCharacter (Modulus.one K)) = dedekindZetaC K := by
  rw [heckeLFunctionC_def, dedekindZetaC_def,
    RayClassCharacter.toUnitaryIdealWeight_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (dedekindZeta_eq_LSeries_normCoeff_one K s).symm

private theorem analyticAt_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {s : ℂ}
    (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) s) : AnalyticAt ℂ (fun w ↦ ∑ i ∈ S, f i w) s := by
  induction S using Finset.cons_induction with
  | empty => simpa using analyticAt_const
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).fun_add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private noncomputable def partialZetaHeckeSum (c : RayClassGroup (Modulus.one K)) (s : ℂ) : ℂ :=
  (Nat.card (ClassGroup (𝓞 K)) : ℂ)⁻¹ * ∑ χ : RayClassCharacter (Modulus.one K),
    (((χ c)⁻¹ : ℂˣ) : ℂ) * heckeLFunctionC χ s

private theorem meromorphic_partialZetaHeckeSum (c : RayClassGroup (Modulus.one K)) :
    Meromorphic (partialZetaHeckeSum c) := by
  intro z; unfold partialZetaHeckeSum; refine analyticAt_const.meromorphicAt.mul ?_
  have hsum : ∀ χ ∈ (Finset.univ : Finset (RayClassCharacter (Modulus.one K))),
      MeromorphicAt (fun w ↦ (((χ c)⁻¹ : ℂˣ) : ℂ) *
        heckeLFunctionC χ w) z := fun χ _ ↦
    analyticAt_const.meromorphicAt.mul
      ((meromorphicOn_univ.mp (meromorphicNFOn_heckeLFunctionC χ).meromorphicOn) z)
  simpa [Finset.sum_apply] using MeromorphicAt.fun_sum hsum

private theorem analyticAt_partialZetaHeckeSum (c : RayClassGroup (Modulus.one K)) {s : ℂ}
    (hs : s ≠ 1) :
    AnalyticAt ℂ (partialZetaHeckeSum c) s := by
  unfold partialZetaHeckeSum
  refine analyticAt_const.mul (analyticAt_finset_sum Finset.univ _ fun χ _ ↦ ?_)
  refine analyticAt_const.mul ?_
  by_cases hχ : χ = 1
  · rw [hχ, heckeLFunctionC_one_eq_dedekindZetaC]; exact analyticOnNhd_dedekindZetaC_compl_one s hs
  · exact (differentiable_heckeLFunctionC hχ).analyticAt s

private theorem partialZetaHeckeSum_eq_LSeries (c : RayClassGroup (Modulus.one K)) {s : ℂ}
    (hs : 1 < s.re) :
    partialZetaHeckeSum c s =
      LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s := by
  unfold partialZetaHeckeSum
  have hcongr : ∑ χ : RayClassCharacter (Modulus.one K),
        (((χ c)⁻¹ : ℂˣ) : ℂ) * heckeLFunctionC χ s =
      ∑ χ : RayClassCharacter (Modulus.one K),
        (((χ c)⁻¹ : ℂˣ) : ℂ) *
          LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s :=
    Finset.sum_congr rfl fun χ _ ↦ by rw [heckeLFunctionC_eq_LSeries χ hs]
  rw [hcongr, sum_inv_mul_LSeries_toUnitaryIdealWeight c hs]
  have hcard : Nat.card (RayClassGroup (Modulus.one K)) = Nat.card (ClassGroup (𝓞 K)) :=
    Nat.card_congr oneEquivClassGroup.toEquiv
  have hne : (Nat.card (ClassGroup (𝓞 K)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hcard, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Character-orthogonality decomposition of the continued partial Dedekind zeta function away from
$s = 1$:
$\zeta_K(s, c) = \frac{1}{|\mathrm{Cl}(\mathcal{O}_K)|} \sum_{\chi} \chi(c)^{-1} L(s, \chi)$
over unramified Hecke characters $\chi$ of `Modulus.one K`. -/
theorem partialZeta_one_eq_sum_heckeLFunctionC (c : RayClassGroup (Modulus.one K)) {s : ℂ}
    (hs : s ≠ 1) :
    partialZeta (Modulus.one K) c s = (Nat.card (ClassGroup (𝓞 K)) : ℂ)⁻¹ *
      ∑ χ : RayClassCharacter (Modulus.one K),
        (((χ c)⁻¹ : ℂˣ) : ℂ) * heckeLFunctionC χ s := by
  rw [partialZeta_def]
  exact meromorphicContinuation_apply (meromorphic_partialZetaHeckeSum c)
    (fun z hz ↦ analyticAt_partialZetaHeckeSum c (by rintro rfl; norm_num at hz))
    (fun z hz ↦ partialZetaHeckeSum_eq_LSeries c hz) (analyticAt_partialZetaHeckeSum c hs)

/-- When $\mathrm{Cl}(\mathcal{O}_K)$ is trivial (class number $1$), every partial Dedekind zeta
function coincides with `TauCeti.LFunctions.dedekindZetaC K` on $\mathbb{C} \setminus \{1\}$. -/
theorem partialZeta_one_of_subsingleton [Subsingleton (ClassGroup (𝓞 K))]
    (c : RayClassGroup (Modulus.one K)) {s : ℂ} (hs : s ≠ 1) :
    partialZeta (Modulus.one K) c s = dedekindZetaC K s := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) :=
    Fintype.ofEquiv (ClassGroup (𝓞 K)) oneEquivClassGroup.symm.toEquiv
  have _ : Subsingleton (RayClassGroup (Modulus.one K)) :=
    oneEquivClassGroup.injective.subsingleton
  exact (Fintype.sum_subsingleton (fun d ↦ partialZeta (Modulus.one K) d s) c).symm.trans
    (sum_partialZeta_of_modulus_one hs)

private noncomputable def mapNonzeroIdeal (e : 𝓞 K ≃+* 𝓞 K) (I : (Ideal (𝓞 K))⁰) :
    (Ideal (𝓞 K))⁰ :=
  ⟨Ideal.map e (I : Ideal (𝓞 K)), mem_nonZeroDivisors_iff_ne_zero.mpr <|
    (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp I.property)⟩

private theorem normCoeff_rayClassCoeff_mulEquiv (e : 𝓞 K ≃+* 𝓞 K) (A : ClassGroup (𝓞 K)) :
    normCoeff K (rayClassCoeff (Modulus.one K)
        (oneEquivClassGroup.symm (ClassGroup.mulEquiv e A))) =
      normCoeff K (rayClassCoeff (Modulus.one K) (oneEquivClassGroup.symm A)) := by
  ext n; rw [normCoeff_eq_sum_absNormFiber, normCoeff_eq_sum_absNormFiber]
  refine Finset.sum_nbij' (mapNonzeroIdeal e.symm) (mapNonzeroIdeal e)
    (fun J hJ ↦ ?_) (fun I hI ↦ ?_) (fun J _ ↦ ?_) (fun I _ ↦ ?_) (fun J _ ↦ ?_)
  · rw [Ideal.mem_absNormFiber] at hJ ⊢
    simpa [mapNonzeroIdeal, Ideal.absNorm_map_of_ringEquiv] using hJ
  · rw [Ideal.mem_absNormFiber] at hI ⊢
    simpa [mapNonzeroIdeal, Ideal.absNorm_map_of_ringEquiv] using hI
  · apply Subtype.ext; dsimp only [mapNonzeroIdeal]
    rw [Ideal.map_map, show (e : 𝓞 K →+* 𝓞 K).comp (e.symm : 𝓞 K →+* 𝓞 K) = RingHom.id _ from
      RingHom.ext fun x ↦ e.apply_symm_apply x, Ideal.map_id]
  · apply Subtype.ext; dsimp only [mapNonzeroIdeal]
    rw [Ideal.map_map, show (e.symm : 𝓞 K →+* 𝓞 K).comp (e : 𝓞 K →+* 𝓞 K) = RingHom.id _ from
      RingHom.ext fun x ↦ e.symm_apply_apply x, Ideal.map_id]
  · rw [rayClassCoeff_one_apply, rayClassCoeff_one_apply]; refine if_congr ?_ rfl rfl
    have hmk : ClassGroup.mk0 (mapNonzeroIdeal e.symm J) =
        ClassGroup.mulEquiv e.symm (ClassGroup.mk0 J) :=
      (ClassGroup.mulEquiv_mk0 e.symm J).symm
    rw [hmk, ← ClassGroup.mulEquiv_symm_apply' e, MulEquiv.symm_apply_eq, eq_comm]

/-- Functorial invariance of `TauCeti.LFunctions.partialZeta` at `Modulus.one K` under any ring
automorphism $e \colon \mathcal{O}_K \simeq_{+\ast} \mathcal{O}_K$:
$\zeta_K(s, e_* A) = \zeta_K(s, A)$ for all $s \in \mathbb{C}$. -/
theorem partialZeta_one_map_ringEquiv (e : 𝓞 K ≃+* 𝓞 K) (A : ClassGroup (𝓞 K)) (s : ℂ) :
    partialZeta (Modulus.one K) (oneEquivClassGroup.symm (ClassGroup.mulEquiv e A)) s =
      partialZeta (Modulus.one K) (oneEquivClassGroup.symm A) s := by
  rw [partialZeta_def, partialZeta_def, normCoeff_rayClassCoeff_mulEquiv e A]

/-- **Quadratic class-inversion symmetry**: for any quadratic number field $K$
($[K : \mathbb{Q}] = 2$), every ideal class $c \in \mathrm{Cl}_{\mathbf{1}}(\mathcal{O}_K)$
satisfies $\zeta_K(s, c^{-1}) = \zeta_K(s, c)$ for all $s \in \mathbb{C}$. -/
theorem partialZeta_one_inv_of_finrank_eq_two (hK : Module.finrank ℚ K = 2)
    (c : RayClassGroup (Modulus.one K)) (s : ℂ) :
    partialZeta (Modulus.one K) c⁻¹ s = partialZeta (Modulus.one K) c s := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  obtain ⟨A, rfl⟩ := oneEquivClassGroup.symm.surjective c
  rw [← map_inv, ← mulEquiv_ringOfIntegersQuadraticConj_apply_eq_inv hmin hgen A]
  exact partialZeta_one_map_ringEquiv (ringOfIntegersQuadraticConj hmin hgen) A s

end PartialDedekindZeta

/-! ### 2. Intrinsic Quadratic Conjugation, $\delta(r_1, r_2)$, and $M_\varepsilon(r_1, r_2)$ -/

section QuadraticTraceConjAndBasisMatrix

/-- Presentation-free trace conjugation $x' := \mathrm{Tr}_{K/\mathbb{Q}}(x) - x$ on a number field
$K$. When $[K : \mathbb{Q}] = 2$, this agrees with the nontrivial $\mathbb{Q}$-automorphism of $K$
independent of any chosen squarefree radicand presentation. -/
noncomputable def quadraticTraceConj (K : Type*) [Field K] [NumberField K] (x : K) : K :=
  algebraMap ℚ K (Algebra.trace ℚ K x) - x

/-- Definitional unfolding of `NumberField.quadraticTraceConj`. -/
theorem quadraticTraceConj_def (K : Type*) [Field K] [NumberField K] (x : K) :
    quadraticTraceConj K x = algebraMap ℚ K (Algebra.trace ℚ K x) - x := by
  rfl

variable {K : Type*} [Field K] [NumberField K]

/-- On a presented quadratic field $K = \mathbb{Q}(\theta)$ with $\theta^2 = d$,
`NumberField.quadraticTraceConj K` coincides elementwise with `NumberField.quadraticConj`. -/
theorem quadraticTraceConj_eq_quadraticConj {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : K) :
    quadraticTraceConj K x = quadraticConj hmin hgen x := by
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_gen hmin hgen x
  have hK : Module.finrank ℚ K = 2 := finrank_rat_eq_two hmin hgen
  have htr_b : Algebra.trace ℚ K (algebraMap ℚ K b) = 2 * b := by
    rw [Algebra.trace_algebraMap, hK, nsmul_eq_mul, Nat.cast_ofNat]
  have htr_aθ : Algebra.trace ℚ K (algebraMap ℚ K a * (θ : K)) = 0 := by
    rw [← Algebra.smul_def, LinearMap.map_smul, trace_gen_eq_zero hmin, smul_zero]
  rw [quadraticTraceConj_def, map_add, htr_b, htr_aθ, add_zero, map_mul, map_ofNat,
    map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, quadraticConj_gen]
  ring

@[simp, grind =]
theorem quadraticTraceConj_zero : quadraticTraceConj K 0 = 0 := by simp [quadraticTraceConj_def]

@[simp, grind =]
theorem quadraticTraceConj_add (x y : K) :
    quadraticTraceConj K (x + y) = quadraticTraceConj K x + quadraticTraceConj K y := by
  simp_rw [quadraticTraceConj_def]; rw [map_add, map_add]; ring

@[simp, grind =]
theorem quadraticTraceConj_neg (x : K) :
    quadraticTraceConj K (-x) = -quadraticTraceConj K x := by
  simp_rw [quadraticTraceConj_def]; rw [map_neg, map_neg]; ring

@[simp, grind =]
theorem quadraticTraceConj_sub (x y : K) :
    quadraticTraceConj K (x - y) = quadraticTraceConj K x - quadraticTraceConj K y := by
  simp_rw [quadraticTraceConj_def]; rw [map_sub, map_sub]; ring

@[simp, grind =]
theorem quadraticTraceConj_smul (q : ℚ) (x : K) :
    quadraticTraceConj K (q • x) = q • quadraticTraceConj K x := by
  rw [quadraticTraceConj_def, quadraticTraceConj_def, LinearMap.map_smul, Algebra.smul_def,
    Algebra.smul_def, Algebra.smul_def, map_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- For every $x \in K$, $x + x' = \mathrm{Tr}_{K/\mathbb{Q}}(x)$. -/
@[simp, grind =]
theorem add_quadraticTraceConj (x : K) :
    x + quadraticTraceConj K x = algebraMap ℚ K (Algebra.trace ℚ K x) := by
  rw [quadraticTraceConj_def]; ring

/-- In a quadratic number field, `NumberField.quadraticTraceConj` fixes $\mathbb{Q}$. -/
theorem quadraticTraceConj_algebraMap (hK : Module.finrank ℚ K = 2) (q : ℚ) :
    quadraticTraceConj K (algebraMap ℚ K q) = algebraMap ℚ K q := by
  rw [quadraticTraceConj_def, Algebra.trace_algebraMap, hK, nsmul_eq_mul, Nat.cast_ofNat,
    map_mul, map_ofNat]; ring

/-- In a quadratic number field, `NumberField.quadraticTraceConj` maps $1 \mapsto 1$. -/
theorem quadraticTraceConj_one (hK : Module.finrank ℚ K = 2) : quadraticTraceConj K 1 = 1 := by
  simpa using quadraticTraceConj_algebraMap hK 1

/-- In a quadratic number field, `NumberField.quadraticTraceConj` is multiplicative. -/
theorem quadraticTraceConj_mul (hK : Module.finrank ℚ K = 2) (x y : K) :
    quadraticTraceConj K (x * y) = quadraticTraceConj K x * quadraticTraceConj K y := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  simp_rw [quadraticTraceConj_eq_quadraticConj hmin hgen]; exact map_mul _ x y

/-- In a quadratic number field, `NumberField.quadraticTraceConj` commutes with inversion. -/
theorem quadraticTraceConj_inv (hK : Module.finrank ℚ K = 2) (x : K) :
    quadraticTraceConj K x⁻¹ = (quadraticTraceConj K x)⁻¹ := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  simp_rw [quadraticTraceConj_eq_quadraticConj hmin hgen]; exact map_inv₀ _ x

/-- In a quadratic number field, `NumberField.quadraticTraceConj` commutes with division. -/
theorem quadraticTraceConj_div (hK : Module.finrank ℚ K = 2) (x y : K) :
    quadraticTraceConj K (x / y) = quadraticTraceConj K x / quadraticTraceConj K y := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  simp_rw [quadraticTraceConj_eq_quadraticConj hmin hgen]; exact map_div₀ _ x y

/-- In a quadratic number field, `NumberField.quadraticTraceConj` is an involution. -/
theorem quadraticTraceConj_involutive (hK : Module.finrank ℚ K = 2) :
    Function.Involutive (quadraticTraceConj K) := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  intro x; simp_rw [quadraticTraceConj_eq_quadraticConj hmin hgen]
  exact quadraticConj_involutive hmin hgen x

/-- In a quadratic number field, $x \cdot x' = N_{K/\mathbb{Q}}(x)$ in $K$. -/
theorem mul_quadraticTraceConj (hK : Module.finrank ℚ K = 2) (x : K) :
    x * quadraticTraceConj K x = algebraMap ℚ K (Algebra.norm ℚ x) := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  rw [quadraticTraceConj_eq_quadraticConj hmin hgen]
  exact (algebraMap_norm_eq_mul_quadraticConj hmin hgen x).symm

/-- In a quadratic number field,
$\mathrm{Tr}_{K/\mathbb{Q}}(x') = \mathrm{Tr}_{K/\mathbb{Q}}(x)$. -/
theorem trace_quadraticTraceConj (hK : Module.finrank ℚ K = 2) (x : K) :
    Algebra.trace ℚ K (quadraticTraceConj K x) = Algebra.trace ℚ K x := by
  rw [quadraticTraceConj_def, map_sub, Algebra.trace_algebraMap, hK, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- In a quadratic number field, $x' = x$ if and only if $x \in \mathbb{Q}$. -/
theorem quadraticTraceConj_eq_self_iff (hK : Module.finrank ℚ K = 2) {x : K} :
    quadraticTraceConj K x = x ↔ x ∈ Set.range (algebraMap ℚ K) := by
  refine ⟨fun h ↦ ⟨Algebra.trace ℚ K x / 2, ?_⟩,
    fun ⟨q, hq⟩ ↦ hq ▸ quadraticTraceConj_algebraMap hK q⟩
  rw [quadraticTraceConj_def, sub_eq_iff_eq_add] at h
  rw [map_div₀, h, map_ofNat]; ring

private theorem finrank_eq_two_of_ideal_basis {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    Module.finrank ℚ K = 2 := by
  have hb0 : ((b 0 : 𝔞) : 𝓞 K) ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero 0)
  let mulMap : 𝓞 K →ₗ[ℤ] 𝔞 :=
    { toFun := fun y ↦ ⟨y * (b 0 : 𝓞 K), Ideal.mul_mem_left 𝔞 y (b 0).property⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (add_mul y₁ y₂ _)
      map_smul' := fun n y ↦ Subtype.ext (by simp [zsmul_eq_mul, mul_assoc]) }
  have hinj : Function.Injective mulMap := fun y₁ y₂ h ↦
    mul_right_cancel₀ hb0 (Subtype.ext_iff.mp h)
  have hle₁ : Module.finrank ℤ (𝓞 K) ≤ Module.finrank ℤ 𝔞 :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hle₂ : Module.finrank ℤ 𝔞 ≤ Module.finrank ℤ (𝓞 K) :=
    LinearMap.finrank_le_finrank_of_injective (f := (𝔞.restrictScalars ℤ).subtype)
      Subtype.val_injective
  have hcard : Module.finrank ℤ 𝔞 = 2 := by simp [Module.finrank_eq_card_basis b]
  rw [← RingOfIntegers.rank K, le_antisymm hle₁ hle₂, hcard]

private theorem linearIndependent_rat_of_ideal_basis {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) :
    LinearIndependent ℚ (fun i : Fin 2 ↦ (((b i : 𝔞) : 𝓞 K) : K)) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  rw [Fin.sum_univ_two] at hq
  let D : ℕ := (q 0).den * (q 1).den
  have hD0_ne : ((q 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q 0).den_nz
  have hD1_ne : ((q 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q 1).den_nz
  let n₀ : ℤ := (q 0).num * ((q 1).den : ℤ)
  let n₁ : ℤ := (q 1).num * ((q 0).den : ℤ)
  have hq0 : q 0 * (D : ℚ) = (n₀ : ℚ) := by
    calc q 0 * (D : ℚ) = ((q 0).num / (q 0).den) * ((q 0).den * (q 1).den) := by
          rw [Rat.num_div_den]; dsimp only [D]; push_cast; rfl
      _ = (n₀ : ℚ) := by dsimp only [n₀]; push_cast; field_simp
  have hq1 : q 1 * (D : ℚ) = (n₁ : ℚ) := by
    calc q 1 * (D : ℚ) = ((q 1).num / (q 1).den) * ((q 0).den * (q 1).den) := by
          rw [Rat.num_div_den]; dsimp only [D]; push_cast; rfl
      _ = (n₁ : ℚ) := by dsimp only [n₁]; push_cast; field_simp
  have hscaled : (n₀ : K) * (((b 0 : 𝔞) : 𝓞 K) : K) +
      (n₁ : K) * (((b 1 : 𝔞) : 𝓞 K) : K) = 0 := by
    have hmul := congrArg (fun z : K ↦ (D : K) * z) hq
    simp only [Algebra.smul_def, eq_ratCast, mul_zero] at hmul
    have h0' : (D : K) * ((q 0 : K) * (((b 0 : 𝔞) : 𝓞 K) : K)) =
        (n₀ : K) * (((b 0 : 𝔞) : 𝓞 K) : K) := by
      rw [← mul_assoc, mul_comm (D : K), ← Rat.cast_natCast, ← Rat.cast_mul, hq0, Rat.cast_intCast]
    have h1' : (D : K) * ((q 1 : K) * (((b 1 : 𝔞) : 𝓞 K) : K)) =
        (n₁ : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by
      rw [← mul_assoc, mul_comm (D : K), ← Rat.cast_natCast, ← Rat.cast_mul, hq1, Rat.cast_intCast]
    linear_combination hmul - h0' - h1'
  have hcomb : n₀ • b 0 + n₁ • b 1 = 0 :=
    Subtype.ext (RingOfIntegers.coe_injective (by simpa [zsmul_eq_mul] using hscaled))
  have hlinZ := Fintype.linearIndependent_iff.mp b.linearIndependent ![n₀, n₁]
    (by simpa [Fin.sum_univ_two] using hcomb)
  intro i
  fin_cases i
  · exact Rat.num_eq_zero.mp
      ((mul_eq_zero.mp (hlinZ 0)).resolve_right (Int.natCast_ne_zero.mpr (q 1).den_nz))
  · exact Rat.num_eq_zero.mp
      ((mul_eq_zero.mp (hlinZ 1)).resolve_right (Int.natCast_ne_zero.mpr (q 0).den_nz))

variable (K) in
/-- Skew-conjugate basis determinant $\delta(r_1, r_2) := r_1 r_2' - r_1' r_2 \in K$ of a rank-$2$
$\mathbb{Z}$-basis $b = (r_1, r_2)$ of an ideal $\mathfrak{a} \subseteq \mathcal{O}_K$. -/
noncomputable def quadraticBasisDelta {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) : K :=
  (((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) -
    quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) * (((b 1 : 𝔞) : 𝓞 K) : K)

variable (K) in
/-- Definitional unfolding of `NumberField.quadraticBasisDelta`. -/
theorem quadraticBasisDelta_def {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    quadraticBasisDelta K b =
      (((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) -
        quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by rfl

/-- Skew-invariance of $\delta(r_1, r_2)$ under quadratic conjugation: $\delta' = -\delta$. -/
@[simp, grind =]
theorem quadraticTraceConj_quadraticBasisDelta {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    quadraticTraceConj K (quadraticBasisDelta K b) = -quadraticBasisDelta K b := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  rw [quadraticBasisDelta_def, quadraticTraceConj_sub, quadraticTraceConj_mul hK,
    quadraticTraceConj_mul hK, quadraticTraceConj_involutive hK, quadraticTraceConj_involutive hK]
  ring

/-- Vanishing rational trace of $\delta(r_1, r_2)$: $\mathrm{Tr}_{K/\mathbb{Q}}(\delta) = 0$. -/
@[simp, grind =]
theorem trace_quadraticBasisDelta {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    Algebra.trace ℚ K (quadraticBasisDelta K b) = 0 := by
  apply (algebraMap ℚ K).injective
  rw [map_zero, ← add_quadraticTraceConj, quadraticTraceConj_quadraticBasisDelta, add_neg_cancel]

/-- Nonvanishing of $\delta(r_1, r_2) = r_1 r_2' - r_1' r_2$ for any $\mathbb{Z}$-basis $b$ of an
ideal $\mathfrak{a} \subseteq \mathcal{O}_K$. -/
theorem quadraticBasisDelta_ne_zero {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    quadraticBasisDelta K b ≠ 0 := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  have hlin := linearIndependent_rat_of_ideal_basis b
  let r₀ : K := (((b 0 : 𝔞) : 𝓞 K) : K); let r₁ : K := (((b 1 : 𝔞) : 𝓞 K) : K)
  have hr₁_ne : r₁ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr (b.ne_zero 1))
  have hr₁'_ne : quadraticTraceConj K r₁ ≠ 0 := fun h0 ↦ hr₁_ne <| by
    rw [← quadraticTraceConj_involutive hK r₁, h0, quadraticTraceConj_zero]
  intro hδ
  have heq : r₀ * quadraticTraceConj K r₁ = quadraticTraceConj K r₀ * r₁ :=
    sub_eq_zero.mp (by simpa only [quadraticBasisDelta_def, r₀, r₁] using hδ)
  have hfix : quadraticTraceConj K (r₀ / r₁) = r₀ / r₁ := by
    rw [quadraticTraceConj_div hK, div_eq_div_iff hr₁'_ne hr₁_ne]; linear_combination -heq
  obtain ⟨q, hq⟩ := (quadraticTraceConj_eq_self_iff hK).mp hfix
  have hrel : (1 : ℚ) • r₀ + (-q) • r₁ = 0 := by
    rw [one_smul, neg_smul, Algebra.smul_def, (div_eq_iff hr₁_ne).mp hq.symm]; ring
  exact one_ne_zero <|
    Fintype.linearIndependent_iff.mp hlin ![1, -q] (by simpa [Fin.sum_univ_two] using hrel) 0

/-- Image of $\delta(r_1, r_2)$ under any real embedding $\iota \colon K \to \mathbb{R}$ is
nonzero. -/
theorem map_quadraticBasisDelta_ne_zero {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ι : K →+* ℝ) : ι (quadraticBasisDelta K b) ≠ 0 :=
  (map_ne_zero_iff ι ι.injective).mpr (quadraticBasisDelta_ne_zero b)

end QuadraticTraceConjAndBasisMatrix

section UnitBasisMatrixField

variable {K : Type*} [Field K]

/-- Integral multiplication matrix $M_\varepsilon(b) \in M_2(\mathbb{Z})$ in the row convention
$\varepsilon b_i = \sum_{j=0}^1 M_\varepsilon(b)_{i,j}\,b_j$ on an ideal basis $b$. -/
noncomputable def unitBasisMatrix {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : 𝓞 K) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ b.repr ⟨ε * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 ε (b i).property⟩ j

/-- Definitional unfolding of `NumberField.unitBasisMatrix`. -/
theorem unitBasisMatrix_def {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : 𝓞 K) :
    unitBasisMatrix b ε =
      Matrix.of fun i j ↦ b.repr ⟨ε * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 ε (b i).property⟩ j := by
          rfl

@[simp, grind =]
theorem unitBasisMatrix_apply {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : 𝓞 K)
    (i j : Fin 2) :
    unitBasisMatrix b ε i j =
        b.repr ⟨ε * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 ε (b i).property⟩ j := by rfl

@[simp, grind =]
theorem unitBasisMatrix_zero {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    unitBasisMatrix b 0 = 0 := by
  ext i j
  have h0 : (⟨0 * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 0 (b i).property⟩ : 𝔞) = 0 :=
      Subtype.ext (zero_mul _)
  rw [unitBasisMatrix_apply, h0, map_zero]; rfl

/-- Multiplication by $-\varepsilon$ negates the matrix:
$M_{-\varepsilon}(b) = -M_\varepsilon(b)$. -/
@[simp, grind =]
theorem unitBasisMatrix_neg {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : 𝓞 K) :
    unitBasisMatrix b (-ε) = -unitBasisMatrix b ε := by
  ext i j
  have hneg : (⟨(-ε) * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 (-ε) (b i).property⟩ : 𝔞) =
      -⟨ε * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 ε (b i).property⟩ := Subtype.ext (neg_mul ε _)
  rw [unitBasisMatrix_apply, hneg, map_neg]; rfl

/-- Multiplication by $1 \in \mathcal{O}_K$ gives the identity matrix: $M_1(b) = I_2$. -/
@[simp, grind =]
theorem unitBasisMatrix_one {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) :
    unitBasisMatrix b 1 = 1 := by
  ext i j
  have hone : (⟨1 * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 1 (b i).property⟩ : 𝔞) = b i :=
    Subtype.ext (one_mul _)
  rw [unitBasisMatrix_apply, hone, b.repr_self, Matrix.one_apply, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Row expansion of $\varepsilon b_i$ in $\mathcal{O}_K$ along `NumberField.unitBasisMatrix`. -/
theorem mul_basis_eq_sum_unitBasisMatrix {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) (i : Fin 2) :
    ε * ((b i : 𝔞) : 𝓞 K) =
      unitBasisMatrix b ε i 0 • ((b 0 : 𝔞) : 𝓞 K) +
        unitBasisMatrix b ε i 1 • ((b 1 : 𝔞) : 𝓞 K) := by
  have h := congrArg (Subtype.val : 𝔞 → 𝓞 K)
    (b.sum_repr ⟨ε * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 ε (b i).property⟩)
  simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
    unitBasisMatrix_apply] using h.symm

/-- First row expansion $\varepsilon r_1 = m_{0,0}\,r_1 + m_{0,1}\,r_2$ in $\mathcal{O}_K$. -/
theorem mul_basis_zero_eq_unitBasisMatrix {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    ε * ((b 0 : 𝔞) : 𝓞 K) =
      unitBasisMatrix b ε 0 0 • ((b 0 : 𝔞) : 𝓞 K) + unitBasisMatrix b ε 0 1 • ((b 1 : 𝔞) : 𝓞 K) :=
  mul_basis_eq_sum_unitBasisMatrix b ε 0

/-- Second row expansion $\varepsilon r_2 = m_{1,0}\,r_1 + m_{1,1}\,r_2$ in $\mathcal{O}_K$. -/
theorem mul_basis_one_eq_unitBasisMatrix {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    ε * ((b 1 : 𝔞) : 𝓞 K) =
      unitBasisMatrix b ε 1 0 • ((b 0 : 𝔞) : 𝓞 K) + unitBasisMatrix b ε 1 1 • ((b 1 : 𝔞) : 𝓞 K) :=
  mul_basis_eq_sum_unitBasisMatrix b ε 1

/-- Row expansion of $\varepsilon b_i$ coerced to the ambient field $K$. -/
theorem coe_mul_basis_eq_unitBasisMatrix {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) (i : Fin 2) :
    (ε : K) * (((b i : 𝔞) : 𝓞 K) : K) =
      (unitBasisMatrix b ε i 0 : K) * (((b 0 : 𝔞) : 𝓞 K) : K) +
        (unitBasisMatrix b ε i 1 : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by
  have h := congrArg (algebraMap (𝓞 K) K) (mul_basis_eq_sum_unitBasisMatrix b ε i)
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_add, zsmul_eq_mul, map_intCast] using h

/-- Multiplicativity
$M_{\varepsilon_1 \varepsilon_2}(b) = M_{\varepsilon_1}(b)\,M_{\varepsilon_2}(b)$ in the row
convention. -/
theorem unitBasisMatrix_mul {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (ε₁ ε₂ : 𝓞 K) :
    unitBasisMatrix b (ε₁ * ε₂) = unitBasisMatrix b ε₁ * unitBasisMatrix b ε₂ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hexp : (⟨(ε₁ * ε₂) * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 (ε₁ * ε₂) (b i).property⟩ : 𝔞) =
      unitBasisMatrix b ε₁ i 0 • ⟨ε₂ * (b 0 : 𝓞 K), Ideal.mul_mem_left 𝔞 ε₂ (b 0).property⟩ +
        unitBasisMatrix b ε₁ i 1 • ⟨ε₂ * (b 1 : 𝓞 K), Ideal.mul_mem_left 𝔞 ε₂ (b 1).property⟩ := by
    apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_mul]
    calc (ε₁ * ε₂) * (b i : 𝓞 K) = ε₂ * (ε₁ * (b i : 𝓞 K)) := by ring
      _ = ε₂ * (unitBasisMatrix b ε₁ i 0 • ((b 0 : 𝔞) : 𝓞 K) +
            unitBasisMatrix b ε₁ i 1 • ((b 1 : 𝔞) : 𝓞 K)) := by
            rw [mul_basis_eq_sum_unitBasisMatrix b ε₁ i]
      _ = (unitBasisMatrix b ε₁ i 0 : 𝓞 K) * (ε₂ * (b 0 : 𝓞 K)) +
            (unitBasisMatrix b ε₁ i 1 : 𝓞 K) * (ε₂ * (b 1 : 𝓞 K)) := by
            simp only [zsmul_eq_mul]; ring
  rw [unitBasisMatrix_apply, hexp, map_add, map_smul, map_smul]; rfl

end UnitBasisMatrixField

section UnitBasisMatrixQuadratic

variable {K : Type*} [Field K] [NumberField K]

private theorem eq_trace_div_delta_of_sub_conj {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    {m : ℚ} {z : K}
    (hz : z - quadraticTraceConj K z = algebraMap ℚ K m * quadraticBasisDelta K b) :
    m = Algebra.trace ℚ K (z / quadraticBasisDelta K b) := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  have hδ : quadraticBasisDelta K b ≠ 0 := quadraticBasisDelta_ne_zero b
  apply (algebraMap ℚ K).injective
  rw [← add_quadraticTraceConj, quadraticTraceConj_div hK, quadraticTraceConj_quadraticBasisDelta,
    div_neg, ← sub_eq_add_neg, ← sub_div, hz, mul_div_cancel_right₀ _ hδ]

private theorem conj_coe_mul_basis_eq_unitBasisMatrix {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : 𝓞 K) (i : Fin 2) :
    quadraticTraceConj K (ε : K) * quadraticTraceConj K (((b i : 𝔞) : 𝓞 K) : K) =
      (unitBasisMatrix b ε i 0 : K) * quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) +
        (unitBasisMatrix b ε i 1 : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  have h := congrArg (quadraticTraceConj K) (coe_mul_basis_eq_unitBasisMatrix b ε i)
  have hc (n : ℤ) : quadraticTraceConj K (n : K) = (n : K) := by
    simpa using quadraticTraceConj_algebraMap hK (n : ℚ)
  simpa only [quadraticTraceConj_mul hK, quadraticTraceConj_add, hc] using h

private theorem mul_delta_unitBasisMatrix_entries {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    (let δ := quadraticBasisDelta K b
     let z00 := (((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) * (ε : K)
     let z01 := (((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) *
       quadraticTraceConj K (ε : K)
     let z10 := (((b 1 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) * (ε : K)
     let z11 := (((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) *
       quadraticTraceConj K (ε : K)
     (z00 - quadraticTraceConj K z00 = (unitBasisMatrix b ε 0 0 : K) * δ) ∧
     (z01 - quadraticTraceConj K z01 = (unitBasisMatrix b ε 0 1 : K) * δ) ∧
     (z10 - quadraticTraceConj K z10 = (unitBasisMatrix b ε 1 0 : K) * δ) ∧
     (z11 - quadraticTraceConj K z11 = (unitBasisMatrix b ε 1 1 : K) * δ)) := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  have hinv (x : K) : quadraticTraceConj K (quadraticTraceConj K x) = x :=
    quadraticTraceConj_involutive hK x
  have h0 := coe_mul_basis_eq_unitBasisMatrix b ε 0
  have h0' := conj_coe_mul_basis_eq_unitBasisMatrix b ε 0
  have h1 := coe_mul_basis_eq_unitBasisMatrix b ε 1
  have h1' := conj_coe_mul_basis_eq_unitBasisMatrix b ε 1
  dsimp only; simp only [quadraticTraceConj_mul hK, hinv, quadraticBasisDelta_def]
  exact ⟨by linear_combination quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) * h0 -
              (((b 1 : 𝔞) : 𝓞 K) : K) * h0',
    by linear_combination (((b 0 : 𝔞) : 𝓞 K) : K) * h0' -
         quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) * h0,
    by linear_combination quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) * h1 -
         (((b 1 : 𝔞) : 𝓞 K) : K) * h1',
    by linear_combination (((b 0 : 𝔞) : 𝓞 K) : K) * h1' -
         quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) * h1⟩

/-- **Lang's trace formula for the $(0, 0)$ entry** of `NumberField.unitBasisMatrix`:
$m_{0,0} = \mathrm{Tr}_{K/\mathbb{Q}}\bigl(r_1 r_2' \varepsilon / \delta(r_1, r_2)\bigr)$. -/
theorem unitBasisMatrix_zero_zero_eq_trace {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    (unitBasisMatrix b ε 0 0 : ℚ) = Algebra.trace ℚ K
      (((((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) * (ε : K)) /
        quadraticBasisDelta K b) :=
  eq_trace_div_delta_of_sub_conj b (by simpa using (mul_delta_unitBasisMatrix_entries b ε).1)

/-- **Lang's trace formula for the $(0, 1)$ entry** of `NumberField.unitBasisMatrix`:
$m_{0,1} = \mathrm{Tr}_{K/\mathbb{Q}}\bigl(r_1 r_1' \varepsilon' / \delta(r_1, r_2)\bigr)$. -/
theorem unitBasisMatrix_zero_one_eq_trace {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    (unitBasisMatrix b ε 0 1 : ℚ) = Algebra.trace ℚ K
      (((((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) *
          quadraticTraceConj K (ε : K)) / quadraticBasisDelta K b) :=
  eq_trace_div_delta_of_sub_conj b (by simpa using (mul_delta_unitBasisMatrix_entries b ε).2.1)

/-- **Lang's trace formula for the $(1, 0)$ entry** of `NumberField.unitBasisMatrix`:
$m_{1,0} = \mathrm{Tr}_{K/\mathbb{Q}}\bigl(r_2 r_2' \varepsilon / \delta(r_1, r_2)\bigr)$. -/
theorem unitBasisMatrix_one_zero_eq_trace {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    (unitBasisMatrix b ε 1 0 : ℚ) = Algebra.trace ℚ K
      (((((b 1 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) * (ε : K)) /
        quadraticBasisDelta K b) :=
  eq_trace_div_delta_of_sub_conj b (by simpa using (mul_delta_unitBasisMatrix_entries b ε).2.2.1)

/-- **Lang's trace formula for the $(1, 1)$ entry** of `NumberField.unitBasisMatrix`:
$m_{1,1} = \mathrm{Tr}_{K/\mathbb{Q}}\bigl(r_1 r_2' \varepsilon' / \delta(r_1, r_2)\bigr)$. -/
theorem unitBasisMatrix_one_one_eq_trace {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    (unitBasisMatrix b ε 1 1 : ℚ) = Algebra.trace ℚ K
      (((((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) *
          quadraticTraceConj K (ε : K)) / quadraticBasisDelta K b) :=
  eq_trace_div_delta_of_sub_conj b (by simpa using (mul_delta_unitBasisMatrix_entries b ε).2.2.2)

/-- Trace identity $m_{0,0} + m_{1,1} = \mathrm{Tr}_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)$ for
`NumberField.unitBasisMatrix`. -/
theorem trace_unitBasisMatrix_eq_trace {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) :
    unitBasisMatrix b ε 0 0 + unitBasisMatrix b ε 1 1 = Algebra.trace ℤ (𝓞 K) ε := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, unitBasisMatrix_zero_zero_eq_trace b ε, unitBasisMatrix_one_one_eq_trace b ε,
    Algebra.coe_trace_int, ← map_add, ← add_div, ← mul_add, add_quadraticTraceConj]
  have h1 := unitBasisMatrix_zero_zero_eq_trace b (1 : 𝓞 K)
  have hcoe1 : (((1 : 𝓞 K) : K)) = 1 := map_one (algebraMap (𝓞 K) K)
  rw [unitBasisMatrix_one, Matrix.one_apply_eq, Int.cast_one, hcoe1, mul_one] at h1
  have hsmul : ((((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) *
      algebraMap ℚ K (Algebra.trace ℚ K (ε : K))) / quadraticBasisDelta K b =
      Algebra.trace ℚ K (ε : K) • (((((b 0 : 𝔞) : 𝓞 K) : K) *
        quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K)) / quadraticBasisDelta K b) := by
    rw [Algebra.smul_def]; ring
  rw [hsmul, LinearMap.map_smul, smul_eq_mul, ← h1, mul_one]

/-- Matrix trace formulation $\mathrm{tr}(M_\varepsilon(b)) =
\mathrm{Tr}_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)$. -/
@[simp, grind =]
theorem matrixTrace_unitBasisMatrix_eq_trace {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) : (unitBasisMatrix b ε).trace = Algebra.trace ℤ (𝓞 K) ε := by
  simpa [Matrix.trace, Fin.sum_univ_two] using trace_unitBasisMatrix_eq_trace b ε

/-- Determinant identity $\det M_\varepsilon(b) = N_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)$ for
`NumberField.unitBasisMatrix`. -/
@[simp, grind =]
theorem det_unitBasisMatrix_eq_norm {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : 𝓞 K) : (unitBasisMatrix b ε).det = Algebra.norm ℤ ε := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  have hinv (x : K) : quadraticTraceConj K (quadraticTraceConj K x) = x :=
    quadraticTraceConj_involutive hK x
  have hδ : quadraticBasisDelta K b ≠ 0 := quadraticBasisDelta_ne_zero b
  obtain ⟨hm00, hm01, hm10, hm11⟩ := mul_delta_unitBasisMatrix_entries b ε
  apply Int.cast_injective (α := ℚ); apply (algebraMap ℚ K).injective
  rw [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, Algebra.coe_norm_int]
  refine mul_right_cancel₀ (pow_ne_zero 2 hδ) ?_
  rw [map_sub, map_mul, map_mul, ← mul_quadraticTraceConj hK (ε : K)]
  simp only [eq_ratCast, Rat.cast_intCast]
  calc ((unitBasisMatrix b ε 0 0 : K) * (unitBasisMatrix b ε 1 1 : K) -
        (unitBasisMatrix b ε 0 1 : K) * (unitBasisMatrix b ε 1 0 : K)) *
          quadraticBasisDelta K b ^ 2
    _ = ((unitBasisMatrix b ε 0 0 : K) * quadraticBasisDelta K b) *
          ((unitBasisMatrix b ε 1 1 : K) * quadraticBasisDelta K b) -
        ((unitBasisMatrix b ε 0 1 : K) * quadraticBasisDelta K b) *
          ((unitBasisMatrix b ε 1 0 : K) * quadraticBasisDelta K b) := by ring
    _ = ((ε : K) * quadraticTraceConj K (ε : K)) * quadraticBasisDelta K b ^ 2 := by
        rw [← hm00, ← hm11, ← hm01, ← hm10]
        simp only [quadraticTraceConj_mul hK, hinv, quadraticBasisDelta_def]; ring

/-- For any irrational algebraic integer $\varepsilon \in \mathcal{O}_K$
($\varepsilon \notin \mathbb{Q}$), both off-diagonal entries of $M_\varepsilon(b)$ are nonzero. -/
theorem mul_offDiag_unitBasisMatrix_ne_zero_of_notMem_range {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) {ε : 𝓞 K} (hε : (ε : K) ∉ Set.range (algebraMap ℚ K)) :
    unitBasisMatrix b ε 0 1 * unitBasisMatrix b ε 1 0 ≠ 0 := by
  refine mul_ne_zero (fun h01 ↦ hε ?_) (fun h10 ↦ hε ?_)
  · have hb0 : (((b 0 : 𝔞) : 𝓞 K) : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr (b.ne_zero 0))
    have hrow := coe_mul_basis_eq_unitBasisMatrix b ε 0
    rw [h01, Int.cast_zero, zero_mul, add_zero] at hrow
    exact ⟨(unitBasisMatrix b ε 0 0 : ℚ), by simpa using (mul_right_cancel₀ hb0 hrow).symm⟩
  · have hb1 : (((b 1 : 𝔞) : 𝓞 K) : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr (b.ne_zero 1))
    have hrow := coe_mul_basis_eq_unitBasisMatrix b ε 1
    rw [h10, Int.cast_zero, zero_mul, zero_add] at hrow
    exact ⟨(unitBasisMatrix b ε 1 1 : ℚ), by simpa using (mul_right_cancel₀ hb1 hrow).symm⟩

/-- For any non-torsion unit $\varepsilon \in \mathcal{O}_K^\times \setminus \mu(K)$, the
off-diagonal product of `NumberField.unitBasisMatrix` is nonzero: $m_{0,1} m_{1,0} \ne 0$. -/
theorem mul_offDiag_unitBasisMatrix_ne_zero {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    {ε : (𝓞 K)ˣ} (hε : ε ∉ NumberField.Units.torsion K) :
    unitBasisMatrix b (ε : 𝓞 K) 0 1 * unitBasisMatrix b (ε : 𝓞 K) 1 0 ≠ 0 := by
  have hK : Module.finrank ℚ K = 2 := finrank_eq_two_of_ideal_basis b
  refine mul_offDiag_unitBasisMatrix_ne_zero_of_notMem_range b ?_
  rintro ⟨q, hq⟩
  have hnorm_q : Algebra.norm ℚ (((ε : 𝓞 K) : K)) = q ^ 2 := by
    rw [← hq, Algebra.norm_algebraMap, hK]
  have hunit_norm : IsUnit (Algebra.norm ℤ (ε : 𝓞 K)) := ε.isUnit.map (Algebra.norm ℤ)
  have hq_sq : q ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit_norm with h1 | hm1
    · have h := Algebra.coe_norm_int (ε : 𝓞 K)
      rw [h1, Int.cast_one, hnorm_q] at h; exact h.symm
    · have h := Algebra.coe_norm_int (ε : 𝓞 K)
      rw [hm1, Int.cast_neg, Int.cast_one, hnorm_q] at h; nlinarith [sq_nonneg q]
  rcases sq_eq_one_iff.mp hq_sq with rfl | rfl
  · have hε1 : ε = 1 := Units.ext (RingOfIntegers.coe_injective (by simpa using hq.symm))
    exact hε (hε1 ▸ one_mem _)
  · have hε_neg1 : ε = -1 := Units.ext (RingOfIntegers.coe_injective (by simpa using hq.symm))
    have hmem : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K :=
      (CommGroup.mem_torsion (-1 : (𝓞 K)ˣ)).mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by ext; norm_num⟩)
    exact hε (hε_neg1 ▸ hmem)

end UnitBasisMatrixQuadratic

end NumberField

/-! ### 3. Closed-Form Evaluations of $s_{1,3}(\pm 1, m)$ and $s_{2,2}(\pm 1, m)$ -/

namespace GaussSum

section WeightFourEvaluations

open Finset

private lemma sum_range_pow_one_rat (m : ℕ) :
    ∑ k ∈ range m, (k : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow_two_rat (m : ℕ) :
    ∑ k ∈ range m, (k : ℚ) ^ 2 = (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow_three_rat (m : ℕ) :
    ∑ k ∈ range m, (k : ℚ) ^ 3 = (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4 := by
  induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow_four_rat (m : ℕ) :
    ∑ k ∈ range m, (k : ℚ) ^ 4 =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) * (3 * (m : ℚ) ^ 2 - 3 * (m : ℚ) - 1) / 30 := by
  induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma bernoulli_two_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  simp only [Polynomial.bernoulli_def, sum_range_succ, sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Polynomial.eval_add]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]; ring

private lemma bernoulli_three_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Polynomial.bernoulli_def, sum_range_succ, sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_self, hb3, Polynomial.eval_add]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two]; ring

/-- Closed-form evaluation of $s_{1,3}(1, m)$ for every positive integer $m \ge 1$:
$s_{1,3}(1, m) = \frac{-m^4 + 5 m^2 - 4}{120 m^3}$. -/
theorem apostolCarlitzDedekindSum_one_three_one {m : ℕ} (hm : 0 < m) :
    apostolCarlitzDedekindSum 1 3 1 (m : ℤ) =
      (-(m : ℚ) ^ 4 + 5 * (m : ℚ) ^ 2 - 4) / (120 * (m : ℚ) ^ 3) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℚ) ≠ 0 := hm_pos.ne'
  rw [apostolCarlitzDedekindSum_def, Int.natAbs_natCast, Int.cast_one]
  have hterm : ∀ k ∈ range m,
      Rat.periodicBernoulli 1 ((k : ℚ) / (m : ℚ)) *
          Rat.periodicBernoulli 3 (1 * (k : ℚ) / (m : ℚ)) =
        (1 / (m : ℚ) ^ 4) * (k : ℚ) ^ 4 - (2 / (m : ℚ) ^ 3) * (k : ℚ) ^ 3 +
          (5 / (4 * (m : ℚ) ^ 2)) * (k : ℚ) ^ 2 - (1 / (4 * (m : ℚ))) * (k : ℚ) := by
    intro k hk; rw [one_mul]
    have hk_lt : k < m := mem_range.mp hk
    have hfr : Int.fract ((k : ℚ) / (m : ℚ)) = (k : ℚ) / (m : ℚ) :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hk_lt)⟩
    have hb3 : Rat.periodicBernoulli 3 ((k : ℚ) / (m : ℚ)) =
        ((k : ℚ) / (m : ℚ)) ^ 3 - 3 / 2 * ((k : ℚ) / (m : ℚ)) ^ 2 +
          1 / 2 * ((k : ℚ) / (m : ℚ)) := by
      rw [Rat.periodicBernoulli_eq_eval_fract (fun h ↦ by norm_num at h), hfr,
        bernoulli_three_eval_rat]
    by_cases hk0 : k = 0
    · subst hk0; simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
    · have hne : Int.fract ((k : ℚ) / (m : ℚ)) ≠ 0 := by
        rw [hfr]; exact (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hm_pos).ne'
      rw [Rat.periodicBernoulli_one, ite_eq_right hne, hfr, hb3]; ring
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_range_pow_four_rat, sum_range_pow_three_rat, sum_range_pow_two_rat,
    sum_range_pow_one_rat]
  field_simp; ring

/-- Closed-form evaluation of $s_{1,3}(-1, m)$ for every positive integer $m \ge 1$:
$s_{1,3}(-1, m) = -\frac{-m^4 + 5 m^2 - 4}{120 m^3}$. -/
theorem apostolCarlitzDedekindSum_one_three_neg_one {m : ℕ} (hm : 0 < m) :
    apostolCarlitzDedekindSum 1 3 (-1) (m : ℤ) =
      -((-(m : ℚ) ^ 4 + 5 * (m : ℚ) ^ 2 - 4) / (120 * (m : ℚ) ^ 3)) := by
  rw [apostolCarlitzDedekindSum_neg_left, apostolCarlitzDedekindSum_one_three_one hm]; ring

/-- Closed-form evaluation of $s_{2,2}(1, m)$ for every positive integer $m \ge 1$:
$s_{2,2}(1, m) = \frac{m^4 + 10 m^2 - 6}{180 m^3}$. -/
theorem apostolCarlitzDedekindSum_two_two_one {m : ℕ} (hm : 0 < m) :
    apostolCarlitzDedekindSum 2 2 1 (m : ℤ) =
      ((m : ℚ) ^ 4 + 10 * (m : ℚ) ^ 2 - 6) / (180 * (m : ℚ) ^ 3) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℚ) ≠ 0 := hm_pos.ne'
  rw [apostolCarlitzDedekindSum_def, Int.natAbs_natCast, Int.cast_one]
  have hterm : ∀ k ∈ range m,
      Rat.periodicBernoulli 2 ((k : ℚ) / (m : ℚ)) *
          Rat.periodicBernoulli 2 (1 * (k : ℚ) / (m : ℚ)) =
        (1 / (m : ℚ) ^ 4) * (k : ℚ) ^ 4 - (2 / (m : ℚ) ^ 3) * (k : ℚ) ^ 3 +
          (4 / (3 * (m : ℚ) ^ 2)) * (k : ℚ) ^ 2 - (1 / (3 * (m : ℚ))) * (k : ℚ) +
          (1 / 36 : ℚ) := by
    intro k hk; rw [one_mul]
    have hk_lt : k < m := mem_range.mp hk
    have hfr : Int.fract ((k : ℚ) / (m : ℚ)) = (k : ℚ) / (m : ℚ) :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hk_lt)⟩
    have hb2 : Rat.periodicBernoulli 2 ((k : ℚ) / (m : ℚ)) =
        ((k : ℚ) / (m : ℚ)) ^ 2 - (k : ℚ) / (m : ℚ) + 1 / 6 := by
      rw [Rat.periodicBernoulli_eq_eval_fract (fun h ↦ by norm_num at h), hfr,
        bernoulli_two_eval_rat]
    rw [hb2]; ring
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [sum_range_pow_four_rat, sum_range_pow_three_rat, sum_range_pow_two_rat,
    sum_range_pow_one_rat]
  field_simp; ring

/-- Closed-form evaluation of $s_{2,2}(-1, m)$ for every positive integer $m \ge 1$:
$s_{2,2}(-1, m) = \frac{m^4 + 10 m^2 - 6}{180 m^3}$. -/
theorem apostolCarlitzDedekindSum_two_two_neg_one {m : ℕ} (hm : 0 < m) :
    apostolCarlitzDedekindSum 2 2 (-1) (m : ℤ) =
      ((m : ℚ) ^ 4 + 10 * (m : ℚ) ^ 2 - 6) / (180 * (m : ℚ) ^ 3) := by
  rw [apostolCarlitzDedekindSum_neg_left, apostolCarlitzDedekindSum_two_two_one hm]; ring

/-- Closed-form evaluation of Apostol's generalized Dedekind sum $s_3(1, m)$ for $m \ge 1$. -/
theorem apostolDedekindSum_three_one {m : ℕ} (hm : 0 < m) :
    apostolDedekindSum 3 1 (m : ℤ) =
      (-(m : ℚ) ^ 4 + 5 * (m : ℚ) ^ 2 - 4) / (120 * (m : ℚ) ^ 3) := by
  rw [apostolDedekindSum_eq_apostolCarlitzDedekindSum, apostolCarlitzDedekindSum_one_three_one hm]

/-- Closed-form evaluation of Apostol's generalized Dedekind sum $s_3(-1, m)$ for $m \ge 1$. -/
theorem apostolDedekindSum_three_neg_one {m : ℕ} (hm : 0 < m) :
    apostolDedekindSum 3 (-1) (m : ℤ) =
      -((-(m : ℚ) ^ 4 + 5 * (m : ℚ) ^ 2 - 4) / (120 * (m : ℚ) ^ 3)) := by
  rw [apostolDedekindSum_eq_apostolCarlitzDedekindSum,
    apostolCarlitzDedekindSum_one_three_neg_one hm]

end WeightFourEvaluations

end GaussSum
